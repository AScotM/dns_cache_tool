#!/usr/bin/env python3

import argparse
import fcntl
import shutil
import unicodedata
import ipaddress
import json
import os
import secrets
import socket
import struct
import sys
import tempfile
import threading
import time
from dataclasses import dataclass
from pathlib import Path

TYPES = {"A": 1, "NS": 2, "CNAME": 5, "SOA": 6, "PTR": 12, "MX": 15, "TXT": 16, "AAAA": 28, "SRV": 33, "DS": 43, "RRSIG": 46, "NSEC": 47, "DNSKEY": 48, "NSEC3": 50, "TLSA": 52, "CAA": 257, "ANY": 255}
NAMES = {value: key for key, value in TYPES.items()}
ERRORS = {1: "FORMERR", 2: "SERVFAIL", 3: "NXDOMAIN", 4: "NOTIMP", 5: "REFUSED"}
DEFAULT_SERVERS = ["1.1.1.1", "8.8.8.8", "9.9.9.9"]


class DNSError(Exception):
    pass


class DNSResponseError(DNSError):
    def __init__(self, code):
        self.code = code
        super().__init__(ERRORS.get(code, f"RCODE_{code}"))


def normalize_domain(domain):
    domain = domain.strip()
    if domain == ".":
        return "."
    domain = domain.removesuffix(".")
    if not domain:
        raise ValueError("Empty DNS name")
    try:
        ascii_name = domain.encode("idna").decode("ascii").lower()
        labels = ascii_name.split(".")
        if any(not label or len(label.encode("ascii")) > 63 for label in labels):
            raise ValueError("Invalid DNS label")
        if len(ascii_name.encode("ascii")) > 253:
            raise ValueError("DNS name too long")
        return ascii_name
    except UnicodeError as exc:
        raise ValueError("Invalid DNS name") from exc


def encode_name(name):
    if not name or name == ".":
        return b"\x00"
    name = normalize_domain(name)
    return b"".join(bytes((len(label),)) + label.encode("ascii") for label in name.split(".")) + b"\x00"


def decode_name(packet, offset):
    labels = []
    visited = set()
    next_offset = None
    for _ in range(128):
        if offset >= len(packet):
            raise DNSError("Truncated DNS name")
        length = packet[offset]
        if length & 0xC0 == 0xC0:
            if offset + 1 >= len(packet):
                raise DNSError("Truncated compression pointer")
            pointer = ((length & 0x3F) << 8) | packet[offset + 1]
            if pointer >= len(packet) or pointer in visited:
                raise DNSError("Invalid compression pointer")
            visited.add(pointer)
            if next_offset is None:
                next_offset = offset + 2
            offset = pointer
            continue
        if length & 0xC0:
            raise DNSError("Invalid DNS label encoding")
        offset += 1
        if length == 0:
            return ".".join(labels) or ".", next_offset if next_offset is not None else offset
        if length > 63 or offset + length > len(packet):
            raise DNSError("Invalid DNS label length")
        try:
            labels.append(packet[offset:offset + length].decode("ascii"))
        except UnicodeDecodeError as exc:
            raise DNSError("Non-ASCII DNS label") from exc
        if sum(len(label) + 1 for label in labels) > 254:
            raise DNSError("DNS name too long")
        offset += length
    raise DNSError("Excessive DNS name compression")


def parse_rdata(packet, start, length, rtype):
    end = start + length
    raw = packet[start:end]
    if rtype == 1 and length != 4 or rtype == 28 and length != 16:
        raise DNSError("Invalid address RDATA length")
    if rtype == 1 and length == 4:
        return str(ipaddress.IPv4Address(raw))
    if rtype == 28 and length == 16:
        return str(ipaddress.IPv6Address(raw))
    if rtype in (2, 5, 12):
        name, consumed = decode_name(packet, start)
        if consumed != end:
            raise DNSError("Malformed domain-name RDATA")
        return name
    if rtype == 15 and length >= 3:
        priority = struct.unpack_from("!H", packet, start)[0]
        exchange, consumed = decode_name(packet, start + 2)
        if consumed != end:
            raise DNSError("Malformed MX RDATA")
        return {"preference": priority, "exchange": exchange}
    if rtype == 33 and length >= 7:
        priority, weight, port = struct.unpack_from("!HHH", packet, start)
        target, consumed = decode_name(packet, start + 6)
        if consumed != end:
            raise DNSError("Malformed SRV RDATA")
        return {"priority": priority, "weight": weight, "port": port, "target": target}
    if rtype == 6:
        mname, pos = decode_name(packet, start)
        if pos > end:
            raise DNSError("Malformed SOA RDATA")
        rname, pos = decode_name(packet, pos)
        if pos + 20 != end:
            raise DNSError("Malformed SOA RDATA")
        serial, refresh, retry, expire, minimum = struct.unpack_from("!IIIII", packet, pos)
        return {"mname": mname, "rname": rname, "serial": serial, "refresh": refresh, "retry": retry, "expire": expire, "minimum": minimum}
    if rtype == 16:
        strings = []
        pos = 0
        while pos < length:
            size = raw[pos]
            pos += 1
            if pos + size > length:
                raise DNSError("Malformed TXT RDATA")
            strings.append(raw[pos:pos + size].decode("utf-8", "replace"))
            pos += size
        return strings
    if rtype == 257:
        if length < 2 or raw[1] == 0 or raw[1] + 2 > length:
            raise DNSError("Malformed CAA RDATA")
        return {"flags": raw[0], "tag": raw[2:2+raw[1]].decode("ascii", "replace"), "value": raw[2+raw[1]:].decode("utf-8", "replace")}
    if rtype in (43, 48, 52):
        minimum = 3 if rtype == 52 else 4
        if length < minimum:
            raise DNSError("Truncated security RDATA")
        if rtype == 43:
            return {"key_tag": int.from_bytes(raw[:2], "big"), "algorithm": raw[2], "digest_type": raw[3], "digest": raw[4:].hex()}
        if rtype == 48:
            return {"flags": int.from_bytes(raw[:2], "big"), "protocol": raw[2], "algorithm": raw[3], "public_key": base64.b64encode(raw[4:]).decode("ascii")}
        return {"usage": raw[0], "selector": raw[1], "matching_type": raw[2], "association": raw[3:].hex()}
    return raw.hex()


@dataclass
class Record:
    name: str
    type: int
    ttl: int
    data: object
    section: str = "answer"

    def to_dict(self):
        return {"name": self.name, "type": NAMES.get(self.type, f"TYPE{self.type}"), "type_code": self.type, "ttl": self.ttl, "data": self.data, "section": self.section}

    @classmethod
    def from_dict(cls, value):
        return cls(value["name"], int(value["type_code"]), int(value["ttl"]), value["data"], value.get("section", "answer"))


@dataclass
class Response:
    status: str
    records: list
    negative_ttl: int = 0


def parse_response(packet, transaction, domain, qtype):
    if len(packet) < 12:
        raise DNSError("Truncated DNS header")
    tid, flags, questions, answers, authority, additional = struct.unpack_from("!HHHHHH", packet)
    if tid != transaction or not (flags & 0x8000) or ((flags >> 11) & 15) != 0:
        raise DNSError("Invalid DNS response header")
    if flags & 0x0040:
        raise DNSError("Reserved DNS header bit set")
    if flags & 0x0200:
        raise DNSError("Truncated DNS response")
    if questions != 1:
        raise DNSError("Unexpected DNS question count")
    name, offset = decode_name(packet, 12)
    if offset + 4 > len(packet):
        raise DNSError("Truncated DNS question")
    question_type, question_class = struct.unpack_from("!HH", packet, offset)
    offset += 4
    if normalize_domain(name) != domain or question_type != qtype or question_class != 1:
        raise DNSError("DNS response question mismatch")
    records = []
    extended_code = 0
    opt_seen = False
    for count, section in ((answers, "answer"), (authority, "authority"), (additional, "additional")):
        for _ in range(count):
            name, offset = decode_name(packet, offset)
            if offset + 10 > len(packet):
                raise DNSError("Truncated resource record")
            rtype, rclass, ttl, length = struct.unpack_from("!HHIH", packet, offset)
            offset += 10
            if offset + length > len(packet):
                raise DNSError("Truncated resource record data")
            if rtype == 41:
                if opt_seen or section != "additional" or name != ".":
                    raise DNSError("Invalid OPT record")
                opt_seen = True
                extended_code = ttl >> 24
            elif rclass == 1:
                records.append(Record(name, rtype, ttl, parse_rdata(packet, offset, length, rtype), section))
            offset += length
    if offset != len(packet):
        raise DNSError("Trailing DNS packet bytes")
    code = (extended_code << 4) | (flags & 15)
    if code not in (0, 3):
        raise DNSResponseError(code)
    soa = [r for r in records if r.section == "authority" and r.type == 6 and isinstance(r.data, dict)]
    negative_ttl = min((min(r.ttl, r.data["minimum"]) for r in soa), default=0)
    return Response("NXDOMAIN" if code == 3 else "NOERROR", records, negative_ttl)


def server_address(text):
    text = text.strip()
    if text.startswith("["):
        close = text.find("]")
        if close < 0:
            raise ValueError("Invalid IPv6 server address")
        host = text[1:close]
        suffix = text[close + 1:]
        if suffix and not suffix.startswith(":"):
            raise ValueError("Invalid server port")
        port = int(suffix[1:]) if suffix else 53
    else:
        try:
            ipaddress.ip_address(text)
            host, port = text, 53
        except ValueError:
            if text.count(":") != 1:
                raise ValueError("Server must be an IP address, IP:port, or [IPv6]:port")
            host, raw_port = text.rsplit(":", 1)
            port = int(raw_port)
    host = str(ipaddress.ip_address(host))
    if not 1 <= port <= 65535:
        raise ValueError("Server port must be between 1 and 65535")
    return host, port


def recv_exact(sock, size):
    chunks = bytearray()
    while len(chunks) < size:
        part = sock.recv(size - len(chunks))
        if not part:
            raise DNSError("Incomplete TCP DNS response")
        chunks.extend(part)
    return bytes(chunks)


def query_server(domain, qtype, server, timeout, tcp_only=False, edns=True):
    host, port = server
    family = socket.AF_INET6 if ipaddress.ip_address(host).version == 6 else socket.AF_INET
    transaction = secrets.randbelow(65536)
    question = encode_name(domain) + struct.pack("!HH", qtype, 1)
    packet = struct.pack("!HHHHHH", transaction, 0x0100, 1, 0, 0, int(edns)) + question
    if edns:
        packet += b"\x00" + struct.pack("!HHIH", 41, 1232, 0, 0)
    modes = (socket.SOCK_STREAM,) if tcp_only else (socket.SOCK_DGRAM, socket.SOCK_STREAM)
    for mode in modes:
        with socket.socket(family, mode) as sock:
            sock.settimeout(timeout)
            if mode == socket.SOCK_STREAM:
                sock.connect((host, port))
                sock.sendall(struct.pack("!H", len(packet)) + packet)
                size = struct.unpack("!H", recv_exact(sock, 2))[0]
                response = recv_exact(sock, size)
            else:
                sock.connect((host, port))
                sock.send(packet)
                try:
                    response = sock.recv(65535)
                except socket.timeout:
                    continue
            try:
                try:
                    return parse_response(response, transaction, domain, qtype)
                except DNSResponseError as exc:
                    if edns and exc.code in (1, 4):
                        return query_server(domain, qtype, server, timeout, tcp_only, False)
                    raise
            except DNSError as exc:
                if mode == socket.SOCK_DGRAM and str(exc) == "Truncated DNS response":
                    continue
                raise
    raise DNSError("DNS query failed")


class TTLCache:
    def __init__(self, filename, max_size=1000):
        self.filename = Path(filename).expanduser()
        self.max_size = max_size
        self.lock = threading.RLock()
        self.data = {}
        self.stats = {"hits": 0, "misses": 0, "evictions": 0}
        try:
            loaded = json.loads(self.filename.read_text(encoding="utf-8"))
            if isinstance(loaded, dict):
                self.data = {key: value for key, value in loaded.items() if isinstance(value, dict) and isinstance(value.get("records"), list) and value.get("status") in ("NOERROR", "NXDOMAIN") and isinstance(value.get("expires"), (int, float)) and value["expires"] > time.time()}
        except FileNotFoundError:
            pass
        except (OSError, ValueError, TypeError) as exc:
            print(f"Cache load warning: {exc}", file=sys.stderr)

    def _save(self):
        self.filename.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        path = None
        try:
            with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=self.filename.parent, prefix=".dns-cache-", delete=False) as file:
                path = file.name
                os.chmod(path, 0o600)
                json.dump(self.data, file, indent=2)
                file.flush()
                os.fsync(file.fileno())
            os.replace(path, self.filename)
        finally:
            if path and os.path.exists(path):
                os.unlink(path)

    def _clean(self):
        now = time.time()
        expired = [key for key, value in self.data.items() if value.get("expires", 0) <= now]
        for key in expired:
            del self.data[key]
        self.stats["evictions"] += len(expired)
        while len(self.data) > self.max_size:
            oldest = min(self.data, key=lambda key: self.data[key]["expires"])
            del self.data[oldest]
            self.stats["evictions"] += 1

    def get(self, key):
        with self.lock:
            self._clean()
            entry = self.data.get(key)
            if entry is None:
                self.stats["misses"] += 1
                return None
            self.stats["hits"] += 1
            remaining = max(0, int(entry["expires"] - time.time()))
            age = max(0, int(time.time() - entry.get("stored", time.time())))
            try:
                records = [Record.from_dict(item) for item in entry["records"]]
            except (KeyError, TypeError, ValueError):
                del self.data[key]
                self.stats["misses"] += 1
                self.stats["hits"] -= 1
                return None
            for record in records:
                record.ttl = max(0, min(record.ttl - age, remaining))
            return Response(entry["status"], records, remaining if entry["status"] != "NOERROR" or entry.get("negative_ttl", 0) else 0)

    def put(self, key, response, ttl):
        if ttl <= 0:
            return
        with self.lock:
            now = time.time()
            self.data[key] = {"status": response.status, "records": [r.to_dict() for r in response.records], "expires": now + ttl, "stored": now, "negative_ttl": response.negative_ttl}
            self._clean()
            self._save()

    def clear(self):
        with self.lock:
            self.data.clear()
            self.stats = {"hits": 0, "misses": 0, "evictions": 0}
            self._save()

    def entries(self):
        with self.lock:
            self._clean()
            return [{"key": key, "status": value["status"], "remaining_ttl": max(0, int(value["expires"] - time.time())), "records": len(value["records"])} for key, value in sorted(self.data.items())]

    def statistics(self):
        with self.lock:
            self._clean()
            hits, misses = self.stats["hits"], self.stats["misses"]
            return {"entries": len(self.data), **self.stats, "hit_rate": round(hits / (hits + misses), 3) if hits + misses else 0}


class Resolver:
    def __init__(self, servers, timeout, retries, cache=None, tcp=False):
        self.servers = servers
        self.timeout = timeout
        self.retries = retries
        self.cache = cache
        self.tcp = tcp

    def lookup(self, domain, qtype, server=None):
        domain = normalize_domain(domain)
        servers = [server] if server else self.servers
        key = f"{domain}|{qtype}|{','.join(f'{host}:{port}' for host, port in servers)}|{int(self.tcp)}"
        if self.cache:
            cached = self.cache.get(key)
            if cached is not None:
                return cached
        last_error = None
        for _ in range(self.retries):
            for address in servers:
                try:
                    result = query_server(domain, qtype, address, self.timeout, self.tcp)
                    answers = [r for r in result.records if r.section == "answer"]
                    relevant = [r for r in answers if r.type == qtype or r.type == 5]
                    if result.status == "NXDOMAIN" or not relevant:
                        ttl = result.negative_ttl
                    else:
                        ttl = min(r.ttl for r in relevant)
                    if self.cache:
                        self.cache.put(key, result, ttl)
                    return result
                except (OSError, DNSError) as exc:
                    last_error = exc
        raise DNSError(f"All DNS servers failed: {last_error}")

    def resolve(self, domain, qtype, server=None, follow=True):
        current = normalize_domain(domain)
        seen = set()
        for _ in range(11):
            if current in seen:
                raise DNSError("CNAME loop detected")
            seen.add(current)
            response = self.lookup(current, qtype, server)
            if response.status == "NXDOMAIN":
                return response
            answers = [r for r in response.records if r.section == "answer"]
            target = [r for r in answers if r.type == qtype and normalize_domain(r.name) == current]
            if target or qtype == 255 or not follow:
                return Response(response.status, target if target else answers, response.negative_ttl)
            cnames = [r for r in answers if r.type == 5 and normalize_domain(r.name) == current]
            if not cnames:
                return Response(response.status, [], response.negative_ttl)
            current = normalize_domain(str(cnames[0].data))
        raise DNSError("CNAME chain exceeds ten redirects")


def reverse_domain(value):
    address = ipaddress.ip_address(value)
    return address.reverse_pointer


def terminal_safe(value):
    return "".join(c if not unicodedata.category(c).startswith("C") else f"\\u{ord(c):04x}" for c in str(value))


def lunar(value, rgb):
    value = terminal_safe(value)
    if not sys.stdout.isatty() or "NO_COLOR" in os.environ or os.environ.get("TERM") == "dumb":
        return value
    return f"\x1b[38;2;{rgb}m{value}\x1b[0m"


def display(response, json_output, query, qtype):
    if json_output:
        print(json.dumps({"query": query, "type": NAMES.get(qtype, f"TYPE{qtype}"), "status": response.status, "records": [r.to_dict() for r in response.records]}, indent=2))
        return
    width = min(110, shutil.get_terminal_size((90, 24)).columns)
    print(lunar("D N S   A T L A S  /  LUNAR EDITION", "183;167;231"))
    print(lunar("─" * width, "83;105;145"))
    print(lunar(f"{query}  /  {NAMES.get(qtype, qtype)}", "174;215;235"))
    print(lunar(f"{response.status}  |  {len(response.records)} records", "155;210;193" if response.status == "NOERROR" else "235;199;142"))
    for record in response.records:
        data = json.dumps(record.data, ensure_ascii=False) if isinstance(record.data, (dict, list)) else str(record.data)
        print(lunar(f"  {record.name}  ·  {NAMES.get(record.type, record.type)}  ·  TTL {record.ttl}s  ·  {record.section}", "122;155;211"))
        print("    " + terminal_safe(data))
    if not response.records:
        print("  No records")
    print(lunar("─" * width, "83;105;145"))


import base64
import collections
import concurrent.futures
import csv
import datetime
import enum
import functools
import hmac
import io
import logging
import math
import queue
import re
import statistics
import urllib.parse
from contextlib import contextmanager
from dataclasses import field


VERSION = "4.0.0"


class ValidationError(DNSError):
    pass


class TransportError(DNSError):
    pass


class CacheError(DNSError):
    pass


class BatchError(DNSError):
    pass


class ResponseCode(enum.IntEnum):
    NOERROR = 0
    FORMERR = 1
    SERVFAIL = 2
    NXDOMAIN = 3
    NOTIMP = 4
    REFUSED = 5
    YXDOMAIN = 6
    YXRRSET = 7
    NXRRSET = 8
    NOTAUTH = 9
    NOTZONE = 10
    BADVERS = 16


class RecordClass(enum.IntEnum):
    IN = 1
    CH = 3
    HS = 4
    NONE = 254
    ANY = 255


class Section(enum.Enum):
    ANSWER = "answer"
    AUTHORITY = "authority"
    ADDITIONAL = "additional"


@dataclass(frozen=True)
class ServerEndpoint:
    host: str
    port: int = 53

    def __post_init__(self):
        address = ipaddress.ip_address(self.host)
        if not 1 <= self.port <= 65535:
            raise ValidationError("Invalid DNS server port")
        object.__setattr__(self, "host", str(address))

    @property
    def family(self):
        return socket.AF_INET6 if ":" in self.host else socket.AF_INET

    @property
    def label(self):
        if self.family == socket.AF_INET6:
            return f"[{self.host}]:{self.port}"
        return f"{self.host}:{self.port}"

    @classmethod
    def parse(cls, text):
        host, port = server_address(text)
        return cls(host, port)

    def tuple(self):
        return self.host, self.port


@dataclass(frozen=True)
class QuerySpec:
    name: str
    type: int
    qclass: int = 1

    def __post_init__(self):
        object.__setattr__(self, "name", normalize_domain(self.name))
        if not 1 <= self.type <= 65535:
            raise ValidationError("Invalid query type")
        if not 1 <= self.qclass <= 65535:
            raise ValidationError("Invalid query class")

    @property
    def type_name(self):
        return NAMES.get(self.type, f"TYPE{self.type}")

    @property
    def key(self):
        return f"{self.name}|{self.type}|{self.qclass}"


@dataclass
class TransportOptions:
    timeout: float = 3.0
    attempts: int = 2
    tcp_only: bool = False
    edns: bool = True
    edns_payload: int = 1232
    dnssec_ok: bool = False
    recursion_desired: bool = True

    def validate(self):
        if not 0.01 <= self.timeout <= 120:
            raise ValidationError("Timeout outside allowed range")
        if not 1 <= self.attempts <= 20:
            raise ValidationError("Attempts outside allowed range")
        if not 512 <= self.edns_payload <= 4096:
            raise ValidationError("EDNS payload outside allowed range")
        return self


@dataclass
class QueryEvent:
    timestamp: float
    server: str
    name: str
    type: str
    transport: str
    duration_ms: float
    status: str
    bytes_sent: int = 0
    bytes_received: int = 0
    error: str = ""

    def to_dict(self):
        return dict(vars(self))


class EventHistory:
    def __init__(self, limit=1000):
        self.limit = max(1, limit)
        self.lock = threading.RLock()
        self.events = collections.deque(maxlen=self.limit)

    def add(self, event):
        with self.lock:
            self.events.append(event)

    def snapshot(self):
        with self.lock:
            return [event.to_dict() for event in self.events]

    def clear(self):
        with self.lock:
            self.events.clear()

    def summary(self):
        events = self.snapshot()
        latencies = [event["duration_ms"] for event in events]
        statuses = collections.Counter(event["status"] for event in events)
        servers = collections.Counter(event["server"] for event in events)
        return {
            "total": len(events),
            "statuses": dict(statuses),
            "servers": dict(servers),
            "mean_ms": statistics.mean(latencies) if latencies else None,
            "median_ms": statistics.median(latencies) if latencies else None,
            "p95_ms": percentile(latencies, 95) if latencies else None,
            "maximum_ms": max(latencies) if latencies else None,
        }


def percentile(values, percentage):
    if not values:
        return None
    ordered = sorted(values)
    position = (len(ordered) - 1) * percentage / 100
    low = math.floor(position)
    high = math.ceil(position)
    return ordered[low] + (ordered[high] - ordered[low]) * (position - low)


class CounterRegistry:
    def __init__(self):
        self.lock = threading.RLock()
        self.counters = collections.Counter()
        self.samples = collections.defaultdict(lambda: collections.deque(maxlen=10000))

    def increment(self, key, amount=1):
        with self.lock:
            self.counters[key] += amount

    def observe(self, key, value):
        with self.lock:
            self.samples[key].append(float(value))

    def snapshot(self):
        with self.lock:
            return {
                "counters": dict(self.counters),
                "observations": {
                    key: {
                        "count": len(values),
                        "min": min(values),
                        "max": max(values),
                        "mean": statistics.mean(values),
                        "p50": percentile(values, 50),
                        "p95": percentile(values, 95),
                        "p99": percentile(values, 99),
                    }
                    for key, values in self.samples.items() if values
                },
            }

    def reset(self):
        with self.lock:
            self.counters.clear()
            self.samples.clear()


class BinaryReader:
    def __init__(self, data, offset=0, end=None):
        self.data = data
        self.offset = offset
        self.end = len(data) if end is None else min(end, len(data))

    @property
    def remaining(self):
        return self.end - self.offset

    def require(self, size):
        if size < 0 or size > self.remaining:
            raise DNSError("Truncated binary field")

    def take(self, size):
        self.require(size)
        value = self.data[self.offset:self.offset + size]
        self.offset += size
        return value

    def u8(self):
        return self.take(1)[0]

    def u16(self):
        return struct.unpack("!H", self.take(2))[0]

    def u32(self):
        return struct.unpack("!I", self.take(4))[0]

    def name(self):
        name, end = decode_name(self.data, self.offset)
        if end > self.end:
            raise DNSError("DNS name exceeds section boundary")
        self.offset = end
        return name


class BinaryWriter:
    def __init__(self):
        self.parts = bytearray()

    def u8(self, value):
        self.parts.extend(struct.pack("!B", value))
        return self

    def u16(self, value):
        self.parts.extend(struct.pack("!H", value))
        return self

    def u32(self, value):
        self.parts.extend(struct.pack("!I", value))
        return self

    def raw(self, value):
        self.parts.extend(value)
        return self

    def name(self, value):
        self.parts.extend(encode_name(value))
        return self

    def build(self):
        return bytes(self.parts)


@dataclass(frozen=True)
class DNSHeader:
    transaction: int
    flags: int
    questions: int
    answers: int
    authority: int
    additional: int

    @classmethod
    def unpack(cls, packet):
        if len(packet) < 12:
            raise DNSError("DNS packet shorter than header")
        return cls(*struct.unpack_from("!HHHHHH", packet))

    def pack(self):
        return struct.pack(
            "!HHHHHH",
            self.transaction,
            self.flags,
            self.questions,
            self.answers,
            self.authority,
            self.additional,
        )

    @property
    def is_response(self):
        return bool(self.flags & 0x8000)

    @property
    def truncated(self):
        return bool(self.flags & 0x0200)

    @property
    def authenticated_data(self):
        return bool(self.flags & 0x0020)

    @property
    def recursion_available(self):
        return bool(self.flags & 0x0080)

    @property
    def rcode(self):
        return self.flags & 0x000F

    @property
    def opcode(self):
        return (self.flags >> 11) & 0x000F

    def to_dict(self):
        return {
            "transaction": self.transaction,
            "flags": f"0x{self.flags:04x}",
            "questions": self.questions,
            "answers": self.answers,
            "authority": self.authority,
            "additional": self.additional,
            "is_response": self.is_response,
            "truncated": self.truncated,
            "authenticated_data": self.authenticated_data,
            "recursion_available": self.recursion_available,
            "rcode": self.rcode,
            "opcode": self.opcode,
        }


class DNSPacketBuilder:
    def __init__(self, query, options=None):
        self.query = query
        self.options = (options or TransportOptions()).validate()

    def build(self, transaction=None, edns=None):
        if transaction is None:
            transaction = secrets.randbelow(65536)
        if edns is None:
            edns = self.options.edns
        flags = 0x0100 if self.options.recursion_desired else 0
        header = DNSHeader(transaction, flags, 1, 0, 0, int(edns))
        writer = BinaryWriter()
        writer.raw(header.pack())
        writer.name(self.query.name)
        writer.u16(self.query.type)
        writer.u16(self.query.qclass)
        if edns:
            writer.u8(0)
            writer.u16(41)
            writer.u16(self.options.edns_payload)
            writer.u32(0x8000 if self.options.dnssec_ok else 0)
            writer.u16(0)
        return writer.build(), transaction


class DNSPacketInspector:
    def inspect(self, packet):
        header = DNSHeader.unpack(packet)
        reader = BinaryReader(packet, 12)
        questions = []
        for _ in range(header.questions):
            name = reader.name()
            qtype = reader.u16()
            qclass = reader.u16()
            questions.append({
                "name": name,
                "type": NAMES.get(qtype, f"TYPE{qtype}"),
                "class": qclass,
            })
        sections = {}
        for label, count in (
            ("answer", header.answers),
            ("authority", header.authority),
            ("additional", header.additional),
        ):
            records = []
            for _ in range(count):
                name = reader.name()
                rtype = reader.u16()
                rclass = reader.u16()
                ttl = reader.u32()
                length = reader.u16()
                start = reader.offset
                reader.take(length)
                if rtype == 41:
                    data = {"udp_payload": rclass, "flags": ttl}
                else:
                    data = parse_rdata(packet, start, length, rtype)
                records.append({
                    "name": name,
                    "type": NAMES.get(rtype, f"TYPE{rtype}"),
                    "class": rclass,
                    "ttl": ttl,
                    "data": data,
                    "rdlength": length,
                })
            sections[label] = records
        return {
            "header": header.to_dict(),
            "questions": questions,
            "sections": sections,
            "packet_bytes": len(packet),
            "unparsed_bytes": reader.remaining,
        }


class TransportClient:
    def __init__(self, options=None, history=None, metrics=None):
        self.options = (options or TransportOptions()).validate()
        self.history = history or EventHistory()
        self.metrics = metrics or CounterRegistry()

    def _tcp(self, endpoint, packet):
        with socket.socket(endpoint.family, socket.SOCK_STREAM) as sock:
            sock.settimeout(self.options.timeout)
            sock.connect(endpoint.tuple())
            sock.sendall(struct.pack("!H", len(packet)) + packet)
            size = struct.unpack("!H", recv_exact(sock, 2))[0]
            if size < 12:
                raise TransportError("TCP DNS packet too short")
            return recv_exact(sock, size)

    def _udp(self, endpoint, packet):
        with socket.socket(endpoint.family, socket.SOCK_DGRAM) as sock:
            sock.settimeout(self.options.timeout)
            sock.connect(endpoint.tuple())
            sock.send(packet)
            return sock.recv(65535)

    def exchange(self, query, endpoint):
        if not isinstance(endpoint, ServerEndpoint):
            endpoint = ServerEndpoint(*endpoint)
        builder = DNSPacketBuilder(query, self.options)
        last_error = None
        for attempt in range(self.options.attempts):
            edns = self.options.edns
            while True:
                packet, transaction = builder.build(edns=edns)
                mode = "tcp" if self.options.tcp_only else "udp"
                started = time.monotonic()
                response = b""
                try:
                    if self.options.tcp_only:
                        response = self._tcp(endpoint, packet)
                    else:
                        try:
                            response = self._udp(endpoint, packet)
                        except socket.timeout:
                            mode = "tcp"
                            response = self._tcp(endpoint, packet)
                        else:
                            if DNSHeader.unpack(response).truncated:
                                mode = "tcp"
                                response = self._tcp(endpoint, packet)
                    result = parse_response(
                        response,
                        transaction,
                        query.name,
                        query.type,
                    )
                    elapsed = (time.monotonic() - started) * 1000
                    self._record(query, endpoint, mode, elapsed, result.status, len(packet), len(response))
                    return result
                except DNSResponseError as exc:
                    if edns and exc.code in (1, 4):
                        edns = False
                        continue
                    last_error = exc
                    self._failure(query, endpoint, mode, started, exc)
                    break
                except (OSError, DNSError) as exc:
                    last_error = exc
                    self._failure(query, endpoint, mode, started, exc)
                    break
            if attempt + 1 < self.options.attempts:
                time.sleep(min(0.1 * (2 ** attempt), 1.0))
        raise TransportError(f"Server {endpoint.label} failed: {last_error}")

    def _record(self, query, endpoint, mode, elapsed, status, sent, received):
        self.metrics.increment("queries")
        self.metrics.increment(f"status_{status.lower()}")
        self.metrics.observe("latency_ms", elapsed)
        self.metrics.increment("bytes_sent", sent)
        self.metrics.increment("bytes_received", received)
        self.history.add(QueryEvent(
            time.time(),
            endpoint.label,
            query.name,
            query.type_name,
            mode,
            elapsed,
            status,
            sent,
            received,
        ))

    def _failure(self, query, endpoint, mode, started, error):
        elapsed = (time.monotonic() - started) * 1000
        self.metrics.increment("failures")
        self.history.add(QueryEvent(
            time.time(),
            endpoint.label,
            query.name,
            query.type_name,
            mode,
            elapsed,
            "ERROR",
            error=str(error),
        ))


@dataclass
class CachePolicy:
    max_entries: int = 1000
    min_ttl: int = 0
    max_ttl: int = 86400
    negative_max_ttl: int = 300
    persistence: bool = True

    def validate(self):
        if self.max_entries < 1:
            raise ValidationError("Cache size must be positive")
        if self.min_ttl < 0:
            raise ValidationError("Minimum TTL cannot be negative")
        if self.max_ttl < self.min_ttl:
            raise ValidationError("Maximum TTL below minimum TTL")
        if self.negative_max_ttl < 0:
            raise ValidationError("Negative TTL cannot be negative")
        return self

    def clamp(self, ttl, negative=False):
        if ttl <= 0:
            return 0
        limit = self.negative_max_ttl if negative else self.max_ttl
        return min(int(ttl), limit)


class CacheAuditor:
    def __init__(self, cache):
        self.cache = cache

    def audit(self):
        findings = []
        now = time.time()
        with self.cache.lock:
            for key, entry in self.cache.data.items():
                if not isinstance(entry, dict):
                    findings.append({"key": key, "problem": "not_an_object"})
                    continue
                if entry.get("status") not in ("NOERROR", "NXDOMAIN"):
                    findings.append({"key": key, "problem": "invalid_status"})
                if not isinstance(entry.get("records"), list):
                    findings.append({"key": key, "problem": "invalid_records"})
                if not isinstance(entry.get("expires"), (int, float)):
                    findings.append({"key": key, "problem": "invalid_expiration"})
                elif entry["expires"] <= now:
                    findings.append({"key": key, "problem": "expired"})
                if isinstance(entry.get("stored"), (int, float)):
                    if entry["stored"] > now + 60:
                        findings.append({"key": key, "problem": "future_timestamp"})
        return {
            "checked": len(self.cache.data),
            "findings": findings,
            "healthy": not findings,
        }


class CacheArchive:
    FORMAT = "dns-cache-tool-archive-v1"

    def __init__(self, cache):
        self.cache = cache

    def export(self, filename):
        with self.cache.lock:
            self.cache._clean()
            payload = {
                "format": self.FORMAT,
                "created": time.time(),
                "entries": self.cache.data,
            }
        atomic_write_json(filename, payload)
        return len(payload["entries"])

    def import_file(self, filename, merge=False):
        payload = json.loads(Path(filename).read_text(encoding="utf-8"))
        if not isinstance(payload, dict) or payload.get("format") != self.FORMAT:
            raise CacheError("Unsupported cache archive format")
        entries = payload.get("entries")
        if not isinstance(entries, dict):
            raise CacheError("Archive entries must be an object")
        now = time.time()
        validated = {}
        for key, entry in entries.items():
            if not isinstance(key, str) or not isinstance(entry, dict):
                continue
            if entry.get("status") not in ("NOERROR", "NXDOMAIN"):
                continue
            if not isinstance(entry.get("records"), list):
                continue
            expires = entry.get("expires")
            if not isinstance(expires, (int, float)) or not now < expires < now + 31536000:
                continue
            validated[key] = entry
        with self.cache.lock:
            if not merge:
                self.cache.data.clear()
            self.cache.data.update(validated)
            self.cache._clean()
            self.cache._save()
        return len(validated)


def atomic_write_json(filename, payload):
    path = Path(filename).expanduser()
    path.parent.mkdir(parents=True, exist_ok=True)
    temp_path = None
    try:
        with tempfile.NamedTemporaryFile(
            "w",
            encoding="utf-8",
            dir=path.parent,
            prefix=".dns-export-",
            delete=False,
        ) as stream:
            temp_path = stream.name
            os.chmod(temp_path, 0o600)
            json.dump(payload, stream, indent=2, ensure_ascii=False)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temp_path, path)
    finally:
        if temp_path and os.path.exists(temp_path):
            os.unlink(temp_path)


class ResolverPolicy:
    def __init__(self, allow_private=True, block_names=None, allow_names=None):
        self.allow_private = allow_private
        self.block_names = [normalize_domain(value) for value in (block_names or [])]
        self.allow_names = [normalize_domain(value) for value in (allow_names or [])]

    def _matches(self, name, suffix):
        return name == suffix or name.endswith("." + suffix)

    def validate_name(self, name):
        normalized = normalize_domain(name)
        if self.allow_names and not any(self._matches(normalized, item) for item in self.allow_names):
            raise ValidationError("DNS name outside allowlist")
        if any(self._matches(normalized, item) for item in self.block_names):
            raise ValidationError("DNS name blocked by policy")
        return normalized

    def validate_answer(self, response):
        if self.allow_private:
            return response
        for record in response.records:
            if record.type not in (1, 28):
                continue
            address = ipaddress.ip_address(record.data)
            if not address.is_global:
                raise ValidationError("Non-global DNS address blocked by policy")
        return response


class AdvancedResolver:
    def __init__(self, servers, options=None, cache=None, policy=None, history=None, metrics=None):
        self.servers = [endpoint if isinstance(endpoint, ServerEndpoint) else ServerEndpoint(*endpoint) for endpoint in servers]
        if not self.servers:
            raise ValidationError("At least one DNS server is required")
        self.options = (options or TransportOptions()).validate()
        self.cache = cache
        self.policy = policy or ResolverPolicy()
        self.history = history or EventHistory()
        self.metrics = metrics or CounterRegistry()
        self.client = TransportClient(self.options, self.history, self.metrics)
        self.cache_policy = CachePolicy()

    def cache_key(self, query, server=None):
        servers = [server] if server else self.servers
        identity = ",".join(endpoint.label for endpoint in servers)
        return f"v3|{query.key}|{identity}|{int(self.options.tcp_only)}|{int(self.options.dnssec_ok)}"

    def lookup(self, name, rtype, server=None, fresh=False):
        normalized = self.policy.validate_name(name)
        query = QuerySpec(normalized, rtype)
        endpoint = server
        if endpoint is not None and not isinstance(endpoint, ServerEndpoint):
            endpoint = ServerEndpoint(*endpoint)
        key = self.cache_key(query, endpoint)
        if self.cache and not fresh:
            cached = self.cache.get(key)
            if cached is not None:
                self.metrics.increment("cache_hits")
                return self.policy.validate_answer(cached)
            self.metrics.increment("cache_misses")
        last_error = None
        for target in ([endpoint] if endpoint else self.servers):
            try:
                result = self.client.exchange(query, target)
                result = self.policy.validate_answer(result)
                if self.cache and not fresh:
                    ttl = self._cache_ttl(query, result)
                    ttl = self.cache_policy.clamp(ttl, result.status == "NXDOMAIN" or not any(r.section == "answer" for r in result.records))
                    ttl = min([ttl] + [r.ttl for r in result.records])
                    if ttl > 0:
                        self.cache.put(key, result, ttl)
                return result
            except (DNSError, OSError) as exc:
                last_error = exc
                self.metrics.increment("server_failover")
        raise DNSError(f"All configured DNS servers failed: {last_error}")

    def _cache_ttl(self, query, response):
        if response.status == "NXDOMAIN":
            return max(0, response.negative_ttl)
        answers = [record for record in response.records if record.section == "answer"]
        chain = {query.name}
        selected = []
        for _ in range(11):
            changed = False
            for record in answers:
                owner = normalize_domain(record.name)
                if owner not in chain:
                    continue
                if record.type == query.type or record.type == 5:
                    if record not in selected:
                        selected.append(record)
                if record.type == 5:
                    target = normalize_domain(str(record.data))
                    if target not in chain:
                        chain.add(target)
                        changed = True
            if not changed:
                break
        if selected:
            return min(record.ttl for record in selected)
        return max(0, response.negative_ttl)

    def resolve(self, name, rtype, server=None, follow=True, max_depth=10, fresh=False):
        current = self.policy.validate_name(name)
        visited = set()
        chain_records = []
        for depth in range(max_depth + 1):
            if current in visited:
                raise DNSError("CNAME loop detected")
            visited.add(current)
            response = self.lookup(current, rtype, server, fresh=fresh)
            if response.status == "NXDOMAIN":
                return Response(response.status, chain_records, response.negative_ttl)
            answers = [record for record in response.records if record.section == "answer"]
            for record in answers:
                if record.type == 5 and normalize_domain(record.name) in visited:
                    if record not in chain_records:
                        chain_records.append(record)
            matching = [record for record in answers if record.type == rtype and normalize_domain(record.name) == current]
            if matching:
                return Response(response.status, chain_records + [r for r in matching if r not in chain_records], response.negative_ttl)
            if rtype == 255 or not follow:
                return Response(response.status, chain_records + [r for r in answers if r not in chain_records], response.negative_ttl)
            cname = next((record for record in answers if record.type == 5 and normalize_domain(record.name) == current), None)
            if cname is None:
                return Response(response.status, chain_records, response.negative_ttl)
            current = self.policy.validate_name(str(cname.data))
        raise DNSError("CNAME redirect limit exceeded")


@dataclass
class BatchItem:
    name: str
    type: int
    server: str = ""
    label: str = ""

    @classmethod
    def parse(cls, text, default_type=1):
        pieces = text.strip().split()
        if not pieces:
            raise BatchError("Empty batch query")
        name = normalize_domain(pieces[0])
        rtype = default_type
        if len(pieces) >= 2:
            rtype = parse_type(pieces[1])
        if len(pieces) > 3:
            raise BatchError("Batch line accepts name, type, and server")
        server = pieces[2] if len(pieces) == 3 else ""
        if server:
            ServerEndpoint.parse(server)
        return cls(name, rtype, server)


class BatchRunner:
    def __init__(self, resolver, workers=4):
        self.resolver = resolver
        self.workers = max(1, min(int(workers), 64))

    def execute(self, items):
        items = list(items)
        results = [None] * len(items)
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.workers) as pool:
            futures = {
                pool.submit(self._one, item): index
                for index, item in enumerate(items)
            }
            for future in concurrent.futures.as_completed(futures):
                index = futures[future]
                results[index] = future.result()
        return results

    def _one(self, item):
        started = time.monotonic()
        try:
            server = ServerEndpoint.parse(item.server) if item.server else None
            response = self.resolver.resolve(item.name, item.type, server)
            return {
                "query": item.name,
                "type": NAMES.get(item.type, f"TYPE{item.type}"),
                "status": response.status,
                "duration_ms": round((time.monotonic() - started) * 1000, 3),
                "records": [record.to_dict() for record in response.records],
            }
        except (OSError, DNSError, ValueError) as exc:
            return {
                "query": item.name,
                "type": NAMES.get(item.type, f"TYPE{item.type}"),
                "status": "ERROR",
                "duration_ms": round((time.monotonic() - started) * 1000, 3),
                "error": str(exc),
                "records": [],
            }


class ServerComparator:
    def __init__(self, resolver, workers=4):
        self.resolver = resolver
        self.workers = workers

    def compare(self, name, rtype, servers=None):
        endpoints = servers or self.resolver.servers
        items = [BatchItem(name, rtype, endpoint.label) for endpoint in endpoints]
        results = BatchRunner(self.resolver, self.workers).execute(items)
        signatures = []
        for result in results:
            signature = canonical_response(result)
            signatures.append(signature)
        return {
            "query": name,
            "type": NAMES.get(rtype, f"TYPE{rtype}"),
            "agreement": bool(results) and all(r["status"] != "ERROR" for r in results) and len(set(signatures)) == 1,
            "servers": [
                {"server": endpoint.label, **result}
                for endpoint, result in zip(endpoints, results)
            ],
        }


def canonical_response(result):
    records = [
        (record["name"].lower(), record["type_code"], json.dumps(record["data"], sort_keys=True))
        for record in result.get("records", [])
        if record.get("section") == "answer"
    ]
    return result["status"], tuple(sorted(records))


class BenchmarkRunner:
    def __init__(self, resolver, concurrency=4):
        self.resolver = resolver
        self.concurrency = max(1, min(int(concurrency), 64))

    def run(self, name, rtype, count=10, uncached=False):
        if not 1 <= count <= 10000:
            raise ValidationError("Benchmark count must be between 1 and 10000")
        if uncached:
            original = self.resolver.cache
            self.resolver.cache = None
        else:
            original = None
        try:
            items = [BatchItem(name, rtype) for _ in range(count)]
            started = time.monotonic()
            results = BatchRunner(self.resolver, self.concurrency).execute(items)
            total = time.monotonic() - started
        finally:
            if uncached:
                self.resolver.cache = original
        successful = [result for result in results if result["status"] != "ERROR"]
        times = [result["duration_ms"] for result in results]
        return {
            "query": name,
            "type": NAMES.get(rtype, f"TYPE{rtype}"),
            "count": count,
            "success": len(successful),
            "failed": count - len(successful),
            "total_seconds": round(total, 3),
            "queries_per_second": round(count / total, 2) if total else None,
            "mean_ms": round(statistics.mean(times), 3),
            "median_ms": round(statistics.median(times), 3),
            "p95_ms": round(percentile(times, 95), 3),
            "p99_ms": round(percentile(times, 99), 3),
            "min_ms": round(min(times), 3),
            "max_ms": round(max(times), 3),
        }


class DNSReport:
    def __init__(self, resolver):
        self.resolver = resolver

    def generate(self, domain, types=None):
        types = types or [1, 28, 15, 2, 6, 16, 257]
        items = [BatchItem(domain, rtype) for rtype in types]
        results = BatchRunner(self.resolver).execute(items)
        counts = collections.Counter(result["status"] for result in results)
        return {
            "domain": normalize_domain(domain),
            "generated_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "summary": {
                "queries": len(results),
                "statuses": dict(counts),
                "records": sum(len(result["records"]) for result in results),
            },
            "results": results,
            "metrics": self.resolver.metrics.snapshot(),
        }


class ResponseFormatter:
    @staticmethod
    def json(data):
        return json.dumps(data, indent=2, ensure_ascii=False, sort_keys=True)

    @staticmethod
    def ndjson(rows):
        return "\n".join(json.dumps(row, ensure_ascii=False, sort_keys=True) for row in rows)

    @staticmethod
    def csv(rows):
        rows = list(rows)
        if not rows:
            return ""
        columns = sorted({key for row in rows for key in row})
        stream = io.StringIO()
        writer = csv.DictWriter(stream, fieldnames=columns)
        writer.writeheader()
        for row in rows:
            writer.writerow({key: serialize_cell(value) for key, value in row.items()})
        return stream.getvalue().rstrip("\n")

    @staticmethod
    def table(rows, columns=None):
        rows = list(rows)
        if not rows:
            return "No results"
        if columns is None:
            columns = list(rows[0])
        widths = {
            key: max(len(key), *(len(serialize_cell(row.get(key, ""))) for row in rows))
            for key in columns
        }
        header = "  ".join(key.ljust(widths[key]) for key in columns)
        separator = "  ".join("-" * widths[key] for key in columns)
        body = [
            "  ".join(serialize_cell(row.get(key, "")).ljust(widths[key]) for key in columns)
            for row in rows
        ]
        return "\n".join([header, separator, *body])


def serialize_cell(value):
    if isinstance(value, (dict, list, tuple)):
        return json.dumps(value, ensure_ascii=False, sort_keys=True)
    if value is None:
        return ""
    return str(value)


def parse_type(text):
    upper = str(text).upper()
    if upper in TYPES:
        return TYPES[upper]
    if upper.startswith("TYPE") and upper[4:].isdigit():
        value = int(upper[4:])
        if 1 <= value <= 65535:
            return value
    if upper.isdigit() and 1 <= int(upper) <= 65535:
        return int(upper)
    raise ValidationError(f"Unknown DNS record type: {text}")


def read_batch_file(filename, default_type=1, max_queries=10000):
    items = []
    with open(filename, encoding="utf-8") as stream:
        for line_number, line in enumerate(stream, 1):
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            try:
                items.append(BatchItem.parse(stripped, default_type))
            except (ValueError, DNSError) as exc:
                raise BatchError(f"Line {line_number}: {exc}") from exc
            if len(items) > max_queries:
                raise BatchError("Batch file exceeds query limit")
    return items


class Configuration:
    DEFAULTS = {
        "servers": DEFAULT_SERVERS,
        "timeout": 3.0,
        "retries": 2,
        "tcp": False,
        "edns": True,
        "edns_payload": 1232,
        "dnssec_ok": False,
        "cache_size": 1000,
        "cache_max_ttl": 86400,
        "negative_max_ttl": 300,
        "allow_private": True,
        "block_names": [],
        "allow_names": [],
    }

    def __init__(self, data=None):
        self.data = dict(self.DEFAULTS)
        if data:
            unknown = set(data) - set(self.DEFAULTS)
            if unknown:
                raise ValidationError(f"Unknown configuration keys: {', '.join(sorted(unknown))}")
            self.data.update(data)
        self.validate()

    @classmethod
    def from_file(cls, filename):
        if not filename:
            return cls()
        content = json.loads(Path(filename).read_text(encoding="utf-8"))
        if not isinstance(content, dict):
            raise ValidationError("Configuration must be an object")
        return cls(content)

    def validate(self):
        if not isinstance(self.data["servers"], list) or not self.data["servers"]:
            raise ValidationError("At least one server required")
        self.endpoints()
        self.options().validate()
        if int(self.data["cache_size"]) < 1:
            raise ValidationError("Cache size must be positive")
        self.policy()
        return self

    def endpoints(self):
        result = []
        for item in self.data["servers"]:
            if isinstance(item, dict):
                result.append(ServerEndpoint(str(item["ip"]), int(item.get("port", 53))))
            else:
                result.append(ServerEndpoint.parse(str(item)))
        return result

    def options(self):
        return TransportOptions(
            timeout=float(self.data["timeout"]),
            attempts=int(self.data["retries"]),
            tcp_only=bool(self.data["tcp"]),
            edns=bool(self.data["edns"]),
            edns_payload=int(self.data["edns_payload"]),
            dnssec_ok=bool(self.data["dnssec_ok"]),
        )

    def policy(self):
        return ResolverPolicy(
            allow_private=bool(self.data["allow_private"]),
            block_names=self.data["block_names"],
            allow_names=self.data["allow_names"],
        )

    def to_dict(self):
        return dict(self.data)


class HealthChecker:
    def __init__(self, resolver):
        self.resolver = resolver

    def check(self, domain="example.com", rtype=1):
        endpoints = self.resolver.servers
        results = []
        for endpoint in endpoints:
            started = time.monotonic()
            try:
                response = self.resolver.lookup(domain, rtype, endpoint, fresh=True)
                results.append({
                    "server": endpoint.label,
                    "healthy": True,
                    "status": response.status,
                    "duration_ms": round((time.monotonic() - started) * 1000, 3),
                })
            except (OSError, DNSError) as exc:
                results.append({
                    "server": endpoint.label,
                    "healthy": False,
                    "error": str(exc),
                    "duration_ms": round((time.monotonic() - started) * 1000, 3),
                })
        return {
            "checked_at": time.time(),
            "domain": domain,
            "healthy": sum(item["healthy"] for item in results),
            "total": len(results),
            "servers": results,
        }


class DNSWatcher:
    def __init__(self, resolver, interval=5.0, iterations=0):
        if interval < 0.1:
            raise ValidationError("Watch interval must be at least 0.1 seconds")
        if iterations < 0:
            raise ValidationError("Iterations cannot be negative")
        self.resolver = resolver
        self.interval = interval
        self.iterations = iterations

    def watch(self, domain, rtype, on_event):
        previous = None
        count = 0
        while not self.iterations or count < self.iterations:
            started = time.monotonic()
            try:
                response = self.resolver.resolve(domain, rtype, fresh=True)
                current = canonical_response({
                    "status": response.status,
                    "records": [record.to_dict() for record in response.records],
                })
                if current != previous:
                    on_event({
                        "timestamp": time.time(),
                        "event": "initial" if previous is None else "changed",
                        "query": domain,
                        "type": NAMES.get(rtype, f"TYPE{rtype}"),
                        "status": response.status,
                        "records": [record.to_dict() for record in response.records],
                    })
                previous = current
            except (OSError, DNSError) as exc:
                on_event({
                    "timestamp": time.time(),
                    "event": "error",
                    "query": domain,
                    "error": str(exc),
                })
            count += 1
            delay = self.interval - (time.monotonic() - started)
            if delay > 0 and (not self.iterations or count < self.iterations):
                time.sleep(delay)


class RecordAnalyzer:
    def __init__(self, records):
        self.records = list(records)

    def by_type(self):
        groups = collections.defaultdict(list)
        for record in self.records:
            groups[NAMES.get(record.type, f"TYPE{record.type}")].append(record.to_dict())
        return dict(groups)

    def by_section(self):
        groups = collections.defaultdict(list)
        for record in self.records:
            groups[record.section].append(record.to_dict())
        return dict(groups)

    def ttl_statistics(self):
        ttls = [record.ttl for record in self.records]
        if not ttls:
            return {"count": 0}
        return {
            "count": len(ttls),
            "minimum": min(ttls),
            "maximum": max(ttls),
            "mean": statistics.mean(ttls),
            "median": statistics.median(ttls),
            "p95": percentile(ttls, 95),
        }

    def address_summary(self):
        ipv4 = []
        ipv6 = []
        for record in self.records:
            if record.type not in (1, 28):
                continue
            try:
                address = ipaddress.ip_address(record.data)
            except ValueError:
                continue
            if address.version == 4:
                ipv4.append(str(address))
            else:
                ipv6.append(str(address))
        return {
            "ipv4": sorted(set(ipv4)),
            "ipv6": sorted(set(ipv6)),
            "total": len(ipv4) + len(ipv6),
        }

    def analyze(self):
        return {
            "records": len(self.records),
            "types": {key: len(value) for key, value in self.by_type().items()},
            "sections": {key: len(value) for key, value in self.by_section().items()},
            "ttl": self.ttl_statistics(),
            "addresses": self.address_summary(),
        }


class DomainInspector:
    def __init__(self, resolver):
        self.resolver = resolver

    def inspect(self, name):
        domain = normalize_domain(name)
        types = [1, 28, 2, 5, 6, 15, 16, 33, 43, 48, 257]
        report = DNSReport(self.resolver).generate(domain, types)
        all_records = []
        for result in report["results"]:
            for raw in result["records"]:
                all_records.append(Record.from_dict(raw))
        report["analysis"] = RecordAnalyzer(all_records).analyze()
        report["nameservers"] = sorted({
            record.data
            for record in all_records
            if record.type == 2 and isinstance(record.data, str)
        })
        report["mail_exchangers"] = sorted(
            [record.data for record in all_records if record.type == 15 and isinstance(record.data, dict)],
            key=lambda item: (item.get("preference", 0), item.get("exchange", "")),
        )
        return report


class DiagnosticSuite:
    def __init__(self, resolver):
        self.resolver = resolver

    def run(self, domain="example.com"):
        checks = []
        checks.append(self._check_server_configuration())
        checks.append(self._check_cache())
        checks.append(self._check_name_encoding(domain))
        checks.append(self._check_dns(domain))
        return {
            "version": VERSION,
            "timestamp": time.time(),
            "passed": sum(item["ok"] for item in checks),
            "failed": sum(not item["ok"] for item in checks),
            "checks": checks,
        }

    def _check_server_configuration(self):
        try:
            servers = [endpoint.label for endpoint in self.resolver.servers]
            return {"name": "servers", "ok": bool(servers), "details": servers}
        except (ValueError, DNSError) as exc:
            return {"name": "servers", "ok": False, "error": str(exc)}

    def _check_cache(self):
        if self.resolver.cache is None:
            return {"name": "cache", "ok": True, "details": "disabled"}
        result = CacheAuditor(self.resolver.cache).audit()
        return {"name": "cache", "ok": result["healthy"], "details": result}

    def _check_name_encoding(self, domain):
        try:
            encoded = encode_name(domain)
            decoded, offset = decode_name(encoded, 0)
            ok = decoded == normalize_domain(domain) and offset == len(encoded)
            return {"name": "name_encoding", "ok": ok, "details": decoded}
        except (ValueError, DNSError) as exc:
            return {"name": "name_encoding", "ok": False, "error": str(exc)}

    def _check_dns(self, domain):
        started = time.monotonic()
        try:
            result = self.resolver.resolve(domain, 1)
            return {
                "name": "dns_query",
                "ok": result.status == "NOERROR",
                "status": result.status,
                "duration_ms": round((time.monotonic() - started) * 1000, 3),
            }
        except (OSError, DNSError) as exc:
            return {"name": "dns_query", "ok": False, "error": str(exc)}


class JSONLinesLogger:
    def __init__(self, filename):
        self.filename = Path(filename).expanduser()
        self.lock = threading.RLock()

    def write(self, event):
        self.filename.parent.mkdir(parents=True, exist_ok=True)
        line = json.dumps(event, ensure_ascii=False, sort_keys=True)
        with self.lock:
            with self.filename.open("a", encoding="utf-8") as stream:
                stream.write(line + "\n")

    def read(self, limit=1000):
        events = collections.deque(maxlen=limit)
        try:
            with self.filename.open(encoding="utf-8") as stream:
                for line in stream:
                    try:
                        events.append(json.loads(line))
                    except json.JSONDecodeError:
                        continue
        except FileNotFoundError:
            pass
        return list(events)


class QueryJournal:
    def __init__(self, logger):
        self.logger = logger

    def record(self, query, response=None, error=None, duration=None):
        event = {
            "timestamp": time.time(),
            "query": query.name,
            "type": query.type_name,
            "duration_ms": duration,
            "status": response.status if response else "ERROR",
            "records": [record.to_dict() for record in response.records] if response else [],
            "error": str(error) if error else "",
        }
        self.logger.write(event)
        return event


class QuerySession:
    def __init__(self, resolver, journal=None):
        self.resolver = resolver
        self.journal = journal

    def execute(self, domain, rtype, server=None, follow=True):
        query = QuerySpec(domain, rtype)
        started = time.monotonic()
        try:
            response = self.resolver.resolve(query.name, query.type, server, follow=follow)
        except Exception as exc:
            if self.journal:
                self.journal.record(query, error=exc, duration=(time.monotonic() - started) * 1000)
            raise
        if self.journal:
            self.journal.record(query, response=response, duration=(time.monotonic() - started) * 1000)
        return response


class SnapshotComparator:
    @staticmethod
    def compare(before, after):
        first = SnapshotComparator._index(before)
        second = SnapshotComparator._index(after)
        keys_first = set(first)
        keys_second = set(second)
        return {
            "added": [second[key] for key in sorted(keys_second - keys_first)],
            "removed": [first[key] for key in sorted(keys_first - keys_second)],
            "unchanged": len(keys_first & keys_second),
        }

    @staticmethod
    def _index(records):
        index = {}
        for record in records:
            if isinstance(record, Record):
                record = record.to_dict()
            key = (
                record.get("name", "").lower(),
                record.get("type_code", 0),
                json.dumps(record.get("data"), sort_keys=True),
            )
            index[key] = record
        return index


class RecordFilter:
    def __init__(self, rtype=None, section=None, owner=None, min_ttl=None):
        self.rtype = rtype
        self.section = section
        self.owner = normalize_domain(owner) if owner else None
        self.min_ttl = min_ttl

    def match(self, record):
        if self.rtype is not None and record.type != self.rtype:
            return False
        if self.section is not None and record.section != self.section:
            return False
        if self.owner is not None and normalize_domain(record.name) != self.owner:
            return False
        if self.min_ttl is not None and record.ttl < self.min_ttl:
            return False
        return True

    def apply(self, records):
        return [record for record in records if self.match(record)]


class CacheMaintenance:
    def __init__(self, cache):
        self.cache = cache

    def prune(self):
        with self.cache.lock:
            before = len(self.cache.data)
            self.cache._clean()
            after = len(self.cache.data)
            if before != after:
                self.cache._save()
            return {"before": before, "after": after, "removed": before - after}

    def delete_matching(self, substring):
        if not substring:
            raise ValidationError("Deletion filter cannot be empty")
        with self.cache.lock:
            keys = [key for key in self.cache.data if substring in key]
            for key in keys:
                del self.cache.data[key]
            if keys:
                self.cache._save()
            return {"deleted": len(keys), "keys": keys}

    def summary(self):
        with self.cache.lock:
            self.cache._clean()
            expirations = [entry["expires"] for entry in self.cache.data.values()]
            now = time.time()
            return {
                "entries": len(self.cache.data),
                "earliest_expiration_seconds": min(expirations) - now if expirations else None,
                "latest_expiration_seconds": max(expirations) - now if expirations else None,
                "status_counts": dict(collections.Counter(
                    entry.get("status", "UNKNOWN") for entry in self.cache.data.values()
                )),
                "statistics": self.cache.statistics(),
            }


class NameValidator:
    @staticmethod
    def validate(name):
        normalized = normalize_domain(name)
        labels = [] if normalized == "." else normalized.split(".")
        return {
            "original": name,
            "normalized": normalized,
            "labels": labels,
            "label_count": len(labels),
            "wire_length": len(encode_name(normalized)),
            "ascii_length": len(normalized),
            "internationalized": normalize_domain(name) != name.lower().removesuffix(".") if name != "." else False,
        }

    @staticmethod
    def validate_many(names):
        result = []
        for name in names:
            try:
                result.append({"valid": True, **NameValidator.validate(name)})
            except ValueError as exc:
                result.append({"valid": False, "original": name, "error": str(exc)})
        return result


class AddressAnalyzer:
    @staticmethod
    def analyze(address):
        ip = ipaddress.ip_address(address)
        return {
            "address": str(ip),
            "version": ip.version,
            "reverse_pointer": ip.reverse_pointer,
            "global": ip.is_global,
            "private": ip.is_private,
            "loopback": ip.is_loopback,
            "link_local": ip.is_link_local,
            "multicast": ip.is_multicast,
            "reserved": ip.is_reserved,
            "unspecified": ip.is_unspecified,
            "packed_hex": ip.packed.hex(),
        }


class LocalResolverConfiguration:
    @staticmethod
    def read_resolv_conf(filename="/etc/resolv.conf"):
        result = {"nameservers": [], "search": [], "options": [], "domain": None}
        with open(filename, encoding="utf-8") as stream:
            for line in stream:
                content = line.split("#", 1)[0].strip()
                if not content:
                    continue
                parts = content.split()
                if parts[0] == "nameserver" and len(parts) > 1:
                    try:
                        result["nameservers"].append(str(ipaddress.ip_address(parts[1])))
                    except ValueError:
                        continue
                elif parts[0] == "search":
                    result["search"].extend(parts[1:])
                elif parts[0] == "domain" and len(parts) > 1:
                    result["domain"] = parts[1]
                elif parts[0] == "options":
                    result["options"].extend(parts[1:])
        return result


class HostsFileInspector:
    @staticmethod
    def read(filename="/etc/hosts"):
        entries = []
        with open(filename, encoding="utf-8") as stream:
            for number, line in enumerate(stream, 1):
                content = line.split("#", 1)[0].strip()
                if not content:
                    continue
                parts = content.split()
                if len(parts) < 2:
                    continue
                try:
                    address = str(ipaddress.ip_address(parts[0]))
                except ValueError:
                    continue
                entries.append({"line": number, "address": address, "names": parts[1:]})
        return entries


class EnvironmentInspector:
    @staticmethod
    def inspect():
        result = {
            "python": sys.version.split()[0],
            "platform": sys.platform,
            "hostname": socket.gethostname(),
            "pid": os.getpid(),
            "cwd": os.getcwd(),
            "cache_directory": str(Path.home() / ".cache" / "dns_cache_tool"),
            "version": VERSION,
        }
        try:
            result["resolv_conf"] = LocalResolverConfiguration.read_resolv_conf()
        except OSError as exc:
            result["resolv_conf_error"] = str(exc)
        try:
            result["hosts_count"] = len(HostsFileInspector.read())
        except OSError as exc:
            result["hosts_error"] = str(exc)
        return result


class ExportManager:
    @staticmethod
    def save(filename, data, format_name="json"):
        if format_name == "json":
            atomic_write_json(filename, data)
            return
        if format_name == "ndjson":
            content = ResponseFormatter.ndjson(data if isinstance(data, list) else [data])
        elif format_name == "csv":
            content = ResponseFormatter.csv(data if isinstance(data, list) else [data])
        elif format_name == "text":
            content = str(data)
        else:
            raise ValidationError(f"Unsupported export format: {format_name}")
        path = Path(filename).expanduser()
        path.parent.mkdir(parents=True, exist_ok=True)
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(
                "w",
                encoding="utf-8",
                dir=path.parent,
                delete=False,
            ) as stream:
                temporary = stream.name
                os.chmod(temporary, 0o600)
                stream.write(content)
                stream.write("\n")
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(temporary, path)
        finally:
            if temporary and os.path.exists(temporary):
                os.unlink(temporary)


class StructuredPrinter:
    def __init__(self, format_name="json"):
        self.format_name = format_name

    def render(self, data):
        if self.format_name == "json":
            return ResponseFormatter.json(data)
        if self.format_name == "ndjson":
            if isinstance(data, list):
                return ResponseFormatter.ndjson(data)
            return ResponseFormatter.ndjson([data])
        if self.format_name == "csv":
            if isinstance(data, list):
                return ResponseFormatter.csv(data)
            return ResponseFormatter.csv([data])
        if isinstance(data, list) and all(isinstance(row, dict) for row in data):
            return ResponseFormatter.table(data)
        if isinstance(data, dict):
            return "\n".join(f"{key}: {serialize_cell(value)}" for key, value in data.items())
        return str(data)

    def print(self, data):
        if self.format_name == "text":
            print(lunar("D N S   A T L A S  /  LUNAR EDITION", "183;167;231"))
            print("\n".join(terminal_safe(line) for line in self.render(data).split("\n")))
        else:
            print(self.render(data))


class ConfigurationTemplate:
    @staticmethod
    def create():
        return {
            "servers": ["1.1.1.1", "8.8.8.8", "9.9.9.9"],
            "timeout": 3.0,
            "retries": 2,
            "tcp": False,
            "edns": True,
            "edns_payload": 1232,
            "dnssec_ok": False,
            "cache_size": 1000,
            "cache_max_ttl": 86400,
            "negative_max_ttl": 300,
            "allow_private": True,
            "block_names": [],
            "allow_names": [],
        }


class SystemSummary:
    @staticmethod
    def build(resolver):
        return {
            "version": VERSION,
            "servers": [server.label for server in resolver.servers],
            "transport": vars(resolver.options),
            "cache": resolver.cache.statistics() if resolver.cache else {"enabled": False},
            "metrics": resolver.metrics.snapshot(),
            "history": resolver.history.summary(),
            "environment": EnvironmentInspector.inspect(),
        }


class Application:
    def __init__(self):
        self.parser = self._parser()

    def _parser(self):
        parser = argparse.ArgumentParser(description="DNS Cache Tool v3: advanced DNS diagnostics")
        parser.add_argument("query", nargs="?")
        parser.add_argument("-t", "--type", default="A")
        parser.add_argument("-s", "--server")
        parser.add_argument("--config")
        parser.add_argument("--cache-file", default=str(Path.home() / ".cache" / "dns_cache_tool" / "cache.json"))
        parser.add_argument("--cache-size", type=int)
        parser.add_argument("--timeout", type=float)
        parser.add_argument("--retries", type=int)
        parser.add_argument("--tcp", action="store_true")
        parser.add_argument("--no-edns", action="store_true")
        parser.add_argument("--dnssec-ok", action="store_true")
        parser.add_argument("--no-cache", action="store_true")
        parser.add_argument("--clear-cache", action="store_true")
        parser.add_argument("--list-cache", action="store_true")
        parser.add_argument("--stats", action="store_true")
        parser.add_argument("--cache-audit", action="store_true")
        parser.add_argument("--cache-prune", action="store_true")
        parser.add_argument("--cache-export")
        parser.add_argument("--cache-import")
        parser.add_argument("--cache-import-merge", action="store_true")
        parser.add_argument("--cache-delete")
        parser.add_argument("--reverse", "-r", action="store_true")
        parser.add_argument("--no-follow-cname", action="store_true")
        parser.add_argument("--json", action="store_true")
        parser.add_argument("--format", choices=("text", "json", "csv", "ndjson"), default="text")
        parser.add_argument("--batch")
        parser.add_argument("--workers", type=int, default=4)
        parser.add_argument("--compare", action="store_true")
        parser.add_argument("--benchmark", type=int)
        parser.add_argument("--benchmark-uncached", action="store_true")
        parser.add_argument("--report", action="store_true")
        parser.add_argument("--inspect", action="store_true")
        parser.add_argument("--health", action="store_true")
        parser.add_argument("--diagnose", action="store_true")
        parser.add_argument("--environment", action="store_true")
        parser.add_argument("--validate-name", action="store_true")
        parser.add_argument("--analyze-ip", action="store_true")
        parser.add_argument("--watch", type=float)
        parser.add_argument("--watch-count", type=int, default=0)
        parser.add_argument("--journal")
        parser.add_argument("--export")
        parser.add_argument("--version", action="version", version=f"dns-cache-tool {VERSION}")
        parser.add_argument("--debug", action="store_true")
        parser.add_argument("--no-color", action="store_true")
        parser.add_argument("--system-resolvers", action="store_true")
        return parser

    def _resolver(self, args):
        config = Configuration.from_file(args.config)
        if args.system_resolvers:
            config.data["servers"] = LocalResolverConfiguration.read_resolv_conf()["nameservers"]
        if args.timeout is not None:
            config.data["timeout"] = args.timeout
        if args.retries is not None:
            config.data["retries"] = args.retries
        if args.cache_size is not None:
            config.data["cache_size"] = args.cache_size
        if args.tcp:
            config.data["tcp"] = True
        if args.no_edns:
            config.data["edns"] = False
        if args.dnssec_ok:
            config.data["dnssec_ok"] = True
        config.validate()
        cache = None
        if not args.no_cache:
            cache = TTLCache(args.cache_file, int(config.data["cache_size"]))
        resolver = AdvancedResolver(config.endpoints(), config.options(), cache, config.policy())
        resolver.cache_policy = CachePolicy(max_entries=int(config.data["cache_size"]), max_ttl=int(config.data["cache_max_ttl"]), negative_max_ttl=int(config.data["negative_max_ttl"])).validate()
        return resolver

    def _print(self, args, result, rows=False):
        format_name = "json" if args.json else args.format
        printer = StructuredPrinter(format_name)
        if args.export:
            export_format = format_name if format_name != "text" else "json"
            ExportManager.save(args.export, result, export_format)
        printer.print(result)

    def run(self, argv=None):
        args = self.parser.parse_args(argv)
        if args.no_color:
            os.environ["NO_COLOR"] = "1"
        try:
            if args.watch is not None:
                args.no_cache = True
            if args.no_cache or args.environment or args.validate_name or args.analyze_ip:
                return self._run(args)
            path = Path(args.cache_file).expanduser()
            path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            fd = os.open(str(path) + ".lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
            with os.fdopen(fd, "r+") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                return self._run(args)
        except KeyboardInterrupt:
            print("Interrupted", file=sys.stderr)
            return 130
        except Exception as exc:
            if args.debug:
                raise
            print(f"Error: {exc}", file=sys.stderr)
            return 1

    def _run(self, args):
        if args.environment:
            self._print(args, EnvironmentInspector.inspect())
            return 0
        if args.validate_name:
            if not args.query:
                raise ValidationError("A DNS name is required")
            self._print(args, NameValidator.validate(args.query))
            return 0
        if args.analyze_ip:
            if not args.query:
                raise ValidationError("An IP address is required")
            self._print(args, AddressAnalyzer.analyze(args.query))
            return 0
        resolver = self._resolver(args)
        cache = resolver.cache
        if args.clear_cache:
            if cache:
                cache.clear()
            self._print(args, {"cleared": cache is not None})
            return 0
        if args.stats:
            self._print(args, SystemSummary.build(resolver))
            return 0
        if args.list_cache:
            self._print(args, cache.entries() if cache else [])
            return 0
        if args.cache_audit:
            self._require_cache(cache)
            self._print(args, CacheAuditor(cache).audit())
            return 0
        if args.cache_prune:
            self._require_cache(cache)
            self._print(args, CacheMaintenance(cache).prune())
            return 0
        if args.cache_export:
            self._require_cache(cache)
            count = CacheArchive(cache).export(args.cache_export)
            self._print(args, {"exported": count, "file": args.cache_export})
            return 0
        if args.cache_import:
            self._require_cache(cache)
            count = CacheArchive(cache).import_file(args.cache_import, args.cache_import_merge)
            self._print(args, {"imported": count, "file": args.cache_import})
            return 0
        if args.cache_delete:
            self._require_cache(cache)
            self._print(args, CacheMaintenance(cache).delete_matching(args.cache_delete))
            return 0
        if args.batch:
            items = read_batch_file(args.batch, parse_type(args.type))
            result = BatchRunner(resolver, args.workers).execute(items)
            self._print(args, result)
            return 1 if any(item["status"] == "ERROR" for item in result) else 0
        domain = args.query or "example.com"
        rtype = 12 if args.reverse else parse_type(args.type)
        if args.reverse:
            domain = reverse_domain(domain)
        if args.compare:
            self._print(args, ServerComparator(resolver, args.workers).compare(domain, rtype))
            return 0
        if args.benchmark is not None:
            self._print(args, BenchmarkRunner(resolver, args.workers).run(domain, rtype, args.benchmark, args.benchmark_uncached))
            return 0
        if args.report:
            self._print(args, DNSReport(resolver).generate(domain))
            return 0
        if args.inspect:
            self._print(args, DomainInspector(resolver).inspect(domain))
            return 0
        if args.health:
            self._print(args, HealthChecker(resolver).check(domain, rtype))
            return 0
        if args.diagnose:
            self._print(args, DiagnosticSuite(resolver).run(domain))
            return 0
        if args.watch is not None:
            watcher = DNSWatcher(resolver, args.watch, args.watch_count)
            watcher.watch(domain, rtype, lambda event: print(json.dumps(event, ensure_ascii=False)))
            return 0
        if not args.query:
            self.parser.print_help()
            return 0
        server = ServerEndpoint.parse(args.server) if args.server else None
        journal = QueryJournal(JSONLinesLogger(args.journal)) if args.journal else None
        response = QuerySession(resolver, journal).execute(domain, rtype, server, follow=not args.no_follow_cname)
        if args.json or args.format != "text" or args.export:
            self._print(args, {
                "query": args.query,
                "type": NAMES.get(rtype, f"TYPE{rtype}"),
                "status": response.status,
                "records": [record.to_dict() for record in response.records],
            })
        else:
            display(response, False, args.query, rtype)
        return 0 if response.status == "NOERROR" else 3

    @staticmethod
    def _require_cache(cache):
        if cache is None:
            raise CacheError("Cache is disabled")




if __name__ == "__main__":
    sys.exit(Application().run())
