# DNS Cache Tool 4.0 — Lunar Edition

A standard-library Python DNS diagnostics and caching CLI for Linux. The original resolver, batch, reporting, cache archive and monitoring architecture is retained.

## Usage

```bash
python3 dns_cache_tool.py example.com -t AAAA
python3 dns_cache_tool.py example.com --compare
python3 dns_cache_tool.py example.com --health
python3 dns_cache_tool.py example.com --watch 5 --watch-count 10
python3 dns_cache_tool.py example.com --system-resolvers --json
python3 dns_cache_tool.py --stats
python3 dns_cache_tool.py --help
python3 -m unittest -v
```

Python 3.9+; Linux (fcntl). No third-party packages. Use `--no-color` or `NO_COLOR=1` for plain output. Redirected output is automatically uncolored. JSON, CSV and NDJSON remain structured.

## Changes

Root queries, strict address lengths, extended EDNS response codes, CAA/DS/DNSKEY/TLSA decoding, configured TTL caps, fresh health checks and watches, CNAME CLI control, system resolver discovery, and lunar terminal rendering. CLI cache operations use a cooperating advisory file lock for the entire invocation; concurrent invocations sharing a cache may wait. Watches disable caching to avoid holding that lock indefinitely. Existing JSON cache format remains supported. Cache statistics are session-local. DNSSEC OK requests records but does not validate signatures. UDP/TCP only; no DoH or DoT. Public resolvers remain the default unless configured otherwise. Cache archives should only be imported from trusted sources.

## License

GPL-3.0; see LICENSE.
