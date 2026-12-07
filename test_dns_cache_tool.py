import unittest
import struct
import tempfile
from pathlib import Path
from unittest.mock import patch
import dns_cache_tool as d


class ProtocolTests(unittest.TestCase):
    def test_root(self):
        self.assertEqual(d.decode_name(d.encode_name('.'), 0), ('.', 1))

    def test_bad_address(self):
        with self.assertRaises(d.DNSError):
            d.parse_rdata(b'abc', 0, 3, 1)

    def test_ttl(self):
        self.assertEqual(d.CachePolicy(min_ttl=100).clamp(5), 5)

    def test_extended_rcode(self):
        q = d.encode_name('example.com') + struct.pack('!HH', 1, 1)
        packet = struct.pack('!HHHHHH', 7, 0x8180, 1, 0, 0, 1) + q + b'\0' + struct.pack('!HHIH', 41, 1232, 1 << 24, 0)
        with self.assertRaises(d.DNSResponseError) as ctx:
            d.parse_response(packet, 7, 'example.com', 1)
        self.assertEqual(ctx.exception.code, 16)

    def test_fresh(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = d.TTLCache(Path(tmp) / 'cache.json')
            resolver = d.AdvancedResolver([('127.0.0.1', 53)], cache=cache)
            response = d.Response('NOERROR', [d.Record('example.com', 1, 60, '192.0.2.1')])
            with patch.object(resolver.client, 'exchange', return_value=response) as exchange:
                resolver.lookup('example.com', 1)
                resolver.lookup('example.com', 1)
                resolver.lookup('example.com', 1, fresh=True)
                self.assertEqual(exchange.call_count, 2)

    def test_terminal(self):
        self.assertNotIn('\x1b', d.terminal_safe('\x1b[2J'))


if __name__ == '__main__':
    unittest.main()
