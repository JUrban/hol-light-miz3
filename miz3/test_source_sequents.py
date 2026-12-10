"""Regression checks for comparing archived HOL type-variable contexts."""
import unittest

from build_miz3_sources import invented_type_key


class SourceSequentTests(unittest.TestCase):
    def test_only_a_bijection_of_fresh_types_is_allowed(self):
        source = b't3:fun[v2:?3t3:fun[v2:?4v2:?3]]'
        renamed = b't3:fun[v3:?91t3:fun[v4:?208v3:?91]]'
        self.assertEqual(invented_type_key(source), invented_type_key(renamed))
        collapsed = b't3:fun[v2:?3t3:fun[v2:?3v2:?3]]'
        self.assertNotEqual(invented_type_key(source), invented_type_key(collapsed))
        self.assertNotEqual(invented_type_key(b'v1:A'), invented_type_key(b'v2:?3'))

    def test_names_are_read_at_their_declared_length(self):
        for tag in (b'f', b'c'):
            self.assertNotEqual(invented_type_key(tag + b'5:v2:?3v1:A'),
                                invented_type_key(tag + b'5:v2:?4v1:A'))
        with self.assertRaises(ValueError):
            invented_type_key(b'v5:?3')


if __name__ == '__main__':
    unittest.main()
