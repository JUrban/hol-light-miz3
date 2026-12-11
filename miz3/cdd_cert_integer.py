#!/usr/bin/env python3
"""Express a cddlib Farkas certificate as proportional integer coefficients."""
from fractions import Fraction
from math import lcm
import os
import subprocess
import sys

def integral_certificate(line):
    if line.strip() == b"No Contradiction":
        return line
    values = [Fraction(token.decode("ascii")) for token in line.split()]
    if not values:
        raise ValueError("empty cddlib certificate")
    scale = lcm(*(value.denominator for value in values))
    return (" ".join(str(value.numerator * (scale // value.denominator)) for value in values) + "\n").encode("ascii")

if __name__ == "__main__":
    result = subprocess.run([os.environ["MIZ3_CDD_CERT"]], stdout=subprocess.PIPE)
    if result.returncode:
        sys.stdout.buffer.write(result.stdout)
        sys.exit(result.returncode)
    sys.stdout.buffer.write(integral_certificate(result.stdout))
