"""Certified enclosure for cubic-lattice-saw-connective-constant.

Print ONE JSON line last: {"interval": ["lo", "hi"]} with exact rational endpoints.

Method (all integer / dyadic, no floats in the claim):
- Enumerate the number c_n of n-step nearest-neighbour self-avoiding walks on Z^3
  starting at the origin, for n <= 10 (c_1 = 6).
- Submultiplicativity c_{m+k} <= c_m c_k implies μ_3 = inf_n c_n^{1/n}, so
  μ_3 <= c_n^{1/n} for every n. We take n = 10.
- Lower bound: the 3^n walks using only the steps +e_x, +e_y, +e_z are self-avoiding
  (the coordinate sum is strictly increasing), so c_n >= 3^n and μ_3 >= 3.

The reported hi is a dyadic p/2^bits with (p/2^bits)^10 >= c_10, hence
μ_3 <= c_10^{1/10} <= hi. lo = 3.
"""
from __future__ import annotations

import json
from fractions import Fraction

N_MAX = 10
BITS = 40


def count_saw3(n: int) -> list[int]:
    off = n + 1
    s = 2 * n + 3
    s2 = s * s
    occ = bytearray(s * s * s)
    counts = [0] * (n + 1)
    d = (
        (1, 0, 0),
        (-1, 0, 0),
        (0, 1, 0),
        (0, -1, 0),
        (0, 0, 1),
        (0, 0, -1),
    )

    def rec(x: int, y: int, z: int, steps: int) -> None:
        counts[steps] += 1
        if steps == n:
            return
        for dx, dy, dz in d:
            nx, ny, nz = x + dx, y + dy, z + dz
            i = (nx + off) + (ny + off) * s + (nz + off) * s2
            if occ[i]:
                continue
            occ[i] = 1
            rec(nx, ny, nz, steps + 1)
            occ[i] = 0

    occ[off + off * s + off * s2] = 1
    rec(0, 0, 0, 0)
    return counts


def dyadic_nth_root_upper(c: int, n: int, bits: int) -> Fraction:
    """Smallest p/2^bits such that (p/2^bits)^n >= c, i.e. p^n >= c * 2^{bits n}."""
    q = 1 << bits
    lo, hi = 0, 8 * q
    rhs = c * (q**n)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**n >= rhs:
            hi = mid
        else:
            lo = mid
    return Fraction(hi, q)


def main() -> None:
    counts = count_saw3(N_MAX)
    c1, c2, c3, c4 = counts[1], counts[2], counts[3], counts[4]
    if (c1, c2, c3, c4) != (6, 30, 150, 726):
        raise SystemExit(f"enumeration mismatch: c1..c4 = {(c1, c2, c3, c4)}")
    c10 = counts[N_MAX]
    if c10 <= 0:
        raise SystemExit("empty count")
    hi = dyadic_nth_root_upper(c10, N_MAX, BITS)
    if hi**N_MAX < c10:
        raise SystemExit("dyadic root failed the integer test")
    lo = Fraction(3, 1)
    if lo > hi:
        raise SystemExit("empty interval")
    print(json.dumps({"interval": [str(lo), str(hi)]}))


if __name__ == "__main__":
    main()
