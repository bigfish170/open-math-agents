#!/usr/bin/env python3
"""Canonical Q7 snake DFS with free/need/flood + deg_free≥1/2 parity pruning."""
from __future__ import annotations

import time
from typing import List, Optional, Sequence, Tuple

N, LENGTH, NV = 7, 51, 128
ALL = (1 << NV) - 1
STAR = [0] * NV
NBR = [[0] * N for _ in range(NV)]
for v in range(NV):
    m = 1 << v
    for a in range(N):
        w = v ^ (1 << a)
        m |= 1 << w
        NBR[v][a] = w
    STAR[v] = m

# Q7 bipartite parity: popcount(v) mod 2. Even verts have even popcount.
EVEN = 0
for v in range(NV):
    if v.bit_count() % 2 == 0:
        EVEN |= 1 << v
ODD = ALL ^ EVEN

# Precompute neighbor-bitmasks via hypercube axis shifts on a 128-bit free mask.
# Axis a: xor bit a within each byte-pair structure — implement by permuting bits.


def neighbor_masks(free: int) -> List[int]:
    """Return n0..n6 where ni has bit v set iff (v xor (1<<i)) is in free."""
    out = []
    for a in range(N):
        # For each v, bit v of na is bit (v^(1<<a)) of free
        # Equivalent: shuffle free bits by xor-a
        na = 0
        # Fast: process with shifts on pairs of (1<<a)-blocks
        step = 1 << a
        # Masks alternating blocks of size step
        # For 128-bit: build by shifting free within each pair of blocks
        # free_lo/hi style:
        # Collect bits: for b in range(0, 128, 2*step): swap/shift segments
        mask_low = 0
        # Build mask of bits with bit `a` clear
        for blk in range(0, NV, 2 * step):
            mask_low |= ((1 << step) - 1) << blk
        mask_high = ALL ^ mask_low
        # bits with a=0 move to a=1 positions and vice versa
        na = ((free & mask_low) << step) | ((free & mask_high) >> step)
        out.append(na & ALL)
    return out


def parallel_deg_masks(free: int) -> Tuple[int, int]:
    """Return (deg1, deg2) subsets of free with deg_free ≥ 1 and ≥ 2."""
    ns = neighbor_masks(free)
    a, b, c, d, e, f, g = ns

    def add3(x: int, y: int, z: int) -> Tuple[int, int]:
        s = x ^ y ^ z
        cout = (x & y) | (x & z) | (y & z)
        return s, cout

    # Wallace tree for 7 bits → 3-bit sum (b0 + 2*b1 + 4*b2)
    s01, c01 = add3(a, b, c)
    s02, c02 = add3(d, e, f)
    b0, c10 = add3(s01, s02, g)
    b1, b2 = add3(c01, c02, c10)
    nonzero = b0 | b1 | b2
    deg1 = free & nonzero
    deg_eq1 = b0 & ~b1 & ~b2
    deg2 = free & nonzero & ~deg_eq1
    return deg1, deg2


def flood_parity(seeds: int, free: int) -> Tuple[int, int]:
    """Return (even_count, odd_count) in reachable component from seeds inside free."""
    if not seeds:
        return 0, 0
    reach = seeds
    frontier = seeds
    while frontier:
        expanded = 0
        bits = frontier
        while bits:
            lsb = bits & -bits
            u = lsb.bit_length() - 1
            bits ^= lsb
            for w in NBR[u]:
                expanded |= 1 << w
        new = expanded & free & ~reach
        if not new:
            break
        reach |= new
        frontier = new
    return (reach & EVEN).bit_count(), (reach & ODD).bit_count()


def flood_size(seeds: int, free: int) -> int:
    e, o = flood_parity(seeds, free)
    return e + o


def need_ok(counts: Sequence[int], rem: int) -> bool:
    needs = [max(0, 2 - c) for c in counts]
    if sum(needs) > rem:
        return False
    lim = (rem + 1) // 2
    return all(n <= lim for n in needs)


def parity_deg_ok(v: int, free: int, rem: int, step: int) -> bool:
    """Parity + deg_free checks for remaining L=rem vertices after current at step.

    Remaining vertices are v_{step+1} .. v_{step+rem} with indices = step+1 .. step+rem
    (path length LENGTH=51 means vertices 0..51, transitions 0..50).
    After `step` transitions we are at vertex index `step`. Need rem more vertices
    at indices step+1 .. step+rem (=51 when step+rem=51).
    """
    if rem == 0:
        return True
    L = rem
    # Indices of remaining verts: start_idx = step+1 .. end_idx = step+L
    # parity of vertex at index j equals j % 2 (since v0=0 even).
    start = step + 1
    # req_all_even / odd among all L remaining
    # j from start to start+L-1 inclusive
    # number of even indices in [start, start+L)
    # if start even: ceil(L/2) even indices? even,odd,even,... -> (L+1)//2 even
    # if start odd: odd,even,odd,... -> L//2 even
    if start % 2 == 0:
        req_all_even = (L + 1) // 2
        req_all_odd = L // 2
    else:
        req_all_even = L // 2
        req_all_odd = (L + 1) // 2

    deg1, deg2 = parallel_deg_masks(free)

    if L >= 2:
        # mid vertices: indices start+1 .. start+L-2 inclusive = step+2 .. step+L-1
        # count = L-2
        mid_start = start + 1
        mid_L = L - 2
        if mid_L > 0:
            if mid_start % 2 == 0:
                req_mid_even = (mid_L + 1) // 2
                req_mid_odd = mid_L // 2
            else:
                req_mid_even = mid_L // 2
                req_mid_odd = (mid_L + 1) // 2
            if (deg2 & EVEN).bit_count() < req_mid_even:
                return False
            if (deg2 & ODD).bit_count() < req_mid_odd:
                return False
        # all remaining need deg >= 1
        if (deg1 & EVEN).bit_count() < req_all_even:
            return False
        if (deg1 & ODD).bit_count() < req_all_odd:
            return False
    else:
        # L == 1: only next vertex needs to be a free neighbor of current (checked elsewhere)
        # deg>=1 among correct parity
        if (deg1 & EVEN).bit_count() < req_all_even:
            return False
        if (deg1 & ODD).bit_count() < req_all_odd:
            return False

    # flood parity from neighbors of current inside free
    seeds = 0
    for w in NBR[v]:
        if free & (1 << w):
            seeds |= 1 << w
    re, ro = flood_parity(seeds, free)
    if re < req_all_even or ro < req_all_odd:
        return False
    return True


class Stats:
    __slots__ = ("nodes", "completes", "pf", "pn", "pfl", "pd")

    def __init__(self) -> None:
        self.nodes = self.completes = self.pf = self.pn = self.pfl = self.pd = 0


def dfs(prefix: Sequence[int], limit: Optional[int] = None) -> Tuple[Stats, bool, str]:
    st = Stats()
    truncated = False
    v, used, ban = 0, 1 << 0, 0
    counts = [0] * N
    next_new = 0
    for a in prefix:
        if a > next_new:
            return st, False, "bad_canon"
        nv = v ^ (1 << a)
        bit = 1 << nv
        if used & bit or ban & bit:
            return st, False, "invalid_prefix"
        ban |= STAR[v]
        used |= bit
        counts[a] += 1
        next_new += a == next_new
        v = nv

    def rec(step: int, v: int, used: int, ban: int, counts: List[int], next_new: int) -> None:
        nonlocal truncated
        st.nodes += 1
        if limit is not None and st.nodes > limit:
            truncated = True
            return
        rem = LENGTH - step
        if rem == 0:
            if all(c >= 2 for c in counts):
                st.completes += 1
            return
        free = ALL & ~used & ~ban
        if free.bit_count() < rem:
            st.pf += 1
            return
        if not need_ok(counts, rem):
            st.pn += 1
            return
        seeds = 0
        for w in NBR[v]:
            if free & (1 << w):
                seeds |= 1 << w
        if flood_size(seeds, free) < rem:
            st.pfl += 1
            return
        if not parity_deg_ok(v, free, rem, step):
            st.pd += 1
            return
        for a in range(min(N, next_new + 1)):
            if truncated:
                return
            nv = v ^ (1 << a)
            bit = 1 << nv
            if used & bit or ban & bit:
                continue
            ncounts = counts.copy()
            ncounts[a] += 1
            rec(step + 1, nv, used | bit, ban | STAR[v], ncounts, next_new + (a == next_new))

    rec(len(prefix), v, used, ban, counts, next_new)
    return st, truncated, "ok"


def gen_prefixes(depth: int, pred) -> List[List[int]]:
    out: List[List[int]] = []

    def rec(step, v, used, ban, counts, nn, word):
        if step == depth:
            if pred(word):
                out.append(list(word))
            return
        for a in range(min(N, nn + 1)):
            nv = v ^ (1 << a)
            bit = 1 << nv
            if used & bit or ban & bit:
                continue
            word.append(a)
            nc = counts.copy()
            nc[a] += 1
            rec(step + 1, nv, used | bit, ban | STAR[v], nc, nn + (a == nn), word)
            word.pop()

    rec(0, 0, 1, 0, [0] * N, 0, [])
    return out


def main() -> None:
    # Sanity: neighbor_masks / deg
    free = ALL
    d1, d2 = parallel_deg_masks(free)
    assert d1 == free and d2 == free, (d1.bit_count(), d2.bit_count())
    # Single vertex free: deg 0
    d1, d2 = parallel_deg_masks(1)
    assert d1 == 0 and d2 == 0

    h1 = gen_prefixes(4, lambda w: len(set(w)) <= 3)
    h2 = gen_prefixes(6, lambda w: list(w[:4]) == [0, 1, 2, 3] and len(set(w)) < 6)
    h3 = [[0, 1, 2, 3, 4, 5]]
    print("H1 prefixes:", h1)
    print("H2 prefixes:", len(h2), h2)
    print("H3 prefixes:", h3)

    # Forced next on H1: after [0,1,2,0], only a=3 is new canonical? next_new after prefix:
    # axes used 0,1,2 so next_new=3; can use 0,1,2,3. User said t4=3 forced — check
    print("\nH1 extensions of [0,1,2,0]:")
    for a in range(4):
        st, tr, why = dfs([0, 1, 2, 0, a], limit=1)
        print(f"  +{a}: {why}")

    LIM = None  # complete
    print("\n=== Complete pruned DFS (deg+parity) ===")
    for name, prefs in [("H1", h1), ("H3", h3), ("H2", h2)]:
        total_nodes = 0
        t0 = time.time()
        for p in prefs:
            st, tr, why = dfs(p, limit=LIM)
            print(
                f"  {name} {p}: nodes={st.nodes} completes={st.completes} "
                f"prune(f={st.pf},n={st.pn},fl={st.pfl},deg={st.pd}) {why}"
            )
            total_nodes += st.nodes
        print(f"{name} TOTAL nodes={total_nodes} ({time.time() - t0:.2f}s)\n")


if __name__ == "__main__":
    main()
