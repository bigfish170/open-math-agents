#!/usr/bin/env python3
"""Q7 canonical DFS with iterative dead-end peeling + (v,free,need) memoization."""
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

EVEN = 0
for v in range(NV):
    if v.bit_count() % 2 == 0:
        EVEN |= 1 << v
ODD = ALL ^ EVEN


def neighbor_masks(free: int) -> List[int]:
    out = []
    for a in range(N):
        step = 1 << a
        mask_low = 0
        for blk in range(0, NV, 2 * step):
            mask_low |= ((1 << step) - 1) << blk
        mask_high = ALL ^ mask_low
        na = ((free & mask_low) << step) | ((free & mask_high) >> step)
        out.append(na & ALL)
    return out


def parallel_deg_bits(free: int) -> Tuple[int, int, int]:
    """Return (b0, b1, b2) sum bits of deg_free for each vertex (not masked by free)."""
    ns = neighbor_masks(free)
    a, b, c, d, e, f, g = ns

    def add3(x, y, z):
        return x ^ y ^ z, (x & y) | (x & z) | (y & z)

    s01, c01 = add3(a, b, c)
    s02, c02 = add3(d, e, f)
    b0, c10 = add3(s01, s02, g)
    b1, b2 = add3(c01, c02, c10)
    return b0, b1, b2


def deg_masks(free: int) -> Tuple[int, int]:
    b0, b1, b2 = parallel_deg_bits(free)
    nonzero = b0 | b1 | b2
    deg1 = free & nonzero
    deg_eq1 = b0 & ~b1 & ~b2
    deg2 = free & nonzero & ~deg_eq1
    return deg1, deg2


def peel_dead_ends(free: int, current: int) -> int:
    """Iteratively strip permanently dead vertices from free \\ {current}.

    With v0=0 and final index 51 odd:
    - remaining verts v_{k+1}..v_{50} need deg_free >= 2
    - only final v_51 (odd parity) may have deg_free == 1
    - even verts with deg <= 1 are dead; odd verts with deg == 0 are dead
    Current is excluded from free already; we peel inside free.
    """
    f = free
    for _ in range(8):  # fixed-point rounds (cap)
        if f == 0:
            return f
        b0, b1, b2 = parallel_deg_bits(f)
        nonzero = b0 | b1 | b2
        deg_eq0 = f & ~nonzero
        deg_eq1 = f & b0 & ~b1 & ~b2
        # strip: all deg0; even deg1 (odd deg1 may be the final endpoint)
        dead = deg_eq0 | (deg_eq1 & EVEN)
        # never peel current if somehow present
        dead &= ~(1 << current)
        new_f = f & ~dead
        if new_f == f:
            break
        f = new_f
    return f


def flood_parity(seeds: int, free: int) -> Tuple[int, int]:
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


def need_mask(counts: Sequence[int]) -> int:
    """7-bit mask: bit i set if axis i still needs ≥1 more crossing."""
    m = 0
    for i, c in enumerate(counts):
        if c < 2:
            m |= 1 << i
    return m


def parity_reqs(step: int, rem: int) -> Tuple[int, int, int, int]:
    """req_all_even, req_all_odd, req_mid_even, req_mid_odd."""
    L = rem
    start = step + 1
    if start % 2 == 0:
        req_all_even, req_all_odd = (L + 1) // 2, L // 2
    else:
        req_all_even, req_all_odd = L // 2, (L + 1) // 2
    mid_L = max(0, L - 2)
    mid_start = start + 1
    if mid_L == 0:
        return req_all_even, req_all_odd, 0, 0
    if mid_start % 2 == 0:
        req_mid_even, req_mid_odd = (mid_L + 1) // 2, mid_L // 2
    else:
        req_mid_even, req_mid_odd = mid_L // 2, (mid_L + 1) // 2
    return req_all_even, req_all_odd, req_mid_even, req_mid_odd


def bounds_ok(v: int, free: int, rem: int, step: int) -> bool:
    if rem == 0:
        return True
    # peel first
    free = peel_dead_ends(free, v)
    if free.bit_count() < rem:
        return False
    rae, rao, rme, rmo = parity_reqs(step, rem)
    deg1, deg2 = deg_masks(free)
    if rem >= 2:
        if (deg2 & EVEN).bit_count() < rme or (deg2 & ODD).bit_count() < rmo:
            return False
        if (deg1 & EVEN).bit_count() < rae or (deg1 & ODD).bit_count() < rao:
            return False
    else:
        if (deg1 & EVEN).bit_count() < rae or (deg1 & ODD).bit_count() < rao:
            return False
    seeds = 0
    for w in NBR[v]:
        if free & (1 << w):
            seeds |= 1 << w
    re, ro = flood_parity(seeds, free)
    if re < rae or ro < rao:
        return False
    if re + ro < rem:
        return False
    return True


class Stats:
    __slots__ = ("nodes", "completes", "pf", "pn", "pfl", "pd", "memo_hits", "forced")

    def __init__(self) -> None:
        self.nodes = self.completes = 0
        self.pf = self.pn = self.pfl = self.pd = 0
        self.memo_hits = self.forced = 0


def dfs(prefix: Sequence[int], limit: Optional[int] = None) -> Tuple[Stats, bool, str]:
    st = Stats()
    truncated = False
    v, used, ban = 0, 1, 0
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

    # Memo failing states: (v, free_after_peel, need_mask, rem) — ban encoded in free+used
    # Using (v, ban, used, need, rem) is exact; free = peel(~used & ~ban).
    memo = set()

    def rec(step: int, v: int, used: int, ban: int, counts: List[int], next_new: int) -> bool:
        nonlocal truncated
        rem = LENGTH - step
        if rem == 0:
            ok = all(c >= 2 for c in counts)
            if ok:
                st.completes += 1
            return ok

        free0 = ALL & ~used & ~ban
        free = peel_dead_ends(free0, v)
        nm = need_mask(counts)
        key = (v, free, nm, rem)
        if key in memo:
            st.memo_hits += 1
            return False

        st.nodes += 1
        if limit is not None and st.nodes > limit:
            truncated = True
            return False

        if free.bit_count() < rem:
            st.pf += 1
            memo.add(key)
            return False
        if not need_ok(counts, rem):
            st.pn += 1
            memo.add(key)
            return False

        # deg/parity/flood on peeled free
        if not bounds_ok(v, free0, rem, step):  # bounds_ok peels again
            st.pd += 1
            memo.add(key)
            return False

        # Legal moves
        moves = []
        for a in range(min(N, next_new + 1)):
            nv = v ^ (1 << a)
            bit = 1 << nv
            if used & bit or ban & bit:
                continue
            if not (free & bit):  # peeled away
                continue
            moves.append(a)

        # Forced move
        if len(moves) == 1:
            st.forced += 1
            a = moves[0]
            nv = v ^ (1 << a)
            ncounts = counts.copy()
            ncounts[a] += 1
            ok = rec(
                step + 1,
                nv,
                used | (1 << nv),
                ban | STAR[v],
                ncounts,
                next_new + (a == next_new),
            )
            if not ok and not truncated:
                memo.add(key)
            return ok

        for a in moves:
            if truncated:
                return False
            nv = v ^ (1 << a)
            ncounts = counts.copy()
            ncounts[a] += 1
            if rec(
                step + 1,
                nv,
                used | (1 << nv),
                ban | STAR[v],
                ncounts,
                next_new + (a == next_new),
            ):
                return True
        if not truncated:
            memo.add(key)
        return False

    found = rec(len(prefix), v, used, ban, counts, next_new)
    return st, truncated, "ok" if not found else "FOUND"


def main() -> None:
    # Sanity peel: isolated even vertex stripped
    f = (1 << 0) | (1 << 3)  # 0 even deg0-ish depending on isolation
    # just run H1
    pref = [0, 1, 2, 0, 3]
    print("H1 prefix", pref)
    for lim in [5000, 20000, 100000, 500000, 2000000, None]:
        t0 = time.time()
        # None = complete; use large soft via timeout externally for None
        if lim is None:
            print("starting COMPLETE search...", flush=True)
        st, tr, why = dfs(pref, limit=lim)
        print(
            f"  lim={lim}: nodes={st.nodes} comp={st.completes} trunc={tr} "
            f"hits={st.memo_hits} forced={st.forced} "
            f"prune(f={st.pf},n={st.pn},deg={st.pd}) {why} {time.time()-t0:.2f}s",
            flush=True,
        )
        if not tr and lim is not None:
            break
        if lim is None:
            break


if __name__ == "__main__":
    main()
