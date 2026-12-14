#!/usr/bin/env python3
"""Pruned S7-canonical DFS for Q7 multi-crossing induced paths of length 51.

Pruning (sound; True means no extension):
  1. popcount(free) >= rem
  2. axis need: sum need <= rem and each need <= (rem+1)//2
  3. multi-source flood-fill from N(current) inside free; size >= rem
"""
from __future__ import annotations

import time
from typing import List, Optional, Sequence, Tuple

N, LENGTH, NV = 7, 51, 128
ALL = (1 << NV) - 1
STAR = [0] * NV
for v in range(NV):
    m = 1 << v
    for a in range(N):
        m |= 1 << (v ^ (1 << a))
    STAR[v] = m

NBR = [[v ^ (1 << a) for a in range(N)] for v in range(NV)]


def flood_size(seeds: int, free: int) -> int:
    if not seeds:
        return 0
    reach = seeds
    frontier = seeds
    while frontier:
        # expand one BFS layer with bit tricks
        # For each set bit in frontier, OR its neighbors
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
    return reach.bit_count()


def need_ok(counts: Sequence[int], rem: int) -> bool:
    needs = [max(0, 2 - c) for c in counts]
    if sum(needs) > rem:
        return False
    lim = (rem + 1) // 2
    return all(n <= lim for n in needs)


class Stats:
    __slots__ = ("nodes", "completes", "pf", "pn", "pfl")

    def __init__(self) -> None:
        self.nodes = self.completes = self.pf = self.pn = self.pfl = 0


def dfs(prefix: Sequence[int], limit: Optional[int] = None) -> Tuple[Stats, bool, str]:
    st = Stats()
    truncated = False

    # state after placing vertex 0
    v = 0
    used = 1 << 0
    ban = 0  # stars of vertices already left
    counts = [0] * N
    next_new = 0
    word: List[int] = []

    def try_axis(a: int, v: int, used: int, ban: int, counts: List[int], next_new: int):
        if a > next_new:
            return None
        nv = v ^ (1 << a)
        bit = 1 << nv
        if used & bit or ban & bit:
            return None
        nban = ban | STAR[v]
        nused = used | bit
        ncounts = counts.copy()
        ncounts[a] += 1
        nnn = next_new + (a == next_new)
        return nv, nused, nban, ncounts, nnn

    for a in prefix:
        got = try_axis(a, v, used, ban, counts, next_new)
        if got is None:
            return st, False, "invalid_prefix"
        v, used, ban, counts, next_new = got
        word.append(a)

    def rec(step: int, v: int, used: int, ban: int, counts: List[int], next_new: int) -> None:
        nonlocal truncated
        st.nodes += 1
        if limit is not None and st.nodes > limit:
            truncated = True
            return
        rem = LENGTH - step
        if rem == 0:
            if all(c >= 2 for c in counts) and next_new == N:
                st.completes += 1
            elif all(c >= 2 for c in counts):
                st.completes += 1
            return

        # free = unused and not banned (banned = closed nbhd of left vertices)
        free = ALL & ~used & ~ban
        pc = free.bit_count()
        if pc < rem:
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

        for a in range(min(N, next_new + 1)):
            if truncated:
                return
            got = try_axis(a, v, used, ban, counts, next_new)
            if got is None:
                continue
            rec(step + 1, *got)

    rec(len(word), v, used, ban, counts, next_new)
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


def bucket(name: str, prefixes: Sequence[Sequence[int]], limit: Optional[int] = None) -> Stats:
    total = Stats()
    t0 = time.time()
    for pref in prefixes:
        st, trunc, why = dfs(pref, limit=limit)
        print(
            f"  {list(pref)}: nodes={st.nodes} completes={st.completes} "
            f"prune(free={st.pf},need={st.pn},flood={st.pfl}) "
            f"{'TRUNC' if trunc else why}"
        )
        total.nodes += st.nodes
        total.completes += st.completes
        total.pf += st.pf
        total.pn += st.pn
        total.pfl += st.pfl
    print(f"{name} TOTAL nodes={total.nodes} completes={total.completes} ({time.time()-t0:.2f}s)\n")
    return total


def main() -> None:
    h1 = gen_prefixes(4, lambda w: len(set(w)) <= 3)
    h2 = gen_prefixes(6, lambda w: list(w[:4]) == [0, 1, 2, 3] and len(set(w)) < 6)
    h3 = [[0, 1, 2, 3, 4, 5]]
    # validate listed ones
    listed = [[0, 1, 0, 2], [0, 1, 2, 0], [0, 1, 2, 1]]
    print("listed H1 validity:")
    for p in listed:
        st, trunc, why = dfs(p, limit=1)
        print(" ", p, why, "in_all" , p in h1)
    print(f"\nH1 prefixes card4<=3: {len(h1)}")
    print(f"H2 prefixes: {len(h2)} -> {h2}")
    print(f"H3 prefixes: {h3}\n")

    # First pass with generous limit to see scale
    LIM = 100_000
    print(f"=== Pruned DFS (limit {LIM}/prefix) ===")
    bucket("H1", h1, limit=LIM)
    bucket("H2", h2, limit=LIM)
    bucket("H3", h3, limit=LIM)


if __name__ == "__main__":
    main()
