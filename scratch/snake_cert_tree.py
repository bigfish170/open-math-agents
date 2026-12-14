#!/usr/bin/env python3
"""CertTree / frontier sizing for Q₇ H1 (prefix [0,1,2,0,3], t₅ ∈ {1,2,4}).

Lean verifier (`scratch/SnakeInBox_H1_CertTree.lean`) only checks basic
`isLegalStep` — no peel/flood/deg in the kernel. Empirically:

- Pure basic CertTree / freeBytes-leaf DAG from the H1 root is ≫ 2M nodes
  (too large for a single `decide +kernel`).
- Sibling template `SnakePair` (`…R1.H2.R1.H1.lean`) uses Nat bitmasks +
  frontier batches + `freeBytes` scan, not UInt64/BitVec.
- With full peel+flood+deg as a *Python* leaf oracle, refute DAGs from
  depth ≥ 22 samples are tiny (often < 50 nodes). Those bounds are not yet
  in Lean `checkTree`; post-merge plan is either (a) 3-way reduce on t₅ then
  frontier-batch like SnakePair once a Lean-side bound is wired, or (b) emit
  basic CertTrees only from deep frontier states where the remaining basic
  DAG fits `decide`.

Legal t₅ after [0,1,2,0,3]: only {1,2,4} (0 and 3 fail `is_legal`).
"""
from __future__ import annotations

from typing import Dict, List, Optional, Sequence, Tuple

N, LENGTH, NV = 7, 51, 128
STAR = [0] * NV
for v in range(NV):
    m = 1 << v
    for a in range(N):
        m |= 1 << (v ^ (1 << a))
    STAR[v] = m

ALL = (1 << NV) - 1


def is_legal(
    v: int, used: int, ban: int, counts: List[int], next_new: int, step: int, a: int
) -> Optional[Tuple[int, int, int, List[int], int]]:
    if a > next_new:
        return None
    nv = v ^ (1 << a)
    bit = 1 << nv
    if used & bit or ban & bit:
        return None
    rem_after = LENGTH - (step + 1)
    ncounts = counts.copy()
    ncounts[a] += 1
    needs = [max(0, 2 - c) for c in ncounts]
    if sum(needs) > rem_after:
        return None
    if any(n > (rem_after + 1) // 2 for n in needs):
        return None
    return nv, used | bit, ban | STAR[v], ncounts, next_new + (a == next_new)


def apply_prefix(prefix: Sequence[int]):
    v, used, ban = 0, 1, 0
    counts = [0] * N
    next_new = 0
    for step, a in enumerate(prefix):
        got = is_legal(v, used, ban, counts, next_new, step, a)
        if got is None:
            return None
        v, used, ban, counts, next_new = got
    return v, used, ban, counts, next_new, len(prefix)


def count_cert(prefix: Sequence[int], limit: Optional[int] = None):
    """Tree-shaped basic CertTree node count (no DAG sharing)."""
    init = apply_prefix(prefix)
    if init is None:
        return None
    v0, used0, ban0, counts0, nn0, step0 = init
    nodes = leaves = internals = 0
    max_depth = step0
    truncated = False
    memo: Dict[tuple, bool] = {}

    def rec(step, v, used, ban, counts, next_new) -> bool:
        nonlocal nodes, leaves, internals, max_depth, truncated
        nodes += 1
        max_depth = max(max_depth, step)
        if limit is not None and nodes > limit:
            truncated = True
            return False
        if step >= LENGTH:
            if all(c >= 2 for c in counts):
                return False
            leaves += 1
            return True
        key = (v, ban, used, tuple(counts), next_new, step)
        if key in memo:
            return memo[key]
        moves = []
        for a in range(min(N, next_new + 1)):
            got = is_legal(v, used, ban, counts, next_new, step, a)
            if got is not None:
                moves.append(got)
        if not moves:
            leaves += 1
            memo[key] = True
            return True
        internals += 1
        ok = True
        for nv, nused, nban, ncounts, nnn in moves:
            if truncated:
                ok = False
                break
            if not rec(step + 1, nv, nused, nban, ncounts, nnn):
                ok = False
                break
        if not truncated:
            memo[key] = ok
        return ok

    ok = rec(step0, v0, used0, ban0, counts0, nn0)
    return dict(
        nodes=nodes,
        leaves=leaves,
        internals=internals,
        max_depth=max_depth,
        trunc=truncated,
        ok=ok,
        memo=len(memo),
    )


def main() -> None:
    base = [0, 1, 2, 0, 3]
    print("base", base)
    print("legal t5:")
    for a in range(5):
        r = count_cert(base + [a], limit=2)
        print(f"  t5={a}: {'legal' if r else 'illegal'}")

    groups = [
        ("t5=1", [base + [1]]),
        ("t5=2", [base + [2]]),
        ("t5=4", [base + [4]]),
    ]

    print("\n=== Basic CertTree node counts (root of each t5 split) ===")
    print("(expect trunc @ multi-million; use deep frontier post-merge)")
    for name, prefs in groups:
        print(f"-- {name} --")
        for p in prefs:
            for lim in [100_000, 500_000, 2_000_000]:
                r = count_cert(p, limit=lim)
                assert r is not None
                if not r["trunc"]:
                    print(
                        f"  {p}: nodes={r['nodes']} leaves={r['leaves']} "
                        f"memo={r['memo']} ok={r['ok']}"
                    )
                    break
                print(f"  {p}: trunc@{r['nodes']} depth={r['max_depth']} …")
            else:
                print(f"  {p}: still trunc; need frontier/batch path")


if __name__ == "__main__":
    main()
