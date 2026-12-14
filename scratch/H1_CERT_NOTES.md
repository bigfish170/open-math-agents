# Q₇ H1 certificate notes (wait for `#292918`)

## Sibling template (already on `main`)

`proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H1.lean` — namespace `SnakePair`:

- Representation: **`ℕ` bitmasks** (not `UInt64` / `BitVec`)
- Bound: `freeByte` / `freeBytes` + `fitMask` / `scan`
- Closing: `frontier 8` → `batch` of 4 → `safeBatch i` by `decide +kernel` (29 groups)
- Glue: `sum_bound_of_batches`

## H1 facts

- Base prefix `[0,1,2,0,3]`; only **t₅ ∈ {1,2,4}** are basic-legal (not `{0,1}` as once guessed).
- Pure basic `CertTree` / freeBytes-leaf DAG from the H1 root: **≫ 2M** nodes → single `decide` will not fly.
- Sampled refute DAGs with **freeBytes leaves** (Lean-sound, sibling-style):

  | depth | t₅=1 avg | t₅=2 avg | t₅=4 avg |
  |-------|----------|----------|----------|
  | 22    | ~218     | ~70      | ~62      |
  | 26    | ~21      | ~10      | ~17      |
  | 30    | ~8       | ~10      | ~11      |

- freeBytes-only frontier at depth 20 is already **~20M** states → cannot batch like Q₆ without a tighter Lean bound or deeper prefix split.
- Peel+flood+deg shrinks mid-depth refute DAGs further but is **not** in `checkTree` yet (would need soundness).

## Scratch artifacts

- `scratch/SnakeInBox_H1_CertTree.lean` — `CertTree`, `isLegalStep`, `freeBytes16`, `checkTree`, soundness `sorry`
- `scratch/snake_cert_tree.py` — sizing harness

## On merge of `#292918`

1. Lease `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R1.H1`.
2. Prefer **3-way reduce** on t₅ ∈ {1,2,4} (shared `checkTree` soundness in the reduction file).
3. Per leaf: either emit a freeBytes `CertTree` from a deeper frontier once Lean `freeBytes16` is wired end-to-end, or further Case-B reduce on later letters until remaining DAG ≲ 15k and `decide +kernel` finishes &lt; 30s.
4. Do **not** put peel/flood/deg inside Lean `decide` without a proof; keep them Python-only for search / frontier selection.
