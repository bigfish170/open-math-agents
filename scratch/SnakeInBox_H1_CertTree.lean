/-!
# Scratch: CertTree refutation verifier for Q₇ H1

Template: `proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H1.lean`
(`SnakePair` — **Nat** bitmasks + `freeBytes` + batch `decide +kernel`).
That sibling does **not** use `UInt64`/`BitVec`; we match Nat.

## Design

* Python may use peel/flood/deg offline to choose search order / frontier depth.
* Lean `checkTree` never runs peel/flood/deg.
* `.leaf` is accepted when either
  1. no basic `isLegalStep` move exists, or
  2. `freeBytes16 (ban ||| used ||| star v) < rem` (same popcount bound as
     `SnakePair.scan` / `fitMask`, already proved for Q₆; Q₇ uses 16 bytes).
* `.node` must still list a child for **every** basic-legal move (freeBytes
  failure is only a leaf criterion, not a way to omit children).

Benchmarks (`scratch/snake_cert_tree.py`): root basic/free DAGs are multi-million;
from depth ≥ 22 with freeBytes leaves, sampled refute DAGs are ~60–220 nodes
(t₅ splits), decide-viable per frontier state. Post-`#292918` merge: lease H1,
3-way reduce on t₅ ∈ {1,2,4} if needed, frontier-batch + `decide +kernel`.
-/

namespace Scratch.SnakeH1Cert
open Nat

def star (x : ℕ) : ℕ :=
  (1 <<< x) |||
  (1 <<< (x ^^^ 1)) ||| (1 <<< (x ^^^ 2)) ||| (1 <<< (x ^^^ 4)) |||
  (1 <<< (x ^^^ 8)) ||| (1 <<< (x ^^^ 16)) ||| (1 <<< (x ^^^ 32)) |||
  (1 <<< (x ^^^ 64))

inductive CertTree where
  | leaf : CertTree
  | node : List (Fin 7 × CertTree) → CertTree
deriving Repr, Inhabited

abbrev Counts := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def Counts.get (c : Counts) (a : Fin 7) : ℕ :=
  match a.val with
  | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | 3 => c.2.2.2.1
  | 4 => c.2.2.2.2.1 | 5 => c.2.2.2.2.2.1 | _ => c.2.2.2.2.2.2

def Counts.inc (c : Counts) (a : Fin 7) : Counts :=
  match a.val with
  | 0 => (c.1 + 1, c.2)
  | 1 => (c.1, (c.2.1 + 1, c.2.2))
  | 2 => (c.1, (c.2.1, (c.2.2.1 + 1, c.2.2.2)))
  | 3 => (c.1, (c.2.1, (c.2.2.1, (c.2.2.2.1 + 1, c.2.2.2.2))))
  | 4 => (c.1, (c.2.1, (c.2.2.1, (c.2.2.2.1, (c.2.2.2.2.1 + 1, c.2.2.2.2.2)))))
  | 5 => (c.1, (c.2.1, (c.2.2.1, (c.2.2.2.1, (c.2.2.2.2.1, (c.2.2.2.2.2.1 + 1, c.2.2.2.2.2.2))))))
  | _ => (c.1, (c.2.1, (c.2.2.1, (c.2.2.2.1, (c.2.2.2.2.1, (c.2.2.2.2.2.1, c.2.2.2.2.2.2 + 1))))))

/-- Same nibble table as `SnakePair.freeByte`. -/
def freeByte (b : ℕ) : ℕ :=
  (0x112122312232334122323342334344512232334233434452334344534454556122323342334344523343445344545562334344534454556344545564556566712232334233434452334344534454556233434453445455634454556455656672334344534454556344545564556566734454556455656674556566756676778 >>> (4 * (b % 256))) % 16

def freeBytes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => freeByte b + freeBytes k (b >>> 8)

/-- Q₇ codes in `0..127` → 16 bytes of popcount. -/
def freeBytes16 (mask : ℕ) : ℕ := freeBytes 16 mask

def nextNewAfter (nextNew : ℕ) (a : Fin 7) : ℕ :=
  if a.val = nextNew then nextNew + 1 else nextNew

/-- Basic legality: canonical, unused, unbanned, need-sum / need-parity. -/
def isLegalStep (step : ℕ) (v ban used nextNew : ℕ) (counts : Counts) (a : Fin 7) : Bool :=
  decide (a.val ≤ nextNew) &&
  !used.testBit (v ^^^ (1 <<< a.val)) &&
  !ban.testBit (v ^^^ (1 <<< a.val)) &&
  Id.run do
    let remAfter := 51 - (step + 1)
    let mut needSum := 0
    let mut ok := true
    for i in [0, 1, 2, 3, 4, 5, 6] do
      let c := Counts.get counts ⟨i, by omega⟩ + if i = a.val then 1 else 0
      let n := if c < 2 then 2 - c else 0
      needSum := needSum + n
      if n > (remAfter + 1) / 2 then ok := false
    pure (ok && decide (needSum ≤ remAfter))

def anyLegal (step v ban used nextNew : ℕ) (counts : Counts) : Bool :=
  ![0, 1, 2, 3, 4, 5, 6].any fun i =>
    isLegalStep step v ban used nextNew counts ⟨i, by omega⟩

/-- Leaf OK if freeBytes bound fails or no basic legal move. -/
def leafOk (step v ban used nextNew : ℕ) (counts : Counts) : Bool :=
  let rem := 51 - step
  decide (freeBytes16 (ban ||| used ||| star v) < rem) || !anyLegal step v ban used nextNew counts

def checkTree : ℕ → ℕ → ℕ → ℕ → ℕ → Counts → CertTree → Bool
  | step, v, ban, used, nextNew, counts, .leaf =>
      decide (step < 51) && leafOk step v ban used nextNew counts
  | step, v, ban, used, nextNew, counts, .node children =>
      decide (step < 51) &&
      !leafOk step v ban used nextNew counts &&
      ![0, 1, 2, 3, 4, 5, 6].all fun i =>
        let a : Fin 7 := ⟨i, by omega⟩
        !isLegalStep step v ban used nextNew counts a ||
          children.any fun ⟨b, t⟩ =>
            (b == a) &&
            checkTree (step + 1)
              (v ^^^ (1 <<< a.val))
              (ban ||| star v)
              (used ||| (1 <<< (v ^^^ (1 <<< a.val))))
              (nextNewAfter nextNew a)
              (Counts.inc counts a)
              t

/-! ### Soundness skeleton

`leafOk` via freeBytes is the Q₇ analogue of `SnakePair.fitMask` /
`scan`'s `k ≤ freeBytes …` guard. Once `freeBytes16` is tied to
`∑ i ∈ range 128, if mask.testBit i then 0 else 1`, structural induction on
`CertTree` yields: `checkTree = true →` no length-`(51-step)` basic-legal
multi-crossing completion.
-/

theorem checkTree_sound
    (step v ban used nextNew : ℕ) (counts : Counts) (t : CertTree)
    (h : checkTree step v ban used nextNew counts t = true) :
    ¬ ∃ word : List (Fin 7),
        word.length + step = 51 ∧
        (∀ i : Fin 7, 2 ≤ Counts.get counts i + (word.filter (· = i)).length) := by
  sorry

end Scratch.SnakeH1Cert
