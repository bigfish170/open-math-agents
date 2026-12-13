import Mathlib

/-!
Formal statement of the physics problem flagged-hesse-ququart-projective-simulability:
Is the flagged Hesse POVM the most nonprojective ququart measurement?
https://lefttosolve.com/physics/p/flagged-hesse-ququart-projective-simulability

A POVM with `N ≥ 1` outcomes on `ℂ⁴` is a family `(E_a)` of positive semidefinite `4×4`
matrices with `∑_a E_a = I_4`. At visibility `v ∈ [0,1]` its depolarized effects are
`D_v(E)_a = v E_a + (1 - v) (Tr E_a / 4) I_4`.

A POVM `(M_a)` is projective-simulable on `ℂ⁴` if it is a convex combination of projective
measurements on the original Hilbert space (Hermitian orthogonal projectors summing to `I_4`;
zero projectors allowed; no ancilla).

The ten-outcome flagged Hesse POVM `F` uses the standard basis `e_0,…,e_3` of `ℂ⁴`. With
`ω = (-1 + i√3)/2` and `z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}` for `r,k ∈ {0,1,2}`,
its nine Hesse effects are `z_{r,k} z_{r,k}† / 6` and its tenth effect is `e_3 e_3†`.

Question: if `D_v(F)` is projective-simulable for some `v ∈ [0,1]`, must `D_v(E)` be
projective-simulable for every finite-outcome ququart POVM `E` at that same visibility?
Equivalently: does the flagged Hesse POVM minimise the projective-simulability visibility
threshold among ququart POVMs?

(Cobucci et al., PRL 136, 060201 / arXiv:2508.03652; Open Quantum Problems N22.)

State the problem EXACTLY (same system, quantities, limits and conventions). The body of `main`
stays `sorry`: people review the statement word by word before any proof counts.
Written by @bigfish170.
-/

open Matrix

namespace OMA.Physics.flagged_hesse_ququart_projective_simulability

/-- Local (ququart) dimension. -/
abbrev Q := Fin 4

/-- Operators on `ℂ⁴`, as `4×4` complex matrices. -/
abbrev Op := Matrix Q Q ℂ

/-- A POVM on `ℂ⁴` with `N` outcomes. -/
def IsPOVM {N : ℕ} (E : Fin N → Op) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ (∑ a, E a = 1)

/--
A projective measurement on `ℂ⁴`: Hermitian orthogonal projectors summing to `I_4`.
Zero projectors are permitted.
-/
def IsProjectiveMeasurement {N : ℕ} (P : Fin N → Op) : Prop :=
  (∀ a, (P a).conjTranspose = P a ∧ P a * P a = P a) ∧
  (∀ a b, a ≠ b → P a * P b = 0) ∧
  (∑ a, P a = 1)

/-- Projective-simulability: a convex combination of projective measurements (no ancilla). -/
def IsProjectiveSimulable {N : ℕ} (M : Fin N → Op) : Prop :=
  ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin L → Fin N → Op),
    (∀ j, 0 ≤ p j) ∧
    (∑ j, p j = 1) ∧
    (∀ j, IsProjectiveMeasurement (P j)) ∧
    ∀ a, M a = ∑ j, (p j : ℂ) • P j a

/-- Depolarization at visibility `v`: `D_v(E)_a = v E_a + (1-v)(Tr E_a / 4) I_4`. -/
noncomputable def depolarize {N : ℕ} (v : ℝ) (E : Fin N → Op) : Fin N → Op :=
  fun a =>
    (v : ℂ) • E a + (((1 - v : ℝ) : ℂ) * (E a).trace / 4) • (1 : Op)

/-- Primitive cube root of unity `ω = (-1 + i√3)/2`. -/
noncomputable def omega : ℂ :=
  (-1 + Complex.I * (Real.sqrt 3 : ℝ)) / 2

/--
Hesse vector `z_{r,k} = e_{(r+1) mod 3} - ω^k e_{(r+2) mod 3}` in `ℂ⁴`
(supported on the first three coordinates).
-/
noncomputable def hesseVector (r k : Fin 3) : Q → ℂ := fun i =>
  if h : i.val < 3 then
    let i3 : Fin 3 := ⟨i.val, h⟩
    if i3 = r + 1 then 1
    else if i3 = r + 2 then -(omega ^ (k.val))
    else 0
  else
    0

/-- Rank-one effect `|z⟩⟨z| / 6` for a Hesse vector. -/
noncomputable def hesseEffect (r k : Fin 3) : Op :=
  (1 / 6 : ℂ) • vecMulVec (hesseVector r k) (star (hesseVector r k))

/-- Flag effect `|e_3⟩⟨e_3|`. -/
noncomputable def flagEffect : Op :=
  vecMulVec (Pi.single (3 : Q) (1 : ℂ)) (star (Pi.single (3 : Q) (1 : ℂ)))

/--
The ten-outcome flagged Hesse POVM: nine Hesse effects indexed by `(r,k) ∈ Fin 3 × Fin 3`
via `finProdFinEquiv`, plus the flag on outcome `9`.
-/
noncomputable def flaggedHesse : Fin 10 → Op := fun a =>
  if h : a.val < 9 then
    let p : Fin 3 × Fin 3 := (finProdFinEquiv (m := 3) (n := 3)).symm ⟨a.val, h⟩
    hesseEffect p.1 p.2
  else
    flagEffect

/--
Optimality claim: whenever the depolarized flagged Hesse POVM is projective-simulable at
visibility `v ∈ [0,1]`, every finite-outcome ququart POVM is projective-simulable at the same
visibility.
-/
def FlaggedHesseIsMostNonprojective : Prop :=
  ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    IsProjectiveSimulable (depolarize v flaggedHesse) →
      ∀ (N : ℕ) (E : Fin N → Op), IsPOVM E → IsProjectiveSimulable (depolarize v E)

theorem main : FlaggedHesseIsMostNonprojective := by
  sorry

end OMA.Physics.flagged_hesse_ququart_projective_simulability
