import Mathlib

/-!
Formal statement of the physics problem optimal-qutrit-projective-simulability:
Optimal Projective-Simulability Threshold for Qutrit Measurements
https://lefttosolve.com/physics/p/optimal-qutrit-projective-simulability

Let `N ≥ 1` and let `E = (E_1, …, E_N)` be a POVM on `ℂ³`: positive semidefinite complex
`3×3` matrices with `∑_a E_a = I_3`.

Define the exact visibility constant
`c = (1 + 4 cos(π/9)) / 6`.

Question: does every such POVM become projective-simulable at visibility `c`? Explicitly: do there
exist a positive integer `L`, real weights `p_λ ≥ 0` summing to `1`, and for each `λ` a projective
measurement `(P_{a,λ})_a` on the original three-dimensional Hilbert space (Hermitian orthogonal
projectors summing to `I_3`; zero projectors allowed; no ancillary dimensions) such that for every
outcome `a`,
`c E_a + (1 - c) (Tr E_a / 3) I_3 = ∑_λ p_λ P_{a,λ}`?

This is the universal lower-bound part of the conjectured optimality of the Hesse SIC-POVM among
all qutrit POVMs, including noncovariant measurements (Cobucci et al., arXiv:2508.03652 /
PRL 136, 060201; Open Quantum Problems N22).

State the problem EXACTLY (same system, quantities, limits and conventions). The body of `main`
stays `sorry`: people review the statement word by word before any proof counts.
Written by @bigfish170.
-/

open Matrix

namespace OMA.Physics.optimal_qutrit_projective_simulability

/-- Local (qutrit) dimension. -/
abbrev Q := Fin 3

/-- Operators on `ℂ³`, as `3×3` complex matrices. -/
abbrev Op := Matrix Q Q ℂ

/-- Exact visibility constant `c = (1 + 4 cos(π/9)) / 6`. -/
noncomputable def visibilityConstant : ℝ :=
  (1 + 4 * Real.cos (Real.pi / 9)) / 6

/-- A POVM on `ℂ³` with `N` outcomes: each effect is positive semidefinite and the effects sum
to the identity. -/
def IsPOVM {N : ℕ} (E : Fin N → Op) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ (∑ a, E a = 1)

/--
A projective measurement on `ℂ³` with `N` (possibly null) outcomes: each effect is an orthogonal
projector (`P† = P = P²`), distinct outcomes are mutually orthogonal, and the effects sum to
`I_3`. Zero projectors are permitted.
-/
def IsProjectiveMeasurement {N : ℕ} (P : Fin N → Op) : Prop :=
  (∀ a, (P a).conjTranspose = P a ∧ P a * P a = P a) ∧
  (∀ a b, a ≠ b → P a * P b = 0) ∧
  (∑ a, P a = 1)

/--
Projective-simulability at visibility `c`: the depolarized effects
`c E_a + (1 - c) (Tr E_a / 3) I_3` are a convex combination of a common family of projective
measurements on the original Hilbert space (no ancilla).
-/
def IsProjectiveSimulableAt {N : ℕ} (E : Fin N → Op) (c : ℝ) : Prop :=
  ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin L → Fin N → Op),
    (∀ λ, 0 ≤ p λ) ∧
    (∑ λ, p λ = 1) ∧
    (∀ λ, IsProjectiveMeasurement (P λ)) ∧
    ∀ a,
      (c : ℂ) • E a + (((1 - c : ℝ) : ℂ) * (E a).trace / 3) • (1 : Op) =
        ∑ λ, (p λ : ℂ) • P λ a

/--
Universal lower-bound claim: every qutrit POVM is projective-simulable at the Hesse SIC
visibility `c = (1 + 4 cos(π/9)) / 6`.
-/
def UniversalLowerBound : Prop :=
  ∀ (N : ℕ) (E : Fin N → Op), IsPOVM E → IsProjectiveSimulableAt E visibilityConstant

theorem main : UniversalLowerBound := by
  sorry

end OMA.Physics.optimal_qutrit_projective_simulability
