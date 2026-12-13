import Mathlib

/-!
Formal statement of the physics problem ppt-state-schmidt-number-three-two-ququarts:
Is there a PPT state of two ququarts with Schmidt number three?
https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts

Let `H = ℂ⁴ ⊗ ℂ⁴`. A density matrix on `H` is a positive semidefinite `16×16` complex matrix
`ρ` with `tr ρ = 1`. Its partial transpose is `ρ^Γ = (id ⊗ T)(ρ)`, i.e.
`⟨ij|ρ^Γ|kl⟩ = ⟨il|ρ|kj⟩`, and `ρ` is PPT if `ρ^Γ` is positive semidefinite. The Schmidt rank of
a nonzero vector `ψ = ∑_{i,j} c_{ij} e_i ⊗ e_j` is the rank of the `4×4` matrix `(c_{ij})`. The
Schmidt number of `ρ` is the least `k` such that `ρ` is a finite convex combination
`∑_m p_m |ψ_m⟩⟨ψ_m|` of projectors onto unit vectors of Schmidt rank at most `k`.

Question: does there exist a PPT density matrix on `ℂ⁴ ⊗ ℂ⁴` with Schmidt number at least 3?

State the problem EXACTLY (same system, quantities, limits and conventions). The body of `main`
stays `sorry`: people review the statement word by word before any proof counts.
Written by @bigfish170.
-/

open Matrix
open scoped ComplexOrder

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

/-- Local dimension of each ququart factor. -/
abbrev Q := Fin 4

/-- Computational basis indices for `ℂ⁴ ⊗ ℂ⁴`, as pairs `(i, j)`. -/
abbrev HIdx := Q × Q

/-- Operators on `H = ℂ⁴ ⊗ ℂ⁴`, as `16×16` complex matrices indexed by pairs. -/
abbrev Op := Matrix HIdx HIdx ℂ

/-- A density matrix: Hermitian positive semidefinite with trace one. -/
def IsDensity (ρ : Op) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial transpose `(id ⊗ T)`: `⟨i j | ρ^Γ | k l⟩ = ⟨i l | ρ | k j⟩`. -/
def partialTranspose (ρ : Op) : Op :=
  of fun ij kl => ρ (ij.1, kl.2) (kl.1, ij.2)

/-- Positive partial transpose (PPT). -/
def IsPPT (ρ : Op) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- Coefficient matrix of a pure state in the product basis. -/
def coeffMatrix (ψ : HIdx → ℂ) : Matrix Q Q ℂ :=
  of fun i j => ψ (i, j)

/-- Schmidt rank of a vector: rank of its `4×4` coefficient matrix.
The zero vector has Schmidt rank `0`. -/
noncomputable def schmidtRank (ψ : HIdx → ℂ) : ℕ :=
  (coeffMatrix ψ).rank

/-- Rank-one projector `|ψ⟩⟨ψ|` for a vector `ψ`. -/
def projector (ψ : HIdx → ℂ) : Op :=
  vecMulVec ψ (star ψ)

/-- Euclidean norm squared of a finite-dimensional complex vector. -/
noncomputable def normSq (ψ : HIdx → ℂ) : ℝ :=
  ∑ ij : HIdx, ‖ψ ij‖ ^ 2

/-- `ρ` admits a Schmidt-number decomposition of order at most `k`: it is a finite convex
combination of projectors onto unit vectors of Schmidt rank at most `k`. -/
def HasSchmidtNumberLe (ρ : Op) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (ψ : ι → HIdx → ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, normSq (ψ i) = 1) ∧ (∀ i, schmidtRank (ψ i) ≤ k) ∧
    ρ = ∑ i, (p i : ℂ) • projector (ψ i)

/-- The Schmidt number of a density matrix: the least `k` admitting such a decomposition. -/
noncomputable def schmidtNumber (ρ : Op) : ℕ :=
  sInf {k : ℕ | HasSchmidtNumberLe ρ k}

/-- Main question: existence of a PPT density matrix on two ququarts with Schmidt number
at least three. -/
theorem main : ∃ ρ : Op, IsDensity ρ ∧ IsPPT ρ ∧ 3 ≤ schmidtNumber ρ := by
  sorry

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts