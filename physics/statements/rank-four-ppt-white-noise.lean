import Mathlib

/-!
Formal statement of the physics problem rank-four-ppt-white-noise:
White-noise robustness of rank-four three-qubit PPT states
https://lefttosolve.com/physics/p/rank-four-ppt-white-noise

Let `H = (ℂ²)^⊗3` with the computational product basis indexed by `i ∈ {0,1}³`. For a matrix
`ρ` on `H` and qubit index `r ∈ {0,1,2}`, the partial transpose `ρ^{Γ_r}` swaps the `r`-th
coordinates of the bra and ket indices. A density matrix is PPT across all three cuts if `ρ`
and each `ρ^{Γ_r}` are positive semidefinite and `Tr ρ = 1`.

A state is fully separable if it is a finite convex combination of pure product projectors
`|a ⊗ b ⊗ c⟩⟨a ⊗ b ⊗ c|` with unit vectors `a,b,c ∈ ℂ²`. Mixing white noise at level `λ` gives
`(1-λ)ρ + λ I_8/8`.

Question: for every rank-exactly-four PPT density matrix `ρ` on `H`, is
`(1-λ₀)ρ + λ₀ I_8/8` fully separable at `λ₀ = 1 - 1/√2`?

(Qian–Zhang, arXiv:2611.24473, Section 6 question 1; the GHZ-diagonal example attains this
threshold.)

State the problem EXACTLY (same system, quantities, limits and conventions). The body of `main`
stays `sorry`: people review the statement word by word before any proof counts.
Written by @bigfish170.
-/

open Matrix

namespace OMA.Physics.rank_four_ppt_white_noise

/-- One qubit. -/
abbrev Qubit := Fin 2

/-- Computational basis indices for three qubits: bitstrings of length 3. -/
abbrev HIdx := Qubit × Qubit × Qubit

/-- Operators on `H = (ℂ²)^⊗3`. -/
abbrev Op := Matrix HIdx HIdx ℂ

/-- Replace coordinate `r` of a bitstring `i` by the corresponding coordinate of `j`. -/
def replaceCoord (r : Fin 3) (i j : HIdx) : HIdx :=
  match r with
  | 0 => (j.1, i.2.1, i.2.2)
  | 1 => (i.1, j.2.1, i.2.2)
  | 2 => (i.1, i.2.1, j.2.2)

/-- Partial transpose on qubit `r`: `ρ^{Γ_r}_{i,j} = ρ_{i[r←j_r], j[r←i_r]}`. -/
def partialTranspose (r : Fin 3) (ρ : Op) : Op :=
  of fun i j => ρ (replaceCoord r i j) (replaceCoord r j i)

/-- Density matrix: Hermitian positive semidefinite of trace one. -/
def IsDensity (ρ : Op) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- PPT across all three bipartite cuts. -/
def IsPPT (ρ : Op) : Prop :=
  IsDensity ρ ∧ ∀ r : Fin 3, (partialTranspose r ρ).PosSemidef

/-- Euclidean norm squared of a qubit vector. -/
noncomputable def qubitNormSq (v : Qubit → ℂ) : ℝ :=
  ∑ b : Qubit, ‖v b‖ ^ 2

/-- Pure product vector `a ⊗ b ⊗ c` as amplitudes on `HIdx`. -/
def productAmp (a b c : Qubit → ℂ) : HIdx → ℂ :=
  fun i => a i.1 * b i.2.1 * c i.2.2

/-- Rank-one projector `|ψ⟩⟨ψ|`. -/
def projector (ψ : HIdx → ℂ) : Op :=
  vecMulVec ψ (star ψ)

/-- Fully separable: finite convex combination of pure three-qubit product projectors. -/
def IsFullySeparable (ρ : Op) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (a b c : ι → Qubit → ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, qubitNormSq (a i) = 1) ∧
    (∀ i, qubitNormSq (b i) = 1) ∧
    (∀ i, qubitNormSq (c i) = 1) ∧
    ρ = ∑ i, (p i : ℂ) • projector (productAmp (a i) (b i) (c i))

/-- White-noise mixture `(1-λ)ρ + λ I/8`. -/
noncomputable def whiteNoiseMix (λ : ℝ) (ρ : Op) : Op :=
  ((1 - λ : ℝ) : ℂ) • ρ + ((λ : ℂ) / 8) • (1 : Op)

/-- The candidate universal threshold `λ₀ = 1 - 1/√2`. -/
noncomputable def lambda0 : ℝ :=
  1 - (Real.sqrt 2)⁻¹

/--
Universal claim: every rank-four three-qubit PPT state becomes fully separable after mixing
white noise at level `λ₀ = 1 - 1/√2`.
-/
def UniversalThreshold : Prop :=
  ∀ ρ : Op, IsPPT ρ → ρ.rank = 4 → IsFullySeparable (whiteNoiseMix lambda0 ρ)

theorem main : UniversalThreshold := by
  sorry

end OMA.Physics.rank_four_ppt_white_noise
