import Mathlib

/-!
Formal statement of the physics problem minimum-symmetric-qubit-code-three-errors:
Minimum length of a permutation-invariant qubit code correcting three errors
https://lefttosolve.com/physics/p/minimum-symmetric-qubit-code-three-errors

Is `37` the least number `n` of physical qubits in a fully permutation-invariant code encoding
one logical qubit and correcting all errors on at most three qubits?

An admissible code on `n` qubits is the span of two orthonormal vectors `c₀, c₁ ∈ (ℂ²)^⊗n`,
each fixed by every permutation of the tensor factors, such that the Knill–Laflamme conditions
hold for every Pauli string of weight at most `6` (at most six non-identity factors):
`⟨c_a, P c_b⟩ = λ_P δ_{ab}`.

The target asks whether an admissible code exists at `n = 37` and whether every admissible code
has `n ≥ 37` (Bond–Minář–Ozols–Safavi-Naini–Visnevskyi Conjecture 3.1 at `t = 3`).

State the problem EXACTLY (same system, quantities, limits and conventions). The body of `main`
stays `sorry`: people review the statement word by word before any proof counts.
Written by @bigfish170.
-/

open scoped BigOperators

namespace OMA.Physics.minimum_symmetric_qubit_code_three_errors

/-- Single-qubit Pauli labels, including the identity. -/
inductive Pauli
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- Computational basis bit. -/
abbrev Bit := Fin 2

/-- Amplitude vector on `n` qubits in the computational basis. -/
abbrev Amp (n : ℕ) := (Fin n → Bit) → ℂ

/-- Standard Hermitian inner product on amplitude vectors. -/
noncomputable def inner {n : ℕ} (ψ φ : Amp n) : ℂ :=
  ∑ x : Fin n → Bit, star (ψ x) * φ x

/-- Norm squared. -/
noncomputable def normSq {n : ℕ} (ψ : Amp n) : ℝ :=
  (inner ψ ψ).re

/--
Action of a single Pauli on a basis bit: returns `(phase, output bit)`.
Conventions: `X|b⟩ = |1-b⟩`, `Y|b⟩ = i (-1)^b |1-b⟩`, `Z|b⟩ = (-1)^b |b⟩`.
-/
noncomputable def pauliOnBit : Pauli → Bit → ℂ × Bit
  | .I, b => (1, b)
  | .X, b => (1, ⟨1 - b.val, by omega⟩)
  | .Y, b => (Complex.I * ((-1 : ℂ) ^ b.val), ⟨1 - b.val, by omega⟩)
  | .Z, b => (((-1 : ℂ) ^ b.val), b)

/-- Pauli string applied to a computational basis vector: overall phase and image bitstring. -/
noncomputable def pauliOnBasis {n : ℕ} (P : Fin n → Pauli) (x : Fin n → Bit) :
    ℂ × (Fin n → Bit) :=
  (∏ i : Fin n, (pauliOnBit (P i) (x i)).1, fun i => (pauliOnBit (P i) (x i)).2)

/--
Linear action of a Pauli string on amplitudes. Because each single-qubit Pauli maps basis
vectors to phase times a single basis vector and is an involution on supports,
`(Pψ)(y) = α(f(y)) · ψ(f(y))` where `P|f(y)⟩ = α(f(y)) |y⟩`.
-/
noncomputable def applyPauli {n : ℕ} (P : Fin n → Pauli) (ψ : Amp n) : Amp n := fun y =>
  let xf := (pauliOnBasis P y).2
  let α := (pauliOnBasis P xf).1
  α * ψ xf

/-- Weight: number of non-identity factors. -/
def weight {n : ℕ} (P : Fin n → Pauli) : ℕ :=
  (Finset.univ.filter fun i : Fin n => P i ≠ Pauli.I).card

/-- Permute tensor factors of an amplitude vector: `(σ • ψ)(x) = ψ(x ∘ σ)`. -/
def permuteAmp {n : ℕ} (σ : Equiv.Perm (Fin n)) (ψ : Amp n) : Amp n :=
  fun x => ψ (x ∘ σ)

/-- Fully permutation-invariant amplitude vector. -/
def IsPermutationInvariant {n : ℕ} (ψ : Amp n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), permuteAmp σ ψ = ψ

/--
Knill–Laflamme condition for correcting arbitrary errors on up to three qubits: every Pauli
string of weight at most `6` acts as a scalar on the codespace (diagonal in the logical basis).
-/
def SatisfiesKnillLaflamme {n : ℕ} (c0 c1 : Amp n) : Prop :=
  ∀ (P : Fin n → Pauli), weight P ≤ 6 →
    ∃ λP : ℂ,
      inner c0 (applyPauli P c0) = λP ∧
      inner c1 (applyPauli P c1) = λP ∧
      inner c0 (applyPauli P c1) = 0 ∧
      inner c1 (applyPauli P c0) = 0

/-- Orthonormal logical pair. -/
def IsOrthonormalPair {n : ℕ} (c0 c1 : Amp n) : Prop :=
  inner c0 c0 = 1 ∧ inner c1 c1 = 1 ∧ inner c0 c1 = 0

/-- An admissible permutation-invariant one-logical-qubit three-error-correcting code on `n`
qubits. -/
def IsAdmissibleCode (n : ℕ) : Prop :=
  ∃ c0 c1 : Amp n,
    IsOrthonormalPair c0 c1 ∧
    IsPermutationInvariant c0 ∧
    IsPermutationInvariant c1 ∧
    SatisfiesKnillLaflamme c0 c1

/--
Minimality claim: `37` is the least length of an admissible fully permutation-invariant
three-error-correcting qubit code.
-/
def MinimalLengthIs37 : Prop :=
  IsAdmissibleCode 37 ∧ ∀ n : ℕ, IsAdmissibleCode n → 37 ≤ n

theorem main : MinimalLengthIs37 := by
  sorry

end OMA.Physics.minimum_symmetric_qubit_code_three_errors
