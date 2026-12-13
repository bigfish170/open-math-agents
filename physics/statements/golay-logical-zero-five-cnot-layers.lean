import Mathlib

/-!
Formal statement of the physics problem golay-logical-zero-five-cnot-layers:
Can five layers prepare the Golay logical zero with at most 44 CNOTs?
https://lefttosolve.com/physics/p/golay-logical-zero-five-cnot-layers

The cyclic binary Golay code `C ⊆ 𝔽₂²³` is spanned by the coefficient vectors of `x^j g(x)` for
`0 ≤ j ≤ 11`, with `g(x) = 1 + x² + x⁴ + x⁵ + x⁶ + x¹⁰ + x¹¹`. Coordinates are ordered from `x⁰`
to `x²²`. Let `Cᵖ` be the dual under the binary dot product. The target state is
`|0_G⟩ = 2^{-11/2} ∑_{c ∈ Cᵖ} |c⟩`.

Start in `|0⟩^{⊗23}`. A two-qubit layer is a set of CNOTs on pairwise disjoint pairs of distinct
wires (either direction, arbitrary connectivity). Arbitrary single-qubit Clifford gates (generated
by `H` and `S = diag(1,i)` up to phase) may be applied before, between and after the layers. No
auxiliaries, measurements or postselection. Require exact equality with `|0_G⟩` up to global phase.

Question: does there exist such a circuit with at most 44 CNOTs in at most five layers?

State the problem EXACTLY (same system, quantities, limits and conventions). The body of `main`
stays `sorry`: people review the statement word by word before any proof counts.
Written by @bigfish170.
-/

open scoped BigOperators ComplexConjugate

namespace OMA.Physics.golay_logical_zero_five_cnot_layers

/-- Twenty-three qubit wires. -/
abbrev Wire := Fin 23

/-- Computational basis labels as bitstrings on the 23 wires. -/
abbrev Basis := Wire → ZMod 2

/-- Pure states as amplitude functions on the computational basis (unnormalized allowed; we
compare up to a global complex phase). -/
abbrev State := Basis → ℂ

/-- Binary dot product on `𝔽₂²³`. -/
def dot (x y : Basis) : ZMod 2 :=
  ∑ i : Wire, x i * y i

/-- Generator polynomial `g(x) = 1 + x² + x⁴ + x⁵ + x⁶ + x¹⁰ + x¹¹` as a bitstring of coefficients. -/
def golayGenerator : Basis := fun i =>
  if i.val ∈ ({0, 2, 4, 5, 6, 10, 11} : Finset ℕ) then 1 else 0

/-- Cyclic shift of a bitstring by `j` positions (coefficients of `x^j · p(x)` mod `x²³ - 1`). -/
def cyclicShift (j : ℕ) (v : Basis) : Basis := fun i =>
  v ⟨(i.val + 23 - j % 23) % 23, by omega⟩

/-- The cyclic binary Golay code: span of `{x^j g(x) : 0 ≤ j ≤ 11}` over `𝔽₂`. -/
def GolayCode : Set Basis :=
  Submodule.span (ZMod 2)
    (Set.range fun j : Fin 12 => cyclicShift j.val golayGenerator) |>.carrier

/-- Dual code `Cᵖ` under the binary dot product. -/
def GolayDual : Set Basis :=
  {c : Basis | ∀ x ∈ GolayCode, dot c x = 0}

/-- Target logical-zero state of the `[[23,1,7]]` quantum Golay code (unnormalized:
`∑_{c ∈ Cᵖ} |c⟩`; the physical state is this times `2^{-11/2}`). -/
noncomputable def logicalZero : State := fun b => by
  classical
  exact if b ∈ GolayDual then 1 else 0

/-- Global-phase equality of two (possibly unnormalized) pure states. -/
def EqualUpToPhase (ψ φ : State) : Prop :=
  ∃ α : ℂ, α ≠ 0 ∧ ∀ b : Basis, ψ b = α * φ b

/-- Computational-basis all-zero state. -/
def ketZero : State := fun b => if b = fun _ => 0 then 1 else 0

/-- Hadamard on a single wire (acts on amplitudes in the computational basis). -/
noncomputable def applyH (w : Wire) (ψ : State) : State := fun b =>
  (ψ (Function.update b w 0) + (if b w = 1 then -1 else 1) * ψ (Function.update b w 1)) / Real.sqrt 2

/-- Phase gate `S = diag(1, i)` on a single wire. -/
noncomputable def applyS (w : Wire) (ψ : State) : State := fun b =>
  (if b w = 1 then Complex.I else 1) * ψ b

/-- CNOT with control `c` and target `t` (`c ≠ t`): flips the target bit when the control is `1`. -/
def applyCNOT (c t : Wire) (ψ : State) : State := fun b =>
  ψ (Function.update b t (b t + b c))

/-- A single-qubit Clifford circuit fragment: a finite word in `{H, S}` on specified wires. -/
inductive LocalClifford : Type
  | id : LocalClifford
  | H : Wire → LocalClifford → LocalClifford
  | S : Wire → LocalClifford → LocalClifford

/-- Evaluate a local Clifford word on a state. -/
noncomputable def evalLocal : LocalClifford → State → State
  | .id, ψ => ψ
  | .H w rest, ψ => evalLocal rest (applyH w ψ)
  | .S w rest, ψ => evalLocal rest (applyS w ψ)

/-- One CNOT gate as an ordered pair `(control, target)` of distinct wires. -/
structure CNOTGate where
  control : Wire
  target : Wire
  distinct : control ≠ target

/-- A two-qubit layer: CNOTs on pairwise disjoint wires. -/
structure Layer where
  gates : List CNOTGate
  pairwiseDisjoint :
    gates.Pairwise fun g h =>
      ({g.control, g.target} : Finset Wire) ∩ {h.control, h.target} = ∅

/-- Number of CNOTs in a layer. -/
def Layer.size (L : Layer) : ℕ := L.gates.length

/-- Apply every CNOT in a layer (order irrelevant when wires are disjoint). -/
def evalLayer (L : Layer) (ψ : State) : State :=
  L.gates.foldl (fun s g => applyCNOT g.control g.target s) ψ

/--
A Golay preparation circuit: local Cliffords interleaved with at most five CNOT layers,
starting from `|0⟩^{⊗23}`.
-/
structure Circuit where
  pre : LocalClifford
  layers : List (Layer × LocalClifford)
  layers_le_five : layers.length ≤ 5
  totalCNOTs : ℕ
  totalCNOTs_eq : totalCNOTs = (layers.map (fun p => p.1.size)).sum
  totalCNOTs_le : totalCNOTs ≤ 44

/-- Evaluate the circuit on `|0⟩^{⊗23}`. -/
noncomputable def Circuit.eval (C : Circuit) : State :=
  C.layers.foldl (fun ψ p => evalLocal p.2 (evalLayer p.1 ψ)) (evalLocal C.pre ketZero)

/--
Existence of a ≤5-layer, ≤44-CNOT Clifford+CNOT circuit preparing the Golay logical zero
up to global phase.
-/
def Existence : Prop :=
  ∃ C : Circuit, EqualUpToPhase C.eval logicalZero

theorem main : Existence := by
  sorry

end OMA.Physics.golay_logical_zero_five_cnot_layers
