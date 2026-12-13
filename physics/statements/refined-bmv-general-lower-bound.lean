import Mathlib

/-!
Formal statement of the physics problem refined-bmv-general-lower-bound:
General Lower Bound of the Refined Bessis–Moussa–Villani Conjecture
https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound

Let `d, n, m` be positive integers and let `H, K ∈ M_d(ℂ)` be Hermitian. Set `A = e^H` and
`B = e^K` (matrix exponentials). Let `𝒲_{n,m}(A,B)` be the set of words with exactly `n` factors
`A` and `m` factors `B` (each distinct ordering once). Define
`𝒜_{n,m}(A,B) = 1/C(n+m,n) ∑_{W ∈ 𝒲} Re Tr(W)`.

Question: is `𝒜_{n,m}(e^H, e^K) ≥ Tr(e^{nH+mK})` for every such choice?

This is only the lower bound of Hägele's refinement of BMV (upper bound disproved by Cha–Lee;
special cases of the lower bound reported by Hägele and others; general case open / OQP M14).

State the problem EXACTLY (same system, quantities, limits and conventions). The body of `main`
stays `sorry`: people review the statement word by word before any proof counts.
Written by @bigfish170.
-/

open Matrix Finset

namespace OMA.Physics.refined_bmv_general_lower_bound

/-- Matrix product of the word with `A` in the positions belonging to `s` and `B` elsewhere. -/
noncomputable def wordProduct {d n m : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (s : Finset (Fin (n + m))) : Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn fun i : Fin (n + m) => if i ∈ s then A else B).prod

/--
The refined BMV average
`𝒜_{n,m}(A,B) = 1/C(n+m,n) ∑_{|s|=n} Re Tr(word_s(A,B))`.
-/
noncomputable def refinedAverage {d n m : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  let words : Finset (Finset (Fin (n + m))) :=
    univ.filter fun s => s.card = n
  ((n + m).choose n : ℝ)⁻¹ * ∑ s ∈ words, (wordProduct A B s).trace.re

/--
Lower-bound claim of the refined BMV conjecture: for all positive dimensions and word lengths,
and all Hermitian `H, K`,
`𝒜_{n,m}(e^H, e^K) ≥ Tr(e^{nH+mK})` (right-hand side read as a real via the real part of the
trace; it is real for Hermitian exponents).
-/
def LowerBound : Prop :=
  ∀ (d n m : ℕ), 0 < d → 0 < n → 0 < m →
    ∀ (H K : Matrix (Fin d) (Fin d) ℂ), H.IsHermitian → K.IsHermitian →
      refinedAverage (n := n) (m := m) (Matrix.exp H) (Matrix.exp K) ≥
        (Matrix.exp ((n : ℂ) • H + (m : ℂ) • K)).trace.re

theorem main : LowerBound := by
  sorry

end OMA.Physics.refined_bmv_general_lower_bound
