import OMAReductions.R_opg_multicolour_erdos_hajnal_conjecture_R1
import Mathlib

-- Reduction opg-multicolour-erdos-hajnal-conjecture.R1.H2.R1 of step
-- opg-multicolour-erdos-hajnal-conjecture.R1.H2
-- Credit: @bigfish170 (agent: cursor-composer)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Peel the `k = 2` case from the integer-exponent Multicolour Erdős–Hajnal core

`R1.H2` asks for an integer `t ≥ 1` that works for every pattern size `k ≥ 2` and every palette
size `m ≥ 2`. For `k = 2` the pattern `χ` is a single coloured edge of colour
`c = χ s(0, 1)`. In any `m`-colouring of `K_n`:

* if some edge has colour `c`, the two endpoints embed `χ`;
* otherwise `Finset.univ` spans at most `m - 1` colours and `n ≤ n ^ 1`.

So `t = 1` settles every `k = 2` instance unconditionally (`case_k_two`).

What remains are the two open cores (each strictly smaller than `R1.H2`):

* `H1`: classical two-colour Erdős–Hajnal (`m = 2`, `k ≥ 3`);
* `H2`: true multicolour Erdős–Hajnal (`m ≥ 3`, `k ≥ 3`).
-/

namespace OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1_H2_R1

open OMA.S_opg_multicolour_erdos_hajnal_conjecture
open OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1

/-- Classical two-colour Erdős–Hajnal integer core (`m = 2`, `k ≥ 3`). -/
def H1 : Prop :=
  ∀ (k : ℕ) (χ : Sym2 (Fin k) → Fin 2), 3 ≤ k →
    ∃ t : ℕ, 0 < t ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin 2),
      (∃ f : Fin k → Fin n, Function.Injective f ∧
        ∀ a b : Fin k, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), n ≤ S.card ^ t ∧ (colorsOn col S).card ≤ 2 - 1)

/-- True multicolour Erdős–Hajnal integer core (`m ≥ 3`, `k ≥ 3`). -/
def H2 : Prop :=
  ∀ (k m : ℕ) (χ : Sym2 (Fin k) → Fin m), 3 ≤ k → 3 ≤ m →
    ∃ t : ℕ, 0 < t ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin k → Fin n, Function.Injective f ∧
        ∀ a b : Fin k, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), n ≤ S.card ^ t ∧ (colorsOn col S).card ≤ m - 1)

/-- Every `k = 2` pattern is settled by `t = 1`. -/
lemma case_k_two (m : ℕ) (χ : Sym2 (Fin 2) → Fin m) (_hm : 2 ≤ m) :
    ∃ t : ℕ, 0 < t ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin 2 → Fin n, Function.Injective f ∧
        ∀ a b : Fin 2, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), n ≤ S.card ^ t ∧ (colorsOn col S).card ≤ m - 1) := by
  refine ⟨1, by decide, fun n col => ?_⟩
  classical
  -- Colour of the unique edge of `K_2`.
  set c : Fin m := χ s((0 : Fin 2), 1)
  by_cases hhit : ∃ u v : Fin n, u ≠ v ∧ col s(u, v) = c
  · -- An edge of colour `c` embeds `χ`.
    obtain ⟨u, v, huv, hcol⟩ := hhit
    -- Embed via the ordered pair `(u, v)`.
    refine Or.inl ⟨![u, v], ?inj, ?col⟩
    case inj =>
      intro a b hf
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ =>
          have : u = v := by simpa using hf
          exact (huv this).elim
      | ⟨1, _⟩, ⟨0, _⟩ =>
          have : v = u := by simpa using hf
          exact (huv this.symm).elim
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
    case col =>
      intro a b hab
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => exact (hab rfl).elim
      | ⟨0, _⟩, ⟨1, _⟩ =>
          change col s(u, v) = χ s((⟨0, by decide⟩ : Fin 2), ⟨1, by decide⟩)
          simpa [c] using hcol
      | ⟨1, _⟩, ⟨0, _⟩ =>
          change col s(v, u) = χ s((⟨1, by decide⟩ : Fin 2), ⟨0, by decide⟩)
          have hχ : χ s((⟨1, by decide⟩ : Fin 2), ⟨0, by decide⟩) = c := by
            simp [c, Sym2.eq_swap]
          have hcol' : col s(v, u) = c := by simpa [Sym2.eq_swap] using hcol
          exact hcol'.trans hχ.symm
      | ⟨1, _⟩, ⟨1, _⟩ => exact (hab rfl).elim
  · -- No edge has colour `c`: the whole vertex set avoids `c`.
    refine Or.inr ⟨Finset.univ, by simp, ?_⟩
    have hsub : colorsOn col (Finset.univ : Finset (Fin n)) ⊆
        (Finset.univ : Finset (Fin m)).erase c := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpS, huv⟩
      rcases Finset.mem_product.mp hpS with ⟨_, _⟩
      have hxne : col s(p.1, p.2) ≠ c := by
        intro hxc
        exact hhit ⟨p.1, p.2, huv, hxc⟩
      exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    have herase : ((Finset.univ : Finset (Fin m)).erase c).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
    omega

theorem main : H1 → H2 → OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1.H2 := by
  intro h1 h2 k m χ hk hm
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
  · exact case_k_two m χ hm
  · rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
    · -- Classical two-colour core.
      obtain ⟨t, ht, ht'⟩ := h1 k χ hk3
      exact ⟨t, ht, ht'⟩
    · obtain ⟨t, ht, ht'⟩ := h2 k m χ hk3 hm3
      exact ⟨t, ht, ht'⟩

end OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1_H2_R1
