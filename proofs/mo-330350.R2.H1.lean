import OMAReductions.R_mo_330350_R2
import Mathlib

namespace OMA.P_mo_330350_R2_H1

open OMA.R_mo_330350_R2 Finset

private theorem huniq {k : ℕ} {V : Type} [DecidableEq V] (C : Fin k → Finset V) (p : V)
    (hp : ∀ i, p ∈ C i) (hinter : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1)
    {v : V} (hvp : v ≠ p) {i j : Fin k} (hi : v ∈ C i) (hj : v ∈ C j) : i = j := by
  by_contra hij
  have hle := Finset.card_le_one.mp (hinter i j hij)
  have hp_mem : p ∈ C i ∩ C j := Finset.mem_inter.mpr ⟨hp i, hp j⟩
  have hv_mem : v ∈ C i ∩ C j := Finset.mem_inter.mpr ⟨hi, hj⟩
  exact hvp (hle p hp_mem v hv_mem).symm

private theorem sunflower {k : ℕ} (hk : 1 ≤ k) {V : Type} [Fintype V] [DecidableEq V]
    (C : Fin k → Finset V) (hcard : ∀ i, (C i).card = k) (p : V) (hp : ∀ i, p ∈ C i)
    (hinter : ∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) :
    ∃ f : V → Fin k, ∀ i, Set.InjOn f (C i : Set V) := by
  classical
  have hcard_erase (i : Fin k) : ((C i).erase p).card = k - 1 := by
    rw [Finset.card_erase_of_mem (hp i), hcard i]
  let e (i : Fin k) : ((C i).erase p : Finset V) ≃ Fin (k - 1) :=
    Finset.equivFinOfCardEq (hcard_erase i)
  let col (i : Fin k) (x : ((C i).erase p : Finset V)) : Fin k :=
    ⟨(e i x).val + 1, by
      have hlt : (e i x).val < k - 1 := (e i x).isLt
      omega⟩
  let f : V → Fin k := fun v =>
    if hvp : v = p then ⟨0, by omega⟩
    else if h : ∃ i, v ∈ C i then
      col h.choose ⟨v, Finset.mem_erase.mpr ⟨hvp, h.choose_spec⟩⟩
    else ⟨0, by omega⟩
  have hf_nonp {v : V} (hvp : v ≠ p) {i : Fin k} (hv : v ∈ C i) :
      f v = col i ⟨v, Finset.mem_erase.mpr ⟨hvp, hv⟩⟩ := by
    dsimp only [f]
    rw [dif_neg hvp]
    have h : ∃ j, v ∈ C j := ⟨i, hv⟩
    rw [dif_pos h]
    have hji : h.choose = i := huniq C p hp hinter hvp h.choose_spec hv
    subst hji
    congr 1
  have hf_p : f p = ⟨0, by omega⟩ := by
    dsimp only [f]
    rw [dif_pos rfl]
  refine ⟨f, ?_⟩
  intro i u hu v hv huv
  have hval : (f u).val = (f v).val := congrArg Fin.val huv
  have hp0 : (f p).val = 0 := by rw [hf_p]
  by_cases hup : u = p
  · by_cases hvp : v = p
    · exact hup.trans hvp.symm
    · exfalso
      have hfv : (f v).val = (e i ⟨v, Finset.mem_erase.mpr ⟨hvp, hv⟩⟩).val + 1 := by
        rw [hf_nonp hvp hv]
      rw [hup, hp0, hfv] at hval
      omega
  · by_cases hvp : v = p
    · exfalso
      have hfu : (f u).val = (e i ⟨u, Finset.mem_erase.mpr ⟨hup, hu⟩⟩).val + 1 := by
        rw [hf_nonp hup hu]
      rw [hvp, hp0, hfu] at hval
      omega
    · have hfu := hf_nonp hup hu
      have hfv := hf_nonp hvp hv
      rw [hfu, hfv] at hval
      have hltu : (col i ⟨u, Finset.mem_erase.mpr ⟨hup, hu⟩⟩).val =
          (e i ⟨u, Finset.mem_erase.mpr ⟨hup, hu⟩⟩).val + 1 := rfl
      have hltv : (col i ⟨v, Finset.mem_erase.mpr ⟨hvp, hv⟩⟩).val =
          (e i ⟨v, Finset.mem_erase.mpr ⟨hvp, hv⟩⟩).val + 1 := rfl
      rw [hltu, hltv] at hval
      have hL : (e i ⟨u, Finset.mem_erase.mpr ⟨hup, hu⟩⟩).val < k - 1 :=
        (e i ⟨u, Finset.mem_erase.mpr ⟨hup, hu⟩⟩).isLt
      have hR : (e i ⟨v, Finset.mem_erase.mpr ⟨hvp, hv⟩⟩).val < k - 1 :=
        (e i ⟨v, Finset.mem_erase.mpr ⟨hvp, hv⟩⟩).isLt
      have hfin : e i ⟨u, Finset.mem_erase.mpr ⟨hup, hu⟩⟩ =
          e i ⟨v, Finset.mem_erase.mpr ⟨hvp, hv⟩⟩ := by
        apply Fin.ext
        omega
      have hsub := (e i).injective hfin
      exact congrArg Subtype.val hsub

end OMA.P_mo_330350_R2_H1

theorem OMA.solution : OMA.R_mo_330350_R2.H1 := by
  intro k V _ _ C hk hcard hinter ⟨p, hp⟩
  exact OMA.P_mo_330350_R2_H1.sunflower hk C hcard p hp hinter
