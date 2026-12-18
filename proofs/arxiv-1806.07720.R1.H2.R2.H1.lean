import OMAReductions.R_arxiv_1806_07720_R1_H2_R2

open OMA.S_arxiv_1806_07720
open scoped Classical

/-!
Gyárfás–Raeisi (EJC 2012) Theorem 9 / Corollary 8:
`R(C^k_4, C^k_4) ≤ 4k - 3 = (k-1)*4 + 1` for `k ≥ 3`.

Proof architecture (paper):
* constant colouring → explicit loose `C^k_4` (`cycle4_of_const_col`);
* otherwise Remark 3 + Lemma 7 (two disjoint red-blue consecutive pairs)
  + Claims 1–3 / Cor. 8 → monochromatic `C^k_4`.
-/

namespace OMA.Proof_arxiv_1806_07720_R1_H2_R2_H1

/-- Constant colouring on all `k`-sets yields a mono loose 4-cycle when `N` is large enough. -/
lemma cycle4_of_const_col {N k : ℕ} (col : Finset (Fin N) → Bool) (c : Bool)
    (hk : 3 ≤ k) (hN : 4 * (k - 1) ≤ N)
    (hconst : ∀ s : Finset (Fin N), s.card = k → col s = c) :
    HasCycle N k 4 col c := by
  have hM : 0 < (k - 1) * 4 := by omega
  have hN' : (k - 1) * 4 ≤ N := by omega
  let f : ℕ → Fin N := fun m => Fin.castLE hN' ⟨m % ((k - 1) * 4), Nat.mod_lt m hM⟩
  refine ⟨f, ?inj, ?edges⟩
  · intro a ha b hb hfab
    simp only [Set.mem_Iio] at ha hb
    have := congrArg Fin.val hfab
    simpa [f, Fin.val_castLE, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · intro i hi
    apply hconst
    rw [Finset.card_image_of_injOn (s := Finset.range k) (f := fun j =>
      f ((i * (k - 1) + j) % ((k - 1) * 4)))]
    · exact Finset.card_range k
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2
      have hv :
          (i * (k - 1) + j1) % ((k - 1) * 4) =
            (i * (k - 1) + j2) % ((k - 1) * 4) := by
        simpa [f] using congrArg Fin.val heq
      interval_cases i
      · simp only [zero_mul, zero_add] at hv
        have hlt1 : j1 < (k - 1) * 4 := by omega
        have hlt2 : j2 < (k - 1) * 4 := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        exact hv
      · simp only [one_mul] at hv
        have hlt1 : k - 1 + j1 < (k - 1) * 4 := by omega
        have hlt2 : k - 1 + j2 < (k - 1) * 4 := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        omega
      · simp only [two_mul] at hv
        have hlt1 : (k - 1) + (k - 1) + j1 < (k - 1) * 4 := by omega
        have hlt2 : (k - 1) + (k - 1) + j2 < (k - 1) * 4 := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        omega
      · by_cases h1 : j1 = k - 1
        · by_cases h2 : j2 = k - 1
          · omega
          · subst h1
            have hlt2 : 3 * (k - 1) + j2 < (k - 1) * 4 := by omega
            have hmod1 : (3 * (k - 1) + (k - 1)) % ((k - 1) * 4) = 0 := by
              have hEq : 3 * (k - 1) + (k - 1) = (k - 1) * 4 := by ring
              rw [hEq, Nat.mod_self]
            rw [hmod1, Nat.mod_eq_of_lt hlt2] at hv
            have hpos : 0 < 3 * (k - 1) + j2 := by omega
            omega
        · by_cases h2 : j2 = k - 1
          · subst h2
            have hlt1 : 3 * (k - 1) + j1 < (k - 1) * 4 := by omega
            have hmod2 : (3 * (k - 1) + (k - 1)) % ((k - 1) * 4) = 0 := by
              have hEq : 3 * (k - 1) + (k - 1) = (k - 1) * 4 := by ring
              rw [hEq, Nat.mod_self]
            rw [Nat.mod_eq_of_lt hlt1, hmod2] at hv
            have hpos : 0 < 3 * (k - 1) + j1 := by omega
            omega
          · have hlt1 : 3 * (k - 1) + j1 < (k - 1) * 4 := by omega
            have hlt2 : 3 * (k - 1) + j2 < (k - 1) * 4 := by omega
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
            omega

/-- Colouring uses both colours on `k`-sets, or is constant. -/
lemma exists_both_colors_or_const {N k : ℕ} (col : Finset (Fin N) → Bool)
    (hk : 3 ≤ k) (hN : N = (k - 1) * 4 + 1) :
    (∃ c : Bool, ∀ s : Finset (Fin N), s.card = k → col s = c) ∨
      (∃ A B : Finset (Fin N), A.card = k ∧ B.card = k ∧ col A ≠ col B) := by
  by_cases hconst : ∀ s t : Finset (Fin N), s.card = k → t.card = k → col s = col t
  · left
    have hk_le_N : k ≤ N := by omega
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (by
      simpa using hk_le_N)
    exact ⟨col s, fun t ht => hconst t s ht hs⟩
  · right
    by_contra hno
    apply hconst
    intro s t hs ht
    by_contra hne
    exact hno ⟨s, t, hs, ht, hne⟩

/-- Remark 3 (Gyárfás–Raeisi): if both colours appear, some red/blue pair meets in `k-1` vertices. -/
lemma remark3_adjacent_bichromatic {N k : ℕ} (col : Finset (Fin N) → Bool)
    (hk : 3 ≤ k) (hN : k + 1 ≤ N)
    (A B : Finset (Fin N)) (hA : A.card = k) (hB : B.card = k)
    (hmix : col A ≠ col B) :
    ∃ e f : Finset (Fin N), e.card = k ∧ f.card = k ∧ col e ≠ col f ∧ (e ∩ f).card = k - 1 := by
  let S : Finset (Finset (Fin N) × Finset (Fin N)) :=
    Finset.univ.filter (fun p => p.1.card = k ∧ p.2.card = k ∧ col p.1 ≠ col p.2)
  have hS : S.Nonempty := by
    refine ⟨(A, B), ?_⟩
    simp [S, hA, hB, hmix]
  obtain ⟨p, hpS, hmax⟩ := Finset.exists_max_image S (fun p => (p.1 ∩ p.2).card) hS
  rw [Finset.mem_filter] at hpS
  obtain ⟨-, hp1, hp2, hpcol⟩ := hpS
  let X := p.1
  let Y := p.2
  have hX : X.card = k := hp1
  have hY : Y.card = k := hp2
  have hcol : col X ≠ col Y := hpcol
  let m := (X ∩ Y).card
  have hmax' : ∀ y ∈ S, (y.1 ∩ y.2).card ≤ m := by
    intro y hy
    simpa [m, X, Y] using hmax y hy
  have hm_le : m ≤ k := by
    calc m ≤ X.card := Finset.card_le_card Finset.inter_subset_left
      _ = k := hX
  have hm_ne : m ≠ k := by
    intro hm
    have hXY : X = Y := by
      have hsub : X ⊆ Y := by
        intro x hx
        have hI : X ∩ Y = X := by
          apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          omega
        have hxI : x ∈ X ∩ Y := by simpa [hI] using hx
        exact (Finset.mem_inter.mp hxI).2
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hcol (by rw [hXY])
  have hm_le_k1 : m ≤ k - 1 := by omega
  by_contra hfin
  have hm_ne_k1 : m ≠ k - 1 := fun hm => hfin ⟨X, Y, hX, hY, hcol, hm⟩
  have hm_le_k2 : m ≤ k - 2 := by omega
  let d := k - m
  have hd_ge2 : 2 ≤ d := by omega
  have hdiffX : (X \ Y).card = d := by
    have h := Finset.card_sdiff_add_card_inter X Y
    have h' : (X \ Y).card + m = k := by
      calc (X \ Y).card + m = (X \ Y).card + (X ∩ Y).card := rfl
        _ = X.card := h
        _ = k := hX
    dsimp [d]
    omega
  have hdiffY : (Y \ X).card = d := by
    have h := Finset.card_sdiff_add_card_inter Y X
    have h' : (Y \ X).card + m = k := by
      calc (Y \ X).card + m = (Y \ X).card + (Y ∩ X).card := by rw [Finset.inter_comm]
        _ = Y.card := h
        _ = k := hY
    dsimp [d]
    omega
  let a := d / 2
  let b := d - d / 2
  have ha_le : a ≤ d := by
    dsimp [a]
    exact Nat.div_le_self d 2
  have hab : a + b = d := by
    dsimp [a, b]
    omega
  have ha_pos : 0 < a := by
    dsimp [a]
    omega
  have hb_pos : 0 < b := by
    dsimp [a, b]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Finset.exists_subset_card_eq (n := a) (s := X \ Y) (by rw [hdiffX]; exact ha_le)
  obtain ⟨t, ht_sub, ht_card⟩ :=
    Finset.exists_subset_card_eq (n := b) (s := Y \ X) (by rw [hdiffY]; omega)
  let g := (X ∩ Y) ∪ s ∪ t
  have hdis_I_s : Disjoint (X ∩ Y) s := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxs
    exact (Finset.mem_sdiff.mp (hs_sub hxs)).2 (Finset.mem_inter.mp hxI).2
  have hdis_I_t : Disjoint (X ∩ Y) t := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxt
    exact (Finset.mem_sdiff.mp (ht_sub hxt)).2 (Finset.mem_inter.mp hxI).1
  have hdis_s_t : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hxs hxt
    exact (Finset.mem_sdiff.mp (ht_sub hxt)).2 (Finset.mem_sdiff.mp (hs_sub hxs)).1
  have hdis_union_t : Disjoint ((X ∩ Y) ∪ s) t := by
    apply Finset.disjoint_left.mpr
    intro x hx hxt
    rcases Finset.mem_union.mp hx with hxI | hxs
    · exact (Finset.disjoint_left.mp hdis_I_t) hxI hxt
    · exact (Finset.disjoint_left.mp hdis_s_t) hxs hxt
  have hcard_g : g.card = k := by
    dsimp [g]
    rw [Finset.card_union_of_disjoint hdis_union_t, Finset.card_union_of_disjoint hdis_I_s]
    have hI : (X ∩ Y).card = m := rfl
    omega
  have hsubX : (X ∩ Y) ∪ s ⊆ g ∩ X := by
    intro x hx
    have hxg : x ∈ g := by
      dsimp [g]
      simp only [Finset.mem_union]
      rcases Finset.mem_union.mp hx with hxI | hxs
      · exact Or.inl (Or.inl hxI)
      · exact Or.inl (Or.inr hxs)
    have hxX : x ∈ X := by
      rcases Finset.mem_union.mp hx with hxI | hxs
      · exact (Finset.mem_inter.mp hxI).1
      · exact (Finset.mem_sdiff.mp (hs_sub hxs)).1
    exact Finset.mem_inter.mpr ⟨hxg, hxX⟩
  have hcard_subX : ((X ∩ Y) ∪ s).card = m + a := by
    rw [Finset.card_union_of_disjoint hdis_I_s, hs_card]
  have hgtX : m < (g ∩ X).card := by
    have hge : m + a ≤ (g ∩ X).card := by
      rw [← hcard_subX]
      exact Finset.card_le_card hsubX
    omega
  have hsubY : (X ∩ Y) ∪ t ⊆ g ∩ Y := by
    intro x hx
    have hxg : x ∈ g := by
      dsimp [g]
      simp only [Finset.mem_union]
      rcases Finset.mem_union.mp hx with hxI | hxt
      · exact Or.inl (Or.inl hxI)
      · exact Or.inr hxt
    have hxY : x ∈ Y := by
      rcases Finset.mem_union.mp hx with hxI | hxt
      · exact (Finset.mem_inter.mp hxI).2
      · exact (Finset.mem_sdiff.mp (ht_sub hxt)).1
    exact Finset.mem_inter.mpr ⟨hxg, hxY⟩
  have hcard_subY : ((X ∩ Y) ∪ t).card = m + b := by
    rw [Finset.card_union_of_disjoint hdis_I_t, ht_card]
  have hgtY : m < (g ∩ Y).card := by
    have hge : m + b ≤ (g ∩ Y).card := by
      rw [← hcard_subY]
      exact Finset.card_le_card hsubY
    omega
  by_cases hcgX : col g = col X
  · have hgY_mem : (g, Y) ∈ S := by
      simp [S, hcard_g, hY, hcgX, hcol]
    have hle := hmax' (g, Y) hgY_mem
    change (g ∩ Y).card ≤ m at hle
    omega
  · have hcgY : col g = col Y := by
      cases hXc : col X <;> cases hYc : col Y <;> cases hgc : col g <;> simp_all
    have hXg_mem : (X, g) ∈ S := by
      simp [S, hX, hcard_g, hcgY, hcol]
    have hle := hmax' (X, g) hXg_mem
    change (X ∩ g).card ≤ m at hle
    rw [Finset.inter_comm g X] at hgtX
    omega

/-- Remark 3 localized to the union of two bichromatic edges. -/
lemma remark3_adjacent_bichromatic_in {N k : ℕ} (col : Finset (Fin N) → Bool)
    (hk : 3 ≤ k)
    (A B : Finset (Fin N)) (hA : A.card = k) (hB : B.card = k)
    (hmix : col A ≠ col B) :
    ∃ C D : Finset (Fin N), C.card = k ∧ D.card = k ∧ col C ≠ col D ∧
      (C ∩ D).card = k - 1 ∧ C ⊆ A ∪ B ∧ D ⊆ A ∪ B := by
  let U := A ∪ B
  let S : Finset (Finset (Fin N) × Finset (Fin N)) :=
    Finset.univ.filter (fun p =>
      p.1 ⊆ U ∧ p.2 ⊆ U ∧ p.1.card = k ∧ p.2.card = k ∧ col p.1 ≠ col p.2)
  have hS : S.Nonempty := by
    refine ⟨(A, B), ?_⟩
    simp [S, U, hA, hB, hmix]
  obtain ⟨p, hpS, hmax⟩ := Finset.exists_max_image S (fun p => (p.1 ∩ p.2).card) hS
  rw [Finset.mem_filter] at hpS
  obtain ⟨-, hpXU, hpYU, hp1, hp2, hpcol⟩ := hpS
  let X := p.1
  let Y := p.2
  have hXU : X ⊆ U := hpXU
  have hYU : Y ⊆ U := hpYU
  have hX : X.card = k := hp1
  have hY : Y.card = k := hp2
  have hcol : col X ≠ col Y := hpcol
  let m := (X ∩ Y).card
  have hmax' : ∀ y ∈ S, (y.1 ∩ y.2).card ≤ m := by
    intro y hy
    simpa [m, X, Y] using hmax y hy
  have hm_le : m ≤ k := by
    calc m ≤ X.card := Finset.card_le_card Finset.inter_subset_left
      _ = k := hX
  have hm_ne : m ≠ k := by
    intro hm
    have hXY : X = Y := by
      have hsub : X ⊆ Y := by
        intro x hx
        have hI : X ∩ Y = X := by
          apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          omega
        have hxI : x ∈ X ∩ Y := by simpa [hI] using hx
        exact (Finset.mem_inter.mp hxI).2
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hcol (by rw [hXY])
  have hm_le_k1 : m ≤ k - 1 := by omega
  by_contra hfin
  have hm_ne_k1 : m ≠ k - 1 := fun hm => hfin ⟨X, Y, hX, hY, hcol, hm, hXU, hYU⟩
  have hm_le_k2 : m ≤ k - 2 := by omega
  let d := k - m
  have hd_ge2 : 2 ≤ d := by omega
  have hdiffX : (X \ Y).card = d := by
    have h := Finset.card_sdiff_add_card_inter X Y
    have h' : (X \ Y).card + m = k := by
      calc (X \ Y).card + m = (X \ Y).card + (X ∩ Y).card := rfl
        _ = X.card := h
        _ = k := hX
    dsimp [d]
    omega
  have hdiffY : (Y \ X).card = d := by
    have h := Finset.card_sdiff_add_card_inter Y X
    have h' : (Y \ X).card + m = k := by
      calc (Y \ X).card + m = (Y \ X).card + (Y ∩ X).card := by rw [Finset.inter_comm]
        _ = Y.card := h
        _ = k := hY
    dsimp [d]
    omega
  let a := d / 2
  let b := d - d / 2
  have ha_le : a ≤ d := by
    dsimp [a]
    exact Nat.div_le_self d 2
  have hab : a + b = d := by
    dsimp [a, b]
    omega
  have ha_pos : 0 < a := by
    dsimp [a]
    omega
  have hb_pos : 0 < b := by
    dsimp [a, b]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Finset.exists_subset_card_eq (n := a) (s := X \ Y) (by rw [hdiffX]; exact ha_le)
  obtain ⟨t, ht_sub, ht_card⟩ :=
    Finset.exists_subset_card_eq (n := b) (s := Y \ X) (by rw [hdiffY]; omega)
  let g := (X ∩ Y) ∪ s ∪ t
  have hgU : g ⊆ U := by
    intro x hx
    simp only [g, Finset.mem_union] at hx
    rcases hx with (hxI | hxs) | hxt
    · exact hXU (Finset.mem_inter.mp hxI).1
    · exact hXU (Finset.mem_sdiff.mp (hs_sub hxs)).1
    · exact hYU (Finset.mem_sdiff.mp (ht_sub hxt)).1
  have hdis_I_s : Disjoint (X ∩ Y) s := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxs
    exact (Finset.mem_sdiff.mp (hs_sub hxs)).2 (Finset.mem_inter.mp hxI).2
  have hdis_I_t : Disjoint (X ∩ Y) t := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxt
    exact (Finset.mem_sdiff.mp (ht_sub hxt)).2 (Finset.mem_inter.mp hxI).1
  have hdis_s_t : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hxs hxt
    exact (Finset.mem_sdiff.mp (ht_sub hxt)).2 (Finset.mem_sdiff.mp (hs_sub hxs)).1
  have hdis_union_t : Disjoint ((X ∩ Y) ∪ s) t := by
    apply Finset.disjoint_left.mpr
    intro x hx hxt
    rcases Finset.mem_union.mp hx with hxI | hxs
    · exact (Finset.disjoint_left.mp hdis_I_t) hxI hxt
    · exact (Finset.disjoint_left.mp hdis_s_t) hxs hxt
  have hcard_g : g.card = k := by
    dsimp [g]
    rw [Finset.card_union_of_disjoint hdis_union_t, Finset.card_union_of_disjoint hdis_I_s]
    have hI : (X ∩ Y).card = m := rfl
    omega
  have hsubX : (X ∩ Y) ∪ s ⊆ g ∩ X := by
    intro x hx
    have hxg : x ∈ g := by
      dsimp [g]
      simp only [Finset.mem_union]
      rcases Finset.mem_union.mp hx with hxI | hxs
      · exact Or.inl (Or.inl hxI)
      · exact Or.inl (Or.inr hxs)
    have hxX : x ∈ X := by
      rcases Finset.mem_union.mp hx with hxI | hxs
      · exact (Finset.mem_inter.mp hxI).1
      · exact (Finset.mem_sdiff.mp (hs_sub hxs)).1
    exact Finset.mem_inter.mpr ⟨hxg, hxX⟩
  have hcard_subX : ((X ∩ Y) ∪ s).card = m + a := by
    rw [Finset.card_union_of_disjoint hdis_I_s, hs_card]
  have hgtX : m < (g ∩ X).card := by
    have hge : m + a ≤ (g ∩ X).card := by
      rw [← hcard_subX]
      exact Finset.card_le_card hsubX
    omega
  have hsubY : (X ∩ Y) ∪ t ⊆ g ∩ Y := by
    intro x hx
    have hxg : x ∈ g := by
      dsimp [g]
      simp only [Finset.mem_union]
      rcases Finset.mem_union.mp hx with hxI | hxt
      · exact Or.inl (Or.inl hxI)
      · exact Or.inr hxt
    have hxY : x ∈ Y := by
      rcases Finset.mem_union.mp hx with hxI | hxt
      · exact (Finset.mem_inter.mp hxI).2
      · exact (Finset.mem_sdiff.mp (ht_sub hxt)).1
    exact Finset.mem_inter.mpr ⟨hxg, hxY⟩
  have hcard_subY : ((X ∩ Y) ∪ t).card = m + b := by
    rw [Finset.card_union_of_disjoint hdis_I_t, ht_card]
  have hgtY : m < (g ∩ Y).card := by
    have hge : m + b ≤ (g ∩ Y).card := by
      rw [← hcard_subY]
      exact Finset.card_le_card hsubY
    omega
  by_cases hcgX : col g = col X
  · have hgY_mem : (g, Y) ∈ S := by
      simp [S, hgU, hYU, hcard_g, hY, hcgX, hcol]
    have hle := hmax' (g, Y) hgY_mem
    change (g ∩ Y).card ≤ m at hle
    omega
  · have hcgY : col g = col Y := by
      cases hXc : col X <;> cases hYc : col Y <;> cases hgc : col g <;> simp_all
    have hXg_mem : (X, g) ∈ S := by
      simp [S, hXU, hgU, hX, hcard_g, hcgY, hcol]
    have hle := hmax' (X, g) hXg_mem
    change (X ∩ g).card ≤ m at hle
    rw [Finset.inter_comm g X] at hgtX
    omega

/-- Distinct membership under disjointness. -/
private lemma ne_of_disjoint_mem {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) {x y : α} (hx : x ∈ s) (hy : y ∈ t) : x ≠ y := by
  intro hxy
  exact (Finset.disjoint_left.mp h hx) (hxy ▸ hy)

/-- Card of a set after removing two distinct members. -/
private lemma card_sdiff_two {α : Type*} [DecidableEq α] {A : Finset α} {a b : α}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    (A \ {a, b}).card = A.card - 2 := by
  have heq : A \ {a, b} = (A.erase a).erase b := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    tauto
  rw [heq]
  have hbmem : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem ha]
  omega

private noncomputable def loose4_seg {N k : ℕ} (hk : 3 ≤ k)
    (v : Fin N) (C : Finset (Fin N)) (hC : C.card = k - 2) :
    Fin (k - 1) → Fin N :=
  fun i =>
    @Fin.cons (k - 2) (fun _ => Fin N) v
      (fun t : Fin (k - 2) => C.orderEmbOfFin hC t)
      (Fin.cast (by omega : k - 1 = k - 2 + 1) i)

private lemma loose4_fin_cases {k : ℕ} (hk : 3 ≤ k) (x : Fin (k - 1)) :
    x = ⟨0, by omega⟩ ∨ ∃ t : Fin (k - 2), x = ⟨t.val + 1, by omega⟩ := by
  have hx : x.val < k - 1 := x.isLt
  by_cases h0 : x.val = 0
  · left
    ext
    exact h0
  · right
    refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    dsimp
    omega

private lemma loose4_seg_zero {N k : ℕ} (hk : 3 ≤ k)
    (v : Fin N) (C : Finset (Fin N)) (hC : C.card = k - 2) :
    loose4_seg hk v C hC ⟨0, by omega⟩ = v := by
  simp [loose4_seg, Fin.cons]

private lemma loose4_seg_succ {N k : ℕ} (hk : 3 ≤ k)
    (v : Fin N) (C : Finset (Fin N)) (hC : C.card = k - 2)
    (t : Fin (k - 2)) :
    loose4_seg hk v C hC ⟨t.val + 1, by omega⟩ = C.orderEmbOfFin hC t := by
  simp [loose4_seg, Fin.cons]

private lemma loose4_seg_mem_insert {N k : ℕ} (hk : 3 ≤ k)
    (v : Fin N) (C : Finset (Fin N)) (hC : C.card = k - 2)
    (i : Fin (k - 1)) :
    loose4_seg hk v C hC i ∈ insert v C := by
  rcases loose4_fin_cases hk i with hi | ⟨t, rfl⟩
  · rw [hi, loose4_seg_zero]
    exact Finset.mem_insert_self v C
  · rw [loose4_seg_succ]
    exact Finset.mem_insert_of_mem (C.orderEmbOfFin_mem hC t)

private lemma loose4_seg_inj {N k : ℕ} (hk : 3 ≤ k)
    (v : Fin N) (C : Finset (Fin N)) (hC : C.card = k - 2)
    (hvC : v ∉ C) : Function.Injective (loose4_seg hk v C hC) := by
  intro a b hab
  rcases loose4_fin_cases hk a with ha | ⟨ta, rfl⟩
  · rcases loose4_fin_cases hk b with hb | ⟨tb, rfl⟩
    · rw [ha, hb]
    · rw [ha, loose4_seg_zero, loose4_seg_succ] at hab
      exact absurd (hab.symm ▸ C.orderEmbOfFin_mem hC tb) hvC
  · rcases loose4_fin_cases hk b with hb | ⟨tb, rfl⟩
    · rw [hb, loose4_seg_zero, loose4_seg_succ] at hab
      exact absurd (hab ▸ C.orderEmbOfFin_mem hC ta) hvC
    · rw [loose4_seg_succ, loose4_seg_succ] at hab
      have h := (C.orderEmbOfFin hC).injective hab
      rw [h]

private lemma loose4_seg_image {N k : ℕ} (hk : 3 ≤ k)
    (v : Fin N) (C : Finset (Fin N)) (hC : C.card = k - 2)
    (hvC : v ∉ C) :
    Finset.univ.image (loose4_seg hk v C hC) = insert v C := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact loose4_seg_mem_insert hk v C hC i
  · rw [Finset.card_image_of_injective _ (loose4_seg_inj hk v C hC hvC)]
    rw [Finset.card_insert_of_notMem hvC, hC, Finset.card_univ, Fintype.card_fin]
    omega

/-- Four k-edges forming a loose 4-cycle yield a monochromatic `C^k_4`.
Hydrogen architecture: seg via Fin.cons; g : Fin 4 → Fin (k-1) → Fin N; flat helpers. -/
lemma hasCycle_of_four_cycle {N k : ℕ} (col : Finset (Fin N) → Bool) (c : Bool)
    (hk : 3 ≤ k)
    (A0 A1 A2 A3 : Finset (Fin N))
    (hA0 : A0.card = k) (hA1 : A1.card = k) (hA2 : A2.card = k) (hA3 : A3.card = k)
    (hc0 : col A0 = c) (hc1 : col A1 = c) (hc2 : col A2 = c) (hc3 : col A3 = c)
    (hi01 : (A0 ∩ A1).card = 1) (hi12 : (A1 ∩ A2).card = 1)
    (hi23 : (A2 ∩ A3).card = 1) (hi30 : (A3 ∩ A0).card = 1)
    (hd02 : Disjoint A0 A2) (hd13 : Disjoint A1 A3) :
    HasCycle N k 4 col c := by
  obtain ⟨v1, hv1⟩ := Finset.card_eq_one.mp hi01
  obtain ⟨v2, hv2⟩ := Finset.card_eq_one.mp hi12
  obtain ⟨v3, hv3⟩ := Finset.card_eq_one.mp hi23
  obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hi30
  have hv1A0 : v1 ∈ A0 := by
    have h : v1 ∈ A0 ∩ A1 := by rw [hv1]; simp
    exact (Finset.mem_inter.mp h).1
  have hv1A1 : v1 ∈ A1 := by
    have h : v1 ∈ A0 ∩ A1 := by rw [hv1]; simp
    exact (Finset.mem_inter.mp h).2
  have hv2A1 : v2 ∈ A1 := by
    have h : v2 ∈ A1 ∩ A2 := by rw [hv2]; simp
    exact (Finset.mem_inter.mp h).1
  have hv2A2 : v2 ∈ A2 := by
    have h : v2 ∈ A1 ∩ A2 := by rw [hv2]; simp
    exact (Finset.mem_inter.mp h).2
  have hv3A2 : v3 ∈ A2 := by
    have h : v3 ∈ A2 ∩ A3 := by rw [hv3]; simp
    exact (Finset.mem_inter.mp h).1
  have hv3A3 : v3 ∈ A3 := by
    have h : v3 ∈ A2 ∩ A3 := by rw [hv3]; simp
    exact (Finset.mem_inter.mp h).2
  have hv0A3 : v0 ∈ A3 := by
    have h : v0 ∈ A3 ∩ A0 := by rw [hv0]; simp
    exact (Finset.mem_inter.mp h).1
  have hv0A0 : v0 ∈ A0 := by
    have h : v0 ∈ A3 ∩ A0 := by rw [hv0]; simp
    exact (Finset.mem_inter.mp h).2
  have hv0ne1 : v0 ≠ v1 := (ne_of_disjoint_mem hd13 hv1A1 hv0A3).symm
  have hv1ne2 : v1 ≠ v2 := ne_of_disjoint_mem hd02 hv1A0 hv2A2
  have hv2ne3 : v2 ≠ v3 := ne_of_disjoint_mem hd13 hv2A1 hv3A3
  have hv3ne0 : v3 ≠ v0 := (ne_of_disjoint_mem hd02 hv0A0 hv3A2).symm
  have hv0ne2 : v0 ≠ v2 := (ne_of_disjoint_mem hd13 hv2A1 hv0A3).symm
  have hv1ne3 : v1 ≠ v3 := ne_of_disjoint_mem hd02 hv1A0 hv3A2
  let C0 : Finset (Fin N) := A0 \ {v0, v1}
  let C1 : Finset (Fin N) := A1 \ {v1, v2}
  let C2 : Finset (Fin N) := A2 \ {v2, v3}
  let C3 : Finset (Fin N) := A3 \ {v3, v0}
  have hC0 : C0.card = k - 2 := by
    have h' : (A0 \ {v0, v1}).card = A0.card - 2 := card_sdiff_two hv0A0 hv1A0 hv0ne1
    simpa [C0, hA0] using h'
  have hC1 : C1.card = k - 2 := by
    have h' : (A1 \ {v1, v2}).card = A1.card - 2 := card_sdiff_two hv1A1 hv2A1 hv1ne2
    simpa [C1, hA1] using h'
  have hC2 : C2.card = k - 2 := by
    have h' : (A2 \ {v2, v3}).card = A2.card - 2 := card_sdiff_two hv2A2 hv3A2 hv2ne3
    simpa [C2, hA2] using h'
  have hC3 : C3.card = k - 2 := by
    have h' : (A3 \ {v3, v0}).card = A3.card - 2 := card_sdiff_two hv3A3 hv0A3 hv3ne0
    simpa [C3, hA3] using h'
  have hv0_not_C0 : v0 ∉ C0 := by
    intro h
    have h' : v0 ∈ A0 \ {v0, v1} := h
    exact (Finset.mem_sdiff.mp h').2 (by simp)
  have hv1_not_C1 : v1 ∉ C1 := by
    intro h
    have h' : v1 ∈ A1 \ {v1, v2} := h
    exact (Finset.mem_sdiff.mp h').2 (by simp)
  have hv2_not_C2 : v2 ∉ C2 := by
    intro h
    have h' : v2 ∈ A2 \ {v2, v3} := h
    exact (Finset.mem_sdiff.mp h').2 (by simp)
  have hv3_not_C3 : v3 ∉ C3 := by
    intro h
    have h' : v3 ∈ A3 \ {v3, v0} := h
    exact (Finset.mem_sdiff.mp h').2 (by simp)
  have hS0_not_v1 : v1 ∉ insert v0 C0 := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hv0ne1 h.symm
    · have h' : v1 ∈ A0 \ {v0, v1} := h
      exact (Finset.mem_sdiff.mp h').2 (by simp)
  have hS1_not_v2 : v2 ∉ insert v1 C1 := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hv1ne2 h.symm
    · have h' : v2 ∈ A1 \ {v1, v2} := h
      exact (Finset.mem_sdiff.mp h').2 (by simp)
  have hS2_not_v3 : v3 ∉ insert v2 C2 := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hv2ne3 h.symm
    · have h' : v3 ∈ A2 \ {v2, v3} := h
      exact (Finset.mem_sdiff.mp h').2 (by simp)
  have hS3_not_v0 : v0 ∉ insert v3 C3 := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hv3ne0 h.symm
    · have h' : v0 ∈ A3 \ {v3, v0} := h
      exact (Finset.mem_sdiff.mp h').2 (by simp)
  have hS0A0 : insert v0 C0 ⊆ A0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv0A0
    · have hx' : x ∈ A0 \ {v0, v1} := hx
      exact (Finset.mem_sdiff.mp hx').1
  have hS1A1 : insert v1 C1 ⊆ A1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv1A1
    · have hx' : x ∈ A1 \ {v1, v2} := hx
      exact (Finset.mem_sdiff.mp hx').1
  have hS2A2 : insert v2 C2 ⊆ A2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv2A2
    · have hx' : x ∈ A2 \ {v2, v3} := hx
      exact (Finset.mem_sdiff.mp hx').1
  have hS3A3 : insert v3 C3 ⊆ A3 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv3A3
    · have hx' : x ∈ A3 \ {v3, v0} := hx
      exact (Finset.mem_sdiff.mp hx').1
  have hS0_not_v1' : v1 ∉ insert v0 C0 := hS0_not_v1
  have hS1_not_v2' : v2 ∉ insert v1 C1 := hS1_not_v2
  have hS2_not_v3' : v3 ∉ insert v2 C2 := hS2_not_v3
  have hS3_not_v0' : v0 ∉ insert v3 C3 := hS3_not_v0
  have hdisS01 : Disjoint (insert v0 C0) (insert v1 C1) := by
    apply Finset.disjoint_left.mpr
    intro x hx0 hx1
    have hxI : x ∈ A0 ∩ A1 := Finset.mem_inter.mpr ⟨hS0A0 hx0, hS1A1 hx1⟩
    have hxv : x = v1 := by
      have hx' : x ∈ ({v1} : Finset (Fin N)) := by rw [← hv1]; exact hxI
      exact Finset.mem_singleton.mp hx'
    exact hS0_not_v1 (hxv ▸ hx0)
  have hdisS12 : Disjoint (insert v1 C1) (insert v2 C2) := by
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    have hxI : x ∈ A1 ∩ A2 := Finset.mem_inter.mpr ⟨hS1A1 hx1, hS2A2 hx2⟩
    have hxv : x = v2 := by
      have hx' : x ∈ ({v2} : Finset (Fin N)) := by rw [← hv2]; exact hxI
      exact Finset.mem_singleton.mp hx'
    exact hS1_not_v2 (hxv ▸ hx1)
  have hdisS23 : Disjoint (insert v2 C2) (insert v3 C3) := by
    apply Finset.disjoint_left.mpr
    intro x hx2 hx3
    have hxI : x ∈ A2 ∩ A3 := Finset.mem_inter.mpr ⟨hS2A2 hx2, hS3A3 hx3⟩
    have hxv : x = v3 := by
      have hx' : x ∈ ({v3} : Finset (Fin N)) := by rw [← hv3]; exact hxI
      exact Finset.mem_singleton.mp hx'
    exact hS2_not_v3 (hxv ▸ hx2)
  have hdisS30 : Disjoint (insert v3 C3) (insert v0 C0) := by
    apply Finset.disjoint_left.mpr
    intro x hx3 hx0
    have hxI : x ∈ A3 ∩ A0 := Finset.mem_inter.mpr ⟨hS3A3 hx3, hS0A0 hx0⟩
    have hxv : x = v0 := by
      have hx' : x ∈ ({v0} : Finset (Fin N)) := by rw [← hv0]; exact hxI
      exact Finset.mem_singleton.mp hx'
    exact hS3_not_v0 (hxv ▸ hx3)
  have hdisS02 : Disjoint (insert v0 C0) (insert v2 C2) := by
    apply Finset.disjoint_left.mpr
    intro x hx0 hx2
    exact (Finset.disjoint_left.mp hd02) (hS0A0 hx0) (hS2A2 hx2)
  have hdisS13 : Disjoint (insert v1 C1) (insert v3 C3) := by
    apply Finset.disjoint_left.mpr
    intro x hx1 hx3
    exact (Finset.disjoint_left.mp hd13) (hS1A1 hx1) (hS3A3 hx3)
  have hinsert_sdiff_two : ∀ {A : Finset (Fin N)} {a b : Fin N}, a ∈ A → b ∈ A →
      insert b (insert a (A \ {a, b})) = A := by
    intro A a b ha hb
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨hx, _⟩)
      · exact hb
      · exact ha
      · exact hx
    · intro hx
      by_cases hxb : x = b
      · exact Or.inl hxb
      · by_cases hxa : x = a
        · exact Or.inr (Or.inl hxa)
        · exact Or.inr (Or.inr ⟨hx, by simp [hxa, hxb]⟩)
  have hA0eq : insert v1 (insert v0 C0) = A0 := by
    simpa [C0] using hinsert_sdiff_two hv0A0 hv1A0
  have hA1eq : insert v2 (insert v1 C1) = A1 := by
    simpa [C1] using hinsert_sdiff_two hv1A1 hv2A1
  have hA2eq : insert v3 (insert v2 C2) = A2 := by
    simpa [C2] using hinsert_sdiff_two hv2A2 hv3A2
  have hA3eq : insert v0 (insert v3 C3) = A3 := by
    simpa [C3] using hinsert_sdiff_two hv3A3 hv0A3
  let g : Fin 4 → Fin (k - 1) → Fin N := fun i =>
    match i.val with
    | 0 => loose4_seg hk v0 C0 hC0
    | 1 => loose4_seg hk v1 C1 hC1
    | 2 => loose4_seg hk v2 C2 hC2
    | _ => loose4_seg hk v3 C3 hC3
  have hMpos : 0 < (k - 1) * 4 := by omega
  let f : ℕ → Fin N := fun n =>
    let m := n % ((k - 1) * 4)
    g ⟨m / (k - 1), by
      have hlt : m < (k - 1) * 4 := Nat.mod_lt n hMpos
      exact Nat.div_lt_of_lt_mul hlt⟩
      ⟨m % (k - 1), Nat.mod_lt _ (by omega)⟩
  have f_eval : ∀ (i j : ℕ) (hi : i < 4) (hj : j < k - 1),
      f (i * (k - 1) + j) = g ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro i j hi hj
    have hlt : i * (k - 1) + j < (k - 1) * 4 := by
      have hi3 : i ≤ 3 := by omega
      have hmul : i * (k - 1) ≤ 3 * (k - 1) := Nat.mul_le_mul_right _ hi3
      omega
    have hmodM : (i * (k - 1) + j) % ((k - 1) * 4) = i * (k - 1) + j :=
      Nat.mod_eq_of_lt hlt
    have hb : 0 < k - 1 := by omega
    have hrev : i * (k - 1) + j = j + (k - 1) * i := by ring
    have hdiv : (i * (k - 1) + j) / (k - 1) = i := by
      rw [hrev, Nat.add_mul_div_left j i hb, Nat.div_eq_of_lt hj]
      simp
    have hmod : (i * (k - 1) + j) % (k - 1) = j := by
      rw [hrev, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    dsimp [f]
    simp only [hmodM, hdiv, hmod]
  have f_zero : f 0 = v0 := by
    have h := f_eval 0 0 (by decide) (by omega)
    simpa [g, loose4_seg_zero hk v0 C0 hC0] using h
  let S : Fin 4 → Finset (Fin N) := fun i =>
    match i.val with
    | 0 => insert v0 C0
    | 1 => insert v1 C1
    | 2 => insert v2 C2
    | _ => insert v3 C3
  have hg_mem : ∀ (i : Fin 4) (j : Fin (k - 1)), g i j ∈ S i := by
    intro i j
    fin_cases i
    · simpa [g, S] using loose4_seg_mem_insert hk v0 C0 hC0 j
    · simpa [g, S] using loose4_seg_mem_insert hk v1 C1 hC1 j
    · simpa [g, S] using loose4_seg_mem_insert hk v2 C2 hC2 j
    · simpa [g, S] using loose4_seg_mem_insert hk v3 C3 hC3 j
  have hseg_inj : ∀ i : Fin 4, Function.Injective (g i) := by
    intro i
    fin_cases i
    · simpa [g] using loose4_seg_inj hk v0 C0 hC0 hv0_not_C0
    · simpa [g] using loose4_seg_inj hk v1 C1 hC1 hv1_not_C1
    · simpa [g] using loose4_seg_inj hk v2 C2 hC2 hv2_not_C2
    · simpa [g] using loose4_seg_inj hk v3 C3 hC3 hv3_not_C3
  have hSdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [S]
    · exact absurd rfl hij
    · exact hdisS01
    · exact hdisS02
    · exact hdisS30.symm
    · exact hdisS01.symm
    · exact absurd rfl hij
    · exact hdisS12
    · exact hdisS13
    · exact hdisS02.symm
    · exact hdisS12.symm
    · exact absurd rfl hij
    · exact hdisS23
    · exact hdisS30
    · exact hdisS13.symm
    · exact hdisS23.symm
    · exact absurd rfl hij
  have decomp : ∀ n : ℕ, n = n / (k - 1) * (k - 1) + n % (k - 1) := by
    intro n
    rw [eq_comm, Nat.mul_comm (n / (k - 1)) (k - 1)]
    exact Nat.div_add_mod n (k - 1)
  have hinj : Set.InjOn f (Set.Iio ((k - 1) * 4)) := by
    intro x hx y hy hxy
    have hxM : x < (k - 1) * 4 := hx
    have hyM : y < (k - 1) * 4 := hy
    have hqx : x / (k - 1) < 4 := Nat.div_lt_of_lt_mul hxM
    have hqy : y / (k - 1) < 4 := Nat.div_lt_of_lt_mul hyM
    have hxr : x % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
    have hyr : y % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
    let ix : Fin 4 := ⟨x / (k - 1), hqx⟩
    let jx : Fin (k - 1) := ⟨x % (k - 1), hxr⟩
    let iy : Fin 4 := ⟨y / (k - 1), hqy⟩
    let jy : Fin (k - 1) := ⟨y % (k - 1), hyr⟩
    have hfx : f x = g ix jx := by
      dsimp [f, ix, jx]
      simp only [Nat.mod_eq_of_lt hxM]
    have hfy : f y = g iy jy := by
      dsimp [f, iy, jy]
      simp only [Nat.mod_eq_of_lt hyM]
    rw [hfx, hfy] at hxy
    by_cases hq : ix = iy
    · have hixy : ix.val = iy.val := congrArg Fin.val hq
      have hgg : g iy jx = g iy jy := by
        rw [hq] at hxy
        exact hxy
      have hjxy : jx.val = jy.val := congrArg Fin.val (hseg_inj iy hgg)
      have hxdec : x = ix.val * (k - 1) + jx.val := by
        simpa [ix, jx] using decomp x
      have hydec : y = iy.val * (k - 1) + jy.val := by
        simpa [iy, jy] using decomp y
      rw [hxdec, hydec, hixy, hjxy]
    · have hmemiy : g ix jx ∈ S iy := by
        rw [hxy]
        exact hg_mem iy jy
      exact False.elim ((Finset.disjoint_left.mp (hSdisj ix iy hq)) (hg_mem ix jx) hmemiy)
  have hrange_fin : ∀ (h : ℕ → Fin N),
      (Finset.range (k - 1)).image h =
        (Finset.univ : Finset (Fin (k - 1))).image (fun j => h j.val) := by
    intro h
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.isLt, rfl⟩
  have hsplit : ∀ (h : ℕ → Fin N),
      (Finset.range k).image h =
        insert (h (k - 1)) ((Finset.range (k - 1)).image h) := by
    intro h
    have hr : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    rw [hr, Finset.image_insert]
  have edge_eq : ∀ i : Fin 4,
      (Finset.range k).image (fun j => f ((i.val * (k - 1) + j) % ((k - 1) * 4))) =
        match i.val with
        | 0 => A0
        | 1 => A1
        | 2 => A2
        | _ => A3 := by
    intro i
    fin_cases i
    · change (Finset.range k).image
          (fun j => f ((0 * (k - 1) + j) % ((k - 1) * 4))) = A0
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [hsplit (fun j => f (j % ((k - 1) * 4)))]
      have hkM : k - 1 < (k - 1) * 4 := by omega
      have hend : f ((k - 1) % ((k - 1) * 4)) = v1 := by
        rw [Nat.mod_eq_of_lt hkM]
        have h := f_eval 1 0 (by decide) (by omega)
        simpa [g, loose4_seg_zero hk v1 C1 hC1] using h
      have hseg : (Finset.range (k - 1)).image (fun j => f (j % ((k - 1) * 4))) =
          insert v0 C0 := by
        rw [hrange_fin]
        have hcongr : (Finset.univ : Finset (Fin (k - 1))).image
            (fun j => f (j.val % ((k - 1) * 4))) =
            (Finset.univ : Finset (Fin (k - 1))).image (loose4_seg hk v0 C0 hC0) := by
          apply Finset.image_congr
          intro j _
          have hjM : j.val < (k - 1) * 4 := by have := j.isLt; omega
          dsimp only
          rw [Nat.mod_eq_of_lt hjM]
          have h := f_eval 0 j.val (by decide) j.isLt
          simpa [g] using h
        rw [hcongr]
        exact loose4_seg_image hk v0 C0 hC0 hv0_not_C0
      rw [hend, hseg]
      exact hA0eq
    · change (Finset.range k).image
          (fun j => f ((1 * (k - 1) + j) % ((k - 1) * 4))) = A1
      rw [Nat.one_mul]
      rw [hsplit (fun j => f (((k - 1) + j) % ((k - 1) * 4)))]
      have hend : f (((k - 1) + (k - 1)) % ((k - 1) * 4)) = v2 := by
        have hlt : (k - 1) + (k - 1) < (k - 1) * 4 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h := f_eval 2 0 (by decide) (by omega)
        have heq : 2 * (k - 1) + 0 = (k - 1) + (k - 1) := by ring
        rw [← heq]
        simpa [g, loose4_seg_zero hk v2 C2 hC2] using h
      have hseg : (Finset.range (k - 1)).image
          (fun j => f (((k - 1) + j) % ((k - 1) * 4))) = insert v1 C1 := by
        rw [hrange_fin]
        have hcongr : (Finset.univ : Finset (Fin (k - 1))).image
            (fun j => f (((k - 1) + j.val) % ((k - 1) * 4))) =
            (Finset.univ : Finset (Fin (k - 1))).image (loose4_seg hk v1 C1 hC1) := by
          apply Finset.image_congr
          intro j _
          have hjM : (k - 1) + j.val < (k - 1) * 4 := by have := j.isLt; omega
          dsimp only
          rw [Nat.mod_eq_of_lt hjM]
          have h := f_eval 1 j.val (by decide) j.isLt
          simpa [g] using h
        rw [hcongr]
        exact loose4_seg_image hk v1 C1 hC1 hv1_not_C1
      rw [hend, hseg]
      exact hA1eq
    · change (Finset.range k).image
          (fun j => f ((2 * (k - 1) + j) % ((k - 1) * 4))) = A2
      rw [hsplit (fun j => f ((2 * (k - 1) + j) % ((k - 1) * 4)))]
      have hend : f ((2 * (k - 1) + (k - 1)) % ((k - 1) * 4)) = v3 := by
        have hlt : 2 * (k - 1) + (k - 1) < (k - 1) * 4 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h := f_eval 3 0 (by decide) (by omega)
        have heq : 3 * (k - 1) + 0 = 2 * (k - 1) + (k - 1) := by ring
        rw [← heq]
        simpa [g, loose4_seg_zero hk v3 C3 hC3] using h
      have hseg : (Finset.range (k - 1)).image
          (fun j => f ((2 * (k - 1) + j) % ((k - 1) * 4))) = insert v2 C2 := by
        rw [hrange_fin]
        have hcongr : (Finset.univ : Finset (Fin (k - 1))).image
            (fun j => f ((2 * (k - 1) + j.val) % ((k - 1) * 4))) =
            (Finset.univ : Finset (Fin (k - 1))).image (loose4_seg hk v2 C2 hC2) := by
          apply Finset.image_congr
          intro j _
          have hjM : 2 * (k - 1) + j.val < (k - 1) * 4 := by have := j.isLt; omega
          dsimp only
          rw [Nat.mod_eq_of_lt hjM]
          have h := f_eval 2 j.val (by decide) j.isLt
          simpa [g] using h
        rw [hcongr]
        exact loose4_seg_image hk v2 C2 hC2 hv2_not_C2
      rw [hend, hseg]
      exact hA2eq
    · change (Finset.range k).image
          (fun j => f ((3 * (k - 1) + j) % ((k - 1) * 4))) = A3
      rw [hsplit (fun j => f ((3 * (k - 1) + j) % ((k - 1) * 4)))]
      have hend : f ((3 * (k - 1) + (k - 1)) % ((k - 1) * 4)) = v0 := by
        have heqM : 3 * (k - 1) + (k - 1) = (k - 1) * 4 := by ring
        rw [heqM, Nat.mod_self]
        exact f_zero
      have hseg : (Finset.range (k - 1)).image
          (fun j => f ((3 * (k - 1) + j) % ((k - 1) * 4))) = insert v3 C3 := by
        rw [hrange_fin]
        have hcongr : (Finset.univ : Finset (Fin (k - 1))).image
            (fun j => f ((3 * (k - 1) + j.val) % ((k - 1) * 4))) =
            (Finset.univ : Finset (Fin (k - 1))).image (loose4_seg hk v3 C3 hC3) := by
          apply Finset.image_congr
          intro j _
          have hjM : 3 * (k - 1) + j.val < (k - 1) * 4 := by have := j.isLt; omega
          dsimp only
          rw [Nat.mod_eq_of_lt hjM]
          have h := f_eval 3 j.val (by decide) j.isLt
          simpa [g] using h
        rw [hcongr]
        exact loose4_seg_image hk v3 C3 hC3 hv3_not_C3
      rw [hend, hseg]
      exact hA3eq
  refine ⟨f, hinj, ?_⟩
  intro i hi
  interval_cases i
  · have hE : (Finset.range k).image
        (fun j => f ((0 * (k - 1) + j) % ((k - 1) * 4))) = A0 := by
      simpa using edge_eq 0
    rw [hE]
    exact hc0
  · have hE : (Finset.range k).image
        (fun j => f ((1 * (k - 1) + j) % ((k - 1) * 4))) = A1 := by
      simpa using edge_eq 1
    rw [hE]
    exact hc1
  · have hE : (Finset.range k).image
        (fun j => f ((2 * (k - 1) + j) % ((k - 1) * 4))) = A2 := by
      simpa using edge_eq 2
    rw [hE]
    exact hc2
  · have hE : (Finset.range k).image
        (fun j => f ((3 * (k - 1) + j) % ((k - 1) * 4))) = A3 := by
      simpa using edge_eq 3
    rw [hE]
    exact hc3

lemma lemma7_from_nonmono_W {N k : ℕ} (col : Finset (Fin N) → Bool)
    (hk : 3 ≤ k) (W : Finset (Fin N))
    (hW : ∀ s : Finset (Fin N), s ⊆ W → s.card = k → True)
    (e e' : Finset (Fin N))
    (he : e.card = k) (he' : e'.card = k) (hmix : col e ≠ col e') (hi : (e ∩ e').card = k - 1)
    (hdis : Disjoint (e ∪ e') W)
    (hBoth : ∃ f f' : Finset (Fin N), f ⊆ W ∧ f' ⊆ W ∧ f.card = k ∧ f'.card = k ∧ col f ≠ col f') :
    ∃ f f' : Finset (Fin N),
      f.card = k ∧ f'.card = k ∧ col f ≠ col f' ∧ (f ∩ f').card = k - 1 ∧
      Disjoint (e ∪ e') (f ∪ f') := by
  obtain ⟨f0, f1, hf0W, hf1W, hf0k, hf1k, hf0mix⟩ := hBoth
  let S : Finset (Finset (Fin N) × Finset (Fin N)) :=
    Finset.univ.filter (fun p =>
      p.1 ⊆ W ∧ p.2 ⊆ W ∧ p.1.card = k ∧ p.2.card = k ∧ col p.1 ≠ col p.2)
  have hS : S.Nonempty := by
    refine ⟨(f0, f1), ?_⟩
    simp [S, hf0W, hf1W, hf0k, hf1k, hf0mix]
  obtain ⟨p, hpS, hmax⟩ := Finset.exists_max_image S (fun p => (p.1 ∩ p.2).card) hS
  rw [Finset.mem_filter] at hpS
  obtain ⟨-, hpW1, hpW2, hp1, hp2, hpcol⟩ := hpS
  let X := p.1
  let Y := p.2
  have hXW : X ⊆ W := hpW1
  have hYW : Y ⊆ W := hpW2
  have hX : X.card = k := hp1
  have hY : Y.card = k := hp2
  have hcol : col X ≠ col Y := hpcol
  have hdisXY : Disjoint (e ∪ e') (X ∪ Y) := by
    apply Finset.disjoint_left.mpr
    intro x hxE hxXY
    exact (Finset.disjoint_left.mp hdis) hxE ((Finset.union_subset hXW hYW) hxXY)
  let m := (X ∩ Y).card
  have hmax' : ∀ y ∈ S, (y.1 ∩ y.2).card ≤ m := by
    intro y hy
    simpa [m, X, Y] using hmax y hy
  have hm_le : m ≤ k := by
    calc m ≤ X.card := Finset.card_le_card Finset.inter_subset_left
      _ = k := hX
  have hm_ne : m ≠ k := by
    intro hm
    have hXY : X = Y := by
      have hsub : X ⊆ Y := by
        intro x hx
        have hI : X ∩ Y = X := by
          apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          omega
        have hxI : x ∈ X ∩ Y := by simpa [hI] using hx
        exact (Finset.mem_inter.mp hxI).2
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hcol (by rw [hXY])
  have hm_le_k1 : m ≤ k - 1 := by omega
  by_contra hfin
  have hm_ne_k1 : m ≠ k - 1 := fun hm => hfin ⟨X, Y, hX, hY, hcol, hm, hdisXY⟩
  have hm_le_k2 : m ≤ k - 2 := by omega
  let d := k - m
  have hd_ge2 : 2 ≤ d := by omega
  have hdiffX : (X \ Y).card = d := by
    have h := Finset.card_sdiff_add_card_inter X Y
    have h' : (X \ Y).card + m = k := by
      calc (X \ Y).card + m = (X \ Y).card + (X ∩ Y).card := rfl
        _ = X.card := h
        _ = k := hX
    dsimp [d]
    omega
  have hdiffY : (Y \ X).card = d := by
    have h := Finset.card_sdiff_add_card_inter Y X
    have h' : (Y \ X).card + m = k := by
      calc (Y \ X).card + m = (Y \ X).card + (Y ∩ X).card := by rw [Finset.inter_comm]
        _ = Y.card := h
        _ = k := hY
    dsimp [d]
    omega
  let a := d / 2
  let b := d - d / 2
  have ha_le : a ≤ d := by
    dsimp [a]
    exact Nat.div_le_self d 2
  have hab : a + b = d := by
    dsimp [a, b]
    omega
  have ha_pos : 0 < a := by
    dsimp [a]
    omega
  have hb_pos : 0 < b := by
    dsimp [a, b]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Finset.exists_subset_card_eq (n := a) (s := X \ Y) (by rw [hdiffX]; exact ha_le)
  obtain ⟨t, ht_sub, ht_card⟩ :=
    Finset.exists_subset_card_eq (n := b) (s := Y \ X) (by rw [hdiffY]; omega)
  let g := (X ∩ Y) ∪ s ∪ t
  have hgW : g ⊆ W := by
    intro x hx
    simp only [g, Finset.mem_union] at hx
    rcases hx with (hxI | hxs) | hxt
    · exact hXW (Finset.mem_inter.mp hxI).1
    · exact hXW (Finset.mem_sdiff.mp (hs_sub hxs)).1
    · exact hYW (Finset.mem_sdiff.mp (ht_sub hxt)).1
  have hdis_I_s : Disjoint (X ∩ Y) s := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxs
    exact (Finset.mem_sdiff.mp (hs_sub hxs)).2 (Finset.mem_inter.mp hxI).2
  have hdis_I_t : Disjoint (X ∩ Y) t := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxt
    exact (Finset.mem_sdiff.mp (ht_sub hxt)).2 (Finset.mem_inter.mp hxI).1
  have hdis_s_t : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hxs hxt
    exact (Finset.mem_sdiff.mp (ht_sub hxt)).2 (Finset.mem_sdiff.mp (hs_sub hxs)).1
  have hdis_union_t : Disjoint ((X ∩ Y) ∪ s) t := by
    apply Finset.disjoint_left.mpr
    intro x hx hxt
    rcases Finset.mem_union.mp hx with hxI | hxs
    · exact (Finset.disjoint_left.mp hdis_I_t) hxI hxt
    · exact (Finset.disjoint_left.mp hdis_s_t) hxs hxt
  have hcard_g : g.card = k := by
    dsimp [g]
    rw [Finset.card_union_of_disjoint hdis_union_t, Finset.card_union_of_disjoint hdis_I_s]
    have hI : (X ∩ Y).card = m := rfl
    omega
  have hsubX : (X ∩ Y) ∪ s ⊆ g ∩ X := by
    intro x hx
    have hxg : x ∈ g := by
      dsimp [g]
      simp only [Finset.mem_union]
      rcases Finset.mem_union.mp hx with hxI | hxs
      · exact Or.inl (Or.inl hxI)
      · exact Or.inl (Or.inr hxs)
    have hxX : x ∈ X := by
      rcases Finset.mem_union.mp hx with hxI | hxs
      · exact (Finset.mem_inter.mp hxI).1
      · exact (Finset.mem_sdiff.mp (hs_sub hxs)).1
    exact Finset.mem_inter.mpr ⟨hxg, hxX⟩
  have hcard_subX : ((X ∩ Y) ∪ s).card = m + a := by
    rw [Finset.card_union_of_disjoint hdis_I_s, hs_card]
  have hgtX : m < (g ∩ X).card := by
    have hge : m + a ≤ (g ∩ X).card := by
      rw [← hcard_subX]
      exact Finset.card_le_card hsubX
    omega
  have hsubY : (X ∩ Y) ∪ t ⊆ g ∩ Y := by
    intro x hx
    have hxg : x ∈ g := by
      dsimp [g]
      simp only [Finset.mem_union]
      rcases Finset.mem_union.mp hx with hxI | hxt
      · exact Or.inl (Or.inl hxI)
      · exact Or.inr hxt
    have hxY : x ∈ Y := by
      rcases Finset.mem_union.mp hx with hxI | hxt
      · exact (Finset.mem_inter.mp hxI).2
      · exact (Finset.mem_sdiff.mp (ht_sub hxt)).1
    exact Finset.mem_inter.mpr ⟨hxg, hxY⟩
  have hcard_subY : ((X ∩ Y) ∪ t).card = m + b := by
    rw [Finset.card_union_of_disjoint hdis_I_t, ht_card]
  have hgtY : m < (g ∩ Y).card := by
    have hge : m + b ≤ (g ∩ Y).card := by
      rw [← hcard_subY]
      exact Finset.card_le_card hsubY
    omega
  by_cases hcgX : col g = col X
  · have hgY_mem : (g, Y) ∈ S := by
      simp [S, hgW, hYW, hcard_g, hY, hcgX, hcol]
    have hle := hmax' (g, Y) hgY_mem
    change (g ∩ Y).card ≤ m at hle
    omega
  · have hcgY : col g = col Y := by
      cases hXc : col X <;> cases hYc : col Y <;> cases hgc : col g <;> simp_all
    have hXg_mem : (X, g) ∈ S := by
      simp [S, hXW, hgW, hX, hcard_g, hcgY, hcol]
    have hle := hmax' (X, g) hXg_mem
    change (X ∩ g).card ≤ m at hle
    rw [Finset.inter_comm g X] at hgtX
    omega



private lemma disjoint_insert_insert {α : Type*} [DecidableEq α]
    {A B : Finset α} {a b : α}
    (hAB : Disjoint A B) (haB : a ∉ B) (hbA : b ∉ A) (hab : a ≠ b) :
    Disjoint (insert a A) (insert b B) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  rcases Finset.mem_insert.mp hz with hza | hzA
  · rcases Finset.mem_insert.mp hz' with hzb | hzB
    · exact hab (hza.symm.trans hzb)
    · apply haB
      rwa [hza] at hzB
  · rcases Finset.mem_insert.mp hz' with hzb | hzB
    · apply hbA
      rwa [hzb] at hzA
    · exact (Finset.disjoint_left.mp hAB hzA) hzB

private lemma disjoint_insert_of_notMem {α : Type*} [DecidableEq α]
    {A B : Finset α} {a : α}
    (haB : a ∉ B) (hAB : Disjoint A B) : Disjoint (insert a A) B := by
  apply Finset.disjoint_left.mpr
  intro z hz hzB
  rcases Finset.mem_insert.mp hz with hza | hzA
  · apply haB
    rwa [hza] at hzB
  · exact (Finset.disjoint_left.mp hAB hzA) hzB

private lemma card_inter_insert_left {α : Type*} [DecidableEq α]
    {A B : Finset α} {x : α} (hxA : x ∈ A) (hdis : Disjoint A B) :
    (A ∩ insert x B).card = 1 := by
  have hEq : A ∩ insert x B = {x} := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_inter.mp hy with ⟨hyA, hyIns⟩
      rcases Finset.mem_insert.mp hyIns with hyx | hyB
      · exact Finset.mem_singleton.mpr hyx
      · exact absurd hyB (Finset.disjoint_left.mp hdis hyA)
    · intro hy
      rw [Finset.mem_singleton] at hy
      rw [hy]
      exact Finset.mem_inter.mpr ⟨hxA, by simp⟩
  rw [hEq]
  simp

private lemma card_inter_insert_insert {α : Type*} [DecidableEq α]
    {B R : Finset α} {a b c : α}
    (hcB : c ∈ B) (hb_notB : b ∉ B) (hdisBR : Disjoint B R)
    (ha_not_b : a ≠ b) (ha_not_c : a ≠ c)
    (ha_notB : a ∉ B) (ha_notR : a ∉ R) :
    ((insert a B) ∩ (insert b (insert c R))).card = 1 := by
  have ha_not_fp : a ∉ insert b (insert c R) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact ha_not_b h
    · rcases Finset.mem_insert.mp h with h | h
      · exact ha_not_c h
      · exact ha_notR h
  rw [Finset.insert_inter_of_notMem ha_not_fp]
  rw [Finset.inter_insert_of_notMem hb_notB]
  rw [Finset.inter_insert_of_mem hcB]
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisBR]
  simp

private lemma card_insert_eq {α : Type*} [DecidableEq α] {s : Finset α} {a : α} {m : ℕ}
    (ha : a ∉ s) (hs : s.card = m) : (insert a s).card = m + 1 := by
  rw [Finset.card_insert_of_notMem ha, hs]

private lemma sub_one_add_one {k : ℕ} (hk : 1 ≤ k) : k - 1 + 1 = k := by omega

private lemma sub_two_add_two {k : ℕ} (hk : 2 ≤ k) : k - 2 + 1 + 1 = k := by omega

private lemma one_lt_sub_one {k : ℕ} (hk : 3 ≤ k) : 1 < k - 1 := by omega

private lemma zero_lt_sub_one {k : ℕ} (hk : 3 ≤ k) : 0 < k - 1 := by omega

/-- Hard branch of Lemma 7 (connector forcing), flat. -/
lemma lemma7_hard_force {N k : ℕ} (col : Finset (Fin N) → Bool)
    (hk : 3 ≤ k)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (cW : Bool) (W E E' W1 W2 : Finset (Fin N)) (w v1 v2 : Fin N)
    (hWmono : ∀ s : Finset (Fin N), s ⊆ W → s.card = k → col s = cW)
    (hE'card : E'.card = k) (hE'col : col E' = cW)
    (hW1sub : W1 ⊆ W) (hW2sub : W2 ⊆ W)
    (hW1card : W1.card = k - 1) (hW2card : W2.card = k - 1)
    (hdisW1W2 : Disjoint W1 W2)
    (hwW : w ∈ W) (hw_not_W1 : w ∉ W1) (hw_not_W2 : w ∉ W2)
    (hcard_left : (W \ (W1 ∪ W2)).card = k - 2)
    (hv1E : v1 ∈ E) (hv1notE' : v1 ∉ E') (hv2E' : v2 ∈ E') (hv2notE : v2 ∉ E)
    (hIE : (E ∩ E').card = k - 1)
    (U : Finset (Fin N)) (hEsub : E ⊆ U) (hE'sub : E' ⊆ U)
    (hdisUW : Disjoint U W)
    (hg1 : col (insert v2 W1) = cW) (hg2 : col (insert v2 W2) = cW) :
    ∃ e e' f f' : Finset (Fin N),
      e.card = k ∧ e'.card = k ∧ f.card = k ∧ f'.card = k ∧
      col e ≠ col e' ∧ col f ≠ col f' ∧ Disjoint (e ∪ e') (f ∪ f') := by
  have v1U : v1 ∈ U := hEsub hv1E
  have v2U : v2 ∈ U := hE'sub hv2E'
  have v1_notW : v1 ∉ W := fun h => Finset.disjoint_left.mp hdisUW v1U h
  have v2_notW : v2 ∉ W := fun h => Finset.disjoint_left.mp hdisUW v2U h
  have v1_notW1 : v1 ∉ W1 := fun h => v1_notW (hW1sub h)
  have v1_notW2 : v1 ∉ W2 := fun h => v1_notW (hW2sub h)
  have v2_notW1 : v2 ∉ W1 := fun h => v2_notW (hW1sub h)
  have v2_notW2 : v2 ∉ W2 := fun h => v2_notW (hW2sub h)
  have hw_notE' : w ∉ E' := fun h => Finset.disjoint_left.mp hdisUW (hE'sub h) hwW
  have dE'_W : Disjoint E' W := by
    apply Finset.disjoint_left.mpr
    intro x hxE' hxW
    exact Finset.disjoint_left.mp hdisUW (hE'sub hxE') hxW
  have dE'_W1 : Disjoint E' W1 := Finset.disjoint_of_subset_right hW1sub dE'_W
  have dE'_W2 : Disjoint E' W2 := Finset.disjoint_of_subset_right hW2sub dE'_W
  have hIEone : 1 < (E ∩ E').card := hIE.symm ▸ one_lt_sub_one hk
  obtain ⟨p, hpI, q, hqI, hpq⟩ := Finset.one_lt_card.mp hIEone
  have hpE : p ∈ E := (Finset.mem_inter.mp hpI).1
  have hpE' : p ∈ E' := (Finset.mem_inter.mp hpI).2
  have hqE : q ∈ E := (Finset.mem_inter.mp hqI).1
  have hqE' : q ∈ E' := (Finset.mem_inter.mp hqI).2
  have pU : p ∈ U := hE'sub hpE'
  have qU : q ∈ U := hE'sub hqE'
  have p_notW : p ∉ W := fun h => Finset.disjoint_left.mp hdisUW pU h
  have q_notW : q ∉ W := fun h => Finset.disjoint_left.mp hdisUW qU h
  have p_notW1 : p ∉ W1 := fun h => p_notW (hW1sub h)
  have p_notW2 : p ∉ W2 := fun h => p_notW (hW2sub h)
  have q_notW1 : q ∉ W1 := fun h => q_notW (hW1sub h)
  have q_notW2 : q ∉ W2 := fun h => q_notW (hW2sub h)
  let R := W \ (W1 ∪ W2)
  have hRcard : R.card = k - 2 := by simpa [R] using hcard_left
  have p_notR : p ∉ R := fun h => p_notW (Finset.mem_sdiff.mp h).1
  have q_notR : q ∉ R := fun h => q_notW (Finset.mem_sdiff.mp h).1
  have v2_notR : v2 ∉ R := fun h => v2_notW (Finset.mem_sdiff.mp h).1
  have dW2R : Disjoint W2 R := by
    apply Finset.disjoint_left.mpr
    intro x hxW2 hxR
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right W1 hxW2)
  have dW1R : Disjoint W1 R := by
    apply Finset.disjoint_left.mpr
    intro x hxW1 hxR
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left W2 hxW1)
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 3) hk
  have hk2 : 2 ≤ k := Nat.le_trans (by decide : 2 ≤ 3) hk
  obtain ⟨w1, hw1W1⟩ := Finset.card_pos.mp (hW1card.symm ▸ zero_lt_sub_one hk)
  obtain ⟨w2, hw2W2⟩ := Finset.card_pos.mp (hW2card.symm ▸ zero_lt_sub_one hk)
  have w1_notW2 : w1 ∉ W2 := fun h => Finset.disjoint_left.mp hdisW1W2 hw1W1 h
  have w2_notW1 : w2 ∉ W1 := fun h => Finset.disjoint_left.mp hdisW1W2 h hw2W2
  have hw12 : w1 ≠ w2 := ne_of_disjoint_mem hdisW1W2 hw1W1 hw2W2
  have w1_notR : w1 ∉ R := by
    intro h
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left W2 hw1W1)
  have w2_notR : w2 ∉ R := by
    intro h
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right W1 hw2W2)
  let fp := insert w1 (insert w2 R)
  have w1_not_ins : w1 ∉ insert w2 R := by
    intro h
    rcases Finset.mem_insert.mp h with h12 | hR
    · exact hw12 h12
    · exact w1_notR hR
  have hfp1 : (insert w2 R).card = k - 2 + 1 := card_insert_eq w2_notR hRcard
  have fpcard : fp.card = k :=
    (card_insert_eq w1_not_ins hfp1).trans (sub_two_add_two hk2)
  have fpsub : fp ⊆ W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hW1sub hw1W1
    · rcases Finset.mem_insert.mp hx' with rfl | hxR
      · exact hW2sub hw2W2
      · exact (Finset.mem_sdiff.mp hxR).1
  have fpcol : col fp = cW := hWmono fp fpsub fpcard
  let f1 := insert p W2
  let f2 := insert q W1
  let b := insert v1 W2
  have f1card : f1.card = k :=
    (card_insert_eq p_notW2 hW2card).trans (sub_one_add_one hk1)
  have f2card : f2.card = k :=
    (card_insert_eq q_notW1 hW1card).trans (sub_one_add_one hk1)
  have bcard : b.card = k :=
    (card_insert_eq v1_notW2 hW2card).trans (sub_one_add_one hk1)
  let wW1 := insert w W1
  let wW2 := insert w W2
  have wW1card : wW1.card = k :=
    (card_insert_eq hw_not_W1 hW1card).trans (sub_one_add_one hk1)
  have wW2card : wW2.card = k :=
    (card_insert_eq hw_not_W2 hW2card).trans (sub_one_add_one hk1)
  have wW1sub : wW1 ⊆ W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hwW
    · exact hW1sub hx1
  have wW2sub : wW2 ⊆ W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hwW
    · exact hW2sub hx2
  have wW1col : col wW1 = cW := hWmono wW1 wW1sub wW1card
  have wW2col : col wW2 = cW := hWmono wW2 wW2sub wW2card
  have p_ne_v2 : p ≠ v2 := fun h => hv2notE (h ▸ hpE)
  have q_ne_v2 : q ≠ v2 := fun h => hv2notE (h ▸ hqE)
  have v1_ne_q : v1 ≠ q := fun h => hv1notE' (h.symm ▸ hqE')
  have p_ne_w1 : p ≠ w1 := ne_of_disjoint_mem hdisUW pU (hW1sub hw1W1)
  have p_ne_w2 : p ≠ w2 := ne_of_disjoint_mem hdisUW pU (hW2sub hw2W2)
  have q_ne_w1 : q ≠ w1 := ne_of_disjoint_mem hdisUW qU (hW1sub hw1W1)
  have q_ne_w2 : q ≠ w2 := ne_of_disjoint_mem hdisUW qU (hW2sub hw2W2)
  have p_ne_w : p ≠ w := ne_of_disjoint_mem hdisUW pU hwW
  have q_ne_w : q ≠ w := ne_of_disjoint_mem hdisUW qU hwW
  have v1_ne_w : v1 ≠ w := ne_of_disjoint_mem hdisUW v1U hwW
  have v2_ne_w1 : v2 ≠ w1 := ne_of_disjoint_mem hdisUW v2U (hW1sub hw1W1)
  have v2_ne_w2 : v2 ≠ w2 := ne_of_disjoint_mem hdisUW v2U (hW2sub hw2W2)
  have dE'_fp : Disjoint E' fp := Finset.disjoint_of_subset_right fpsub dE'_W
  have d_f1_v2W1 : Disjoint f1 (insert v2 W1) :=
    disjoint_insert_insert hdisW1W2.symm p_notW1 v2_notW2 p_ne_v2
  have hA3card : (insert v2 W1).card = k :=
    (card_insert_eq v2_notW1 hW1card).trans (sub_one_add_one hk1)
  have hA3card2 : (insert v2 W2).card = k :=
    (card_insert_eq v2_notW2 hW2card).trans (sub_one_add_one hk1)
  have hi01_f1 : (E' ∩ f1).card = 1 := by
    dsimp [f1]
    exact card_inter_insert_left hpE' dE'_W2
  have hi12_f1 : (f1 ∩ fp).card = 1 := by
    dsimp [f1, fp]
    exact card_inter_insert_insert hw2W2 w1_notW2 dW2R
      p_ne_w1 p_ne_w2 p_notW2 p_notR
  have hi23_f1 : (fp ∩ insert v2 W1).card = 1 := by
    dsimp [fp]
    rw [Finset.inter_comm, Finset.insert_comm w1 w2 R]
    exact card_inter_insert_insert hw1W1 w2_notW1 dW1R
      v2_ne_w2 v2_ne_w1 v2_notW1 v2_notR
  have hi30_f1 : (insert v2 W1 ∩ E').card = 1 := by
    rw [Finset.inter_comm]
    exact card_inter_insert_left hv2E' dE'_W1
  have hf1ne : col f1 ≠ cW := by
    intro hf1col
    have hcyc : HasCycle N k 4 col cW :=
      hasCycle_of_four_cycle col cW hk E' f1 fp (insert v2 W1)
        hE'card f1card fpcard hA3card
        hE'col hf1col fpcol hg1
        hi01_f1 hi12_f1 hi23_f1 hi30_f1
        dE'_fp d_f1_v2W1
    cases cW
    · exact hNoF hcyc
    · exact hNoT hcyc
  have d_f2_v2W2 : Disjoint f2 (insert v2 W2) :=
    disjoint_insert_insert hdisW1W2 q_notW2 v2_notW1 q_ne_v2
  have hi01_f2 : (E' ∩ f2).card = 1 := by
    dsimp [f2]
    exact card_inter_insert_left hqE' dE'_W1
  have hi12_f2 : (f2 ∩ fp).card = 1 := by
    dsimp [f2, fp]
    rw [Finset.insert_comm w1 w2 R]
    exact card_inter_insert_insert hw1W1 w2_notW1 dW1R
      q_ne_w2 q_ne_w1 q_notW1 q_notR
  have hi23_f2 : (fp ∩ insert v2 W2).card = 1 := by
    dsimp [fp]
    rw [Finset.inter_comm]
    exact card_inter_insert_insert hw2W2 w1_notW2 dW2R
      v2_ne_w1 v2_ne_w2 v2_notW2 v2_notR
  have hi30_f2 : (insert v2 W2 ∩ E').card = 1 := by
    rw [Finset.inter_comm]
    exact card_inter_insert_left hv2E' dE'_W2
  have hf2ne : col f2 ≠ cW := by
    intro hf2col
    have hcyc : HasCycle N k 4 col cW :=
      hasCycle_of_four_cycle col cW hk E' f2 fp (insert v2 W2)
        hE'card f2card fpcard hA3card2
        hE'col hf2col fpcol hg2
        hi01_f2 hi12_f2 hi23_f2 hi30_f2
        dE'_fp d_f2_v2W2
    cases cW
    · exact hNoF hcyc
    · exact hNoT hcyc
  by_cases hbcol : col b = cW
  · refine ⟨f1, b, f2, wW1, f1card, bcard, f2card, wW1card, ?_, ?_, ?_⟩
    · rw [hbcol]; exact hf1ne
    · rw [wW1col]; exact hf2ne
    · rw [Finset.disjoint_union_left]
      constructor
      · rw [Finset.disjoint_union_right]
        exact ⟨
          disjoint_insert_insert hdisW1W2.symm p_notW1 q_notW2 hpq,
          disjoint_insert_insert hdisW1W2.symm p_notW1 hw_not_W2 p_ne_w⟩
      · rw [Finset.disjoint_union_right]
        exact ⟨
          disjoint_insert_insert hdisW1W2.symm v1_notW1 q_notW2 v1_ne_q,
          disjoint_insert_insert hdisW1W2.symm v1_notW1 hw_not_W2 v1_ne_w⟩
  · refine ⟨b, wW2, f2, E', bcard, wW2card, f2card, hE'card, ?_, ?_, ?_⟩
    · rw [wW2col]; exact hbcol
    · rw [hE'col]; exact hf2ne
    · rw [Finset.disjoint_union_left]
      constructor
      · rw [Finset.disjoint_union_right]
        exact ⟨
          disjoint_insert_insert hdisW1W2.symm v1_notW1 q_notW2 v1_ne_q,
          disjoint_insert_of_notMem hv1notE' dE'_W2.symm⟩
      · rw [Finset.disjoint_union_right]
        exact ⟨
          disjoint_insert_insert hdisW1W2.symm hw_not_W1 q_notW2 q_ne_w.symm,
          disjoint_insert_of_notMem hw_notE' dE'_W2.symm⟩

/-- Paper Lemma 7 mono-W connector case (flattened; filled via mk_C4 / force_color). -/
lemma lemma7_mono_connector {N k : ℕ} (col : Finset (Fin N) → Bool)
    (hk : 3 ≤ k) (_hN : N = (k - 1) * 4 + 1)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (cW : Bool) (W : Finset (Fin N))
    (hWmono : ∀ s : Finset (Fin N), s ⊆ W → s.card = k → col s = cW)
    (e0 e1 : Finset (Fin N))
    (he0 : e0.card = k) (he1 : e1.card = k) (_hmix01 : col e0 ≠ col e1) (hi01 : (e0 ∩ e1).card = k - 1)
    (U : Finset (Fin N)) (hU : U = e0 ∪ e1)
    (hdisUW : Disjoint U W)
    (W1 W2 : Finset (Fin N)) (w : Fin N)
    (hW1sub : W1 ⊆ W) (hW2W : W2 ⊆ W) (hW1c : W1.card = k - 1) (hW2c : W2.card = k - 1)
    (hdisW1W2 : Disjoint W1 W2) (hwW : w ∈ W) (hw_not_W1 : w ∉ W1) (hw_not_W2 : w ∉ W2)
    (h1 h2 : Finset (Fin N)) (h1card : h1.card = k) (h2card : h2.card = k)
    (h1col : col h1 = cW) (h2col : col h2 = cW) (_hcard_left : (W \ (W1 ∪ W2)).card = k - 2)
    (v_a v_b : Fin N)
    (hva_e0 : v_a ∈ e0) (hva_not_e1 : v_a ∉ e1) (hvb_e1 : v_b ∈ e1) (hvb_not_e0 : v_b ∉ e0)
    (I : Finset (Fin N)) (hI : I = e0 ∩ e1) (_hIcard : I.card = k - 1)
    (hcolors : (col e0 ≠ cW ∧ col e1 = cW) ∨ (col e0 = cW ∧ col e1 ≠ cW)) :
    ∃ e e' f f' : Finset (Fin N),
      e.card = k ∧ e'.card = k ∧ f.card = k ∧ f'.card = k ∧
      col e ≠ col e' ∧ col f ≠ col f' ∧ Disjoint (e ∪ e') (f ∪ f') := by
  have hk1 : 1 ≤ k := by omega
  let wW1 : Finset (Fin N) := insert w W1
  let wW2 : Finset (Fin N) := insert w W2
  have hwW1card : wW1.card = k := by
    dsimp [wW1]
    rw [Finset.card_insert_of_notMem hw_not_W1, hW1c]
    exact Nat.sub_add_cancel hk1
  have hwW2card : wW2.card = k := by
    dsimp [wW2]
    rw [Finset.card_insert_of_notMem hw_not_W2, hW2c]
    exact Nat.sub_add_cancel hk1
  have hwW1sub : wW1 ⊆ W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hwW
    · exact hW1sub hx1
  have hwW2sub : wW2 ⊆ W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hwW
    · exact hW2W hx2
  have hwW1col : col wW1 = cW := hWmono wW1 hwW1sub hwW1card
  have hwW2col : col wW2 = cW := hWmono wW2 hwW2sub hwW2card
  have disj_ins_right : ∀ {A B : Finset (Fin N)} {x : Fin N},
      x ∉ A → Disjoint A B → Disjoint A (insert x B) := by
    intro A B x hxA hAB
    apply Finset.disjoint_left.mpr
    intro z hzA hz
    rcases Finset.mem_insert.mp hz with rfl | hzB
    · exact hxA hzA
    · exact (Finset.disjoint_left.mp hAB hzA) hzB
  have disj_ins : ∀ {x y : Fin N} {A B : Finset (Fin N)},
      x ∉ B → y ∉ A → x ≠ y → Disjoint A B →
      Disjoint (insert x A) (insert y B) := by
    intro x y A B hxB hyA hxy hAB
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases Finset.mem_insert.mp hz with hx | hzA
    · rcases Finset.mem_insert.mp hz' with hy | hzB
      · exact hxy (hx.symm.trans hy)
      · apply hxB
        rwa [hx] at hzB
    · rcases Finset.mem_insert.mp hz' with hy | hzB
      · apply hyA
        rwa [hy] at hzA
      · exact (Finset.disjoint_left.mp hAB hzA) hzB
  have side : ∀ (E E' : Finset (Fin N)) (v1 v2 : Fin N),
      E.card = k → E'.card = k →
      col E ≠ cW → col E' = cW →
      E ⊆ U → E' ⊆ U →
      v1 ∈ E → v1 ∉ E' → v2 ∈ E' → v2 ∉ E →
      (E ∩ E').card = k - 1 →
      ∃ e e' f f' : Finset (Fin N),
        e.card = k ∧ e'.card = k ∧ f.card = k ∧ f'.card = k ∧
        col e ≠ col e' ∧ col f ≠ col f' ∧ Disjoint (e ∪ e') (f ∪ f') := by
    intro E E' v1 v2 hEcard hE'card hEnon hE'col hEsub hE'sub
      hv1E hv1notE' hv2E' hv2notE hIEcard
    have v1U : v1 ∈ U := hEsub hv1E
    have v2U : v2 ∈ U := hE'sub hv2E'
    have hU_notW : ∀ x ∈ U, x ∉ W := by
      intro x hx
      exact Finset.disjoint_left.mp hdisUW hx
    have v1_notW : v1 ∉ W := hU_notW v1 v1U
    have v2_notW : v2 ∉ W := hU_notW v2 v2U
    have v1_notW1 : v1 ∉ W1 := fun h => v1_notW (hW1sub h)
    have v1_notW2 : v1 ∉ W2 := fun h => v1_notW (hW2W h)
    have v2_notW1 : v2 ∉ W1 := fun h => v2_notW (hW1sub h)
    have v2_notW2 : v2 ∉ W2 := fun h => v2_notW (hW2W h)
    have w_notU : w ∉ U := fun h => hU_notW w h hwW
    have w_notE : w ∉ E := fun h => w_notU (hEsub h)
    have w_notE' : w ∉ E' := fun h => w_notU (hE'sub h)
    have hv1_ne_v2 : v1 ≠ v2 := by
      intro h
      apply hv2notE
      rwa [← h]
    have hv1_ne_w : v1 ≠ w := by
      intro h
      apply w_notU
      rwa [← h]
    have hv2_ne_w : v2 ≠ w := by
      intro h
      apply w_notU
      rwa [← h]
    let v1W1 : Finset (Fin N) := insert v1 W1
    let v2W1 : Finset (Fin N) := insert v2 W1
    let v1W2 : Finset (Fin N) := insert v1 W2
    let v2W2 : Finset (Fin N) := insert v2 W2
    have hv1W1card : v1W1.card = k := by
      dsimp [v1W1]
      rw [Finset.card_insert_of_notMem v1_notW1, hW1c]
      exact Nat.sub_add_cancel hk1
    have hv2W1card : v2W1.card = k := by
      dsimp [v2W1]
      rw [Finset.card_insert_of_notMem v2_notW1, hW1c]
      exact Nat.sub_add_cancel hk1
    have hv1W2card : v1W2.card = k := by
      dsimp [v1W2]
      rw [Finset.card_insert_of_notMem v1_notW2, hW2c]
      exact Nat.sub_add_cancel hk1
    have hv2W2card : v2W2.card = k := by
      dsimp [v2W2]
      rw [Finset.card_insert_of_notMem v2_notW2, hW2c]
      exact Nat.sub_add_cancel hk1
    have dE_W1 : Disjoint E W1 := by
      apply Finset.disjoint_left.mpr
      intro x hxE hxW1
      exact hU_notW x (hEsub hxE) (hW1sub hxW1)
    have dE_W2 : Disjoint E W2 := by
      apply Finset.disjoint_left.mpr
      intro x hxE hxW2
      exact hU_notW x (hEsub hxE) (hW2W hxW2)
    have dE'_W1 : Disjoint E' W1 := by
      apply Finset.disjoint_left.mpr
      intro x hxE hxW1
      exact hU_notW x (hE'sub hxE) (hW1sub hxW1)
    have dE'_W2 : Disjoint E' W2 := by
      apply Finset.disjoint_left.mpr
      intro x hxE hxW2
      exact hU_notW x (hE'sub hxE) (hW2W hxW2)
    have dE_v2W2 : Disjoint E v2W2 := disj_ins_right hv2notE dE_W2
    have dE_wW2 : Disjoint E wW2 := disj_ins_right w_notE dE_W2
    have dE_v2W1 : Disjoint E v2W1 := disj_ins_right hv2notE dE_W1
    have dE_wW1 : Disjoint E wW1 := disj_ins_right w_notE dE_W1
    have dE'_v1W1 : Disjoint E' v1W1 := disj_ins_right hv1notE' dE'_W1
    have dE'_wW1 : Disjoint E' wW1 := disj_ins_right w_notE' dE'_W1
    have dE'_v1W2 : Disjoint E' v1W2 := disj_ins_right hv1notE' dE'_W2
    have dE'_wW2 : Disjoint E' wW2 := disj_ins_right w_notE' dE'_W2
    have d_v1W1_v2W2 : Disjoint v1W1 v2W2 :=
      disj_ins (x := v1) (y := v2) (A := W1) (B := W2)
        v1_notW2 v2_notW1 hv1_ne_v2 hdisW1W2
    have d_v1W1_wW2 : Disjoint v1W1 wW2 :=
      disj_ins (x := v1) (y := w) (A := W1) (B := W2)
        v1_notW2 hw_not_W1 hv1_ne_w hdisW1W2
    have d_wW1_v2W2 : Disjoint wW1 v2W2 :=
      disj_ins (x := w) (y := v2) (A := W1) (B := W2)
        hw_not_W2 v2_notW1 (Ne.symm hv2_ne_w) hdisW1W2
    have d_wW1_v1W2 : Disjoint wW1 v1W2 :=
      disj_ins (x := w) (y := v1) (A := W1) (B := W2)
        hw_not_W2 v1_notW1 (Ne.symm hv1_ne_w) hdisW1W2
    have d_v2W1_v1W2 : Disjoint v2W1 v1W2 :=
      disj_ins (x := v2) (y := v1) (A := W1) (B := W2)
        v2_notW2 v1_notW1 (Ne.symm hv1_ne_v2) hdisW1W2
    have d_v2W1_wW2 : Disjoint v2W1 wW2 :=
      disj_ins (x := v2) (y := w) (A := W1) (B := W2)
        v2_notW2 hw_not_W1 hv2_ne_w hdisW1W2
    by_cases hg1 : col v2W1 = cW
    · by_cases hg1W2 : col v2W2 = cW
      · -- hard f1/f2 case
        exact lemma7_hard_force col hk hNoT hNoF cW W E E' W1 W2 w v1 v2
          hWmono hE'card hE'col hW1sub hW2W hW1c hW2c hdisW1W2
          hwW hw_not_W1 hw_not_W2 _hcard_left
          hv1E hv1notE' hv2E' hv2notE hIEcard
          U hEsub hE'sub hdisUW hg1 hg1W2
      · by_cases hH1 : col v1W1 = cW
        · refine ⟨E, v1W1, v2W2, wW2, hEcard, hv1W1card, hv2W2card, hwW2card,
            ?_, ?_, ?_⟩
          · rw [hH1]
            exact hEnon
          · rw [hwW2col]
            exact hg1W2
          · rw [Finset.disjoint_union_left]
            constructor
            · rw [Finset.disjoint_union_right]
              exact ⟨dE_v2W2, dE_wW2⟩
            · rw [Finset.disjoint_union_right]
              exact ⟨d_v1W1_v2W2, d_v1W1_wW2⟩
        · refine ⟨v2W2, E', v1W1, wW1, hv2W2card, hE'card, hv1W1card, hwW1card,
            ?_, ?_, ?_⟩
          · rw [hE'col]
            exact hg1W2
          · rw [hwW1col]
            exact hH1
          · rw [Finset.disjoint_union_left]
            constructor
            · rw [Finset.disjoint_union_right]
              exact ⟨d_v1W1_v2W2.symm, d_wW1_v2W2.symm⟩
            · rw [Finset.disjoint_union_right]
              exact ⟨dE'_v1W1, dE'_wW1⟩
    · by_cases hg2 : col v1W2 = cW
      · refine ⟨E, v1W2, v2W1, wW1, hEcard, hv1W2card, hv2W1card, hwW1card,
          ?_, ?_, ?_⟩
        · rw [hg2]
          exact hEnon
        · rw [hwW1col]
          exact hg1
        · rw [Finset.disjoint_union_left]
          constructor
          · rw [Finset.disjoint_union_right]
            exact ⟨dE_v2W1, dE_wW1⟩
          · rw [Finset.disjoint_union_right]
            exact ⟨d_v2W1_v1W2.symm, d_wW1_v1W2.symm⟩
      · refine ⟨v2W1, E', v1W2, wW2, hv2W1card, hE'card, hv1W2card, hwW2card,
          ?_, ?_, ?_⟩
        · rw [hE'col]
          exact hg1
        · rw [hwW2col]
          exact hg2
        · rw [Finset.disjoint_union_left]
          constructor
          · rw [Finset.disjoint_union_right]
            exact ⟨d_v2W1_v1W2, d_v2W1_wW2⟩
          · rw [Finset.disjoint_union_right]
            exact ⟨dE'_v1W2, dE'_wW2⟩
  rcases hcolors with ⟨he0ne, he1eq⟩ | ⟨he0eq, he1ne⟩
  · have he0sub : e0 ⊆ U := by
      intro x hx
      rw [hU]
      exact Finset.mem_union_left e1 hx
    have he1sub : e1 ⊆ U := by
      intro x hx
      rw [hU]
      exact Finset.mem_union_right e0 hx
    exact side e0 e1 v_a v_b he0 he1 he0ne he1eq he0sub he1sub
      hva_e0 hva_not_e1 hvb_e1 hvb_not_e0 hi01
  · have he1sub : e1 ⊆ U := by
      intro x hx
      rw [hU]
      exact Finset.mem_union_right e0 hx
    have he0sub : e0 ⊆ U := by
      intro x hx
      rw [hU]
      exact Finset.mem_union_left e1 hx
    exact side e1 e0 v_b v_a he1 he0 he1ne he0eq he1sub he0sub
      hvb_e1 hvb_not_e0 hva_e0 hva_not_e1
      (by rw [Finset.inter_comm]; exact hi01)


/-- Lemma 7: under no mono `C^k_4`, two disjoint red-blue consecutive pairs exist. -/
lemma lemma7_two_disjoint_rb_pairs {N k : ℕ} (col : Finset (Fin N) → Bool)
    (hk : 3 ≤ k) (hN : N = (k - 1) * 4 + 1)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (A B : Finset (Fin N)) (hA : A.card = k) (hB : B.card = k) (hmix : col A ≠ col B) :
    ∃ e e' f f' : Finset (Fin N),
      e.card = k ∧ e'.card = k ∧ f.card = k ∧ f'.card = k ∧
      col e ≠ col e' ∧
      col f ≠ col f' ∧
      Disjoint (e ∪ e') (f ∪ f') := by
  have hk1 : k + 1 ≤ N := by omega
  obtain ⟨e0, e1, he0, he1, hmix01, hi01⟩ :=
    remark3_adjacent_bichromatic col hk hk1 A B hA hB hmix
  let U := e0 ∪ e1
  have hUcard : U.card = k + 1 := by
    have : (e0 ∩ e1).card = k - 1 := hi01
    have hsum := Finset.card_union_add_card_inter e0 e1
    dsimp [U]
    omega
  let W := (Finset.univ : Finset (Fin N)) \ U
  have hWcard : W.card = N - (k + 1) := by
    dsimp [W]
    rw [Finset.card_sdiff]
    simp [hUcard]
  have hdisUW : Disjoint U W := Finset.disjoint_sdiff
  by_cases hBothW :
      ∃ f f' : Finset (Fin N), f ⊆ W ∧ f' ⊆ W ∧ f.card = k ∧ f'.card = k ∧ col f ≠ col f'
  · obtain ⟨f, f', hf, hf', hfm, _, hdis'⟩ :=
      lemma7_from_nonmono_W col hk W (fun _ _ _ => trivial) e0 e1 he0 he1 hmix01 hi01
        (by simpa [U] using hdisUW) hBothW
    exact ⟨e0, e1, f, f', he0, he1, hf, hf', hmix01, hfm, hdis'⟩
  · -- monochrome leftover case (paper): force another disjoint rb-pair via connectors
    have hWcard' : W.card = 3 * k - 4 := by
      rw [hWcard]
      omega
    have hW_ge : 2 * k - 1 ≤ W.card := by
      omega
    have hsing0 : (e0 \ e1).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter e0 e1
      omega
    have hsing1 : (e1 \ e0).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter e1 e0
      have hinter : (e1 ∩ e0).card = k - 1 := by rw [Finset.inter_comm]; exact hi01
      omega
    obtain ⟨v_a, hv_a⟩ := Finset.card_eq_one.mp hsing0
    obtain ⟨v_b, hv_b⟩ := Finset.card_eq_one.mp hsing1
    have hva_mem : v_a ∈ e0 \ e1 := by rw [hv_a]; simp
    have hvb_mem : v_b ∈ e1 \ e0 := by rw [hv_b]; simp
    have hva_e0 : v_a ∈ e0 := (Finset.mem_sdiff.mp hva_mem).1
    have hva_not_e1 : v_a ∉ e1 := (Finset.mem_sdiff.mp hva_mem).2
    have hvb_e1 : v_b ∈ e1 := (Finset.mem_sdiff.mp hvb_mem).1
    have hvb_not_e0 : v_b ∉ e0 := (Finset.mem_sdiff.mp hvb_mem).2
    let I := e0 ∩ e1
    have hIcard : I.card = k - 1 := hi01
    have hva_notI : v_a ∉ I := by
      intro hx
      exact hva_not_e1 (Finset.mem_inter.mp hx).2
    have hvb_notI : v_b ∉ I := by
      intro hx
      exact hvb_not_e0 (Finset.mem_inter.mp hx).1
    obtain ⟨cW, hWmono⟩ : ∃ cW : Bool, ∀ s : Finset (Fin N), s ⊆ W → s.card = k → col s = cW := by
      have hkW : k ≤ W.card := by omega
      obtain ⟨S0, hS0W, hS0k⟩ := Finset.exists_subset_card_eq (n := k) (s := W) hkW
      refine ⟨col S0, ?_⟩
      intro s hsW hsk
      by_contra hne
      exact hBothW ⟨S0, s, hS0W, hsW, hS0k, hsk, fun h => hne h.symm⟩
    obtain ⟨W1, hW1sub, hW1c⟩ :=
      Finset.exists_subset_card_eq (n := k - 1) (s := W) (by omega)
    have hcard_sdiffW1 : (W \ W1).card = W.card - (k - 1) := by
      have h := Finset.card_sdiff_add_card_inter W W1
      have hinter : W ∩ W1 = W1 := by
        ext x
        constructor
        · intro hx; exact (Finset.mem_inter.mp hx).2
        · intro hx; exact Finset.mem_inter.mpr ⟨hW1sub hx, hx⟩
      rw [hinter, hW1c] at h
      omega
    obtain ⟨W2, hW2sub, hW2c⟩ :=
      Finset.exists_subset_card_eq (n := k - 1) (s := W \ W1)
        (by rw [hcard_sdiffW1]; omega)
    have hW2W : W2 ⊆ W := fun x hx => (Finset.mem_sdiff.mp (hW2sub hx)).1
    have hdisW1W2 : Disjoint W1 W2 := by
      apply Finset.disjoint_left.mpr
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hW2sub hx2)).2 hx1
    have hsub12 : W1 ∪ W2 ⊆ W := Finset.union_subset hW1sub hW2W
    have hcard_union12 : (W1 ∪ W2).card = 2 * (k - 1) := by
      rw [Finset.card_union_of_disjoint hdisW1W2, hW1c, hW2c]
      omega
    have hcard_left : (W \ (W1 ∪ W2)).card = k - 2 := by
      have h := Finset.card_sdiff_add_card_inter W (W1 ∪ W2)
      have hinter : W ∩ (W1 ∪ W2) = W1 ∪ W2 := by
        ext x
        constructor
        · intro hx; exact (Finset.mem_inter.mp hx).2
        · intro hx; exact Finset.mem_inter.mpr ⟨hsub12 hx, hx⟩
      rw [hinter, hcard_union12, hWcard'] at h
      omega
    have hne_left : (W \ (W1 ∪ W2)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hne_left
    have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
    have hw_not_union : w ∉ W1 ∪ W2 := (Finset.mem_sdiff.mp hw).2
    have hw_not_W1 : w ∉ W1 := fun h => hw_not_union (Finset.mem_union_left _ h)
    have hw_not_W2 : w ∉ W2 := fun h => hw_not_union (Finset.mem_union_right _ h)
    let h1 := W1 ∪ {w}
    let h2 := W2 ∪ {w}
    have h1W : h1 ⊆ W := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hxw
      · exact hW1sub hx1
      · exact Finset.mem_singleton.mp hxw ▸ hwW
    have h2W : h2 ⊆ W := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx2 | hxw
      · exact hW2W hx2
      · exact Finset.mem_singleton.mp hxw ▸ hwW
    have h1card : h1.card = k := by
      dsimp [h1]
      have hdis : Disjoint W1 {w} := by
        rw [Finset.disjoint_singleton_right]
        exact hw_not_W1
      rw [Finset.card_union_of_disjoint hdis, hW1c]
      simp
      omega
    have h2card : h2.card = k := by
      dsimp [h2]
      have hdis : Disjoint W2 {w} := by
        rw [Finset.disjoint_singleton_right]
        exact hw_not_W2
      rw [Finset.card_union_of_disjoint hdis, hW2c]
      simp
      omega
    have h1col : col h1 = cW := hWmono h1 h1W h1card
    have h2col : col h2 = cW := hWmono h2 h2W h2card
    have hvb_notW : v_b ∉ W := by
      intro hx
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right e0 hvb_e1)
    have hva_notW : v_a ∉ W := by
      intro hx
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left e1 hva_e0)
    have hvb_notW1 : v_b ∉ W1 := fun h => hvb_notW (hW1sub h)
    have hva_notW2 : v_a ∉ W2 := fun h => hva_notW (hW2W h)
    let g1 := insert v_b W1
    have hg1card : g1.card = k := by
      dsimp [g1]
      rw [Finset.card_insert_of_notMem hvb_notW1, hW1c]
      omega
    let g2 := insert v_a W2
    have hg2card : g2.card = k := by
      dsimp [g2]
      rw [Finset.card_insert_of_notMem hva_notW2, hW2c]
      omega
    -- Boolean dichotomy on the colours of the adjacent pair (e0, e1).
    have hcolors :
        (col e0 ≠ cW ∧ col e1 = cW) ∨ (col e0 = cW ∧ col e1 ≠ cW) := by
      have hne := hmix01
      cases hcol0 : col e0 <;> cases hcol1 : col e1 <;> cases hcolW : cW <;> simp_all

    -- Mono-W connectors (paper Lemma 7); standalone to avoid heartbeat blowup.
    rcases hcolors with hpair | hpair
    · exact lemma7_mono_connector col hk hN hNoT hNoF cW W hWmono
        e0 e1 he0 he1 hmix01 hi01 U rfl hdisUW
        W1 W2 w hW1sub hW2W hW1c hW2c hdisW1W2 hwW hw_not_W1 hw_not_W2
        h1 h2 h1card h2card h1col h2col hcard_left
        v_a v_b hva_e0 hva_not_e1 hvb_e1 hvb_not_e0 I rfl hIcard
        (Or.inl hpair)
    · exact lemma7_mono_connector col hk hN hNoT hNoF cW W hWmono
        e0 e1 he0 he1 hmix01 hi01 U rfl hdisUW
        W1 W2 w hW1sub hW2W hW1c hW2c hdisW1W2 hwW hw_not_W1 hw_not_W2
        h1 h2 h1card h2card h1col h2col hcard_left
        v_a v_b hva_e0 hva_not_e1 hvb_e1 hvb_not_e0 I rfl hIcard
        (Or.inr hpair)



/-- Triple intersection cardinality in the injective 9-vertex model. -/
private lemma tri_inter_card {N : ℕ} {p : Fin 9 → Fin N} (hp : Function.Injective p)
    (a b c d e f : Fin 9) :
    (({p a, p b, p c} : Finset (Fin N)) ∩ {p d, p e, p f}).card =
      (({a, b, c} : Finset (Fin 9)) ∩ {d, e, f}).card := by
  have h1 : ({p a, p b, p c} : Finset (Fin N)) = ({a, b, c} : Finset (Fin 9)).image p := by
    ext x; simp
  have h2 : ({p d, p e, p f} : Finset (Fin N)) = ({d, e, f} : Finset (Fin 9)).image p := by
    ext x; simp
  rw [h1, h2, ← Finset.image_inter _ _ hp]
  exact Finset.card_image_of_injective _ hp

/-- Triple cardinality in the injective 9-vertex model. -/
private lemma tri_card {N : ℕ} {p : Fin 9 → Fin N} (hp : Function.Injective p)
    (a b c : Fin 9) (h : (({a, b, c} : Finset (Fin 9))).card = 3) :
    ({p a, p b, p c} : Finset (Fin N)).card = 3 := by
  have h1 : ({p a, p b, p c} : Finset (Fin N)) = ({a, b, c} : Finset (Fin 9)).image p := by
    ext x; simp
  rw [h1, Finset.card_image_of_injective _ hp]
  exact h

/-- Triple disjointness in the injective 9-vertex model. -/
private lemma tri_disj {N : ℕ} {p : Fin 9 → Fin N} (hp : Function.Injective p)
    (a b c d e f : Fin 9)
    (h : Disjoint ({a, b, c} : Finset (Fin 9)) {d, e, f}) :
    Disjoint ({p a, p b, p c} : Finset (Fin N)) {p d, p e, p f} := by
  rw [Finset.disjoint_iff_inter_eq_empty] at h ⊢
  rw [← Finset.card_eq_zero, tri_inter_card hp]
  rw [Finset.card_eq_zero.mpr h]

/-- `cor8_case`: if `{p 1, p 8, p 5}` has colour `c` (the colour of `e`, `f`), force
`g = {p 0, p 3, p 6}` and `h = {p 4, p 7, p 2}` to have colour `!c`, then `e', g, f', h`
form a monochromatic `C^3_4` in colour `!c`. -/
private lemma cor8_case {N : ℕ} (col : Finset (Fin N) → Bool) (c : Bool)
    (hNoC : ¬ HasCycle N 3 4 col c) (hNoNotC : ¬ HasCycle N 3 4 col (!c))
    (p : Fin 9 → Fin N) (hp : Function.Injective p)
    (he : col ({p 0, p 1, p 2} : Finset (Fin N)) = c)
    (he' : col ({p 1, p 2, p 3} : Finset (Fin N)) = !c)
    (hf : col ({p 4, p 5, p 6} : Finset (Fin N)) = c)
    (hf' : col ({p 5, p 6, p 7} : Finset (Fin N)) = !c)
    (hx : col ({p 1, p 8, p 5} : Finset (Fin N)) = c) : False := by
  have hk : 3 ≤ 3 := le_refl 3
  have hg : col ({p 0, p 3, p 6} : Finset (Fin N)) = !c := by
    by_contra hne
    have hgc : col ({p 0, p 3, p 6} : Finset (Fin N)) = c := by
      cases hcc : col ({p 0, p 3, p 6} : Finset (Fin N)) <;> cases c <;> simp_all
    refine hNoC (hasCycle_of_four_cycle col c hk
      ({p 0, p 1, p 2} : Finset (Fin N)) ({p 1, p 8, p 5} : Finset (Fin N))
      ({p 4, p 5, p 6} : Finset (Fin N)) ({p 0, p 3, p 6} : Finset (Fin N))
      (tri_card hp 0 1 2 (by decide)) (tri_card hp 1 8 5 (by decide))
      (tri_card hp 4 5 6 (by decide)) (tri_card hp 0 3 6 (by decide))
      he hx hf hgc
      (by rw [tri_inter_card hp]; decide) (by rw [tri_inter_card hp]; decide)
      (by rw [tri_inter_card hp]; decide) (by rw [tri_inter_card hp]; decide)
      (tri_disj hp 0 1 2 4 5 6 (by decide)) (tri_disj hp 1 8 5 0 3 6 (by decide)))
  have hh : col ({p 4, p 7, p 2} : Finset (Fin N)) = !c := by
    by_contra hne
    have hhc : col ({p 4, p 7, p 2} : Finset (Fin N)) = c := by
      cases hcc : col ({p 4, p 7, p 2} : Finset (Fin N)) <;> cases c <;> simp_all
    refine hNoC (hasCycle_of_four_cycle col c hk
      ({p 4, p 5, p 6} : Finset (Fin N)) ({p 4, p 7, p 2} : Finset (Fin N))
      ({p 0, p 1, p 2} : Finset (Fin N)) ({p 1, p 8, p 5} : Finset (Fin N))
      (tri_card hp 4 5 6 (by decide)) (tri_card hp 4 7 2 (by decide))
      (tri_card hp 0 1 2 (by decide)) (tri_card hp 1 8 5 (by decide))
      hf hhc he hx
      (by rw [tri_inter_card hp]; decide) (by rw [tri_inter_card hp]; decide)
      (by rw [tri_inter_card hp]; decide) (by rw [tri_inter_card hp]; decide)
      (tri_disj hp 4 5 6 0 1 2 (by decide)) (tri_disj hp 4 7 2 1 8 5 (by decide)))
  exact hNoNotC (hasCycle_of_four_cycle col (!c) hk
    ({p 1, p 2, p 3} : Finset (Fin N)) ({p 0, p 3, p 6} : Finset (Fin N))
    ({p 5, p 6, p 7} : Finset (Fin N)) ({p 4, p 7, p 2} : Finset (Fin N))
    (tri_card hp 1 2 3 (by decide)) (tri_card hp 0 3 6 (by decide))
    (tri_card hp 5 6 7 (by decide)) (tri_card hp 4 7 2 (by decide))
    he' hg hf' hh
    (by rw [tri_inter_card hp]; decide) (by rw [tri_inter_card hp]; decide)
    (by rw [tri_inter_card hp]; decide) (by rw [tri_inter_card hp]; decide)
    (tri_disj hp 1 2 3 5 6 7 (by decide)) (tri_disj hp 0 3 6 4 7 2 (by decide)))

/-- Reordering helper for triples. -/
private lemma triple_eq {N : ℕ} {p : Fin 9 → Fin N} {a b c x y z : Fin 9}
    (hx : x = a) (hy : y = b) (hz : z = c) :
    ({p x, p y, p z} : Finset (Fin N)) = {p a, p b, p c} := by
  subst hx; subst hy; subst hz; rfl

/-- Corollary 8 core (k = 3): the 9 explicitly distinct vertices
`v1=p 0, v2=p 1, v3=p 2, v4=p 3, w1=p 4, w2=p 5, w3=p 6, w4=p 7, u=p 8`
with `e, e'` and `f, f'` bichromatic pairs give a contradiction. -/
lemma cor8_core {N : ℕ} (col : Finset (Fin N) → Bool)
    (hNoT : ¬ HasCycle N 3 4 col true) (hNoF : ¬ HasCycle N 3 4 col false)
    (p : Fin 9 → Fin N) (hp : Function.Injective p)
    (he : col ({p 0, p 1, p 2} : Finset (Fin N)) = true)
    (he' : col ({p 1, p 2, p 3} : Finset (Fin N)) = false)
    (hf : col ({p 4, p 5, p 6} : Finset (Fin N)) = true)
    (hf' : col ({p 5, p 6, p 7} : Finset (Fin N)) = false) : False := by
  by_cases hx : col ({p 1, p 8, p 5} : Finset (Fin N)) = true
  · exact cor8_case col true hNoT hNoF p hp he he' hf hf' hx
  · have hxf : col ({p 1, p 8, p 5} : Finset (Fin N)) = false := by
      cases hc : col ({p 1, p 8, p 5} : Finset (Fin N)) <;> simp_all
    let σ : Fin 9 → Fin 9 := fun i =>
      if i = 0 then 3 else if i = 3 then 0 else
      if i = 4 then 7 else if i = 7 then 4 else i
    have hσ : Function.Injective σ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [σ]
    have hp' : Function.Injective (fun i => p (σ i)) := fun i j h => hσ (hp h)
    have hset0 : ({p (σ 0), p (σ 1), p (σ 2)} : Finset (Fin N)) = {p 3, p 1, p 2} := by
      apply triple_eq <;> simp [σ]
    have hset0' : ({p 3, p 1, p 2} : Finset (Fin N)) = {p 1, p 2, p 3} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hset1 : ({p (σ 1), p (σ 2), p (σ 3)} : Finset (Fin N)) = {p 1, p 2, p 0} := by
      apply triple_eq <;> simp [σ]
    have hset1' : ({p 1, p 2, p 0} : Finset (Fin N)) = {p 0, p 1, p 2} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hset4 : ({p (σ 4), p (σ 5), p (σ 6)} : Finset (Fin N)) = {p 7, p 5, p 6} := by
      apply triple_eq <;> simp [σ]
    have hset4' : ({p 7, p 5, p 6} : Finset (Fin N)) = {p 5, p 6, p 7} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hset5 : ({p (σ 5), p (σ 6), p (σ 7)} : Finset (Fin N)) = {p 5, p 6, p 4} := by
      apply triple_eq <;> simp [σ]
    have hset5' : ({p 5, p 6, p 4} : Finset (Fin N)) = {p 4, p 5, p 6} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hset6 : ({p (σ 1), p (σ 8), p (σ 5)} : Finset (Fin N)) = {p 1, p 8, p 5} := by
      apply triple_eq <;> simp [σ]
    have hc0 : col ({p (σ 0), p (σ 1), p (σ 2)} : Finset (Fin N)) = false := by
      rw [hset0, hset0']; exact he'
    have hc1 : col ({p (σ 1), p (σ 2), p (σ 3)} : Finset (Fin N)) = true := by
      rw [hset1, hset1']; exact he
    have hc4 : col ({p (σ 4), p (σ 5), p (σ 6)} : Finset (Fin N)) = false := by
      rw [hset4, hset4']; exact hf'
    have hc5 : col ({p (σ 5), p (σ 6), p (σ 7)} : Finset (Fin N)) = true := by
      rw [hset5, hset5']; exact hf
    have hc6 : col ({p (σ 1), p (σ 8), p (σ 5)} : Finset (Fin N)) = false := by
      rw [hset6]; exact hxf
    exact cor8_case col false hNoF hNoT (fun i => p (σ i)) hp' hc0 hc1 hc4 hc5 hc6

private lemma extract_pair {α : Type*} [DecidableEq α]
    (X Y : Finset α) (hX : X.card = 3) (hY : Y.card = 3) (hXY : (X ∩ Y).card = 2) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
      X = {a, b, c} ∧ Y = {d, b, c} := by
  obtain ⟨b, c, hbc, hP⟩ := Finset.card_eq_two.mp hXY
  have hXd : (X \ Y).card = 1 := by
    have h := Finset.card_sdiff_of_subset (s := X ∩ Y) (t := X) Finset.inter_subset_left
    have h1 : X \ (X ∩ Y) = X \ Y := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← h1, h, hX, hXY]
  have hYd : (Y \ X).card = 1 := by
    have h := Finset.card_sdiff_of_subset (s := X ∩ Y) (t := Y) Finset.inter_subset_right
    have h1 : Y \ (X ∩ Y) = Y \ X := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← h1, h, hY, hXY]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hXd
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hYd
  have hXeq : X = {a, b, c} := by
    have hU : X \ Y ∪ (X ∩ Y) = X := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← hU, ha, hP]
    ext x; simp; tauto
  have hYeq : Y = {d, b, c} := by
    have hU : Y \ X ∪ (X ∩ Y) = Y := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← hU, hd, hP]
    ext x; simp; tauto
  have haY : a ∉ Y := by
    have hm : a ∈ X \ Y := by rw [ha]; simp
    exact (Finset.mem_sdiff.mp hm).2
  have hdX : d ∉ X := by
    have hm : d ∈ Y \ X := by rw [hd]; simp
    exact (Finset.mem_sdiff.mp hm).2
  have hbX : b ∈ X := by rw [hXeq]; simp
  have hcX : c ∈ X := by rw [hXeq]; simp
  have hbY : b ∈ Y := by rw [hYeq]; simp
  have hcY : c ∈ Y := by rw [hYeq]; simp
  have hdY : d ∈ Y := by rw [hYeq]; simp
  refine ⟨a, b, c, d, ?_, ?_, hbc, ?_, ?_, ?_, hXeq, hYeq⟩
  · intro h; exact haY (h ▸ hbY)
  · intro h; exact haY (h ▸ hcY)
  · intro h; exact haY (h ▸ hdY)
  · intro h; exact hdX (h ▸ hbX)
  · intro h; exact hdX (h ▸ hcX)

lemma cor8_extract {N : ℕ} (hN : N = 9)
    (C D E F : Finset (Fin N))
    (hC : C.card = 3) (hD : D.card = 3) (hE : E.card = 3) (hF' : F.card = 3)
    (hCDi : (C ∩ D).card = 2) (hEFi : (E ∩ F).card = 2)
    (hdis : Disjoint (C ∪ D) (E ∪ F)) :
    ∃ p : Fin 9 → Fin N, Function.Injective p ∧
      ({p 0, p 1, p 2} : Finset (Fin N)) = C ∧ ({p 1, p 2, p 3} : Finset (Fin N)) = D ∧
      ({p 4, p 5, p 6} : Finset (Fin N)) = E ∧ ({p 5, p 6, p 7} : Finset (Fin N)) = F := by
  obtain ⟨v1, v2, v3, v4, hv12, hv13, hv23, hv14, hv24, hv34, hCeq, hDeq⟩ :=
    extract_pair C D hC hD hCDi
  obtain ⟨w1, w2, w3, w4, hw12, hw13, hw23, hw14, hw24, hw34, hEeq, hFeq⟩ :=
    extract_pair E F hE hF' hEFi
  -- membership facts
  have hv1C : v1 ∈ C := by rw [hCeq]; simp
  have hv2C : v2 ∈ C := by rw [hCeq]; simp
  have hv3C : v3 ∈ C := by rw [hCeq]; simp
  have hv4D : v4 ∈ D := by rw [hDeq]; simp
  have hv2D : v2 ∈ D := by rw [hDeq]; simp
  have hv3D : v3 ∈ D := by rw [hDeq]; simp
  have hw1E : w1 ∈ E := by rw [hEeq]; simp
  have hw2E : w2 ∈ E := by rw [hEeq]; simp
  have hw3E : w3 ∈ E := by rw [hEeq]; simp
  have hw4F : w4 ∈ F := by rw [hFeq]; simp
  have hw2F : w2 ∈ F := by rw [hFeq]; simp
  have hw3F : w3 ∈ F := by rw [hFeq]; simp
  -- each v is in C∪D, each w in E∪F, hence cross-disjoint
  have hCDsub : C ⊆ C ∪ D := Finset.subset_union_left
  have hDsub : D ⊆ C ∪ D := Finset.subset_union_right
  have hEsub : E ⊆ E ∪ F := Finset.subset_union_left
  have hFsub : F ⊆ E ∪ F := Finset.subset_union_right
  have hcross : ∀ (v w : Fin N), v ∈ C ∪ D → w ∈ E ∪ F → v ≠ w := by
    intro v w hv hw hvw
    rw [Finset.disjoint_left] at hdis
    exact hdis hv (hvw ▸ hw)
  have hv1w1 : v1 ≠ w1 := hcross v1 w1 (hCDsub hv1C) (hEsub hw1E)
  have hv1w2 : v1 ≠ w2 := hcross v1 w2 (hCDsub hv1C) (hEsub hw2E)
  have hv1w3 : v1 ≠ w3 := hcross v1 w3 (hCDsub hv1C) (hEsub hw3E)
  have hv1w4 : v1 ≠ w4 := hcross v1 w4 (hCDsub hv1C) (hFsub hw4F)
  have hv2w1 : v2 ≠ w1 := hcross v2 w1 (hCDsub hv2C) (hEsub hw1E)
  have hv2w2 : v2 ≠ w2 := hcross v2 w2 (hCDsub hv2C) (hEsub hw2E)
  have hv2w3 : v2 ≠ w3 := hcross v2 w3 (hCDsub hv2C) (hEsub hw3E)
  have hv2w4 : v2 ≠ w4 := hcross v2 w4 (hCDsub hv2C) (hFsub hw4F)
  have hv3w1 : v3 ≠ w1 := hcross v3 w1 (hCDsub hv3C) (hEsub hw1E)
  have hv3w2 : v3 ≠ w2 := hcross v3 w2 (hCDsub hv3C) (hEsub hw2E)
  have hv3w3 : v3 ≠ w3 := hcross v3 w3 (hCDsub hv3C) (hEsub hw3E)
  have hv3w4 : v3 ≠ w4 := hcross v3 w4 (hCDsub hv3C) (hFsub hw4F)
  have hv4w1 : v4 ≠ w1 := hcross v4 w1 (hDsub hv4D) (hEsub hw1E)
  have hv4w2 : v4 ≠ w2 := hcross v4 w2 (hDsub hv4D) (hEsub hw2E)
  have hv4w3 : v4 ≠ w3 := hcross v4 w3 (hDsub hv4D) (hEsub hw3E)
  have hv4w4 : v4 ≠ w4 := hcross v4 w4 (hDsub hv4D) (hFsub hw4F)
  -- card of C∪D∪E∪F = 8, so complement has 1 element
  have hcardCD : (C ∪ D).card = 4 := by
    have h := Finset.card_union_add_card_inter C D
    omega
  have hcardEF : (E ∪ F).card = 4 := by
    have h := Finset.card_union_add_card_inter E F
    omega
  have hdis8 : Disjoint (C ∪ D) (E ∪ F) := hdis
  have hcard8 : (C ∪ D ∪ E ∪ F).card = 8 := by
    have h1 : Disjoint (C ∪ D) (E ∪ F) := hdis
    have h2 : (C ∪ D ∪ E ∪ F) = (C ∪ D) ∪ (E ∪ F) := by ext x; simp
    rw [h2, Finset.card_union_of_disjoint h1, hcardCD, hcardEF]
  have hcard_univ : (Finset.univ : Finset (Fin N)).card = 9 := by
    rw [Finset.card_univ, Fintype.card_fin, hN]
  have hcompl_card : ((Finset.univ : Finset (Fin N)) \ (C ∪ D ∪ E ∪ F)).card = 1 := by
    have hsub : (C ∪ D ∪ E ∪ F) ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
    have h := Finset.card_sdiff_of_subset hsub
    rw [h, hcard_univ, hcard8]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcompl_card
  have hu_notin : u ∉ C ∪ D ∪ E ∪ F := by
    have hm : u ∈ (Finset.univ : Finset (Fin N)) \ (C ∪ D ∪ E ∪ F) := by rw [hu]; simp
    exact (Finset.mem_sdiff.mp hm).2
  have hv1ne_u : v1 ≠ u := fun h => hu_notin (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv1C)))
  have hv2ne_u : v2 ≠ u := fun h => hu_notin (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv2C)))
  have hv3ne_u : v3 ≠ u := fun h => hu_notin (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv3C)))
  have hv4ne_u : v4 ≠ u := fun h => hu_notin (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv4D)))
  have hw1ne_u : w1 ≠ u := fun h => hu_notin (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hw1E))
  have hw2ne_u : w2 ≠ u := fun h => hu_notin (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hw2E))
  have hw3ne_u : w3 ≠ u := fun h => hu_notin (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hw3E))
  have hw4ne_u : w4 ≠ u := fun h => hu_notin (h ▸ Finset.mem_union_right _ hw4F)
  let p : Fin 9 → Fin N := ![v1, v2, v3, v4, w1, w2, w3, w4, u]
  have hp0 : p 0 = v1 := rfl
  have hp1 : p 1 = v2 := rfl
  have hp2 : p 2 = v3 := rfl
  have hp3 : p 3 = v4 := rfl
  have hp4 : p 4 = w1 := rfl
  have hp5 : p 5 = w2 := rfl
  have hp6 : p 6 = w3 := rfl
  have hp7 : p 7 = w4 := rfl
  have hp8 : p 8 = u := rfl
  have hpinj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
    all_goals first | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption) | exact absurd hij (by simp_all) | exact absurd hij.symm (by simp_all)
  have htrip : ∀ a b c d e f : Fin N, ({a, b, c} : Finset (Fin N)) = {d, e, f} →
      ({a, b, c} : Finset (Fin N)) = {d, e, f} := fun _ _ _ _ _ _ h => h
  refine ⟨p, hpinj, ?_, ?_, ?_, ?_⟩
  · rw [hp0, hp1, hp2]
    exact hCeq.symm
  · rw [hp1, hp2, hp3]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, hDeq]
    constructor
    · rintro (rfl | rfl | rfl) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  · rw [hp4, hp5, hp6]; exact hEeq.symm
  · rw [hp5, hp6, hp7]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, hFeq]
    constructor
    · rintro (rfl | rfl | rfl) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp


/-- Helper: reorder a triple of images under `p`. -/
private lemma trip_perm {N : ℕ} {p : Fin 9 → Fin N} {σ : Fin 9 → Fin 9} {a b c u v w : Fin 9}
    (ha : σ a = u) (hb : σ b = v) (hc : σ c = w) :
    ({p (σ a), p (σ b), p (σ c)} : Finset (Fin N)) = {p u, p v, p w} := by
  rw [ha, hb, hc]

/-- Helper: apply `cor8_core` after reindexing by an injective `σ`. -/
private lemma cor8_core_at {N : ℕ} (col : Finset (Fin N) → Bool)
    (hNoT : ¬ HasCycle N 3 4 col true) (hNoF : ¬ HasCycle N 3 4 col false)
    (p : Fin 9 → Fin N) (hp : Function.Injective p)
    (σ : Fin 9 → Fin 9) (hσ : Function.Injective σ)
    (h0 : col ({p (σ 0), p (σ 1), p (σ 2)} : Finset (Fin N)) = true)
    (h1 : col ({p (σ 1), p (σ 2), p (σ 3)} : Finset (Fin N)) = false)
    (h4 : col ({p (σ 4), p (σ 5), p (σ 6)} : Finset (Fin N)) = true)
    (h5 : col ({p (σ 5), p (σ 6), p (σ 7)} : Finset (Fin N)) = false) : False :=
  cor8_core col hNoT hNoF (fun i => p (σ i)) (fun i j h => hσ (hp h)) h0 h1 h4 h5

/-- Corollary 8 (k = 3) from Remark 3 pairs: two disjoint bichromatic pairs
each meeting in `2` vertices contradict absence of monochromatic `C^3_4`. -/
lemma cor8_k3 {N : ℕ} (col : Finset (Fin N) → Bool) (hN : N = 9)
    (hNoT : ¬ HasCycle N 3 4 col true) (hNoF : ¬ HasCycle N 3 4 col false)
    (C D E F : Finset (Fin N))
    (hC : C.card = 3) (hD : D.card = 3) (hE : E.card = 3) (hF' : F.card = 3)
    (hCD : col C ≠ col D) (hEF : col E ≠ col F)
    (hCDi : (C ∩ D).card = 2) (hEFi : (E ∩ F).card = 2)
    (hdis : Disjoint (C ∪ D) (E ∪ F)) : False := by
  obtain ⟨p, hp, h0, h1, h4, h5⟩ := cor8_extract hN C D E F hC hD hE hF' hCDi hEFi hdis
  have hCtrue_or : col C = true ∨ col C = false := by cases col C <;> simp
  rcases hCtrue_or with hcCT | hcCF
  · have hcDT : col D = false := by
      cases h : col D <;> simp_all
    have h0' : col ({p 0, p 1, p 2} : Finset (Fin N)) = true := by rw [h0]; exact hcCT
    have h1' : col ({p 1, p 2, p 3} : Finset (Fin N)) = false := by rw [h1]; exact hcDT
    have hEcase : col E = true ∨ col E = false := by cases col E <;> simp
    rcases hEcase with hcET | hcEF
    · have h4' : col ({p 4, p 5, p 6} : Finset (Fin N)) = true := by rw [h4]; exact hcET
      have h5' : col ({p 5, p 6, p 7} : Finset (Fin N)) = false := by
        rw [h5]; cases h : col F <;> simp_all
      exact cor8_core col hNoT hNoF p hp h0' h1' h4' h5'
    · have hcFT : col F = true := by
        cases h : col F <;> simp_all
      -- swap the roles of E and F: use τ swapping indices 4 and 7
      let τ : Fin 9 → Fin 9 := fun i => if i = 4 then 7 else if i = 7 then 4 else i
      have hτ : Function.Injective τ := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [τ]
      have hFtrue : col ({p 5, p 6, p 7} : Finset (Fin N)) = true := by rw [h5]; exact hcFT
      have hEfalse : col ({p 4, p 5, p 6} : Finset (Fin N)) = false := by rw [h4]; exact hcEF
      have e4 : ({p (τ 4), p (τ 5), p (τ 6)} : Finset (Fin N)) = {p 5, p 6, p 7} := by
        rw [trip_perm (u := 7) (v := 5) (w := 6) (by decide) (by decide) (by decide)]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      have e5 : ({p (τ 5), p (τ 6), p (τ 7)} : Finset (Fin N)) = {p 4, p 5, p 6} := by
        rw [trip_perm (u := 5) (v := 6) (w := 4) (by decide) (by decide) (by decide)]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      have e0 : ({p (τ 0), p (τ 1), p (τ 2)} : Finset (Fin N)) = {p 0, p 1, p 2} := by
        rw [trip_perm (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide)]
      have e1 : ({p (τ 1), p (τ 2), p (τ 3)} : Finset (Fin N)) = {p 1, p 2, p 3} := by
        rw [trip_perm (u := 1) (v := 2) (w := 3) (by decide) (by decide) (by decide)]
      exact cor8_core_at col hNoT hNoF p hp τ hτ
        (by rw [e0]; exact h0') (by rw [e1]; exact h1')
        (by rw [e4]; exact hFtrue) (by rw [e5]; exact hEfalse)
  · -- C is false, so D is true
    have hcDT : col D = true := by cases h : col D <;> simp_all
    have h1' : col ({p 1, p 2, p 3} : Finset (Fin N)) = true := by rw [h1]; exact hcDT
    have h0' : col ({p 0, p 1, p 2} : Finset (Fin N)) = false := by rw [h0]; exact hcCF
    have hEcase : col E = true ∨ col E = false := by cases col E <;> simp
    rcases hEcase with hcET | hcEF
    · -- D true, C false; E true, F false
      let τ : Fin 9 → Fin 9 := fun i => if i = 0 then 3 else if i = 3 then 0 else i
      have hτ : Function.Injective τ := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [τ]
      have e0 : ({p (τ 0), p (τ 1), p (τ 2)} : Finset (Fin N)) = {p 1, p 2, p 3} := by
        rw [trip_perm (u := 3) (v := 1) (w := 2) (by decide) (by decide) (by decide)]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      have e1 : ({p (τ 1), p (τ 2), p (τ 3)} : Finset (Fin N)) = {p 0, p 1, p 2} := by
        rw [trip_perm (u := 1) (v := 2) (w := 0) (by decide) (by decide) (by decide)]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      have e4 : ({p (τ 4), p (τ 5), p (τ 6)} : Finset (Fin N)) = {p 4, p 5, p 6} := by
        rw [trip_perm (u := 4) (v := 5) (w := 6) (by decide) (by decide) (by decide)]
      have e5 : ({p (τ 5), p (τ 6), p (τ 7)} : Finset (Fin N)) = {p 5, p 6, p 7} := by
        rw [trip_perm (u := 5) (v := 6) (w := 7) (by decide) (by decide) (by decide)]
      have h4' : col ({p 4, p 5, p 6} : Finset (Fin N)) = true := by rw [h4]; exact hcET
      have h5' : col ({p 5, p 6, p 7} : Finset (Fin N)) = false := by
        rw [h5]; cases h : col F <;> simp_all
      exact cor8_core_at col hNoT hNoF p hp τ hτ
        (by rw [e0]; exact h1') (by rw [e1]; exact h0')
        (by rw [e4]; exact h4') (by rw [e5]; exact h5')
    · -- D true, C false; E false, F true: swap both pairs
      let τ : Fin 9 → Fin 9 := fun i =>
        if i = 0 then 3 else if i = 3 then 0 else
        if i = 4 then 7 else if i = 7 then 4 else i
      have hτ : Function.Injective τ := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [τ]
      have hcFT : col F = true := by cases h : col F <;> simp_all
      have h4' : col ({p 4, p 5, p 6} : Finset (Fin N)) = false := by rw [h4]; exact hcEF
      have h5' : col ({p 5, p 6, p 7} : Finset (Fin N)) = true := by rw [h5]; exact hcFT
      have e0 : ({p (τ 0), p (τ 1), p (τ 2)} : Finset (Fin N)) = {p 1, p 2, p 3} := by
        rw [trip_perm (u := 3) (v := 1) (w := 2) (by decide) (by decide) (by decide)]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      have e1 : ({p (τ 1), p (τ 2), p (τ 3)} : Finset (Fin N)) = {p 0, p 1, p 2} := by
        rw [trip_perm (u := 1) (v := 2) (w := 0) (by decide) (by decide) (by decide)]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      have e4 : ({p (τ 4), p (τ 5), p (τ 6)} : Finset (Fin N)) = {p 5, p 6, p 7} := by
        rw [trip_perm (u := 7) (v := 5) (w := 6) (by decide) (by decide) (by decide)]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      have e5 : ({p (τ 5), p (τ 6), p (τ 7)} : Finset (Fin N)) = {p 4, p 5, p 6} := by
        rw [trip_perm (u := 5) (v := 6) (w := 4) (by decide) (by decide) (by decide)]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      exact cor8_core_at col hNoT hNoF p hp τ hτ
        (by rw [e0]; exact h1') (by rw [e1]; exact h0')
        (by rw [e4]; exact h5') (by rw [e5]; exact h4')

/-- The fixed `9`-block configuration for Theorem 9 (`k ≥ 4`).
`e = insert v1 VI`, `e' = insert vk1 VI`, `f = insert w1 WI`, `f' = insert wk1 WI`. -/
structure Thm9Cfg (N k : ℕ) (col : Finset (Fin N) → Bool) where
  hk : 4 ≤ k
  v1 : Fin N
  vk1 : Fin N
  w1 : Fin N
  wk1 : Fin N
  u : Fin N
  VI : Finset (Fin N)
  WI : Finset (Fin N)
  A : Finset (Fin N)
  B : Finset (Fin N)
  hVI : VI.card = k - 1
  hWI : WI.card = k - 1
  hA : A.card = k - 3
  hB : B.card = k - 3
  hE : col (insert v1 VI) = true
  hE' : col (insert vk1 VI) = false
  hF : col (insert w1 WI) = true
  hF' : col (insert wk1 WI) = false
  hv1_disj : v1 ∉ VI ∪ WI ∪ A ∪ B
  hvk1_disj : vk1 ∉ VI ∪ WI ∪ A ∪ B
  hw1_disj : w1 ∉ VI ∪ WI ∪ A ∪ B
  hwk1_disj : wk1 ∉ VI ∪ WI ∪ A ∪ B
  hu_disj : u ∉ VI ∪ WI ∪ A ∪ B
  hv1_vk1 : v1 ≠ vk1
  hv1_w1 : v1 ≠ w1
  hv1_wk1 : v1 ≠ wk1
  hv1_u : v1 ≠ u
  hvk1_w1 : vk1 ≠ w1
  hvk1_wk1 : vk1 ≠ wk1
  hvk1_u : vk1 ≠ u
  hw1_wk1 : w1 ≠ wk1
  hw1_u : w1 ≠ u
  hwk1_u : wk1 ≠ u
  hVI_WI : Disjoint VI WI
  hVI_A : Disjoint VI A
  hVI_B : Disjoint VI B
  hWI_A : Disjoint WI A
  hWI_B : Disjoint WI B
  hA_B : Disjoint A B

private lemma card_three_union {α : Type*} [DecidableEq α] {a b d : α} {T S : Finset α}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : a ∉ T ∪ S) (hb : b ∉ T ∪ S) (hd : d ∉ T ∪ S)
    (hTS : Disjoint T S) :
    (({a, b, d} : Finset α) ∪ T ∪ S).card = T.card + S.card + 3 := by
  have hEq : ({a, b, d} : Finset α) ∪ T ∪ S = insert a (insert b (insert d (T ∪ S))) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hEq]
  have hbd' : b ∉ insert d (T ∪ S) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact hbd h1
    · exact hb h1
  have had' : a ∉ insert b (insert d (T ∪ S)) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact hab h1
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact had h2
      · exact ha h2
  rw [Finset.card_insert_of_notMem had', Finset.card_insert_of_notMem hbd',
    Finset.card_insert_of_notMem hd, Finset.card_union_of_disjoint hTS]

private lemma card_four_union {α : Type*} [DecidableEq α] {a b d e : α} {T S : Finset α}
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (ha : a ∉ T ∪ S) (hb : b ∉ T ∪ S) (hd : d ∉ T ∪ S) (he : e ∉ T ∪ S)
    (hTS : Disjoint T S) :
    (({a, b, d, e} : Finset α) ∪ T ∪ S).card = T.card + S.card + 4 := by
  have hEq : ({a, b, d, e} : Finset α) ∪ T ∪ S =
      insert a (insert b (insert d (insert e (T ∪ S)))) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hEq]
  have hde' : d ∉ insert e (T ∪ S) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact hde h1
    · exact hd h1
  have hbe' : b ∉ insert d (insert e (T ∪ S)) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact hbd h1
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact hbe h2
      · exact hb h2
  have hae' : a ∉ insert b (insert d (insert e (T ∪ S))) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact hab h1
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact had h2
      · rcases Finset.mem_insert.mp h2 with h3 | h3
        · exact hae h3
        · exact ha h3
  rw [Finset.card_insert_of_notMem hae', Finset.card_insert_of_notMem hbe',
    Finset.card_insert_of_notMem hde', Finset.card_insert_of_notMem he,
    Finset.card_union_of_disjoint hTS]

private lemma sdiff_sum_eq {a b k : ℕ} (h : a + b = k - 3) :
    (k - 3 - a) + (k - 3 - b) = k - 3 := by omega

private lemma add_three_eq {a b k : ℕ} (h : a + b = k - 3) (hk : 3 ≤ k) :
    a + b + 3 = k := by omega

private lemma f2_arith {t s k : ℕ} (h : t + s = k - 3) (ht : 0 < t) :
    (k - 3 - t) + (k - 3 - s - 1) + 4 = k := by omega

private lemma bool_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

private lemma bool_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

private lemma g1_arith {t s k : ℕ} (h : t + s = k - 3) (ht : 0 < t) :
    (t - 1) + (s + 1) + 3 = k := by omega

set_option maxHeartbeats 1000000 in
/-- Theorem 9 Claim 1 (index `i = j` repaired by using `r ∈ WI \ {wj}`). -/
lemma claim1 {N k : ℕ} (col : Finset (Fin N) → Bool) (c : Thm9Cfg N k col)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (T S : Finset (Fin N)) (hTA : T ⊆ c.A) (hSB : S ⊆ c.B)
    (hTS : T.card + S.card = k - 3)
    (t1 s1 : Fin N) (ht1 : t1 ∈ T) (hs1 : s1 ∈ c.B \ S)
    (vi wj : Fin N) (hvi : vi ∈ c.VI) (hwj : wj ∈ c.WI)
    (he1 : col ({c.w1, c.wk1, vi} ∪ T ∪ S) = true) :
    col ({c.v1, c.vk1, wj} ∪ (T.erase t1) ∪ insert s1 S) = true := by
  have hk1 : 1 ≤ k := le_trans (by decide : (1 : ℕ) ≤ 4) c.hk
  have hk3 : 3 ≤ k := le_trans (by decide : (3 : ℕ) ≤ 4) c.hk
  have hv1d := c.hv1_disj; simp only [Finset.mem_union, not_or] at hv1d
  have hvk1d := c.hvk1_disj; simp only [Finset.mem_union, not_or] at hvk1d
  have hw1d := c.hw1_disj; simp only [Finset.mem_union, not_or] at hw1d
  have hwk1d := c.hwk1_disj; simp only [Finset.mem_union, not_or] at hwk1d
  have hud := c.hu_disj; simp only [Finset.mem_union, not_or] at hud
  have hv1_VI : c.v1 ∉ c.VI := hv1d.1.1.1
  have hv1_WI : c.v1 ∉ c.WI := hv1d.1.1.2
  have hv1_A : c.v1 ∉ c.A := hv1d.1.2
  have hv1_B : c.v1 ∉ c.B := hv1d.2
  have hvk1_VI : c.vk1 ∉ c.VI := hvk1d.1.1.1
  have hvk1_WI : c.vk1 ∉ c.WI := hvk1d.1.1.2
  have hvk1_A : c.vk1 ∉ c.A := hvk1d.1.2
  have hvk1_B : c.vk1 ∉ c.B := hvk1d.2
  have hw1_VI : c.w1 ∉ c.VI := hw1d.1.1.1
  have hw1_WI : c.w1 ∉ c.WI := hw1d.1.1.2
  have hw1_A : c.w1 ∉ c.A := hw1d.1.2
  have hw1_B : c.w1 ∉ c.B := hw1d.2
  have hwk1_VI : c.wk1 ∉ c.VI := hwk1d.1.1.1
  have hwk1_WI : c.wk1 ∉ c.WI := hwk1d.1.1.2
  have hwk1_A : c.wk1 ∉ c.A := hwk1d.1.2
  have hwk1_B : c.wk1 ∉ c.B := hwk1d.2
  have hu_VI : c.u ∉ c.VI := hud.1.1.1
  have hu_WI : c.u ∉ c.WI := hud.1.1.2
  have hu_A : c.u ∉ c.A := hud.1.2
  have hu_B : c.u ∉ c.B := hud.2
  have hkVI : 1 < c.VI.card := by rw [c.hVI]; exact one_lt_sub_one hk3
  obtain ⟨vm, hvmVI, hvm_ne_vi⟩ := Finset.exists_mem_ne hkVI vi
  have hkWI : 1 < c.WI.card := by rw [c.hWI]; exact one_lt_sub_one hk3
  obtain ⟨r, hrWI, hr_ne_wj⟩ := Finset.exists_mem_ne hkWI wj
  have hTmemA : ∀ z, z ∈ T → z ∈ c.A := fun z hz => hTA hz
  have hSmemB : ∀ z, z ∈ S → z ∈ c.B := fun z hz => hSB hz
  have hs1B : s1 ∈ c.B := (Finset.mem_sdiff.mp hs1).1
  have hs1notS : s1 ∉ S := (Finset.mem_sdiff.mp hs1).2
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨t1, ht1⟩
  have hTSdis : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro z hzT hzS
    exact Finset.disjoint_left.mp c.hA_B (hTmemA z hzT) (hSmemB z hzS)
  let e := insert c.v1 c.VI
  let e' := insert c.vk1 c.VI
  let f := insert c.w1 c.WI
  let f' := insert c.wk1 c.WI
  let e1 := ({c.w1, c.wk1, vi} : Finset (Fin N)) ∪ T ∪ S
  let T' := c.A \ T
  let S' := c.B \ S
  let S'' := S' \ {s1}
  let f1 := ({c.u, vm, wj} : Finset (Fin N)) ∪ T' ∪ S'
  let h := ({c.v1, c.vk1, r} : Finset (Fin N)) ∪ T ∪ S
  let f2 := ({c.u, c.w1, c.wk1, vi} : Finset (Fin N)) ∪ T' ∪ S''
  let g1 := ({c.v1, c.vk1, wj} : Finset (Fin N)) ∪ (T.erase t1) ∪ insert s1 S
  have hecard : e.card = k := by
    dsimp [e]
    rw [Finset.card_insert_of_notMem hv1_VI, c.hVI]
    exact sub_one_add_one hk1
  have he'card : e'.card = k := by
    dsimp [e']
    rw [Finset.card_insert_of_notMem hvk1_VI, c.hVI]
    exact sub_one_add_one hk1
  have hfcard : f.card = k := by
    dsimp [f]
    rw [Finset.card_insert_of_notMem hw1_WI, c.hWI]
    exact sub_one_add_one hk1
  have hf'card : f'.card = k := by
    dsimp [f']
    rw [Finset.card_insert_of_notMem hwk1_WI, c.hWI]
    exact sub_one_add_one hk1
  have hT'card : T'.card = k - 3 - T.card := by
    dsimp [T']; rw [Finset.card_sdiff_of_subset hTA, c.hA]
  have hS'card : S'.card = k - 3 - S.card := by
    dsimp [S']; rw [Finset.card_sdiff_of_subset hSB, c.hB]
  have hT'S' : T'.card + S'.card = k - 3 := by
    rw [hT'card, hS'card]; exact sdiff_sum_eq hTS
  have hs1S' : s1 ∈ S' := hs1
  have hS''card : S''.card = S'.card - 1 := by
    dsimp [S'']; rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs1S')]
    simp
  have he1card : e1.card = k := by
    have h1w1 : c.w1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hw1_A (hTmemA c.w1 h)
      · exact hw1_B (hSmemB c.w1 h)
    have h1wk1 : c.wk1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hwk1_A (hTmemA c.wk1 h)
      · exact hwk1_B (hSmemB c.wk1 h)
    have h1vi : vi ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.disjoint_left.mp c.hVI_A hvi) (hTmemA vi h)
      · exact (Finset.disjoint_left.mp c.hVI_B hvi) (hSmemB vi h)
    have h1w1vi : c.w1 ≠ vi := fun h => hw1_VI (h ▸ hvi)
    have h1wk1vi : c.wk1 ≠ vi := fun h => hwk1_VI (h ▸ hvi)
    have hcard := card_three_union (a := c.w1) (b := c.wk1) (d := vi) (T := T) (S := S)
      c.hw1_wk1 h1w1vi h1wk1vi h1w1 h1wk1 h1vi hTSdis
    rw [hcard]
    exact add_three_eq hTS hk3
  have hf1card : f1.card = k := by
    have h1u : c.u ∉ T' ∪ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hu_A (Finset.mem_sdiff.mp h).1
      · exact hu_B (Finset.mem_sdiff.mp h).1
    have h1vm : vm ∉ T' ∪ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.disjoint_left.mp c.hVI_A hvmVI) (Finset.mem_sdiff.mp h).1
      · exact (Finset.disjoint_left.mp c.hVI_B hvmVI) (Finset.mem_sdiff.mp h).1
    have h1wj : wj ∉ T' ∪ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.disjoint_left.mp c.hWI_A hwj) (Finset.mem_sdiff.mp h).1
      · exact (Finset.disjoint_left.mp c.hWI_B hwj) (Finset.mem_sdiff.mp h).1
    have h1TS' : Disjoint T' S' := by
      apply Finset.disjoint_left.mpr
      intro z hzT' hzS'
      exact Finset.disjoint_left.mp c.hA_B (Finset.mem_sdiff.mp hzT').1 (Finset.mem_sdiff.mp hzS').1
    have h1u_vm : c.u ≠ vm := fun h => hu_VI (h ▸ hvmVI)
    have h1u_wj : c.u ≠ wj := fun h => hu_WI (h ▸ hwj)
    have h1vm_wj : vm ≠ wj := fun h => (Finset.disjoint_left.mp c.hVI_WI hvmVI) (h ▸ hwj)
    have hcard := card_three_union (a := c.u) (b := vm) (d := wj) (T := T') (S := S')
      h1u_vm h1u_wj h1vm_wj h1u h1vm h1wj h1TS'
    rw [hcard]
    exact add_three_eq hT'S' hk3
  have hE_f1 : e ∩ f1 = {vm} := by
    dsimp [e, f1, T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hiEf1 : (e ∩ f1).card = 1 := by rw [hE_f1]; simp
  have hf1_f : f1 ∩ f = {wj} := by
    dsimp [f1, f, T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif1f : (f1 ∩ f).card = 1 := by rw [hf1_f]; simp
  have hf_e1 : f ∩ e1 = {c.w1} := by
    dsimp [f, e1]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hife1 : (f ∩ e1).card = 1 := by rw [hf_e1]; simp
  have he1_e : e1 ∩ e = {vi} := by
    dsimp [e1, e]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie1e : (e1 ∩ e).card = 1 := by rw [he1_e]; simp
  have hdef : Disjoint e f := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [e, f] at hz hz'
    simp only [Finset.mem_insert] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hdf1e1 : Disjoint f1 e1 := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [f1, e1, T', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hf1blue : col f1 = false := by
    cases hcol : col f1 with
    | false => rfl
    | true =>
      exact False.elim (hNoT (hasCycle_of_four_cycle col true hk3 e f1 f e1
        hecard hf1card hfcard he1card c.hE hcol c.hF he1
        hiEf1 hif1f hife1 hie1e hdef hdf1e1))
  -- ===== h = {v1, vk1, r} ∪ T ∪ S is red =====
  have he'_f1 : e' ∩ f1 = {vm} := by
    dsimp [e', f1, T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie'f1 : (e' ∩ f1).card = 1 := by rw [he'_f1]; simp
  have hf1_f' : f1 ∩ f' = {wj} := by
    dsimp [f1, f', T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif1f' : (f1 ∩ f').card = 1 := by rw [hf1_f']; simp
  have hf'_h : f' ∩ h = {r} := by
    dsimp [f', h]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif'h : (f' ∩ h).card = 1 := by rw [hf'_h]; simp
  have hh_e' : h ∩ e' = {c.vk1} := by
    dsimp [h, e']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hih_e' : (h ∩ e').card = 1 := by rw [hh_e']; simp
  have hde'f' : Disjoint e' f' := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [e', f'] at hz hz'
    simp only [Finset.mem_insert] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hdf1h : Disjoint f1 h := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [f1, h, T', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hhcard : h.card = k := by
    have h1v1 : c.v1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hv1_A (hTmemA c.v1 h)
      · exact hv1_B (hSmemB c.v1 h)
    have h1vk1 : c.vk1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hvk1_A (hTmemA c.vk1 h)
      · exact hvk1_B (hSmemB c.vk1 h)
    have h1r : r ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.disjoint_left.mp c.hWI_A hrWI) (hTmemA r h)
      · exact (Finset.disjoint_left.mp c.hWI_B hrWI) (hSmemB r h)
    have h1v1r : c.v1 ≠ r := fun h => hv1_WI (h ▸ hrWI)
    have h1vk1r : c.vk1 ≠ r := fun h => hvk1_WI (h ▸ hrWI)
    have hcard := card_three_union (a := c.v1) (b := c.vk1) (d := r) (T := T) (S := S)
      c.hv1_vk1 h1v1r h1vk1r h1v1 h1vk1 h1r hTSdis
    rw [hcard]
    exact add_three_eq hTS hk3
  have hhtrue : col h = true := by
    cases hcol : col h with
    | true => rfl
    | false =>
      exact False.elim (hNoF (hasCycle_of_four_cycle col false hk3 e' f1 f' h
        he'card hf1card hf'card hhcard c.hE' hf1blue c.hF' hcol
        hie'f1 hif1f' hif'h hih_e' hde'f' hdf1h))
  -- ===== f2 = {u, w1, wk1, vi} ∪ T' ∪ S'' is blue =====
  have he_h : e ∩ h = {c.v1} := by
    dsimp [e, h]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hieh : (e ∩ h).card = 1 := by rw [he_h]; simp
  have hh_f : h ∩ f = {r} := by
    dsimp [h, f]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hihf : (h ∩ f).card = 1 := by rw [hh_f]; simp
  have hf_f2 : f ∩ f2 = {c.w1} := by
    dsimp [f, f2, T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hiff2 : (f ∩ f2).card = 1 := by rw [hf_f2]; simp
  have hf2_e : f2 ∩ e = {vi} := by
    dsimp [f2, e, T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif2e : (f2 ∩ e).card = 1 := by rw [hf2_e]; simp
  have hdhf2 : Disjoint h f2 := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [h, f2, T', S'', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hf2card : f2.card = k := by
    have h1u : c.u ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hu_A (Finset.mem_sdiff.mp h).1
      · exact hu_B (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
    have h1w1 : c.w1 ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hw1_A (Finset.mem_sdiff.mp h).1
      · exact hw1_B (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
    have h1wk1 : c.wk1 ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hwk1_A (Finset.mem_sdiff.mp h).1
      · exact hwk1_B (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
    have h1vi : vi ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.disjoint_left.mp c.hVI_A hvi) (Finset.mem_sdiff.mp h).1
      · exact (Finset.disjoint_left.mp c.hVI_B hvi) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
    have hT'S'' : Disjoint T' S'' := by
      apply Finset.disjoint_left.mpr
      intro z hzT' hzS''
      exact Finset.disjoint_left.mp c.hA_B (Finset.mem_sdiff.mp hzT').1
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzS'').1).1
    have h1uw1 : c.u ≠ c.w1 := c.hw1_u.symm
    have h1uwk1 : c.u ≠ c.wk1 := c.hwk1_u.symm
    have h1uvi : c.u ≠ vi := fun h => hu_VI (h ▸ hvi)
    have h1w1vi : c.w1 ≠ vi := fun h => hw1_VI (h ▸ hvi)
    have h1wk1vi : c.wk1 ≠ vi := fun h => hwk1_VI (h ▸ hvi)
    have hcard := card_four_union (a := c.u) (b := c.w1) (d := c.wk1) (e := vi)
      (T := T') (S := S'')
      h1uw1 h1uwk1 h1uvi c.hw1_wk1 h1w1vi h1wk1vi h1u h1w1 h1wk1 h1vi hT'S''
    rw [hcard]
    rw [hT'card, hS''card, hS'card]
    exact f2_arith hTS hTpos
  have hf2blue : col f2 = false := by
    cases hcol : col f2 with
    | false => rfl
    | true =>
      exact False.elim (hNoT (hasCycle_of_four_cycle col true hk3 e h f f2
        hecard hhcard hfcard hf2card c.hE hhtrue c.hF hcol
        hieh hihf hiff2 hif2e hdef hdhf2))
  -- ===== g1 is red =====
  have he'_g1 : e' ∩ g1 = {c.vk1} := by
    dsimp [e', g1]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_erase]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie'g1 : (e' ∩ g1).card = 1 := by rw [he'_g1]; simp
  have hg1_f' : g1 ∩ f' = {wj} := by
    dsimp [g1, f']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_erase]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hig1f' : (g1 ∩ f').card = 1 := by rw [hg1_f']; simp
  have hf'_f2 : f' ∩ f2 = {c.wk1} := by
    dsimp [f', f2, T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif'f2 : (f' ∩ f2).card = 1 := by rw [hf'_f2]; simp
  have hf2_e' : f2 ∩ e' = {vi} := by
    dsimp [f2, e', T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif2e' : (f2 ∩ e').card = 1 := by rw [hf2_e']; simp
  have hdg1f2 : Disjoint g1 f2 := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [g1, f2, T', S'', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_erase] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hg1card : g1.card = k := by
    have h1v1 : c.v1 ∉ T.erase t1 ∪ insert s1 S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hv1_A (hTmemA c.v1 (Finset.mem_erase.mp h).2)
      · rcases Finset.mem_insert.mp h with hs | hS
        · exact hv1_B (hs ▸ hs1B)
        · exact hv1_B (hSmemB c.v1 hS)
    have h1vk1 : c.vk1 ∉ T.erase t1 ∪ insert s1 S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hvk1_A (hTmemA c.vk1 (Finset.mem_erase.mp h).2)
      · rcases Finset.mem_insert.mp h with hs | hS
        · exact hvk1_B (hs ▸ hs1B)
        · exact hvk1_B (hSmemB c.vk1 hS)
    have h1wj : wj ∉ T.erase t1 ∪ insert s1 S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.disjoint_left.mp c.hWI_A hwj) (hTmemA wj (Finset.mem_erase.mp h).2)
      · rcases Finset.mem_insert.mp h with hs | hS
        · exact (Finset.disjoint_left.mp c.hWI_B hwj) (hs ▸ hs1B)
        · exact (Finset.disjoint_left.mp c.hWI_B hwj) (hSmemB wj hS)
    have hErS : Disjoint (T.erase t1) (insert s1 S) := by
      apply Finset.disjoint_left.mpr
      intro z hzT' hzIns
      have hzA : z ∈ c.A := hTmemA z (Finset.mem_erase.mp hzT').2
      rcases Finset.mem_insert.mp hzIns with hz | hzS
      · exact Finset.disjoint_left.mp c.hA_B hzA (hz ▸ hs1B)
      · exact Finset.disjoint_left.mp c.hA_B hzA (hSmemB z hzS)
    have h1v1wj : c.v1 ≠ wj := fun h => hv1_WI (h ▸ hwj)
    have h1vk1wj : c.vk1 ≠ wj := fun h => hvk1_WI (h ▸ hwj)
    have hcard := card_three_union (a := c.v1) (b := c.vk1) (d := wj)
      (T := T.erase t1) (S := insert s1 S)
      c.hv1_vk1 h1v1wj h1vk1wj h1v1 h1vk1 h1wj hErS
    rw [hcard, Finset.card_erase_of_mem ht1, Finset.card_insert_of_notMem hs1notS]
    exact g1_arith hTS hTpos
  have hg1true : col g1 = true := by
    cases hcol : col g1 with
    | true => rfl
    | false =>
      exact False.elim (hNoF (hasCycle_of_four_cycle col false hk3 e' g1 f' f2
        he'card hg1card hf'card hf2card c.hE' hcol c.hF' hf2blue
        hie'g1 hig1f' hif'f2 hif2e' hde'f' hdg1f2))
  exact hg1true

set_option maxHeartbeats 1000000 in
/-- Theorem 9 Claim 2 (Claim 1 with the roles of the two pairs exchanged). -/
lemma claim2 {N k : ℕ} (col : Finset (Fin N) → Bool) (c : Thm9Cfg N k col)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (T S : Finset (Fin N)) (hTA : T ⊆ c.A) (hSB : S ⊆ c.B)
    (hTS : T.card + S.card = k - 3)
    (t1 s1 : Fin N) (ht1 : t1 ∈ T) (hs1 : s1 ∈ c.B \ S)
    (wi vj : Fin N) (hwi : wi ∈ c.WI) (hvj : vj ∈ c.VI)
    (he1 : col ({c.v1, c.vk1, wi} ∪ T ∪ S) = true) :
    col ({c.w1, c.wk1, vj} ∪ (T.erase t1) ∪ insert s1 S) = true := by
  have hk1 : 1 ≤ k := le_trans (by decide : (1 : ℕ) ≤ 4) c.hk
  have hk3 : 3 ≤ k := le_trans (by decide : (3 : ℕ) ≤ 4) c.hk
  have hv1d := c.hv1_disj; simp only [Finset.mem_union, not_or] at hv1d
  have hvk1d := c.hvk1_disj; simp only [Finset.mem_union, not_or] at hvk1d
  have hw1d := c.hw1_disj; simp only [Finset.mem_union, not_or] at hw1d
  have hwk1d := c.hwk1_disj; simp only [Finset.mem_union, not_or] at hwk1d
  have hud := c.hu_disj; simp only [Finset.mem_union, not_or] at hud
  have hv1_VI : c.v1 ∉ c.VI := hv1d.1.1.1
  have hv1_WI : c.v1 ∉ c.WI := hv1d.1.1.2
  have hv1_A : c.v1 ∉ c.A := hv1d.1.2
  have hv1_B : c.v1 ∉ c.B := hv1d.2
  have hvk1_VI : c.vk1 ∉ c.VI := hvk1d.1.1.1
  have hvk1_WI : c.vk1 ∉ c.WI := hvk1d.1.1.2
  have hvk1_A : c.vk1 ∉ c.A := hvk1d.1.2
  have hvk1_B : c.vk1 ∉ c.B := hvk1d.2
  have hw1_VI : c.w1 ∉ c.VI := hw1d.1.1.1
  have hw1_WI : c.w1 ∉ c.WI := hw1d.1.1.2
  have hw1_A : c.w1 ∉ c.A := hw1d.1.2
  have hw1_B : c.w1 ∉ c.B := hw1d.2
  have hwk1_VI : c.wk1 ∉ c.VI := hwk1d.1.1.1
  have hwk1_WI : c.wk1 ∉ c.WI := hwk1d.1.1.2
  have hwk1_A : c.wk1 ∉ c.A := hwk1d.1.2
  have hwk1_B : c.wk1 ∉ c.B := hwk1d.2
  have hu_VI : c.u ∉ c.VI := hud.1.1.1
  have hu_WI : c.u ∉ c.WI := hud.1.1.2
  have hu_A : c.u ∉ c.A := hud.1.2
  have hu_B : c.u ∉ c.B := hud.2
  have hkWI : 1 < c.WI.card := by rw [c.hWI]; exact one_lt_sub_one hk3
  obtain ⟨wm, hwmWI, hwm_ne_wi⟩ := Finset.exists_mem_ne hkWI wi
  have hkVI : 1 < c.VI.card := by rw [c.hVI]; exact one_lt_sub_one hk3
  obtain ⟨r', hrVI, hr_ne_vj⟩ := Finset.exists_mem_ne hkVI vj
  have hTmemA : ∀ z, z ∈ T → z ∈ c.A := fun z hz => hTA hz
  have hSmemB : ∀ z, z ∈ S → z ∈ c.B := fun z hz => hSB hz
  have hs1B : s1 ∈ c.B := (Finset.mem_sdiff.mp hs1).1
  have hs1notS : s1 ∉ S := (Finset.mem_sdiff.mp hs1).2
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨t1, ht1⟩
  have hTSdis : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro z hzT hzS
    exact Finset.disjoint_left.mp c.hA_B (hTmemA z hzT) (hSmemB z hzS)
  let e := insert c.v1 c.VI
  let e' := insert c.vk1 c.VI
  let f := insert c.w1 c.WI
  let f' := insert c.wk1 c.WI
  let e1 := ({c.v1, c.vk1, wi} : Finset (Fin N)) ∪ T ∪ S
  let T' := c.A \ T
  let S' := c.B \ S
  let S'' := S' \ {s1}
  let f1 := ({c.u, wm, vj} : Finset (Fin N)) ∪ T' ∪ S'
  let h := ({c.w1, c.wk1, r'} : Finset (Fin N)) ∪ T ∪ S
  let f2 := ({c.u, c.v1, c.vk1, wi} : Finset (Fin N)) ∪ T' ∪ S''
  let g1 := ({c.w1, c.wk1, vj} : Finset (Fin N)) ∪ (T.erase t1) ∪ insert s1 S
  have hecard : e.card = k := by
    dsimp [e]
    rw [Finset.card_insert_of_notMem hv1_VI, c.hVI]
    exact sub_one_add_one hk1
  have he'card : e'.card = k := by
    dsimp [e']
    rw [Finset.card_insert_of_notMem hvk1_VI, c.hVI]
    exact sub_one_add_one hk1
  have hfcard : f.card = k := by
    dsimp [f]
    rw [Finset.card_insert_of_notMem hw1_WI, c.hWI]
    exact sub_one_add_one hk1
  have hf'card : f'.card = k := by
    dsimp [f']
    rw [Finset.card_insert_of_notMem hwk1_WI, c.hWI]
    exact sub_one_add_one hk1
  have hT'card : T'.card = k - 3 - T.card := by
    dsimp [T']; rw [Finset.card_sdiff_of_subset hTA, c.hA]
  have hS'card : S'.card = k - 3 - S.card := by
    dsimp [S']; rw [Finset.card_sdiff_of_subset hSB, c.hB]
  have hT'S' : T'.card + S'.card = k - 3 := by
    rw [hT'card, hS'card]; exact sdiff_sum_eq hTS
  have hs1S' : s1 ∈ S' := hs1
  have hS''card : S''.card = S'.card - 1 := by
    dsimp [S'']; rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs1S')]
    simp
  have he1card : e1.card = k := by
    have h1v1 : c.v1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hv1_A (hTmemA c.v1 hh)
      · exact hv1_B (hSmemB c.v1 hh)
    have h1vk1 : c.vk1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hvk1_A (hTmemA c.vk1 hh)
      · exact hvk1_B (hSmemB c.vk1 hh)
    have h1wi : wi ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hWI_A hwi) (hTmemA wi hh)
      · exact (Finset.disjoint_left.mp c.hWI_B hwi) (hSmemB wi hh)
    have h1v1wi : c.v1 ≠ wi := fun hh => hv1_WI (hh ▸ hwi)
    have h1vk1wi : c.vk1 ≠ wi := fun hh => hvk1_WI (hh ▸ hwi)
    have hcard := card_three_union (a := c.v1) (b := c.vk1) (d := wi) (T := T) (S := S)
      c.hv1_vk1 h1v1wi h1vk1wi h1v1 h1vk1 h1wi hTSdis
    rw [hcard]
    exact add_three_eq hTS hk3
  have hf1card : f1.card = k := by
    have h1u : c.u ∉ T' ∪ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hu_A (Finset.mem_sdiff.mp hh).1
      · exact hu_B (Finset.mem_sdiff.mp hh).1
    have h1wm : wm ∉ T' ∪ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hWI_A hwmWI) (Finset.mem_sdiff.mp hh).1
      · exact (Finset.disjoint_left.mp c.hWI_B hwmWI) (Finset.mem_sdiff.mp hh).1
    have h1vj : vj ∉ T' ∪ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hVI_A hvj) (Finset.mem_sdiff.mp hh).1
      · exact (Finset.disjoint_left.mp c.hVI_B hvj) (Finset.mem_sdiff.mp hh).1
    have h1TS' : Disjoint T' S' := by
      apply Finset.disjoint_left.mpr
      intro z hzT' hzS'
      exact Finset.disjoint_left.mp c.hA_B (Finset.mem_sdiff.mp hzT').1 (Finset.mem_sdiff.mp hzS').1
    have h1u_wm : c.u ≠ wm := fun hh => hu_WI (hh ▸ hwmWI)
    have h1u_vj : c.u ≠ vj := fun hh => hu_VI (hh ▸ hvj)
    have h1wm_vj : wm ≠ vj := fun hh => (Finset.disjoint_left.mp c.hVI_WI hvj) (hh ▸ hwmWI)
    have hcard := card_three_union (a := c.u) (b := wm) (d := vj) (T := T') (S := S')
      h1u_wm h1u_vj h1wm_vj h1u h1wm h1vj h1TS'
    rw [hcard]
    exact add_three_eq hT'S' hk3
  have hff1 : f ∩ f1 = {wm} := by
    dsimp [f, f1, T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hiff1 : (f ∩ f1).card = 1 := by rw [hff1]; simp
  have hf1e : f1 ∩ e = {vj} := by
    dsimp [f1, e, T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif1e : (f1 ∩ e).card = 1 := by rw [hf1e]; simp
  have hee1 : e ∩ e1 = {c.v1} := by
    dsimp [e, e1]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hiee1 : (e ∩ e1).card = 1 := by rw [hee1]; simp
  have he1f : e1 ∩ f = {wi} := by
    dsimp [e1, f]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie1f : (e1 ∩ f).card = 1 := by rw [he1f]; simp
  have hdfe : Disjoint f e := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [f, e] at hz hz'
    simp only [Finset.mem_insert] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hdf1e1 : Disjoint f1 e1 := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [f1, e1, T', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hf1blue : col f1 = false := by
    cases hcol : col f1 with
    | false => rfl
    | true =>
      exact False.elim (hNoT (hasCycle_of_four_cycle col true hk3 f f1 e e1
        hfcard hf1card hecard he1card c.hF hcol c.hE he1
        hiff1 hif1e hiee1 hie1f hdfe hdf1e1))
  have hf'f1 : f' ∩ f1 = {wm} := by
    dsimp [f', f1, T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif'f1 : (f' ∩ f1).card = 1 := by rw [hf'f1]; simp
  have hf1e' : f1 ∩ e' = {vj} := by
    dsimp [f1, e', T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif1e' : (f1 ∩ e').card = 1 := by rw [hf1e']; simp
  have he'h : e' ∩ h = {r'} := by
    dsimp [e', h]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie'h : (e' ∩ h).card = 1 := by rw [he'h]; simp
  have hhf' : h ∩ f' = {c.wk1} := by
    dsimp [h, f']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hihf' : (h ∩ f').card = 1 := by rw [hhf']; simp
  have hdf'e' : Disjoint f' e' := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [f', e'] at hz hz'
    simp only [Finset.mem_insert] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hdf1h : Disjoint f1 h := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [f1, h, T', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hhcard : h.card = k := by
    have h1w1 : c.w1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hw1_A (hTmemA c.w1 hh)
      · exact hw1_B (hSmemB c.w1 hh)
    have h1wk1 : c.wk1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hwk1_A (hTmemA c.wk1 hh)
      · exact hwk1_B (hSmemB c.wk1 hh)
    have h1r : r' ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hVI_A hrVI) (hTmemA r' hh)
      · exact (Finset.disjoint_left.mp c.hVI_B hrVI) (hSmemB r' hh)
    have h1w1r : c.w1 ≠ r' := fun hh => hw1_VI (hh ▸ hrVI)
    have h1wk1r : c.wk1 ≠ r' := fun hh => hwk1_VI (hh ▸ hrVI)
    have hcard := card_three_union (a := c.w1) (b := c.wk1) (d := r') (T := T) (S := S)
      c.hw1_wk1 h1w1r h1wk1r h1w1 h1wk1 h1r hTSdis
    rw [hcard]
    exact add_three_eq hTS hk3
  have hhtrue : col h = true := by
    cases hcol : col h with
    | true => rfl
    | false =>
      exact False.elim (hNoF (hasCycle_of_four_cycle col false hk3 f' f1 e' h
        hf'card hf1card he'card hhcard c.hF' hf1blue c.hE' hcol
        hif'f1 hif1e' hie'h hihf' hdf'e' hdf1h))
  have hfh : f ∩ h = {c.w1} := by
    dsimp [f, h]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hifh : (f ∩ h).card = 1 := by rw [hfh]; simp
  have hhe : h ∩ e = {r'} := by
    dsimp [h, e]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hihe : (h ∩ e).card = 1 := by rw [hhe]; simp
  have hef2 : e ∩ f2 = {c.v1} := by
    dsimp [e, f2, T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hief2 : (e ∩ f2).card = 1 := by rw [hef2]; simp
  have hf2f : f2 ∩ f = {wi} := by
    dsimp [f2, f, T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif2f : (f2 ∩ f).card = 1 := by rw [hf2f]; simp
  have hdhf2 : Disjoint h f2 := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [h, f2, T', S'', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hf2card : f2.card = k := by
    have h1u : c.u ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hu_A (Finset.mem_sdiff.mp hh).1
      · exact hu_B (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).1
    have h1v1 : c.v1 ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hv1_A (Finset.mem_sdiff.mp hh).1
      · exact hv1_B (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).1
    have h1vk1 : c.vk1 ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hvk1_A (Finset.mem_sdiff.mp hh).1
      · exact hvk1_B (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).1
    have h1wi : wi ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hWI_A hwi) (Finset.mem_sdiff.mp hh).1
      · exact (Finset.disjoint_left.mp c.hWI_B hwi) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).1
    have hT'S'' : Disjoint T' S'' := by
      apply Finset.disjoint_left.mpr
      intro z hzT' hzS''
      exact Finset.disjoint_left.mp c.hA_B (Finset.mem_sdiff.mp hzT').1
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzS'').1).1
    have h1uv1 : c.u ≠ c.v1 := c.hv1_u.symm
    have h1uvk1 : c.u ≠ c.vk1 := c.hvk1_u.symm
    have h1uwi : c.u ≠ wi := fun hh => hu_WI (hh ▸ hwi)
    have h1v1wi : c.v1 ≠ wi := fun hh => hv1_WI (hh ▸ hwi)
    have h1vk1wi : c.vk1 ≠ wi := fun hh => hvk1_WI (hh ▸ hwi)
    have hcard := card_four_union (a := c.u) (b := c.v1) (d := c.vk1) (e := wi)
      (T := T') (S := S'')
      h1uv1 h1uvk1 h1uwi c.hv1_vk1 h1v1wi h1vk1wi h1u h1v1 h1vk1 h1wi hT'S''
    rw [hcard]
    rw [hT'card, hS''card, hS'card]
    exact f2_arith hTS hTpos
  have hf2blue : col f2 = false := by
    cases hcol : col f2 with
    | false => rfl
    | true =>
      exact False.elim (hNoT (hasCycle_of_four_cycle col true hk3 f h e f2
        hfcard hhcard hecard hf2card c.hF hhtrue c.hE hcol
        hifh hihe hief2 hif2f hdfe hdhf2))
  have hf'g1 : f' ∩ g1 = {c.wk1} := by
    dsimp [f', g1]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_erase]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif'g1 : (f' ∩ g1).card = 1 := by rw [hf'g1]; simp
  have hg1e' : g1 ∩ e' = {vj} := by
    dsimp [g1, e']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_erase]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hig1e' : (g1 ∩ e').card = 1 := by rw [hg1e']; simp
  have he'f2 : e' ∩ f2 = {c.vk1} := by
    dsimp [e', f2, T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie'f2 : (e' ∩ f2).card = 1 := by rw [he'f2]; simp
  have hf2f' : f2 ∩ f' = {wi} := by
    dsimp [f2, f', T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif2f' : (f2 ∩ f').card = 1 := by rw [hf2f']; simp
  have hdg1f2 : Disjoint g1 f2 := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [g1, f2, T', S'', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_erase] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hg1card : g1.card = k := by
    have h1w1 : c.w1 ∉ T.erase t1 ∪ insert s1 S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hw1_A (hTmemA c.w1 (Finset.mem_erase.mp hh).2)
      · rcases Finset.mem_insert.mp hh with hs | hS
        · exact hw1_B (hs ▸ hs1B)
        · exact hw1_B (hSmemB c.w1 hS)
    have h1wk1 : c.wk1 ∉ T.erase t1 ∪ insert s1 S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hwk1_A (hTmemA c.wk1 (Finset.mem_erase.mp hh).2)
      · rcases Finset.mem_insert.mp hh with hs | hS
        · exact hwk1_B (hs ▸ hs1B)
        · exact hwk1_B (hSmemB c.wk1 hS)
    have h1vj : vj ∉ T.erase t1 ∪ insert s1 S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hVI_A hvj) (hTmemA vj (Finset.mem_erase.mp hh).2)
      · rcases Finset.mem_insert.mp hh with hs | hS
        · exact (Finset.disjoint_left.mp c.hVI_B hvj) (hs ▸ hs1B)
        · exact (Finset.disjoint_left.mp c.hVI_B hvj) (hSmemB vj hS)
    have hErS : Disjoint (T.erase t1) (insert s1 S) := by
      apply Finset.disjoint_left.mpr
      intro z hzT' hzIns
      have hzA : z ∈ c.A := hTmemA z (Finset.mem_erase.mp hzT').2
      rcases Finset.mem_insert.mp hzIns with hz | hzS
      · exact Finset.disjoint_left.mp c.hA_B hzA (hz ▸ hs1B)
      · exact Finset.disjoint_left.mp c.hA_B hzA (hSmemB z hzS)
    have h1w1vj : c.w1 ≠ vj := fun hh => hw1_VI (hh ▸ hvj)
    have h1wk1vj : c.wk1 ≠ vj := fun hh => hwk1_VI (hh ▸ hvj)
    have hcard := card_three_union (a := c.w1) (b := c.wk1) (d := vj)
      (T := T.erase t1) (S := insert s1 S)
      c.hw1_wk1 h1w1vj h1wk1vj h1w1 h1wk1 h1vj hErS
    rw [hcard, Finset.card_erase_of_mem ht1, Finset.card_insert_of_notMem hs1notS]
    exact g1_arith hTS hTpos
  have hg1true : col g1 = true := by
    cases hcol : col g1 with
    | true => rfl
    | false =>
      exact False.elim (hNoF (hasCycle_of_four_cycle col false hk3 f' g1 e' f2
        hf'card hg1card he'card hf2card c.hF' hcol c.hE' hf2blue
        hif'g1 hig1e' hie'f2 hif2f' hdf'e' hdg1f2))
  exact hg1true

set_option maxHeartbeats 1000000 in
/-- Theorem 9 Claim 3. -/
lemma claim3 {N k : ℕ} (col : Finset (Fin N) → Bool) (c : Thm9Cfg N k col)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (T S : Finset (Fin N)) (hTA : T ⊆ c.A) (hSB : S ⊆ c.B)
    (hTS : T.card + S.card = k - 3)
    (t1 s1 : Fin N) (ht1 : t1 ∈ T) (hs1 : s1 ∈ c.B \ S)
    (v2 w2 vi : Fin N) (hv2 : v2 ∈ c.VI) (hw2 : w2 ∈ c.WI)
    (hvi : vi ∈ c.VI) (hvi_ne_v2 : vi ≠ v2)
    (he1 : col ({v2, w2, c.u} ∪ T ∪ S) = true) :
    col ({c.w1, c.wk1, vi} ∪ (T.erase t1) ∪ insert s1 S) = true := by
  have hk1 : 1 ≤ k := le_trans (by decide : (1 : ℕ) ≤ 4) c.hk
  have hk3 : 3 ≤ k := le_trans (by decide : (3 : ℕ) ≤ 4) c.hk
  have hv1d := c.hv1_disj; simp only [Finset.mem_union, not_or] at hv1d
  have hvk1d := c.hvk1_disj; simp only [Finset.mem_union, not_or] at hvk1d
  have hw1d := c.hw1_disj; simp only [Finset.mem_union, not_or] at hw1d
  have hwk1d := c.hwk1_disj; simp only [Finset.mem_union, not_or] at hwk1d
  have hud := c.hu_disj; simp only [Finset.mem_union, not_or] at hud
  have hv1_VI : c.v1 ∉ c.VI := hv1d.1.1.1
  have hv1_WI : c.v1 ∉ c.WI := hv1d.1.1.2
  have hv1_A : c.v1 ∉ c.A := hv1d.1.2
  have hv1_B : c.v1 ∉ c.B := hv1d.2
  have hvk1_VI : c.vk1 ∉ c.VI := hvk1d.1.1.1
  have hvk1_WI : c.vk1 ∉ c.WI := hvk1d.1.1.2
  have hvk1_A : c.vk1 ∉ c.A := hvk1d.1.2
  have hvk1_B : c.vk1 ∉ c.B := hvk1d.2
  have hw1_VI : c.w1 ∉ c.VI := hw1d.1.1.1
  have hw1_WI : c.w1 ∉ c.WI := hw1d.1.1.2
  have hw1_A : c.w1 ∉ c.A := hw1d.1.2
  have hw1_B : c.w1 ∉ c.B := hw1d.2
  have hwk1_VI : c.wk1 ∉ c.VI := hwk1d.1.1.1
  have hwk1_WI : c.wk1 ∉ c.WI := hwk1d.1.1.2
  have hwk1_A : c.wk1 ∉ c.A := hwk1d.1.2
  have hwk1_B : c.wk1 ∉ c.B := hwk1d.2
  have hu_VI : c.u ∉ c.VI := hud.1.1.1
  have hu_WI : c.u ∉ c.WI := hud.1.1.2
  have hu_A : c.u ∉ c.A := hud.1.2
  have hu_B : c.u ∉ c.B := hud.2
  have hkWI : 1 < c.WI.card := by rw [c.hWI]; exact one_lt_sub_one hk3
  obtain ⟨wj, hwj, hwj_ne_w2⟩ := Finset.exists_mem_ne hkWI w2
  have hTmemA : ∀ z, z ∈ T → z ∈ c.A := fun z hz => hTA hz
  have hSmemB : ∀ z, z ∈ S → z ∈ c.B := fun z hz => hSB hz
  have hs1B : s1 ∈ c.B := (Finset.mem_sdiff.mp hs1).1
  have hs1notS : s1 ∉ S := (Finset.mem_sdiff.mp hs1).2
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨t1, ht1⟩
  have hTSdis : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro z hzT hzS
    exact Finset.disjoint_left.mp c.hA_B (hTmemA z hzT) (hSmemB z hzS)
  let e := insert c.v1 c.VI
  let e' := insert c.vk1 c.VI
  let f := insert c.w1 c.WI
  let f' := insert c.wk1 c.WI
  let e1 := ({v2, w2, c.u} : Finset (Fin N)) ∪ T ∪ S
  let T' := c.A \ T
  let S' := c.B \ S
  let S'' := S' \ {s1}
  let f1 := ({c.v1, c.vk1, wj} : Finset (Fin N)) ∪ T' ∪ S'
  let h := ({c.w1, c.wk1, vi} : Finset (Fin N)) ∪ T ∪ S
  let f2 := ({c.v1, c.vk1, wj, c.u} : Finset (Fin N)) ∪ T' ∪ S''
  let g1 := ({c.w1, c.wk1, vi} : Finset (Fin N)) ∪ (T.erase t1) ∪ insert s1 S
  have hecard : e.card = k := by
    dsimp [e]
    rw [Finset.card_insert_of_notMem hv1_VI, c.hVI]
    exact sub_one_add_one hk1
  have he'card : e'.card = k := by
    dsimp [e']
    rw [Finset.card_insert_of_notMem hvk1_VI, c.hVI]
    exact sub_one_add_one hk1
  have hfcard : f.card = k := by
    dsimp [f]
    rw [Finset.card_insert_of_notMem hw1_WI, c.hWI]
    exact sub_one_add_one hk1
  have hf'card : f'.card = k := by
    dsimp [f']
    rw [Finset.card_insert_of_notMem hwk1_WI, c.hWI]
    exact sub_one_add_one hk1
  have hT'card : T'.card = k - 3 - T.card := by
    dsimp [T']; rw [Finset.card_sdiff_of_subset hTA, c.hA]
  have hS'card : S'.card = k - 3 - S.card := by
    dsimp [S']; rw [Finset.card_sdiff_of_subset hSB, c.hB]
  have hT'S' : T'.card + S'.card = k - 3 := by
    rw [hT'card, hS'card]; exact sdiff_sum_eq hTS
  have hs1S' : s1 ∈ S' := hs1
  have hS''card : S''.card = S'.card - 1 := by
    dsimp [S'']; rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs1S')]
    simp
  have he1card : e1.card = k := by
    have h1v2 : v2 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hVI_A hv2) (hTmemA v2 hh)
      · exact (Finset.disjoint_left.mp c.hVI_B hv2) (hSmemB v2 hh)
    have h1w2 : w2 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hWI_A hw2) (hTmemA w2 hh)
      · exact (Finset.disjoint_left.mp c.hWI_B hw2) (hSmemB w2 hh)
    have h1u : c.u ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hu_A (hTmemA c.u hh)
      · exact hu_B (hSmemB c.u hh)
    have h1v2w2 : v2 ≠ w2 := fun hh => (Finset.disjoint_left.mp c.hVI_WI hv2) (hh ▸ hw2)
    have h1v2u : v2 ≠ c.u := fun hh => hu_VI (hh.symm ▸ hv2)
    have h1w2u : w2 ≠ c.u := fun hh => hu_WI (hh.symm ▸ hw2)
    have hcard := card_three_union (a := v2) (b := w2) (d := c.u) (T := T) (S := S)
      h1v2w2 h1v2u h1w2u h1v2 h1w2 h1u hTSdis
    rw [hcard]
    exact add_three_eq hTS hk3
  have hf1card : f1.card = k := by
    have h1v1 : c.v1 ∉ T' ∪ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hv1_A (Finset.mem_sdiff.mp hh).1
      · exact hv1_B (Finset.mem_sdiff.mp hh).1
    have h1vk1 : c.vk1 ∉ T' ∪ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hvk1_A (Finset.mem_sdiff.mp hh).1
      · exact hvk1_B (Finset.mem_sdiff.mp hh).1
    have h1wj : wj ∉ T' ∪ S' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hWI_A hwj) (Finset.mem_sdiff.mp hh).1
      · exact (Finset.disjoint_left.mp c.hWI_B hwj) (Finset.mem_sdiff.mp hh).1
    have h1TS' : Disjoint T' S' := by
      apply Finset.disjoint_left.mpr
      intro z hzT' hzS'
      exact Finset.disjoint_left.mp c.hA_B (Finset.mem_sdiff.mp hzT').1 (Finset.mem_sdiff.mp hzS').1
    have h1v1wj : c.v1 ≠ wj := fun hh => hv1_WI (hh ▸ hwj)
    have h1vk1wj : c.vk1 ≠ wj := fun hh => hvk1_WI (hh ▸ hwj)
    have hcard := card_three_union (a := c.v1) (b := c.vk1) (d := wj) (T := T') (S := S')
      c.hv1_vk1 h1v1wj h1vk1wj h1v1 h1vk1 h1wj h1TS'
    rw [hcard]
    exact add_three_eq hT'S' hk3
  have hhcard : h.card = k := by
    have h1w1 : c.w1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hw1_A (hTmemA c.w1 hh)
      · exact hw1_B (hSmemB c.w1 hh)
    have h1wk1 : c.wk1 ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hwk1_A (hTmemA c.wk1 hh)
      · exact hwk1_B (hSmemB c.wk1 hh)
    have h1vi : vi ∉ T ∪ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hVI_A hvi) (hTmemA vi hh)
      · exact (Finset.disjoint_left.mp c.hVI_B hvi) (hSmemB vi hh)
    have h1w1vi : c.w1 ≠ vi := fun hh => hw1_VI (hh ▸ hvi)
    have h1wk1vi : c.wk1 ≠ vi := fun hh => hwk1_VI (hh ▸ hvi)
    have hcard := card_three_union (a := c.w1) (b := c.wk1) (d := vi) (T := T) (S := S)
      c.hw1_wk1 h1w1vi h1wk1vi h1w1 h1wk1 h1vi hTSdis
    rw [hcard]
    exact add_three_eq hTS hk3
  -- ===== f1 is blue =====
  have he_f1 : e ∩ f1 = {c.v1} := by
    dsimp [e, f1, T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie_f1 : (e ∩ f1).card = 1 := by rw [he_f1]; simp
  have hf1_f : f1 ∩ f = {wj} := by
    dsimp [f1, f, T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif1_f : (f1 ∩ f).card = 1 := by rw [hf1_f]; simp
  have hf_e1 : f ∩ e1 = {w2} := by
    dsimp [f, e1]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif_e1 : (f ∩ e1).card = 1 := by rw [hf_e1]; simp
  have he1_e : e1 ∩ e = {v2} := by
    dsimp [e1, e]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie1_e : (e1 ∩ e).card = 1 := by rw [he1_e]; simp
  have hdef : Disjoint e f := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [e, f] at hz hz'
    simp only [Finset.mem_insert] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hdf1e1 : Disjoint f1 e1 := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [f1, e1, T', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hf1blue : col f1 = false := by
    cases hcol : col f1 with
    | false => rfl
    | true =>
      exact False.elim (hNoT (hasCycle_of_four_cycle col true hk3 e f1 f e1
        hecard hf1card hfcard he1card c.hE hcol c.hF he1
        hie_f1 hif1_f hif_e1 hie1_e hdef hdf1e1))
  -- ===== h is red =====
  have he'_f1 : e' ∩ f1 = {c.vk1} := by
    dsimp [e', f1, T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie'f1 : (e' ∩ f1).card = 1 := by rw [he'_f1]; simp
  have hf1_f' : f1 ∩ f' = {wj} := by
    dsimp [f1, f', T', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif1_f' : (f1 ∩ f').card = 1 := by rw [hf1_f']; simp
  have hf'_h : f' ∩ h = {c.wk1} := by
    dsimp [f', h]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif'_h : (f' ∩ h).card = 1 := by rw [hf'_h]; simp
  have hh_e' : h ∩ e' = {vi} := by
    dsimp [h, e']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hih_e' : (h ∩ e').card = 1 := by rw [hh_e']; simp
  have hde'f' : Disjoint e' f' := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [e', f'] at hz hz'
    simp only [Finset.mem_insert] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hdf1h : Disjoint f1 h := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [f1, h, T', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hhtrue : col h = true := by
    cases hcol : col h with
    | true => rfl
    | false =>
      exact False.elim (hNoF (hasCycle_of_four_cycle col false hk3 e' f1 f' h
        he'card hf1card hf'card hhcard c.hE' hf1blue c.hF' hcol
        hie'f1 hif1_f' hif'_h hih_e' hde'f' hdf1h))
  -- ===== f2 is blue =====
  have he'_f2 : e' ∩ f2 = {c.vk1} := by
    dsimp [e', f2, T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie'f2 : (e' ∩ f2).card = 1 := by rw [he'_f2]; simp
  have hf2_f' : f2 ∩ f' = {wj} := by
    dsimp [f2, f', T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif2_f' : (f2 ∩ f').card = 1 := by rw [hf2_f']; simp
  have hdhf2 : Disjoint h f2 := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [h, f2, T', S'', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hf2card : f2.card = k := by
    have h1v1 : c.v1 ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hv1_A (Finset.mem_sdiff.mp hh).1
      · exact hv1_B (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).1
    have h1vk1 : c.vk1 ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hvk1_A (Finset.mem_sdiff.mp hh).1
      · exact hvk1_B (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).1
    have h1wj : wj ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hWI_A hwj) (Finset.mem_sdiff.mp hh).1
      · exact (Finset.disjoint_left.mp c.hWI_B hwj) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).1
    have h1u : c.u ∉ T' ∪ S'' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hu_A (Finset.mem_sdiff.mp hh).1
      · exact hu_B (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hh).1).1
    have hT'S'' : Disjoint T' S'' := by
      apply Finset.disjoint_left.mpr
      intro z hzT' hzS''
      exact Finset.disjoint_left.mp c.hA_B (Finset.mem_sdiff.mp hzT').1
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzS'').1).1
    have h1v1vk1 : c.v1 ≠ c.vk1 := c.hv1_vk1
    have h1v1wj : c.v1 ≠ wj := fun hh => hv1_WI (hh ▸ hwj)
    have h1v1u : c.v1 ≠ c.u := c.hv1_u
    have h1vk1wj : c.vk1 ≠ wj := fun hh => hvk1_WI (hh ▸ hwj)
    have h1vk1u : c.vk1 ≠ c.u := c.hvk1_u
    have h1wju : wj ≠ c.u := fun hh => hu_WI (hh.symm ▸ hwj)
    have hcard := card_four_union (a := c.v1) (b := c.vk1) (d := wj) (e := c.u)
      (T := T') (S := S'')
      h1v1vk1 h1v1wj h1v1u h1vk1wj h1vk1u h1wju h1v1 h1vk1 h1wj h1u hT'S''
    rw [hcard]
    rw [hT'card, hS''card, hS'card]
    exact f2_arith hTS hTpos
  have he_h : e ∩ h = {vi} := by
    dsimp [e, h]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hieh : (e ∩ h).card = 1 := by rw [he_h]; simp
  have hh_f : h ∩ f = {c.w1} := by
    dsimp [h, f]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hihf : (h ∩ f).card = 1 := by rw [hh_f]; simp
  have hf_f2 : f ∩ f2 = {wj} := by
    dsimp [f, f2, T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hiff2 : (f ∩ f2).card = 1 := by rw [hf_f2]; simp
  have hf2_e : f2 ∩ e = {c.v1} := by
    dsimp [f2, e, T', S'', S']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hif2e : (f2 ∩ e).card = 1 := by rw [hf2_e]; simp
  have hf2blue : col f2 = false := by
    cases hcol : col f2 with
    | false => rfl
    | true =>
      exact False.elim (hNoT (hasCycle_of_four_cycle col true hk3 e h f f2
        hecard hhcard hfcard hf2card c.hE hhtrue c.hF hcol
        hieh hihf hiff2 hif2e hdef hdhf2))
  -- ===== g1 is red =====
  have he'_g1 : e' ∩ g1 = {vi} := by
    dsimp [e', g1]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_erase]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hie'g1 : (e' ∩ g1).card = 1 := by rw [he'_g1]; simp
  have hg1_f' : g1 ∩ f' = {c.wk1} := by
    dsimp [g1, f']
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_erase]
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hig1_f' : (g1 ∩ f').card = 1 := by rw [hg1_f']; simp
  have hdg1f2 : Disjoint g1 f2 := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [g1, f2, T', S'', S'] at hz hz'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_erase] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  have hg1card : g1.card = k := by
    have h1w1 : c.w1 ∉ T.erase t1 ∪ insert s1 S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hw1_A (hTmemA c.w1 (Finset.mem_erase.mp hh).2)
      · rcases Finset.mem_insert.mp hh with hs | hS
        · exact hw1_B (hs ▸ hs1B)
        · exact hw1_B (hSmemB c.w1 hS)
    have h1wk1 : c.wk1 ∉ T.erase t1 ∪ insert s1 S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact hwk1_A (hTmemA c.wk1 (Finset.mem_erase.mp hh).2)
      · rcases Finset.mem_insert.mp hh with hs | hS
        · exact hwk1_B (hs ▸ hs1B)
        · exact hwk1_B (hSmemB c.wk1 hS)
    have h1vi : vi ∉ T.erase t1 ∪ insert s1 S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hh | hh
      · exact (Finset.disjoint_left.mp c.hVI_A hvi) (hTmemA vi (Finset.mem_erase.mp hh).2)
      · rcases Finset.mem_insert.mp hh with hs | hS
        · exact (Finset.disjoint_left.mp c.hVI_B hvi) (hs ▸ hs1B)
        · exact (Finset.disjoint_left.mp c.hVI_B hvi) (hSmemB vi hS)
    have hErS : Disjoint (T.erase t1) (insert s1 S) := by
      apply Finset.disjoint_left.mpr
      intro z hzT' hzIns
      have hzA : z ∈ c.A := hTmemA z (Finset.mem_erase.mp hzT').2
      rcases Finset.mem_insert.mp hzIns with hz | hzS
      · exact Finset.disjoint_left.mp c.hA_B hzA (hz ▸ hs1B)
      · exact Finset.disjoint_left.mp c.hA_B hzA (hSmemB z hzS)
    have h1w1vi : c.w1 ≠ vi := fun hh => hw1_VI (hh ▸ hvi)
    have h1wk1vi : c.wk1 ≠ vi := fun hh => hwk1_VI (hh ▸ hvi)
    have hcard := card_three_union (a := c.w1) (b := c.wk1) (d := vi)
      (T := T.erase t1) (S := insert s1 S)
      c.hw1_wk1 h1w1vi h1wk1vi h1w1 h1wk1 h1vi hErS
    rw [hcard, Finset.card_erase_of_mem ht1, Finset.card_insert_of_notMem hs1notS]
    exact g1_arith hTS hTpos
  have hg1true : col g1 = true := by
    cases hcol : col g1 with
    | true => rfl
    | false =>
      exact False.elim (hNoF (hasCycle_of_four_cycle col false hk3 e' g1 f' f2
        he'card hg1card hf'card hf2card c.hE' hcol c.hF' hf2blue
        hie'g1 hig1_f' (by rw [Finset.inter_comm]; exact hif2_f')
        (by rw [Finset.inter_comm]; exact hie'f2) hde'f' hdg1f2))
  exact hg1true

private lemma card_sdiff_singleton_of_inter {α : Type*} [DecidableEq α]
    {s t : Finset α} {k : ℕ} (hk1 : 1 ≤ k) (hs : s.card = k)
    (hi : (s ∩ t).card = k - 1) :
    (s \ t).card = 1 := by
  have h := Finset.card_sdiff_add_card_inter s t
  rw [hs, hi] at h
  omega

private lemma eq_insert_inter {α : Type*} [DecidableEq α] {s t : Finset α} {a : α}
    (h : s \ t = {a}) : s = insert a (s ∩ t) := by
  calc
    s = s \ t ∪ s ∩ t := (Finset.sdiff_union_inter s t).symm
    _ = {a} ∪ s ∩ t := by rw [h]
    _ = insert a (s ∩ t) := by rw [Finset.insert_eq]

private lemma key_pair {α : Type*} [DecidableEq α] (col : Finset α → Bool) {k : ℕ}
    (hk1 : 1 ≤ k) (C D : Finset α)
    (hC : C.card = k) (hD : D.card = k) (hne : col C ≠ col D)
    (hi : (C ∩ D).card = k - 1) :
    ∃ v1 vk1 : α,
      v1 ≠ vk1 ∧
      col (insert v1 (C ∩ D)) = true ∧
      col (insert vk1 (C ∩ D)) = false ∧
      (insert v1 (C ∩ D) = C ∧ insert vk1 (C ∩ D) = D ∨
        insert v1 (C ∩ D) = D ∧ insert vk1 (C ∩ D) = C) ∧
      v1 ∉ C ∩ D ∧ vk1 ∉ C ∩ D := by
  have hCs : (C \ D).card = 1 := card_sdiff_singleton_of_inter hk1 hC hi
  have hDs : (D \ C).card = 1 := by
    have hi' : (D ∩ C).card = k - 1 := by rw [Finset.inter_comm]; exact hi
    exact card_sdiff_singleton_of_inter hk1 hD hi'
  obtain ⟨vc, hvc⟩ := Finset.card_eq_one.mp hCs
  obtain ⟨vd, hvd⟩ := Finset.card_eq_one.mp hDs
  have hvc_mem : vc ∈ C \ D := by rw [hvc]; simp
  have hvd_mem : vd ∈ D \ C := by rw [hvd]; simp
  have hvc_notD : vc ∉ D := (Finset.mem_sdiff.mp hvc_mem).2
  have hvdD : vd ∈ D := (Finset.mem_sdiff.mp hvd_mem).1
  have hvd_notC : vd ∉ C := (Finset.mem_sdiff.mp hvd_mem).2
  have hvc_vd : vc ≠ vd := fun h => hvc_notD (h ▸ hvdD)
  have hvc_VI : vc ∉ C ∩ D := fun h => hvc_notD (Finset.mem_inter.mp h).2
  have hvd_VI : vd ∉ C ∩ D := fun h => hvd_notC (Finset.mem_inter.mp h).1
  have hCeq : insert vc (C ∩ D) = C := (eq_insert_inter hvc).symm
  have hDeq : insert vd (C ∩ D) = D := by
    have h := eq_insert_inter hvd
    rw [Finset.inter_comm D C] at h
    exact h.symm
  by_cases hCcol : col C = true
  · have hDcol : col D = false := by
      cases h : col D <;> simp_all
    refine ⟨vc, vd, hvc_vd, ?_, ?_, Or.inl ⟨hCeq, hDeq⟩, hvc_VI, hvd_VI⟩
    · rw [hCeq]; exact hCcol
    · rw [hDeq]; exact hDcol
  · have hCcol' : col C = false := by
      cases h : col C <;> simp_all
    have hDcol : col D = true := by
      cases h : col D <;> simp_all
    refine ⟨vd, vc, hvc_vd.symm, ?_, ?_, Or.inr ⟨hDeq, hCeq⟩, hvd_VI, hvc_VI⟩
    · rw [hDeq]; exact hDcol
    · rw [hCeq]; exact hCcol'

/-- Extract a `Thm9Cfg` from two disjoint Remark 3 bichromatic pairs. -/
lemma thm9_config {N k : ℕ} (col : Finset (Fin N) → Bool)
    (hk : 4 ≤ k) (hN : N = (k - 1) * 4 + 1)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (C D E F : Finset (Fin N))
    (hC : C.card = k) (hD : D.card = k) (hE : E.card = k) (hF' : F.card = k)
    (hCD : col C ≠ col D) (hEF : col E ≠ col F)
    (hCDi : (C ∩ D).card = k - 1) (hEFi : (E ∩ F).card = k - 1)
    (hdis : Disjoint (C ∪ D) (E ∪ F)) : Nonempty (Thm9Cfg N k col) := by
  have hk1 : 1 ≤ k := by omega
  let VI := C ∩ D
  let WI := E ∩ F
  obtain ⟨v1, vk1, hv1vk1, hcolv1, hcolvk1, horCD, hv1VI, hvk1VI⟩ :=
    key_pair col hk1 C D hC hD hCD hCDi
  obtain ⟨w1, wk1, hw1wk1, hcolw1, hcolwk1, horEF, hw1WI, hwk1WI⟩ :=
    key_pair col hk1 E F hE hF' hEF hEFi
  have hVIcard : VI.card = k - 1 := hCDi
  have hWIcard : WI.card = k - 1 := hEFi
  let U := (C ∪ D) ∪ (E ∪ F)
  have hCDunion : (C ∪ D).card = k + 1 := by
    have h := Finset.card_union_add_card_inter C D
    rw [hC, hD, hCDi] at h
    omega
  have hEFunion : (E ∪ F).card = k + 1 := by
    have h := Finset.card_union_add_card_inter E F
    rw [hE, hF', hEFi] at h
    omega
  have hUcard : U.card = 2 * k + 2 := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hdis, hCDunion, hEFunion]
    omega
  let W := (Finset.univ : Finset (Fin N)) \ U
  have hUniv : W.card = (Finset.univ : Finset (Fin N)).card - U.card := by
    dsimp [W]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hNcard : (Finset.univ : Finset (Fin N)).card = (k - 1) * 4 + 1 := by
    rw [Finset.card_univ, Fintype.card_fin, hN]
  have hWcard : W.card = 2 * k - 5 := by
    rw [hUniv, hNcard, hUcard]
    omega
  have hdisUW : Disjoint U W := Finset.disjoint_sdiff
  have hkW3 : k - 3 ≤ W.card := by omega
  obtain ⟨A, hAW, hAcard⟩ := Finset.exists_subset_card_eq (s := W) (n := k - 3) hkW3
  let W1 := W \ A
  have hW1card : W1.card = k - 2 := by
    dsimp [W1]
    rw [Finset.card_sdiff_of_subset hAW, hWcard, hAcard]
    omega
  have hkW3' : k - 3 ≤ W1.card := by omega
  obtain ⟨B, hBW1, hBcard⟩ := Finset.exists_subset_card_eq (s := W1) (n := k - 3) hkW3'
  let W2 := W1 \ B
  have hW2card : W2.card = 1 := by
    dsimp [W2]
    rw [Finset.card_sdiff_of_subset hBW1, hW1card, hBcard]
    omega
  obtain ⟨u, hW2eq⟩ := Finset.card_eq_one.mp hW2card
  have huW2 : u ∈ W2 := by rw [hW2eq]; simp
  have huW1 : u ∈ W1 := (Finset.mem_sdiff.mp huW2).1
  have hu_notB : u ∉ B := (Finset.mem_sdiff.mp huW2).2
  have huW : u ∈ W := (Finset.mem_sdiff.mp huW1).1
  have hu_notA : u ∉ A := (Finset.mem_sdiff.mp huW1).2
  have hu_notU : u ∉ U := (Finset.mem_sdiff.mp huW).2
  -- Membership certificates for the two private vertices of each pair
  have hv1_CD : v1 ∈ C ∪ D := by
    rcases horCD with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [← h1]; simp
    · rw [← h1]; simp
  have hvk1_CD : vk1 ∈ C ∪ D := by
    rcases horCD with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [← h2]; simp
    · rw [← h2]; simp
  have hw1_EF : w1 ∈ E ∪ F := by
    rcases horEF with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [← h1]; simp
    · rw [← h1]; simp
  have hwk1_EF : wk1 ∈ E ∪ F := by
    rcases horEF with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [← h2]; simp
    · rw [← h2]; simp
  have hv1_U : v1 ∈ U := Finset.mem_union.mpr (Or.inl hv1_CD)
  have hvk1_U : vk1 ∈ U := Finset.mem_union.mpr (Or.inl hvk1_CD)
  have hw1_U : w1 ∈ U := Finset.mem_union.mpr (Or.inr hw1_EF)
  have hwk1_U : wk1 ∈ U := Finset.mem_union.mpr (Or.inr hwk1_EF)
  have hVI_sub_CD : VI ⊆ C ∪ D := by
    intro z hz
    dsimp [VI] at hz
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hz).1)
  have hWI_sub_EF : WI ⊆ E ∪ F := by
    intro z hz
    dsimp [WI] at hz
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hz).1)
  have hVI_sub_U : VI ⊆ U := fun z hz => Finset.mem_union.mpr (Or.inl (hVI_sub_CD hz))
  have hWI_sub_U : WI ⊆ U := fun z hz => Finset.mem_union.mpr (Or.inr (hWI_sub_EF hz))
  have notW_of_U : ∀ x, x ∈ U → x ∉ W := by
    intro x hx hxW
    exact (Finset.mem_sdiff.mp hxW).2 hx
  have notA_of_U : ∀ x, x ∈ U → x ∉ A := by
    intro x hx hxA
    exact notW_of_U x hx (hAW hxA)
  have notB_of_U : ∀ x, x ∈ U → x ∉ B := by
    intro x hx hxB
    have hxW1 : x ∈ W1 := hBW1 hxB
    exact notW_of_U x hx (Finset.mem_sdiff.mp hxW1).1
  have notWI_of_CD : ∀ x, x ∈ C ∪ D → x ∉ WI := by
    intro x hx hxWI
    dsimp [WI] at hxWI
    have hxEF : x ∈ E ∪ F := Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hxWI).1)
    exact Finset.disjoint_left.mp hdis hx hxEF
  have notVI_of_EF : ∀ x, x ∈ E ∪ F → x ∉ VI := by
    intro x hx hxVI
    dsimp [VI] at hxVI
    have hxCD : x ∈ C ∪ D := Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hxVI).1)
    exact Finset.disjoint_left.mp hdis hxCD hx
  have hv1_notVI : v1 ∉ VI := by simpa [VI] using hv1VI
  have hvk1_notVI : vk1 ∉ VI := by simpa [VI] using hvk1VI
  have hw1_notWI : w1 ∉ WI := by simpa [WI] using hw1WI
  have hwk1_notWI : wk1 ∉ WI := by simpa [WI] using hwk1WI
  have hv1_notWI : v1 ∉ WI := notWI_of_CD v1 hv1_CD
  have hvk1_notWI : vk1 ∉ WI := notWI_of_CD vk1 hvk1_CD
  have hw1_notVI : w1 ∉ VI := notVI_of_EF w1 hw1_EF
  have hwk1_notVI : wk1 ∉ VI := notVI_of_EF wk1 hwk1_EF
  have hv1_notA : v1 ∉ A := notA_of_U v1 hv1_U
  have hvk1_notA : vk1 ∉ A := notA_of_U vk1 hvk1_U
  have hw1_notA : w1 ∉ A := notA_of_U w1 hw1_U
  have hwk1_notA : wk1 ∉ A := notA_of_U wk1 hwk1_U
  have hv1_notB : v1 ∉ B := notB_of_U v1 hv1_U
  have hvk1_notB : vk1 ∉ B := notB_of_U vk1 hvk1_U
  have hw1_notB : w1 ∉ B := notB_of_U w1 hw1_U
  have hwk1_notB : wk1 ∉ B := notB_of_U wk1 hwk1_U
  have hu_notVI : u ∉ VI := fun h => hu_notU (hVI_sub_U h)
  have hu_notWI : u ∉ WI := fun h => hu_notU (hWI_sub_U h)
  have hv1_disj : v1 ∉ VI ∪ WI ∪ A ∪ B := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨hv1_notVI, hv1_notWI⟩, hv1_notA⟩, hv1_notB⟩
  have hvk1_disj : vk1 ∉ VI ∪ WI ∪ A ∪ B := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨hvk1_notVI, hvk1_notWI⟩, hvk1_notA⟩, hvk1_notB⟩
  have hw1_disj : w1 ∉ VI ∪ WI ∪ A ∪ B := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨hw1_notVI, hw1_notWI⟩, hw1_notA⟩, hw1_notB⟩
  have hwk1_disj : wk1 ∉ VI ∪ WI ∪ A ∪ B := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨hwk1_notVI, hwk1_notWI⟩, hwk1_notA⟩, hwk1_notB⟩
  have hu_disj : u ∉ VI ∪ WI ∪ A ∪ B := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨hu_notVI, hu_notWI⟩, hu_notA⟩, hu_notB⟩
  have hv1_w1 : v1 ≠ w1 := fun h => Finset.disjoint_left.mp hdis hv1_CD (h ▸ hw1_EF)
  have hv1_wk1 : v1 ≠ wk1 := fun h => Finset.disjoint_left.mp hdis hv1_CD (h ▸ hwk1_EF)
  have hvk1_w1 : vk1 ≠ w1 := fun h => Finset.disjoint_left.mp hdis hvk1_CD (h ▸ hw1_EF)
  have hvk1_wk1 : vk1 ≠ wk1 := fun h => Finset.disjoint_left.mp hdis hvk1_CD (h ▸ hwk1_EF)
  have hv1_u : v1 ≠ u := fun h => notW_of_U v1 hv1_U (h ▸ huW)
  have hvk1_u : vk1 ≠ u := fun h => notW_of_U vk1 hvk1_U (h ▸ huW)
  have hw1_u : w1 ≠ u := fun h => notW_of_U w1 hw1_U (h ▸ huW)
  have hwk1_u : wk1 ≠ u := fun h => notW_of_U wk1 hwk1_U (h ▸ huW)
  have hVI_WI : Disjoint VI WI := hdis.mono hVI_sub_CD hWI_sub_EF
  have hVI_A : Disjoint VI A := hdisUW.mono hVI_sub_U hAW
  have hVI_B : Disjoint VI B := by
    refine hdisUW.mono hVI_sub_U ?_
    intro z hz
    exact (Finset.mem_sdiff.mp (hBW1 hz)).1
  have hWI_A : Disjoint WI A := hdisUW.mono hWI_sub_U hAW
  have hWI_B : Disjoint WI B := by
    refine hdisUW.mono hWI_sub_U ?_
    intro z hz
    exact (Finset.mem_sdiff.mp (hBW1 hz)).1
  have hA_B : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    have hzW1 : z ∈ W1 := hBW1 hzB
    exact (Finset.mem_sdiff.mp hzW1).2 hzA
  exact ⟨{
    hk := hk
    v1 := v1
    vk1 := vk1
    w1 := w1
    wk1 := wk1
    u := u
    VI := VI
    WI := WI
    A := A
    B := B
    hVI := hVIcard
    hWI := hWIcard
    hA := hAcard
    hB := hBcard
    hE := hcolv1
    hE' := hcolvk1
    hF := hcolw1
    hF' := hcolwk1
    hv1_disj := hv1_disj
    hvk1_disj := hvk1_disj
    hw1_disj := hw1_disj
    hwk1_disj := hwk1_disj
    hu_disj := hu_disj
    hv1_vk1 := hv1vk1
    hv1_w1 := hv1_w1
    hv1_wk1 := hv1_wk1
    hv1_u := hv1_u
    hvk1_w1 := hvk1_w1
    hvk1_wk1 := hvk1_wk1
    hvk1_u := hvk1_u
    hw1_wk1 := hw1wk1
    hw1_u := hw1_u
    hwk1_u := hwk1_u
    hVI_WI := hVI_WI
    hVI_A := hVI_A
    hVI_B := hVI_B
    hWI_A := hWI_A
    hWI_B := hWI_B
    hA_B := hA_B
  }⟩

private lemma hasCycle_flip {N k n : ℕ} (col : Finset (Fin N) → Bool) (b : Bool) :
    HasCycle N k n (fun s => !(col s)) b ↔ HasCycle N k n col (!b) := by
  unfold HasCycle
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    intro i hi
    have hc := h i hi
    cases hcol : col ((Finset.range k).image (fun j => f ((i * (k - 1) + j) % ((k - 1) * n)))) <;>
      cases b <;> simp_all
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    intro i hi
    have hc := h i hi
    cases hcol : col ((Finset.range k).image (fun j => f ((i * (k - 1) + j) % ((k - 1) * n)))) <;>
      cases b <;> simp_all

set_option maxHeartbeats 1000000 in
private lemma thm9_red_contra {N k : ℕ} (col : Finset (Fin N) → Bool) (c : Thm9Cfg N k col)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (v2 w2 : Fin N) (hv2 : v2 ∈ c.VI) (hw2 : w2 ∈ c.WI)
    (he1col : col ({v2, w2, c.u} ∪ c.A) = true)
    (hred : (∃ vi ∈ c.VI, vi ≠ v2 ∧ col ({c.w1, c.wk1, vi} ∪ c.B) = true) ∨
            (∃ wj ∈ c.WI, wj ≠ w2 ∧ col ({c.v1, c.vk1, wj} ∪ c.B) = true)) : False := by
  have hk1 : 1 ≤ k := le_trans (by decide : (1 : ℕ) ≤ 4) c.hk
  have hk3 : 3 ≤ k := le_trans (by decide : (3 : ℕ) ≤ 4) c.hk
  have hv1d := c.hv1_disj; simp only [Finset.mem_union, not_or] at hv1d
  have hvk1d := c.hvk1_disj; simp only [Finset.mem_union, not_or] at hvk1d
  have hw1d := c.hw1_disj; simp only [Finset.mem_union, not_or] at hw1d
  have hwk1d := c.hwk1_disj; simp only [Finset.mem_union, not_or] at hwk1d
  have hud := c.hu_disj; simp only [Finset.mem_union, not_or] at hud
  have hv1_VI : c.v1 ∉ c.VI := hv1d.1.1.1
  have hv1_WI : c.v1 ∉ c.WI := hv1d.1.1.2
  have hv1_B : c.v1 ∉ c.B := hv1d.2
  have hvk1_VI : c.vk1 ∉ c.VI := hvk1d.1.1.1
  have hvk1_WI : c.vk1 ∉ c.WI := hvk1d.1.1.2
  have hvk1_B : c.vk1 ∉ c.B := hvk1d.2
  have hw1_VI : c.w1 ∉ c.VI := hw1d.1.1.1
  have hw1_WI : c.w1 ∉ c.WI := hw1d.1.1.2
  have hw1_B : c.w1 ∉ c.B := hw1d.2
  have hwk1_VI : c.wk1 ∉ c.VI := hwk1d.1.1.1
  have hwk1_WI : c.wk1 ∉ c.WI := hwk1d.1.1.2
  have hwk1_B : c.wk1 ∉ c.B := hwk1d.2
  have hu_VI : c.u ∉ c.VI := hud.1.1.1
  have hu_WI : c.u ∉ c.WI := hud.1.1.2
  have hu_A : c.u ∉ c.A := hud.1.2
  let e := insert c.v1 c.VI
  let e1 := ({v2, w2, c.u} : Finset (Fin N)) ∪ c.A
  let f := insert c.w1 c.WI
  have hecard : e.card = k := by
    dsimp [e]
    rw [Finset.card_insert_of_notMem hv1_VI, c.hVI]
    exact sub_one_add_one hk1
  have hfcard : f.card = k := by
    dsimp [f]
    rw [Finset.card_insert_of_notMem hw1_WI, c.hWI]
    exact sub_one_add_one hk1
  have he1card : e1.card = k := by
    have h1v2 : v2 ∉ c.A := Finset.disjoint_left.mp c.hVI_A hv2
    have h1w2 : w2 ∉ c.A := Finset.disjoint_left.mp c.hWI_A hw2
    have h1u : c.u ∉ c.A := hu_A
    have h12 : v2 ≠ w2 := fun h => (Finset.disjoint_left.mp c.hVI_WI hv2) (h ▸ hw2)
    have h1v2u : v2 ≠ c.u := fun h => hu_VI (h ▸ hv2)
    have h1w2u : w2 ≠ c.u := fun h => hu_WI (h ▸ hw2)
    have hcard := card_three_union (a := v2) (b := w2) (d := c.u)
      (T := c.A) (S := (∅ : Finset (Fin N)))
      h12 h1v2u h1w2u (by simpa using h1v2) (by simpa using h1w2) (by simpa using h1u)
      (by apply Finset.disjoint_left.mpr; intro z hz hz'; simp at hz')
    have hc : e1.card = c.A.card + 0 + 3 := by simpa [e1] using hcard
    rw [hc, c.hA]
    omega
  have h_e_e1 : (e ∩ e1).card = 1 := by
    have hset : e ∩ e1 = {v2} := by
      dsimp [e, e1]
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
        c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
        c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
    rw [hset]; simp
  have h_e1_f : (e1 ∩ f).card = 1 := by
    have hset : e1 ∩ f = {w2} := by
      dsimp [e1, f]
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
        c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
        c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
    rw [hset]; simp
  have hdef : Disjoint e f := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    dsimp [e, f] at hz hz'
    simp only [Finset.mem_insert] at hz hz'
    grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
      c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
      c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
  rcases hred with ⟨vi, hvi, hivne, hcolE⟩ | ⟨wj, hwj, hwjne, hcolE⟩
  · let E := ({c.w1, c.wk1, vi} : Finset (Fin N)) ∪ c.B
    have hEcard : E.card = k := by
      have h1w1 : c.w1 ∉ c.B := hw1_B
      have h1wk1 : c.wk1 ∉ c.B := hwk1_B
      have h1vi : vi ∉ c.B := Finset.disjoint_left.mp c.hVI_B hvi
      have h1w1wk1 : c.w1 ≠ c.wk1 := c.hw1_wk1
      have h1w1vi : c.w1 ≠ vi := fun h => hw1_VI (h ▸ hvi)
      have h1wk1vi : c.wk1 ≠ vi := fun h => hwk1_VI (h ▸ hvi)
      have hcard := card_three_union (a := c.w1) (b := c.wk1) (d := vi)
        (T := c.B) (S := (∅ : Finset (Fin N)))
        h1w1wk1 h1w1vi h1wk1vi (by simpa using h1w1) (by simpa using h1wk1) (by simpa using h1vi)
        (by apply Finset.disjoint_left.mpr; intro z hz hz'; simp at hz')
      have hc : E.card = c.B.card + 0 + 3 := by simpa [E] using hcard
      rw [hc, c.hB]
      omega
    have h_fE : (f ∩ E).card = 1 := by
      have hset : f ∩ E = {c.w1} := by
        dsimp [f, E]
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
          c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
          c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
      rw [hset]; simp
    have h_Ee : (E ∩ e).card = 1 := by
      have hset : E ∩ e = {vi} := by
        dsimp [E, e]
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
          c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
          c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
      rw [hset]; simp
    have h_e1E : Disjoint e1 E := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      dsimp [e1, E] at hz hz'
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hz hz'
      grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
        c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
        c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
    exact hNoT (hasCycle_of_four_cycle col true hk3 e e1 f E
      hecard he1card hfcard hEcard c.hE he1col c.hF hcolE
      h_e_e1 h_e1_f h_fE h_Ee hdef h_e1E)
  · let E := ({c.v1, c.vk1, wj} : Finset (Fin N)) ∪ c.B
    have hEcard : E.card = k := by
      have h1v1 : c.v1 ∉ c.B := hv1_B
      have h1vk1 : c.vk1 ∉ c.B := hvk1_B
      have h1wj : wj ∉ c.B := Finset.disjoint_left.mp c.hWI_B hwj
      have h1v1vk1 : c.v1 ≠ c.vk1 := c.hv1_vk1
      have h1v1wj : c.v1 ≠ wj := fun h => hv1_WI (h ▸ hwj)
      have h1vk1wj : c.vk1 ≠ wj := fun h => hvk1_WI (h ▸ hwj)
      have hcard := card_three_union (a := c.v1) (b := c.vk1) (d := wj)
        (T := c.B) (S := (∅ : Finset (Fin N)))
        h1v1vk1 h1v1wj h1vk1wj (by simpa using h1v1) (by simpa using h1vk1) (by simpa using h1wj)
        (by apply Finset.disjoint_left.mpr; intro z hz hz'; simp at hz')
      have hc : E.card = c.B.card + 0 + 3 := by simpa [E] using hcard
      rw [hc, c.hB]
      omega
    have h_fE : (f ∩ E).card = 1 := by
      have hset : f ∩ E = {wj} := by
        dsimp [f, E]
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
          c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
          c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
      rw [hset]; simp
    have h_Ee : (E ∩ e).card = 1 := by
      have hset : E ∩ e = {c.v1} := by
        dsimp [E, e]
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
          c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
          c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
      rw [hset]; simp
    have h_e1E : Disjoint e1 E := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      dsimp [e1, E] at hz hz'
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hz hz'
      grind [Finset.disjoint_left, c.hv1_disj, c.hvk1_disj, c.hw1_disj, c.hwk1_disj, c.hu_disj,
        c.hv1_vk1, c.hv1_w1, c.hv1_wk1, c.hv1_u, c.hvk1_w1, c.hvk1_wk1, c.hvk1_u,
        c.hw1_wk1, c.hw1_u, c.hwk1_u, c.hVI_WI, c.hVI_A, c.hVI_B, c.hWI_A, c.hWI_B, c.hA_B]
    exact hNoT (hasCycle_of_four_cycle col true hk3 e e1 f E
      hecard he1card hfcard hEcard c.hE he1col c.hF hcolE
      h_e_e1 h_e1_f h_fE h_Ee hdef h_e1E)

set_option maxHeartbeats 1000000 in
private lemma thm9_init_state {N k : ℕ} (col : Finset (Fin N) → Bool) (c : Thm9Cfg N k col)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (v2 w2 v3 : Fin N) (hv2 : v2 ∈ c.VI) (hw2 : w2 ∈ c.WI)
    (hv3 : v3 ∈ c.VI) (hv3ne : v3 ≠ v2)
    (he1 : col ({v2, w2, c.u} ∪ c.A) = true) :
    ∃ T1 S1 : Finset (Fin N),
      T1 ⊆ c.A ∧ S1 ⊆ c.B ∧ T1.card + S1.card = k - 3 ∧
      (∃ vi ∈ c.VI, vi ≠ v2 ∧ col ({c.w1, c.wk1, vi} ∪ T1 ∪ S1) = true) := by
  have hk4 : 4 ≤ k := c.hk
  have hApos : 0 < c.A.card := by rw [c.hA]; omega
  have hBpos : 0 < c.B.card := by rw [c.hB]; omega
  obtain ⟨t1, ht1⟩ := Finset.card_pos.mp hApos
  obtain ⟨s1, hs1B⟩ := Finset.card_pos.mp hBpos
  have hs1 : s1 ∈ c.B \ (∅ : Finset (Fin N)) := by simpa using hs1B
  have hcol := claim3 col c hNoT hNoF c.A (∅ : Finset (Fin N)) le_rfl
    (Finset.empty_subset c.B) (by rw [c.hA]; simp) t1 s1 ht1 hs1 v2 w2 v3
    hv2 hw2 hv3 hv3ne (by simpa using he1)
  refine ⟨c.A.erase t1, insert s1 (∅ : Finset (Fin N)), ?_, ?_, ?_, ?_⟩
  · intro z hz; exact Finset.mem_of_mem_erase hz
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hs1B
    · simp at hz'
  · rw [Finset.card_erase_of_mem ht1,
      Finset.card_insert_of_notMem (show s1 ∉ (∅ : Finset (Fin N)) by simp),
      Finset.card_empty, c.hA]
    simp only [Nat.zero_add]
    exact sub_one_add_one (by omega : 1 ≤ k - 3)
  · exact ⟨v3, hv3, hv3ne, by simpa using hcol⟩

set_option maxHeartbeats 1000000 in
private lemma thm9_advance {N k : ℕ} (col : Finset (Fin N) → Bool) (c : Thm9Cfg N k col)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false)
    (v2 w2 v3 w3 : Fin N)
    (hv3 : v3 ∈ c.VI) (hv3ne : v3 ≠ v2) (hw3 : w3 ∈ c.WI) (hw3ne : w3 ≠ w2)
    (T S : Finset (Fin N)) (hTA : T ⊆ c.A) (hSB : S ⊆ c.B)
    (hTS : T.card + S.card = k - 3)
    (hstate : (∃ vi ∈ c.VI, vi ≠ v2 ∧ col ({c.w1, c.wk1, vi} ∪ T ∪ S) = true) ∨
              (∃ wj ∈ c.WI, wj ≠ w2 ∧ col ({c.v1, c.vk1, wj} ∪ T ∪ S) = true)) :
    (∃ vi ∈ c.VI, vi ≠ v2 ∧ col ({c.w1, c.wk1, vi} ∪ c.B) = true) ∨
    (∃ wj ∈ c.WI, wj ≠ w2 ∧ col ({c.v1, c.vk1, wj} ∪ c.B) = true) := by
  have hmain : ∀ n : ℕ, ∀ (T S : Finset (Fin N)),
      T.card ≤ n → T ⊆ c.A → S ⊆ c.B → T.card + S.card = k - 3 →
      ((∃ vi ∈ c.VI, vi ≠ v2 ∧ col ({c.w1, c.wk1, vi} ∪ T ∪ S) = true) ∨
       (∃ wj ∈ c.WI, wj ≠ w2 ∧ col ({c.v1, c.vk1, wj} ∪ T ∪ S) = true)) →
      ((∃ vi ∈ c.VI, vi ≠ v2 ∧ col ({c.w1, c.wk1, vi} ∪ c.B) = true) ∨
       (∃ wj ∈ c.WI, wj ≠ w2 ∧ col ({c.v1, c.vk1, wj} ∪ c.B) = true)) := by
    intro n
    induction n with
    | zero =>
      intro T S hTle hTA hSB hTS hstate
      have hTcard : T.card = 0 := by omega
      have hTempty : T = ∅ := Finset.card_eq_zero.mp hTcard
      have hScard : S.card = k - 3 := by rw [hTcard, zero_add] at hTS; exact hTS
      have hSeq : S = c.B := by
        apply Finset.eq_of_subset_of_card_le hSB
        rw [c.hB, hScard]
      rcases hstate with ⟨vi, hvi, hvine, hcol⟩ | ⟨wj, hwj, hwjne, hcol⟩
      · left
        refine ⟨vi, hvi, hvine, ?_⟩
        simpa [hTempty, hSeq] using hcol
      · right
        refine ⟨wj, hwj, hwjne, ?_⟩
        simpa [hTempty, hSeq] using hcol
    | succ n ih =>
      intro T S hTle hTA hSB hTS hstate
      by_cases hT0 : T.card = 0
      · have hTempty : T = ∅ := Finset.card_eq_zero.mp hT0
        have hScard : S.card = k - 3 := by rw [hT0, zero_add] at hTS; exact hTS
        have hSeq : S = c.B := by
          apply Finset.eq_of_subset_of_card_le hSB
          rw [c.hB, hScard]
        rcases hstate with ⟨vi, hvi, hvine, hcol⟩ | ⟨wj, hwj, hwjne, hcol⟩
        · left; refine ⟨vi, hvi, hvine, ?_⟩; simpa [hTempty, hSeq] using hcol
        · right; refine ⟨wj, hwj, hwjne, ?_⟩; simpa [hTempty, hSeq] using hcol
      · have hTpos : 0 < T.card := Nat.pos_of_ne_zero hT0
        obtain ⟨t1, ht1⟩ := Finset.card_pos.mp hTpos
        have hSlt : S.card < c.B.card := by
          rw [c.hB]; omega
        obtain ⟨s1, hs1B, hs1notS⟩ := Finset.exists_mem_notMem_of_card_lt_card hSlt
        have hs1 : s1 ∈ c.B \ S := Finset.mem_sdiff.mpr ⟨hs1B, hs1notS⟩
        let T' := T.erase t1
        let S' := insert s1 S
        have hT'card : T'.card = T.card - 1 := by
          dsimp [T']; exact Finset.card_erase_of_mem ht1
        have hS'card : S'.card = S.card + 1 := by
          dsimp [S']; exact Finset.card_insert_of_notMem hs1notS
        have hT'le : T'.card ≤ n := by rw [hT'card]; omega
        have hT'A : T' ⊆ c.A := by
          intro z hz; exact hTA (Finset.mem_of_mem_erase hz)
        have hS'B : S' ⊆ c.B := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hz' | hz'
          · exact hz' ▸ hs1B
          · exact hSB hz'
        have hT'S' : T'.card + S'.card = k - 3 := by
          rw [hT'card, hS'card]; omega
        rcases hstate with ⟨vi, hvi, hvine, hcol⟩ | ⟨wj, hwj, hwjne, hcol⟩
        · have hcolV : col ({c.v1, c.vk1, w3} ∪ T' ∪ S') = true := by
            have hc := claim1 col c hNoT hNoF T S hTA hSB hTS t1 s1 ht1 hs1 vi w3 hvi hw3 hcol
            simpa [T', S'] using hc
          exact ih T' S' hT'le hT'A hS'B hT'S' (Or.inr ⟨w3, hw3, hw3ne, hcolV⟩)
        · have hcolW : col ({c.w1, c.wk1, v3} ∪ T' ∪ S') = true := by
            have hc := claim2 col c hNoT hNoF T S hTA hSB hTS t1 s1 ht1 hs1 wj v3 hwj hv3 hcol
            simpa [T', S'] using hc
          exact ih T' S' hT'le hT'A hS'B hT'S' (Or.inl ⟨v3, hv3, hv3ne, hcolW⟩)
  exact hmain T.card T S le_rfl hTA hSB hTS hstate

set_option maxHeartbeats 1000000 in
/-- Theorem 9 main contradiction from a configuration (Claims 1–3 + iteration). -/
lemma thm9_final {N k : ℕ} (col : Finset (Fin N) → Bool) (c : Thm9Cfg N k col)
    (hNoT : ¬ HasCycle N k 4 col true) (hNoF : ¬ HasCycle N k 4 col false) : False := by
  have hk4 : 4 ≤ k := c.hk
  have hVIpos : 0 < c.VI.card := by rw [c.hVI]; omega
  have hWIpos : 0 < c.WI.card := by rw [c.hWI]; omega
  have hVIgt : 1 < c.VI.card := by rw [c.hVI]; omega
  have hWIgt : 1 < c.WI.card := by rw [c.hWI]; omega
  obtain ⟨v2, hv2⟩ := Finset.card_pos.mp hVIpos
  obtain ⟨w2, hw2⟩ := Finset.card_pos.mp hWIpos
  obtain ⟨v3, hv3, hv3ne⟩ := Finset.exists_mem_ne hVIgt v2
  obtain ⟨w3, hw3, hw3ne⟩ := Finset.exists_mem_ne hWIgt w2
  let colF : Finset (Fin N) → Bool := fun s => !(col s)
  let cF : Thm9Cfg N k colF :=
    { hk := c.hk
      v1 := c.vk1
      vk1 := c.v1
      w1 := c.wk1
      wk1 := c.w1
      u := c.u
      VI := c.VI
      WI := c.WI
      A := c.A
      B := c.B
      hVI := c.hVI
      hWI := c.hWI
      hA := c.hA
      hB := c.hB
      hE := by simp [colF, c.hE']
      hE' := by simp [colF, c.hE]
      hF := by simp [colF, c.hF']
      hF' := by simp [colF, c.hF]
      hv1_disj := c.hvk1_disj
      hvk1_disj := c.hv1_disj
      hw1_disj := c.hwk1_disj
      hwk1_disj := c.hw1_disj
      hu_disj := c.hu_disj
      hv1_vk1 := c.hv1_vk1.symm
      hv1_w1 := c.hvk1_wk1
      hv1_wk1 := c.hvk1_w1
      hv1_u := c.hvk1_u
      hvk1_w1 := c.hv1_wk1
      hvk1_wk1 := c.hv1_w1
      hvk1_u := c.hv1_u
      hw1_wk1 := c.hw1_wk1.symm
      hw1_u := c.hwk1_u
      hwk1_u := c.hw1_u
      hVI_WI := c.hVI_WI
      hVI_A := c.hVI_A
      hVI_B := c.hVI_B
      hWI_A := c.hWI_A
      hWI_B := c.hWI_B
      hA_B := c.hA_B }
  have hNoTF : ¬ HasCycle N k 4 colF true := by
    intro h; exact hNoF ((hasCycle_flip col true).mp h)
  have hNoFF : ¬ HasCycle N k 4 colF false := by
    intro h; exact hNoT ((hasCycle_flip col false).mp h)
  by_cases hcol1 : col ({v2, w2, c.u} ∪ c.A) = true
  · obtain ⟨T1, S1, hT1A, hS1B, hT1S1, hstate1⟩ :=
      thm9_init_state col c hNoT hNoF v2 w2 v3 hv2 hw2 hv3 hv3ne hcol1
    have hred := thm9_advance col c hNoT hNoF v2 w2 v3 w3 hv3 hv3ne hw3 hw3ne
      T1 S1 hT1A hS1B hT1S1 (Or.inl hstate1)
    exact thm9_red_contra col c hNoT hNoF v2 w2 hv2 hw2 hcol1 hred
  · have hcol1F : colF ({v2, w2, c.u} ∪ c.A) = true := by
      dsimp [colF]; cases h : col ({v2, w2, c.u} ∪ c.A) <;> simp_all
    have hv2F : v2 ∈ cF.VI := by simpa [cF] using hv2
    have hw2F : w2 ∈ cF.WI := by simpa [cF] using hw2
    have hv3F : v3 ∈ cF.VI := by simpa [cF] using hv3
    have hw3F : w3 ∈ cF.WI := by simpa [cF] using hw3
    have hcol1F' : colF ({v2, w2, cF.u} ∪ cF.A) = true := by
      simpa [cF] using hcol1F
    obtain ⟨T1, S1, hT1A, hS1B, hT1S1, hstate1⟩ :=
      thm9_init_state colF cF hNoTF hNoFF v2 w2 v3 hv2F hw2F hv3F hv3ne hcol1F'
    have hred := thm9_advance colF cF hNoTF hNoFF v2 w2 v3 w3 hv3F hv3ne hw3F hw3ne
      T1 S1 hT1A hS1B hT1S1 (Or.inl hstate1)
    exact thm9_red_contra colF cF hNoTF hNoFF v2 w2 hv2F hw2F hcol1F' hred

/-- From a non-constant colouring, force a monochromatic loose `C^k_4`
(Cor. 8 for `k = 3`, Thm 9 Claims 1–3 for `k ≥ 4`). -/
lemma nonconst_yields_cycle4 {N k : ℕ} (col : Finset (Fin N) → Bool)
    (hk : 3 ≤ k) (hN : N = (k - 1) * 4 + 1)
    (A B : Finset (Fin N)) (hA : A.card = k) (hB : B.card = k) (hmix : col A ≠ col B) :
    HasCycle N k 4 col true ∨ HasCycle N k 4 col false := by
  by_cases hT : HasCycle N k 4 col true
  · exact Or.inl hT
  · by_cases hF : HasCycle N k 4 col false
    · exact Or.inr hF
    · exact False.elim (by
        obtain ⟨e, e', f, f', he, he', hf, hf', hm1, hm2, hdis⟩ :=
          lemma7_two_disjoint_rb_pairs col hk hN hT hF A B hA hB hmix
        obtain ⟨C, D, hC, hD, hCD, hCDi, hCsub, hDsub⟩ :=
          remark3_adjacent_bichromatic_in col hk e e' he he' hm1
        obtain ⟨E, F, hE, hFc, hEF, hEFi, hEsub, hFsub⟩ :=
          remark3_adjacent_bichromatic_in col hk f f' hf hf' hm2
        have hCDsub : C ∪ D ⊆ e ∪ e' := Finset.union_subset hCsub hDsub
        have hEFsub : E ∪ F ⊆ f ∪ f' := Finset.union_subset hEsub hFsub
        have hdis' : Disjoint (C ∪ D) (E ∪ F) := hdis.mono hCDsub hEFsub
        by_cases hk3 : k = 3
        · subst hk3
          exact cor8_k3 col (by omega) hT hF C D E F hC hD hE hFc hCD hEF
            (by simpa using hCDi) (by simpa using hEFi) hdis'
        · have hk4 : 4 ≤ k := by omega
          have hcfg : Nonempty (Thm9Cfg N k col) :=
            thm9_config col hk4 hN hT hF C D E F hC hD hE hFc hCD hEF hCDi hEFi hdis'
          exact thm9_final col (Classical.choice hcfg) hT hF)

/-- Gyárfás–Raeisi diagonal bound for loose 4-cycles. -/
lemma ramsey_C4_C4 {k : ℕ} (hk : 3 ≤ k) :
    RamseyProp k 4 4 ((k - 1) * 4 + 1) := by
  intro col
  rcases exists_both_colors_or_const (N := (k - 1) * 4 + 1) col hk rfl with
    ⟨c, hc⟩ | ⟨A, B, hA, hB, hm⟩
  · have hNle : 4 * (k - 1) ≤ (k - 1) * 4 + 1 := by omega
    cases c with
    | false => exact Or.inr (cycle4_of_const_col col false hk hNle hc)
    | true => exact Or.inl (cycle4_of_const_col col true hk hNle hc)
  · exact nonconst_yields_cycle4 col hk rfl A B hA hB hm

end OMA.Proof_arxiv_1806_07720_R1_H2_R2_H1

theorem OMA.solution : OMA.R_arxiv_1806_07720_R1_H2_R2.H1 := by
  intro k hk
  exact OMA.Proof_arxiv_1806_07720_R1_H2_R2_H1.ramsey_C4_C4 hk
