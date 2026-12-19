import OMAReductions.R_arxiv_1806_07720_R1_H2_R2

open OMA.S_arxiv_1806_07720
open scoped Classical

/-!
Step `arxiv-1806.07720.R1.H2.R2.H2`:
Given the diagonal bound `RamseyProp k 4 4 ((k-1)*4+1)` (hypothesis `H1`),
establish `IsLeast {N | RamseyProp k 4 3 N} ((k-1)*4+1)`.

* Lower bound: for `N ≤ (k-1)*4`, colour `k`-subsets avoiding a fixed vertex red
  and those containing it blue; neither a red loose `C_4` nor a blue loose `C_3`
  can exist.
* Upper bound: a blue loose `C_4` without a blue loose `C_3` forces, by rotating
  its vertices, a red loose `C_4`.
-/

namespace OMA.Proof_arxiv_1806_07720_R1_H2_R2_H2

private def Ms (k : ℕ) : ℕ := (k - 1) * 4

private def rot (k m : ℕ) : ℕ :=
  if m % (k - 1) = 0 then (m + 1) % Ms k
  else (m + 2 * (k - 1) + 1) % Ms k

private def c3idx (k t : ℕ) : ℕ :=
  if t = 0 then 1
  else if t = 1 then 0
  else if t < k then t
  else if t < 2 * k - 2 then t + 1
  else if t = 2 * k - 2 then k
  else t + 1

-- ============================================================
-- Part A: rotation permutation properties
-- ============================================================

private lemma rot_lt_M (k m : ℕ) (hk : 3 ≤ k) : rot k m < Ms k := by
  have hMpos : 0 < Ms k := by
    unfold Ms
    exact Nat.mul_pos (by omega) (by norm_num)
  unfold rot
  split_ifs <;> exact Nat.mod_lt _ hMpos

private lemma rot_mod (k m : ℕ) :
    rot k m % (k - 1) = (m + 1) % (k - 1) := by
  have hdvd : (k - 1) ∣ Ms k := dvd_mul_right (k - 1) 4
  unfold rot
  split_ifs with hr
  · exact Nat.mod_mod_of_dvd (m + 1) hdvd
  · rw [Nat.mod_mod_of_dvd _ hdvd]
    have heq : m + 2 * (k - 1) + 1 = (m + 1) + (k - 1) * 2 := by ring
    rw [heq, Nat.add_mul_mod_self_left]

private lemma mod_eq_of_add_one_mod_eq {d a b : ℕ} (hd : 1 < d)
    (h : (a + 1) % d = (b + 1) % d) : a % d = b % d := by
  have hd0 : 0 < d := by omega
  have ha := Nat.mod_lt a hd0
  have hb := Nat.mod_lt b hd0
  have h' : (a % d + 1) % d = (b % d + 1) % d := by
    simpa only [Nat.add_mod, Nat.mod_mod, Nat.mod_mod] using h
  have hlt1 : a % d + 1 ≤ d := by omega
  have hlt2 : b % d + 1 ≤ d := by omega
  by_cases he1 : a % d + 1 = d
  · have hz : (a % d + 1) % d = 0 := by rw [he1, Nat.mod_self]
    rw [hz] at h'
    have he2 : b % d + 1 = d := by
      have : (b % d + 1) % d = 0 := h'.symm
      rcases Nat.lt_or_eq_of_le hlt2 with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · exact heq
    omega
  · have hlt1' : a % d + 1 < d := by omega
    rw [Nat.mod_eq_of_lt hlt1'] at h'
    by_cases he2 : b % d + 1 = d
    · have hz : (b % d + 1) % d = 0 := by rw [he2, Nat.mod_self]
      rw [hz] at h'; omega
    · have hlt2' : b % d + 1 < d := by omega
      rw [Nat.mod_eq_of_lt hlt2'] at h'
      omega

private lemma rot_injOn (hk : 3 ≤ k) :
    Set.InjOn (rot k) (Set.Iio (Ms k)) := by
  intro m1 hm1 m2 hm2 heq
  have hk1 : 1 < k - 1 := by omega
  have h1m : m1 < Ms k := hm1
  have h2m : m2 < Ms k := hm2
  have hmod : (m1 + 1) % (k - 1) = (m2 + 1) % (k - 1) := by
    have h1 := rot_mod k m1
    have h2 := rot_mod k m2
    rw [heq] at h1
    omega
  have hmod' : m1 % (k - 1) = m2 % (k - 1) := mod_eq_of_add_one_mod_eq hk1 hmod
  unfold rot at heq
  by_cases hr1 : m1 % (k - 1) = 0
  · have hr2 : m2 % (k - 1) = 0 := by rw [← hmod']; exact hr1
    simp only [hr1, hr2, if_true] at heq
    have hmeq : (1 + m1) ≡ (1 + m2) [MOD Ms k] := by
      unfold Nat.ModEq
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using heq
    have hmeq2 : m1 ≡ m2 [MOD Ms k] := Nat.ModEq.add_left_cancel' 1 hmeq
    exact Nat.ModEq.eq_of_lt_of_lt hmeq2 h1m h2m
  · have hr2 : m2 % (k - 1) ≠ 0 := by intro h; apply hr1; rw [hmod']; exact h
    simp only [hr1, hr2, if_false] at heq
    let c := 2 * (k - 1) + 1
    have hmeq : (c + m1) ≡ (c + m2) [MOD Ms k] := by
      unfold Nat.ModEq
      dsimp [c]
      have e1 : m1 + 2 * (k - 1) + 1 = 2 * (k - 1) + 1 + m1 := by ring
      have e2 : m2 + 2 * (k - 1) + 1 = 2 * (k - 1) + 1 + m2 := by ring
      rw [e1, e2] at heq
      exact heq
    have hmeq2 : m1 ≡ m2 [MOD Ms k] := Nat.ModEq.add_left_cancel' c hmeq
    exact Nat.ModEq.eq_of_lt_of_lt hmeq2 h1m h2m

private lemma rot_shift (m i : ℕ) :
    rot k ((m + i * (k - 1)) % Ms k) = (rot k m + i * (k - 1)) % Ms k := by
  have hdvdM : (k - 1) ∣ Ms k := dvd_mul_right (k - 1) 4
  have hdvds : (k - 1) ∣ i * (k - 1) := by
    rw [Nat.mul_comm]; exact dvd_mul_right (k - 1) i
  have hmod_eq : ((m + i * (k - 1)) % Ms k) % (k - 1) = m % (k - 1) := by
    rw [Nat.mod_mod_of_dvd _ hdvdM, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvds,
      Nat.add_zero, Nat.mod_mod]
  unfold rot
  rw [hmod_eq]
  split_ifs with hr
  · rw [Nat.mod_add_mod (m + i * (k - 1)) (Ms k) 1]
    rw [Nat.mod_add_mod (m + 1) (Ms k) (i * (k - 1))]
    congr 1
    ring
  · have h1 : ((m + i * (k - 1)) % Ms k + 2 * (k - 1) + 1) % Ms k =
        ((m + i * (k - 1)) + (2 * (k - 1) + 1)) % Ms k := by
      rw [Nat.add_assoc, ← Nat.mod_add_mod (m + i * (k - 1)) (Ms k) (2 * (k - 1) + 1)]
    have h2 : ((m + 2 * (k - 1) + 1) % Ms k + i * (k - 1)) % Ms k =
        ((m + 2 * (k - 1) + 1) + i * (k - 1)) % Ms k := by
      rw [Nat.mod_add_mod]
    rw [h1, h2]
    congr 1
    ring

-- ============================================================
-- Part B: c3idx injection and edge reindexing
-- ============================================================

private lemma c3idx_lt_M (hk : 3 ≤ k) {t : ℕ} (ht : t < 3 * (k - 1)) :
    c3idx k t < Ms k := by
  unfold c3idx Ms
  split_ifs <;> omega

private lemma c3idx_injOn (hk : 3 ≤ k) :
    Set.InjOn (c3idx k) (Set.Iio (3 * (k - 1))) := by
  intro t1 ht1 t2 ht2 heq
  have h1 : t1 < 3 * (k - 1) := ht1
  have h2 : t2 < 3 * (k - 1) := ht2
  unfold c3idx at heq
  split_ifs at heq <;> omega

private lemma c3_perm_range_k (hk : 3 ≤ k) :
    (Finset.range k).image (fun j => c3idx k j) = Finset.range k := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    unfold c3idx
    split_ifs <;> omega
  · intro hx
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨1, by omega, ?_⟩
      unfold c3idx
      simp
    · by_cases hx1 : x = 1
      · subst hx1
        refine ⟨0, by omega, ?_⟩
        unfold c3idx
        simp
      · refine ⟨x, hx, ?_⟩
        unfold c3idx
        simp [hx0, hx1, hx]

private lemma rot_val {k j : ℕ} (hk : 3 ≤ k) (hj : j < k) :
    rot k j = if j = 0 then 1 else if j = k - 1 then k else j + 2 * (k - 1) + 1 := by
  unfold rot
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.zero_mod, if_pos rfl, if_pos rfl, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by unfold Ms; omega)
  · have hsplit : j < k - 1 ∨ j = k - 1 := by omega
    rcases hsplit with hlt | heq
    · have hmod : j % (k - 1) = j := Nat.mod_eq_of_lt hlt
      have hjne : j % (k - 1) ≠ 0 := by rw [hmod]; omega
      rw [if_neg hjne, if_neg hj0, if_neg (by omega)]
      exact Nat.mod_eq_of_lt (by unfold Ms; omega)
    · subst heq
      have hk1 : k - 1 ≠ 0 := by omega
      have hmod : (k - 1) % (k - 1) = 0 := Nat.mod_self _
      rw [hmod, if_pos rfl, if_neg hk1]
      rw [if_pos (show k - 1 = k - 1 from rfl)]
      have h2 : k - 1 + 1 = k := by omega
      rw [h2]
      exact Nat.mod_eq_of_lt (by unfold Ms; omega)

private lemma c3_idx1_val {k j : ℕ} (hk : 3 ≤ k) (hj : j < k) :
    c3idx k (k - 1 + j) =
      if j = 0 then k - 1 else if j = k - 1 then k else k + j := by
  unfold c3idx
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.add_zero, if_pos rfl]
    have hne0 : k - 1 ≠ 0 := by omega
    have hne1 : k - 1 ≠ 1 := by omega
    have hlt : k - 1 < k := by omega
    simp [hne0, hne1, hlt]
  · by_cases hjk : j = k - 1
    · subst hjk
      have h1 : k - 1 + (k - 1) ≠ 0 := by omega
      have h2 : k - 1 + (k - 1) ≠ 1 := by omega
      have h3 : ¬(k - 1 + (k - 1) < k) := by omega
      have h4 : ¬(k - 1 + (k - 1) < 2 * k - 2) := by omega
      have h5 : k - 1 + (k - 1) = 2 * k - 2 := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
      rw [if_neg hj0, if_pos rfl]
    · have h1 : k - 1 + j ≠ 0 := by omega
      have h2 : k - 1 + j ≠ 1 := by omega
      have h3 : ¬(k - 1 + j < k) := by omega
      have h4 : k - 1 + j < 2 * k - 2 := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
      rw [if_neg hj0, if_neg hjk]
      omega

private lemma c3_idx2_val {k j : ℕ} (hk : 3 ≤ k) (hj : j < k) :
    c3idx k ((2 * (k - 1) + j) % (3 * (k - 1))) =
      if j = 0 then k else if j = k - 1 then 1 else 2 * k - 1 + j := by
  unfold c3idx
  by_cases hj0 : j = 0
  · subst hj0
    have hraw : (2 * (k - 1) + 0) % (3 * (k - 1)) = 2 * (k - 1) := by
      rw [Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hraw, if_pos rfl]
    have h1 : 2 * (k - 1) ≠ 0 := by omega
    have h2 : 2 * (k - 1) ≠ 1 := by omega
    have h3 : ¬(2 * (k - 1) < k) := by omega
    have h4 : ¬(2 * (k - 1) < 2 * k - 2) := by omega
    have h5 : 2 * (k - 1) = 2 * k - 2 := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
  · by_cases hjk : j = k - 1
    · subst hjk
      have hraw : (2 * (k - 1) + (k - 1)) % (3 * (k - 1)) = 0 := by
        have he : 2 * (k - 1) + (k - 1) = 3 * (k - 1) := by ring
        rw [he, Nat.mod_self]
      rw [hraw, if_neg hj0, if_pos rfl]
      simp
    · have hjlt : j < k - 1 := by omega
      have hraw : (2 * (k - 1) + j) % (3 * (k - 1)) = 2 * (k - 1) + j := by
        exact Nat.mod_eq_of_lt (by omega)
      rw [hraw, if_neg hj0, if_neg hjk]
      have h1 : 2 * (k - 1) + j ≠ 0 := by omega
      have h2 : 2 * (k - 1) + j ≠ 1 := by omega
      have h3 : ¬(2 * (k - 1) + j < k) := by omega
      have h4 : ¬(2 * (k - 1) + j < 2 * k - 2) := by omega
      have h5 : 2 * (k - 1) + j ≠ 2 * k - 2 := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
      omega

private lemma c3_edge1_image {α : Type*} [DecidableEq α] (k : ℕ) (hk : 3 ≤ k)
    (H : ℕ → α) :
    (Finset.range k).image (fun j => H (c3idx k (k - 1 + j))) =
      (Finset.range k).image (fun j => H (k - 1 + j)) := by
  have hv : ∀ j < k, c3idx k (k - 1 + j) =
      if j = 0 then k - 1 else if j = k - 1 then k else k + j :=
    fun j hj => c3_idx1_val hk hj
  ext x
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hxe⟩
    rw [hv j hj] at hxe
    by_cases hj0 : j = 0
    · rw [if_pos hj0] at hxe
      exact ⟨0, by omega, by simpa using hxe⟩
    · by_cases hjk : j = k - 1
      · rw [if_neg hj0, if_pos hjk] at hxe
        refine ⟨1, by omega, ?_⟩
        have hsum : k - 1 + 1 = k := by omega
        simpa [hsum] using hxe
      · rw [if_neg hj0, if_neg hjk] at hxe
        refine ⟨j + 1, by omega, ?_⟩
        have hsum : k - 1 + (j + 1) = k + j := by omega
        simpa [hsum] using hxe
  · rintro ⟨t, ht, hxe⟩
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨0, by omega, ?_⟩
      rw [hv 0 (by omega), if_pos rfl]
      simpa using hxe
    · by_cases ht1 : t = 1
      · subst ht1
        refine ⟨k - 1, by omega, ?_⟩
        rw [hv (k - 1) (by omega), if_neg (by omega), if_pos rfl]
        have hsum : k - 1 + 1 = k := by omega
        simpa [hsum] using hxe
      · have ht2 : 2 ≤ t := by omega
        refine ⟨t - 1, by omega, ?_⟩
        rw [hv (t - 1) (by omega), if_neg (by omega), if_neg (by omega)]
        have h3 : k + (t - 1) = k - 1 + t := by omega
        simpa [h3] using hxe

private lemma c3_edge2_image {α : Type*} [DecidableEq α] (k : ℕ) (hk : 3 ≤ k)
    (H : ℕ → α) :
    (Finset.range k).image
        (fun j => H (c3idx k ((2 * (k - 1) + j) % (3 * (k - 1))))) =
      (Finset.range k).image (fun j => H (rot k j)) := by
  have hv1 : ∀ j < k, c3idx k ((2 * (k - 1) + j) % (3 * (k - 1))) =
      if j = 0 then k else if j = k - 1 then 1 else 2 * k - 1 + j :=
    fun j hj => c3_idx2_val hk hj
  have hv2 : ∀ j < k, rot k j = if j = 0 then 1 else if j = k - 1 then k else j + 2 * (k - 1) + 1 :=
    fun j hj => rot_val hk hj
  ext x
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hxe⟩
    rw [hv1 j hj] at hxe
    by_cases hj0 : j = 0
    · rw [if_pos hj0] at hxe
      refine ⟨k - 1, by omega, ?_⟩
      rw [hv2 (k - 1) (by omega), if_neg (by omega), if_pos rfl]
      exact hxe
    · by_cases hjk : j = k - 1
      · rw [if_neg hj0, if_pos hjk] at hxe
        refine ⟨0, by omega, ?_⟩
        rw [hv2 0 (by omega), if_pos rfl]
        exact hxe
      · rw [if_neg hj0, if_neg hjk] at hxe
        refine ⟨j, hj, ?_⟩
        rw [hv2 j hj, if_neg hj0, if_neg hjk]
        have hsum : j + 2 * (k - 1) + 1 = 2 * k - 1 + j := by omega
        rwa [hsum]
  · rintro ⟨j, hj, hxe⟩
    rw [hv2 j hj] at hxe
    by_cases hj0 : j = 0
    · rw [if_pos hj0] at hxe
      refine ⟨k - 1, by omega, ?_⟩
      rw [hv1 (k - 1) (by omega), if_neg (by omega), if_pos rfl]
      exact hxe
    · by_cases hjk : j = k - 1
      · rw [if_neg hj0, if_pos hjk] at hxe
        refine ⟨0, by omega, ?_⟩
        rw [hv1 0 (by omega), if_pos rfl]
        exact hxe
      · rw [if_neg hj0, if_neg hjk] at hxe
        refine ⟨j, hj, ?_⟩
        rw [hv1 j hj, if_neg hj0, if_neg hjk]
        have hsum : j + 2 * (k - 1) + 1 = 2 * k - 1 + j := by omega
        rwa [hsum] at hxe

-- ============================================================
-- Part C: characterization of rotated edge offsets S and intersections
-- ============================================================

private lemma rot_mem_char {k : ℕ} (hk : 3 ≤ k) {s : ℕ}
    (hs : s ∈ (Finset.range k).image (rot k)) :
    s = 1 ∨ s = k ∨ (2 * k ≤ s ∧ s ≤ 3 * k - 3) := by
  rw [Finset.mem_image] at hs
  rcases hs with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  have hk1 : k - 1 ≠ 0 := by omega
  rw [rot_val hk hj]
  by_cases hj0 : j = 0
  · simp [hj0]
  · by_cases hjk : j = k - 1
    · simp [hjk, hk1]
    · simp [hj0, hjk, hk1]
      omega

private lemma rot_mem_pos {k : ℕ} (hk : 3 ≤ k) {s : ℕ}
    (hs : s ∈ (Finset.range k).image (rot k)) : 1 ≤ s := by
  rcases rot_mem_char hk hs with rfl | rfl | ⟨h1, -⟩ <;> omega

private lemma rot_mem_lt_M {k : ℕ} (hk : 3 ≤ k) {s : ℕ}
    (hs : s ∈ (Finset.range k).image (rot k)) : s < Ms k := by
  rcases rot_mem_char hk hs with rfl | rfl | ⟨h1, h2⟩ <;> unfold Ms <;> omega

private lemma rot_one_mem {k : ℕ} (hk : 3 ≤ k) : 1 ∈ (Finset.range k).image (rot k) := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  rw [rot_val hk (by omega)]
  simp

private lemma rot_k_mem {k : ℕ} (hk : 3 ≤ k) : k ∈ (Finset.range k).image (rot k) := by
  refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [rot_val hk (by omega)]
  have hne : ¬(k - 1 = 0) := by omega
  rw [if_neg hne, if_pos rfl]

private lemma adj_unique {k s t : ℕ} (hk : 3 ≤ k)
    (hs : s ∈ (Finset.range k).image (rot k))
    (ht : t ∈ (Finset.range k).image (rot k))
    (h : s ≡ (k - 1) + t [MOD Ms k]) :
    s = k ∧ t = 1 := by
  have hs' := rot_mem_char hk hs
  have ht' := rot_mem_char hk ht
  have hsp := rot_mem_pos hk hs
  have htp := rot_mem_pos hk ht
  have hlt := rot_mem_lt_M hk hs
  have hlt2 := rot_mem_lt_M hk ht
  have hM : Ms k = (k - 1) * 4 := rfl
  by_cases hcase : (k - 1) + t < Ms k
  · have hmod : s % Ms k = ((k - 1) + t) % Ms k := h
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hcase] at hmod
    rcases hs' with rfl | rfl | ⟨h1, h2⟩ <;>
      rcases ht' with rfl | rfl | ⟨h3, h4⟩ <;> omega
  · have heqM : (k - 1) + t = Ms k := by
      rcases ht' with rfl | rfl | ⟨h3, h4⟩ <;> unfold Ms at hcase ⊢ <;> omega
    have hmod : s % Ms k = ((k - 1) + t) % Ms k := h
    rw [Nat.mod_eq_of_lt hlt, heqM, Nat.mod_self] at hmod
    omega

private lemma opp_ne {k s t : ℕ} (hk : 3 ≤ k)
    (hs : s ∈ (Finset.range k).image (rot k))
    (ht : t ∈ (Finset.range k).image (rot k))
    (h : s ≡ 2 * (k - 1) + t [MOD Ms k]) : False := by
  have hs' := rot_mem_char hk hs
  have ht' := rot_mem_char hk ht
  have hsp := rot_mem_pos hk hs
  have htp := rot_mem_pos hk ht
  have hlt := rot_mem_lt_M hk hs
  have hlt2 := rot_mem_lt_M hk ht
  have hM : Ms k = (k - 1) * 4 := rfl
  have hmod : s % Ms k = (2 * (k - 1) + t) % Ms k := h
  rw [Nat.mod_eq_of_lt hlt] at hmod
  by_cases hcase : 2 * (k - 1) + t < Ms k
  · rw [Nat.mod_eq_of_lt hcase] at hmod
    rcases hs' with rfl | rfl | ⟨h1, h2⟩ <;>
      rcases ht' with rfl | rfl | ⟨h3, h4⟩ <;> omega
  · have hge : Ms k ≤ 2 * (k - 1) + t := by omega
    have hsub : (2 * (k - 1) + t) % Ms k = (2 * (k - 1) + t) - Ms k := by
      rw [Nat.mod_eq_sub_mod hge]
      rw [Nat.mod_eq_of_lt]
      unfold Ms
      rcases ht' with rfl | rfl | ⟨h3, h4⟩ <;> omega
    rw [hsub] at hmod
    rcases hs' with rfl | rfl | ⟨h1, h2⟩ <;>
      rcases ht' with rfl | rfl | ⟨h3, h4⟩ <;> omega

-- ============================================================
-- Part D: rotated edge images, c3 extraction, and transfer
-- ============================================================

private lemma rot_edge_image {α : Type*} [DecidableEq α] (k i : ℕ) (f : ℕ → α) :
    (Finset.range k).image (fun j => f (rot k ((i * (k - 1) + j) % Ms k))) =
      (Finset.range k).image (fun j => f ((i * (k - 1) + rot k j) % Ms k)) := by
  apply Finset.image_congr
  intro j _
  dsimp only
  have h1 : i * (k - 1) + j = j + i * (k - 1) := Nat.add_comm _ _
  rw [h1, rot_shift j i]
  rw [Nat.add_comm (i * (k - 1)) (rot k j)]

private lemma edge_zero_eq {N k : ℕ} (hk : 3 ≤ k) (f : ℕ → Fin N) :
    (Finset.range k).image (fun j => f ((0 * (k - 1) + j) % Ms k)) =
      (Finset.range k).image (fun j => f j) := by
  apply Finset.image_congr
  intro j hj
  simp only [Finset.mem_coe, Finset.mem_range] at hj
  dsimp only
  have h0 : 0 * (k - 1) + j = j := by omega
  rw [h0]
  have hlt : j < Ms k := by unfold Ms; omega
  rw [Nat.mod_eq_of_lt hlt]

private lemma edge_one_eq {N k : ℕ} (hk : 3 ≤ k) (f : ℕ → Fin N) :
    (Finset.range k).image (fun j => f ((1 * (k - 1) + j) % Ms k)) =
      (Finset.range k).image (fun j => f (k - 1 + j)) := by
  apply Finset.image_congr
  intro j hj
  simp only [Finset.mem_coe, Finset.mem_range] at hj
  dsimp only
  have hone : 1 * (k - 1) + j = k - 1 + j := by omega
  rw [hone]
  have hlt : k - 1 + j < Ms k := by unfold Ms; omega
  rw [Nat.mod_eq_of_lt hlt]

private lemma c3_shift_blue {N k : ℕ} (hk : 3 ≤ k) {col : Finset (Fin N) → Bool}
    {f : ℕ → Fin N} (hf : Set.InjOn f (Set.Iio (Ms k)))
    (hcyc : ∀ i < 4, col ((Finset.range k).image (fun j => f ((i * (k - 1) + j) % Ms k))) = false)
    (r : ℕ) (hr : r < 4)
    (hRr : col ((Finset.range k).image
      (fun j => f (rot k ((r * (k - 1) + j) % Ms k)))) = false) :
    HasCycle N k 3 col false := by
  let f' : ℕ → Fin N := fun t => f ((t + r * (k - 1)) % Ms k)
  have hMpos : 0 < Ms k := by unfold Ms; exact Nat.mul_pos (by omega) (by norm_num)
  have hf' : Set.InjOn f' (Set.Iio (Ms k)) := by
    intro t1 ht1 t2 ht2 heq
    dsimp [f'] at heq
    have hm1 : (t1 + r * (k - 1)) % Ms k < Ms k := Nat.mod_lt _ hMpos
    have hm2 : (t2 + r * (k - 1)) % Ms k < Ms k := Nat.mod_lt _ hMpos
    have hft : ((t1 + r * (k - 1)) % Ms k) = ((t2 + r * (k - 1)) % Ms k) :=
      hf (Set.mem_Iio.mpr hm1) (Set.mem_Iio.mpr hm2) heq
    have hcomm1 : r * (k - 1) + t1 = t1 + r * (k - 1) := Nat.add_comm _ _
    have hcomm2 : r * (k - 1) + t2 = t2 + r * (k - 1) := Nat.add_comm _ _
    have hmod : (r * (k - 1) + t1) % Ms k = (r * (k - 1) + t2) % Ms k := by
      rw [hcomm1, hcomm2]; exact hft
    have hmeq' : (r * (k - 1) + t1) ≡ (r * (k - 1) + t2) [MOD Ms k] := hmod
    have hcancel : t1 + r * (k - 1) ≡ t2 + r * (k - 1) [MOD Ms k] := by
      have hc1 : r * (k - 1) + t1 = t1 + r * (k - 1) := Nat.add_comm _ _
      have hc2 : r * (k - 1) + t2 = t2 + r * (k - 1) := Nat.add_comm _ _
      rw [hc1, hc2] at hmeq'
      exact hmeq'
    have hcancel2 : t1 ≡ t2 [MOD Ms k] := Nat.ModEq.add_right_cancel' (r * (k - 1)) hcancel
    exact Nat.ModEq.eq_of_lt_of_lt hcancel2 ht1 ht2
  have hA0' : col ((Finset.range k).image
      (fun j => f' ((0 * (k - 1) + j) % ((k - 1) * 3)))) = false := by
    have hedge : (Finset.range k).image (fun j => f' ((0 * (k - 1) + j) % ((k - 1) * 3))) =
        (Finset.range k).image (fun j => f ((r * (k - 1) + j) % Ms k)) := by
      apply Finset.image_congr
      intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      dsimp only
      have hzero : 0 * (k - 1) + j = j := by omega
      rw [hzero]
      have hlt : j < (k - 1) * 3 := by
          have hring : (k - 1) * 3 = k - 1 + (k - 1) + (k - 1) := by ring
          rw [hring]; omega
      rw [Nat.mod_eq_of_lt hlt]
      dsimp [f']
      congr 1
      have hcomm : j + r * (k - 1) = r * (k - 1) + j := Nat.add_comm _ _
      rw [hcomm]
    rw [hedge]
    exact hcyc r hr
  have hA1' : col ((Finset.range k).image
      (fun j => f' ((1 * (k - 1) + j) % ((k - 1) * 3)))) = false := by
    have hedge : (Finset.range k).image (fun j => f' ((1 * (k - 1) + j) % ((k - 1) * 3))) =
        (Finset.range k).image (fun j => f ((((r + 1) % 4) * (k - 1) + j) % Ms k)) := by
      apply Finset.image_congr
      intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      dsimp only
      have hone : 1 * (k - 1) + j = k - 1 + j := by omega
      rw [hone]
      have hlt : k - 1 + j < (k - 1) * 3 := by
          have hring : (k - 1) * 3 = k - 1 + (k - 1) + (k - 1) := by ring
          rw [hring]; omega
      rw [Nat.mod_eq_of_lt hlt]
      dsimp [f']
      congr 1
      have hr4 : (r + 1) % 4 + 4 * ((r + 1) / 4) = r + 1 := by
        have := Nat.div_add_mod (r + 1) 4
        omega
      have hstep1 : (k - 1 + j) + r * (k - 1) = j + (r + 1) * (k - 1) := by ring
      have hstep2 : (r + 1) * (k - 1) = ((r + 1) % 4) * (k - 1) + ((r + 1) / 4) * Ms k := by
        unfold Ms
        have h1 : (r + 1) * (k - 1) = (((r + 1) % 4) + 4 * ((r + 1) / 4)) * (k - 1) := by
          rw [hr4]
        rw [h1]
        ring
      rw [hstep1, hstep2, ← Nat.add_assoc, Nat.add_mul_mod_self_right]
      congr 1
      ring
    rw [hedge]
    have hrmod : (r + 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    exact hcyc ((r + 1) % 4) hrmod
  have hR0' : col ((Finset.range k).image
      (fun j => f' (rot k ((0 * (k - 1) + j) % Ms k)))) = false := by
    have hedge : (Finset.range k).image (fun j => f' (rot k ((0 * (k - 1) + j) % Ms k))) =
        (Finset.range k).image (fun j => f (rot k ((r * (k - 1) + j) % Ms k))) := by
      apply Finset.image_congr
      intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      dsimp only
      have hzero : 0 * (k - 1) + j = j := by omega
      rw [hzero]
      have hlt : j < Ms k := by unfold Ms; omega
      rw [Nat.mod_eq_of_lt hlt]
      dsimp [f']
      have hcomm : r * (k - 1) + j = j + r * (k - 1) := Nat.add_comm _ _
      rw [hcomm, ← rot_shift j r]
    rw [hedge]
    exact hRr
  have hA0'' : col ((Finset.range k).image (fun j => f' j)) = false := by
    have heq : (Finset.range k).image (fun j => f' ((0 * (k - 1) + j) % ((k - 1) * 3))) =
        (Finset.range k).image (fun j => f' j) := by
      apply Finset.image_congr
      intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      dsimp only
      have hzero : 0 * (k - 1) + j = j := by omega
      rw [hzero]
      have hlt : j < (k - 1) * 3 := by
        have hring : (k - 1) * 3 = k - 1 + (k - 1) + (k - 1) := by ring
        rw [hring]; omega
      rw [Nat.mod_eq_of_lt hlt]
    rw [← heq]
    exact hA0'
  let g : ℕ → Fin N := fun t => f' (c3idx k t)
  refine ⟨g, ?_, ?_⟩
  · intro t1 ht1 t2 ht2 heq
    have h1 : t1 < 3 * (k - 1) := by
      have : (k - 1) * 3 = 3 * (k - 1) := by ring
      rw [← this]; exact ht1
    have h2 : t2 < 3 * (k - 1) := by
      have : (k - 1) * 3 = 3 * (k - 1) := by ring
      rw [← this]; exact ht2
    have hm1 : c3idx k t1 < Ms k := c3idx_lt_M hk h1
    have hm2 : c3idx k t2 < Ms k := c3idx_lt_M hk h2
    have hfeq : f' (c3idx k t1) = f' (c3idx k t2) := heq
    have hceq : c3idx k t1 = c3idx k t2 :=
      hf' (Set.mem_Iio.mpr hm1) (Set.mem_Iio.mpr hm2) hfeq
    exact c3idx_injOn hk (Set.mem_Iio.mpr h1) (Set.mem_Iio.mpr h2) hceq
  · intro i hi
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · have hstep : (Finset.range k).image (fun j => g ((0 * (k - 1) + j) % ((k - 1) * 3))) =
          (Finset.range k).image (fun j => f' (c3idx k j)) := by
        apply Finset.image_congr
        intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        dsimp only
        change f' (c3idx k ((0 * (k - 1) + j) % ((k - 1) * 3))) = f' (c3idx k j)
        have hzero : 0 * (k - 1) + j = j := by omega
        rw [hzero]
        have hlt : j < (k - 1) * 3 := by
          have hring : (k - 1) * 3 = k - 1 + (k - 1) + (k - 1) := by ring
          rw [hring]; omega
        rw [Nat.mod_eq_of_lt hlt]
      rw [hstep]
      have himg : (Finset.range k).image (fun j => f' (c3idx k j)) =
          (Finset.range k).image (fun j => f' j) := by
        have hcomp : (fun j => f' (c3idx k j)) = f' ∘ c3idx k := rfl
        rw [hcomp, ← Finset.image_image, c3_perm_range_k hk]
      rw [himg]
      exact hA0''
    · have hstep : (Finset.range k).image (fun j => g ((1 * (k - 1) + j) % ((k - 1) * 3))) =
          (Finset.range k).image (fun j => f' (c3idx k (k - 1 + j))) := by
        apply Finset.image_congr
        intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        dsimp only
        dsimp [g]
        have hone : 1 * (k - 1) + j = k - 1 + j := by omega
        rw [hone]
        have hlt : k - 1 + j < (k - 1) * 3 := by
          have hring : (k - 1) * 3 = k - 1 + (k - 1) + (k - 1) := by ring
          rw [hring]; omega
        rw [Nat.mod_eq_of_lt hlt]
      rw [hstep]
      rw [c3_edge1_image (α := Fin N) k hk f']
      have hA1rewrite : (Finset.range k).image (fun j => f' (k - 1 + j)) =
          (Finset.range k).image (fun j => f' ((1 * (k - 1) + j) % ((k - 1) * 3))) := by
        apply Finset.image_congr
        intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        dsimp only
        have hone : 1 * (k - 1) + j = k - 1 + j := by omega
        rw [hone]
        have hlt : k - 1 + j < (k - 1) * 3 := by
          have hring : (k - 1) * 3 = k - 1 + (k - 1) + (k - 1) := by ring
          rw [hring]; omega
        rw [Nat.mod_eq_of_lt hlt]
      rw [hA1rewrite]
      exact hA1'
    · have hstep : (Finset.range k).image (fun j => g ((2 * (k - 1) + j) % ((k - 1) * 3))) =
          (Finset.range k).image
            (fun j => f' (c3idx k ((2 * (k - 1) + j) % (3 * (k - 1))))) := by
        apply Finset.image_congr
        intro j _
        dsimp only
        dsimp [g]
        have hmul : (k - 1) * 3 = 3 * (k - 1) := by ring
        rw [hmul]
      rw [hstep]
      rw [c3_edge2_image (α := Fin N) k hk f']
      have hR0rewrite : (Finset.range k).image (fun j => f' (rot k j)) =
          (Finset.range k).image (fun j => f' (rot k ((0 * (k - 1) + j) % Ms k))) := by
        apply Finset.image_congr
        intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        dsimp only
        have hzero : 0 * (k - 1) + j = j := by omega
        rw [hzero]
        have hlt : j < Ms k := by unfold Ms; omega
        rw [Nat.mod_eq_of_lt hlt]
      rw [hR0rewrite]
      exact hR0'

-- ============================================================
-- Part E: upper transfer and lower obstruction
-- ============================================================

private lemma upper_transfer {k : ℕ} (hk : 3 ≤ k)
    (hdiag : RamseyProp k 4 4 ((k - 1) * 4 + 1)) :
    RamseyProp k 4 3 ((k - 1) * 4 + 1) := by
  intro col
  rcases hdiag col with hT | hF
  · exact Or.inl hT
  · rcases hF with ⟨f, hf, hcyc⟩
    have hfk : Set.InjOn f (Set.Iio (Ms k)) := hf
    by_cases hallR : ∀ r < 4,
        col ((Finset.range k).image (fun j => f (rot k ((r * (k - 1) + j) % Ms k)))) = true
    · left
      refine ⟨fun t => f (rot k t), ?_, ?_⟩
      · intro t1 ht1 t2 ht2 heq
        have hrt1 : rot k t1 < Ms k := rot_lt_M k t1 hk
        have hrt2 : rot k t2 < Ms k := rot_lt_M k t2 hk
        have hfeq : f (rot k t1) = f (rot k t2) := heq
        have hreq : rot k t1 = rot k t2 :=
          hfk (Set.mem_Iio.mpr hrt1) (Set.mem_Iio.mpr hrt2) hfeq
        exact rot_injOn hk ht1 ht2 hreq
      · intro i hi
        change col ((Finset.range k).image (fun j => f (rot k ((i * (k - 1) + j) % Ms k)))) = true
        exact hallR i hi
    · right
      have hex : ∃ r < 4, col ((Finset.range k).image (fun j => f (rot k ((r * (k - 1) + j) % Ms k)))) ≠ true := by
        by_contra h
        apply hallR
        intro r hr
        by_contra hne
        exact h ⟨r, hr, hne⟩
      rcases hex with ⟨r, hr, hRne⟩
      have hRfalse : col ((Finset.range k).image (fun j => f (rot k ((r * (k - 1) + j) % Ms k)))) = false := by
        cases h : col ((Finset.range k).image (fun j => f (rot k ((r * (k - 1) + j) % Ms k)))) with
        | true => exact absurd h hRne
        | false => rfl
      exact c3_shift_blue hk hfk hcyc r hr hRfalse

private lemma image_subset_edges {k : ℕ} (hk : 3 ≤ k) {α : Type*} (f : ℕ → α) (v0 : α)
    (hnotv0 : ∀ i < 4, ∀ j < k, f ((i * (k - 1) + j) % Ms k) ≠ v0) :
    ∀ t < Ms k, f t ≠ v0 := by
  intro t ht
  have hk1 : 0 < k - 1 := by omega
  have hM : Ms k = (k - 1) * 4 := rfl
  let i := t / (k - 1)
  let j := t % (k - 1)
  have hi : i < 4 := by
    dsimp [i]
    have : t < (k - 1) * 4 := by rw [← hM]; exact ht
    exact Nat.div_lt_of_lt_mul this
  have hj : j < k := by
    dsimp [j]
    have := Nat.mod_lt t hk1
    omega
  have hrec := Nat.div_add_mod t (k - 1)
  have hrec' : i * (k - 1) + j = t := by
    dsimp [i, j]
    rw [Nat.mul_comm]
    exact hrec
  have htmod : (i * (k - 1) + j) % Ms k = t := by
    rw [hrec']
    exact Nat.mod_eq_of_lt ht
  rw [← htmod]
  exact hnotv0 i hi j hj

private lemma no_red_C4_avoid_zero {N k : ℕ} (hk : 3 ≤ k) (hNpos : 0 < N) (hNle : N ≤ Ms k) :
    let v0 : Fin N := ⟨0, hNpos⟩
    let col : Finset (Fin N) → Bool := fun e => decide (v0 ∉ e)
    ¬ HasCycle N k 4 col true := by
  intro v0 col hcyc
  rcases hcyc with ⟨f, hf, hcol⟩
  have hfk : Set.InjOn f (Set.Iio (Ms k)) := hf
  have hnotv0 : ∀ i < 4, ∀ j < k, f ((i * (k - 1) + j) % Ms k) ≠ v0 := by
    intro i hi j hj heq
    have hmem : v0 ∈ (Finset.range k).image (fun j' => f ((i * (k - 1) + j') % Ms k)) := by
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
      exact heq
    have hc := hcol i hi
    have hnot : v0 ∉ (Finset.range k).image (fun j' => f ((i * (k - 1) + j') % Ms k)) :=
      of_decide_eq_true (by simpa [col, Ms] using hc)
    exact hnot hmem
  have hall : ∀ t < Ms k, f t ≠ v0 := image_subset_edges hk f v0 hnotv0
  have his_image : (Finset.range (Ms k)).image f ⊆ (Finset.univ : Finset (Fin N)).erase v0 := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact hall t ht
  have hcard_img : ((Finset.range (Ms k)).image f).card = Ms k := by
    have hinj : Set.InjOn f ((Finset.range (Ms k) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      exact hfk (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr hb) heq
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle1 : Ms k ≤ (((Finset.univ : Finset (Fin N)).erase v0).card) := by
    rw [← hcard_img]
    exact Finset.card_le_card his_image
  have hcard_erase : ((Finset.univ : Finset (Fin N)).erase v0).card = N - 1 := by
    have hmemuniv : v0 ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ v0
    rw [Finset.card_erase_of_mem hmemuniv, Finset.card_univ, Fintype.card_fin]
  rw [hcard_erase] at hle1
  omega

private lemma no_blue_C3_containing_zero {N k : ℕ} (hk : 3 ≤ k) (hNpos : 0 < N) :
    let v0 : Fin N := ⟨0, hNpos⟩
    let col : Finset (Fin N) → Bool := fun e => decide (v0 ∉ e)
    ¬ HasCycle N k 3 col false := by
  intro v0 col hcyc
  rcases hcyc with ⟨g, hg, hcol⟩
  have hmem : ∀ i < 3, ∃ j < k, g ((i * (k - 1) + j) % ((k - 1) * 3)) = v0 := by
    intro i hi
    have hc := hcol i hi
    have hnot : ¬(v0 ∉ (Finset.range k).image
        (fun j => g ((i * (k - 1) + j) % ((k - 1) * 3)))) :=
      of_decide_eq_false (by simpa [col] using hc)
    have hmem' : v0 ∈ (Finset.range k).image
        (fun j => g ((i * (k - 1) + j) % ((k - 1) * 3))) := by
      by_contra h
      exact hnot h
    rw [Finset.mem_image] at hmem'
    rcases hmem' with ⟨j, hj, heq⟩
    rw [Finset.mem_range] at hj
    exact ⟨j, hj, heq⟩
  rcases hmem 0 (by norm_num) with ⟨j0, hj0, hg0⟩
  rcases hmem 1 (by norm_num) with ⟨j1, hj1, hg1⟩
  rcases hmem 2 (by norm_num) with ⟨j2, hj2, hg2⟩
  let t0 := (0 * (k - 1) + j0) % ((k - 1) * 3)
  let t1 := (1 * (k - 1) + j1) % ((k - 1) * 3)
  let t2 := (2 * (k - 1) + j2) % ((k - 1) * 3)
  have ht0lt : t0 < (k - 1) * 3 := Nat.mod_lt _ (by omega)
  have ht1lt : t1 < (k - 1) * 3 := Nat.mod_lt _ (by omega)
  have ht2lt : t2 < (k - 1) * 3 := Nat.mod_lt _ (by omega)
  have hg01 : t0 = t1 := by
    have hg01eq : g t0 = g t1 := by
      dsimp [t0, t1]; rw [hg0, hg1]
    exact hg (Set.mem_Iio.mpr ht0lt) (Set.mem_Iio.mpr ht1lt) hg01eq
  have hg12 : t1 = t2 := by
    have hg12eq : g t1 = g t2 := by
      dsimp [t1, t2]; rw [hg1, hg2]
    exact hg (Set.mem_Iio.mpr ht1lt) (Set.mem_Iio.mpr ht2lt) hg12eq
  have hk3 : (k - 1) * 3 = k - 1 + (k - 1) + (k - 1) := by ring
  have ht0val : t0 = j0 := by
    dsimp [t0]
    have h0 : 0 * (k - 1) + j0 = j0 := by omega
    rw [h0]
    apply Nat.mod_eq_of_lt
    rw [hk3]; omega
  have ht1val : t1 = k - 1 + j1 := by
    dsimp [t1]
    have h2 : 1 * (k - 1) + j1 = k - 1 + j1 := by omega
    rw [h2]
    apply Nat.mod_eq_of_lt
    rw [hk3]; omega
  have hj0eq : j0 = k - 1 + j1 := by
    rw [← ht0val, ← ht1val]
    exact hg01
  have hj1zero : j1 = 0 := by omega
  have ht1eq : t1 = k - 1 := by
    rw [ht1val, hj1zero]
    omega
  have ht2eq : t2 ≠ k - 1 := by
    dsimp [t2]
    by_cases hj2k : j2 = k - 1
    · rw [hj2k]
      have hsum : 2 * (k - 1) + (k - 1) = (k - 1) * 3 := by ring
      rw [hsum, Nat.mod_self]
      omega
    · have h2lt : 2 * (k - 1) + j2 < (k - 1) * 3 := by
        rw [hk3]; omega
      rw [Nat.mod_eq_of_lt h2lt]
      omega
  exact ht2eq (hg12.symm.trans ht1eq)

private lemma lower_bounds {k : ℕ} (hk : 3 ≤ k) :
    ∀ N, N < (k - 1) * 4 + 1 → ¬ RamseyProp k 4 3 N := by
  intro N hN hr
  by_cases hN0 : N = 0
  · subst hN0
    rcases hr (fun _ => true) with hT | hF
    · rcases hT with ⟨f, hf, hcol⟩
      exact Fin.elim0 (f 0)
    · rcases hF with ⟨g, hg, hcol⟩
      exact Fin.elim0 (g 0)
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hNle : N ≤ Ms k := by
      unfold Ms
      omega
    let v0 : Fin N := ⟨0, hNpos⟩
    let col : Finset (Fin N) → Bool := fun e => decide (v0 ∉ e)
    rcases hr col with hT | hF
    · exact no_red_C4_avoid_zero hk hNpos hNle hT
    · exact no_blue_C3_containing_zero hk hNpos hF

end OMA.Proof_arxiv_1806_07720_R1_H2_R2_H2

theorem OMA.solution : OMA.R_arxiv_1806_07720_R1_H2_R2.H2 := by
  intro k hk hdiag
  constructor
  · exact OMA.Proof_arxiv_1806_07720_R1_H2_R2_H2.upper_transfer hk hdiag
  · intro N hN
    by_contra hlt
    exact OMA.Proof_arxiv_1806_07720_R1_H2_R2_H2.lower_bounds hk N (by omega) hN
