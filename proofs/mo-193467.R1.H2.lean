import OMAReductions.R_mo_193467_R1

-- Step mo-193467.R1.H2: hypothesis H2 of reduction mo-193467.R1
-- Credit: @bigfish170

open Matrix Finset OMA.S_mo_193467

namespace Mo193467H2

abbrev M3 := Mat 3

noncomputable def Mmat (O : unitary M3) : M3 :=
  ((O : M3) * diagonal leftSpec * (O : M3)ᵀ) * diagonal rightSpec

lemma antitone_leftSpec : Antitone leftSpec := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [leftSpec] <;> norm_num

lemma antitone_rightSpec : Antitone rightSpec := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rightSpec] <;> norm_num

lemma antitone_productSpec : Antitone productSpec := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [productSpec] <;> norm_num

lemma pos_leftSpec : ∀ i, 0 < leftSpec i := by
  intro i; fin_cases i <;> norm_num [leftSpec]

lemma pos_rightSpec : ∀ i, 0 < rightSpec i := by
  intro i; fin_cases i <;> norm_num [rightSpec]

lemma pos_productSpec : ∀ i, 0 < productSpec i := by
  intro i; fin_cases i <;> norm_num [productSpec]

/-- Entrywise identity `opposite leftSpec rightSpec = ![9, 3, 4]`. -/
lemma opp_eq (i : Fin 3) : opposite leftSpec rightSpec i = ![9, 3, 4] i := by
  fin_cases i <;> simp [opposite, leftSpec, rightSpec]

lemma sum_opp_subset (S : Finset (Fin 3)) :
    ∑ i ∈ S, opposite leftSpec rightSpec i = ∑ i ∈ S, ![9, 3, 4] i := by
  refine Finset.sum_congr rfl ?_
  intro i _; exact opp_eq i

lemma prod_opp_subset (S : Finset (Fin 3)) :
    ∏ i ∈ S, opposite leftSpec rightSpec i = ∏ i ∈ S, ![9, 3, 4] i := by
  refine Finset.prod_congr rfl ?_
  intro i _; exact opp_eq i

lemma prefixSum_p0 : prefixSum productSpec 0 = 0 := by simp [prefixSum]
lemma prefixSum_p1 : prefixSum productSpec 1 = 12 := by
  unfold prefixSum
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [productSpec]
lemma prefixSum_p2 : prefixSum productSpec 2 = 18 := by
  unfold prefixSum
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [productSpec]
  norm_num
lemma prefixSum_p3 : prefixSum productSpec 3 = 39/2 := by
  unfold prefixSum
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [productSpec]
  norm_num

lemma prefixSum_a0 : prefixSum (aligned leftSpec rightSpec) 0 = 0 := by simp [prefixSum]
lemma prefixSum_a1 : prefixSum (aligned leftSpec rightSpec) 1 = 36 := by
  unfold prefixSum
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [aligned, leftSpec, rightSpec]
  norm_num
lemma prefixSum_a2 : prefixSum (aligned leftSpec rightSpec) 2 = 39 := by
  unfold prefixSum
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [aligned, leftSpec, rightSpec]
  norm_num
lemma prefixSum_a3 : prefixSum (aligned leftSpec rightSpec) 3 = 40 := by
  unfold prefixSum
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [aligned, leftSpec, rightSpec]
  norm_num

lemma prefixSum_ge3 (x : Vec 3) (k : ℕ) (hk : 3 ≤ k) : prefixSum x k = prefixSum x 3 := by
  unfold prefixSum
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : i.val < 3 := i.isLt
  constructor <;> intro h <;> omega

lemma weak_lhs (S : Finset (Fin 3)) :
    (∑ i ∈ S, opposite leftSpec rightSpec i) ≤ prefixSum productSpec S.card := by
  rw [sum_opp_subset]
  have hcard : S.card ≤ 3 := by simpa using Finset.card_le_univ S
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0, prefixSum_p0]
    simp [Finset.card_eq_zero.mp h0]
  · rw [h1, prefixSum_p1]
    rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨a, rfl⟩
    simp only [Finset.sum_singleton]
    fin_cases a <;> simp <;> norm_num
  · rw [h2, prefixSum_p2]
    rw [Finset.card_eq_two] at h2
    rcases h2 with ⟨x, y, hxy, rfl⟩
    have hx := x.isLt; have hy := y.isLt
    fin_cases x <;> fin_cases y <;> simp_all <;> norm_num
  · rw [h3, prefixSum_p3]
    have huniv : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using h3
    subst huniv
    simp [Fin.sum_univ_three]
    norm_num

lemma weak_rhs (k : ℕ) :
    prefixSum productSpec k ≤ prefixSum (aligned leftSpec rightSpec) k := by
  by_cases hk : k ≤ 3
  · interval_cases k
    · rw [prefixSum_p0, prefixSum_a0]
    · rw [prefixSum_p1, prefixSum_a1]; norm_num
    · rw [prefixSum_p2, prefixSum_a2]; norm_num
    · rw [prefixSum_p3, prefixSum_a3]; norm_num
  · have hk3 : 3 ≤ k := by omega
    rw [prefixSum_ge3 productSpec k hk3, prefixSum_ge3 (aligned leftSpec rightSpec) k hk3,
      prefixSum_p3, prefixSum_a3]
    norm_num

lemma weakBounds_proof : weakBounds leftSpec rightSpec productSpec :=
  ⟨weak_lhs, weak_rhs⟩

lemma prefixProd_p0 : prefixProd productSpec 0 = 1 := by simp [prefixProd]
lemma prefixProd_p1 : prefixProd productSpec 1 = 12 := by
  unfold prefixProd
  rw [Finset.prod_filter, Fin.prod_univ_three]
  simp [productSpec]
lemma prefixProd_p2 : prefixProd productSpec 2 = 72 := by
  unfold prefixProd
  rw [Finset.prod_filter, Fin.prod_univ_three]
  simp [productSpec]
  norm_num
lemma prefixProd_p3 : prefixProd productSpec 3 = 108 := by
  unfold prefixProd
  rw [Finset.prod_filter, Fin.prod_univ_three]
  simp [productSpec]
  norm_num

lemma prefixProd_a0 : prefixProd (aligned leftSpec rightSpec) 0 = 1 := by simp [prefixProd]
lemma prefixProd_a1 : prefixProd (aligned leftSpec rightSpec) 1 = 36 := by
  unfold prefixProd
  rw [Finset.prod_filter, Fin.prod_univ_three]
  simp [aligned, leftSpec, rightSpec]
  norm_num
lemma prefixProd_a2 : prefixProd (aligned leftSpec rightSpec) 2 = 108 := by
  unfold prefixProd
  rw [Finset.prod_filter, Fin.prod_univ_three]
  simp [aligned, leftSpec, rightSpec]
  norm_num
lemma prefixProd_a3 : prefixProd (aligned leftSpec rightSpec) 3 = 108 := by
  unfold prefixProd
  rw [Finset.prod_filter, Fin.prod_univ_three]
  simp [aligned, leftSpec, rightSpec]
  norm_num

lemma prefixProd_ge3 (x : Vec 3) (k : ℕ) (hk : 3 ≤ k) :
    prefixProd x k = prefixProd x 3 := by
  unfold prefixProd
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : i.val < 3 := i.isLt
  constructor <;> intro h <;> omega

lemma log_lhs (S : Finset (Fin 3)) :
    (∏ i ∈ S, opposite leftSpec rightSpec i) ≤ prefixProd productSpec S.card := by
  rw [prod_opp_subset]
  have hcard : S.card ≤ 3 := by simpa using Finset.card_le_univ S
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0, prefixProd_p0]
    simp [Finset.card_eq_zero.mp h0]
  · rw [h1, prefixProd_p1]
    rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨a, rfl⟩
    simp only [Finset.prod_singleton]
    fin_cases a <;> simp <;> norm_num
  · rw [h2, prefixProd_p2]
    rw [Finset.card_eq_two] at h2
    rcases h2 with ⟨x, y, hxy, rfl⟩
    have hx := x.isLt; have hy := y.isLt
    fin_cases x <;> fin_cases y <;> simp_all <;> norm_num
  · rw [h3, prefixProd_p3]
    have huniv : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using h3
    subst huniv
    simp [Fin.prod_univ_three]
    norm_num

lemma log_rhs (k : ℕ) :
    prefixProd productSpec k ≤ prefixProd (aligned leftSpec rightSpec) k := by
  by_cases hk : k ≤ 3
  · interval_cases k
    · rw [prefixProd_p0, prefixProd_a0]
    · rw [prefixProd_p1, prefixProd_a1]; norm_num
    · rw [prefixProd_p2, prefixProd_a2]; norm_num
    · rw [prefixProd_p3, prefixProd_a3]
  · have hk3 : 3 ≤ k := by omega
    rw [prefixProd_ge3 productSpec k hk3, prefixProd_ge3 (aligned leftSpec rightSpec) k hk3,
      prefixProd_p3, prefixProd_a3]

lemma log_eq :
    (∏ i, productSpec i) = ∏ i, aligned leftSpec rightSpec i := by
  simp [Fin.prod_univ_three, productSpec, aligned, leftSpec, rightSpec]
  norm_num

lemma logBounds_proof : logBounds leftSpec rightSpec productSpec :=
  ⟨log_lhs, log_rhs, log_eq⟩

lemma star_eq_transpose3 (M : M3) : star M = Mᵀ := by
  rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

lemma mul_star3 (O : unitary M3) : (O : M3) * (O : M3)ᵀ = 1 := by
  have h := O.2.2
  rwa [star_eq_transpose3] at h

lemma star_mul3 (O : unitary M3) : (O : M3)ᵀ * (O : M3) = 1 := by
  have h := O.2.1
  rwa [star_eq_transpose3] at h

lemma ortho_rows (O : unitary M3) (i j : Fin 3) :
    O.1 i 0 * O.1 j 0 + O.1 i 1 * O.1 j 1 + O.1 i 2 * O.1 j 2 =
      if i = j then 1 else 0 := by
  have h := congrArg (fun M : M3 => M i j) (mul_star3 O)
  simp [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
  exact h

lemma A_entry (O : unitary M3) (i j : Fin 3) :
    ((O : M3) * diagonal leftSpec * (O : M3)ᵀ) i j =
      (if i = j then (1 : ℝ) else 0) + 8 * O.1 i 0 * O.1 j 0 := by
  have h : ((O : M3) * diagonal leftSpec * (O : M3)ᵀ) i j =
      O.1 i 0 * leftSpec 0 * O.1 j 0 +
      O.1 i 1 * leftSpec 1 * O.1 j 1 +
      O.1 i 2 * leftSpec 2 * O.1 j 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply]
  rw [h]
  have hor := ortho_rows O i j
  rw [show leftSpec 0 = 9 by rfl, show leftSpec 1 = 1 by rfl, show leftSpec 2 = 1 by rfl]
  nlinarith [hor]

lemma M_entry (O : unitary M3) (i j : Fin 3) :
    Mmat O i j = ((if i = j then (1 : ℝ) else 0) + 8 * O.1 i 0 * O.1 j 0) * rightSpec j := by
  have h1 : Mmat O i j =
      (((O : M3) * diagonal leftSpec * (O : M3)ᵀ) i j) * rightSpec j := by
    simp [Mmat, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply]
  rw [h1, A_entry]

lemma det_t_sub_3x3 (t : ℝ) (M : M3) :
    (t • (1 : M3) - M).det =
      (t - M 0 0) * (t - M 1 1) * (t - M 2 2)
      - (t - M 0 0) * (0 - M 1 2) * (0 - M 2 1)
      - (0 - M 0 1) * (0 - M 1 0) * (t - M 2 2)
      + (0 - M 0 1) * (0 - M 1 2) * (0 - M 2 0)
      + (0 - M 0 2) * (0 - M 1 0) * (0 - M 2 1)
      - (0 - M 0 2) * (t - M 1 1) * (0 - M 2 0) := by
  rw [det_fin_three]
  simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

lemma unit_col_norm (O : unitary M3) :
    O.1 0 0 * O.1 0 0 + O.1 1 0 * O.1 1 0 + O.1 2 0 * O.1 2 0 = 1 := by
  have h := congrArg (fun M : M3 => M 0 0) (star_mul3 O)
  simp [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] at h
  nlinarith [h]

lemma M00 (O : unitary M3) : Mmat O 0 0 = 4 + 32 * O.1 0 0 * O.1 0 0 := by
  rw [M_entry]; simp [rightSpec]; ring
lemma M01 (O : unitary M3) : Mmat O 0 1 = 24 * O.1 0 0 * O.1 1 0 := by
  rw [M_entry]; simp [rightSpec]; ring
lemma M02 (O : unitary M3) : Mmat O 0 2 = 8 * O.1 0 0 * O.1 2 0 := by
  rw [M_entry]; simp [rightSpec]
lemma M10 (O : unitary M3) : Mmat O 1 0 = 32 * O.1 1 0 * O.1 0 0 := by
  rw [M_entry]; simp [rightSpec]; ring
lemma M11 (O : unitary M3) : Mmat O 1 1 = 3 + 24 * O.1 1 0 * O.1 1 0 := by
  rw [M_entry]; simp [rightSpec]; ring
lemma M12 (O : unitary M3) : Mmat O 1 2 = 8 * O.1 1 0 * O.1 2 0 := by
  rw [M_entry]; simp [rightSpec]
lemma M20 (O : unitary M3) : Mmat O 2 0 = 32 * O.1 2 0 * O.1 0 0 := by
  rw [M_entry]; simp [rightSpec]; ring
lemma M21 (O : unitary M3) : Mmat O 2 1 = 24 * O.1 2 0 * O.1 1 0 := by
  rw [M_entry]; simp [rightSpec]; ring
lemma M22 (O : unitary M3) : Mmat O 2 2 = 1 + 8 * O.1 2 0 * O.1 2 0 := by
  rw [M_entry]; simp [rightSpec]

lemma det_M_at_1 (O : unitary M3) :
    ((1 : ℝ) • (1 : M3) - Mmat O).det = -48 * (O.1 2 0 * O.1 2 0) := by
  rw [det_t_sub_3x3]
  simp only [M00, M01, M02, M10, M11, M12, M20, M21, M22]
  ring

lemma det_M_at_3 (O : unitary M3) :
    ((3 : ℝ) • (1 : M3) - Mmat O).det = 48 * (O.1 1 0 * O.1 1 0) := by
  rw [det_t_sub_3x3]
  simp only [M00, M01, M02, M10, M11, M12, M20, M21, M22]
  ring

lemma not_realizes : ¬ realizes leftSpec rightSpec productSpec := by
  rintro ⟨O, hO⟩
  have h1 : ((1 : ℝ) • (1 : M3) - Mmat O).det = ∏ i, (1 - productSpec i) := hO 1
  have h3 : ((3 : ℝ) • (1 : M3) - Mmat O).det = ∏ i, (3 - productSpec i) := hO 3
  rw [det_M_at_1 O] at h1
  rw [det_M_at_3 O] at h3
  have e1 : (∏ i, (1 - productSpec i)) = -55 / 2 := by
    simp [productSpec, Fin.prod_univ_three]
    norm_num
  have e3 : (∏ i, (3 - productSpec i)) = 81 / 2 := by
    simp [productSpec, Fin.prod_univ_three]
    norm_num
  rw [e1] at h1
  rw [e3] at h3
  have u := unit_col_norm O
  have u1 : O.1 1 0 * O.1 1 0 = 27 / 32 := by linarith
  have u2 : O.1 2 0 * O.1 2 0 = 55 / 96 := by linarith
  have nonneg : 0 ≤ O.1 0 0 * O.1 0 0 := mul_self_nonneg _
  linarith

end Mo193467H2

theorem OMA.solution : OMA.R_mo_193467_R1.H2 := by
  exact ⟨Mo193467H2.antitone_leftSpec, Mo193467H2.antitone_rightSpec,
    Mo193467H2.antitone_productSpec, Mo193467H2.pos_leftSpec,
    Mo193467H2.pos_rightSpec, Mo193467H2.pos_productSpec,
    Mo193467H2.weakBounds_proof, Mo193467H2.logBounds_proof,
    Mo193467H2.not_realizes⟩
