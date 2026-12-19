import OMAReductions.R_mo_193467_R1

-- Step mo-193467.R1.H3: hypothesis H3 of reduction mo-193467.R1
-- Credit: @bigfish170
-- H3 := (∀ (a b c : Vec 2), Antitone a → Antitone b → (realizes a b c ↔ c 0*c 1=(a 0*a 1)*(b 0*b 1) ∧ a 0*b 1+a 1*b 0 ≤ c 0+c 1 ∧ c 0+c 1 ≤ a 0*b 0+a 1*b 1))

namespace MO193467H3

open Matrix Finset OMA.S_mo_193467 OMA.R_mo_193467_R1

abbrev M2 := Mat 2

noncomputable def rotMat (s : ℝ) : M2 :=
  !![Real.sqrt (1 - s), -Real.sqrt s; Real.sqrt s, Real.sqrt (1 - s)]

lemma star_eq_transpose (M : M2) : star M = Mᵀ := by
  rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

lemma det_t_sub_2x2 (t : ℝ) (M : M2) :
    (t • (1 : M2) - M).det = t ^ 2 - (M 0 0 + M 1 1) * t + M.det := by
  rw [det_fin_two, det_fin_two]
  simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma quad_coeff_eq (tr d c0 c1 : ℝ) :
    (∀ t : ℝ, t ^ 2 - tr * t + d = (t - c0) * (t - c1)) ↔ tr = c0 + c1 ∧ d = c0 * c1 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩ t
    ring

lemma det_diag_2x2 (a : Vec 2) : (diagonal a).det = a 0 * a 1 := by
  rw [det_diagonal, Fin.prod_univ_two]

lemma mul_star_eq_one (O : unitary M2) : (O : M2) * (O : M2)ᵀ = 1 := by
  have h := O.2.2
  rw [star_eq_transpose] at h
  exact h

lemma star_mul_eq_one (O : unitary M2) : (O : M2)ᵀ * (O : M2) = 1 := by
  have h := O.2.1
  rw [star_eq_transpose] at h
  exact h

lemma det_conj_diag (O : unitary M2) (a b : Vec 2) :
    (((O : M2) * diagonal a * (O : M2)ᵀ) * diagonal b).det = (a 0 * a 1) * (b 0 * b 1) := by
  have hO := mul_star_eq_one O
  have hdetO : (O : M2).det * (O : M2).det = 1 := by
    have h2 : (O : M2).det * (O : M2)ᵀ.det = 1 := by rw [← det_mul, hO, det_one]
    rwa [det_transpose] at h2
  rw [det_mul, det_mul, det_mul, det_transpose, det_diag_2x2, det_diag_2x2]
  linear_combination (a 0 * a 1 * b 0 * b 1) * hdetO

lemma row0_norm (O : unitary M2) :
    (O : M2) 0 0 * (O : M2) 0 0 + (O : M2) 0 1 * (O : M2) 0 1 = 1 := by
  have h00 : ((O : M2) * (O : M2)ᵀ) 0 0 = (1 : M2) 0 0 := by rw [mul_star_eq_one O]
  simp [mul_apply, transpose_apply, Fin.sum_univ_two] at h00
  linarith

lemma col0_norm (O : unitary M2) :
    (O : M2) 0 0 * (O : M2) 0 0 + (O : M2) 1 0 * (O : M2) 1 0 = 1 := by
  have h00 : ((O : M2)ᵀ * (O : M2)) 0 0 = (1 : M2) 0 0 := by rw [star_mul_eq_one O]
  simp [mul_apply, transpose_apply, Fin.sum_univ_two] at h00
  linarith

lemma col1_norm (O : unitary M2) :
    (O : M2) 0 1 * (O : M2) 0 1 + (O : M2) 1 1 * (O : M2) 1 1 = 1 := by
  have h11 : ((O : M2)ᵀ * (O : M2)) 1 1 = (1 : M2) 1 1 := by rw [star_mul_eq_one O]
  simp [mul_apply, transpose_apply, Fin.sum_univ_two] at h11
  linarith

lemma sq_eq_sq_col0 (O : unitary M2) :
    (O : M2) 1 1 * (O : M2) 1 1 = (O : M2) 0 0 * (O : M2) 0 0 := by
  have hrow := row0_norm O
  have hcol := col1_norm O
  nlinarith [hrow, hcol]

lemma sq_eq_sq_col1 (O : unitary M2) :
    (O : M2) 1 0 * (O : M2) 1 0 = (O : M2) 0 1 * (O : M2) 0 1 := by
  have hrow := row0_norm O
  have hcol := col0_norm O
  nlinarith [hrow, hcol]

lemma unitary_00_sq_le_one (O : unitary M2) :
    0 ≤ (O : M2) 0 0 * (O : M2) 0 0 ∧ (O : M2) 0 0 * (O : M2) 0 0 ≤ 1 := by
  have hrow := row0_norm O
  constructor <;> nlinarith [sq_nonneg ((O : M2) 0 1)]

lemma conj_diag_entries (O : M2) (a : Vec 2) :
    (O * diagonal a * Oᵀ) 0 0 = O 0 0 * O 0 0 * a 0 + O 0 1 * O 0 1 * a 1 ∧
    (O * diagonal a * Oᵀ) 1 1 = O 1 0 * O 1 0 * a 0 + O 1 1 * O 1 1 * a 1 := by
  constructor
  · simp [mul_apply, diagonal_apply, Fin.sum_univ_two]
    ring
  · simp [mul_apply, diagonal_apply, Fin.sum_univ_two]
    ring

lemma trace_conj_diag (O : unitary M2) (a b : Vec 2) :
    (((O : M2) * diagonal a * (O : M2)ᵀ) * diagonal b) 0 0 +
    (((O : M2) * diagonal a * (O : M2)ᵀ) * diagonal b) 1 1 =
    (a 0 * b 0 + a 1 * b 1) * ((O : M2) 0 0 * (O : M2) 0 0) +
    (a 0 * b 1 + a 1 * b 0) * ((O : M2) 0 1 * (O : M2) 0 1) := by
  have h11 := sq_eq_sq_col0 O
  have h10 := sq_eq_sq_col1 O
  rcases conj_diag_entries (O : M2) a with ⟨h0, h1⟩
  have hsum : (((O : M2) * diagonal a * (O : M2)ᵀ) * diagonal b) 0 0 +
      (((O : M2) * diagonal a * (O : M2)ᵀ) * diagonal b) 1 1 =
      ((O : M2) * diagonal a * (O : M2)ᵀ) 0 0 * b 0 +
      ((O : M2) * diagonal a * (O : M2)ᵀ) 1 1 * b 1 := by
    simp [mul_apply, diagonal_apply, Fin.sum_univ_two]
  rw [hsum, h0, h1]
  linear_combination a 0 * b 1 * h10 + a 1 * b 1 * h11

lemma rot_mem_unitary (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    rotMat s ∈ unitary M2 := by
  have hsq1 : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
      nlinarith [hsq1, hsq2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
      nlinarith [hsq1, hsq2]

lemma rot_conj_diag_entries (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (a : Vec 2) :
    (rotMat s * diagonal a * (rotMat s)ᵀ) 0 0 = a 0 * (1 - s) + a 1 * s ∧
    (rotMat s * diagonal a * (rotMat s)ᵀ) 1 1 = a 0 * s + a 1 * (1 - s) := by
  have hsq1 : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  rcases conj_diag_entries (rotMat s) a with ⟨h0, h1⟩
  constructor
  · rw [h0]
    simp [rotMat]
    linear_combination a 0 * hsq1 + a 1 * hsq2
  · rw [h1]
    simp [rotMat]
    linear_combination a 0 * hsq2 + a 1 * hsq1

lemma rot_trace_eq (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (a b : Vec 2) :
    (rotMat s * diagonal a * (rotMat s)ᵀ * diagonal b) 0 0 +
    (rotMat s * diagonal a * (rotMat s)ᵀ * diagonal b) 1 1 =
    (a 0 * b 0 + a 1 * b 1) * (1 - s) + (a 0 * b 1 + a 1 * b 0) * s := by
  have he := rot_conj_diag_entries s hs0 hs1 a
  have hsum : (rotMat s * diagonal a * (rotMat s)ᵀ * diagonal b) 0 0 +
      (rotMat s * diagonal a * (rotMat s)ᵀ * diagonal b) 1 1 =
      (rotMat s * diagonal a * (rotMat s)ᵀ) 0 0 * b 0 +
      (rotMat s * diagonal a * (rotMat s)ᵀ) 1 1 * b 1 := by
    simp [mul_apply, diagonal_apply, Fin.sum_univ_two]
  rw [hsum, he.1, he.2]
  ring

lemma rot_det (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (rotMat s).det * (rotMat s).det = 1 := by
  have hsq1 : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  rw [det_fin_two]
  simp [rotMat]
  nlinarith [hsq1, hsq2]

lemma realizes_forward (a b c : Vec 2) (ha : Antitone a) (hb : Antitone b)
    (h : realizes a b c) :
    c 0 * c 1 = (a 0 * a 1) * (b 0 * b 1) ∧
    a 0 * b 1 + a 1 * b 0 ≤ c 0 + c 1 ∧ c 0 + c 1 ≤ a 0 * b 0 + a 1 * b 1 := by
  have ha1 : a 1 ≤ a 0 := ha (by decide : (0 : Fin 2) ≤ 1)
  have hb1 : b 1 ≤ b 0 := hb (by decide : (0 : Fin 2) ≤ 1)
  have hprod : 0 ≤ (a 0 - a 1) * (b 0 - b 1) :=
    mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
  rcases h with ⟨O, hO⟩
  set M : M2 := ((O : M2) * diagonal a * (O : M2)ᵀ) * diagonal b
  have hMdet : M.det = (a 0 * a 1) * (b 0 * b 1) := det_conj_diag O a b
  have hquad : ∀ t : ℝ, t ^ 2 - (M 0 0 + M 1 1) * t + M.det = (t - c 0) * (t - c 1) := by
    intro t
    rw [← det_t_sub_2x2]
    rw [hO t, Fin.prod_univ_two]
  have hcoeff := (quad_coeff_eq (M 0 0 + M 1 1) M.det (c 0) (c 1)).mp hquad
  have hs := unitary_00_sq_le_one O
  have htr : M 0 0 + M 1 1 =
      (a 0 * b 0 + a 1 * b 1) * ((O : M2) 0 0 * (O : M2) 0 0) +
      (a 0 * b 1 + a 1 * b 0) * ((O : M2) 0 1 * (O : M2) 0 1) := trace_conj_diag O a b
  have hrow := row0_norm O
  set x := (O : M2) 0 0 * (O : M2) 0 0
  set y := (O : M2) 0 1 * (O : M2) 0 1
  have hx0 : 0 ≤ x := mul_self_nonneg ((O : M2) 0 0)
  have hxy : x + y = 1 := hrow
  have hD : 0 ≤ (a 0 * b 0 + a 1 * b 1) - (a 0 * b 1 + a 1 * b 0) := by linarith [hprod]
  have hlin : (a 0 * b 0 + a 1 * b 1) * x + (a 0 * b 1 + a 1 * b 0) * y =
      (a 0 * b 1 + a 1 * b 0) + ((a 0 * b 0 + a 1 * b 1) - (a 0 * b 1 + a 1 * b 0)) * x := by
    linear_combination (a 0 * b 1 + a 1 * b 0) * hxy
  have hlow := mul_nonneg hD hx0
  have hhigh := mul_le_mul_of_nonneg_left hs.2 hD
  refine ⟨?_, ?_, ?_⟩
  · exact hcoeff.2.symm.trans hMdet
  · rw [← hcoeff.1, htr]
    linarith [hlin, hlow]
  · rw [← hcoeff.1, htr]
    linarith [hlin, hhigh]

lemma realizes_backward (a b c : Vec 2) (ha : Antitone a) (hb : Antitone b)
    (h1 : c 0 * c 1 = (a 0 * a 1) * (b 0 * b 1))
    (h2 : a 0 * b 1 + a 1 * b 0 ≤ c 0 + c 1)
    (h3 : c 0 + c 1 ≤ a 0 * b 0 + a 1 * b 1) :
    realizes a b c := by
  have ha1 : a 1 ≤ a 0 := ha (by decide : (0 : Fin 2) ≤ 1)
  have hb1 : b 1 ≤ b 0 := hb (by decide : (0 : Fin 2) ≤ 1)
  have hprod : 0 ≤ (a 0 - a 1) * (b 0 - b 1) :=
    mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
  set T0 := a 0 * b 0 + a 1 * b 1
  set T1 := a 0 * b 1 + a 1 * b 0
  have hT : T1 ≤ T0 := by nlinarith [hprod]
  let s : ℝ := if T0 = T1 then 0 else (T0 - (c 0 + c 1)) / (T0 - T1)
  have hs0 : 0 ≤ s := by
    simp only [s]
    split_ifs with hfull
    · norm_num
    · have hpos : 0 < T0 - T1 := sub_pos.mpr (lt_of_le_of_ne hT (Ne.symm hfull))
      exact div_nonneg (by linarith) (by linarith)
  have hs1 : s ≤ 1 := by
    simp only [s]
    split_ifs with hfull
    · norm_num
    · have hpos : 0 < T0 - T1 := sub_pos.mpr (lt_of_le_of_ne hT (Ne.symm hfull))
      rw [div_le_one hpos]
      linarith
  have htrace : T0 * (1 - s) + T1 * s = c 0 + c 1 := by
    simp only [s]
    split_ifs with hfull
    · have : T1 = T0 := hfull.symm
      rw [this]
      linarith
    · have hne : T0 - T1 ≠ 0 := sub_ne_zero.mpr hfull
      field_simp
      ring
  refine ⟨⟨rotMat s, rot_mem_unitary s hs0 hs1⟩, ?_⟩
  intro t
  have hMdet : (rotMat s * diagonal a * (rotMat s)ᵀ * diagonal b).det =
      (a 0 * a 1) * (b 0 * b 1) := by
    have hdetO := rot_det s hs0 hs1
    rw [det_mul, det_mul, det_mul, det_transpose, det_diag_2x2, det_diag_2x2]
    linear_combination (a 0 * a 1 * b 0 * b 1) * hdetO
  have htr : (rotMat s * diagonal a * (rotMat s)ᵀ * diagonal b) 0 0 +
      (rotMat s * diagonal a * (rotMat s)ᵀ * diagonal b) 1 1 = T0 * (1 - s) + T1 * s := by
    exact rot_trace_eq s hs0 hs1 a b
  rw [det_t_sub_2x2, htr, htrace, hMdet, Fin.prod_univ_two, ← h1]
  ring

end MO193467H3

theorem OMA.solution : OMA.R_mo_193467_R1.H3 := by
  intro a b c ha hb
  constructor
  · intro h
    exact MO193467H3.realizes_forward a b c ha hb h
  · rintro ⟨h1, h2, h3⟩
    exact MO193467H3.realizes_backward a b c ha hb h1 h2 h3
