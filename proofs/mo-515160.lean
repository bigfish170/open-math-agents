import OMAStatements.S_mo_515160

namespace OMA.S_mo_515160_Proof
open OMA.S_mo_515160 Filter
open scoped Topology BigOperators

universe u

section Basic
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma unitary_opNorm_le_one (W : unitary (Operators K)) : ‖(W : Operators K)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [Unitary.norm_map]
  simp

lemma opNorm_le_opNorm_mul_unitary (X : Operators K) (W : unitary (Operators K)) :
    ‖X‖ ≤ ‖X * (W : Operators K)‖ := by
  have hmul : (X * (W : Operators K)) * (star W : Operators K) = X := by
    rw [mul_assoc]
    have h1 : (W : Operators K) * (star W : Operators K) = 1 := by
      simpa using congrArg (fun z : unitary (Operators K) => (z : Operators K)) (Unitary.mul_star_self W)
    rw [h1, mul_one]
  calc
    ‖X‖ = ‖(X * (W : Operators K)) * (star W : Operators K)‖ := by rw [hmul]
    _ ≤ ‖X * (W : Operators K)‖ * ‖(star W : Operators K)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖X * (W : Operators K)‖ * 1 := mul_le_mul_of_nonneg_left (unitary_opNorm_le_one (star W)) (norm_nonneg _)
    _ = ‖X * (W : Operators K)‖ := mul_one _

lemma norm_conj_mul_self_one (ζ : ℂ) (hζ : ‖ζ‖ = 1) : star ζ * ζ = 1 := by
  change (starRingEnd ℂ ζ) * ζ = 1
  rw [Complex.conj_mul', hζ]
  norm_num

lemma norm_self_mul_conj_one (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ζ * star ζ = 1 := by
  change ζ * (starRingEnd ℂ ζ) = 1
  rw [Complex.mul_conj', hζ]
  norm_num

noncomputable def unitary_smul (ζ : ℂ) (hζ : ‖ζ‖ = 1) (W : unitary (Operators K)) :
    unitary (Operators K) :=
  ⟨ζ • (W : Operators K), by
    constructor
    · calc
        star (ζ • (W : Operators K)) * (ζ • (W : Operators K))
            = (star ζ • star (W : Operators K)) * (ζ • (W : Operators K)) := by rw [star_smul]
        _ = (star ζ * ζ) • (star (W : Operators K) * (W : Operators K)) := by
            rw [smul_mul_smul_comm]
        _ = (star ζ * ζ) • (1 : Operators K) := by
            rw [show star (W : Operators K) * (W : Operators K) = 1 from by
              simpa using congrArg (fun z : unitary (Operators K) => (z : Operators K)) (Unitary.star_mul_self W)]
        _ = 1 := by rw [norm_conj_mul_self_one ζ hζ, one_smul]
    · calc
        (ζ • (W : Operators K)) * star (ζ • (W : Operators K))
            = (ζ • (W : Operators K)) * (star ζ • star (W : Operators K)) := by rw [star_smul]
        _ = (ζ * star ζ) • ((W : Operators K) * star (W : Operators K)) := by
            rw [smul_mul_smul_comm]
        _ = (ζ * star ζ) • (1 : Operators K) := by
            rw [show (W : Operators K) * star (W : Operators K) = 1 from by
              simpa using congrArg (fun z : unitary (Operators K) => (z : Operators K)) (Unitary.mul_star_self W)]
        _ = 1 := by rw [norm_self_mul_conj_one ζ hζ, one_smul]⟩

@[simp]
lemma unitary_smul_coe (ζ : ℂ) (hζ : ‖ζ‖ = 1) (W : unitary (Operators K)) :
    (unitary_smul ζ hζ W : Operators K) = ζ • (W : Operators K) := rfl

lemma qCommutes_smul_left {q : ℂ} {S T : unitary (Operators K)} (hQ : QCommutes q S T)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) : QCommutes q (unitary_smul ζ hζ S) T := by
  unfold QCommutes at *
  simp only [unitary_smul_coe]
  calc
    (ζ • (S : Operators K)) * (T : Operators K)
        = ζ • ((S : Operators K) * (T : Operators K)) := smul_mul_assoc ζ _ _
    _ = ζ • (q • ((T : Operators K) * (S : Operators K))) := by rw [hQ]
    _ = (ζ * q) • ((T : Operators K) * (S : Operators K)) := (smul_smul ζ q _)
    _ = (q * ζ) • ((T : Operators K) * (S : Operators K)) := by rw [mul_comm ζ q]
    _ = q • (ζ • ((T : Operators K) * (S : Operators K))) := (smul_smul q ζ _).symm
    _ = q • ((T : Operators K) * (ζ • (S : Operators K))) := by rw [mul_smul_comm ζ (T : Operators K) (S : Operators K)]

lemma qCommutes_smul_right {q : ℂ} {S T : unitary (Operators K)} (hQ : QCommutes q S T)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) : QCommutes q S (unitary_smul ζ hζ T) := by
  unfold QCommutes at *
  simp only [unitary_smul_coe]
  calc
    (S : Operators K) * (ζ • (T : Operators K))
        = ζ • ((S : Operators K) * (T : Operators K)) := mul_smul_comm ζ (S : Operators K) (T : Operators K)
    _ = ζ • (q • ((T : Operators K) * (S : Operators K))) := by rw [hQ]
    _ = (ζ * q) • ((T : Operators K) * (S : Operators K)) := (smul_smul ζ q _)
    _ = (q * ζ) • ((T : Operators K) * (S : Operators K)) := by rw [mul_comm ζ q]
    _ = q • (ζ • ((T : Operators K) * (S : Operators K))) := (smul_smul q ζ _).symm
    _ = q • ((ζ • (T : Operators K)) * (S : Operators K)) := by rw [smul_mul_assoc ζ (T : Operators K) (S : Operators K)]

lemma qCommutes_pow_base {q : ℂ} {S T : unitary (Operators K)} (hQ : QCommutes q S T) :
    ∀ b : ℕ, (S : Operators K) * (T : Operators K) ^ b =
      (q ^ b) • ((T : Operators K) ^ b * (S : Operators K)) := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
      calc
        (S : Operators K) * (T : Operators K) ^ (b + 1)
            = ((S : Operators K) * (T : Operators K)) * (T : Operators K) ^ b := by
              rw [pow_succ', mul_assoc]
        _ = (q • ((T : Operators K) * (S : Operators K))) * (T : Operators K) ^ b := by rw [hQ]
        _ = q • (((T : Operators K) * (S : Operators K)) * (T : Operators K) ^ b) := smul_mul_assoc q _ _
        _ = q • ((T : Operators K) * ((S : Operators K) * (T : Operators K) ^ b)) := by rw [mul_assoc]
        _ = q • ((T : Operators K) * ((q ^ b) • ((T : Operators K) ^ b * (S : Operators K)))) := by rw [ih]
        _ = q • ((q ^ b) • ((T : Operators K) * ((T : Operators K) ^ b * (S : Operators K)))) := by
              rw [mul_smul_comm (q ^ b) (T : Operators K) _]
        _ = (q * q ^ b) • ((T : Operators K) * ((T : Operators K) ^ b * (S : Operators K))) := (smul_smul q (q ^ b) _)
        _ = (q ^ (b + 1)) • ((T : Operators K) ^ (b + 1) * (S : Operators K)) := by
              rw [pow_succ', pow_succ', ← mul_assoc]

lemma qCommutes_pow_right {q : ℂ} {S T : unitary (Operators K)} (hQ : QCommutes q S T) :
    ∀ N b : ℕ, (S : Operators K) ^ N * (T : Operators K) ^ b =
      (q ^ (N * b)) • ((T : Operators K) ^ b * (S : Operators K) ^ N) := by
  intro N
  induction N with
  | zero =>
      intro b
      simp
  | succ N ih =>
      intro b
      calc
        (S : Operators K) ^ (N + 1) * (T : Operators K) ^ b
            = (S : Operators K) * ((S : Operators K) ^ N * (T : Operators K) ^ b) := by
              rw [pow_succ', mul_assoc]
        _ = (S : Operators K) * ((q ^ (N * b)) • ((T : Operators K) ^ b * (S : Operators K) ^ N)) := by rw [ih b]
        _ = (q ^ (N * b)) • ((S : Operators K) * ((T : Operators K) ^ b * (S : Operators K) ^ N)) := by
              rw [mul_smul_comm]
        _ = (q ^ (N * b)) • (((S : Operators K) * (T : Operators K) ^ b) * (S : Operators K) ^ N) := by
              rw [mul_assoc]
        _ = (q ^ (N * b)) • (((q ^ b) • ((T : Operators K) ^ b * (S : Operators K))) * (S : Operators K) ^ N) := by
              rw [qCommutes_pow_base hQ b]
        _ = (q ^ (N * b)) • ((q ^ b) • (((T : Operators K) ^ b * (S : Operators K)) * (S : Operators K) ^ N)) := by
              rw [smul_mul_assoc]
        _ = (q ^ (N * b) * q ^ b) • (((T : Operators K) ^ b * (S : Operators K)) * (S : Operators K) ^ N) :=
              (smul_smul _ _ _)
        _ = (q ^ (N * b + b)) • ((T : Operators K) ^ b * (S : Operators K) ^ (N + 1)) := by
              rw [← pow_add, mul_assoc, ← pow_succ']
        _ = (q ^ ((N + 1) * b)) • ((T : Operators K) ^ b * (S : Operators K) ^ (N + 1)) := by
              rw [Nat.succ_mul]


@[simp]
lemma evaluate_zero (U V : unitary (Operators K)) :
    evaluate U V (0 : AnalyticPolynomial) = 0 := by
  unfold evaluate
  simp

@[simp]
lemma evaluate_single (U V : unitary (Operators K)) (e : ℕ × ℕ) (c : ℂ) :
    evaluate U V (Finsupp.single e c) =
      c • ((U : Operators K) ^ e.1 * (V : Operators K) ^ e.2) := by
  unfold evaluate
  rw [Finsupp.sum_single_index]
  simp

lemma evaluate_add (U V : unitary (Operators K)) (p q : AnalyticPolynomial) :
    evaluate U V (p + q) = evaluate U V p + evaluate U V q := by
  unfold evaluate
  rw [Finsupp.sum_add_index']
  · intro e
    simp
  · intro e a b
    rw [add_smul]

lemma evaluate_sub (U V : unitary (Operators K)) (p q : AnalyticPolynomial) :
    evaluate U V (p - q) = evaluate U V p - evaluate U V q := by
  unfold evaluate
  rw [Finsupp.sum_sub_index]
  intro e a b
  rw [sub_smul]

lemma evaluate_smul (U V : unitary (Operators K)) (c : ℂ) (p : AnalyticPolynomial) :
    evaluate U V (c • p) = c • evaluate U V p := by
  unfold evaluate
  rw [Finsupp.sum_smul_index']
  · unfold Finsupp.sum
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [smul_smul]
    simp
  · intro e
    simp

lemma elementary_eval (U V : unitary (Operators K)) :
    ∀ e : ℕ × ℕ, (U : Operators K) ^ e.1 * (V : Operators K) ^ e.2 =
      1 • ((U : Operators K) ^ e.1 * (V : Operators K) ^ e.2) := by
  intro e; simp

lemma unitary_smul_pow_coe (ζ : ℂ) (hζ : ‖ζ‖ = 1) (W : unitary (Operators K)) :
    ∀ n : ℕ, (unitary_smul ζ hζ W : Operators K) ^ n =
      (ζ ^ n) • (W : Operators K) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (unitary_smul ζ hζ W : Operators K) ^ (n + 1)
            = (unitary_smul ζ hζ W : Operators K) * (unitary_smul ζ hζ W : Operators K) ^ n := by
              rw [pow_succ']
        _ = (ζ • (W : Operators K)) * ((ζ ^ n) • (W : Operators K) ^ n) := by
              rw [ih, unitary_smul_coe]
        _ = (ζ * ζ ^ n) • ((W : Operators K) * (W : Operators K) ^ n) := by
              rw [smul_mul_smul_comm]
        _ = (ζ ^ (n + 1)) • ((W : Operators K) ^ (n + 1)) := by
              rw [pow_succ', pow_succ']

lemma evaluate_unitary_smul_left (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (S T : unitary (Operators K)) (p : AnalyticPolynomial) :
    evaluate (unitary_smul ζ hζ S) T p =
      p.sum fun e c => (ζ ^ e.1 * c) • ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2) := by
  unfold evaluate
  apply Finsupp.sum_congr
  intro e _
  rw [unitary_smul_pow_coe]
  rw [smul_mul_assoc]
  rw [smul_smul]
  rw [mul_comm]

lemma evaluate_unitary_smul_right (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (S T : unitary (Operators K)) (p : AnalyticPolynomial) :
    evaluate S (unitary_smul ζ hζ T) p =
      p.sum fun e c => (ζ ^ e.2 * c) • ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2) := by
  unfold evaluate
  apply Finsupp.sum_congr
  intro e _
  rw [unitary_smul_pow_coe]
  rw [mul_smul_comm]
  rw [smul_smul]
  rw [mul_comm]

end Basic
noncomputable def fejerCoeff (N a : ℕ) : ℝ := if a ≤ N then 1 - (a : ℝ) / (N : ℝ) else 0
noncomputable def dvpCoeff (N a : ℕ) : ℝ := 2 * fejerCoeff (2 * N) a - fejerCoeff N a

lemma dvpCoeff_eq_one_of_le {N a : ℕ} (hN : 1 ≤ N) (ha : a ≤ N) : dvpCoeff N a = 1 := by
  have h2 : a ≤ 2 * N := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have h2Nr : ((2 * N : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_ne_zero (by norm_num) hNr
  simp [dvpCoeff, fejerCoeff, ha, h2]
  field_simp
  ring

lemma dvpCoeff_eq_zero_of_ge {N a : ℕ} (hN : 1 ≤ N) (ha : 2 * N ≤ a) : dvpCoeff N a = 0 := by
  have hNa : ¬ a ≤ N := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have h2Nr : ((2 * N : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_ne_zero (by norm_num) hNr
  by_cases h2 : a ≤ 2 * N
  · have haeq : a = 2 * N := le_antisymm h2 ha
    have hzero : fejerCoeff (2 * N) a = 0 := by
      rw [haeq]
      simp only [fejerCoeff, le_refl, if_true]
      field_simp
      norm_num
    have hzN : fejerCoeff N a = 0 := by simp [fejerCoeff, hNa]
    rw [dvpCoeff, hzero, hzN]
    norm_num
  · simp [dvpCoeff, fejerCoeff, hNa, h2]

noncomputable def zeta (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))

lemma norm_zeta {M : ℕ} (hM : 1 ≤ M) : ‖zeta M‖ = 1 := by
  have hcast : (2 * Real.pi * Complex.I / (M : ℂ)) = ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
    push_cast
    field_simp
  rw [zeta, hcast, Complex.norm_exp_ofReal_mul_I]

lemma norm_zeta_pow {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : ‖zeta M ^ k‖ = 1 := by
  rw [norm_pow, norm_zeta hM, one_pow]

lemma zeta_isPrimitiveRoot {M : ℕ} (hM : 1 ≤ M) : IsPrimitiveRoot (zeta M) M :=
  Complex.isPrimitiveRoot_exp M (Nat.ne_of_gt hM)

lemma zeta_pow_eq_one_iff {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    zeta M ^ n = 1 ↔ M ∣ n :=
  (zeta_isPrimitiveRoot hM).pow_eq_one_iff_dvd n

lemma zeta_star_eq_pow_pred {M : ℕ} (hM : 1 ≤ M) :
    star (zeta M) = zeta M ^ (M - 1) := by
  have hz0 : zeta M ≠ 0 := Complex.exp_ne_zero _
  have h1 : zeta M * star (zeta M) = 1 := by
    change zeta M * (starRingEnd ℂ (zeta M)) = 1
    rw [Complex.mul_conj', norm_zeta hM]
    norm_num
  have h2 : zeta M * zeta M ^ (M - 1) = 1 := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hM, (zeta_isPrimitiveRoot hM).pow_eq_one]
  have := mul_left_cancel₀ hz0 (h1.trans h2.symm)
  exact this



lemma sum_zeta_pow_eq {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    (∑ k ∈ Finset.range M, (zeta M ^ n) ^ k) =
      if M ∣ n then (M : ℂ) else 0 := by
  by_cases hdvd : M ∣ n
  · have hpow : zeta M ^ n = 1 := (zeta_pow_eq_one_iff hM n).mpr hdvd
    simp [hpow, hdvd]
  · have hne : zeta M ^ n ≠ 1 := by
      intro h
      exact hdvd ((zeta_pow_eq_one_iff hM n).mp h)
    rw [geom_sum_eq hne]
    have hpow : (zeta M ^ n) ^ M = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, (zeta_isPrimitiveRoot hM).pow_eq_one, one_pow]
    rw [hpow, if_neg hdvd]
    simp

lemma term_eq_zeta_pow {M : ℕ} (hM : 1 ≤ M) (a r s k : ℕ) :
    (zeta M ^ k) ^ a * (zeta M ^ k) ^ r * star ((zeta M ^ k) ^ s) =
      (zeta M ^ (a + r + s * (M - 1))) ^ k := by
  rw [star_pow, star_pow, zeta_star_eq_pow_pred hM]
  calc
    (zeta M ^ k) ^ a * (zeta M ^ k) ^ r * ((zeta M ^ (M - 1)) ^ k) ^ s
        = zeta M ^ (k * a) * zeta M ^ (k * r) * zeta M ^ (((M - 1) * k) * s) := by
          rw [← pow_mul (zeta M) k a, ← pow_mul (zeta M) k r,
              ← pow_mul (zeta M) (M - 1) k, ← pow_mul (zeta M) ((M - 1) * k) s]
    _ = zeta M ^ (k * a + k * r + ((M - 1) * k) * s) := by
          rw [← pow_add, ← pow_add]
    _ = zeta M ^ ((a + r + s * (M - 1)) * k) := by
          congr 1
          ring
    _ = (zeta M ^ (a + r + s * (M - 1))) ^ k := by
          rw [pow_mul]



lemma norm_sq_cast_div (z : ℂ) (N : ℕ) :
    (((‖z‖ ^ 2 / (N : ℝ) : ℝ) : ℂ)) = z * star z / (N : ℂ) := by
  have hz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    change z * (starRingEnd ℂ z) = ((‖z‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj']
    norm_num
  rw [hz]
  push_cast
  ring

lemma mul_pred_add_self (s M : ℕ) (hM : 1 ≤ M) : s * (M - 1) + s = s * M := by
  calc
    s * (M - 1) + s = s * (M - 1) + s * 1 := by rw [mul_one]
    _ = s * ((M - 1) + 1) := by rw [mul_add]
    _ = s * M := by rw [Nat.sub_add_cancel hM]

lemma dvd_iff_sum_eq {M N a r s : ℕ} (hM : 1 ≤ M) (haN : a + N < M) (hr : r < N) (hs : s < N) :
    M ∣ (a + r + s * (M - 1)) ↔ a + r = s := by
  have hNm : N < M := by omega
  have harM : a + r < M := by omega
  have hsM : s < M := by omega
  have hEq : a + r + s * (M - 1) + s = (a + r) + s * M := by
    have h1 := mul_pred_add_self s M hM
    calc
      a + r + s * (M - 1) + s = a + r + (s * (M - 1) + s) := by ring
      _ = a + r + s * M := by rw [h1]
  have hmod : a + r + s * (M - 1) + s ≡ a + r [MOD M] := by
    change (a + r + s * (M - 1) + s) % M = (a + r) % M
    rw [hEq, show a + r + s * M = a + r + M * s by rw [mul_comm],
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt harM]
  constructor
  · intro hdvd
    have hn0 : (a + r + s * (M - 1)) ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have hsmod : a + r + s * (M - 1) + s ≡ s [MOD M] := by
      have := hn0.add (Nat.ModEq.refl s)
      simpa using this
    have : s ≡ a + r [MOD M] := hsmod.symm.trans hmod
    exact (Nat.ModEq.eq_of_lt_of_lt this hsM harM).symm
  · intro heq
    have h1 := mul_pred_add_self s M hM
    use s
    calc
      a + r + s * (M - 1) = s + s * (M - 1) := by rw [heq]
      _ = s * (M - 1) + s := by rw [add_comm]
      _ = s * M := h1
      _ = M * s := by rw [mul_comm]



lemma count_pairs {M N a : ℕ} (hM : 1 ≤ M) (haN : a + N < M) :
    (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
      if a + r = s then (M : ℂ) else 0) =
      (M : ℂ) * ((N - a : ℕ) : ℂ) := by
  have hinner : ∀ r : ℕ,
      (∑ s ∈ Finset.range N, (if a + r = s then (M : ℂ) else 0)) =
        if a + r < N then (M : ℂ) else 0 := by
    intro r
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range N).filter (fun r => a + r < N) = Finset.range (N - a) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.sum_const, Finset.card_range]
  simp [nsmul_eq_mul, mul_comm]

lemma fejer_core {M N a : ℕ} (hN : 1 ≤ N) (haN : a + N < M) :
    (∑ k ∈ Finset.range M,
      (zeta M ^ k) ^ a *
        ((∑ r ∈ Finset.range N, (zeta M ^ k) ^ r) *
          star (∑ r ∈ Finset.range N, (zeta M ^ k) ^ r))) =
      (M : ℂ) * ((N - a : ℕ) : ℂ) := by
  have hM : 1 ≤ M := by omega
  calc
    (∑ k ∈ Finset.range M,
      (zeta M ^ k) ^ a *
        ((∑ r ∈ Finset.range N, (zeta M ^ k) ^ r) *
          star (∑ r ∈ Finset.range N, (zeta M ^ k) ^ r)))
        = ∑ k ∈ Finset.range M,
            (zeta M ^ k) ^ a *
              (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
                (zeta M ^ k) ^ r * star ((zeta M ^ k) ^ s)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [star_sum, Finset.sum_mul_sum]
    _ = ∑ k ∈ Finset.range M, ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
          (zeta M ^ k) ^ a *
            ((zeta M ^ k) ^ r * star ((zeta M ^ k) ^ s)) := by
          apply Finset.sum_congr rfl
          intro k hk
          simp_rw [Finset.mul_sum]
    _ = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, ∑ k ∈ Finset.range M,
          (zeta M ^ k) ^ a *
            ((zeta M ^ k) ^ r * star ((zeta M ^ k) ^ s)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.sum_comm]
    _ = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
          if a + r = s then (M : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro r hr
          apply Finset.sum_congr rfl
          intro s hs
          trans ∑ k ∈ Finset.range M, (zeta M ^ (a + r + s * (M - 1))) ^ k
          · apply Finset.sum_congr rfl
            intro k hk
            rw [← mul_assoc, term_eq_zeta_pow hM a r s]
          · have hrm : r < N := Finset.mem_range.mp hr
            have hsm : s < N := Finset.mem_range.mp hs
            rw [sum_zeta_pow_eq hM]
            simp only [dvd_iff_sum_eq hM haN hrm hsm]
    _ = (M : ℂ) * ((N - a : ℕ) : ℂ) := count_pairs hM haN

lemma fejer_identity {M N a : ℕ} (hN : 1 ≤ N) (haN : a + N < M) :
    (1 / (M : ℂ)) * ∑ k ∈ Finset.range M,
        (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
          (zeta M ^ k) ^ a) = (fejerCoeff N a : ℂ) := by
  have hM : 1 ≤ M := by omega
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  calc
    (1 / (M : ℂ)) * ∑ k ∈ Finset.range M,
        (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
          (zeta M ^ k) ^ a)
        = (1 / (M : ℂ)) * ∑ k ∈ Finset.range M,
            (1 / (N : ℂ)) * ((zeta M ^ k) ^ a *
              ((∑ r ∈ Finset.range N, (zeta M ^ k) ^ r) *
                star (∑ r ∈ Finset.range N, (zeta M ^ k) ^ r))) := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [norm_sq_cast_div]
          ring_nf
    _ = (1 / (M : ℂ)) * (1 / (N : ℂ)) *
          ∑ k ∈ Finset.range M,
            (zeta M ^ k) ^ a *
              ((∑ r ∈ Finset.range N, (zeta M ^ k) ^ r) *
                star (∑ r ∈ Finset.range N, (zeta M ^ k) ^ r)) := by
          rw [show (∑ k ∈ Finset.range M, (1 / (N : ℂ)) *
              ((zeta M ^ k) ^ a *
                ((∑ r ∈ Finset.range N, (zeta M ^ k) ^ r) *
                  star (∑ r ∈ Finset.range N, (zeta M ^ k) ^ r)))) =
            (1 / (N : ℂ)) * ∑ k ∈ Finset.range M,
              ((zeta M ^ k) ^ a *
                ((∑ r ∈ Finset.range N, (zeta M ^ k) ^ r) *
                  star (∑ r ∈ Finset.range N, (zeta M ^ k) ^ r))) from
            (Finset.mul_sum (Finset.range M) _ (1 / (N : ℂ))).symm]
          rw [mul_assoc]
    _ = (1 / (M : ℂ)) * (1 / (N : ℂ)) * ((M : ℂ) * ((N - a : ℕ) : ℂ)) := by
          rw [fejer_core hN haN]
    _ = (fejerCoeff N a : ℂ) := by
          by_cases ha : a ≤ N
          · have hcast : ((N - a : ℕ) : ℂ) = (N:ℂ) - (a:ℂ) := by
              rw [Nat.cast_sub ha]
            simp only [fejerCoeff, if_pos ha]
            rw [hcast]
            push_cast
            field_simp
          · have hsub : N - a = 0 := by omega
            have hfa : fejerCoeff N a = 0 := by simp [fejerCoeff, ha]
            rw [hfa, hsub]
            simp



open OMA.S_mo_515160

noncomputable def mulCoord1 (w : ℕ → ℂ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  Finsupp.onFinset p.support (fun e => w e.1 * p e) (fun e he => by
    by_contra h
    have h0 : p e = 0 := Finsupp.notMem_support_iff.mp h
    simp [h0] at he)

noncomputable def mulCoord2 (w : ℕ → ℂ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  Finsupp.onFinset p.support (fun e => w e.2 * p e) (fun e he => by
    by_contra h
    have h0 : p e = 0 := Finsupp.notMem_support_iff.mp h
    simp [h0] at he)

@[simp]
lemma mulCoord1_apply (w : ℕ → ℂ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    (mulCoord1 w p) e = w e.1 * p e := by
  simp [mulCoord1]

@[simp]
lemma mulCoord2_apply (w : ℕ → ℂ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    (mulCoord2 w p) e = w e.2 * p e := by
  simp [mulCoord2]

lemma mulCoord1_support_subset (w : ℕ → ℂ) (p : AnalyticPolynomial) :
    (mulCoord1 w p).support ⊆ p.support := by
  simpa [mulCoord1] using Finsupp.support_onFinset_subset (s := p.support) (f := fun e => w e.1 * p e) (hf := _)

lemma mulCoord2_support_subset (w : ℕ → ℂ) (p : AnalyticPolynomial) :
    (mulCoord2 w p).support ⊆ p.support := by
  simpa [mulCoord2] using Finsupp.support_onFinset_subset (s := p.support) (f := fun e => w e.2 * p e) (hf := _)

noncomputable def fejer1 (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  mulCoord1 (fun a => (fejerCoeff N a : ℂ)) p

noncomputable def fejer2 (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  mulCoord2 (fun b => (fejerCoeff N b : ℂ)) p

noncomputable def dvp1 (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  (2 : ℂ) • fejer1 (2 * N) p - fejer1 N p

noncomputable def dvp2 (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  (2 : ℂ) • fejer2 (2 * N) p - fejer2 N p

@[simp]
lemma fejer1_apply (N : ℕ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    (fejer1 N p) e = (fejerCoeff N e.1 : ℂ) * p e := by
  simp [fejer1]

@[simp]
lemma fejer2_apply (N : ℕ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    (fejer2 N p) e = (fejerCoeff N e.2 : ℂ) * p e := by
  simp [fejer2]

lemma dvp1_apply (N : ℕ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    (dvp1 N p) e = (dvpCoeff N e.1 : ℂ) * p e := by
  simp only [dvp1, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, fejer1_apply]
  have hcast : ((dvpCoeff N e.1 : ℝ) : ℂ) =
      (2 : ℂ) * (fejerCoeff (2 * N) e.1 : ℂ) - (fejerCoeff N e.1 : ℂ) := by
    simp [dvpCoeff]
  rw [hcast]
  ring

lemma dvp2_apply (N : ℕ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    (dvp2 N p) e = (dvpCoeff N e.2 : ℂ) * p e := by
  simp only [dvp2, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, fejer2_apply]
  have hcast : ((dvpCoeff N e.2 : ℝ) : ℂ) =
      (2 : ℂ) * (fejerCoeff (2 * N) e.2 : ℂ) - (fejerCoeff N e.2 : ℂ) := by
    simp [dvpCoeff]
  rw [hcast]
  ring


section NormBound
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma evaluate_mulCoord1 (S T : unitary (Operators K)) (w : ℕ → ℂ) (p : AnalyticPolynomial) :
    evaluate S T (mulCoord1 w p) =
      ∑ e ∈ p.support, (w e.1 * p e) •
        ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2) := by
  unfold evaluate
  rw [show mulCoord1 w p = Finsupp.onFinset p.support (fun e => w e.1 * p e)
      (fun e he => by
        by_contra h
        have h0 : p e = 0 := Finsupp.notMem_support_iff.mp h
        simp [h0] at he) from rfl]
  rw [Finsupp.sum_onFinset]
  intro e he
  simp

lemma evaluate_mulCoord2 (S T : unitary (Operators K)) (w : ℕ → ℂ) (p : AnalyticPolynomial) :
    evaluate S T (mulCoord2 w p) =
      ∑ e ∈ p.support, (w e.2 * p e) •
        ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2) := by
  unfold evaluate
  rw [show mulCoord2 w p = Finsupp.onFinset p.support (fun e => w e.2 * p e)
      (fun e he => by
        by_contra h
        have h0 : p e = 0 := Finsupp.notMem_support_iff.mp h
        simp [h0] at he) from rfl]
  rw [Finsupp.sum_onFinset]
  intro e he
  simp

lemma evaluate_unitary_smul_left_finset (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (S T : unitary (Operators K)) (p : AnalyticPolynomial) :
    evaluate (unitary_smul ζ hζ S) T p =
      ∑ e ∈ p.support, (ζ ^ e.1 * p e) •
        ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2) := by
  rw [evaluate_unitary_smul_left]
  rfl

lemma evaluate_unitary_smul_right_finset (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (S T : unitary (Operators K)) (p : AnalyticPolynomial) :
    evaluate S (unitary_smul ζ hζ T) p =
      ∑ e ∈ p.support, (ζ ^ e.2 * p e) •
        ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2) := by
  rw [evaluate_unitary_smul_right]
  rfl

lemma sum_fejer_kernel_eq {M N : ℕ} (hN : 1 ≤ N) (hMN : N < M) :
    (∑ k ∈ Finset.range M,
      (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ))) = (M : ℝ) := by
  have hM : 1 ≤ M := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have h := fejer_identity (M := M) (N := N) (a := 0) hN (by omega)
  have hsumcast : ((∑ k ∈ Finset.range M,
        (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ)) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range M,
        ((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) := by
    norm_cast
  have h' : (1 / (M : ℂ)) * ((∑ k ∈ Finset.range M,
        (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [hsumcast]
    simp only [pow_zero, mul_one] at h
    rw [h]
    have hfe : fejerCoeff N 0 = 1 := by simp [fejerCoeff]
    rw [hfe]
    norm_num
  have hmul : ((∑ k ∈ Finset.range M,
        (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ)) : ℝ) : ℂ) = (M : ℂ) := by
    have := congrArg (fun z : ℂ => (M : ℂ) * z) h'
    rw [← mul_assoc] at this
    rw [show (M : ℂ) * (1 / (M : ℂ)) = 1 from by field_simp, one_mul] at this
    simpa using this
  exact_mod_cast hmul


lemma zeta_sum_coeff {M N a : ℕ} (hN : 1 ≤ N) (ha : a + N < M) :
    (∑ k ∈ Finset.range M,
      (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
        (zeta M ^ k) ^ a)) =
      (M : ℂ) * (fejerCoeff N a : ℂ) := by
  have hM : 1 ≤ M := by omega
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have h := fejer_identity hN ha
  calc
    (∑ k ∈ Finset.range M,
      (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
        (zeta M ^ k) ^ a))
        = (M : ℂ) * ((1 / (M : ℂ)) * ∑ k ∈ Finset.range M,
          (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
            (zeta M ^ k) ^ a)) := by
          rw [← mul_assoc, show (M : ℂ) * (1 / (M : ℂ)) = 1 from by field_simp, one_mul]
    _ = (M : ℂ) * (fejerCoeff N a : ℂ) := by rw [h]

lemma sum_scalar_smul_repr {M N a : ℕ} (hN : 1 ≤ N) (ha : a + N < M)
    (c : ℂ) (X : Operators K) :
    (1 / (M : ℂ)) • (∑ k ∈ Finset.range M,
      ((((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
        (zeta M ^ k) ^ a * c) • X)) =
      (((fejerCoeff N a : ℂ) * c) • X) := by
  have hM : 1 ≤ M := by omega
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hsum := zeta_sum_coeff (M := M) (N := N) (a := a) hN ha
  calc
    (1 / (M : ℂ)) • (∑ k ∈ Finset.range M,
      ((((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
        (zeta M ^ k) ^ a * c) • X))
        = (1 / (M : ℂ)) • (((∑ k ∈ Finset.range M,
            (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
              (zeta M ^ k) ^ a)) * c) • X) := by
          rw [← Finset.sum_smul, Finset.sum_mul]
    _ = (1 / (M : ℂ)) • ((((M : ℂ) * (fejerCoeff N a : ℂ)) * c) • X) := by
          rw [zeta_sum_coeff hN ha]
    _ = (((fejerCoeff N a : ℂ) * c) • X) := by
          rw [smul_smul]
          congr 1
          field_simp


lemma fejer1_evaluate_repr (N : ℕ) (hN : 1 ≤ N) (S T : unitary (Operators K))
    (p : AnalyticPolynomial) :
    evaluate S T (fejer1 N p) =
      (1 / ((N + p.support.sup Prod.fst + 2 : ℕ) : ℂ)) •
        ∑ k ∈ Finset.range (N + p.support.sup Prod.fst + 2),
          (((‖∑ r ∈ Finset.range N,
            (zeta (N + p.support.sup Prod.fst + 2) ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) •
            evaluate (unitary_smul (zeta (N + p.support.sup Prod.fst + 2) ^ k)
              (norm_zeta_pow (by omega : 1 ≤ N + p.support.sup Prod.fst + 2) k) S) T p) := by
  set M := N + p.support.sup Prod.fst + 2 with hMdef
  have hM : 1 ≤ M := by rw [hMdef]; omega
  calc
    evaluate S T (fejer1 N p)
        = ∑ e ∈ p.support,
            (((fejerCoeff N e.1 : ℂ) * p e) •
              ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2)) := by
          unfold fejer1
          rw [evaluate_mulCoord1]
    _ = (1 / (M : ℂ)) • ∑ e ∈ p.support, ∑ k ∈ Finset.range M,
          ((((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
            (zeta M ^ k) ^ e.1 * p e) •
            ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2)) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro e he
          have hcond : e.1 + N < M := by
            have hle : e.1 ≤ p.support.sup Prod.fst := Finset.le_sup (f := Prod.fst) he
            rw [hMdef]
            omega
          exact (sum_scalar_smul_repr (M := M) (N := N) (a := e.1) hN hcond (p e)
            ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2)).symm
    _ = (1 / (M : ℂ)) • ∑ k ∈ Finset.range M, ∑ e ∈ p.support,
          ((((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
            (zeta M ^ k) ^ e.1 * p e) •
            ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2)) := by
          rw [Finset.sum_comm]
    _ = (1 / (M : ℂ)) • ∑ k ∈ Finset.range M,
          (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) •
            evaluate (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) S) T p) := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [evaluate_unitary_smul_left_finset]
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro e he
          rw [smul_smul, mul_assoc]

lemma fejer2_evaluate_repr (N : ℕ) (hN : 1 ≤ N) (S T : unitary (Operators K))
    (p : AnalyticPolynomial) :
    evaluate S T (fejer2 N p) =
      (1 / ((N + p.support.sup Prod.snd + 2 : ℕ) : ℂ)) •
        ∑ k ∈ Finset.range (N + p.support.sup Prod.snd + 2),
          (((‖∑ r ∈ Finset.range N,
            (zeta (N + p.support.sup Prod.snd + 2) ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) •
            evaluate S (unitary_smul (zeta (N + p.support.sup Prod.snd + 2) ^ k)
              (norm_zeta_pow (by omega : 1 ≤ N + p.support.sup Prod.snd + 2) k) T) p) := by
  set M := N + p.support.sup Prod.snd + 2 with hMdef
  have hM : 1 ≤ M := by rw [hMdef]; omega
  calc
    evaluate S T (fejer2 N p)
        = ∑ e ∈ p.support,
            (((fejerCoeff N e.2 : ℂ) * p e) •
              ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2)) := by
          unfold fejer2
          rw [evaluate_mulCoord2]
    _ = (1 / (M : ℂ)) • ∑ e ∈ p.support, ∑ k ∈ Finset.range M,
          ((((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
            (zeta M ^ k) ^ e.2 * p e) •
            ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2)) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro e he
          have hcond : e.2 + N < M := by
            have hle : e.2 ≤ p.support.sup Prod.snd := Finset.le_sup (f := Prod.snd) he
            rw [hMdef]
            omega
          exact (sum_scalar_smul_repr (M := M) (N := N) (a := e.2) hN hcond (p e)
            ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2)).symm
    _ = (1 / (M : ℂ)) • ∑ k ∈ Finset.range M, ∑ e ∈ p.support,
          ((((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) *
            (zeta M ^ k) ^ e.2 * p e) •
            ((S : Operators K) ^ e.1 * (T : Operators K) ^ e.2)) := by
          rw [Finset.sum_comm]
    _ = (1 / (M : ℂ)) • ∑ k ∈ Finset.range M,
          (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) •
            evaluate S (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) T) p) := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [evaluate_unitary_smul_right_finset]
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro e he
          rw [smul_smul, mul_assoc]


lemma norm_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

lemma universalNormLE_fejer1 {q : ℂ} {N : ℕ} (hN : 1 ≤ N)
    {p : AnalyticPolynomial} {B : ℝ} (hp : UniversalNormLE.{u} q p B) :
    UniversalNormLE.{u} q (fejer1 N p) B := by
  intro K hK1 hK2 hK3 S T hQ
  set M := N + p.support.sup Prod.fst + 2 with hMdef
  have hM : 1 ≤ M := by rw [hMdef]; omega
  have hMN : N < M := by rw [hMdef]; omega
  have hNrpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hMrpos : 0 < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hMr : (M : ℝ) ≠ 0 := by positivity
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hcast : ((1 / (M : ℝ) : ℝ) : ℂ) = 1 / (M : ℂ) := by
    push_cast
    field_simp
  have hnormM : ‖(1 / (M : ℂ))‖ = 1 / (M : ℝ) := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hKnonneg : ∀ k : ℕ, 0 ≤ ‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) := by
    intro k
    exact div_nonneg (sq_nonneg _) hNrpos.le
  have hKnorm : ∀ k : ℕ,
      ‖(((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ))‖ =
        (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ)) := by
    intro k
    exact norm_ofReal_of_nonneg (hKnonneg k)
  have hX : ∀ k ∈ Finset.range M,
      ‖evaluate (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) S) T p‖ ≤ B := by
    intro k hk
    exact hp K (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) S) T
      (qCommutes_smul_left hQ (zeta M ^ k) (norm_zeta_pow hM k))
  calc
    ‖evaluate S T (fejer1 N p)‖
        = (1 / (M : ℝ)) * ‖∑ k ∈ Finset.range M,
            (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) •
              evaluate (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) S) T p)‖ := by
          rw [fejer1_evaluate_repr N hN S T p, norm_smul, hnormM]
    _ ≤ (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
            ‖(((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) •
              evaluate (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) S) T p)‖ := by
          apply mul_le_mul_of_nonneg_left
          · exact norm_sum_le _ _
          · positivity
    _ = (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
            (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ)) *
              ‖evaluate (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) S) T p‖ := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [norm_smul, hKnorm k]
    _ ≤ (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
            (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ)) * B := by
          apply mul_le_mul_of_nonneg_left
          · apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hX k hk) (hKnonneg k)
          · positivity
    _ = (1 / (M : ℝ)) * ((∑ k ∈ Finset.range M,
            (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ))) * B) := by
          congr 1
          rw [Finset.sum_mul]
    _ = (1 / (M : ℝ)) * ((M : ℝ) * B) := by
          rw [sum_fejer_kernel_eq hN hMN]
    _ = B := by
          field_simp

lemma universalNormLE_fejer2 {q : ℂ} {N : ℕ} (hN : 1 ≤ N)
    {p : AnalyticPolynomial} {B : ℝ} (hp : UniversalNormLE.{u} q p B) :
    UniversalNormLE.{u} q (fejer2 N p) B := by
  intro K hK1 hK2 hK3 S T hQ
  set M := N + p.support.sup Prod.snd + 2 with hMdef
  have hM : 1 ≤ M := by rw [hMdef]; omega
  have hMN : N < M := by rw [hMdef]; omega
  have hNrpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hMrpos : 0 < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hMr : (M : ℝ) ≠ 0 := by positivity
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hcast : ((1 / (M : ℝ) : ℝ) : ℂ) = 1 / (M : ℂ) := by
    push_cast
    field_simp
  have hnormM : ‖(1 / (M : ℂ))‖ = 1 / (M : ℝ) := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hKnonneg : ∀ k : ℕ, 0 ≤ ‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) := by
    intro k
    exact div_nonneg (sq_nonneg _) hNrpos.le
  have hKnorm : ∀ k : ℕ,
      ‖(((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ))‖ =
        (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ)) := by
    intro k
    exact norm_ofReal_of_nonneg (hKnonneg k)
  have hX : ∀ k ∈ Finset.range M,
      ‖evaluate S (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) T) p‖ ≤ B := by
    intro k hk
    exact hp K S (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) T)
      (qCommutes_smul_right hQ (zeta M ^ k) (norm_zeta_pow hM k))
  calc
    ‖evaluate S T (fejer2 N p)‖
        = (1 / (M : ℝ)) * ‖∑ k ∈ Finset.range M,
            (((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) •
              evaluate S (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) T) p)‖ := by
          rw [fejer2_evaluate_repr N hN S T p, norm_smul, hnormM]
    _ ≤ (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
            ‖(((‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ) : ℝ) : ℂ) •
              evaluate S (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) T) p)‖ := by
          apply mul_le_mul_of_nonneg_left
          · exact norm_sum_le _ _
          · positivity
    _ = (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
            (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ)) *
              ‖evaluate S (unitary_smul (zeta M ^ k) (norm_zeta_pow hM k) T) p‖ := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [norm_smul, hKnorm k]
    _ ≤ (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
            (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ)) * B := by
          apply mul_le_mul_of_nonneg_left
          · apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hX k hk) (hKnonneg k)
          · positivity
    _ = (1 / (M : ℝ)) * ((∑ k ∈ Finset.range M,
            (‖∑ r ∈ Finset.range N, (zeta M ^ k) ^ r‖ ^ 2 / (N : ℝ))) * B) := by
          congr 1
          rw [Finset.sum_mul]
    _ = (1 / (M : ℝ)) * ((M : ℝ) * B) := by
          rw [sum_fejer_kernel_eq hN hMN]
    _ = B := by
          field_simp

lemma universalNormLE_dvp1 {q : ℂ} {N : ℕ} (hN : 1 ≤ N)
    {p : AnalyticPolynomial} {B : ℝ} (hp : UniversalNormLE.{u} q p B) :
    UniversalNormLE.{u} q (dvp1 N p) (3 * B) := by
  intro K hK1 hK2 hK3 S T hQ
  have h1 := universalNormLE_fejer1 (q := q) (N := 2 * N) (by omega) hp K S T hQ
  have h2 := universalNormLE_fejer1 (q := q) (N := N) hN hp K S T hQ
  unfold dvp1
  rw [evaluate_sub, evaluate_smul]
  calc
    ‖(2 : ℂ) • evaluate S T (fejer1 (2 * N) p) - evaluate S T (fejer1 N p)‖
        ≤ ‖(2 : ℂ) • evaluate S T (fejer1 (2 * N) p)‖ +
            ‖evaluate S T (fejer1 N p)‖ := norm_sub_le _ _
    _ = (2 : ℝ) * ‖evaluate S T (fejer1 (2 * N) p)‖ +
            ‖evaluate S T (fejer1 N p)‖ := by
          rw [norm_smul]
          norm_num
    _ ≤ (2 : ℝ) * B + B := by
          gcongr
    _ = 3 * B := by ring

lemma universalNormLE_dvp2 {q : ℂ} {N : ℕ} (hN : 1 ≤ N)
    {p : AnalyticPolynomial} {B : ℝ} (hp : UniversalNormLE.{u} q p B) :
    UniversalNormLE.{u} q (dvp2 N p) (3 * B) := by
  intro K hK1 hK2 hK3 S T hQ
  have h1 := universalNormLE_fejer2 (q := q) (N := 2 * N) (by omega) hp K S T hQ
  have h2 := universalNormLE_fejer2 (q := q) (N := N) hN hp K S T hQ
  unfold dvp2
  rw [evaluate_sub, evaluate_smul]
  calc
    ‖(2 : ℂ) • evaluate S T (fejer2 (2 * N) p) - evaluate S T (fejer2 N p)‖
        ≤ ‖(2 : ℂ) • evaluate S T (fejer2 (2 * N) p)‖ +
            ‖evaluate S T (fejer2 N p)‖ := norm_sub_le _ _
    _ = (2 : ℝ) * ‖evaluate S T (fejer2 (2 * N) p)‖ +
            ‖evaluate S T (fejer2 N p)‖ := by
          rw [norm_smul]
          norm_num
    _ ≤ (2 : ℝ) * B + B := by
          gcongr
    _ = 3 * B := by ring

lemma universalNormLE_sub_dvp1 {q : ℂ} {N : ℕ} (hN : 1 ≤ N)
    {p : AnalyticPolynomial} {B : ℝ} (hp : UniversalNormLE.{u} q p B) :
    UniversalNormLE.{u} q (p - dvp1 N p) (4 * B) := by
  intro K hK1 hK2 hK3 S T hQ
  have h1 := hp K S T hQ
  have h2 := universalNormLE_dvp1 (q := q) hN hp K S T hQ
  rw [evaluate_sub]
  calc
    ‖evaluate S T p - evaluate S T (dvp1 N p)‖
        ≤ ‖evaluate S T p‖ + ‖evaluate S T (dvp1 N p)‖ := norm_sub_le _ _
    _ ≤ B + 3 * B := by gcongr
    _ = 4 * B := by ring


lemma universalNormLE_q2 {q : ℂ} {N : ℕ} (hN : 1 ≤ N)
    {p : AnalyticPolynomial} {B : ℝ} (hp : UniversalNormLE.{u} q p B) :
    UniversalNormLE.{u} q (dvp1 N p - dvp1 N (dvp2 N p)) (12 * B) := by
  intro K hK1 hK2 hK3 S T hQ
  have h1 := universalNormLE_dvp1 (q := q) hN hp K S T hQ
  have hp2 := universalNormLE_dvp2 (q := q) hN hp
  have h2 := universalNormLE_dvp1 (q := q) hN hp2 K S T hQ
  rw [evaluate_sub]
  calc
    ‖evaluate S T (dvp1 N p) - evaluate S T (dvp1 N (dvp2 N p))‖
        ≤ ‖evaluate S T (dvp1 N p)‖ + ‖evaluate S T (dvp1 N (dvp2 N p))‖ := norm_sub_le _ _
    _ ≤ 3 * B + 3 * (3 * B) := by gcongr
    _ = 12 * B := by ring

lemma universalNormLE_scale_inv {q : ℂ} {p : AnalyticPolynomial} {B : ℝ}
    (hB : 0 < B) (hp : UniversalNormLE.{u} q p B) :
    UniversalNormLE.{u} q ((((B : ℝ) : ℂ)⁻¹) • p) 1 := by
  intro K hK1 hK2 hK3 S T hQ
  have hbound := hp K S T hQ
  rw [evaluate_smul, norm_smul]
  have hnorm : ‖(((B : ℝ) : ℂ)⁻¹)‖ = B⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  rw [hnorm]
  calc
    B⁻¹ * ‖evaluate S T p‖ ≤ B⁻¹ * B := by
      apply mul_le_mul_of_nonneg_left hbound
      positivity
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hB)


lemma unitary_pow_coe (S : unitary (Operators K)) (N : ℕ) :
    ((S ^ N : unitary (Operators K)) : Operators K) = (S : Operators K) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      calc
        ((S ^ (N + 1) : unitary (Operators K)) : Operators K)
            = ((S ^ N * S : unitary (Operators K)) : Operators K) := by rw [pow_succ]
        _ = ((S ^ N : unitary (Operators K)) : Operators K) * (S : Operators K) := by
              rw [Submonoid.coe_mul]
        _ = (S : Operators K) ^ N * (S : Operators K) := by rw [ih]
        _ = (S : Operators K) ^ (N + 1) := by rw [pow_succ]

noncomputable def lowPart (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  dvp1 N (dvp2 N p)

noncomputable def tail1Part (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  p - dvp1 N p

noncomputable def tail2Part (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  dvp1 N p - lowPart N p

noncomputable def shift1 (q : ℂ) (N : ℕ) (r : AnalyticPolynomial) : AnalyticPolynomial :=
  r.sum fun e c => Finsupp.single (e.1 - N, e.2) (q ^ (N * e.2) * c)

noncomputable def shift2 (N : ℕ) (r : AnalyticPolynomial) : AnalyticPolynomial :=
  r.sum fun e c => Finsupp.single (e.1, e.2 - N) c

lemma lowPart_apply (N : ℕ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    (lowPart N p) e = (dvpCoeff N e.1 : ℂ) * ((dvpCoeff N e.2 : ℂ) * p e) := by
  unfold lowPart
  rw [dvp1_apply, dvp2_apply]

lemma tail1Part_apply (N : ℕ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    (tail1Part N p) e = p e - (dvpCoeff N e.1 : ℂ) * p e := by
  simp [tail1Part, dvp1_apply]

lemma tail2Part_apply (N : ℕ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    (tail2Part N p) e =
      (dvpCoeff N e.1 : ℂ) * p e -
        (dvpCoeff N e.1 : ℂ) * ((dvpCoeff N e.2 : ℂ) * p e) := by
  simp [tail2Part, lowPart, dvp1_apply, dvp2_apply]

lemma decomposition (N : ℕ) (p : AnalyticPolynomial) :
    lowPart N p + tail1Part N p + tail2Part N p = p := by
  ext e
  simp only [Finsupp.add_apply, Finsupp.sub_apply, lowPart_apply, tail1Part_apply, tail2Part_apply]
  ring_nf

lemma tail1Part_apply_eq_zero_of_fst_le {N : ℕ} {p : AnalyticPolynomial} (hN : 1 ≤ N)
    {e : ℕ × ℕ} (he : e.1 ≤ N) : (tail1Part N p) e = 0 := by
  rw [tail1Part_apply, dvpCoeff_eq_one_of_le hN he]
  simp

lemma tail2Part_apply_eq_zero_of_snd_le {N : ℕ} {p : AnalyticPolynomial} (hN : 1 ≤ N)
    {e : ℕ × ℕ} (he : e.2 ≤ N) : (tail2Part N p) e = 0 := by
  rw [tail2Part_apply, dvpCoeff_eq_one_of_le hN he]
  simp

lemma lowPart_apply_eq_zero_of_fst_ge {N : ℕ} {p : AnalyticPolynomial} (hN : 1 ≤ N)
    {e : ℕ × ℕ} (he : 2 * N ≤ e.1) : (lowPart N p) e = 0 := by
  rw [lowPart_apply, dvpCoeff_eq_zero_of_ge hN he]
  simp

lemma lowPart_apply_eq_zero_of_snd_ge {N : ℕ} {p : AnalyticPolynomial} (hN : 1 ≤ N)
    {e : ℕ × ℕ} (he : 2 * N ≤ e.2) : (lowPart N p) e = 0 := by
  rw [lowPart_apply, dvpCoeff_eq_zero_of_ge hN he]
  simp

lemma lowPart_support_fst_lt {N : ℕ} {p : AnalyticPolynomial} (hN : 1 ≤ N)
    {e : ℕ × ℕ} (he : e ∈ (lowPart N p).support) : e.1 < 2 * N := by
  by_contra h
  have hge : 2 * N ≤ e.1 := by omega
  exact (Finsupp.mem_support_iff.mp he) (lowPart_apply_eq_zero_of_fst_ge hN hge)

lemma lowPart_support_snd_lt {N : ℕ} {p : AnalyticPolynomial} (hN : 1 ≤ N)
    {e : ℕ × ℕ} (he : e ∈ (lowPart N p).support) : e.2 < 2 * N := by
  by_contra h
  have hge : 2 * N ≤ e.2 := by omega
  exact (Finsupp.mem_support_iff.mp he) (lowPart_apply_eq_zero_of_snd_ge hN hge)

lemma shift1_term_eq {q : ℂ} {S T : unitary (Operators K)} (hQ : QCommutes q S T)
    {N a b : ℕ} (hle : N ≤ a) (c : ℂ) :
    ((q ^ (N * b) * c) •
        (((S : Operators K) ^ (a - N) * (T : Operators K) ^ b) * (S : Operators K) ^ N)) =
      c • ((S : Operators K) ^ a * (T : Operators K) ^ b) := by
  have hmain : (S : Operators K) ^ a * (T : Operators K) ^ b =
      (q ^ (N * b)) •
        (((S : Operators K) ^ (a - N) * (T : Operators K) ^ b) * (S : Operators K) ^ N) := by
    calc
      (S : Operators K) ^ a * (T : Operators K) ^ b
          = (S : Operators K) ^ ((a - N) + N) * (T : Operators K) ^ b := by
              rw [Nat.sub_add_cancel hle]
      _ = ((S : Operators K) ^ (a - N) * (S : Operators K) ^ N) * (T : Operators K) ^ b := by
              rw [pow_add]
      _ = (S : Operators K) ^ (a - N) * ((S : Operators K) ^ N * (T : Operators K) ^ b) := by
              rw [mul_assoc]
      _ = (S : Operators K) ^ (a - N) *
            ((q ^ (N * b)) • ((T : Operators K) ^ b * (S : Operators K) ^ N)) := by
              rw [qCommutes_pow_right hQ N b]
      _ = (q ^ (N * b)) •
            ((S : Operators K) ^ (a - N) * ((T : Operators K) ^ b * (S : Operators K) ^ N)) := by
              rw [mul_smul_comm]
      _ = (q ^ (N * b)) •
            (((S : Operators K) ^ (a - N) * (T : Operators K) ^ b) * (S : Operators K) ^ N) := by
              rw [mul_assoc]
  calc
    (q ^ (N * b) * c) •
        (((S : Operators K) ^ (a - N) * (T : Operators K) ^ b) * (S : Operators K) ^ N)
        = c • ((q ^ (N * b)) •
            (((S : Operators K) ^ (a - N) * (T : Operators K) ^ b) * (S : Operators K) ^ N)) := by
          rw [mul_comm (q ^ (N * b)) c, ← smul_smul]
    _ = c • ((S : Operators K) ^ a * (T : Operators K) ^ b) := by rw [← hmain]

lemma evaluate_shift1 {q : ℂ} {S T : unitary (Operators K)} (hQ : QCommutes q S T)
    {N : ℕ} {r : AnalyticPolynomial}
    (hr : ∀ e, e.1 < N → r e = 0) :
    evaluate S T r = evaluate S T (shift1 q N r) * (S : Operators K) ^ N := by
  unfold evaluate shift1
  rw [Finsupp.sum_mul, Finsupp.sum_sum_index]
  · apply Finsupp.sum_congr
    intro e he
    rw [Finsupp.sum_single_index]
    · have hle : N ≤ e.1 := by
        by_contra h
        exact (Finsupp.mem_support_iff.mp he) (hr e (by omega))
      rw [smul_mul_assoc]
      exact (shift1_term_eq hQ hle (r e)).symm
    · simp
  · intro d
    simp
  · intro d b1 b2
    rw [add_smul, add_mul]

lemma evaluate_shift2 {S T : unitary (Operators K)}
    {N : ℕ} {r : AnalyticPolynomial}
    (hr : ∀ e, e.2 < N → r e = 0) :
    evaluate S T r = evaluate S T (shift2 N r) * (T : Operators K) ^ N := by
  unfold evaluate shift2
  rw [Finsupp.sum_mul, Finsupp.sum_sum_index]
  · apply Finsupp.sum_congr
    intro e he
    rw [Finsupp.sum_single_index]
    · have hle : N ≤ e.2 := by
        by_contra h
        exact (Finsupp.mem_support_iff.mp he) (hr e (by omega))
      rw [smul_mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    · simp
  · intro d
    simp
  · intro d b1 b2
    rw [add_smul, add_mul]

lemma universalNormLE_shift1 {q : ℂ} {N : ℕ} (hN : 1 ≤ N)
    {p : AnalyticPolynomial} {B : ℝ}
    (hp : UniversalNormLE.{u} q (tail1Part N p) B) :
    UniversalNormLE.{u} q (shift1 q N (tail1Part N p)) B := by
  intro K hK1 hK2 hK3 S T hQ
  have hr : ∀ e, e.1 < N → (tail1Part N p) e = 0 := by
    intro e he
    exact tail1Part_apply_eq_zero_of_fst_le hN (le_of_lt he)
  have heq := evaluate_shift1 (q := q) (N := N) (r := tail1Part N p) hQ hr
  calc
    ‖evaluate S T (shift1 q N (tail1Part N p))‖
        ≤ ‖evaluate S T (shift1 q N (tail1Part N p)) * (S : Operators K) ^ N‖ := by
          have h := opNorm_le_opNorm_mul_unitary
            (evaluate S T (shift1 q N (tail1Part N p))) (S ^ N)
          rwa [unitary_pow_coe S N] at h
    _ = ‖evaluate S T (tail1Part N p)‖ := by rw [← heq]
    _ ≤ B := hp K S T hQ

lemma universalNormLE_shift2 {q : ℂ} {N : ℕ} (hN : 1 ≤ N)
    {p : AnalyticPolynomial} {B : ℝ}
    (hp : UniversalNormLE.{u} q (tail2Part N p) B) :
    UniversalNormLE.{u} q (shift2 N (tail2Part N p)) B := by
  intro K hK1 hK2 hK3 S T hQ
  have hr : ∀ e, e.2 < N → (tail2Part N p) e = 0 := by
    intro e he
    exact tail2Part_apply_eq_zero_of_snd_le hN (le_of_lt he)
  have heq := evaluate_shift2 (S := S) (T := T) (N := N) (r := tail2Part N p) hr
  calc
    ‖evaluate S T (shift2 N (tail2Part N p))‖
        ≤ ‖evaluate S T (shift2 N (tail2Part N p)) * (T : Operators K) ^ N‖ := by
          have h := opNorm_le_opNorm_mul_unitary
            (evaluate S T (shift2 N (tail2Part N p))) (T ^ N)
          rwa [unitary_pow_coe T N] at h
    _ = ‖evaluate S T (tail2Part N p)‖ := by rw [← heq]
    _ ≤ B := hp K S T hQ


lemma weak_tail1_bound {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {q : ℂ} {U V : unitary (Operators H)} (hQ : QCommutes q U V)
    {x y : H} {N : ℕ} (hN : 1 ≤ N) {B δ : ℝ} (hB : 0 < B) {p : AnalyticPolynomial}
    (hp : UniversalNormLE.{u} q p B)
    (hW : ∀ r : AnalyticPolynomial, UniversalNormLE.{u} q r 1 →
      ‖inner ℂ (evaluate U V r (((U : Operators H) ^ N) x)) y‖ < δ) :
    ‖inner ℂ (evaluate U V (tail1Part N p) x) y‖ < (4 * B) * δ := by
  have h4B : 0 < 4 * B := by positivity
  have htail : UniversalNormLE.{u} q (tail1Part N p) (4 * B) := by
    rw [tail1Part]
    exact universalNormLE_sub_dvp1 (q := q) hN hp
  have hshift : UniversalNormLE.{u} q (shift1 q N (tail1Part N p)) (4 * B) :=
    universalNormLE_shift1 (q := q) hN htail
  let c : ℂ := ((4 * B : ℝ) : ℂ)⁻¹
  have hscale : UniversalNormLE.{u} q (c • shift1 q N (tail1Part N p)) 1 :=
    universalNormLE_scale_inv (q := q) (p := shift1 q N (tail1Part N p)) h4B hshift
  have hdec := hW (c • shift1 q N (tail1Part N p)) hscale
  have hr : ∀ e, e.1 < N → (tail1Part N p) e = 0 := by
    intro e he
    exact tail1Part_apply_eq_zero_of_fst_le hN (le_of_lt he)
  have heq := evaluate_shift1 (q := q) (S := U) (T := V) (N := N)
    (r := tail1Part N p) hQ hr
  have heval_x : evaluate U V (tail1Part N p) x =
      evaluate U V (shift1 q N (tail1Part N p)) (((U : Operators H) ^ N) x) := by
    rw [heq]
    rfl
  have hinner_scaled :
      inner ℂ (evaluate U V (c • shift1 q N (tail1Part N p)) (((U : Operators H) ^ N) x)) y =
        c * inner ℂ (evaluate U V (shift1 q N (tail1Part N p)) (((U : Operators H) ^ N) x)) y := by
    rw [evaluate_smul]
    have hcstar : starRingEnd ℂ c = c := by
      dsimp [c]
      rw [map_inv₀, Complex.conj_ofReal]
    rw [ContinuousLinearMap.smul_apply, inner_smul_left, hcstar]
  have hnorm_c : ‖c‖ = (4 * B)⁻¹ := by
    dsimp [c]
    rw [norm_inv, norm_ofReal_of_nonneg h4B.le]
  have hnorm_scaled :
      ‖inner ℂ (evaluate U V (c • shift1 q N (tail1Part N p)) (((U : Operators H) ^ N) x)) y‖ =
        (4 * B)⁻¹ * ‖inner ℂ (evaluate U V (shift1 q N (tail1Part N p)) (((U : Operators H) ^ N) x)) y‖ := by
    rw [hinner_scaled, norm_mul, hnorm_c]
  rw [hnorm_scaled] at hdec
  have hmul := mul_lt_mul_of_pos_left hdec h4B
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h4B), one_mul] at hmul
  have hinner_eq : inner ℂ (evaluate U V (tail1Part N p) x) y =
      inner ℂ (evaluate U V (shift1 q N (tail1Part N p)) (((U : Operators H) ^ N) x)) y := by
    rw [heval_x]
  rw [hinner_eq]
  exact hmul

lemma weak_tail2_bound {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {q : ℂ} {U V : unitary (Operators H)}
    {x y : H} {N : ℕ} (hN : 1 ≤ N) {B δ : ℝ} (hB : 0 < B) {p : AnalyticPolynomial}
    (hp : UniversalNormLE.{u} q p B)
    (hW : ∀ r : AnalyticPolynomial, UniversalNormLE.{u} q r 1 →
      ‖inner ℂ (evaluate U V r (((V : Operators H) ^ N) x)) y‖ < δ) :
    ‖inner ℂ (evaluate U V (tail2Part N p) x) y‖ < (12 * B) * δ := by
  have h12B : 0 < 12 * B := by positivity
  have htail : UniversalNormLE.{u} q (tail2Part N p) (12 * B) := by
    simpa [tail2Part, lowPart] using universalNormLE_q2 (q := q) hN hp
  have hshift : UniversalNormLE.{u} q (shift2 N (tail2Part N p)) (12 * B) :=
    universalNormLE_shift2 (q := q) hN htail
  let c : ℂ := ((12 * B : ℝ) : ℂ)⁻¹
  have hscale : UniversalNormLE.{u} q (c • shift2 N (tail2Part N p)) 1 :=
    universalNormLE_scale_inv (q := q) (p := shift2 N (tail2Part N p)) h12B hshift
  have hdec := hW (c • shift2 N (tail2Part N p)) hscale
  have hr : ∀ e, e.2 < N → (tail2Part N p) e = 0 := by
    intro e he
    exact tail2Part_apply_eq_zero_of_snd_le hN (le_of_lt he)
  have heq := evaluate_shift2 (S := U) (T := V) (N := N)
    (r := tail2Part N p) hr
  have heval_x : evaluate U V (tail2Part N p) x =
      evaluate U V (shift2 N (tail2Part N p)) (((V : Operators H) ^ N) x) := by
    rw [heq]
    rfl
  have hinner_scaled :
      inner ℂ (evaluate U V (c • shift2 N (tail2Part N p)) (((V : Operators H) ^ N) x)) y =
        c * inner ℂ (evaluate U V (shift2 N (tail2Part N p)) (((V : Operators H) ^ N) x)) y := by
    rw [evaluate_smul]
    have hcstar : starRingEnd ℂ c = c := by
      dsimp [c]
      rw [map_inv₀, Complex.conj_ofReal]
    rw [ContinuousLinearMap.smul_apply, inner_smul_left, hcstar]
  have hnorm_c : ‖c‖ = (12 * B)⁻¹ := by
    dsimp [c]
    rw [norm_inv, norm_ofReal_of_nonneg h12B.le]
  have hnorm_scaled :
      ‖inner ℂ (evaluate U V (c • shift2 N (tail2Part N p)) (((V : Operators H) ^ N) x)) y‖ =
        (12 * B)⁻¹ * ‖inner ℂ (evaluate U V (shift2 N (tail2Part N p)) (((V : Operators H) ^ N) x)) y‖ := by
    rw [hinner_scaled, norm_mul, hnorm_c]
  rw [hnorm_scaled] at hdec
  have hmul := mul_lt_mul_of_pos_left hdec h12B
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h12B), one_mul] at hmul
  have hinner_eq : inner ℂ (evaluate U V (tail2Part N p) x) y =
      inner ℂ (evaluate U V (shift2 N (tail2Part N p)) (((V : Operators H) ^ N) x)) y := by
    rw [heval_x]
  rw [hinner_eq]
  exact hmul


lemma evaluate_eq_sum_of_support_subset (U V : unitary (Operators K))
    {p : AnalyticPolynomial} {S : Finset (ℕ × ℕ)} (hs : p.support ⊆ S) :
    evaluate U V p =
      ∑ e ∈ S, p e • ((U : Operators K) ^ e.1 * (V : Operators K) ^ e.2) := by
  unfold evaluate
  rw [Finsupp.sum_of_support_subset p hs]
  intro e he
  simp

lemma inner_evaluate_eq_sum (U V : unitary (Operators K))
    {p : AnalyticPolynomial} {S : Finset (ℕ × ℕ)} (hs : p.support ⊆ S) (x y : K) :
    inner ℂ (evaluate U V p x) y =
      ∑ e ∈ S, (starRingEnd ℂ (p e)) *
        inner ℂ (((U : Operators K) ^ e.1 * (V : Operators K) ^ e.2) x) y := by
  rw [evaluate_eq_sum_of_support_subset U V hs]
  rw [ContinuousLinearMap.sum_apply]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro e he
  rw [ContinuousLinearMap.smul_apply, inner_smul_left]

end NormBound


end OMA.S_mo_515160_Proof


open OMA.S_mo_515160 Filter OMA.S_mo_515160_Proof
open scoped Topology BigOperators
universe u

theorem OMA.solution : type_of% @OMA.S_mo_515160.main := by
  intro H hAdd hInner hComplete q U V p coeff hq hQ hDecay hB hCauchy hCoeff hCoeffLim
  rcases hB with ⟨B, hBpos, hUnif⟩
  have hconv : ∀ n : ℕ, ∃ A_n : Operators H,
      Tendsto (fun j => evaluate U V (p n j)) atTop (𝓝 A_n) := by
    intro n
    have hcs : CauchySeq (fun j => evaluate U V (p n j)) := by
      rw [NormedAddCommGroup.cauchySeq_iff]
      intro ε hε
      have hε2 : 0 < ε / 2 := by positivity
      rcases hCauchy n (ε / 2) hε2 with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      intro m hm k hk
      have hb : ‖evaluate U V (p n m) - evaluate U V (p n k)‖ ≤ ε / 2 := by
        rw [← evaluate_sub]
        exact hM m hm k hk H U V hQ
      have hnorm_eq : ‖-evaluate U V (p n m) + evaluate U V (p n k)‖ =
          ‖evaluate U V (p n m) - evaluate U V (p n k)‖ := by
        rw [show -evaluate U V (p n m) + evaluate U V (p n k) =
          -(evaluate U V (p n m) - evaluate U V (p n k)) by abel]
        rw [norm_neg]
      rw [hnorm_eq]
      linarith
    exact cauchySeq_tendsto_of_complete hcs
  choose A hA using hconv
  refine ⟨A, hA, ?_⟩
  intro x y
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδpos : 0 < ε / (36 * B) := by positivity
  rcases hDecay x y (ε / (36 * B)) hδpos with ⟨N0, hN0⟩
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hN0N : N0 ≤ N := le_max_left _ _
  let δ : ℝ := ε / (36 * B)
  have hδ : δ = ε / (36 * B) := rfl
  have hdecU : ∀ r : AnalyticPolynomial, UniversalNormLE q r 1 →
      ‖inner ℂ (evaluate U V r (((U : Operators H) ^ N) x)) y‖ < δ := by
    intro r hr
    exact (hN0 N hN0N r hr).1
  have hdecV : ∀ r : AnalyticPolynomial, UniversalNormLE q r 1 →
      ‖inner ℂ (evaluate U V r (((V : Operators H) ^ N) x)) y‖ < δ := by
    intro r hr
    exact (hN0 N hN0N r hr).2
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (2 * N)).product (Finset.range (2 * N))
  have hlow_support : ∀ n j, (lowPart N (p n j)).support ⊆ S := by
    intro n j e he
    have h1 := lowPart_support_fst_lt (N := N) hN1 he
    have h2 := lowPart_support_snd_lt (N := N) hN1 he
    simp [S, Finset.mem_product, h1, h2]
  let mult : ℕ × ℕ → ℂ := fun e =>
    (dvpCoeff N e.1 : ℂ) * (dvpCoeff N e.2 : ℂ)
  let X : ℕ × ℕ → Operators H := fun e =>
    (U : Operators H) ^ e.1 * (V : Operators H) ^ e.2
  let L : ℕ → ℂ := fun n =>
    ∑ e ∈ S, (starRingEnd ℂ (mult e * coeff n e)) * inner ℂ (X e x) y
  have hL_tendsto : Tendsto L atTop (𝓝 0) := by
    have hterm : ∀ e ∈ S,
        Tendsto (fun n => (starRingEnd ℂ (mult e * coeff n e)) * inner ℂ (X e x) y)
          atTop (𝓝 0) := by
      intro e he
      have h1 : Tendsto (fun n => mult e * coeff n e) atTop (𝓝 (mult e * 0)) :=
        Filter.Tendsto.const_mul (mult e) (hCoeffLim e)
      have h2 : Tendsto (fun n => starRingEnd ℂ (mult e * coeff n e)) atTop
          (𝓝 (starRingEnd ℂ (mult e * 0))) :=
        (Complex.continuous_conj.tendsto (mult e * 0)).comp h1
      have h3 := h2.mul_const (inner ℂ (X e x) y)
      simpa using h3
    have hsum := tendsto_finset_sum S hterm
    simpa [L] using hsum
  have hlow_limit : ∀ n : ℕ,
      Tendsto (fun j => inner ℂ (evaluate U V (lowPart N (p n j)) x) y) atTop
        (𝓝 (L n)) := by
    intro n
    have hterm : ∀ e ∈ S,
        Tendsto (fun j => (starRingEnd ℂ (mult e * p n j e)) * inner ℂ (X e x) y)
          atTop (𝓝 ((starRingEnd ℂ (mult e * coeff n e)) * inner ℂ (X e x) y)) := by
      intro e he
      have h1 : Tendsto (fun j => mult e * p n j e) atTop (𝓝 (mult e * coeff n e)) :=
        Filter.Tendsto.const_mul (mult e) (hCoeff n e)
      have h2 := (Complex.continuous_conj.tendsto (mult e * coeff n e)).comp h1
      exact h2.mul_const (inner ℂ (X e x) y)
    have hsum := tendsto_finset_sum S hterm
    have heq_fun : (fun j => inner ℂ (evaluate U V (lowPart N (p n j)) x) y) =
        fun j => ∑ e ∈ S,
          (starRingEnd ℂ (mult e * p n j e)) * inner ℂ (X e x) y := by
      funext j
      rw [inner_evaluate_eq_sum U V (hlow_support n j) x y]
      apply Finset.sum_congr rfl
      intro e he
      dsimp only [X]
      congr 1
      rw [lowPart_apply]
      dsimp only [mult]
      ring
    rw [heq_fun]
    simpa [L] using hsum
  have hdecomp_eval : ∀ n j : ℕ,
      evaluate U V (p n j) =
        evaluate U V (lowPart N (p n j)) +
        evaluate U V (tail1Part N (p n j)) +
        evaluate U V (tail2Part N (p n j)) := by
    intro n j
    have h := congrArg (fun r : AnalyticPolynomial => evaluate U V r)
      (decomposition N (p n j))
    simp only [evaluate_add] at h
    exact h.symm
  have hLnorm : Tendsto (fun n => ‖L n‖) atTop (𝓝 0) := by
    simpa using hL_tendsto.norm
  rw [Metric.tendsto_atTop] at hLnorm
  rcases hLnorm (ε / 9) (by positivity) with ⟨NL, hNL⟩
  refine ⟨NL, ?_⟩
  intro n hn
  have hLn : ‖L n‖ < ε / 9 := by
    have hd := hNL n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
    exact hd
  have hdiff_lt : ∀ j : ℕ,
      ‖inner ℂ (evaluate U V (p n j) x) y -
        inner ℂ (evaluate U V (lowPart N (p n j)) x) y‖ < 4 * ε / 9 := by
    intro j
    have hT1 := weak_tail1_bound (q := q) hQ (N := N) hN1 hBpos (x := x) (y := y)
      (δ := δ) (p := p n j) (hUnif n j) hdecU
    have hT2 := weak_tail2_bound (q := q) (N := N) hN1 hBpos (x := x) (y := y)
      (δ := δ) (p := p n j) (hUnif n j) hdecV
    have hinner_decomp : inner ℂ (evaluate U V (p n j) x) y =
        inner ℂ (evaluate U V (lowPart N (p n j)) x) y +
        inner ℂ (evaluate U V (tail1Part N (p n j)) x) y +
        inner ℂ (evaluate U V (tail2Part N (p n j)) x) y := by
      rw [hdecomp_eval n j]
      simp only [ContinuousLinearMap.add_apply, inner_add_left]
    have hdiff_eq : inner ℂ (evaluate U V (p n j) x) y -
        inner ℂ (evaluate U V (lowPart N (p n j)) x) y =
        inner ℂ (evaluate U V (tail1Part N (p n j)) x) y +
        inner ℂ (evaluate U V (tail2Part N (p n j)) x) y := by
      rw [hinner_decomp]
      ring
    rw [hdiff_eq]
    have hBne : B ≠ 0 := ne_of_gt hBpos
    calc
      ‖inner ℂ (evaluate U V (tail1Part N (p n j)) x) y +
          inner ℂ (evaluate U V (tail2Part N (p n j)) x) y‖
          ≤ ‖inner ℂ (evaluate U V (tail1Part N (p n j)) x) y‖ +
            ‖inner ℂ (evaluate U V (tail2Part N (p n j)) x) y‖ := norm_add_le _ _
      _ < (4 * B) * δ + (12 * B) * δ := add_lt_add hT1 hT2
      _ = 4 * ε / 9 := by
            dsimp only [δ]
            field_simp [hBne]
            ring
  have hinner_px : Tendsto (fun j => inner ℂ (evaluate U V (p n j) x) y) atTop
      (𝓝 (inner ℂ ((A n) x) y)) := by
    have hAx : Tendsto (fun j => evaluate U V (p n j) x) atTop (𝓝 ((A n) x)) := by
      have hcont : Continuous (fun T : Operators H => T x) :=
        (ContinuousLinearMap.apply ℂ H x).continuous
      exact (hcont.tendsto (A n)).comp (hA n)
    exact Filter.Tendsto.inner hAx tendsto_const_nhds
  have hlim_sub : Tendsto (fun j =>
        inner ℂ (evaluate U V (p n j) x) y -
        inner ℂ (evaluate U V (lowPart N (p n j)) x) y) atTop
      (𝓝 (inner ℂ ((A n) x) y - L n)) := by
    exact hinner_px.sub (hlow_limit n)
  have hnorm_lim : Tendsto (fun j =>
        ‖inner ℂ (evaluate U V (p n j) x) y -
          inner ℂ (evaluate U V (lowPart N (p n j)) x) y‖) atTop
      (𝓝 ‖inner ℂ ((A n) x) y - L n‖) := hlim_sub.norm
  have hbound_lim : ‖inner ℂ ((A n) x) y - L n‖ ≤ 4 * ε / 9 :=
    le_of_tendsto hnorm_lim (Filter.Eventually.of_forall (fun j => le_of_lt (hdiff_lt j)))
  have hfinal : ‖inner ℂ ((A n) x) y‖ < ε := by
    have hsplit : inner ℂ ((A n) x) y =
        (inner ℂ ((A n) x) y - L n) + L n := by ring
    calc
      ‖inner ℂ ((A n) x) y‖
          = ‖(inner ℂ ((A n) x) y - L n) + L n‖ := congrArg norm hsplit
      _ ≤ ‖inner ℂ ((A n) x) y - L n‖ + ‖L n‖ := norm_add_le _ _
      _ ≤ 4 * ε / 9 + ‖L n‖ := by gcongr
      _ < 4 * ε / 9 + ε / 9 := by linarith
      _ = 5 * ε / 9 := by ring
      _ < ε := by linarith
  simpa [dist_zero_right] using hfinal
