import OMAStatements.S_mo_199839

open scoped ENNReal
open OMA.S_mo_199839

namespace OMA.S_mo_199839_Proof

def i0 {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
def i1 {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
def i2 {n : ℕ} (hn : 3 ≤ n) : Fin n := ⟨2, lt_of_lt_of_le (by norm_num) hn⟩

noncomputable def vec3 {n : ℕ} (hn : 3 ≤ n) (z0 z1 z2 : ℂ) : Coordinates n :=
  fun i => if i = i0 hn then z0 else if i = i1 hn then z1 else if i = i2 hn then z2 else 0

lemma vec3_i0 {n : ℕ} (hn : 3 ≤ n) (z0 z1 z2 : ℂ) : vec3 hn z0 z1 z2 (i0 hn) = z0 := by simp [vec3]
lemma vec3_i1 {n : ℕ} (hn : 3 ≤ n) (z0 z1 z2 : ℂ) : vec3 hn z0 z1 z2 (i1 hn) = z1 := by simp [vec3, i0, i1]
lemma vec3_i2 {n : ℕ} (hn : 3 ≤ n) (z0 z1 z2 : ℂ) : vec3 hn z0 z1 z2 (i2 hn) = z2 := by simp [vec3, i0, i1, i2]
lemma vec3_eq_zero_of_ne {n : ℕ} (hn : 3 ≤ n) (z0 z1 z2 : ℂ) {i : Fin n}
    (h0 : i ≠ i0 hn) (h1 : i ≠ i1 hn) (h2 : i ≠ i2 hn) : vec3 hn z0 z1 z2 i = 0 := by
  simp [vec3, h0, h1, h2]

lemma vec3_continuous {n : ℕ} (hn : 3 ≤ n) :
    Continuous (fun p : ℂ × ℂ × ℂ => vec3 hn p.1 p.2.1 p.2.2) := by
  rw [continuous_pi_iff]
  intro i
  unfold vec3
  split_ifs
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd
  · exact continuous_const

lemma sum_fin_ite3 {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ)
    (h0 : ∀ i, i ≠ i0 hn → i ≠ i1 hn → i ≠ i2 hn → f i = 0) :
    (∑ i : Fin n, f i) = f (i0 hn) + f (i1 hn) + f (i2 hn) := by
  let s : Finset (Fin n) := {i0 hn, i1 hn, i2 hn}
  have hsub : s ⊆ Finset.univ := by simp
  have hzero : ∀ x ∈ Finset.univ, x ∉ s → f x = 0 := by
    intro x _ hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h0 x hx.1 hx.2.1 hx.2.2
  rw [← Finset.sum_subset hsub hzero]
  have hdist : i0 hn ≠ i1 hn ∧ i0 hn ≠ i2 hn ∧ i1 hn ≠ i2 hn := by
    simp [i0, i1, i2]
  simp [s, hdist.1, hdist.2.1, hdist.2.2, add_assoc]

lemma norm_toLp_one {n : ℕ} (z : Coordinates n) :
    ‖WithLp.toLp (1 : ℝ≥0∞) z‖ = ∑ i, ‖z i‖ := by
  have hpos : (0:ℝ) < (1:ℝ≥0∞).toReal := by norm_num
  rw [PiLp.norm_eq_sum hpos]
  simp [Real.rpow_one]

lemma norm_toLp_top {n : ℕ} (z : Coordinates n) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) z‖ = ⨆ i, ‖z i‖ := by
  rw [PiLp.norm_eq_ciSup]

lemma norm_toLp_one_vec3 {n : ℕ} (hn : 3 ≤ n) (z0 z1 z2 : ℂ) :
    ‖WithLp.toLp (1 : ℝ≥0∞) (vec3 hn z0 z1 z2)‖ = ‖z0‖ + ‖z1‖ + ‖z2‖ := by
  rw [norm_toLp_one]
  exact sum_fin_ite3 hn (fun i => ‖vec3 hn z0 z1 z2 i‖) (by intros; simp [vec3, *])

-- Variation upper bound from Lipschitz condition on real interval

lemma eVariationOn_univ_le_of_dist_le {E : Type*} [PseudoMetricSpace E]
    (g : unitInterval → E) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ s t : unitInterval, dist (g s) (g t) ≤ K * |(s : ℝ) - (t : ℝ)|) :
    eVariationOn g Set.univ ≤ ENNReal.ofReal K := by
  rw [eVariationOn]
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  have hsum : (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)))
      ≤ ENNReal.ofReal K := by
    calc
      (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)))
          ≤ ∑ i ∈ Finset.range n,
              ENNReal.ofReal (K * |((u (i + 1) : unitInterval) : ℝ) - ((u i : unitInterval) : ℝ)|) := by
            apply Finset.sum_le_sum
            intro i _
            rw [edist_dist]
            exact ENNReal.ofReal_le_ofReal (h (u (i + 1)) (u i))
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
              K * |((u (i + 1) : unitInterval) : ℝ) - ((u i : unitInterval) : ℝ)|) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro i _
            exact mul_nonneg hK (abs_nonneg _)
      _ ≤ ENNReal.ofReal K := by
            apply ENNReal.ofReal_le_ofReal
            have hmono : ∀ i, ((u i : unitInterval) : ℝ) ≤ ((u (i + 1) : unitInterval) : ℝ) := by
              intro i
              exact_mod_cast hu (Nat.le_succ i)
            have hdiff : ∀ i, |((u (i + 1) : unitInterval) : ℝ) - ((u i : unitInterval) : ℝ)|
                = ((u (i + 1) : unitInterval) : ℝ) - ((u i : unitInterval) : ℝ) := by
              intro i
              exact abs_of_nonneg (sub_nonneg.mpr (hmono i))
            rw [Finset.sum_congr rfl (fun i _ => by rw [hdiff i])]
            rw [← Finset.mul_sum]
            have htel : (∑ i ∈ Finset.range n,
                (((u (i + 1) : unitInterval) : ℝ) - ((u i : unitInterval) : ℝ)))
                = ((u n : unitInterval) : ℝ) - ((u 0 : unitInterval) : ℝ) := by
              exact Finset.sum_range_sub (fun i => ((u i : unitInterval) : ℝ)) n
            rw [htel]
            have h0 : 0 ≤ ((u 0 : unitInterval) : ℝ) := (u 0).2.1
            have hn1 : ((u n : unitInterval) : ℝ) ≤ 1 := (u n).2.2
            have hle1 : ((u n : unitInterval) : ℝ) - ((u 0 : unitInterval) : ℝ) ≤ 1 := by linarith
            calc K * (((u n : unitInterval) : ℝ) - ((u 0 : unitInterval) : ℝ))
                ≤ K * 1 := by exact mul_le_mul_of_nonneg_left hle1 hK
              _ = K := by ring
  exact hsum

lemma edist_add_edist_le_eVariationOn {E : Type*} [PseudoEMetricSpace E]
    (g : unitInterval → E) (t : unitInterval) :
    edist (g 0) (g t) + edist (g t) (g 1) ≤ eVariationOn g Set.univ := by
  let u : ℕ → unitInterval := fun i => if i = 0 then 0 else if i = 1 then t else 1
  have hu : Monotone u := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases h0 : i = 0
    · subst h0; simp [u]
    · by_cases h1 : i = 1
      · subst h1; simp [u, h0]; exact t.2.2
      · have hi2 : i + 1 ≠ 0 := by omega
        have hi2' : i + 1 ≠ 1 := by omega
        simp [u, h0, h1]
  have h := eVariationOn.sum_le (f := g) (s := Set.univ) (n := 2) hu (fun i => by simp)
  simpa [u, Finset.sum_range_succ, edist_comm] using h

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma edist_toLp_eq {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (z w : Coordinates n) :
    edist (WithLp.toLp p z) (WithLp.toLp p w)
      = ENNReal.ofReal ‖WithLp.toLp p (z - w)‖ := by
  rw [edist_dist, dist_eq_norm]
  rfl

lemma edist_endpoints_le_curveLength {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : Curve n) :
    edist (WithLp.toLp p (γ 0)) (WithLp.toLp p (γ 1)) ≤ curveLength p γ := by
  unfold curveLength
  exact eVariationOn.edist_le (fun t => WithLp.toLp p (γ t)) (by simp) (by simp)

lemma edist_add_edist_le_curveLength {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : Curve n) (t : unitInterval) :
    edist (WithLp.toLp p (γ 0)) (WithLp.toLp p (γ t))
      + edist (WithLp.toLp p (γ t)) (WithLp.toLp p (γ 1)) ≤ curveLength p γ := by
  unfold curveLength
  exact edist_add_edist_le_eVariationOn (fun s => WithLp.toLp p (γ s)) t

lemma vec3_sub {n : ℕ} (hn : 3 ≤ n) (a0 a1 a2 b0 b1 b2 : ℂ) :
    vec3 hn a0 a1 a2 - vec3 hn b0 b1 b2 = vec3 hn (a0 - b0) (a1 - b1) (a2 - b2) := by
  funext i
  simp only [Pi.sub_apply, vec3]
  split_ifs <;> simp

lemma norm_toLp_one_vec3_sub {n : ℕ} (hn : 3 ≤ n) (a0 a1 a2 b0 b1 b2 : ℂ) :
    ‖WithLp.toLp (1 : ℝ≥0∞) (vec3 hn a0 a1 a2 - vec3 hn b0 b1 b2)‖
      = ‖a0 - b0‖ + ‖a1 - b1‖ + ‖a2 - b2‖ := by
  rw [vec3_sub, norm_toLp_one_vec3]

lemma norm_toLp_top_vec3_sub {n : ℕ} (hn : 3 ≤ n) (a0 a1 a2 b0 b1 b2 : ℂ) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (vec3 hn a0 a1 a2 - vec3 hn b0 b1 b2)‖
      = ⨆ i : Fin n, ‖(vec3 hn a0 a1 a2 - vec3 hn b0 b1 b2) i‖ := by
  rw [norm_toLp_top]

-- p=1 q=1 example

noncomputable def c_p1_q1 (n : ℕ) (hn : 3 ≤ n) : Curve n :=
  ContinuousMap.mk (toFun := fun t : unitInterval =>
      vec3 hn (((1 - (t : ℝ) : ℝ) : ℂ)) ((min (t : ℝ) (1/2) : ℝ) : ℂ)
        ((max ((t : ℝ) - 1/2) 0 : ℝ) : ℂ))
    (continuous_toFun := by
      have hcont : Continuous (fun t : unitInterval =>
          (((1 - (t : ℝ) : ℝ) : ℂ),
            (((min (t : ℝ) (1/2) : ℝ)) : ℂ),
            (((max ((t : ℝ) - 1/2) 0 : ℝ)) : ℂ))) := by
        refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
        · exact Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
        · exact Complex.continuous_ofReal.comp (continuous_subtype_val.min continuous_const)
        · exact Complex.continuous_ofReal.comp ((continuous_subtype_val.sub continuous_const).max continuous_const)
      simpa [Function.comp_def] using (vec3_continuous hn).comp hcont)

lemma norm_one_c_p1_q1 (n : ℕ) (hn : 3 ≤ n) (t : unitInterval) :
    ‖WithLp.toLp (1 : ℝ≥0∞) (c_p1_q1 n hn t)‖ = 1 := by
  change ‖WithLp.toLp (1 : ℝ≥0∞) (vec3 hn (((1 - (t : ℝ) : ℝ) : ℂ))
    ((min (t : ℝ) (1/2) : ℝ) : ℂ) ((max ((t : ℝ) - 1/2) 0 : ℝ) : ℂ))‖ = 1
  rw [norm_toLp_one_vec3]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h1 : ‖((1 - (t : ℝ) : ℝ) : ℂ)‖ = 1 - (t : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h2 : ‖(((min (t : ℝ) (1/2) : ℝ)) : ℂ)‖ = min (t : ℝ) (1/2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min ht0 (by norm_num))]
  have h3 : ‖((max ((t : ℝ) - 1/2) 0 : ℝ) : ℂ)‖ = max ((t : ℝ) - 1/2) 0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  rw [h1, h2, h3]
  rcases le_total (t : ℝ) (1/2) with hle | hle
  · rw [min_eq_left hle, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right hle, max_eq_left (by linarith)]
    ring

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma min_add_max_sub (x c : ℝ) : min x c + max (x - c) 0 = x := by
  rw [min_def, max_def]
  split_ifs with h1 h2 h3 <;> linarith

lemma lip_p1q1_aux_le (a b c : ℝ) (hab : a ≤ b) :
    |a - b| + |min a c - min b c| + |max (a - c) 0 - max (b - c) 0| = 2 * (b - a) := by
  have h1 : |a - b| = b - a := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  have h2 : |min a c - min b c| = min b c - min a c := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (min_le_min_right c hab))]
  have h3 : |max (a - c) 0 - max (b - c) 0| = max (b - c) 0 - max (a - c) 0 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (max_le_max_right 0 (by linarith)))]
  rw [h1, h2, h3]
  linarith [min_add_max_sub a c, min_add_max_sub b c]

lemma lip_p1q1_aux (a b c : ℝ) :
    |a - b| + |min a c - min b c| + |max (a - c) 0 - max (b - c) 0| = 2 * |a - b| := by
  rcases le_total a b with hab | hab
  · rw [lip_p1q1_aux_le a b c hab]
    have hb : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [hb]
  · have h := lip_p1q1_aux_le b a c hab
    rw [abs_sub_comm a b, abs_sub_comm (min a c) (min b c),
      abs_sub_comm (max (a - c) 0) (max (b - c) 0), h]
    have hb : |b - a| = a - b := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [hb]

lemma c_p1_q1_apply_zero (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    c_p1_q1 n hn 0 i = vec3 hn 1 0 0 i := by
  change vec3 hn (((1 - (0 : ℝ) : ℝ) : ℂ)) ((min (0 : ℝ) (1/2) : ℝ) : ℂ)
    ((max ((0 : ℝ) - 1/2) 0 : ℝ) : ℂ) i = vec3 hn 1 0 0 i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_p1_q1_zero (n : ℕ) (hn : 3 ≤ n) :
    c_p1_q1 n hn 0 = vec3 hn 1 0 0 := by
  funext i
  exact c_p1_q1_apply_zero n hn i

lemma c_p1_q1_apply_one (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    c_p1_q1 n hn 1 i = vec3 hn 0 (1/2 : ℂ) (1/2 : ℂ) i := by
  change vec3 hn (((1 - (1 : ℝ) : ℝ) : ℂ)) ((min (1 : ℝ) (1/2) : ℝ) : ℂ)
    ((max ((1 : ℝ) - 1/2) 0 : ℝ) : ℂ) i = vec3 hn 0 (1/2 : ℂ) (1/2 : ℂ) i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_p1_q1_dist_le (n : ℕ) (hn : 3 ≤ n) (s t : unitInterval) :
    dist (WithLp.toLp (1 : ℝ≥0∞) (c_p1_q1 n hn s))
        (WithLp.toLp (1 : ℝ≥0∞) (c_p1_q1 n hn t))
      ≤ 2 * |(s : ℝ) - (t : ℝ)| := by
  rw [dist_eq_norm]
  have hsub : WithLp.toLp (1 : ℝ≥0∞) (c_p1_q1 n hn s)
      - WithLp.toLp (1 : ℝ≥0∞) (c_p1_q1 n hn t)
      = WithLp.toLp (1 : ℝ≥0∞) (c_p1_q1 n hn s - c_p1_q1 n hn t) := by simp
  rw [hsub]
  have hfun : c_p1_q1 n hn s - c_p1_q1 n hn t
      = vec3 hn
          (((1 - (s : ℝ) : ℝ) : ℂ) - ((1 - (t : ℝ) : ℝ) : ℂ))
          (((min (s : ℝ) (1/2) : ℝ) : ℂ) - ((min (t : ℝ) (1/2) : ℝ) : ℂ))
          (((max ((s : ℝ) - 1/2) 0 : ℝ) : ℂ) - ((max ((t : ℝ) - 1/2) 0 : ℝ) : ℂ)) := by
    funext i
    change (vec3 hn (((1 - (s : ℝ) : ℝ) : ℂ)) ((min (s : ℝ) (1/2) : ℝ) : ℂ)
        ((max ((s : ℝ) - 1/2) 0 : ℝ) : ℂ)
      - vec3 hn (((1 - (t : ℝ) : ℝ) : ℂ)) ((min (t : ℝ) (1/2) : ℝ) : ℂ)
        ((max ((t : ℝ) - 1/2) 0 : ℝ) : ℂ)) i
      = vec3 hn
          (((1 - (s : ℝ) : ℝ) : ℂ) - ((1 - (t : ℝ) : ℝ) : ℂ))
          (((min (s : ℝ) (1/2) : ℝ) : ℂ) - ((min (t : ℝ) (1/2) : ℝ) : ℂ))
          (((max ((s : ℝ) - 1/2) 0 : ℝ) : ℂ) - ((max ((t : ℝ) - 1/2) 0 : ℝ) : ℂ)) i
    rw [vec3_sub]
  rw [hfun, norm_toLp_one_vec3]
  have hnormreal : ∀ (a : ℂ), ‖a‖ = ‖a‖ := fun a => rfl
  have hcast : ∀ (a : ℝ), ‖(a : ℂ)‖ = |a| := by
    intro a; rw [Complex.norm_real, Real.norm_eq_abs]
  have hsub0 : ∀ (x y : ℝ), ‖((x : ℝ) : ℂ) - ((y : ℝ) : ℂ)‖ = |x - y| := by
    intro x y; rw [← Complex.ofReal_sub, hcast]
  rw [hsub0, hsub0, hsub0]
  have hdiff1 : ((1 - (s : ℝ) : ℝ) - (1 - (t : ℝ))) = -((s:ℝ)-(t:ℝ)) := by ring
  rw [hdiff1, abs_neg]
  have := lip_p1q1_aux (s : ℝ) (t : ℝ) (1/2)
  linarith

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma vec3_smul {n : ℕ} (hn : 3 ≤ n) (c z0 z1 z2 : ℂ) :
    c • vec3 hn z0 z1 z2 = vec3 hn (c * z0) (c * z1) (c * z2) := by
  funext i
  simp only [Pi.smul_apply, vec3, smul_eq_mul]
  split_ifs <;> simp

noncomputable def x1 (n : ℕ) (hn : 3 ≤ n) : Coordinates n := vec3 hn 1 0 0
noncomputable def y11 (n : ℕ) (hn : 3 ≤ n) : Coordinates n := vec3 hn 0 (1/2 : ℂ) (1/2 : ℂ)

lemma norm_one_x1 (n : ℕ) (hn : 3 ≤ n) :
    ‖WithLp.toLp (1 : ℝ≥0∞) (x1 n hn)‖ = 1 := by
  rw [x1, norm_toLp_one_vec3]
  norm_num [Complex.norm_real]

lemma norm_one_y11 (n : ℕ) (hn : 3 ≤ n) :
    ‖WithLp.toLp (1 : ℝ≥0∞) (y11 n hn)‖ = 1 := by
  rw [y11, norm_toLp_one_vec3]
  norm_num [Complex.norm_real]

lemma nonprop_x1_y11 (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ x1 n hn = c • y11 n hn := by
  rintro ⟨c, hc, h⟩
  have hcoord := congrFun h (i2 hn)
  rw [x1, y11, vec3_smul, vec3_i2, vec3_i2] at hcoord
  have hz : c * (1/2 : ℂ) = 0 := by simpa using hcoord.symm
  have hc0 : c = 0 := (mul_eq_zero.mp hz).resolve_right (by norm_num)
  rw [hc0] at hc
  simp at hc

lemma admissible_c_p1_q1 (n : ℕ) (hn : 3 ≤ n) :
    Admissible (1 : ℝ≥0∞) (x1 n hn) (y11 n hn) (c_p1_q1 n hn) := by
  refine ⟨norm_one_c_p1_q1 n hn, ?_, 1, by simp, ?_⟩
  · rw [c_p1_q1_zero]; rfl
  · funext i
    rw [c_p1_q1_apply_one n hn i]
    simp [y11]

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma x1_sub_smul_y11 (n : ℕ) (hn : 3 ≤ n) (c : ℂ) :
    x1 n hn - c • y11 n hn = vec3 hn 1 (-(c * (1/2 : ℂ))) (-(c * (1/2 : ℂ))) := by
  rw [x1, y11, vec3_smul]
  rw [vec3_sub]
  have hz : c * 0 = (0 : ℂ) := by ring
  rw [hz]
  congr 1 <;> ring

lemma norm_one_x1_sub_smul_y11 (n : ℕ) (hn : 3 ≤ n) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖WithLp.toLp (1 : ℝ≥0∞) (x1 n hn - c • y11 n hn)‖ = 2 := by
  rw [x1_sub_smul_y11 n hn c, norm_toLp_one_vec3]
  have h1 : ‖(1 : ℂ)‖ = 1 := by simp
  have h2 : ‖-(c * (1/2 : ℂ))‖ = 1 / 2 := by
    rw [norm_neg, norm_mul, hc]
    norm_num [Complex.norm_real]
  rw [h1, h2]
  norm_num

lemma curveLength_one_ge_two (n : ℕ) (hn : 3 ≤ n) (δ : Curve n)
    (hδ : Admissible (1 : ℝ≥0∞) (x1 n hn) (y11 n hn) δ) :
    ENNReal.ofReal 2 ≤ curveLength (1 : ℝ≥0∞) δ := by
  rcases hδ with ⟨hunit, h0, c, hc, h1⟩
  have hlow := edist_endpoints_le_curveLength (1 : ℝ≥0∞) δ
  rw [h0, h1, edist_toLp_eq] at hlow
  rw [norm_one_x1_sub_smul_y11 n hn c hc] at hlow
  exact hlow

lemma curveLength_one_c_p1_q1_le_two (n : ℕ) (hn : 3 ≤ n) :
    curveLength (1 : ℝ≥0∞) (c_p1_q1 n hn) ≤ ENNReal.ofReal 2 := by
  unfold curveLength
  exact eVariationOn_univ_le_of_dist_le (fun t => WithLp.toLp (1 : ℝ≥0∞) (c_p1_q1 n hn t))
    (by norm_num) (c_p1_q1_dist_le n hn)

lemma isShortest_c_p1_q1 (n : ℕ) (hn : 3 ≤ n) :
    IsShortest (1 : ℝ≥0∞) (1 : ℝ≥0∞) (x1 n hn) (y11 n hn) (c_p1_q1 n hn) := by
  refine ⟨admissible_c_p1_q1 n hn, ?_, ?_⟩
  · exact lt_of_le_of_lt (curveLength_one_c_p1_q1_le_two n hn) ENNReal.ofReal_lt_top
  · intro δ hδ
    exact le_trans (curveLength_one_c_p1_q1_le_two n hn)
      (curveLength_one_ge_two n hn δ hδ)

noncomputable def half_unitInterval : unitInterval := ⟨1/2, by norm_num⟩

lemma coord_eq_of_mem_span_x1_y11 (n : ℕ) (hn : 3 ≤ n) {z : Coordinates n}
    (hz : z ∈ Submodule.span ℂ ({x1 n hn, y11 n hn} : Set (Coordinates n))) :
    z (i1 hn) = z (i2 hn) := by
  rw [Submodule.mem_span_pair] at hz
  rcases hz with ⟨a, b, rfl⟩
  simp [Pi.add_apply, Pi.smul_apply, x1, y11, vec3_i1, vec3_i2]

lemma c_p1_q1_half (n : ℕ) (hn : 3 ≤ n) :
    c_p1_q1 n hn half_unitInterval = vec3 hn (1/2 : ℂ) (1/2 : ℂ) 0 := by
  funext i
  change vec3 hn (((1 - ((1/2 : ℝ)) : ℝ) : ℂ))
    ((min ((1/2 : ℝ)) (1/2) : ℝ) : ℂ)
    ((max (((1/2 : ℝ)) - 1/2) 0 : ℝ) : ℂ) i
    = vec3 hn (1/2 : ℂ) (1/2 : ℂ) 0 i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_p1_q1_half_outside (n : ℕ) (hn : 3 ≤ n) :
    c_p1_q1 n hn half_unitInterval ∉
      Submodule.span ℂ ({x1 n hn, y11 n hn} : Set (Coordinates n)) := by
  intro hmem
  have h := coord_eq_of_mem_span_x1_y11 n hn hmem
  rw [c_p1_q1_half n hn, vec3_i1, vec3_i2] at h
  norm_num at h

lemma fails_p1_q1 (n : ℕ) (hn : 3 ≤ n) :
    ¬ HasProjectiveGeodesics n (1 : ℝ≥0∞) (1 : ℝ≥0∞) := by
  intro H
  obtain ⟨_, hallshort⟩ := H (x1 n hn) (y11 n hn)
    (norm_one_x1 n hn) (norm_one_y11 n hn) (nonprop_x1_y11 n hn)
  exact c_p1_q1_half_outside n hn
    (hallshort (c_p1_q1 n hn) (isShortest_c_p1_q1 n hn) half_unitInterval)

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

noncomputable def y1top (n : ℕ) (hn : 3 ≤ n) : Coordinates n := vec3 hn 0 1 1

lemma norm_one_x1_top (n : ℕ) (hn : 3 ≤ n) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (x1 n hn)‖ = 1 := by
  rw [x1, norm_toLp_top]
  apply le_antisymm
  · apply Real.iSup_le _ (by norm_num)
    intro i
    by_cases h0 : i = i0 hn
    · subst h0; rw [vec3_i0]; simp
    · have hz : vec3 hn (1:ℂ) 0 0 i = 0 := by
        by_cases h1 : i = i1 hn
        · subst h1; exact vec3_i1 hn (1:ℂ) 0 0
        · by_cases h2 : i = i2 hn
          · subst h2; exact vec3_i2 hn (1:ℂ) 0 0
          · exact vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2
      rw [hz]; simp
  · have hle := le_ciSup (Set.finite_range (fun i : Fin n => ‖x1 n hn i‖)).bddAbove (i0 hn)
    rw [x1, vec3_i0] at hle
    simpa using hle

lemma norm_one_y1top (n : ℕ) (hn : 3 ≤ n) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (y1top n hn)‖ = 1 := by
  rw [y1top, norm_toLp_top]
  apply le_antisymm
  · apply Real.iSup_le _ (by norm_num)
    intro i
    by_cases h0 : i = i0 hn
    · subst h0; rw [vec3_i0]; simp
    · by_cases h1 : i = i1 hn
      · subst h1; rw [vec3_i1]; simp
      · by_cases h2 : i = i2 hn
        · subst h2; rw [vec3_i2]; simp
        · rw [vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2]; simp
  · have hle := le_ciSup (Set.finite_range (fun i : Fin n => ‖y1top n hn i‖)).bddAbove (i1 hn)
    rw [y1top, vec3_i1] at hle
    simpa using hle

lemma nonprop_x1_y1top (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ x1 n hn = c • y1top n hn := by
  rintro ⟨c, hc, h⟩
  have hcoord := congrFun h (i1 hn)
  rw [x1, y1top, vec3_smul, vec3_i1, vec3_i1] at hcoord
  have hc0 : c = 0 := by simpa using hcoord.symm
  rw [hc0] at hc
  simp at hc

noncomputable def c_p1_qtop (n : ℕ) (hn : 3 ≤ n) : Curve n :=
  ContinuousMap.mk (toFun := fun t : unitInterval =>
      vec3 hn
        (((min (1:ℝ) (3 - 3 * (t : ℝ)) : ℝ) : ℂ))
        (((min (3 * (t : ℝ)) 1 : ℝ) : ℂ))
        (((min 1 (max 0 (3 * (t : ℝ) - 1)) : ℝ) : ℂ)))
    (continuous_toFun := by
      let f : unitInterval → ℂ := fun t =>
        ((min (1:ℝ) (3 - 3 * (t : ℝ)) : ℝ) : ℂ)
      let g : unitInterval → ℂ := fun t =>
        ((min (3 * (t : ℝ)) 1 : ℝ) : ℂ)
      let h : unitInterval → ℂ := fun t =>
        ((min 1 (max 0 (3 * (t : ℝ) - 1)) : ℝ) : ℂ)
      have hf : Continuous f := by
        apply Complex.continuous_ofReal.comp
        exact continuous_const.min
          (continuous_const.sub (continuous_const.mul continuous_subtype_val))
      have hg : Continuous g := by
        apply Complex.continuous_ofReal.comp
        exact (continuous_const.mul continuous_subtype_val).min continuous_const
      have hh : Continuous h := by
        apply Complex.continuous_ofReal.comp
        exact continuous_const.min
          (continuous_const.max
            ((continuous_const.mul continuous_subtype_val).sub continuous_const))
      have hcont : Continuous (fun t : unitInterval => (f t, g t, h t)) :=
        Continuous.prodMk hf (Continuous.prodMk hg hh)
      simpa [Function.comp_def, f, g, h] using (vec3_continuous hn).comp hcont)

lemma c_p1_qtop_norm_one (n : ℕ) (hn : 3 ≤ n) (t : unitInterval) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (c_p1_qtop n hn t)‖ = 1 := by
  let a : ℝ := min (1:ℝ) (3 - 3 * (t : ℝ))
  let b : ℝ := min (3 * (t : ℝ)) 1
  let d : ℝ := min 1 (max 0 (3 * (t : ℝ) - 1))
  change ‖WithLp.toLp (⊤ : ℝ≥0∞) (vec3 hn (a:ℂ) (b:ℂ) (d:ℂ))‖ = 1
  rw [norm_toLp_top]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have ha0 : 0 ≤ a := le_min (by norm_num) (by linarith)
  have hb0 : 0 ≤ b := le_min (by linarith) (by norm_num)
  have hd0 : 0 ≤ d := le_min (by norm_num) (le_max_left _ _)
  apply le_antisymm
  · apply Real.iSup_le _ (by norm_num)
    intro i
    by_cases h0 : i = i0 hn
    · subst h0; rw [vec3_i0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
      exact min_le_left _ _
    · by_cases h1 : i = i1 hn
      · subst h1; rw [vec3_i1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
        exact min_le_right _ _
      · by_cases h2 : i = i2 hn
        · subst h2; rw [vec3_i2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd0]
          exact min_le_left _ _
        · rw [vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2]; simp
  · rcases le_total (t : ℝ) (2/3) with hle | hle
    · have h := le_ciSup (Set.finite_range (fun i : Fin n =>
        ‖(vec3 hn (a:ℂ) (b:ℂ) (d:ℂ)) i‖)).bddAbove (i0 hn)
      rw [vec3_i0] at h
      have hval : ‖(a:ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : a = 1 := by
          unfold a; rw [min_eq_left]; linarith
        rw [this]; norm_num
      rw [hval] at h; exact h
    · have h := le_ciSup (Set.finite_range (fun i : Fin n =>
        ‖(vec3 hn (a:ℂ) (b:ℂ) (d:ℂ)) i‖)).bddAbove (i1 hn)
      rw [vec3_i1] at h
      have hval : ‖(b:ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : b = 1 := by
          unfold b; rw [min_eq_right]; linarith
        rw [this]; norm_num
      rw [hval] at h; exact h

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

noncomputable def p1t_f0 (t : ℝ) : ℝ := min 1 (3 - 3 * t)
noncomputable def p1t_f1 (t : ℝ) : ℝ := min (3 * t) 1
noncomputable def p1t_f2 (t : ℝ) : ℝ := min 1 (max 0 (3 * t - 1))

lemma p1t_id (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p1t_f1 t + p1t_f2 t - p1t_f0 t = 3 * t - 1 := by
  unfold p1t_f0 p1t_f1 p1t_f2
  rcases le_total t (1/3) with h | h
  · have h3t : 3 * t ≤ 1 := by linarith
    have hmax : max 0 (3 * t - 1) = 0 := max_eq_left (by linarith)
    have hmin0 : min 1 (3 - 3 * t) = 1 := min_eq_left (by linarith)
    rw [min_eq_left h3t, hmax, min_eq_right (by norm_num : (0:ℝ) ≤ 1), hmin0]
    ring
  · rcases le_total t (2/3) with h2 | h2
    · have h3ta : 1 ≤ 3 * t := by linarith
      have hmax : max 0 (3 * t - 1) = 3 * t - 1 := max_eq_right (by linarith)
      have hmin2 : min 1 (3 * t - 1) = 3 * t - 1 := min_eq_right (by linarith)
      have hmin0 : min 1 (3 - 3 * t) = 1 := min_eq_left (by linarith)
      rw [min_eq_right h3ta, hmax, hmin2, hmin0]
      ring
    · have h3ta : 1 ≤ 3 * t := by linarith
      have hmax : max 0 (3 * t - 1) = 3 * t - 1 := max_eq_right (by linarith)
      have hmin2 : min 1 (3 * t - 1) = 1 := min_eq_left (by linarith)
      have hmin0 : min 1 (3 - 3 * t) = 3 - 3 * t := min_eq_right (by linarith)
      rw [min_eq_right h3ta, hmax, hmin2, hmin0]
      ring

lemma p1t_abs_aux (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a ≤ b) :
    |p1t_f0 a - p1t_f0 b| + |p1t_f1 a - p1t_f1 b| + |p1t_f2 a - p1t_f2 b|
      = 3 * (b - a) := by
  have h0mono : p1t_f0 b ≤ p1t_f0 a := by
    unfold p1t_f0
    exact min_le_min_left 1 (show 3 - 3 * b ≤ 3 - 3 * a by linarith)
  have h1mono : p1t_f1 a ≤ p1t_f1 b := by
    unfold p1t_f1
    exact min_le_min_right 1 (show 3 * a ≤ 3 * b by linarith)
  have h2mono : p1t_f2 a ≤ p1t_f2 b := by
    unfold p1t_f2
    exact min_le_min_left 1 (max_le_max_left 0 (show 3 * a - 1 ≤ 3 * b - 1 by linarith))
  have h0 : |p1t_f0 a - p1t_f0 b| = p1t_f0 a - p1t_f0 b :=
    abs_of_nonneg (sub_nonneg.mpr h0mono)
  have h1 : |p1t_f1 a - p1t_f1 b| = p1t_f1 b - p1t_f1 a := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1mono)]
  have h2 : |p1t_f2 a - p1t_f2 b| = p1t_f2 b - p1t_f2 a := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2mono)]
  rw [h0, h1, h2]
  have ida := p1t_id a ha0 ha1
  have idb := p1t_id b hb0 hb1
  linarith

lemma p1t_abs (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |p1t_f0 a - p1t_f0 b| + |p1t_f1 a - p1t_f1 b| + |p1t_f2 a - p1t_f2 b|
      = 3 * |a - b| := by
  rcases le_total a b with hab | hab
  · rw [p1t_abs_aux a b ha0 ha1 hb0 hb1 hab]
    have hb : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hb]
  · rw [abs_sub_comm a b, abs_sub_comm (p1t_f0 a) (p1t_f0 b),
      abs_sub_comm (p1t_f1 a) (p1t_f1 b), abs_sub_comm (p1t_f2 a) (p1t_f2 b),
      p1t_abs_aux b a hb0 hb1 ha0 ha1 hab]
    have hb : |b - a| = a - b := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hb]

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma c_p1_qtop_apply_zero (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    c_p1_qtop n hn 0 i = vec3 hn 1 0 0 i := by
  change vec3 hn
    (((min (1:ℝ) (3 - 3 * ((0:unitInterval) : ℝ)) : ℝ) : ℂ))
    (((min (3 * ((0:unitInterval) : ℝ)) 1 : ℝ) : ℂ))
    (((min 1 (max 0 (3 * ((0:unitInterval) : ℝ) - 1)) : ℝ) : ℂ)) i
    = vec3 hn (1:ℂ) 0 0 i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_p1_qtop_zero (n : ℕ) (hn : 3 ≤ n) :
    c_p1_qtop n hn 0 = x1 n hn := by
  funext i
  rw [c_p1_qtop_apply_zero n hn i, x1]

lemma c_p1_qtop_apply_one (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    c_p1_qtop n hn 1 i = vec3 hn 0 1 1 i := by
  change vec3 hn
    (((min (1:ℝ) (3 - 3 * ((1:unitInterval) : ℝ)) : ℝ) : ℂ))
    (((min (3 * ((1:unitInterval) : ℝ)) 1 : ℝ) : ℂ))
    (((min 1 (max 0 (3 * ((1:unitInterval) : ℝ) - 1)) : ℝ) : ℂ)) i
    = vec3 hn (0:ℂ) 1 1 i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_p1_qtop_one (n : ℕ) (hn : 3 ≤ n) :
    c_p1_qtop n hn 1 = y1top n hn := by
  funext i
  rw [c_p1_qtop_apply_one n hn i, y1top]

lemma c_p1_qtop_dist_le (n : ℕ) (hn : 3 ≤ n) (s t : unitInterval) :
    dist (WithLp.toLp (1 : ℝ≥0∞) (c_p1_qtop n hn s))
        (WithLp.toLp (1 : ℝ≥0∞) (c_p1_qtop n hn t))
      ≤ 3 * |(s : ℝ) - (t : ℝ)| := by
  rw [dist_eq_norm]
  have hsub : WithLp.toLp (1 : ℝ≥0∞) (c_p1_qtop n hn s)
      - WithLp.toLp (1 : ℝ≥0∞) (c_p1_qtop n hn t)
      = WithLp.toLp (1 : ℝ≥0∞) (c_p1_qtop n hn s - c_p1_qtop n hn t) := by simp
  rw [hsub]
  have hfun : c_p1_qtop n hn s - c_p1_qtop n hn t
      = vec3 hn
          (((min (1:ℝ) (3 - 3 * (s : ℝ)) : ℝ) : ℂ)
            - ((min (1:ℝ) (3 - 3 * (t : ℝ)) : ℝ) : ℂ))
          (((min (3 * (s : ℝ)) 1 : ℝ) : ℂ)
            - ((min (3 * (t : ℝ)) 1 : ℝ) : ℂ))
          (((min 1 (max 0 (3 * (s : ℝ) - 1)) : ℝ) : ℂ)
            - ((min 1 (max 0 (3 * (t : ℝ) - 1)) : ℝ) : ℂ)) := by
    funext i
    change (vec3 hn _ _ _ - vec3 hn _ _ _) i = vec3 hn _ _ _ i
    rw [vec3_sub]
  rw [hfun, norm_toLp_one_vec3]
  have hcast : ∀ (a : ℝ), ‖(a : ℂ)‖ = |a| := by
    intro a; rw [Complex.norm_real, Real.norm_eq_abs]
  have hsub0 : ∀ (x y : ℝ), ‖((x : ℝ) : ℂ) - ((y : ℝ) : ℂ)‖ = |x - y| := by
    intro x y; rw [← Complex.ofReal_sub, hcast]
  rw [hsub0, hsub0, hsub0]
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have habs := p1t_abs (s : ℝ) (t : ℝ) hs0 hs1 ht0 ht1
  exact le_of_eq (by simpa [p1t_f0, p1t_f1, p1t_f2] using habs)

lemma admissible_c_p1_qtop (n : ℕ) (hn : 3 ≤ n) :
    Admissible (⊤ : ℝ≥0∞) (x1 n hn) (y1top n hn) (c_p1_qtop n hn) := by
  refine ⟨c_p1_qtop_norm_one n hn, ?_, 1, by simp, ?_⟩
  · rw [c_p1_qtop_zero]
  · funext i
    rw [c_p1_qtop_apply_one n hn i]
    simp [y1top]

lemma y1top_smul_coords (n : ℕ) (hn : 3 ≤ n) (c : ℂ) :
    c • y1top n hn = vec3 hn 0 c c := by
  rw [y1top, vec3_smul]
  simp

lemma x1_sub_smul_y1top (n : ℕ) (hn : 3 ≤ n) (c : ℂ) :
    x1 n hn - c • y1top n hn = vec3 hn 1 (-c) (-c) := by
  rw [x1, y1top_smul_coords, vec3_sub]
  simp [mul_zero, sub_zero, zero_sub]

lemma norm_one_x1_sub_smul_y1top (n : ℕ) (hn : 3 ≤ n) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖WithLp.toLp (1 : ℝ≥0∞) (x1 n hn - c • y1top n hn)‖ = 3 := by
  rw [x1_sub_smul_y1top, norm_toLp_one_vec3]
  have h1 : ‖(1:ℂ)‖ = 1 := by simp
  have h2 : ‖(-c)‖ = 1 := by rw [norm_neg, hc]
  rw [h1, h2]; norm_num

lemma curveLength_one_ge_three (n : ℕ) (hn : 3 ≤ n) (δ : Curve n)
    (hδ : Admissible (⊤ : ℝ≥0∞) (x1 n hn) (y1top n hn) δ) :
    ENNReal.ofReal 3 ≤ curveLength (1 : ℝ≥0∞) δ := by
  rcases hδ with ⟨hunit, h0, c, hc, h1⟩
  have hlow := edist_endpoints_le_curveLength (1 : ℝ≥0∞) δ
  rw [h0, h1, edist_toLp_eq] at hlow
  rw [norm_one_x1_sub_smul_y1top n hn c hc] at hlow
  exact hlow

lemma curveLength_one_c_p1_qtop_le_three (n : ℕ) (hn : 3 ≤ n) :
    curveLength (1 : ℝ≥0∞) (c_p1_qtop n hn) ≤ ENNReal.ofReal 3 := by
  unfold curveLength
  exact eVariationOn_univ_le_of_dist_le (fun t => WithLp.toLp (1 : ℝ≥0∞) (c_p1_qtop n hn t))
    (by norm_num) (c_p1_qtop_dist_le n hn)

lemma isShortest_c_p1_qtop (n : ℕ) (hn : 3 ≤ n) :
    IsShortest (1 : ℝ≥0∞) (⊤ : ℝ≥0∞) (x1 n hn) (y1top n hn) (c_p1_qtop n hn) := by
  refine ⟨admissible_c_p1_qtop n hn, ?_, ?_⟩
  · exact lt_of_le_of_lt (curveLength_one_c_p1_qtop_le_three n hn) ENNReal.ofReal_lt_top
  · intro δ hδ
    exact le_trans (curveLength_one_c_p1_qtop_le_three n hn)
      (curveLength_one_ge_three n hn δ hδ)

lemma coord_eq_of_mem_span_x1_y1top (n : ℕ) (hn : 3 ≤ n) {z : Coordinates n}
    (hz : z ∈ Submodule.span ℂ ({x1 n hn, y1top n hn} : Set (Coordinates n))) :
    z (i1 hn) = z (i2 hn) := by
  rw [Submodule.mem_span_pair] at hz
  rcases hz with ⟨a, b, rfl⟩
  simp [Pi.add_apply, Pi.smul_apply, x1, y1top, vec3_i1, vec3_i2]

noncomputable def third_unitInterval : unitInterval := ⟨1/3, by norm_num⟩

lemma c_p1_qtop_third (n : ℕ) (hn : 3 ≤ n) :
    c_p1_qtop n hn third_unitInterval = vec3 hn 1 1 0 := by
  funext i
  change vec3 hn
    (((min (1:ℝ) (3 - 3 * ((1/3:ℝ))) : ℝ) : ℂ))
    (((min (3 * ((1/3:ℝ))) 1 : ℝ) : ℂ))
    (((min 1 (max 0 (3 * ((1/3:ℝ)) - 1)) : ℝ) : ℂ)) i
    = vec3 hn (1:ℂ) 1 0 i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_p1_qtop_third_outside (n : ℕ) (hn : 3 ≤ n) :
    c_p1_qtop n hn third_unitInterval ∉
      Submodule.span ℂ ({x1 n hn, y1top n hn} : Set (Coordinates n)) := by
  intro hmem
  have h := coord_eq_of_mem_span_x1_y1top n hn hmem
  rw [c_p1_qtop_third n hn, vec3_i1, vec3_i2] at h
  norm_num at h

lemma fails_p1_qtop (n : ℕ) (hn : 3 ≤ n) :
    ¬ HasProjectiveGeodesics n (1 : ℝ≥0∞) (⊤ : ℝ≥0∞) := by
  intro H
  obtain ⟨_, hallshort⟩ := H (x1 n hn) (y1top n hn)
    (norm_one_x1_top n hn) (norm_one_y1top n hn) (nonprop_x1_y1top n hn)
  exact c_p1_qtop_third_outside n hn
    (hallshort (c_p1_qtop n hn) (isShortest_c_p1_qtop n hn) third_unitInterval)

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

noncomputable def c_ptop_q1 (n : ℕ) (hn : 3 ≤ n) : Curve n :=
  ContinuousMap.mk (toFun := fun t : unitInterval =>
      vec3 hn
        (((1 - (t : ℝ) : ℝ) : ℂ))
        ((((t : ℝ) - (t : ℝ)^2 / 2 : ℝ) : ℂ))
        (((((t : ℝ)^2 / 2) : ℝ) : ℂ)))
    (continuous_toFun := by
      let f : unitInterval → ℂ := fun t => (((1 - (t : ℝ) : ℝ) : ℂ))
      let g : unitInterval → ℂ := fun t => ((((t : ℝ) - (t : ℝ)^2 / 2 : ℝ) : ℂ))
      let h : unitInterval → ℂ := fun t => (((((t : ℝ)^2 / 2) : ℝ) : ℂ))
      have hf : Continuous f := by
        exact Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
      have hg : Continuous g := by
        apply Complex.continuous_ofReal.comp
        exact continuous_subtype_val.sub ((continuous_subtype_val.pow 2).div_const 2)
      have hh : Continuous h := by
        apply Complex.continuous_ofReal.comp
        exact ((continuous_subtype_val.pow 2).div_const 2)
      have hcont : Continuous (fun t : unitInterval => (f t, g t, h t)) :=
        Continuous.prodMk hf (Continuous.prodMk hg hh)
      simpa [Function.comp_def, f, g, h] using (vec3_continuous hn).comp hcont)

lemma c_ptop_q1_apply (n : ℕ) (hn : 3 ≤ n) (t : unitInterval) (i : Fin n) :
    c_ptop_q1 n hn t i = vec3 hn
      (((1 - (t : ℝ) : ℝ) : ℂ))
      ((((t : ℝ) - (t : ℝ)^2 / 2 : ℝ) : ℂ))
      (((((t : ℝ)^2 / 2) : ℝ) : ℂ)) i := by
  rfl

lemma c_ptop_q1_norm_one (n : ℕ) (hn : 3 ≤ n) (t : unitInterval) :
    ‖WithLp.toLp (1 : ℝ≥0∞) (c_ptop_q1 n hn t)‖ = 1 := by
  change ‖WithLp.toLp (1 : ℝ≥0∞) (vec3 hn
    (((1 - (t : ℝ) : ℝ) : ℂ))
    ((((t : ℝ) - (t : ℝ)^2 / 2 : ℝ) : ℂ))
    (((((t : ℝ)^2 / 2) : ℝ) : ℂ)))‖ = 1
  rw [norm_toLp_one_vec3]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hcast : ∀ (a : ℝ), ‖(a : ℂ)‖ = |a| := by
    intro a; rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hcast, hcast, hcast]
  have ha : 0 ≤ 1 - (t : ℝ) := by linarith
  have hb : 0 ≤ (t : ℝ) - (t : ℝ)^2 / 2 := by nlinarith
  have hc : 0 ≤ (t : ℝ)^2 / 2 := by positivity
  rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
  ring

lemma c_ptop_q1_apply_zero (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    c_ptop_q1 n hn 0 i = x1 n hn i := by
  change vec3 hn (((1 - ((0:unitInterval):ℝ) : ℝ) : ℂ))
    (((((0:unitInterval):ℝ) - ((0:unitInterval):ℝ)^2 / 2 : ℝ) : ℂ))
    ((((((0:unitInterval):ℝ)^2 / 2) : ℝ) : ℂ)) i = vec3 hn (1:ℂ) 0 0 i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_ptop_q1_zero (n : ℕ) (hn : 3 ≤ n) :
    c_ptop_q1 n hn 0 = x1 n hn := by
  funext i; exact c_ptop_q1_apply_zero n hn i

lemma c_ptop_q1_apply_one (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    c_ptop_q1 n hn 1 i = y11 n hn i := by
  change vec3 hn (((1 - ((1:unitInterval):ℝ) : ℝ) : ℂ))
    (((((1:unitInterval):ℝ) - ((1:unitInterval):ℝ)^2 / 2 : ℝ) : ℂ))
    ((((((1:unitInterval):ℝ)^2 / 2) : ℝ) : ℂ)) i
    = vec3 hn (0:ℂ) (1/2:ℂ) (1/2:ℂ) i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_ptop_q1_one (n : ℕ) (hn : 3 ≤ n) :
    c_ptop_q1 n hn 1 = y11 n hn := by
  funext i; exact c_ptop_q1_apply_one n hn i

lemma c_ptop_q1_dist_le (n : ℕ) (hn : 3 ≤ n) (s t : unitInterval) :
    dist (WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_q1 n hn s))
        (WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_q1 n hn t))
      ≤ 1 * |(s : ℝ) - (t : ℝ)| := by
  rw [dist_eq_norm]
  have hsub : WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_q1 n hn s)
      - WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_q1 n hn t)
      = WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_q1 n hn s - c_ptop_q1 n hn t) := by simp
  rw [hsub]
  have hfun : c_ptop_q1 n hn s - c_ptop_q1 n hn t
      = vec3 hn
          (((((1 - (s : ℝ) : ℝ) : ℂ) - ((1 - (t : ℝ) : ℝ) : ℂ))))
          ((((((s : ℝ) - (s : ℝ)^2 / 2 : ℝ) : ℂ)
            - (((t : ℝ) - (t : ℝ)^2 / 2 : ℝ) : ℂ))))
          (((((((s : ℝ)^2 / 2) : ℝ) : ℂ)
            - ((((t : ℝ)^2 / 2) : ℝ) : ℂ)))) := by
    funext i
    change (vec3 hn _ _ _ - vec3 hn _ _ _) i = vec3 hn _ _ _ i
    rw [vec3_sub]
  rw [hfun, norm_toLp_top]
  apply Real.iSup_le _ (by positivity)
  intro i
  have hcast : ∀ (a : ℝ), ‖(a : ℂ)‖ = |a| := by
    intro a; rw [Complex.norm_real, Real.norm_eq_abs]
  have hsub0 : ∀ (x y : ℝ), ‖((x : ℝ) : ℂ) - ((y : ℝ) : ℂ)‖ = |x - y| := by
    intro x y; rw [← Complex.ofReal_sub, hcast]
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  by_cases h0 : i = i0 hn
  · subst h0
    rw [vec3_i0]
    rw [hsub0]
    have hd : ((1 - (s:ℝ) : ℝ) - (1 - (t:ℝ))) = -((s:ℝ)-(t:ℝ)) := by ring
    rw [hd, abs_neg]
    simpa using le_abs_self ((s:ℝ)-(t:ℝ))
  · by_cases h1 : i = i1 hn
    · subst h1
      rw [vec3_i1]
      rw [hsub0]
      have hd : ((s:ℝ) - (s:ℝ)^2/2) - ((t:ℝ) - (t:ℝ)^2/2)
          = ((s:ℝ)-(t:ℝ)) * (1 - ((s:ℝ)+(t:ℝ))/2) := by ring
      rw [hd, abs_mul]
      have hfac : |1 - ((s:ℝ)+(t:ℝ))/2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hpos : 0 ≤ |(s:ℝ)-(t:ℝ)| := abs_nonneg _
      calc |(s:ℝ)-(t:ℝ)| * |1 - ((s:ℝ)+(t:ℝ))/2|
          ≤ |(s:ℝ)-(t:ℝ)| * 1 := mul_le_mul_of_nonneg_left hfac hpos
        _ = 1 * |(s:ℝ)-(t:ℝ)| := by ring
    · by_cases h2 : i = i2 hn
      · subst h2
        rw [vec3_i2]
        rw [hsub0]
        have hd : ((s:ℝ)^2/2) - ((t:ℝ)^2/2)
            = ((s:ℝ)-(t:ℝ)) * (((s:ℝ)+(t:ℝ))/2) := by ring
        rw [hd, abs_mul]
        have hfac : |((s:ℝ)+(t:ℝ))/2| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        have hpos : 0 ≤ |(s:ℝ)-(t:ℝ)| := abs_nonneg _
        calc |(s:ℝ)-(t:ℝ)| * |((s:ℝ)+(t:ℝ))/2|
            ≤ |(s:ℝ)-(t:ℝ)| * 1 := mul_le_mul_of_nonneg_left hfac hpos
          _ = 1 * |(s:ℝ)-(t:ℝ)| := by ring
      · rw [vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2]
        have hpos : 0 ≤ |(s:ℝ)-(t:ℝ)| := abs_nonneg _
        have htarget : (0:ℝ) ≤ 1 * |(s:ℝ)-(t:ℝ)| := mul_nonneg zero_le_one hpos
        simpa using htarget

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma norm_top_x1_sub_smul_y11 (n : ℕ) (hn : 3 ≤ n) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (x1 n hn - c • y11 n hn)‖ = 1 := by
  rw [x1_sub_smul_y11, norm_toLp_top]
  apply le_antisymm
  · apply Real.iSup_le _ (by norm_num)
    intro i
    by_cases h0 : i = i0 hn
    · subst h0; rw [vec3_i0]; simp
    · by_cases h1 : i = i1 hn
      · subst h1; rw [vec3_i1]
        have hnorm : ‖-(c * (1/2:ℂ))‖ = 1/2 := by
          rw [norm_neg, norm_mul, hc]; norm_num [Complex.norm_real]
        rw [hnorm]; norm_num
      · by_cases h2 : i = i2 hn
        · subst h2; rw [vec3_i2]
          have hnorm : ‖-(c * (1/2:ℂ))‖ = 1/2 := by
            rw [norm_neg, norm_mul, hc]; norm_num [Complex.norm_real]
          rw [hnorm]; norm_num
        · rw [vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2]; simp
  · have hle := le_ciSup (Set.finite_range (fun i : Fin n =>
      ‖(vec3 hn (1:ℂ) (-(c * (1/2:ℂ))) (-(c * (1/2:ℂ)))) i‖)).bddAbove (i0 hn)
    rw [vec3_i0] at hle
    simpa using hle

lemma admissible_c_ptop_q1 (n : ℕ) (hn : 3 ≤ n) :
    Admissible (1 : ℝ≥0∞) (x1 n hn) (y11 n hn) (c_ptop_q1 n hn) := by
  refine ⟨c_ptop_q1_norm_one n hn, ?_, 1, by simp, ?_⟩
  · rw [c_ptop_q1_zero]
  · funext i
    rw [c_ptop_q1_apply_one n hn i]
    simp [y11]

lemma curveLength_top_ge_one (n : ℕ) (hn : 3 ≤ n) (δ : Curve n)
    (hδ : Admissible (1 : ℝ≥0∞) (x1 n hn) (y11 n hn) δ) :
    ENNReal.ofReal 1 ≤ curveLength (⊤ : ℝ≥0∞) δ := by
  rcases hδ with ⟨hunit, h0, c, hc, h1⟩
  have hlow := edist_endpoints_le_curveLength (⊤ : ℝ≥0∞) δ
  rw [h0, h1, edist_toLp_eq] at hlow
  rw [norm_top_x1_sub_smul_y11 n hn c hc] at hlow
  simpa using hlow

lemma curveLength_top_c_ptop_q1_le_one (n : ℕ) (hn : 3 ≤ n) :
    curveLength (⊤ : ℝ≥0∞) (c_ptop_q1 n hn) ≤ ENNReal.ofReal 1 := by
  unfold curveLength
  exact eVariationOn_univ_le_of_dist_le (fun t => WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_q1 n hn t))
    (by norm_num) (c_ptop_q1_dist_le n hn)

lemma isShortest_c_ptop_q1 (n : ℕ) (hn : 3 ≤ n) :
    IsShortest (⊤ : ℝ≥0∞) (1 : ℝ≥0∞) (x1 n hn) (y11 n hn) (c_ptop_q1 n hn) := by
  refine ⟨admissible_c_ptop_q1 n hn, ?_, ?_⟩
  · exact lt_of_le_of_lt (curveLength_top_c_ptop_q1_le_one n hn) ENNReal.ofReal_lt_top
  · intro δ hδ
    exact le_trans (curveLength_top_c_ptop_q1_le_one n hn)
      (curveLength_top_ge_one n hn δ hδ)

lemma c_ptop_q1_half (n : ℕ) (hn : 3 ≤ n) :
    c_ptop_q1 n hn half_unitInterval = vec3 hn (1/2:ℂ) (3/8:ℂ) (1/8:ℂ) := by
  funext i
  change vec3 hn (((1 - ((1/2:ℝ)) : ℝ) : ℂ))
    (((((1/2:ℝ)) - ((1/2:ℝ))^2 / 2 : ℝ) : ℂ))
    ((((((1/2:ℝ))^2 / 2 : ℝ) : ℂ))) i
    = vec3 hn (1/2:ℂ) (3/8:ℂ) (1/8:ℂ) i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_ptop_q1_half_outside (n : ℕ) (hn : 3 ≤ n) :
    c_ptop_q1 n hn half_unitInterval ∉
      Submodule.span ℂ ({x1 n hn, y11 n hn} : Set (Coordinates n)) := by
  intro hmem
  have h := coord_eq_of_mem_span_x1_y11 n hn hmem
  rw [c_ptop_q1_half n hn, vec3_i1, vec3_i2] at h
  norm_num at h

lemma fails_ptop_q1 (n : ℕ) (hn : 3 ≤ n) :
    ¬ HasProjectiveGeodesics n (⊤ : ℝ≥0∞) (1 : ℝ≥0∞) := by
  intro H
  obtain ⟨_, hallshort⟩ := H (x1 n hn) (y11 n hn)
    (norm_one_x1 n hn) (norm_one_y11 n hn) (nonprop_x1_y11 n hn)
  exact c_ptop_q1_half_outside n hn
    (hallshort (c_ptop_q1 n hn) (isShortest_c_ptop_q1 n hn) half_unitInterval)

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

noncomputable def c_ptop_qtop (n : ℕ) (hn : 3 ≤ n) : Curve n :=
  ContinuousMap.mk (toFun := fun t : unitInterval =>
      vec3 hn
        (((min (1:ℝ) (2 - 2 * (t : ℝ)) : ℝ) : ℂ))
        (((min (2 * (t : ℝ)) 1 : ℝ) : ℂ))
        (((max 0 (2 * (t : ℝ) - 1) : ℝ) : ℂ)))
    (continuous_toFun := by
      let f : unitInterval → ℂ := fun t => (((min (1:ℝ) (2 - 2 * (t : ℝ)) : ℝ) : ℂ))
      let g : unitInterval → ℂ := fun t => (((min (2 * (t : ℝ)) 1 : ℝ) : ℂ))
      let h : unitInterval → ℂ := fun t => (((max 0 (2 * (t : ℝ) - 1) : ℝ) : ℂ))
      have hf : Continuous f := by
        apply Complex.continuous_ofReal.comp
        exact continuous_const.min
          (continuous_const.sub (continuous_const.mul continuous_subtype_val))
      have hg : Continuous g := by
        apply Complex.continuous_ofReal.comp
        exact (continuous_const.mul continuous_subtype_val).min continuous_const
      have hh : Continuous h := by
        apply Complex.continuous_ofReal.comp
        exact continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)
      have hcont : Continuous (fun t : unitInterval => (f t, g t, h t)) :=
        Continuous.prodMk hf (Continuous.prodMk hg hh)
      simpa [Function.comp_def, f, g, h] using (vec3_continuous hn).comp hcont)

lemma c_ptop_qtop_norm_one (n : ℕ) (hn : 3 ≤ n) (t : unitInterval) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_qtop n hn t)‖ = 1 := by
  let a : ℝ := min 1 (2 - 2 * (t : ℝ))
  let b : ℝ := min (2 * (t : ℝ)) 1
  let d : ℝ := max 0 (2 * (t : ℝ) - 1)
  change ‖WithLp.toLp (⊤ : ℝ≥0∞) (vec3 hn (a:ℂ) (b:ℂ) (d:ℂ))‖ = 1
  rw [norm_toLp_top]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have ha0 : 0 ≤ a := le_min (by norm_num) (by linarith)
  have hb0 : 0 ≤ b := le_min (by linarith) (by norm_num)
  have hd0 : 0 ≤ d := le_max_left _ _
  apply le_antisymm
  · apply Real.iSup_le _ (by norm_num)
    intro i
    by_cases h0 : i = i0 hn
    · subst h0; rw [vec3_i0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
      exact min_le_left _ _
    · by_cases h1 : i = i1 hn
      · subst h1; rw [vec3_i1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
        exact min_le_right _ _
      · by_cases h2 : i = i2 hn
        · subst h2; rw [vec3_i2]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd0]
          exact max_le (by norm_num) (by linarith)
        · rw [vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2]; simp
  · rcases le_total (t : ℝ) (1/2) with hle | hle
    · have h := le_ciSup (Set.finite_range (fun i : Fin n =>
        ‖(vec3 hn (a:ℂ) (b:ℂ) (d:ℂ)) i‖)).bddAbove (i0 hn)
      rw [vec3_i0] at h
      have hval : ‖(a:ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : a = 1 := by
          unfold a; rw [min_eq_left]; linarith
        rw [this]; norm_num
      rw [hval] at h; exact h
    · have h := le_ciSup (Set.finite_range (fun i : Fin n =>
        ‖(vec3 hn (a:ℂ) (b:ℂ) (d:ℂ)) i‖)).bddAbove (i1 hn)
      rw [vec3_i1] at h
      have hval : ‖(b:ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : b = 1 := by
          unfold b; rw [min_eq_right]; linarith
        rw [this]; norm_num
      rw [hval] at h; exact h

lemma c_ptop_qtop_apply_zero (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    c_ptop_qtop n hn 0 i = x1 n hn i := by
  change vec3 hn (((min (1:ℝ) (2 - 2 * ((0:unitInterval):ℝ)) : ℝ) : ℂ))
    (((min (2 * ((0:unitInterval):ℝ)) 1 : ℝ) : ℂ))
    (((max 0 (2 * ((0:unitInterval):ℝ) - 1) : ℝ) : ℂ)) i
    = vec3 hn (1:ℂ) 0 0 i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_ptop_qtop_zero (n : ℕ) (hn : 3 ≤ n) :
    c_ptop_qtop n hn 0 = x1 n hn := by
  funext i; exact c_ptop_qtop_apply_zero n hn i

lemma c_ptop_qtop_apply_one (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    c_ptop_qtop n hn 1 i = y1top n hn i := by
  change vec3 hn (((min (1:ℝ) (2 - 2 * ((1:unitInterval):ℝ)) : ℝ) : ℂ))
    (((min (2 * ((1:unitInterval):ℝ)) 1 : ℝ) : ℂ))
    (((max 0 (2 * ((1:unitInterval):ℝ) - 1) : ℝ) : ℂ)) i
    = vec3 hn (0:ℂ) 1 1 i
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_ptop_qtop_one (n : ℕ) (hn : 3 ≤ n) :
    c_ptop_qtop n hn 1 = y1top n hn := by
  funext i; exact c_ptop_qtop_apply_one n hn i

lemma abs_min_const_sub_const (c x y : ℝ) :
    |min c x - min c y| ≤ |x - y| := by
  rcases le_total x y with hxy | hxy
  · have hmin : min c x ≤ min c y := min_le_min_left c hxy
    have hxydiff : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hdiff : |min c x - min c y| = min c y - min c x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmin)]
    rw [hxydiff, hdiff]
    by_cases hcx : x ≤ c
    · have hmincx : min c x = x := min_eq_right hcx
      have hminy : min c y ≤ y := min_le_right _ _
      linarith
    · have hc_le_x : c ≤ x := le_of_not_ge hcx
      have hmincx : min c x = c := min_eq_left hc_le_x
      have hminy : min c y = c := min_eq_left (hc_le_x.trans hxy)
      rw [hmincx, hminy]
      linarith
  · have hmin : min c y ≤ min c x := min_le_min_left c hxy
    have hxydiff : |x - y| = x - y := abs_of_nonneg (by linarith)
    have hdiff : |min c x - min c y| = min c x - min c y :=
      abs_of_nonneg (sub_nonneg.mpr hmin)
    rw [hxydiff, hdiff]
    by_cases hcy : y ≤ c
    · have hmincy : min c y = y := min_eq_right hcy
      have hminx : min c x ≤ x := min_le_right _ _
      linarith
    · have hc_le_y : c ≤ y := le_of_not_ge hcy
      have hmincy : min c y = c := min_eq_left hc_le_y
      have hminx : min c x = c := min_eq_left (hc_le_y.trans hxy)
      rw [hmincy, hminx]
      linarith

lemma abs_max_const_sub_const (c x y : ℝ) :
    |max c x - max c y| ≤ |x - y| := by
  rcases le_total x y with hxy | hxy
  · have hmax : max c x ≤ max c y := max_le_max_left c hxy
    have hxydiff : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hdiff : |max c x - max c y| = max c y - max c x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmax)]
    rw [hxydiff, hdiff]
    by_cases hcy : y ≤ c
    · have hmaxy : max c y = c := max_eq_left hcy
      have hmaxx : max c x = c := max_eq_left (hxy.trans hcy)
      rw [hmaxy, hmaxx]
      linarith
    · have hcley : c ≤ y := le_of_not_ge hcy
      have hmaxy : max c y = y := max_eq_right hcley
      have hge : x ≤ max c x := le_max_right c x
      rw [hmaxy]
      linarith
  · have hmax : max c y ≤ max c x := max_le_max_left c hxy
    have hxydiff : |x - y| = x - y := abs_of_nonneg (by linarith)
    have hdiff : |max c x - max c y| = max c x - max c y :=
      abs_of_nonneg (sub_nonneg.mpr hmax)
    rw [hxydiff, hdiff]
    by_cases hcx : x ≤ c
    · have hmaxx : max c x = c := max_eq_left hcx
      have hmaxy : max c y = c := max_eq_left (hxy.trans hcx)
      rw [hmaxx, hmaxy]
      linarith
    · have hclex : c ≤ x := le_of_not_ge hcx
      have hmaxx : max c x = x := max_eq_right hclex
      have hge : y ≤ max c y := le_max_right c y
      have hley : max c y ≤ x := max_le hclex hxy
      rw [hmaxx]
      linarith

lemma ptopqtop_dist_le (n : ℕ) (hn : 3 ≤ n) (s t : unitInterval) :
    dist (WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_qtop n hn s))
        (WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_qtop n hn t))
      ≤ 2 * |(s : ℝ) - (t : ℝ)| := by
  rw [dist_eq_norm]
  have hsub : WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_qtop n hn s)
      - WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_qtop n hn t)
      = WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_qtop n hn s - c_ptop_qtop n hn t) := by simp
  rw [hsub]
  have hfun : c_ptop_qtop n hn s - c_ptop_qtop n hn t
      = vec3 hn
          ((((min (1:ℝ) (2 - 2 * (s : ℝ)) : ℝ) : ℂ)
            - ((min (1:ℝ) (2 - 2 * (t : ℝ)) : ℝ) : ℂ)))
          ((((min (2 * (s : ℝ)) 1 : ℝ) : ℂ)
            - ((min (2 * (t : ℝ)) 1 : ℝ) : ℂ)))
          ((((max 0 (2 * (s : ℝ) - 1) : ℝ) : ℂ)
            - ((max 0 (2 * (t : ℝ) - 1) : ℝ) : ℂ))) := by
    funext i
    change (vec3 hn _ _ _ - vec3 hn _ _ _) i = vec3 hn _ _ _ i
    rw [vec3_sub]
  rw [hfun, norm_toLp_top]
  apply Real.iSup_le _ (by positivity)
  intro i
  have hcast : ∀ (a : ℝ), ‖(a : ℂ)‖ = |a| := by
    intro a; rw [Complex.norm_real, Real.norm_eq_abs]
  have hsub0 : ∀ (x y : ℝ), ‖((x : ℝ) : ℂ) - ((y : ℝ) : ℂ)‖ = |x - y| := by
    intro x y; rw [← Complex.ofReal_sub, hcast]
  by_cases h0 : i = i0 hn
  · subst h0
    rw [vec3_i0, hsub0]
    have h1 := abs_min_const_sub_const 1 (2 - 2 * (s : ℝ)) (2 - 2 * (t : ℝ))
    have h2 : |(2 - 2 * (s : ℝ)) - (2 - 2 * (t : ℝ))| = 2 * |(s : ℝ) - (t : ℝ)| := by
      have : (2 - 2 * (s : ℝ)) - (2 - 2 * (t : ℝ)) = 2 * ((t:ℝ) - (s:ℝ)) := by ring
      rw [this, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_sub_comm]
    linarith
  · by_cases h1 : i = i1 hn
    · subst h1
      rw [vec3_i1, hsub0]
      have h2 : |2 * (s : ℝ) - 2 * (t : ℝ)| = 2 * |(s : ℝ) - (t : ℝ)| := by
        have : 2 * (s:ℝ) - 2 * (t:ℝ) = 2 * ((s:ℝ)-(t:ℝ)) := by ring
        rw [this, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have h' : |min (2 * (s:ℝ)) 1 - min (2 * (t:ℝ)) 1| ≤ 2 * |(s:ℝ)-(t:ℝ)| := by
        have h := abs_min_const_sub_const 1 (2 * (s : ℝ)) (2 * (t : ℝ))
        have h' := le_trans h (le_of_eq h2)
        simpa [min_comm] using h'
      exact h'
    · by_cases h2 : i = i2 hn
      · subst h2
        rw [vec3_i2, hsub0]
        have h := abs_max_const_sub_const 0 (2 * (s : ℝ) - 1) (2 * (t : ℝ) - 1)
        have h2 : |(2 * (s : ℝ) - 1) - (2 * (t : ℝ) - 1)| = 2 * |(s : ℝ) - (t : ℝ)| := by
          have : (2 * (s:ℝ) - 1) - (2 * (t:ℝ) - 1) = 2 * ((s:ℝ)-(t:ℝ)) := by ring
          rw [this, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        linarith
      · rw [vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2]
        have hpos : 0 ≤ |(s:ℝ)-(t:ℝ)| := abs_nonneg _
        have htarget : (0:ℝ) ≤ 2 * |(s:ℝ)-(t:ℝ)| := mul_nonneg (by norm_num) hpos
        simpa using htarget

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma x1_apply_ne_i0 {n : ℕ} (hn : 3 ≤ n) {k : Fin n} (hk : k ≠ i0 hn) :
    x1 n hn k = 0 := by
  rw [x1]
  by_cases h1 : k = i1 hn
  · subst h1; rw [vec3_i1]
  · by_cases h2 : k = i2 hn
    · subst h2; rw [vec3_i2]
    · exact vec3_eq_zero_of_ne hn _ _ _ hk h1 h2

lemma y1top_apply_i0 {n : ℕ} (hn : 3 ≤ n) : y1top n hn (i0 hn) = 0 := by
  rw [y1top, vec3_i0]

lemma admissible_c_ptop_qtop (n : ℕ) (hn : 3 ≤ n) :
    Admissible (⊤ : ℝ≥0∞) (x1 n hn) (y1top n hn) (c_ptop_qtop n hn) := by
  refine ⟨c_ptop_qtop_norm_one n hn, ?_, 1, by simp, ?_⟩
  · rw [c_ptop_qtop_zero]
  · funext i
    rw [c_ptop_qtop_apply_one n hn i]
    simp [y1top]

lemma norm_top_coord_le_of_norm_one {n : ℕ} (z : Coordinates n)
    (hz : ‖WithLp.toLp (⊤ : ℝ≥0∞) z‖ = 1) (k : Fin n) : ‖z k‖ ≤ 1 := by
  have h := PiLp.norm_apply_le (p := (⊤ : ℝ≥0∞)) (WithLp.toLp (⊤ : ℝ≥0∞) z) k
  rw [hz] at h
  simpa using h

lemma curveLength_top_ge_two (n : ℕ) (hn : 3 ≤ n) (δ : Curve n)
    (hδ : Admissible (⊤ : ℝ≥0∞) (x1 n hn) (y1top n hn) δ) :
    ENNReal.ofReal 2 ≤ curveLength (⊤ : ℝ≥0∞) δ := by
  rcases hδ with ⟨hunit, h0, c, hc, h1⟩
  let rest : Finset (Fin n) := Finset.univ.erase (i0 hn)
  have hne : rest.Nonempty := by
    refine ⟨i1 hn, ?_⟩
    simp [rest, i0, i1]
  let m : unitInterval → ℝ := fun t => rest.sup' hne (fun k => ‖δ t k‖)
  let hf : unitInterval → ℝ := fun t => ‖δ t (i0 hn)‖ - m t
  have hcoord_cont : ∀ k : Fin n, Continuous (fun t : unitInterval => ‖δ t k‖) := by
    intro k
    have hδc : Continuous (fun t : unitInterval => δ t) := δ.continuous
    have hk : Continuous (fun x : Coordinates n => x k) := continuous_apply k
    exact continuous_norm.comp (hk.comp hδc)
  have hm_cont : Continuous m := by
    have hsup : Continuous (rest.sup' hne (fun k : Fin n =>
      fun t : unitInterval => ‖δ t k‖)) :=
      Continuous.finset_sup' hne (fun k hk => hcoord_cont k)
    have heq : (rest.sup' hne (fun k : Fin n =>
      fun t : unitInterval => ‖δ t k‖)) = m := by
      funext t
      simp [m, Finset.sup'_apply]
    rw [heq] at hsup
    exact hsup
  have hf_cont : Continuous hf := (hcoord_cont (i0 hn)).sub hm_cont
  have hf0 : hf 0 = 1 := by
    have hcoord0 : ‖δ 0 (i0 hn)‖ = 1 := by
      rw [h0, x1, vec3_i0]; simp
    have hm0 : m 0 = 0 := by
      apply le_antisymm
      · apply Finset.sup'_le hne
        intro k hk
        have hkne : k ≠ i0 hn := by simpa [rest] using hk
        have hδ0k : δ 0 k = 0 := by rw [h0]; exact x1_apply_ne_i0 hn hkne
        rw [hδ0k, norm_zero]
      · have hb : i1 hn ∈ rest := by simp [rest, i0, i1]
        have hle := Finset.le_sup' (s := rest) (f := fun k : Fin n => ‖δ 0 k‖) hb
        have hδ0i1 : δ 0 (i1 hn) = 0 := by rw [h0, x1, vec3_i1]
        rw [hδ0i1, norm_zero] at hle
        exact hle
    change ‖δ 0 (i0 hn)‖ - m 0 = 1
    rw [hcoord0, hm0]; norm_num
  have hf1 : hf 1 = -1 := by
    have hcoord1 : ‖δ 1 (i0 hn)‖ = 0 := by
      rw [h1]
      have : (c • y1top n hn) (i0 hn) = c * y1top n hn (i0 hn) := rfl
      rw [this, y1top_apply_i0, mul_zero, norm_zero]
    have hm1 : m 1 = 1 := by
      apply le_antisymm
      · apply Finset.sup'_le hne
        intro k hk
        exact norm_top_coord_le_of_norm_one (δ 1) (by
          have := hunit 1
          -- hunit : ∀t, ‖toLp ⊤ (δ t)‖=1
          exact this) k
      · have hb : i1 hn ∈ rest := by simp [rest, i0, i1]
        have hle := Finset.le_sup' (s := rest) (f := fun k : Fin n => ‖δ 1 k‖) hb
        have hcoord1i1 : ‖δ 1 (i1 hn)‖ = 1 := by
          rw [h1]
          have hval : (c • y1top n hn) (i1 hn) = c := by
            rw [Pi.smul_apply, y1top, vec3_i1, smul_eq_mul, mul_one]
          rw [hval, hc]
        rw [hcoord1i1] at hle
        exact hle
    change ‖δ 1 (i0 hn)‖ - m 1 = -1
    rw [hcoord1, hm1]; norm_num
  have h0mem : (0 : ℝ) ∈ Set.Icc (hf 1) (hf 0) := by
    rw [hf0, hf1]
    constructor <;> norm_num
  have hcontOn : ContinuousOn hf (Set.Icc (0 : unitInterval) 1) := hf_cont.continuousOn
  have hle01 : (0 : unitInterval) ≤ 1 := by simp
  have himg := intermediate_value_Icc' hle01 hcontOn h0mem
  rcases himg with ⟨t, htmem, hft⟩
  have heq : ‖δ t (i0 hn)‖ = m t := by
    change ‖δ t (i0 hn)‖ - m t = 0 at hft
    linarith
  let r : ℝ := ‖δ t (i0 hn)‖
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hcoord_le_r : ∀ k : Fin n, ‖δ t k‖ ≤ r := by
    intro k
    by_cases hk0 : k = i0 hn
    · subst hk0; rfl
    · have hkrest : k ∈ rest := by simp [rest, hk0]
      have hle := Finset.le_sup' (s := rest) (f := fun j : Fin n => ‖δ t j‖) hkrest
      have : ‖δ t k‖ ≤ m t := hle
      rw [← heq] at this
      exact this
  have hr_eq1 : r = 1 := by
    apply le_antisymm
    · exact norm_top_coord_le_of_norm_one (δ t) (hunit t) (i0 hn)
    · have hnorm_t : ‖WithLp.toLp (⊤ : ℝ≥0∞) (δ t)‖ = 1 := hunit t
      rw [norm_toLp_top] at hnorm_t
      have hsup_le : (⨆ i : Fin n, ‖δ t i‖) ≤ r := Real.iSup_le hcoord_le_r hr_nonneg
      linarith
  have hrnorm : ‖δ t (i0 hn)‖ = 1 := hr_eq1
  have hm_eq1 : m t = 1 := by rw [← heq, hrnorm]
  obtain ⟨k, hkrest, hkeq⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin n => ‖δ t k‖)
  have hkne : k ≠ i0 hn := by simpa [rest] using hkrest
  have hknorm : ‖δ t k‖ = 1 := by
    have : m t = ‖δ t k‖ := hkeq
    linarith
  have hlow := edist_add_edist_le_curveLength (⊤ : ℝ≥0∞) δ t
  rw [h0, h1] at hlow
  have ha : ENNReal.ofReal 1 ≤ edist (WithLp.toLp (⊤ : ℝ≥0∞) (x1 n hn))
      (WithLp.toLp (⊤ : ℝ≥0∞) (δ t)) := by
    have hle := PiLp.edist_apply_le (p := (⊤ : ℝ≥0∞))
      (WithLp.toLp (⊤ : ℝ≥0∞) (x1 n hn))
      (WithLp.toLp (⊤ : ℝ≥0∞) (δ t)) k
    have heqcoord : edist ((WithLp.toLp (⊤ : ℝ≥0∞) (x1 n hn)) k)
        ((WithLp.toLp (⊤ : ℝ≥0∞) (δ t)) k) = ENNReal.ofReal 1 := by
      change edist (x1 n hn k) (δ t k) = ENNReal.ofReal 1
      rw [edist_dist, dist_eq_norm]
      have hxk : x1 n hn k = 0 := x1_apply_ne_i0 hn hkne
      rw [hxk, zero_sub, norm_neg, hknorm]
    rw [heqcoord] at hle
    exact hle
  have hb : ENNReal.ofReal 1 ≤ edist (WithLp.toLp (⊤ : ℝ≥0∞) (δ t))
      (WithLp.toLp (⊤ : ℝ≥0∞) (c • y1top n hn)) := by
    have hle := PiLp.edist_apply_le (p := (⊤ : ℝ≥0∞))
      (WithLp.toLp (⊤ : ℝ≥0∞) (δ t))
      (WithLp.toLp (⊤ : ℝ≥0∞) (c • y1top n hn)) (i0 hn)
    have hsecond0 : (c • y1top n hn) (i0 hn) = 0 := by
      rw [Pi.smul_apply, smul_eq_mul, y1top_apply_i0, mul_zero]
    have heqcoord : edist ((WithLp.toLp (⊤ : ℝ≥0∞) (δ t)) (i0 hn))
        ((WithLp.toLp (⊤ : ℝ≥0∞) (c • y1top n hn)) (i0 hn)) = ENNReal.ofReal 1 := by
      change edist (δ t (i0 hn)) ((c • y1top n hn) (i0 hn)) = ENNReal.ofReal 1
      rw [edist_dist, dist_eq_norm, hsecond0, sub_zero, hrnorm]
    rw [heqcoord] at hle
    exact hle
  have hsum := add_le_add ha hb
  have h2 : ENNReal.ofReal 2 ≤
      edist (WithLp.toLp (⊤ : ℝ≥0∞) (x1 n hn)) (WithLp.toLp (⊤ : ℝ≥0∞) (δ t))
      + edist (WithLp.toLp (⊤ : ℝ≥0∞) (δ t))
          (WithLp.toLp (⊤ : ℝ≥0∞) (c • y1top n hn)) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact hsum
  exact le_trans h2 hlow

lemma curveLength_top_c_ptop_qtop_le_two (n : ℕ) (hn : 3 ≤ n) :
    curveLength (⊤ : ℝ≥0∞) (c_ptop_qtop n hn) ≤ ENNReal.ofReal 2 := by
  unfold curveLength
  exact eVariationOn_univ_le_of_dist_le (fun t => WithLp.toLp (⊤ : ℝ≥0∞) (c_ptop_qtop n hn t))
    (by norm_num) (ptopqtop_dist_le n hn)

lemma isShortest_c_ptop_qtop (n : ℕ) (hn : 3 ≤ n) :
    IsShortest (⊤ : ℝ≥0∞) (⊤ : ℝ≥0∞) (x1 n hn) (y1top n hn) (c_ptop_qtop n hn) := by
  refine ⟨admissible_c_ptop_qtop n hn, ?_, ?_⟩
  · exact lt_of_le_of_lt (curveLength_top_c_ptop_qtop_le_two n hn) ENNReal.ofReal_lt_top
  · intro δ hδ
    exact le_trans (curveLength_top_c_ptop_qtop_le_two n hn)
      (curveLength_top_ge_two n hn δ hδ)

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma c_ptop_qtop_half (n : ℕ) (hn : 3 ≤ n) :
    c_ptop_qtop n hn half_unitInterval = vec3 hn 1 1 0 := by
  funext i
  change vec3 hn (((min (1:ℝ) (2 - 2 * (half_unitInterval : ℝ)) : ℝ) : ℂ))
    (((min (2 * (half_unitInterval : ℝ)) 1 : ℝ) : ℂ))
    (((max 0 (2 * (half_unitInterval : ℝ) - 1) : ℝ) : ℂ)) i
    = vec3 hn (1:ℂ) 1 0 i
  have hh : (half_unitInterval : ℝ) = 1/2 := rfl
  rw [hh]
  simp only [vec3]
  split_ifs <;> norm_num

lemma c_ptop_qtop_half_outside (n : ℕ) (hn : 3 ≤ n) :
    c_ptop_qtop n hn half_unitInterval ∉
      Submodule.span ℂ ({x1 n hn, y1top n hn} : Set (Coordinates n)) := by
  intro hmem
  have h := coord_eq_of_mem_span_x1_y1top n hn hmem
  rw [c_ptop_qtop_half n hn, vec3_i1, vec3_i2] at h
  norm_num at h

lemma fails_ptop_qtop (n : ℕ) (hn : 3 ≤ n) :
    ¬ HasProjectiveGeodesics n (⊤ : ℝ≥0∞) (⊤ : ℝ≥0∞) := by
  intro H
  obtain ⟨_, hallshort⟩ := H (x1 n hn) (y1top n hn)
    (norm_one_x1_top n hn) (norm_one_y1top n hn) (nonprop_x1_y1top n hn)
  exact c_ptop_qtop_half_outside n hn
    (hallshort (c_ptop_qtop n hn) (isShortest_c_ptop_qtop n hn) half_unitInterval)

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma norm_toLp_fin_vec3 {n : ℕ} (hn : 3 ≤ n) (p : ℝ≥0∞) (hp0 : 0 < p.toReal)
    (z0 z1 z2 : ℂ) :
    ‖WithLp.toLp p (vec3 hn z0 z1 z2)‖ =
      (‖z0‖ ^ p.toReal + ‖z1‖ ^ p.toReal + ‖z2‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hp0]
  have hsum := sum_fin_ite3 hn (fun i => ‖vec3 hn z0 z1 z2 i‖ ^ p.toReal) (by
    intro i h0 h1 h2
    rw [vec3_eq_zero_of_ne hn z0 z1 z2 h0 h1 h2, norm_zero, Real.zero_rpow hp0.ne'])
  rw [hsum]
  rw [vec3_i0, vec3_i1, vec3_i2]

lemma norm_toLp_eq_absCoord {n : ℕ} (p : ℝ≥0∞) (hp0 : 0 < p.toReal)
    (z : Coordinates n) :
    ‖WithLp.toLp p z‖ = ‖WithLp.toLp p (fun i => ‖z i‖ : Fin n → ℝ)‖ := by
  rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hnonneg : 0 ≤ ‖z i‖ := norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]

lemma minkowski_abs_coord_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp0 : 0 < p.toReal)
    (u w : Coordinates n) :
    ‖WithLp.toLp p (fun i => ‖u i‖ + ‖w i‖ : Fin n → ℝ)‖
      ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
  have htri := norm_add_le (WithLp.toLp p (fun i => ‖u i‖ : Fin n → ℝ))
    (WithLp.toLp p (fun i => ‖w i‖ : Fin n → ℝ))
  have hsum : WithLp.toLp p (fun i => ‖u i‖ : Fin n → ℝ)
      + WithLp.toLp p (fun i => ‖w i‖ : Fin n → ℝ)
      = WithLp.toLp p (fun i => ‖u i‖ + ‖w i‖ : Fin n → ℝ) := by
    ext i; simp
  rw [hsum] at htri
  rw [← norm_toLp_eq_absCoord p hp0 u, ← norm_toLp_eq_absCoord p hp0 w] at htri
  exact htri

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma rpow_two_ge_sqrt {r a b : ℝ} (hr : 2 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 : ℝ) ^ (1 / r - 1 / 2) * Real.sqrt (a ^ 2 + b ^ 2)
      ≤ (a ^ r + b ^ r) ^ (1 / r) := by
  have hrpos : 0 < r := by linarith
  have hα : (1 : ℝ) ≤ r / 2 := by linarith
  obtain ⟨_, hconv⟩ := convexOn_rpow hα
  have hmain := hconv (show a^2 ∈ Set.Ici (0:ℝ) by simpa using sq_nonneg a)
    (show b^2 ∈ Set.Ici (0:ℝ) by simpa using sq_nonneg b)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmain
  have h2a : ((a ^ 2) ^ (r / 2)) = a ^ r := by
    have h := Real.rpow_mul ha (2:ℝ) (r/2)
    have h2 : a ^ (2:ℝ) = a ^ 2 := by norm_num
    rw [h2] at h
    rw [← h]
    congr 1
    field_simp
  have h2b : ((b ^ 2) ^ (r / 2)) = b ^ r := by
    have h := Real.rpow_mul hb (2:ℝ) (r/2)
    have h2 : b ^ (2:ℝ) = b ^ 2 := by norm_num
    rw [h2] at h
    rw [← h]
    congr 1
    field_simp
  rw [h2a, h2b] at hmain
  have hmain2 : 2 * ((a ^ 2 + b ^ 2) / 2) ^ (r / 2) ≤ a ^ r + b ^ r := by
    have h := hmain
    have hleft : (1/2 : ℝ) * a ^ 2 + (1/2 : ℝ) * b ^ 2 = (a ^ 2 + b ^ 2) / 2 := by ring
    have hright : (1/2 : ℝ) * a ^ r + (1/2 : ℝ) * b ^ r = (a ^ r + b ^ r) / 2 := by ring
    rw [hleft, hright] at h
    linarith
  have hxy : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hpow : ((2 : ℝ) ^ (1 - r / 2)) * (a ^ 2 + b ^ 2) ^ (r / 2) ≤ a ^ r + b ^ r := by
    calc
      (2 : ℝ) ^ (1 - r / 2) * (a ^ 2 + b ^ 2) ^ (r / 2)
          = (2 / (2 : ℝ) ^ (r / 2)) * (a ^ 2 + b ^ 2) ^ (r / 2) := by
              rw [Real.rpow_sub (by norm_num : (0:ℝ)<2) 1 (r/2), Real.rpow_one]
      _ = 2 * (((a ^ 2 + b ^ 2) / 2) ^ (r / 2)) := by
              rw [Real.div_rpow hxy (by norm_num)]
              field_simp
      _ ≤ a ^ r + b ^ r := hmain2
  have hnonnegL : 0 ≤ (2 : ℝ) ^ (1 - r / 2) * (a ^ 2 + b ^ 2) ^ (r / 2) := by positivity
  have hstep := Real.rpow_le_rpow hnonnegL hpow (show 0 ≤ 1/r by positivity)
  have hlhs : ((2 : ℝ) ^ (1 - r / 2) * (a ^ 2 + b ^ 2) ^ (r / 2)) ^ (1 / r)
      = (2 : ℝ) ^ (1 / r - 1 / 2) * Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have h2 : ((2 : ℝ) ^ (1 - r / 2)) ^ (1 / r) = (2 : ℝ) ^ (1 / r - 1 / 2) := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      field_simp
    have hx : (((a ^ 2 + b ^ 2) ^ (r / 2)) ^ (1 / r)) = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [← Real.rpow_mul hxy (r / 2) (1 / r)]
      have : r / 2 * (1 / r) = 1 / 2 := by field_simp
      rw [this, ← Real.sqrt_eq_rpow]
    rw [h2, hx]
  rw [hlhs] at hstep
  exact hstep
end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma norm_toLp_fin_vec3_ge_two_coords {n : ℕ} (hn : 3 ≤ n) (p : ℝ≥0∞)
    (hp0 : 0 < p.toReal) (hp2 : 2 ≤ p.toReal) (z0 z1 z2 : ℂ) :
    (2 : ℝ) ^ (1 / p.toReal - 1 / 2) *
        Real.sqrt (‖z0‖ ^ 2 + ‖z1‖ ^ 2)
      ≤ ‖WithLp.toLp p (vec3 hn z0 z1 z2)‖ := by
  rw [norm_toLp_fin_vec3 hn p hp0 z0 z1 z2]
  have hle1 : (‖z0‖ ^ p.toReal + ‖z1‖ ^ p.toReal)
      ≤ (‖z0‖ ^ p.toReal + ‖z1‖ ^ p.toReal + ‖z2‖ ^ p.toReal) := by
    have : 0 ≤ ‖z2‖ ^ p.toReal := Real.rpow_nonneg (norm_nonneg _) _
    linarith
  have hstep := Real.rpow_le_rpow
    (by positivity : 0 ≤ ‖z0‖ ^ p.toReal + ‖z1‖ ^ p.toReal)
    hle1 (show 0 ≤ 1 / p.toReal by positivity)
  have hscalar := rpow_two_ge_sqrt hp2 (norm_nonneg z0) (norm_nonneg z1)
  have hpow : (‖z0‖ ^ p.toReal + ‖z1‖ ^ p.toReal) ^ (1 / p.toReal)
      = (‖z0‖ ^ p.toReal + ‖z1‖ ^ p.toReal) ^ (1 / p.toReal) := rfl
  exact le_trans hscalar (le_trans hstep (le_refl _))

lemma minkowski_coord_lower {n : ℕ} (hn : 3 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (u w : Coordinates n)
    (hu3 : ∀ i, i ≠ i0 hn → i ≠ i1 hn → i ≠ i2 hn → u i = 0)
    (hw3 : ∀ i, i ≠ i0 hn → i ≠ i1 hn → i ≠ i2 hn → w i = 0)
    (A B C : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hA : A ≤ ‖u (i0 hn)‖ + ‖w (i0 hn)‖)
    (hB : B ≤ ‖u (i1 hn)‖ + ‖w (i1 hn)‖)
    (hC : C ≤ ‖u (i2 hn)‖ + ‖w (i2 hn)‖) :
    (A ^ p.toReal + B ^ p.toReal + C ^ p.toReal) ^ (1 / p.toReal)
      ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
  let s : Fin n → ℝ := fun i => ‖u i‖ + ‖w i‖
  have hmink := minkowski_abs_coord_le p hp0 u w
  have hsum_norm : ‖WithLp.toLp p s‖ = (∑ i : Fin n, ‖s i‖ ^ p.toReal) ^ (1 / p.toReal) := by
    rw [PiLp.norm_eq_sum hp0]
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i => by positivity
  have hs_zero : ∀ i, i ≠ i0 hn → i ≠ i1 hn → i ≠ i2 hn → s i = 0 := by
    intro i h0 h1 h2
    have hu := hu3 i h0 h1 h2
    have hw := hw3 i h0 h1 h2
    simp [s, hu, hw]
  have hsum_eq : (∑ i : Fin n, ‖s i‖ ^ p.toReal) = s (i0 hn) ^ p.toReal
      + s (i1 hn) ^ p.toReal + s (i2 hn) ^ p.toReal := by
    have hf := sum_fin_ite3 hn (fun i => ‖s i‖ ^ p.toReal) (by
      intro i h0 h1 h2
      rw [hs_zero i h0 h1 h2, norm_zero, Real.zero_rpow hp0.ne'])
    rw [hf]
    simp [Real.norm_eq_abs, abs_of_nonneg (hs_nonneg _)]
  have hs0 : s (i0 hn) ≥ A := by simp [s]; exact hA
  have hs1 : s (i1 hn) ≥ B := by simp [s]; exact hB
  have hs2 : s (i2 hn) ≥ C := by simp [s]; exact hC
  have hterm0 : A ^ p.toReal ≤ s (i0 hn) ^ p.toReal :=
    Real.rpow_le_rpow hA0 hs0 (by positivity)
  have hterm1 : B ^ p.toReal ≤ s (i1 hn) ^ p.toReal :=
    Real.rpow_le_rpow hB0 hs1 (by positivity)
  have hterm2 : C ^ p.toReal ≤ s (i2 hn) ^ p.toReal :=
    Real.rpow_le_rpow hC0 hs2 (by positivity)
  have hsum_ge : A ^ p.toReal + B ^ p.toReal + C ^ p.toReal
      ≤ ∑ i : Fin n, ‖s i‖ ^ p.toReal := by
    rw [hsum_eq]
    linarith
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ A ^ p.toReal + B ^ p.toReal + C ^ p.toReal)
    hsum_ge (show 0 ≤ 1 / p.toReal by positivity)
  rw [hsum_norm] at hmink
  exact le_trans hpow (by simpa [s] using hmink)

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma rpow_neg_mono {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) (hα : 0 ≤ α) :
    y ^ (-α) ≤ x ^ (-α) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  have h := Real.rpow_le_rpow hx.le hxy hα
  exact inv_anti₀ (Real.rpow_pos_of_pos hx α) h

lemma rpow_add_lower_concave {r A B : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (hA : 0 < A) (hB : 0 ≤ B) (hBA : B ≤ A) :
    A ^ (1 / r) + (1 / r) * (2 : ℝ) ^ (1 / r - 1) * B / A ^ (1 - 1 / r)
      ≤ (A + B) ^ (1 / r) := by
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · rw [← hB0]
    simp
  · let f : ℝ → ℝ := fun x => x ^ (1 / r)
    have hfcont : ContinuousOn f (Set.Icc A (A + B)) :=
      (Real.continuous_rpow_const (show 0 ≤ 1/r by positivity)).continuousOn
    have hdiff : ∀ x ∈ Set.Ioo A (A + B), HasDerivAt f ((1 / r) * x ^ (1 / r - 1)) x := by
      intro x hx
      have hxpos : x ≠ 0 := ne_of_gt (lt_trans hA hx.1)
      simpa [f] using Real.hasDerivAt_rpow_const (x := x) (p := 1/r) (Or.inl hxpos)
    have hAB : A < A + B := by linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun x => (1/r)*x^(1/r-1))
      hAB hfcont hdiff
    have hcpos : 0 < c := lt_trans hA hc.1
    have hc2A : c ≤ 2 * A := by linarith [hc.2, hBA]
    have hexpneg : 1 / r - 1 < 0 := by
      have : 1 / r < 1 := by
        rw [div_lt_one (by linarith)]
        exact hr1
      linarith
    have halpha : 0 ≤ 1 - 1 / r := by
      have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; exact hr1
      linarith
    have hboundc : (2 * A) ^ (1 / r - 1) ≤ c ^ (1 / r - 1) := by
      have hexp : 1 / r - 1 = -(1 - 1 / r) := by ring
      rw [hexp]
      exact rpow_neg_mono hcpos (by positivity : 0 < 2 * A) hc2A halpha
    have h2A_nonneg : 0 ≤ 2 * A := by positivity
    have hmul : (2 * A) ^ (1 / r - 1)
        = (2 : ℝ) ^ (1 / r - 1) * A ^ (1 / r - 1) := by
      rw [Real.mul_rpow (by norm_num) hA.le]
    have hAne : A ^ (1 - 1 / r) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hA _)
    have hAinv : A ^ (1 / r - 1) = 1 / A ^ (1 - 1 / r) := by
      have : 1 / r - 1 = -(1 - 1 / r) := by ring
      rw [this, Real.rpow_neg hA.le]
      simp [one_div]
    have hderiv_ge : (1 / r) * (2 : ℝ) ^ (1 / r - 1) * B / A ^ (1 - 1 / r)
        ≤ (1 / r) * c ^ (1 / r - 1) * B := by
      have hpos1r : 0 ≤ 1 / r := by positivity
      have hstep1 : (1 / r) * (2 : ℝ) ^ (1 / r - 1) / A ^ (1 - 1 / r)
          ≤ (1 / r) * c ^ (1 / r - 1) := by
        calc
          (1 / r) * (2 : ℝ) ^ (1 / r - 1) / A ^ (1 - 1 / r)
              = (1 / r) * ((2 : ℝ) ^ (1 / r - 1) * (1 / A ^ (1 - 1 / r))) := by ring
          _ = (1 / r) * ((2 : ℝ) ^ (1 / r - 1) * A ^ (1 / r - 1)) := by rw [hAinv]
          _ = (1 / r) * (2 * A) ^ (1 / r - 1) := by rw [hmul]
          _ ≤ (1 / r) * c ^ (1 / r - 1) := by
                exact mul_le_mul_of_nonneg_left hboundc hpos1r
      calc
        (1 / r) * (2 : ℝ) ^ (1 / r - 1) * B / A ^ (1 - 1 / r)
            = ((1 / r) * (2 : ℝ) ^ (1 / r - 1) / A ^ (1 - 1 / r)) * B := by ring
        _ ≤ ((1 / r) * c ^ (1 / r - 1)) * B :=
              mul_le_mul_of_nonneg_right hstep1 hB
        _ = (1 / r) * c ^ (1 / r - 1) * B := by ring
    have hdiff_eq : f (A + B) - f A = ((1 / r) * c ^ (1 / r - 1)) * B := by
      have htmp := hslope
      rw [show A + B - A = B by ring] at htmp
      rw [eq_div_iff (ne_of_gt hBpos)] at htmp
      linarith
    calc
      A ^ (1 / r) + (1 / r) * (2 : ℝ) ^ (1 / r - 1) * B / A ^ (1 - 1 / r)
          ≤ A ^ (1 / r) + (1 / r) * c ^ (1 / r - 1) * B := by linarith
      _ = A ^ (1 / r) + (f (A + B) - f A) := by rw [hdiff_eq]
      _ = f (A + B) := by simp [f]
      _ = (A + B) ^ (1 / r) := rfl

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma hasDerivAt_quad_sub_aux (f : ℝ → ℝ) (f' : ℝ → ℝ) (a b c x : ℝ)
    (hf : HasDerivAt f (f' x) x) :
    HasDerivAt (fun y => f y - a - b * y - (c / 2) * y ^ 2)
      (f' x - b - c * x) x := by
  have h1 : HasDerivAt (fun y : ℝ => f y - a) (f' x) x := hf.sub_const a
  have h2 : HasDerivAt (fun y : ℝ => b * y) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  have h3 : HasDerivAt (fun y : ℝ => (c / 2) * y ^ 2) (c * x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul (c / 2)
    have hd : (c / 2) * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) = c * x := by
      norm_num
      ring
    rwa [hd] at h
  have h := (h1.sub h2).sub h3
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (by
    intro y
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg])

lemma quadratic_lower_of_second_deriv {f f' f'' : ℝ → ℝ} {δ m : ℝ}
    (hδ : 0 < δ)
    (hf : ∀ x, |x| ≤ δ → HasDerivAt f (f' x) x)
    (hf' : ∀ x, |x| ≤ δ → HasDerivAt f' (f'' x) x)
    (hbound : ∀ x, |x| ≤ δ → m ≤ f'' x)
    (x : ℝ) (hx : |x| ≤ δ) :
    f 0 + f' 0 * x + (m / 2) * x ^ 2 ≤ f x := by
  let g : ℝ → ℝ := fun y => f y - f 0 - f' 0 * y - (m / 2) * y ^ 2
  have hg_has : ∀ y, |y| ≤ δ →
      HasDerivAt g (f' y - f' 0 - m * y) y := by
    intro y hy
    exact hasDerivAt_quad_sub_aux f f' (f 0) (f' 0) m y (hf y hy)
  have hg0 : g 0 = 0 := by simp [g]
  have hxabs := abs_le.mp hx
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · -- x < 0
    have hf_cont : ContinuousOn f (Set.Icc x 0) := by
      intro y hy
      have hyδ : |y| ≤ δ := by
        rw [abs_of_nonpos (by linarith [hy.2])]
        linarith [hy.1, hxabs.1]
      exact (hf y hyδ).continuousAt.continuousWithinAt
    have hf'_cont : ContinuousOn f' (Set.Icc x 0) := by
      intro y hy
      have hyδ : |y| ≤ δ := by
        rw [abs_of_nonpos (by linarith [hy.2])]
        linarith [hy.1, hxabs.1]
      exact (hf' y hyδ).continuousAt.continuousWithinAt
    have hslope_deriv : ∀ t ∈ Set.Ioo x 0, f' t - f' 0 - m * t ≤ 0 := by
      intro t ht
      have hcont2 : ContinuousOn f' (Set.Icc t 0) := by
        intro y hy
        have hyδ : |y| ≤ δ := by
          rw [abs_of_nonpos (by linarith [hy.2])]
          linarith [le_trans ht.1.le hy.1, hxabs.1]
        exact (hf' y hyδ).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslopeξ⟩ := exists_hasDerivAt_eq_slope f' f'' ht.2 hcont2
        (fun y hy => hf' y (by
          have hyδ : |y| ≤ δ := by
            rw [abs_of_nonpos (by linarith [hy.2.le])]
            linarith [le_trans ht.1.le hy.1.le, hxabs.1]
          exact hyδ))
      have hξδ : |ξ| ≤ δ := by
        rw [abs_of_nonpos (by linarith [hξ.2.le])]
        linarith [le_trans ht.1.le hξ.1.le, hxabs.1]
      have hboundξ := hbound ξ hξδ
      have hposden : 0 < 0 - t := by linarith [ht.2]
      have heq : f'' ξ * (0 - t) = f' 0 - f' t := by
        rw [hslopeξ]
        field_simp [ne_of_gt hposden]
      have hle : m * (0 - t) ≤ f' 0 - f' t := by
        calc m * (0 - t) ≤ f'' ξ * (0 - t) :=
              mul_le_mul_of_nonneg_right hboundξ hposden.le
          _ = f' 0 - f' t := heq
      linarith
    have hg_cont : ContinuousOn g (Set.Icc x 0) := by
      intro y hy
      have hyδ : |y| ≤ δ := by
        rw [abs_of_nonpos (by linarith [hy.2])]
        linarith [hy.1, hxabs.1]
      exact (hg_has y hyδ).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslopeg⟩ := exists_hasDerivAt_eq_slope g
      (fun y => f' y - f' 0 - m * y) hneg hg_cont
      (fun y hy => hg_has y (by
        rw [abs_of_nonpos (by linarith [hy.2.le])]
        linarith [hy.1.le, hxabs.1]))
    have hderiv_nonpos : f' c - f' 0 - m * c ≤ 0 := hslope_deriv c hc
    have hden : 0 < 0 - x := by linarith [hneg]
    have hquot : (g 0 - g x) / (0 - x) ≤ 0 := by
      rw [← hslopeg]
      exact hderiv_nonpos
    have hnumer : g 0 - g x ≤ 0 := by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hquot hden.le
      have hcancel : ((g 0 - g x) / (0 - x)) * (0 - x) = g 0 - g x := by
        field_simp [ne_of_gt hden]
      linarith
    have hgx : 0 ≤ g x := by linarith [hg0]
    change f 0 + f' 0 * x + (m / 2) * x ^ 2 ≤ f x
    have hdef : g x = f x - f 0 - f' 0 * x - (m / 2) * x ^ 2 := rfl
    linarith
  · subst hzero
    simp
  · -- x > 0
    have hf_cont : ContinuousOn f (Set.Icc 0 x) := by
      intro y hy
      have hyδ : |y| ≤ δ := by
        rw [abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.2, hxabs.2]
      exact (hf y hyδ).continuousAt.continuousWithinAt
    have hf'_cont : ContinuousOn f' (Set.Icc 0 x) := by
      intro y hy
      have hyδ : |y| ≤ δ := by
        rw [abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.2, hxabs.2]
      exact (hf' y hyδ).continuousAt.continuousWithinAt
    have hslope_deriv : ∀ t ∈ Set.Ioo 0 x, 0 ≤ f' t - f' 0 - m * t := by
      intro t ht
      have hcont2 : ContinuousOn f' (Set.Icc 0 t) := by
        intro y hy
        have hyδ : |y| ≤ δ := by
          rw [abs_of_nonneg (by linarith [hy.1])]
          linarith [hy.2, le_trans ht.2.le hxabs.2]
        exact (hf' y hyδ).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslopeξ⟩ := exists_hasDerivAt_eq_slope f' f'' ht.1 hcont2
        (fun y hy => hf' y (by
          have hyδ : |y| ≤ δ := by
            rw [abs_of_nonneg (by linarith [hy.1.le])]
            linarith [hy.2.le, le_trans ht.2.le hxabs.2]
          exact hyδ))
      have hξδ : |ξ| ≤ δ := by
        rw [abs_of_nonneg (by linarith [hξ.1.le])]
        linarith [hξ.2.le, le_trans ht.2.le hxabs.2]
      have hboundξ := hbound ξ hξδ
      have hposden : 0 < t - 0 := by linarith [ht.1]
      have heq : f'' ξ * (t - 0) = f' t - f' 0 := by
        rw [hslopeξ]
        field_simp [ne_of_gt hposden]
      have hle : m * (t - 0) ≤ f' t - f' 0 := by
        calc m * (t - 0) ≤ f'' ξ * (t - 0) :=
              mul_le_mul_of_nonneg_right hboundξ hposden.le
          _ = f' t - f' 0 := heq
      linarith
    have hg_cont : ContinuousOn g (Set.Icc 0 x) := by
      intro y hy
      have hyδ : |y| ≤ δ := by
        rw [abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.2, hxabs.2]
      exact (hg_has y hyδ).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslopeg⟩ := exists_hasDerivAt_eq_slope g
      (fun y => f' y - f' 0 - m * y) hpos hg_cont
      (fun y hy => hg_has y (by
        rw [abs_of_nonneg (by linarith [hy.1.le])]
        linarith [hy.2.le, hxabs.2]))
    have hderiv_nonneg : 0 ≤ f' c - f' 0 - m * c := hslope_deriv c hc
    have hden : 0 < x - 0 := by linarith [hpos]
    have hquot : 0 ≤ (g x - g 0) / (x - 0) := by
      rw [← hslopeg]
      exact hderiv_nonneg
    have hnumer : 0 ≤ g x - g 0 := by
      have hmul := mul_nonneg hquot hden.le
      have hcancel : ((g x - g 0) / (x - 0)) * (x - 0) = g x - g 0 := by
        field_simp [ne_of_gt hden]
      linarith
    have hgx : 0 ≤ g x := by linarith [hg0]
    change f 0 + f' 0 * x + (m / 2) * x ^ 2 ≤ f x
    have hdef : g x = f x - f 0 - f' 0 * x - (m / 2) * x ^ 2 := rfl
    linarith

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma one_add_rpow_linear_bounds {α : ℝ} (hα : 0 < α) :
    ∃ c > 0, ∃ C > 0, ∀ t ∈ Set.Icc (0:ℝ) 1,
      1 + c * t ≤ (1 + t) ^ α ∧ (1 + t) ^ α ≤ 1 + C * t := by
  rcases le_total 1 α with hα1 | hα1
  · refine ⟨α, hα, (2:ℝ) ^ α, by positivity, ?_⟩
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hlow : 1 + α * t ≤ (1 + t) ^ α := by
      have := one_add_mul_self_le_rpow_one_add (s := t) (by linarith) hα1
      linarith
    have hconv := convexOn_rpow hα1
    obtain ⟨_, hcv⟩ := hconv
    have hpts := hcv (show (1:ℝ) ∈ Set.Ici (0:ℝ) by norm_num)
      (show (2:ℝ) ∈ Set.Ici (0:ℝ) by norm_num)
      (show (0:ℝ) ≤ 1 - t by linarith) (show (0:ℝ) ≤ t by linarith)
      (by ring)
    simp only [smul_eq_mul] at hpts
    have harg : (1 - t) * 1 + t * 2 = 1 + t := by ring
    have hpow1 : (1:ℝ) ^ α = 1 := by simp
    rw [harg, hpow1] at hpts
    have hup : (1 + t) ^ α ≤ 1 + (2:ℝ) ^ α * t := by
      have hpos2 : (0:ℝ) ≤ (2:ℝ) ^ α := by positivity
      nlinarith [hpts, ht0, hpos2]
    exact ⟨hlow, hup⟩
  · have h20 : (1:ℝ) < (2:ℝ) ^ α := by
      have := Real.rpow_lt_rpow (show (0:ℝ) ≤ 1 by norm_num)
        (show (1:ℝ) < 2 by norm_num) hα
      simpa using this
    refine ⟨(2:ℝ) ^ α - 1, by linarith, α, hα, ?_⟩
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hup : (1 + t) ^ α ≤ 1 + α * t := by
      have := rpow_one_add_le_one_add_mul_self (s := t) (by linarith) hα.le hα1
      linarith
    have hconc := Real.concaveOn_rpow hα.le hα1
    obtain ⟨_, hcc⟩ := hconc
    have hpts := hcc (show (1:ℝ) ∈ Set.Ici (0:ℝ) by norm_num)
      (show (2:ℝ) ∈ Set.Ici (0:ℝ) by norm_num)
      (show (0:ℝ) ≤ 1 - t by linarith) (show (0:ℝ) ≤ t by linarith)
      (by ring)
    simp only [smul_eq_mul] at hpts
    have harg : (1 - t) * 1 + t * 2 = 1 + t := by ring
    have hpow1 : (1:ℝ) ^ α = 1 := by simp
    rw [harg, hpow1] at hpts
    have hlow : 1 + ((2:ℝ) ^ α - 1) * t ≤ (1 + t) ^ α := by
      nlinarith [hpts]
    exact ⟨hlow, hup⟩

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma rpow_bounds_Icc {α lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hle : lo ≤ hi) (hα : α ≠ 0) :
    let m := min (lo ^ α) (hi ^ α)
    let M := max (lo ^ α) (hi ^ α)
    0 < m ∧ 0 < M ∧ ∀ x ∈ Set.Icc lo hi, m ≤ x ^ α ∧ x ^ α ≤ M := by
  intro m M
  have hloα : 0 < lo ^ α := Real.rpow_pos_of_pos hlo α
  have hhiα : 0 < hi ^ α := Real.rpow_pos_of_pos hhi α
  have hm : 0 < m := lt_min hloα hhiα
  have hM : 0 < M := lt_of_lt_of_le hloα (le_max_left _ _)
  refine ⟨hm, hM, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le hlo hx.1
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · -- α < 0
    have hβpos : 0 < -α := by linarith
    have hxpow1 : lo ^ (-α) ≤ x ^ (-α) :=
      Real.rpow_le_rpow hlo.le hx.1 hβpos.le
    have hxpow2 : x ^ (-α) ≤ hi ^ (-α) :=
      Real.rpow_le_rpow hxpos.le hx.2 hβpos.le
    have hposlo : 0 < lo ^ (-α) := Real.rpow_pos_of_pos hlo _
    have hposx : 0 < x ^ (-α) := Real.rpow_pos_of_pos hxpos _
    have hposhi : 0 < hi ^ (-α) := Real.rpow_pos_of_pos hhi _
    have hxα_eq : x ^ α = (x ^ (-α))⁻¹ := by
      rw [← Real.rpow_neg hxpos.le]
      congr 1
      ring
    have hloα_eq : lo ^ α = (lo ^ (-α))⁻¹ := by
      rw [← Real.rpow_neg hlo.le]
      congr 1
      ring
    have hhiα_eq : hi ^ α = (hi ^ (-α))⁻¹ := by
      rw [← Real.rpow_neg hhi.le]
      congr 1
      ring
    have hinv1 : (hi ^ (-α))⁻¹ ≤ (x ^ (-α))⁻¹ :=
      inv_anti₀ hposx hxpow2
    have hinv2 : (x ^ (-α))⁻¹ ≤ (lo ^ (-α))⁻¹ :=
      inv_anti₀ hposlo hxpow1
    -- since α<0, m=hi^α, M=lo^α
    have hinvle : (hi ^ (-α))⁻¹ ≤ (lo ^ (-α))⁻¹ := by
      apply inv_anti₀ hposlo
      exact Real.rpow_le_rpow hlo.le hle hβpos.le
    have hm_eq : m = hi ^ α := by
      calc m = min ((lo ^ (-α))⁻¹) ((hi ^ (-α))⁻¹) := by
              rw [show m = min (lo ^ α) (hi ^ α) from rfl, hloα_eq, hhiα_eq]
        _ = (hi ^ (-α))⁻¹ := min_eq_right hinvle
        _ = hi ^ α := hhiα_eq.symm
    have hM_eq : M = lo ^ α := by
      calc M = max ((lo ^ (-α))⁻¹) ((hi ^ (-α))⁻¹) := by
              rw [show M = max (lo ^ α) (hi ^ α) from rfl, hloα_eq, hhiα_eq]
        _ = (lo ^ (-α))⁻¹ := max_eq_left hinvle
        _ = lo ^ α := hloα_eq.symm
    constructor
    · rw [hxα_eq, hm_eq, hhiα_eq]
      exact hinv1
    · rw [hxα_eq, hM_eq, hloα_eq]
      exact hinv2
  · -- α > 0
    have hx1 : lo ^ α ≤ x ^ α := Real.rpow_le_rpow hlo.le hx.1 hpos.le
    have hx2 : x ^ α ≤ hi ^ α := Real.rpow_le_rpow hxpos.le hx.2 hpos.le
    constructor
    · exact le_trans (min_le_left _ _) hx1
    · exact le_trans hx2 (le_max_right _ _)

lemma hasDerivAt_one_add_rpow (q x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun y : ℝ => (1 + y) ^ q) (q * (1 + x) ^ (q - 1)) x := by
  have hinner : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have houter : HasDerivAt (fun y : ℝ => y ^ q) (q * (1+x) ^ (q-1)) (1+x) := by
    exact Real.hasDerivAt_rpow_const (x := 1+x) (p:=q)
      (Or.inl (ne_of_gt (by linarith : 0 < 1+x)))
  have hcomp := houter.comp x hinner
  have hfun : (fun y : ℝ => (1 + y) ^ q) = ((fun y : ℝ => y ^ q) ∘ (fun y : ℝ => 1 + y)) := by
    funext y; rfl
  have hder : q * (1+x) ^ (q-1) * 1 = q * (1 + x) ^ (q - 1) := by ring
  have h1 := hcomp.congr_deriv hder
  rwa [← hfun] at h1

lemma hasDerivAt_deriv_one_add_rpow (q x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun y : ℝ => q * (1 + y) ^ (q - 1))
      (q * (q - 1) * (1 + x) ^ (q - 2)) x := by
  have hinner : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have houter : HasDerivAt (fun y : ℝ => y ^ (q-1)) ((q-1) * (1+x) ^ (q-1-1)) (1+x) := by
    exact Real.hasDerivAt_rpow_const (x := 1+x) (p:=q-1)
      (Or.inl (ne_of_gt (by linarith : 0 < 1+x)))
  have hcomp := houter.comp x hinner
  have hcomp2 : HasDerivAt (fun y : ℝ => (1 + y) ^ (q - 1))
      ((q - 1) * (1 + x) ^ (q - 2)) x := by
    have hfun : (fun y : ℝ => (1 + y) ^ (q - 1))
        = ((fun y : ℝ => y ^ (q - 1)) ∘ (fun y : ℝ => 1 + y)) := by
      funext y; rfl
    have hder : (q - 1) * (1+x) ^ (q-1-1) * 1 = (q - 1) * (1 + x) ^ (q - 2) := by
      have hexp : q - 1 - 1 = q - 2 := by ring
      rw [hexp]; ring
    have h1 := hcomp.congr_deriv hder
    rwa [← hfun] at h1
  have hmul := hcomp2.const_mul q
  have hder2 : q * ((q - 1) * (1 + x) ^ (q - 2)) = q * (q - 1) * (1 + x) ^ (q - 2) := by ring
  have hres := hmul.congr_deriv hder2
  simpa only [mul_assoc] using hres

lemma one_add_rpow_quadratic_bounds {q : ℝ} (hq : 1 < q) (hq2 : q ≠ 2) :
    ∃ m > 0, ∃ M > 0, ∀ x : ℝ, |x| ≤ (1/4 : ℝ) →
      1 + q * x + (m / 2) * x ^ 2 ≤ (1 + x) ^ q ∧
      (1 + x) ^ q ≤ 1 + q * x + (M / 2) * x ^ 2 := by
  have hαne : q - 2 ≠ 0 := by intro h; apply hq2; linarith
  obtain ⟨hm0, hM0, hbounds⟩ := rpow_bounds_Icc (α := q - 2) (lo := 3/4) (hi := 5/4)
    (by norm_num) (by norm_num) (by norm_num) hαne
  set m0 : ℝ := min ((3/4:ℝ) ^ (q - 2)) ((5/4:ℝ) ^ (q - 2))
  set M0 : ℝ := max ((3/4:ℝ) ^ (q - 2)) ((5/4:ℝ) ^ (q - 2))
  have hmpos : 0 < q * (q - 1) * m0 := by positivity
  have hMpos : 0 < q * (q - 1) * M0 := by positivity
  refine ⟨q * (q - 1) * m0, hmpos, q * (q - 1) * M0, hMpos, ?_⟩
  intro x hx
  have hxle : |x| ≤ (1/4:ℝ) := hx
  have hxabs := abs_le.mp hxle
  have hslo : (3/4:ℝ) ≤ 1 + x := by linarith [hxabs.1]
  have hshi : 1 + x ≤ (5/4:ℝ) := by linarith [hxabs.2]
  have hbase_pos : 0 < 1 + x := by linarith [hxabs.1]
  have hf'' : ∀ y, |y| ≤ (1/4:ℝ) →
      q * (q - 1) * m0 ≤ q * (q - 1) * (1 + y) ^ (q - 2) ∧
      q * (q - 1) * (1 + y) ^ (q - 2) ≤ q * (q - 1) * M0 := by
    intro y hy
    have hyabs := abs_le.mp hy
    have hmem : 1 + y ∈ Set.Icc (3/4:ℝ) (5/4:ℝ) :=
      ⟨by linarith [hyabs.1], by linarith [hyabs.2]⟩
    have hb := hbounds (1 + y) hmem
    have hqpos : 0 < q * (q - 1) := by nlinarith
    constructor
    · exact mul_le_mul_of_nonneg_left (by simpa [m0] using hb.1) hqpos.le
    · exact mul_le_mul_of_nonneg_left (by simpa [M0] using hb.2) hqpos.le
  have hder1 : ∀ y, |y| ≤ (1/4:ℝ) →
      HasDerivAt (fun z : ℝ => (1 + z) ^ q) (q * (1 + y) ^ (q - 1)) y := by
    intro y hy
    exact hasDerivAt_one_add_rpow q y (by linarith [(abs_le.mp hy).1])
  have hder2 : ∀ y, |y| ≤ (1/4:ℝ) →
      HasDerivAt (fun z : ℝ => q * (1 + z) ^ (q - 1))
        (q * (q - 1) * (1 + y) ^ (q - 2)) y := by
    intro y hy
    exact hasDerivAt_deriv_one_add_rpow q y (by linarith [(abs_le.mp hy).1])
  have hlow := quadratic_lower_of_second_deriv (f := fun z : ℝ => (1 + z) ^ q)
    (f' := fun z => q * (1 + z) ^ (q - 1))
    (f'' := fun z => q * (q - 1) * (1 + z) ^ (q - 2))
    (δ := 1/4) (m := q * (q - 1) * m0) (by norm_num) hder1 hder2
    (fun y hy => (hf'' y hy).1) x hxle
  have hup := quadratic_lower_of_second_deriv (f := fun z : ℝ => -((1 + z) ^ q))
    (f' := fun z => -(q * (1 + z) ^ (q - 1)))
    (f'' := fun z => -(q * (q - 1) * (1 + z) ^ (q - 2)))
    (δ := 1/4) (m := -(q * (q - 1) * M0)) (by norm_num)
    (fun y hy => (hder1 y hy).neg)
    (fun y hy => (hder2 y hy).neg)
    (fun y hy => by linarith [(hf'' y hy).2]) x hxle
  have hq1 : q * (1 + (0:ℝ)) ^ (q - 1) = q := by simp
  have h0pow : (1 + (0:ℝ)) ^ q = 1 := by simp
  simp only [h0pow, hq1] at hlow hup
  constructor
  · linarith
  · linarith

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

noncomputable def hCq (q : ℝ) : ℝ := (3 : ℝ) ^ (-1 / q)
noncomputable def hS (q eps : ℝ) : ℝ := (1 + eps) ^ q + (1 - eps) ^ q + 1
noncomputable def hA (q eps : ℝ) : ℝ := (hS q eps) ^ (-1 / q)
noncomputable def hR (q σ : ℝ) : ℝ := (2 * (1 + σ ^ 2) ^ (q / 2) + 1) ^ (-1 / q)

lemma hS_quadratic_bounds {q : ℝ} (hq : 1 < q) (hq2 : q ≠ 2) :
    ∃ δ > 0, ∃ m > 0, ∃ M > 0, ∀ eps : ℝ, |eps| ≤ δ →
      3 + m * eps ^ 2 ≤ hS q eps ∧ hS q eps ≤ 3 + M * eps ^ 2 := by
  obtain ⟨m, hm, M, hM, hbounds⟩ := one_add_rpow_quadratic_bounds hq hq2
  refine ⟨1/4, by norm_num, m, hm, M, hM, ?_⟩
  intro eps heps
  have h1 := hbounds eps heps
  have h2 := hbounds (-eps) (by simpa using heps)
  have hSdef : hS q eps = (1 + eps) ^ q + (1 + (-eps)) ^ q + 1 := by
    unfold hS; ring_nf
  rw [hSdef]
  constructor <;> nlinarith

lemma hCq_pos {q : ℝ} : 0 < hCq q := by
  unfold hCq
  exact Real.rpow_pos_of_pos (by norm_num) _

lemma hCq_lt_one {q : ℝ} (hq : 0 < q) : hCq q < 1 := by
  unfold hCq
  have hpos : 0 < 1 / q := by positivity
  have h := Real.rpow_lt_rpow (show (0:ℝ) ≤ 1 by norm_num)
    (show (1:ℝ) < 3 by norm_num) hpos
  have h1 : (1:ℝ) ^ (1 / q) = 1 := by simp
  rw [h1] at h
  have hneg : -1 / q = -(1 / q) := by ring
  rw [hneg, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  exact inv_lt_one_of_one_lt₀ h

lemma hCq_pow {q : ℝ} (hq : q ≠ 0) : (hCq q) ^ q = 1 / 3 := by
  unfold hCq
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hmul : (-1 / q) * q = -1 := by field_simp
  rw [hmul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

lemma hS_pos {q eps : ℝ} (hq : 1 < q) (heps : |eps| ≤ 1/4) : 0 < hS q eps := by
  have he := abs_le.mp heps
  have h1 : 0 < 1 + eps := by linarith [he.1]
  have h2 : 0 < 1 - eps := by linarith [he.2]
  have hp1 : 0 < (1 + eps) ^ q := Real.rpow_pos_of_pos h1 q
  have hp2 : 0 < (1 - eps) ^ q := Real.rpow_pos_of_pos h2 q
  unfold hS; linarith

lemma hA_pos {q eps : ℝ} (hq : 1 < q) (heps : |eps| ≤ 1/4) : 0 < hA q eps := by
  unfold hA
  exact Real.rpow_pos_of_pos (hS_pos hq heps) _

lemma hA_pow {q eps : ℝ} (hq : 1 < q) (hq0 : q ≠ 0) (heps : |eps| ≤ 1/4) :
    (hA q eps) ^ q = 1 / hS q eps := by
  unfold hA
  rw [← Real.rpow_mul (hS_pos hq heps).le]
  have hmul : (-1 / q) * q = -1 := by field_simp
  rw [hmul, Real.rpow_neg (hS_pos hq heps).le]
  simp

lemma hCq_sub_hA_bounds {q : ℝ} (hq : 1 < q) (hq2 : q ≠ 2) :
    ∃ δ > 0, ∃ c1 > 0, ∃ c2 > 0, ∀ eps : ℝ, 0 < eps → eps ≤ δ →
      c1 * eps ^ 2 ≤ hCq q - hA q eps ∧
      hCq q - hA q eps ≤ c2 * eps ^ 2 ∧
      hA q eps < hCq q ∧ 0 < hA q eps := by
  obtain ⟨δS, hδS, m, hm, M, hM, hSbounds⟩ := hS_quadratic_bounds hq hq2
  let δ := min (min δS (1 / 4)) (1 / (M + 1))
  have hδpos : 0 < δ := by
    apply lt_min
    · exact lt_min hδS (by norm_num)
    · positivity
  let d1 : ℝ := (1 / q) * (4 : ℝ) ^ (-1 / q - 1)
  let d2 : ℝ := (1 / q) * (3 : ℝ) ^ (-1 / q - 1)
  have hqpos : 0 < q := by linarith
  have hd1 : 0 < d1 := by
    unfold d1
    positivity
  have hd2 : 0 < d2 := by
    unfold d2
    positivity
  refine ⟨δ, hδpos, d1 * m, mul_pos hd1 hm, d2 * M, mul_pos hd2 hM, ?_⟩
  intro eps heps0 hepsδ
  have hleδS : eps ≤ δS := le_trans hepsδ (le_trans (min_le_left _ _) (min_le_left _ _))
  have hle14 : eps ≤ 1/4 := le_trans hepsδ (le_trans (min_le_left _ _) (min_le_right _ _))
  have hepsabs : |eps| ≤ 1/4 := by
    rw [abs_of_pos heps0]
    exact hle14
  have heps_δS : |eps| ≤ δS := by
    rw [abs_of_pos heps0]
    exact hleδS
  have hSbd := hSbounds eps heps_δS
  have hS3 : 3 < hS q eps := by
    have : 0 < m * eps ^ 2 := mul_pos hm (pow_pos heps0 2)
    linarith [hSbd.1]
  have hS4 : hS q eps ≤ 4 := by
    have hleδ : eps ≤ 1 / (M + 1) := le_trans hepsδ (min_le_right _ _)
    have hrecip_le1 : (1 : ℝ) / (M + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hepsle1 : eps ≤ 1 := le_trans hleδ hrecip_le1
    have hepsq_le : eps ^ 2 ≤ eps := by nlinarith [heps0, hepsle1]
    have hepsq : eps ^ 2 ≤ 1 / (M + 1) := le_trans hepsq_le hleδ
    have hMeps : M * eps ^ 2 ≤ M * (1 / (M + 1)) :=
      mul_le_mul_of_nonneg_left hepsq hM.le
    have hratio : M * (1 / (M + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      nlinarith [hM]
    linarith [hSbd.2]
  have hSpos := hS_pos hq hepsabs
  have hApos := hA_pos hq hepsabs
  have hAeq : hA q eps = (hS q eps) ^ (-1 / q) := rfl
  have hCqeq : hCq q = (3 : ℝ) ^ (-1 / q) := rfl
  -- MVT for g(t)=t^(-1/q) on [3, S]
  let g : ℝ → ℝ := fun t => t ^ (-1 / q)
  have hderiv_g : ∀ t ∈ Set.Icc (3 : ℝ) (hS q eps),
      HasDerivAt g ((-1 / q) * t ^ (-1 / q - 1)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have hd := Real.hasDerivAt_rpow_const (x := t) (p := -1/q) (Or.inl (ne_of_gt htpos))
    simpa [g] using hd
  have hcont_g : ContinuousOn g (Set.Icc (3 : ℝ) (hS q eps)) := by
    intro t ht
    exact (hderiv_g t ht).continuousAt.continuousWithinAt
  have h3ltS : (3 : ℝ) < hS q eps := hS3
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun t => (-1 / q) * t ^ (-1 / q - 1)) h3ltS hcont_g
    (fun t ht => hderiv_g t ⟨le_of_lt (by linarith [ht.1]), le_of_lt ht.2⟩)
  have hξmem : ξ ∈ Set.Ioo (3:ℝ) (hS q eps) := hξ
  have hξpos : 0 < ξ := by linarith [hξ.1]
  have hξ3 : (3:ℝ) < ξ := hξ.1
  have hξ4 : ξ < 4 := by linarith [hξ.2, hS4]
  have hslope' : (-1 / q) * ξ ^ (-1 / q - 1)
      = (g (hS q eps) - g 3) / (hS q eps - 3) := hslope
  have hdenpos : 0 < hS q eps - 3 := by linarith
  have hga : g (hS q eps) = hA q eps := rfl
  have hgcq : g 3 = hCq q := rfl
  have hmul : g (hS q eps) - g 3
      = ((-1 / q) * ξ ^ (-1 / q - 1)) * (hS q eps - 3) := by
    rw [hslope']
    field_simp [ne_of_gt hdenpos]
  have hdelta_eq : hCq q - hA q eps
      = (1 / q) * ξ ^ (-1 / q - 1) * (hS q eps - 3) := by
    rw [hgcq, hga] at hmul
    linear_combination -hmul
  -- bound ξ^(-1/q-1) between 4^... and 3^...
  have hαpos : 0 < 1 / q + 1 := by positivity
  have hexp : -1 / q - 1 = -(1 / q + 1) := by ring
  have hpow4 : ξ ^ (-1 / q - 1) ≤ ξ ^ (-1 / q - 1) := le_rfl
  have hbase_high : (4:ℝ) ^ (-1 / q - 1) ≤ ξ ^ (-1 / q - 1) := by
    have h := rpow_neg_mono hξpos (by norm_num : (0:ℝ) < 4) (le_of_lt hξ4) hαpos.le
    rw [show -1 / q - 1 = -(1 / q + 1) by ring]
    exact h
  have hbase_low : ξ ^ (-1 / q - 1) ≤ (3:ℝ) ^ (-1 / q - 1) := by
    rw [show -1 / q - 1 = -(1 / q + 1) by ring]
    rw [Real.rpow_neg (show (0:ℝ) ≤ ξ by positivity),
      Real.rpow_neg (show (0:ℝ) ≤ 3 by norm_num)]
    apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) _)
    exact Real.rpow_le_rpow (show (0:ℝ) ≤ 3 by norm_num) (le_of_lt hξ3) hαpos.le
  have hS3' : m * eps ^ 2 ≤ hS q eps - 3 := by linarith [hSbd.1]
  have hS3'' : hS q eps - 3 ≤ M * eps ^ 2 := by linarith [hSbd.2]
  have hδlower : d1 * m * eps ^ 2 ≤ hCq q - hA q eps := by
    calc d1 * m * eps ^ 2 = ((1 / q) * (4:ℝ) ^ (-1 / q - 1)) * (m * eps ^ 2) := by ring
      _ ≤ ((1 / q) * ξ ^ (-1 / q - 1)) * (hS q eps - 3) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hbase_high (by positivity)
          · exact hS3'
          · exact mul_nonneg hm.le (sq_nonneg eps)
          · positivity
      _ = hCq q - hA q eps := hdelta_eq.symm
  have hδupper : hCq q - hA q eps ≤ d2 * M * eps ^ 2 := by
    calc hCq q - hA q eps
        = ((1 / q) * ξ ^ (-1 / q - 1)) * (hS q eps - 3) := hdelta_eq
      _ ≤ ((1 / q) * (3:ℝ) ^ (-1 / q - 1)) * (M * eps ^ 2) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hbase_low (by positivity)
          · exact hS3''
          · positivity
          · positivity
      _ = d2 * M * eps ^ 2 := by ring
  refine ⟨hδlower, hδupper, ?_, hApos⟩
  have h1 : 0 < d1 * m * eps ^ 2 := by positivity
  linarith

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

noncomputable def hRden (q σ : ℝ) : ℝ := 2 * (1 + σ ^ 2) ^ (q / 2) + 1

lemma hR_eq (q σ : ℝ) : hR q σ = (hRden q σ) ^ (-1 / q) := rfl

lemma hRden_pos {q σ : ℝ} (hq : 0 < q) : 0 < hRden q σ := by
  unfold hRden
  have h1 : 0 < 1 + σ^2 := by positivity
  have hp : 0 < (1 + σ^2) ^ (q/2) := Real.rpow_pos_of_pos h1 _
  positivity

lemma hR_pos {q σ : ℝ} (hq : 0 < q) : 0 < hR q σ := by
  rw [hR_eq]
  exact Real.rpow_pos_of_pos (hRden_pos hq) _

lemma hR_pow {q σ : ℝ} (hq0 : q ≠ 0) :
    (hR q σ) ^ q = 1 / hRden q σ := by
  rw [hR_eq]
  have hbase : 0 < hRden q σ := by
    unfold hRden
    have h1 : 0 < 1 + σ^2 := by positivity
    have hp : 0 < (1 + σ^2) ^ (q/2) := Real.rpow_pos_of_pos h1 _
    positivity
  rw [← Real.rpow_mul hbase.le]
  have hmul : (-1 / q) * q = -1 := by field_simp
  rw [hmul, Real.rpow_neg hbase.le]
  simp

lemma hR_le_hCq {q σ : ℝ} (hq : 1 < q) : hR q σ ≤ hCq q := by
  have hqpos : 0 < q := by linarith
  rw [hR_eq]
  unfold hCq
  have hden3 : (3:ℝ) ≤ hRden q σ := by
    unfold hRden
    have h1 : 1 ≤ (1 + σ^2) ^ (q/2) := Real.one_le_rpow (by nlinarith [sq_nonneg σ]) (by positivity)
    linarith
  have hpos3 : (0:ℝ) ≤ 3 := by norm_num
  have hα : 0 ≤ 1 / q := by positivity
  have hexp : -1 / q = -(1 / q) := by ring
  rw [hexp, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    Real.rpow_neg (hRden_pos hqpos).le]
  -- want (den)^(−α) ≤ 3^−α -> inverse anti mono
  apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) _)
  exact Real.rpow_le_rpow hpos3 hden3 hα

lemma hR_bounds_le_one {q : ℝ} (hq : 1 < q) :
    ∃ c1 > 0, ∃ c2 > 0, ∀ σ : ℝ, |σ| ≤ 1 →
      c1 * σ ^ 2 ≤ hCq q - hR q σ ∧
      hCq q - hR q σ ≤ c2 * σ ^ 2 ∧
      0 < hR q σ ∧ hR q σ ≤ hCq q := by
  have hqpos : 0 < q := by linarith
  obtain ⟨c, hc, C, hC, hlin⟩ := one_add_rpow_linear_bounds (α := q/2) (by positivity)
  let Dmax : ℝ := 3 + 2 * C
  have hDmax_pos : 0 < Dmax := by unfold Dmax; linarith
  have hDmax_gt3 : 3 < Dmax := by unfold Dmax; linarith
  let d1 : ℝ := (1 / q) * Dmax ^ (-1 / q - 1)
  let d2 : ℝ := (1 / q) * (3:ℝ) ^ (-1 / q - 1)
  have hd1 : 0 < d1 := by unfold d1; positivity
  have hd2 : 0 < d2 := by unfold d2; positivity
  refine ⟨2 * c * d1, by positivity, 2 * C * d2, by positivity, ?_⟩
  intro σ hσ
  have hσabs := abs_le.mp hσ
  have ht0 : 0 ≤ σ^2 := sq_nonneg σ
  have ht1 : σ^2 ≤ 1 := by nlinarith [sq_abs σ, hσabs.1, hσabs.2, abs_nonneg σ]
  have hD_bounds : 1 + c * σ^2 ≤ (1 + σ^2) ^ (q/2) ∧
      (1 + σ^2) ^ (q/2) ≤ 1 + C * σ^2 := by
    simpa using hlin (σ^2) ⟨ht0, ht1⟩
  have hD3 : (3:ℝ) ≤ hRden q σ := by
    unfold hRden
    nlinarith [hD_bounds.1]
  have hDmax : hRden q σ ≤ Dmax := by
    unfold hRden Dmax
    nlinarith [hD_bounds.2]
  have hposσ : 0 ≤ σ^2 := ht0
  rcases eq_or_lt_of_le hposσ with hσ0 | hσpos
  · -- σ^2 =0
    have hσeq : σ = 0 := by nlinarith [sq_nonneg σ, hσ0]
    subst hσeq
    have hR0 : hR q 0 = hCq q := by
      unfold hR hCq
      norm_num
    rw [hR0]
    refine ⟨?_, ?_, hCq_pos, le_rfl⟩
    · simp
    · simp
  · -- σ^2 >0 => D>3
    have hDgt3 : 3 < hRden q σ := by
      unfold hRden
      nlinarith [hD_bounds.1, hσpos, hc]
    -- MVT on g(t)=t^(-1/q) on [3,D]
    let g : ℝ → ℝ := fun t => t ^ (-1 / q)
    have hderiv_g : ∀ t ∈ Set.Icc (3:ℝ) (hRden q σ),
        HasDerivAt g ((-1 / q) * t ^ (-1 / q - 1)) t := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hd := Real.hasDerivAt_rpow_const (x := t) (p := -1/q) (Or.inl (ne_of_gt htpos))
      simpa [g] using hd
    have hcont_g : ContinuousOn g (Set.Icc (3:ℝ) (hRden q σ)) := by
      intro t ht
      exact (hderiv_g t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t => (-1/q) * t ^ (-1/q - 1)) hDgt3 hcont_g
      (fun t ht => hderiv_g t ⟨le_of_lt (by linarith [ht.1]), le_of_lt ht.2⟩)
    have hξ3 : (3:ℝ) < ξ := hξ.1
    have hξpos : 0 < ξ := by linarith
    have hξD : ξ < hRden q σ := hξ.2
    have hξDmax : ξ ≤ Dmax := le_of_lt (lt_of_lt_of_le hξD hDmax)
    have hdenpos : 0 < hRden q σ - 3 := by linarith
    have hga : g (hRden q σ) = hR q σ := rfl
    have hgcq : g 3 = hCq q := rfl
    have hmul : g (hRden q σ) - g 3
        = ((-1/q) * ξ ^ (-1/q - 1)) * (hRden q σ - 3) := by
      rw [hslope]
      field_simp [ne_of_gt hdenpos]
    have hdelta_eq : hCq q - hR q σ
        = (1/q) * ξ ^ (-1/q - 1) * (hRden q σ - 3) := by
      rw [hgcq, hga] at hmul
      linear_combination -hmul
    have hαpos : 0 < 1 / q + 1 := by positivity
    have hbase_high : (Dmax:ℝ) ^ (-1/q - 1) ≤ ξ ^ (-1/q - 1) := by
      have h := rpow_neg_mono hξpos hDmax_pos hξDmax hαpos.le
      rw [show -1/q - 1 = -(1/q + 1) by ring]
      exact h
    have hbase_low : ξ ^ (-1/q - 1) ≤ (3:ℝ) ^ (-1/q - 1) := by
      rw [show -1/q - 1 = -(1/q + 1) by ring]
      rw [Real.rpow_neg hξpos.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) _)
      exact Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3) (le_of_lt hξ3) hαpos.le
    have hDm3_low : 2 * c * σ^2 ≤ hRden q σ - 3 := by
      unfold hRden; nlinarith [hD_bounds.1]
    have hDm3_up : hRden q σ - 3 ≤ 2 * C * σ^2 := by
      unfold hRden; nlinarith [hD_bounds.2]
    have hδlower : 2 * c * d1 * σ^2 ≤ hCq q - hR q σ := by
      calc 2 * c * d1 * σ^2
          = ((1/q) * (Dmax:ℝ) ^ (-1/q - 1)) * (2 * c * σ^2) := by ring
        _ ≤ ((1/q) * ξ ^ (-1/q - 1)) * (hRden q σ - 3) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hbase_high (by positivity)
            · exact hDm3_low
            · positivity
            · positivity
        _ = hCq q - hR q σ := hdelta_eq.symm
    have hδupper : hCq q - hR q σ ≤ 2 * C * d2 * σ^2 := by
      calc hCq q - hR q σ
          = ((1/q) * ξ ^ (-1/q - 1)) * (hRden q σ - 3) := hdelta_eq
        _ ≤ ((1/q) * (3:ℝ) ^ (-1/q - 1)) * (2 * C * σ^2) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hbase_low (by positivity)
            · exact hDm3_up
            · positivity
            · positivity
        _ = 2 * C * d2 * σ^2 := by ring
    exact ⟨hδlower, hδupper, hR_pos hqpos, hR_le_hCq hq⟩

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

noncomputable def xm (n : ℕ) (hn : 3 ≤ n) (q : ℝ≥0∞) (eps : ℝ) : Coordinates n :=
  vec3 hn
    (((hA q.toReal eps * (1 - eps)) : ℝ) : ℂ)
    (((hA q.toReal eps * (1 + eps)) : ℝ) : ℂ)
    (((hA q.toReal eps) : ℝ) : ℂ)

noncomputable def xp (n : ℕ) (hn : 3 ≤ n) (q : ℝ≥0∞) (eps : ℝ) : Coordinates n :=
  vec3 hn
    (((hA q.toReal eps * (1 + eps)) : ℝ) : ℂ)
    (((hA q.toReal eps * (1 - eps)) : ℝ) : ℂ)
    (((hA q.toReal eps) : ℝ) : ℂ)

lemma xm_norm_one {n : ℕ} (hn : 3 ≤ n) (q : ℝ≥0∞) {eps : ℝ}
    (hq1 : 1 < q.toReal) (heps : |eps| ≤ 1/4) :
    ‖WithLp.toLp q (xm n hn q eps)‖ = 1 := by
  have hq0 : 0 < q.toReal := by linarith
  have he := abs_le.mp heps
  have he1 : 0 ≤ 1 - eps := by linarith [he.2]
  have he2 : 0 ≤ 1 + eps := by linarith [he.1]
  have hApos : 0 < hA q.toReal eps := hA_pos hq1 heps
  have hA1 : 0 ≤ hA q.toReal eps * (1 - eps) := mul_nonneg hApos.le he1
  have hA2 : 0 ≤ hA q.toReal eps * (1 + eps) := mul_nonneg hApos.le he2
  rw [xm, norm_toLp_fin_vec3 hn q hq0]
  have hnorm : ∀ a : ℝ, 0 ≤ a → ‖(a : ℂ)‖ = a := by
    intro a ha
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  rw [hnorm _ hA1, hnorm _ hA2, hnorm _ hApos.le]
  have hpow1 : (hA q.toReal eps * (1 - eps)) ^ q.toReal
      = (hA q.toReal eps) ^ q.toReal * (1 - eps) ^ q.toReal :=
    Real.mul_rpow hApos.le he1
  have hpow2 : (hA q.toReal eps * (1 + eps)) ^ q.toReal
      = (hA q.toReal eps) ^ q.toReal * (1 + eps) ^ q.toReal :=
    Real.mul_rpow hApos.le he2
  rw [hpow1, hpow2]
  have hSdef : hS q.toReal eps
      = (1 + eps) ^ q.toReal + (1 - eps) ^ q.toReal + 1 := rfl
  have hAq : (hA q.toReal eps) ^ q.toReal = 1 / hS q.toReal eps :=
    hA_pow hq1 hq0.ne' heps
  rw [hAq]
  have hSpos : hS q.toReal eps ≠ 0 := (hS_pos hq1 heps).ne'
  have hsum : (1 / hS q.toReal eps) * (1 - eps) ^ q.toReal
      + (1 / hS q.toReal eps) * (1 + eps) ^ q.toReal
      + (1 / hS q.toReal eps) = 1 := by
    field_simp [hSpos]
    rw [hSdef]
    first | done | ring
  rw [show (1 / hS q.toReal eps) * (1 - eps) ^ q.toReal
      + (1 / hS q.toReal eps) * (1 + eps) ^ q.toReal
      + 1 / hS q.toReal eps = 1 by linarith [hsum]]
  simp

lemma xp_norm_one {n : ℕ} (hn : 3 ≤ n) (q : ℝ≥0∞) {eps : ℝ}
    (hq1 : 1 < q.toReal) (heps : |eps| ≤ 1/4) :
    ‖WithLp.toLp q (xp n hn q eps)‖ = 1 := by
  have hq0 : 0 < q.toReal := by linarith
  have he := abs_le.mp heps
  have he1 : 0 ≤ 1 - eps := by linarith [he.2]
  have he2 : 0 ≤ 1 + eps := by linarith [he.1]
  have hApos : 0 < hA q.toReal eps := hA_pos hq1 heps
  have hA1 : 0 ≤ hA q.toReal eps * (1 + eps) := mul_nonneg hApos.le he2
  have hA2 : 0 ≤ hA q.toReal eps * (1 - eps) := mul_nonneg hApos.le he1
  rw [xp, norm_toLp_fin_vec3 hn q hq0]
  have hnorm : ∀ a : ℝ, 0 ≤ a → ‖(a : ℂ)‖ = a := by
    intro a ha
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  rw [hnorm _ hA1, hnorm _ hA2, hnorm _ hApos.le]
  have hpow1 : (hA q.toReal eps * (1 + eps)) ^ q.toReal
      = (hA q.toReal eps) ^ q.toReal * (1 + eps) ^ q.toReal :=
    Real.mul_rpow hApos.le he2
  have hpow2 : (hA q.toReal eps * (1 - eps)) ^ q.toReal
      = (hA q.toReal eps) ^ q.toReal * (1 - eps) ^ q.toReal :=
    Real.mul_rpow hApos.le he1
  rw [hpow1, hpow2]
  have hSdef : hS q.toReal eps
      = (1 + eps) ^ q.toReal + (1 - eps) ^ q.toReal + 1 := rfl
  have hAq : (hA q.toReal eps) ^ q.toReal = 1 / hS q.toReal eps :=
    hA_pow hq1 hq0.ne' heps
  rw [hAq]
  have hSpos : hS q.toReal eps ≠ 0 := (hS_pos hq1 heps).ne'
  have hsum : (1 / hS q.toReal eps) * (1 + eps) ^ q.toReal
      + (1 / hS q.toReal eps) * (1 - eps) ^ q.toReal
      + (1 / hS q.toReal eps) = 1 := by
    field_simp [hSpos]
    rw [hSdef]
    first | done | ring
  rw [show (1 / hS q.toReal eps) * (1 + eps) ^ q.toReal
      + (1 / hS q.toReal eps) * (1 - eps) ^ q.toReal
      + 1 / hS q.toReal eps = 1 by linarith [hsum]]
  simp

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma equal_norm_span_param {z0 z1 z2 : ℂ} (hz2 : z2 ≠ 0)
    (hsum : z0 + z1 = 2 * z2) (hnorm : ‖z0‖ = ‖z1‖) :
    ∃ σ : ℝ, z0 = z2 * (1 + (σ : ℂ) * Complex.I) ∧
      z1 = z2 * (1 - (σ : ℂ) * Complex.I) := by
  let w : ℂ := z0 / z2
  have hz0w : z0 = z2 * w := by
    dsimp [w]; field_simp [hz2]
  have hz1w : z1 = z2 * (2 - w) := by
    have : z1 = 2 * z2 - z0 := by linear_combination hsum
    rw [this, hz0w]
    ring
  have hnormw : ‖w‖ = ‖2 - w‖ := by
    have h1 : ‖z0‖ = ‖z2‖ * ‖w‖ := by rw [hz0w, norm_mul]
    have h2 : ‖z1‖ = ‖z2‖ * ‖2 - w‖ := by rw [hz1w, norm_mul]
    have hz2norm : ‖z2‖ ≠ 0 := norm_ne_zero_iff.mpr hz2
    rw [h1, h2] at hnorm
    exact mul_left_cancel₀ hz2norm hnorm
  have hns : Complex.normSq w = Complex.normSq (2 - w) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnormw]
  have hre : w.re = 1 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hns
    have h2re : (2 : ℂ).re = 2 := by norm_num
    have h2im : (2 : ℂ).im = 0 := by norm_num
    rw [h2re, h2im] at hns
    nlinarith
  let σ : ℝ := w.im
  have hweqσ : w = 1 + (σ : ℂ) * Complex.I := by
    have h := (Complex.re_add_im w).symm
    rw [hre] at h
    simpa [σ] using h
  have h2wσ : 2 - w = 1 - (σ : ℂ) * Complex.I := by
    rw [hweqσ]
    ring
  refine ⟨σ, ?_, ?_⟩
  · rw [hz0w, hweqσ]
  · rw [hz1w, h2wσ]

lemma norm_one_add_mul_I (σ : ℝ) :
    ‖(1 : ℂ) + (σ : ℂ) * Complex.I‖ = Real.sqrt (1 + σ ^ 2) := by
  have hsq : ‖(1 : ℂ) + (σ : ℂ) * Complex.I‖ ^ 2 = 1 + σ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) + (σ : ℂ) * Complex.I))]
  rw [hsq]

lemma norm_one_sub_mul_I (σ : ℝ) :
    ‖(1 : ℂ) - (σ : ℂ) * Complex.I‖ = Real.sqrt (1 + σ ^ 2) := by
  have hsq : ‖(1 : ℂ) - (σ : ℂ) * Complex.I‖ ^ 2 = 1 + σ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) - (σ : ℂ) * Complex.I))]
  rw [hsq]

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma mem_span_xm_xp_relation {n : ℕ} (hn : 3 ≤ n) (q : ℝ≥0∞) (eps : ℝ)
    {z : Coordinates n}
    (hz : z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n))) :
    z (i0 hn) + z (i1 hn) = 2 * z (i2 hn) := by
  rw [Submodule.mem_span_pair] at hz
  rcases hz with ⟨a, b, rfl⟩
  simp [Pi.add_apply, Pi.smul_apply, xm, xp, vec3_i0, vec3_i1, vec3_i2]
  ring

lemma mem_span_xm_xp_zero_outside {n : ℕ} (hn : 3 ≤ n) (q : ℝ≥0∞) (eps : ℝ)
    {z : Coordinates n}
    (hz : z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n)))
    {k : Fin n} (h0 : k ≠ i0 hn) (h1 : k ≠ i1 hn) (h2 : k ≠ i2 hn) :
    z k = 0 := by
  rw [Submodule.mem_span_pair] at hz
  rcases hz with ⟨a, b, rfl⟩
  simp [Pi.add_apply, Pi.smul_apply, xm, xp,
    vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2]

lemma mem_span_xm_xp_eq_vec3 {n : ℕ} (hn : 3 ≤ n) (q : ℝ≥0∞) (eps : ℝ)
    {z : Coordinates n}
    (hz : z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n))) :
    z = vec3 hn (z (i0 hn)) (z (i1 hn)) (z (i2 hn)) := by
  funext k
  by_cases h0 : k = i0 hn
  · subst h0; rw [vec3_i0]
  · by_cases h1 : k = i1 hn
    · subst h1; rw [vec3_i1]
    · by_cases h2 : k = i2 hn
      · subst h2; rw [vec3_i2]
      · rw [mem_span_xm_xp_zero_outside hn q eps hz h0 h1 h2,
          vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2]

lemma span_param_norm {n : ℕ} (hn : 3 ≤ n) (q : ℝ≥0∞) (eps : ℝ)
    {z : Coordinates n}
    (hspan : z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n)))
    (hunit : ‖WithLp.toLp q z‖ = 1)
    (heqnorm : ‖z (i0 hn)‖ = ‖z (i1 hn)‖)
    (hz2 : z (i2 hn) ≠ 0) (hq1 : 1 < q.toReal) :
    ∃ σ : ℝ,
      z (i0 hn) = z (i2 hn) * (1 + (σ : ℂ) * Complex.I) ∧
      z (i1 hn) = z (i2 hn) * (1 - (σ : ℂ) * Complex.I) ∧
      ‖z (i2 hn)‖ = hR q.toReal σ := by
  have hrel := mem_span_xm_xp_relation hn q eps hspan
  obtain ⟨σ, h0eq, h1eq⟩ := equal_norm_span_param hz2 hrel heqnorm
  refine ⟨σ, h0eq, h1eq, ?_⟩
  have hq0 : 0 < q.toReal := by linarith
  have hzvec := mem_span_xm_xp_eq_vec3 hn q eps hspan
  have hnorm := hunit
  rw [hzvec, norm_toLp_fin_vec3 hn q hq0] at hnorm
  -- replace norms of z i0,z i1 with r*sqrt
  set R : ℝ := ‖z (i2 hn)‖
  have hRnonneg : 0 ≤ R := norm_nonneg _
  have hnorm0 : ‖z (i0 hn)‖ = R * Real.sqrt (1 + σ ^ 2) := by
    rw [h0eq, norm_mul]
    congr 1
    rw [norm_one_add_mul_I]
  have hnorm1 : ‖z (i1 hn)‖ = R * Real.sqrt (1 + σ ^ 2) := by
    rw [h1eq, norm_mul]
    congr 1
    rw [norm_one_sub_mul_I]
  rw [hnorm0, hnorm1] at hnorm
  -- simplify powers
  have hsq_rpow : (R * Real.sqrt (1 + σ ^ 2)) ^ q.toReal
      = R ^ q.toReal * (1 + σ ^ 2) ^ (q.toReal / 2) := by
    rw [Real.mul_rpow hRnonneg (Real.sqrt_nonneg _)]
    congr 1
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ 1 + σ ^ 2)]
    congr 1
    ring
  have hbase_eq : (R * Real.sqrt (1 + σ ^ 2)) ^ q.toReal
        + (R * Real.sqrt (1 + σ ^ 2)) ^ q.toReal + R ^ q.toReal
      = R ^ q.toReal * hRden q.toReal σ := by
    rw [hsq_rpow]
    unfold hRden
    ring
  have hpow := congrArg (fun x : ℝ => x ^ q.toReal) hnorm
  rw [hbase_eq] at hpow
  have hleft : ((R ^ q.toReal * hRden q.toReal σ) ^ (1 / q.toReal)) ^ q.toReal
      = R ^ q.toReal * hRden q.toReal σ := by
    have hnn : 0 ≤ R ^ q.toReal * hRden q.toReal σ :=
      mul_nonneg (Real.rpow_nonneg hRnonneg _) (hRden_pos hq0).le
    rw [← Real.rpow_mul hnn]
    have : 1 / q.toReal * q.toReal = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [hleft] at hpow
  have hone : (1:ℝ) ^ q.toReal = 1 := by simp
  rw [hone] at hpow
  -- now R^q * D =1
  have hDpos : 0 < hRden q.toReal σ := hRden_pos hq0
  have hRpow : R ^ q.toReal = (hR q.toReal σ) ^ q.toReal := by
    rw [hR_pow hq0.ne']
    have hReq : R ^ q.toReal = 1 / hRden q.toReal σ := by
      rw [eq_div_iff hDpos.ne']
      exact hpow
    rw [hReq, ← hR_pow hq0.ne']
  exact Real.rpow_left_inj hRnonneg (hR_pos hq0).le hq0.ne' |>.mp hRpow

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma rpow_two_sum_lower_mean {r A B : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (2 : ℝ) ^ (1 / r - 1) * (A + B) ≤ (A ^ r + B ^ r) ^ (1 / r) := by
  have hrpos : 0 < r := by linarith
  obtain ⟨_, hconv⟩ := convexOn_rpow hr
  have hmain := hconv (show A ∈ Set.Ici (0:ℝ) by exact hA)
    (show B ∈ Set.Ici (0:ℝ) by exact hB)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmain
  have hleft : (1/2 : ℝ) * A + (1/2 : ℝ) * B = (A + B) / 2 := by ring
  have hright : (1/2 : ℝ) * A ^ r + (1/2 : ℝ) * B ^ r = (A ^ r + B ^ r) / 2 := by ring
  rw [hleft, hright] at hmain
  have hmain2 : 2 * ((A + B) / 2) ^ r ≤ A ^ r + B ^ r := by linarith
  have hpow : (2 : ℝ) ^ (1 - r) * (A + B) ^ r ≤ A ^ r + B ^ r := by
    have hp2 : (2:ℝ) ^ r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    have htwo : (2:ℝ) ^ (1 - r) * (2:ℝ) ^ r = 2 := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      have : 1 - r + r = 1 := by ring
      rw [this, Real.rpow_one]
    have hdiv : ((A + B) / 2) ^ r = (A + B) ^ r / (2:ℝ) ^ r :=
      Real.div_rpow (by positivity) (by norm_num) r
    calc (2 : ℝ) ^ (1 - r) * (A + B) ^ r
        = ((2 : ℝ) ^ (1 - r) * (2:ℝ) ^ r) * ((A + B) ^ r / (2:ℝ) ^ r) := by
            field_simp [hp2]
      _ = 2 * ((A + B) / 2) ^ r := by rw [htwo, hdiv]
      _ ≤ A ^ r + B ^ r := hmain2
  have hnonneg : 0 ≤ (2 : ℝ) ^ (1 - r) * (A + B) ^ r := by positivity
  have hstep := Real.rpow_le_rpow hnonneg hpow (show 0 ≤ 1/r by positivity)
  have hlhs : ((2 : ℝ) ^ (1 - r) * (A + B) ^ r) ^ (1 / r)
      = (2 : ℝ) ^ (1 / r - 1) * (A + B) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have h2 : ((2 : ℝ) ^ (1 - r)) ^ (1 / r) = (2 : ℝ) ^ (1 / r - 1) := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      field_simp
    have hx : (((A + B) ^ r) ^ (1 / r)) = A + B := by
      rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ A + B)]
      have : r * (1 / r) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [h2, hx]
  rw [hlhs] at hstep
  exact hstep

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma real_sqrt_endpoints_lower (x y d : ℝ) :
    2 * Real.sqrt (d ^ 2 + y ^ 2)
      ≤ Real.sqrt ((x - d) ^ 2 + y ^ 2) + Real.sqrt ((x + d) ^ 2 + y ^ 2) := by
  let U := Real.sqrt ((x - d) ^ 2 + y ^ 2)
  let V := Real.sqrt ((x + d) ^ 2 + y ^ 2)
  let W := Real.sqrt (d ^ 2 + y ^ 2)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hU2 : U ^ 2 = (x - d) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hV2 : V ^ 2 = (x + d) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hW2 : W ^ 2 = d ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  change 2 * W ≤ U + V
  by_cases hcase : W ^ 2 ≤ x ^ 2
  · -- triangle in Euclidean plane via sqrt: U+V≥2√(x²+y²)≥2W
    have htri : 2 * Real.sqrt (x ^ 2 + y ^ 2) ≤ U + V := by
      -- use two-dimensional Minkowski? prove by squaring similarly maybe easier use Cauchy?
      have hprod : (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 = x^2+y^2 := Real.sq_sqrt (by positivity)
      -- Use ‖?‖: define complex vectors? Simpler prove (2√...)²≤(U+V)² via nlinarith with U*V≥? Here U,V nonneg; product U*V ≥? 
      -- Actually U,V are norms of (x-d,y),(x+d,y) in R^2; Minkowski follows from Cauchy? We can reuse square algebra: want 4(x²+y²) ≤ U²+V²+2UV =2(x²+d²+y²)+2UV -> need 2UV ≥2(x²+y²? wait 4x²+4y² -2x²-2d²-2y² =2(x²+y²-d²)).
      -- Need UV≥ x²+y²-d². Square: U²V² - (x²+y²-d²)² =? Let S=x²+y². U²V²=((S+d²)^2-4x²d²). (S-d²)^2 diff=4S d²-4x²d²=4y²d²≥0. So true! Could just use nlinarith with sqrt product similar.
      have hprod_ge : x^2 + y^2 - d^2 ≤ U * V := by
        by_cases hlow : x^2 + y^2 - d^2 ≤ 0
        · have hprod_nonneg : 0 ≤ U * V := mul_nonneg hU hV
          linarith
        · have hpos : 0 < x^2 + y^2 - d^2 := lt_of_not_ge hlow
          have hsqprod : ((x^2 + y^2 - d^2))^2 ≤ (U*V)^2 := by
            have hprod : (U*V)^2 = ((x - d)^2 + y^2) * ((x + d)^2 + y^2) := by
              rw [← hU2, ← hV2]; ring
            rw [hprod]
            nlinarith [sq_nonneg (2*x*y), sq_nonneg (x^2+y^2-d^2)]
          have hUVnonneg : 0 ≤ U*V := mul_nonneg hU hV
          exact le_of_sq_le_sq hsqprod hUVnonneg
      have hnonnegroot : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_nonneg _
      have hsqtarget : (2 * Real.sqrt (x ^ 2 + y ^ 2))^2 ≤ (U + V)^2 := by
        have hroot2 : (Real.sqrt (x^2+y^2))^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
        nlinarith [hU2, hV2, hprod_ge, hroot2]
      exact le_of_sq_le_sq hsqtarget (by linarith)
    have hroot_ge : Real.sqrt (d^2+y^2) ≤ Real.sqrt (x^2+y^2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · -- W² > x²
    have hgt : x ^ 2 < W ^ 2 := lt_of_not_ge hcase
    have hdiffpos : 0 < W ^ 2 - x ^ 2 := by linarith
    have hprod_ge : W ^ 2 - x ^ 2 ≤ U * V := by
      have hprod : (U*V)^2 = ((x - d)^2 + y^2) * ((x + d)^2 + y^2) := by
        rw [← hU2, ← hV2]; ring
      have hsqprod : (W^2 - x^2)^2 ≤ (U*V)^2 := by
        rw [hprod, hW2]
        have : ((x-d)^2+y^2)*((x+d)^2+y^2) - ((d^2+y^2)-x^2)^2 = 4*x^2*y^2 := by ring
        nlinarith [sq_nonneg (2*x*y)]
      have hUVnonneg : 0 ≤ U*V := mul_nonneg hU hV
      exact le_of_sq_le_sq hsqprod hUVnonneg
    have hsqtarget : (2*W)^2 ≤ (U+V)^2 := by nlinarith [hU2, hV2, hW2, hprod_ge]
    exact le_of_sq_le_sq hsqtarget (by linarith)

lemma complex_norm_eq_sqrt (z : ℂ) :
    ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [← Real.sqrt_sq (norm_nonneg z), hsq]

lemma norm_sub_endpoints_lower (a d : ℝ) (z : ℂ) :
    2 * Real.sqrt (d ^ 2 + (z.im) ^ 2)
      ≤ ‖z - ((a - d : ℝ) : ℂ)‖ + ‖z - ((a + d : ℝ) : ℂ)‖ := by
  have h1 : ‖z - ((a - d : ℝ) : ℂ)‖
      = Real.sqrt (((z.re - a) + d) ^ 2 + (z.im) ^ 2) := by
    rw [complex_norm_eq_sqrt]
    congr 1
    simp [Complex.sub_re, Complex.sub_im]
    ring
  have h2 : ‖z - ((a + d : ℝ) : ℂ)‖
      = Real.sqrt (((z.re - a) - d) ^ 2 + (z.im) ^ 2) := by
    rw [complex_norm_eq_sqrt]
    congr 1
    simp [Complex.sub_re, Complex.sub_im]
    ring
  rw [h1, h2]
  have h := real_sqrt_endpoints_lower (z.re - a) (z.im) d
  linarith [h]

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma norm_c_mul_real_sub_sq (c : ℂ) (hc : ‖c‖ = 1) (X Y : ℝ) :
    ‖c * (X : ℂ) - (Y : ℂ)‖ ^ 2 = X ^ 2 + Y ^ 2 - 2 * X * Y * c.re := by
  have hcns : Complex.normSq c = 1 := by
    rw [Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hreim : c.re ^ 2 + c.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using hcns
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, sq]
  nlinarith [hreim]

lemma D_norm_sq_formula (a eps : ℝ) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ)‖ ^ 2
      = a ^ 2 * (4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2) := by
  have hbase := norm_c_mul_real_sub_sq c hc (a*(1+eps)) (a*(1-eps))
  have hc1 : ‖c - 1‖ ^ 2 = 2 - 2 * c.re := by
    have h := norm_c_mul_real_sub_sq c hc 1 0
    -- easier direct
    have hcsq : ‖c - 1‖^2 = Complex.normSq (c - 1) := (Complex.normSq_eq_norm_sq (c-1)).symm
    rw [hcsq]
    have hcns : Complex.normSq c = 1 := by
      rw [Complex.normSq_eq_norm_sq, hc]; norm_num
    have hreim : c.re ^ 2 + c.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using hcns
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq]
    nlinarith [hreim]
  rw [hbase, hc1]
  ring

lemma D1_norm_sq_formula (a eps : ℝ) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ)‖ ^ 2
      = a ^ 2 * (4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2) := by
  have hbase := norm_c_mul_real_sub_sq c hc (a*(1-eps)) (a*(1+eps))
  have hc1 : ‖c - 1‖ ^ 2 = 2 - 2 * c.re := by
    have hcsq : ‖c - 1‖^2 = Complex.normSq (c - 1) := (Complex.normSq_eq_norm_sq (c-1)).symm
    rw [hcsq]
    have hcns : Complex.normSq c = 1 := by
      rw [Complex.normSq_eq_norm_sq, hc]; norm_num
    have hreim : c.re ^ 2 + c.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using hcns
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq]
    nlinarith [hreim]
  rw [hbase, hc1]
  ring

lemma sqrt_split_lower {d t0 t1 : ℝ} (hd : 0 ≤ d) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) :
    d + Real.sqrt (d ^ 2 + t0 + t1)
      ≤ Real.sqrt (d ^ 2 + t0) + Real.sqrt (d ^ 2 + t1) := by
  let U := Real.sqrt (d ^ 2 + t0)
  let V := Real.sqrt (d ^ 2 + t1)
  let W := Real.sqrt (d ^ 2 + t0 + t1)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hU2 : U ^ 2 = d ^ 2 + t0 := Real.sq_sqrt (by positivity)
  have hV2 : V ^ 2 = d ^ 2 + t1 := Real.sq_sqrt (by positivity)
  have hW2 : W ^ 2 = d ^ 2 + t0 + t1 := Real.sq_sqrt (by positivity)
  have hprod : (d * W) ^ 2 ≤ (U * V) ^ 2 := by
    rw [mul_pow, mul_pow, hW2, hU2, hV2]
    nlinarith [mul_nonneg ht0 ht1]
  have hUV : 0 ≤ U * V := mul_nonneg hU hV
  have hdW : d * W ≤ U * V := le_of_sq_le_sq hprod hUV
  have hsqtarget : (d + W) ^ 2 ≤ (U + V) ^ 2 := by
    nlinarith [hU2, hV2, hW2, hdW]
  have hres : d + W ≤ U + V := le_of_sq_le_sq hsqtarget (by linarith)
  simpa [U, V, W] using hres

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma xm_zero_outside {n : ℕ} (hn : 3 ≤ n) (q : ℝ≥0∞) (eps : ℝ) {k : Fin n}
    (h0 : k ≠ i0 hn) (h1 : k ≠ i1 hn) (h2 : k ≠ i2 hn) :
    xm n hn q eps k = 0 := by
  rw [xm]
  exact vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2

lemma xp_zero_outside {n : ℕ} (hn : 3 ≤ n) (q : ℝ≥0∞) (eps : ℝ) {k : Fin n}
    (h0 : k ≠ i0 hn) (h1 : k ≠ i1 hn) (h2 : k ≠ i2 hn) :
    xp n hn q eps k = 0 := by
  rw [xp]
  exact vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2

lemma vec3_two_coord_norm_lower {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) {eps : ℝ} {z : Coordinates n} {c : ℂ} (hc : ‖c‖ = 1)
    (hspan : z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n)))
    (heps0 : 0 < eps) (hepsle : eps ≤ 1/4) (hApos : 0 < hA q.toReal eps)
    (hItwo : (hCq q.toReal + hA q.toReal eps) / 2 ≤ ‖z (i2 hn)‖)
    (hAcq : hA q.toReal eps < hCq q.toReal)
    (hqpos : 0 < q.toReal)
    (hδ2d : hCq q.toReal - hA q.toReal eps ≤ 2 * (hA q.toReal eps * eps))
    (hp_lt : p.toReal < 2) (hp_gt : 1 < p.toReal) :
    2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
      + (1 / p.toReal) * (2 : ℝ) ^ (1 / p.toReal - 1)
        * ((hCq q.toReal - hA q.toReal eps) ^ p.toReal)
        / ((2 * (2 * (hA q.toReal eps * eps)) ^ p.toReal)
            ^ (1 - 1 / p.toReal))
      ≤ ‖WithLp.toLp p (z - xm n hn q eps)‖
        + ‖WithLp.toLp p (c • xp n hn q eps - z)‖ := by
  let a := hA q.toReal eps
  let u : Coordinates n := z - xm n hn q eps
  let w : Coordinates n := c • xp n hn q eps - z
  let d := a * eps
  let delta := hCq q.toReal - a
  have ha0 : 0 < a := hApos
  have hd0 : 0 < d := mul_pos ha0 heps0
  have he := abs_le.mp (show |eps| ≤ 1/4 from by rw [abs_of_pos heps0]; exact hepsle)
  have hu3 : ∀ k, k ≠ i0 hn → k ≠ i1 hn → k ≠ i2 hn → u k = 0 := by
    intro k h0 h1 h2
    have hz0 := mem_span_xm_xp_zero_outside hn q eps hspan h0 h1 h2
    have hxm0 := xm_zero_outside hn q eps h0 h1 h2
    simp [u, hz0, hxm0]
  have hw3 : ∀ k, k ≠ i0 hn → k ≠ i1 hn → k ≠ i2 hn → w k = 0 := by
    intro k h0 h1 h2
    have hz0 := mem_span_xm_xp_zero_outside hn q eps hspan h0 h1 h2
    have hxp0 := xp_zero_outside hn q eps h0 h1 h2
    simp [w, hz0, hxp0]
  have hAB_i0 : 2 * d ≤ ‖u (i0 hn)‖ + ‖w (i0 hn)‖ := by
    have hsum : u (i0 hn) + w (i0 hn)
        = c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ) := by
      simp [u, w, xm, xp, vec3_i0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
    have htri := norm_add_le (u (i0 hn)) (w (i0 hn))
    rw [hsum] at htri
    have hD2 := D_norm_sq_formula a eps c hc
    have hge : (2 * d) ^ 2 ≤ ‖c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ)‖ ^ 2 := by
      rw [hD2]
      have hc1pos : 0 ≤ ‖c - 1‖ ^ 2 := sq_nonneg _
      have hfac : 0 ≤ 1 - eps ^ 2 := by nlinarith
      have hd2 : (2 * d) ^ 2 = a ^ 2 * (4 * eps ^ 2) := by
        simp only [d]; ring
      rw [hd2]
      have hmain : 4 * eps ^ 2 ≤ 4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2 := by
        nlinarith [mul_nonneg hfac hc1pos]
      exact mul_le_mul_of_nonneg_left hmain (sq_nonneg a)
    have hnorm_ge : 2 * d ≤ ‖c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ)‖ :=
      le_of_sq_le_sq hge (norm_nonneg _)
    linarith
  have hAB_i1 : 2 * d ≤ ‖u (i1 hn)‖ + ‖w (i1 hn)‖ := by
    have hsum : u (i1 hn) + w (i1 hn)
        = c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ) := by
      simp [u, w, xm, xp, vec3_i1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
    have htri := norm_add_le (u (i1 hn)) (w (i1 hn))
    rw [hsum] at htri
    have hD2 := D1_norm_sq_formula a eps c hc
    have hge : (2 * d) ^ 2 ≤ ‖c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ)‖ ^ 2 := by
      rw [hD2]
      have hc1pos : 0 ≤ ‖c - 1‖ ^ 2 := sq_nonneg _
      have hfac : 0 ≤ 1 - eps ^ 2 := by nlinarith
      have hd2 : (2 * d) ^ 2 = a ^ 2 * (4 * eps ^ 2) := by
        simp only [d]; ring
      rw [hd2]
      have hmain : 4 * eps ^ 2 ≤ 4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2 := by
        nlinarith [mul_nonneg hfac hc1pos]
      exact mul_le_mul_of_nonneg_left hmain (sq_nonneg a)
    have hnorm_ge : 2 * d ≤ ‖c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ)‖ :=
      le_of_sq_le_sq hge (norm_nonneg _)
    linarith
  have hC_i2 : delta ≤ ‖u (i2 hn)‖ + ‖w (i2 hn)‖ := by
    set r := ‖z (i2 hn)‖
    have ha_norm : ‖((a : ℝ) : ℂ)‖ = a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0.le]
    have hca : ‖c * ((a : ℝ) : ℂ)‖ = a := by
      rw [norm_mul, hc, one_mul, ha_norm]
    have h1 : |r - a| ≤ ‖u (i2 hn)‖ := by
      have hu2 : u (i2 hn) = z (i2 hn) - ((a : ℝ) : ℂ) := by
        simp [u, xm, vec3_i2, a]
      rw [hu2]
      have h := abs_norm_sub_norm_le (z (i2 hn)) ((a : ℝ) : ℂ)
      rw [ha_norm] at h
      exact h
    have h2 : |r - a| ≤ ‖w (i2 hn)‖ := by
      have hw2 : w (i2 hn) = c * ((a : ℝ) : ℂ) - z (i2 hn) := by
        simp [w, xp, vec3_i2, a]
      rw [hw2]
      have h := abs_norm_sub_norm_le (c * ((a : ℝ) : ℂ)) (z (i2 hn))
      rw [hca] at h
      have hsym : |a - r| = |r - a| := abs_sub_comm a r
      rw [hsym] at h
      exact h
    have hra : delta / 2 ≤ r - a := by
      have := hItwo
      have hδ : delta = hCq q.toReal - a := rfl
      linarith
    have hra_nonneg : 0 ≤ r - a := by linarith
    have habs : |r - a| = r - a := abs_of_nonneg hra_nonneg
    rw [habs] at h1 h2
    linarith
  have hnorm_lower := minkowski_coord_lower hn p hp0 u w hu3 hw3
    (2*d) (2*d) delta (by positivity) (by positivity) (by linarith)
    hAB_i0 hAB_i1 hC_i2
  have hr1 : 1 < p.toReal := hp_gt
  have hr2 : p.toReal < 2 := hp_lt
  have hrpos : 0 < p.toReal := by linarith
  have hdelta_pos : 0 < delta := by
    have : 0 < hCq q.toReal - a := by linarith
    simpa [delta] using this
  have hA0pos : 0 < 2 * (2 * d) ^ p.toReal := by positivity
  have hB0nonneg : 0 ≤ delta ^ p.toReal := Real.rpow_nonneg hdelta_pos.le _
  have hBle : delta ^ p.toReal ≤ 2 * (2 * d) ^ p.toReal := by
    have hpow_le : delta ^ p.toReal ≤ (2 * d) ^ p.toReal :=
      Real.rpow_le_rpow hdelta_pos.le hδ2d hrpos.le
    have hnonneg : 0 ≤ (2*d) ^ p.toReal := Real.rpow_nonneg (by positivity) _
    linarith
  have hconcave := rpow_add_lower_concave hr1 hr2 hA0pos hB0nonneg hBle
  have hA0root : (2 * (2 * d) ^ p.toReal) ^ (1 / p.toReal)
      = 2 ^ (1 + 1 / p.toReal) * d := by
    rw [Real.mul_rpow (by norm_num) (by positivity : 0 ≤ (2*d) ^ p.toReal)]
    have hpow2 : ((2 * d) ^ p.toReal) ^ (1 / p.toReal) = 2 * d := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * d)]
      have hmul : p.toReal * (1 / p.toReal) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    rw [hpow2]
    have htwo : (2 : ℝ) ^ (1 + 1 / p.toReal) = 2 ^ (1 / p.toReal) * 2 := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, mul_comm]
    rw [htwo]
    ring
  rw [hA0root] at hconcave
  have hsum_eq : 2 * (2 * d) ^ p.toReal + delta ^ p.toReal
      = (2 * d) ^ p.toReal + (2 * d) ^ p.toReal + delta ^ p.toReal := by ring
  rw [hsum_eq] at hconcave
  have hlow_sum : 2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
      + (1 / p.toReal) * (2 : ℝ) ^ (1 / p.toReal - 1)
        * ((hCq q.toReal - hA q.toReal eps) ^ p.toReal)
        / ((2 * (2 * (hA q.toReal eps * eps)) ^ p.toReal)
            ^ (1 - 1 / p.toReal))
      ≤ ((2 * d) ^ p.toReal + (2 * d) ^ p.toReal + delta ^ p.toReal) ^ (1 / p.toReal) := by
    simpa [a, d, delta] using hconcave
  have hcomp := le_trans hlow_sum hnorm_lower
  simpa [u, w, a, d, delta] using hcomp

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma hR_gap_of_one_le_abs {q : ℝ} (hq : 1 < q) :
    ∃ g > 0, ∀ σ : ℝ, 1 ≤ |σ| → hR q σ ≤ hCq q - g := by
  have hqpos : 0 < q := by linarith
  let D1 : ℝ := 2 * (2 : ℝ) ^ (q / 2) + 1
  have hD1gt3 : 3 < D1 := by
    have h2 : 1 < (2 : ℝ) ^ (q / 2) := by
      have h := Real.rpow_lt_rpow (show (0:ℝ) ≤ 1 by norm_num)
        (show (1:ℝ) < 2 by norm_num) (show 0 < q / 2 by positivity)
      simpa using h
    unfold D1; linarith
  have hD1pos : 0 < D1 := by linarith
  let g : ℝ := hCq q - D1 ^ (-1 / q)
  have hgpos : 0 < g := by
    have hpowlt : D1 ^ (-1 / q) < hCq q := by
      have hα : 0 < 1 / q := by positivity
      have hpos : 0 < (1 / q) := hα
      have hlt : (3 : ℝ) ^ (1 / q) < D1 ^ (1 / q) :=
        Real.rpow_lt_rpow (by norm_num) hD1gt3 hα
      have h3pos : 0 < (3 : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos (by norm_num) _
      have hD1powpos : 0 < D1 ^ (1 / q) := Real.rpow_pos_of_pos hD1pos _
      have hinv : (D1 ^ (1 / q))⁻¹ < ((3 : ℝ) ^ (1 / q))⁻¹ :=
        inv_lt_inv₀ hD1powpos h3pos |>.mpr hlt
      have hc1 : D1 ^ (-1 / q) = (D1 ^ (1 / q))⁻¹ := by
        rw [show -1 / q = -(1 / q) by ring, Real.rpow_neg hD1pos.le]
      have hc2 : hCq q = ((3 : ℝ) ^ (1 / q))⁻¹ := by
        unfold hCq
        rw [show -1 / q = -(1 / q) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
      rw [hc1, hc2]
      exact hinv
    linarith
  refine ⟨g, hgpos, ?_⟩
  intro σ hσ
  have hσ2 : 1 ≤ σ ^ 2 := by
    have := sq_abs σ
    nlinarith [abs_nonneg σ]
  have hbase : (2 : ℝ) ≤ 1 + σ ^ 2 := by linarith
  have hden_ge : D1 ≤ hRden q σ := by
    unfold hRden D1
    have hp := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) hbase (show 0 ≤ q/2 by positivity)
    linarith
  have hleD1 : hR q σ ≤ D1 ^ (-1 / q) := by
    rw [hR_eq]
    have h1 : hRden q σ ^ (-1 / q) ≤ D1 ^ (-1 / q) := by
      have hα : 0 ≤ 1 / q := by positivity
      have hrew1 : hRden q σ ^ (-1 / q) = (hRden q σ ^ (1 / q))⁻¹ := by
        rw [show -1/q=-(1/q) by ring, Real.rpow_neg (hRden_pos hqpos).le]
      have hrew2 : D1 ^ (-1 / q) = (D1 ^ (1 / q))⁻¹ := by
        rw [show -1/q=-(1/q) by ring, Real.rpow_neg hD1pos.le]
      rw [hrew1, hrew2]
      apply inv_anti₀ (Real.rpow_pos_of_pos hD1pos _)
      exact Real.rpow_le_rpow hD1pos.le hden_ge hα
    exact h1
  have hgdef : hCq q - g = D1 ^ (-1 / q) := by
    dsimp [g]; ring
  rw [hgdef]
  exact hleD1

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma sqrt_one_add_ge_quarter {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + t / 4 ≤ Real.sqrt (1 + t) := by
  have lhs_nonneg : 0 ≤ 1 + t / 4 := by linarith
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by linarith : 0 ≤ 1 + t)]
  nlinarith

lemma im_param_sq_sum_lower (z2 : ℂ) (σ : ℝ) :
    2 * ‖z2‖ ^ 2 * min (σ ^ 2) 1
      ≤ (z2 * (1 + (σ : ℂ) * Complex.I)).im ^ 2
        + (z2 * (1 - (σ : ℂ) * Complex.I)).im ^ 2 := by
  have hexp1 : (z2 * (1 + (σ : ℂ) * Complex.I)).im
      = z2.im + σ * z2.re := by
    simp [Complex.mul_im, Complex.mul_re]; ring
  have hexp2 : (z2 * (1 - (σ : ℂ) * Complex.I)).im
      = z2.im - σ * z2.re := by
    simp [Complex.mul_im, Complex.mul_re]; ring
  rw [hexp1, hexp2]
  have hr2 : ‖z2‖ ^ 2 = z2.re ^ 2 + z2.im ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) (complex_norm_eq_sqrt z2)
    rw [Real.sq_sqrt (by positivity)] at h
    exact h
  rw [hr2]
  have hmain : (z2.im + σ * z2.re) ^ 2 + (z2.im - σ * z2.re) ^ 2
      = 2 * (z2.im ^ 2 + σ ^ 2 * z2.re ^ 2) := by ring
  rw [hmain]
  by_cases hσ : σ ^ 2 ≤ 1
  · have hmin : min (σ ^ 2) 1 = σ ^ 2 := min_eq_left hσ
    rw [hmin]
    have hdiff : 2 * (z2.re ^ 2 + z2.im ^ 2) * σ ^ 2
        = 2 * (z2.im ^ 2 + σ ^ 2 * z2.re ^ 2) - 2 * z2.im ^ 2 * (1 - σ ^ 2) := by ring
    nlinarith [sq_nonneg z2.im, sq_nonneg z2.re, sq_nonneg (1 - σ^2),
      mul_nonneg (sq_nonneg (1 - σ^2)) (sq_nonneg z2.im)]
  · have hmin : min (σ ^ 2) 1 = 1 := min_eq_right (le_of_not_ge hσ)
    rw [hmin]
    have hdiff : 2 * (z2.re ^ 2 + z2.im ^ 2)
        ≤ 2 * (z2.im ^ 2 + σ ^ 2 * z2.re ^ 2) := by
      nlinarith [sq_nonneg z2.re, sq_nonneg z2.im, sq_nonneg (σ ^ 2 - 1)]
    linarith

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

set_option maxHeartbeats 2000000 in
lemma span_lower_subcaseA {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (hp1 : 1 < p.toReal)
    (hq1 : 1 < q.toReal) (hq2 : q.toReal ≠ 2) :
    ∃ C > 0, ∃ δ > 0, ∀ (eps : ℝ) (z : Coordinates n) (c : ℂ),
      0 < eps → eps ≤ δ → ‖c‖ = 1 →
      z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n)) →
      ‖WithLp.toLp q z‖ = 1 →
      ‖z (i0 hn)‖ = ‖z (i1 hn)‖ →
      ‖z (i2 hn)‖ < (hCq q.toReal + hA q.toReal eps) / 2 →
      2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * (hA q.toReal eps * eps)
        ≤ ‖WithLp.toLp p (z - xm n hn q eps)‖
          + ‖WithLp.toLp p (c • xp n hn q eps - z)‖ := by
  obtain ⟨δA, hδA, cδ1, hcδ1, cδ2, hcδ2, hAb⟩ := hCq_sub_hA_bounds hq1 hq2
  obtain ⟨cR1, hcR1, cR2, hcR2, hRb⟩ := hR_bounds_le_one hq1
  have hrpos : 0 < p.toReal := hp0
  let cmin : ℝ := min 1 (cδ1 / (2 * cR2))
  have hcmin_pos : 0 < cmin := by
    apply lt_min (by norm_num)
    positivity
  have hcmin_le1 : cmin ≤ 1 := min_le_left _ _
  have hcmin_le_ratio : cmin ≤ cδ1 / (2 * cR2) := min_le_right _ _
  let η : ℝ := Real.sqrt (1 + cmin / 2) - 1
  have hη_pos : 0 < η := by
    have hlt : (1 : ℝ) < Real.sqrt (1 + cmin / 2) := by
      have hsq : (1:ℝ) < 1 + cmin / 2 := by linarith
      have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hsq
      simpa using h
    unfold η; linarith
  let κ : ℝ := η / 4
  have hκ_pos : 0 < κ := by unfold κ; linarith
  let f : ℝ := (2 : ℝ) ^ (1 / p.toReal - 1)
  have hf_pos : 0 < f := by unfold f; positivity
  let Cbr : ℝ := (2 * (2 : ℝ) ^ p.toReal + 1) ^ (1 / p.toReal) - 2 ^ (1 + 1 / p.toReal)
  have hCbr_pos : 0 < Cbr := by
    have hroot_two : ((2:ℝ) * (2:ℝ) ^ p.toReal) ^ (1 / p.toReal)
        = (2:ℝ) ^ (1 + 1 / p.toReal) := by
      have h2 : (2:ℝ) * (2:ℝ) ^ p.toReal = (2:ℝ) ^ (p.toReal + 1) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, mul_comm]
      rw [h2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      field_simp
    have hlt := Real.rpow_lt_rpow (by positivity : (0:ℝ) ≤ 2 * (2:ℝ) ^ p.toReal)
      (by linarith : 2 * (2:ℝ) ^ p.toReal < 2 * (2:ℝ) ^ p.toReal + 1)
      (show 0 < 1 / p.toReal by positivity)
    rw [hroot_two] at hlt
    unfold Cbr; linarith
  let Cfar : ℝ := 15 * κ ^ 2 / 64
  have hCfar_pos : 0 < Cfar := by unfold Cfar; positivity
  let CA : ℝ := min Cbr (min (f * (3 * η / 2)) (f * Cfar))
  have hCA_pos : 0 < CA := by
    apply lt_min hCbr_pos
    apply lt_min <;> positivity
  have hCA_le_Cbr : CA ≤ Cbr := min_le_left _ _
  have hCA_le_near : CA ≤ f * (3 * η / 2) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hCA_le_far : CA ≤ f * Cfar := le_trans (min_le_right _ _) (min_le_right _ _)
  let δ0 : ℝ := min (1/4) δA
  have hδ0_pos : 0 < δ0 := lt_min (by norm_num) hδA
  refine ⟨CA, hCA_pos, δ0, hδ0_pos, ?_⟩
  intro eps z c heps0 hepsδ hc hspan hunit heqnorm hcaseA
  have hepsδA : eps ≤ δA := le_trans hepsδ (min_le_right _ _)
  have hepsle : eps ≤ 1/4 := le_trans hepsδ (min_le_left _ _)
  have hAb_eps := hAb eps heps0 hepsδA
  obtain ⟨hδlower, hδupper, hAcq, hApos⟩ := hAb_eps
  let a := hA q.toReal eps
  let d := a * eps
  let δ := hCq q.toReal - a
  have ha0 : 0 < a := hApos
  have hd0 : 0 < d := mul_pos ha0 heps0
  have hδpos : 0 < δ := by linarith [hAcq]
  have hδlow : cδ1 * eps ^ 2 ≤ δ := by simpa [δ, a] using hδlower
  have hδhigh : δ ≤ cδ2 * eps ^ 2 := by simpa [δ, a] using hδupper
  have hu3 : ∀ k, k ≠ i0 hn → k ≠ i1 hn → k ≠ i2 hn → (z - xm n hn q eps) k = 0 := by
    intro k h0 h1 h2
    have hz0 := mem_span_xm_xp_zero_outside hn q eps hspan h0 h1 h2
    have hxm0 := xm_zero_outside hn q eps h0 h1 h2
    simp [hz0, hxm0]
  have hw3 : ∀ k, k ≠ i0 hn → k ≠ i1 hn → k ≠ i2 hn → (c • xp n hn q eps - z) k = 0 := by
    intro k h0 h1 h2
    have hz0 := mem_span_xm_xp_zero_outside hn q eps hspan h0 h1 h2
    have hxp0 := xp_zero_outside hn q eps h0 h1 h2
    simp [hz0, hxp0]
  let u : Coordinates n := z - xm n hn q eps
  let w : Coordinates n := c • xp n hn q eps - z
  have hAB0 : 2 * d ≤ ‖u (i0 hn)‖ + ‖w (i0 hn)‖ := by
    have hsum : u (i0 hn) + w (i0 hn)
        = c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ) := by
      simp [u, w, xm, xp, vec3_i0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
    have htri := norm_add_le (u (i0 hn)) (w (i0 hn))
    rw [hsum] at htri
    have hD2 := D_norm_sq_formula a eps c hc
    have hge : (2 * d) ^ 2 ≤ ‖c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ)‖ ^ 2 := by
      rw [hD2]
      have hc1pos : 0 ≤ ‖c - 1‖ ^ 2 := sq_nonneg _
      have hfac : 0 ≤ 1 - eps ^ 2 := by
        have heps2 : eps ^ 2 ≤ 1 / 16 := by nlinarith only [heps0, hepsle]
        linarith only [heps2]
      have hd2 : (2 * d) ^ 2 = a ^ 2 * (4 * eps ^ 2) := by simp only [d]; ring
      rw [hd2]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hfac hc1pos]) (sq_nonneg a)
    have hnorm_ge := le_of_sq_le_sq hge (norm_nonneg _)
    linarith only [htri, hnorm_ge]
  have hAB1 : 2 * d ≤ ‖u (i1 hn)‖ + ‖w (i1 hn)‖ := by
    have hsum : u (i1 hn) + w (i1 hn)
        = c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ) := by
      simp [u, w, xm, xp, vec3_i1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
    have htri := norm_add_le (u (i1 hn)) (w (i1 hn))
    rw [hsum] at htri
    have hD2 := D1_norm_sq_formula a eps c hc
    have hge : (2 * d) ^ 2 ≤ ‖c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ)‖ ^ 2 := by
      rw [hD2]
      have hc1pos : 0 ≤ ‖c - 1‖ ^ 2 := sq_nonneg _
      have hfac : 0 ≤ 1 - eps ^ 2 := by
        have heps2 : eps ^ 2 ≤ 1 / 16 := by nlinarith only [heps0, hepsle]
        linarith only [heps2]
      have hd2 : (2 * d) ^ 2 = a ^ 2 * (4 * eps ^ 2) := by simp only [d]; ring
      rw [hd2]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hfac hc1pos]) (sq_nonneg a)
    have hnorm_ge := le_of_sq_le_sq hge (norm_nonneg _)
    linarith only [htri, hnorm_ge]
  have hCabs : 2 * |‖z (i2 hn)‖ - a| ≤ ‖u (i2 hn)‖ + ‖w (i2 hn)‖ := by
    set rad := ‖z (i2 hn)‖
    have ha_norm : ‖((a : ℝ) : ℂ)‖ = a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0.le]
    have hca : ‖c * ((a : ℝ) : ℂ)‖ = a := by rw [norm_mul, hc, one_mul, ha_norm]
    have h1 : |rad - a| ≤ ‖u (i2 hn)‖ := by
      have hu2 : u (i2 hn) = z (i2 hn) - ((a : ℝ) : ℂ) := by
        simp [u, xm, vec3_i2, a]
      rw [hu2]
      have h := abs_norm_sub_norm_le (z (i2 hn)) ((a : ℝ) : ℂ)
      rw [ha_norm] at h
      exact h
    have h2 : |rad - a| ≤ ‖w (i2 hn)‖ := by
      have hw2 : w (i2 hn) = c * ((a : ℝ) : ℂ) - z (i2 hn) := by
        simp [w, xp, vec3_i2, a]
      rw [hw2]
      have h := abs_norm_sub_norm_le (c * ((a : ℝ) : ℂ)) (z (i2 hn))
      rw [hca] at h
      rw [abs_sub_comm a rad] at h
      exact h
    linarith
  -- Split C>=d vs C<d
  by_cases hCge : d ≤ ‖u (i2 hn)‖ + ‖w (i2 hn)‖
  · have hnorm_lower := minkowski_coord_lower hn p hp0 u w hu3 hw3
      (2*d) (2*d) d (by positivity) (by positivity) hd0.le hAB0 hAB1 hCge
    have htarget : 2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
        + CA * (hA q.toReal eps * eps) ≤
        ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
      have hfactor : ((2*d) ^ p.toReal + (2*d) ^ p.toReal + d ^ p.toReal) ^ (1 / p.toReal)
          = d * (2 * (2:ℝ) ^ p.toReal + 1) ^ (1 / p.toReal) := by
        have hsum : (2*d) ^ p.toReal + (2*d) ^ p.toReal + d ^ p.toReal
            = d ^ p.toReal * (2 * (2:ℝ) ^ p.toReal + 1) := by
          have hmul : (2*d) ^ p.toReal = (2:ℝ) ^ p.toReal * d ^ p.toReal := by
            rw [Real.mul_rpow (by norm_num) hd0.le]
          rw [hmul]; ring
        rw [hsum, Real.mul_rpow (Real.rpow_nonneg hd0.le _) (by positivity)]
        have hdr : (d ^ p.toReal) ^ (1 / p.toReal) = d := by
          rw [← Real.rpow_mul hd0.le]
          have hm : p.toReal * (1 / p.toReal) = 1 := by field_simp
          rw [hm, Real.rpow_one]
        rw [hdr]
      have hd_nonneg : 0 ≤ d := hd0.le
      have hbase_eq : 2 ^ (1 + 1 / p.toReal) * d
          = d * 2 ^ (1 + 1 / p.toReal) := by ring
      have hmulineq : d * (2 ^ (1 + 1 / p.toReal) + CA)
          ≤ d * (2 * (2:ℝ) ^ p.toReal + 1) ^ (1 / p.toReal) := by
        apply mul_le_mul_of_nonneg_left _ hd_nonneg
        have hCAle' : CA ≤ (2 * (2:ℝ) ^ p.toReal + 1) ^ (1 / p.toReal) - 2 ^ (1 + 1 / p.toReal) := hCA_le_Cbr
        linarith
      have hrewrite : 2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
          + CA * (hA q.toReal eps * eps)
          = d * (2 ^ (1 + 1 / p.toReal) + CA) := by simp only [d, a]; ring
      have hlow : d * (2 ^ (1 + 1 / p.toReal) + CA)
          ≤ ((2 * d) ^ p.toReal + (2 * d) ^ p.toReal + d ^ p.toReal) ^ (1 / p.toReal) := by
        rw [hfactor]
        exact hmulineq
      have hcomp := le_trans hlow hnorm_lower
      have htarget2 : 2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
          + CA * (hA q.toReal eps * eps) ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
        rw [hrewrite]
        exact hcomp
      simpa [u, w] using htarget2
    exact htarget
  · -- C < d
    have hClt : ‖u (i2 hn)‖ + ‖w (i2 hn)‖ < d := lt_of_not_ge hCge
    have hrad_close : |‖z (i2 hn)‖ - a| < d / 2 := by linarith only [hCabs, hClt]
    have hrad_gt : a / 2 < ‖z (i2 hn)‖ := by
      have h := abs_lt.mp hrad_close
      have hdlt : d / 2 < a / 2 := by
        have : d = a * eps := rfl
        nlinarith only [hepsle, ha0, hd0, ha0]
      linarith only [h.1, hdlt, ha0]
    have hrad_pos : 0 < ‖z (i2 hn)‖ := by linarith only [hrad_gt, ha0]
    have hz2ne : z (i2 hn) ≠ 0 := norm_pos_iff.mp hrad_pos
    obtain ⟨σ, hz0eq, hz1eq, hrad_eq⟩ :=
      span_param_norm hn q eps hspan hunit heqnorm hz2ne hq1
    have hcqr_gt : δ / 2 < hCq q.toReal - ‖z (i2 hn)‖ := by
      have hca := hcaseA
      have hδeq : δ = hCq q.toReal - a := rfl
      linarith only [hca, hδeq]
    have hmin_lower : cmin * eps ^ 2 ≤ min (σ ^ 2) 1 := by
      by_cases hσle : |σ| ≤ 1
      · have hrb := hRb σ hσle
        have hcr_le : hCq q.toReal - ‖z (i2 hn)‖ ≤ cR2 * σ ^ 2 := by
          rw [hrad_eq]; exact hrb.2.1
        have htwo : δ < 2 * (cR2 * σ ^ 2) := by linarith only [hδlow, hcqr_gt, hcr_le]
        have hdiv : cδ1 * eps ^ 2 / (2 * cR2) ≤ σ ^ 2 := by
          have hposden : 0 < 2 * cR2 := by positivity
          rw [div_le_iff₀ hposden]
          linarith only [htwo, hδlow, hposden]
        have hratio : cmin * eps ^ 2 ≤ (cδ1 * eps ^ 2) / (2 * cR2) := by
          have h1 : cmin ≤ cδ1 / (2 * cR2) := hcmin_le_ratio
          calc cmin * eps ^ 2 ≤ (cδ1 / (2 * cR2)) * eps ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg eps)
            _ = (cδ1 * eps ^ 2) / (2 * cR2) := by ring
        have hσ2le : σ ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith only [abs_nonneg σ, hσle]
        have hmin : min (σ ^ 2) 1 = σ ^ 2 := min_eq_left hσ2le
        rw [hmin]
        exact le_trans hratio hdiv
      · have hσge : 1 ≤ |σ| := le_of_not_ge hσle
        have hσ2 : 1 ≤ σ ^ 2 := by
          rw [← sq_abs]
          nlinarith only [abs_nonneg σ, hσge]
        have hmin : min (σ ^ 2) 1 = 1 := min_eq_right hσ2
        rw [hmin]
        have heps2le : eps ^ 2 ≤ 1 := by nlinarith only [heps0, hepsle]
        have : cmin * eps ^ 2 ≤ 1 * 1 := by
          have := mul_le_mul hcmin_le1 heps2le (sq_nonneg eps) (by norm_num : (0:ℝ) ≤ 1)
          linarith
        simpa using this
    have hy_ge : 2 * ‖z (i2 hn)‖ ^ 2 * min (σ ^ 2) 1
        ≤ (z (i0 hn)).im ^ 2 + (z (i1 hn)).im ^ 2 := by
      have h := im_param_sq_sum_lower (z (i2 hn)) σ
      rw [← hz0eq, ← hz1eq] at h
      exact h
    have hy_K : (cmin / 2) * d ^ 2
        ≤ (z (i0 hn)).im ^ 2 + (z (i1 hn)).im ^ 2 := by
      have hrad_sq : (a / 2) ^ 2 ≤ ‖z (i2 hn)‖ ^ 2 := by nlinarith only [hrad_gt, hrad_pos, ha0]
      have hmin_nonneg : 0 ≤ cmin * eps ^ 2 := by positivity
      have h1 : 2 * (a/2)^2 * (cmin * eps^2) ≤ 2 * ‖z (i2 hn)‖^2 * min (σ^2) 1 := by
        apply mul_le_mul
        · nlinarith [hrad_sq]
        · exact hmin_lower
        · positivity
        · positivity
      have h2 : 2 * (a/2)^2 * (cmin * eps^2) = (cmin/2) * d^2 := by
        simp only [d]; ring
      linarith [hy_ge, h1, h2]
    -- real endpoint sum lower for c=1
    have hA0B0 : 4 * d + 2 * d * η
        ≤ ‖z (i0 hn) - ((a - d : ℝ) : ℂ)‖ + ‖z (i0 hn) - ((a + d : ℝ) : ℂ)‖
          + (‖z (i1 hn) - ((a + d : ℝ) : ℂ)‖ + ‖z (i1 hn) - ((a - d : ℝ) : ℂ)‖) := by
      have hb0 := norm_sub_endpoints_lower a d (z (i0 hn))
      have hb1 := norm_sub_endpoints_lower a d (z (i1 hn))
      have hsplit := sqrt_split_lower hd0.le (sq_nonneg (z (i0 hn)).im) (sq_nonneg (z (i1 hn)).im)
      have hWge : Real.sqrt (d ^ 2 + (z (i0 hn)).im ^ 2 + (z (i1 hn)).im ^ 2)
          ≥ d * (1 + η) := by
        have hinside : d ^ 2 + (z (i0 hn)).im ^ 2 + (z (i1 hn)).im ^ 2
            ≥ d ^ 2 * (1 + cmin / 2) := by
          have hk := hy_K
          nlinarith only [hk, sq_nonneg d]
        have hsq1 : Real.sqrt (d^2 * (1 + cmin/2)) = d * Real.sqrt (1 + cmin/2) := by
          rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd0.le]
        calc Real.sqrt (d ^ 2 + (z (i0 hn)).im ^ 2 + (z (i1 hn)).im ^ 2)
            ≥ Real.sqrt (d ^ 2 * (1 + cmin / 2)) := Real.sqrt_le_sqrt hinside
          _ = d * Real.sqrt (1 + cmin / 2) := hsq1
          _ = d * (1 + η) := by unfold η; ring
      have hsum_sqrt : 2 * d + 2 * Real.sqrt (d^2 + (z (i0 hn)).im^2 + (z (i1 hn)).im^2)
          ≤ (2 * Real.sqrt (d^2 + (z (i0 hn)).im^2))
            + (2 * Real.sqrt (d^2 + (z (i1 hn)).im^2)) := by linarith only [hsplit]
      have hA0B0' : 2 * d + 2 * (d * (1 + η))
          ≤ (‖z (i0 hn) - ((a - d : ℝ) : ℂ)‖ + ‖z (i0 hn) - ((a + d : ℝ) : ℂ)‖)
            + (‖z (i1 hn) - ((a + d : ℝ) : ℂ)‖ + ‖z (i1 hn) - ((a - d : ℝ) : ℂ)‖) := by
        linarith only [hb0, hb1, hWge, hsum_sqrt]
      linarith only [hA0B0']
      -- helper actual coordinate sums
    let A1 := ‖u (i0 hn)‖ + ‖w (i0 hn)‖
    let B1 := ‖u (i1 hn)‖ + ‖w (i1 hn)‖
    have hfinish : ∀ extra : ℝ, 0 ≤ extra → 4 * d + extra * d ≤ A1 + B1 →
        CA ≤ f * extra →
        2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
          + CA * (hA q.toReal eps * eps)
          ≤ ‖WithLp.toLp p (z - xm n hn q eps)‖
            + ‖WithLp.toLp p (c • xp n hn q eps - z)‖ := by
      intro extra hextra hAB hCA
      have hm := minkowski_coord_lower hn p hp0 u w hu3 hw3 A1 B1 0
        (by positivity) (by positivity) (by norm_num) le_rfl le_rfl (by positivity)
      have hzero : (0:ℝ) ^ p.toReal = 0 := Real.zero_rpow (ne_of_gt hp0)
      rw [hzero, add_zero] at hm
      have hmean := rpow_two_sum_lower_mean (r := p.toReal) (A := A1) (B := B1)
        (le_of_lt hp1) (by positivity) (by positivity)
      have hf_four : f * 4 = (2:ℝ) ^ (1 + 1 / p.toReal) := by
        unfold f
        have h4 : (4:ℝ) = (2:ℝ) ^ (2:ℝ) := by norm_num
        rw [h4, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring
      have hmean_f : f * (A1 + B1) ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
        calc f * (A1 + B1) ≤ (A1 ^ p.toReal + B1 ^ p.toReal) ^ (1 / p.toReal) := hmean
          _ ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := hm
      have hsum_ge : f * (4 * d + extra * d) ≤ f * (A1 + B1) :=
        mul_le_mul_of_nonneg_left hAB (le_of_lt hf_pos)
      have hCA_d : CA * d ≤ (f * extra) * d :=
        mul_le_mul_of_nonneg_right hCA hd0.le
      have htarget : 2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + CA * (hA q.toReal eps * eps)
          = f * (4 * d) + CA * d := by
        have hd : d = hA q.toReal eps * eps := rfl
        have hbas : (2:ℝ) ^ (1 + 1 / p.toReal) * d = f * (4 * d) := by
          rw [← hf_four]; ring
        rw [hd]
        rw [← hbas]
        first | done | ring
      calc 2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + CA * (hA q.toReal eps * eps)
          = f * (4 * d) + CA * d := htarget
        _ ≤ f * (4 * d) + (f * extra) * d := by linarith only [hCA_d]
        _ = f * (4 * d + extra * d) := by ring
        _ ≤ f * (A1 + B1) := hsum_ge
        _ ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := hmean_f
    -- endpoint norm sums lower for D0
    have hD0_le : ‖c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ)‖ ≤ A1 := by
      have hsum : u (i0 hn) + w (i0 hn)
          = c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ) := by
        simp [u, w, xm, xp, vec3_i0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
      have := norm_add_le (u (i0 hn)) (w (i0 hn))
      rwa [hsum] at this
    have hD1_le : ‖c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ)‖ ≤ B1 := by
      have hsum : u (i1 hn) + w (i1 hn)
          = c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ) := by
        simp [u, w, xm, xp, vec3_i1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
      have := norm_add_le (u (i1 hn)) (w (i1 hn))
      rwa [hsum] at this
    have heabs : |eps| ≤ 1/4 := by rw [abs_of_pos heps0]; exact hepsle
    have heb := abs_le.mp heabs
    have hxp0_norm : ‖xp n hn q eps (i0 hn)‖ = a * (1 + eps) := by
      rw [xp, vec3_i0, Complex.norm_real, Real.norm_eq_abs]
      have ha1 : 0 ≤ a * (1 + eps) := mul_nonneg ha0.le (by linarith only [heb.1])
      rw [abs_of_nonneg ha1]
    have hxp1_norm : ‖xp n hn q eps (i1 hn)‖ = a * (1 - eps) := by
      rw [xp, vec3_i1, Complex.norm_real, Real.norm_eq_abs]
      have ha1 : 0 ≤ a * (1 - eps) := mul_nonneg ha0.le (by linarith only [heb.2])
      rw [abs_of_nonneg ha1]
    by_cases hcnear : ‖c - 1‖ < κ * eps
    · -- near c=1
      have hshift0 : ‖z (i0 hn) - xp n hn q eps (i0 hn)‖
          ≤ ‖c * xp n hn q eps (i0 hn) - z (i0 hn)‖
            + ‖c - 1‖ * ‖xp n hn q eps (i0 hn)‖ := by
        have htri := norm_add_le (z (i0 hn) - c * xp n hn q eps (i0 hn))
          (c * xp n hn q eps (i0 hn) - xp n hn q eps (i0 hn))
        have heq : (z (i0 hn) - c * xp n hn q eps (i0 hn))
            + (c * xp n hn q eps (i0 hn) - xp n hn q eps (i0 hn))
            = z (i0 hn) - xp n hn q eps (i0 hn) := by ring
        rw [heq] at htri
        have hrev : ‖z (i0 hn) - c * xp n hn q eps (i0 hn)‖
            = ‖c * xp n hn q eps (i0 hn) - z (i0 hn)‖ := norm_sub_rev _ _
        have hdiff : c * xp n hn q eps (i0 hn) - xp n hn q eps (i0 hn)
            = (c - 1) * xp n hn q eps (i0 hn) := by ring
        rw [hrev, hdiff, norm_mul] at htri
        exact htri
      have hshift1 : ‖z (i1 hn) - xp n hn q eps (i1 hn)‖
          ≤ ‖c * xp n hn q eps (i1 hn) - z (i1 hn)‖
            + ‖c - 1‖ * ‖xp n hn q eps (i1 hn)‖ := by
        have htri := norm_add_le (z (i1 hn) - c * xp n hn q eps (i1 hn))
          (c * xp n hn q eps (i1 hn) - xp n hn q eps (i1 hn))
        have heq : (z (i1 hn) - c * xp n hn q eps (i1 hn))
            + (c * xp n hn q eps (i1 hn) - xp n hn q eps (i1 hn))
            = z (i1 hn) - xp n hn q eps (i1 hn) := by ring
        rw [heq] at htri
        have hrev : ‖z (i1 hn) - c * xp n hn q eps (i1 hn)‖
            = ‖c * xp n hn q eps (i1 hn) - z (i1 hn)‖ := norm_sub_rev _ _
        have hdiff : c * xp n hn q eps (i1 hn) - xp n hn q eps (i1 hn)
            = (c - 1) * xp n hn q eps (i1 hn) := by ring
        rw [hrev, hdiff, norm_mul] at htri
        exact htri
      have hxm0_eq2 : (xm n hn q eps) (i0 hn) = ((a - d : ℝ) : ℂ) := by
        rw [xm, vec3_i0]; simp [a, d]; congr 1; ring
      have hxp0_eq2 : (xp n hn q eps) (i0 hn) = ((a + d : ℝ) : ℂ) := by
        rw [xp, vec3_i0]; simp [a, d]; congr 1; ring
      have hxm1_eq2 : (xm n hn q eps) (i1 hn) = ((a + d : ℝ) : ℂ) := by
        rw [xm, vec3_i1]; simp [a, d]; congr 1; ring
      have hxp1_eq2 : (xp n hn q eps) (i1 hn) = ((a - d : ℝ) : ℂ) := by
        rw [xp, vec3_i1]; simp [a, d]; congr 1; ring
      have hshift_sum : ‖c - 1‖ * (‖xp n hn q eps (i0 hn)‖ + ‖xp n hn q eps (i1 hn)‖)
          = ‖c - 1‖ * (a * (1 + eps) + a * (1 - eps)) := by rw [hxp0_norm, hxp1_norm]
      have hshift_lt : ‖c - 1‖ * (a * (1 + eps) + a * (1 - eps)) < 2 * κ * d := by
        rw [show a * (1 + eps) + a * (1 - eps) = 2 * a by ring]
        have : ‖c - 1‖ * (2 * a) < (κ * eps) * (2 * a) := by
          exact mul_lt_mul_of_pos_right hcnear (by positivity)
        have h2ad : 2 * a * eps = 2 * d := by simp only [d]; ring
        nlinarith only [this, h2ad]
      have hAact_ge : 4 * d + (3 * η / 2) * d ≤ A1 + B1 := by
        -- A1+B1 = real sums with c replaced
        have hA1eq : A1 = ‖z (i0 hn) - xm n hn q eps (i0 hn)‖
            + ‖c * xp n hn q eps (i0 hn) - z (i0 hn)‖ := by
          simp [A1, u, w]
        have hB1eq : B1 = ‖z (i1 hn) - xm n hn q eps (i1 hn)‖
            + ‖c * xp n hn q eps (i1 hn) - z (i1 hn)‖ := by
          simp [B1, u, w]
        have hreal_eq : ‖z (i0 hn) - ((a - d : ℝ) : ℂ)‖ + ‖z (i0 hn) - ((a + d : ℝ) : ℂ)‖
              + (‖z (i1 hn) - ((a + d : ℝ) : ℂ)‖ + ‖z (i1 hn) - ((a - d : ℝ) : ℂ)‖)
            = ‖z (i0 hn) - xm n hn q eps (i0 hn)‖
              + ‖z (i0 hn) - xp n hn q eps (i0 hn)‖
              + (‖z (i1 hn) - xm n hn q eps (i1 hn)‖
                + ‖z (i1 hn) - xp n hn q eps (i1 hn)‖) := by
          rw [hxm0_eq2, hxp0_eq2, hxm1_eq2, hxp1_eq2]
        have hreal_le_actual : ‖z (i0 hn) - xm n hn q eps (i0 hn)‖
              + ‖z (i0 hn) - xp n hn q eps (i0 hn)‖
              + (‖z (i1 hn) - xm n hn q eps (i1 hn)‖
                + ‖z (i1 hn) - xp n hn q eps (i1 hn)‖)
            ≤ A1 + B1 + ‖c - 1‖ * (‖xp n hn q eps (i0 hn)‖ + ‖xp n hn q eps (i1 hn)‖) := by
          rw [hA1eq, hB1eq]
          have h0 := hshift0
          have h1 := hshift1
          have hn0 := norm_nonneg (z (i0 hn) - xm n hn q eps (i0 hn))
          have hn1 := norm_nonneg (z (i1 hn) - xm n hn q eps (i1 hn))
          linarith only [h0, h1, hn0, hn1]
        have hA0B0' : 4 * d + 2 * d * η ≤ ‖z (i0 hn) - xm n hn q eps (i0 hn)‖
              + ‖z (i0 hn) - xp n hn q eps (i0 hn)‖
              + (‖z (i1 hn) - xm n hn q eps (i1 hn)‖
                + ‖z (i1 hn) - xp n hn q eps (i1 hn)‖) := by
          rw [← hreal_eq]
          exact hA0B0
        have hκ_val : 2 * κ = η / 2 := by unfold κ; ring
        have hshift_lt' : ‖c - 1‖ * (a * (1 + eps) + a * (1 - eps)) < (η / 2) * d := by
          simpa [hκ_val] using hshift_lt
        rw [hshift_sum] at hreal_le_actual
        linarith only [hA0B0', hreal_le_actual, hshift_lt']
      have h3eta_nonneg : (0:ℝ) ≤ 3 * η / 2 := by positivity
      exact hfinish (3 * η / 2) h3eta_nonneg hAact_ge hCA_le_near
    · -- far c
      have hfar : κ * eps ≤ ‖c - 1‖ := le_of_not_gt hcnear
      have he_abs : |eps| ≤ 1/4 := by rw [abs_of_pos heps0]; exact hepsle
      have he_bounds := abs_le.mp he_abs
      have hD0_sq := D_norm_sq_formula a eps c hc
      have hD1_sq := D1_norm_sq_formula a eps c hc
      have hDnorm_sq : ‖c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ)‖ ^ 2
          = a ^ 2 * (4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2) := hD0_sq
      have hDnorm_sq1 : ‖c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ)‖ ^ 2
          = a ^ 2 * (4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2) := hD1_sq
      have hfac_nonneg : 0 ≤ 1 - eps ^ 2 := by
        have heps2 : eps ^ 2 ≤ 1 / 16 := by nlinarith only [heps0, hepsle]
        linarith only [heps2]
      have hκ_le_one : κ ≤ 1 := by
        have hη_le : η ≤ 1 := by
          unfold η
          have harg : 1 + cmin / 2 ≤ 4 := by linarith only [hcmin_le1]
          have hsqrt_le : Real.sqrt (1 + cmin / 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt harg
          have hsqrt4 : Real.sqrt (4:ℝ) = 2 := by norm_num
          rw [hsqrt4] at hsqrt_le
          linarith only [hsqrt_le]
        unfold κ
        linarith only [hη_le]
      have hκ2_le : κ ^ 2 ≤ 1 := by nlinarith only [hκ_pos, hκ_le_one]
      have hc1sq_ge : κ ^ 2 * eps ^ 2 ≤ ‖c - 1‖ ^ 2 := by
        have hnonneg : 0 ≤ κ * eps := mul_nonneg hκ_pos.le heps0.le
        have hpow := pow_le_pow_left₀ hnonneg hfar 2
        calc κ ^ 2 * eps ^ 2 = (κ * eps) ^ 2 := by ring
          _ ≤ ‖c - 1‖ ^ 2 := hpow
      let t : ℝ := (1 - eps ^ 2) * κ ^ 2 / 4
      have ht_nonneg : 0 ≤ t := by
        unfold t
        exact div_nonneg (mul_nonneg hfac_nonneg (sq_nonneg κ)) (by norm_num)
      have ht_le_one : t ≤ 1 := by
        unfold t
        have hprod : 0 ≤ 1 - eps ^ 2 := hfac_nonneg
        have hnum : (1 - eps ^ 2) * κ ^ 2 ≤ 1 := by
          have hle : (1 - eps ^ 2) * κ ^ 2 ≤ 1 * 1 := by
            apply mul_le_mul
            · have heps2 : 0 ≤ eps ^ 2 := sq_nonneg eps
              linarith only [heps2]
            · exact hκ2_le
            · exact sq_nonneg κ
            · norm_num
          simpa using hle
        nlinarith only [hnum]
      have ht_ge_Cfar : Cfar ≤ t := by
        unfold t Cfar
        have hfac_ge : (15/16 : ℝ) ≤ 1 - eps ^ 2 := by
          have heps2 : eps ^ 2 ≤ 1 / 16 := by nlinarith only [heps0, hepsle]
          linarith only [heps2]
        have hκ2_nonneg : 0 ≤ κ ^ 2 := sq_nonneg κ
        have hmul : (15/16 : ℝ) * κ ^ 2 ≤ (1 - eps ^ 2) * κ ^ 2 :=
          mul_le_mul_of_nonneg_right hfac_ge hκ2_nonneg
        nlinarith only [hmul]
      have hDnorm_ge_each : ∀ D : ℝ, 0 ≤ D →
          D ^ 2 = a ^ 2 * (4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2) →
          2 * d + (Cfar / 2) * d ≤ D := by
        intro D hDnonneg hDsq
        have hinside : 4 * d ^ 2 * (1 + t)
            ≤ a ^ 2 * (4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2) := by
          have hprod : (1 - eps ^ 2) * (κ ^ 2 * eps ^ 2)
              ≤ (1 - eps ^ 2) * ‖c - 1‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hc1sq_ge hfac_nonneg
          have h4t : 4 * t = (1 - eps ^ 2) * κ ^ 2 := by unfold t; field_simp
          have hrew : 4 * d ^ 2 * (1 + t) = a ^ 2 * (4 * eps ^ 2) + a ^ 2 * (eps ^ 2 * (1 - eps ^ 2) * κ ^ 2) := by
            calc 4 * d ^ 2 * (1 + t) = 4 * (a * eps) ^ 2 * (1 + t) := by simp only [d]
              _ = a ^ 2 * (4 * eps ^ 2) + a ^ 2 * (eps ^ 2 * (4 * t)) := by ring
              _ = a ^ 2 * (4 * eps ^ 2) + a ^ 2 * (eps ^ 2 * (1 - eps ^ 2) * κ ^ 2) := by
                  rw [h4t]; ring
          rw [hrew]
          have hprod2 : (1 - eps ^ 2) * (κ ^ 2 * eps ^ 2)
              ≤ (1 - eps ^ 2) * ‖c - 1‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hc1sq_ge hfac_nonneg
          have hmul2 : a ^ 2 * (eps ^ 2 * (1 - eps ^ 2) * κ ^ 2)
              ≤ a ^ 2 * ((1 - eps ^ 2) * ‖c - 1‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
            nlinarith only [hprod2]
          nlinarith only [hmul2]
        have hD2 : (2 * d * Real.sqrt (1 + t)) ^ 2 ≤ D ^ 2 := by
          rw [hDsq]
          have hsq : (2 * d * Real.sqrt (1 + t)) ^ 2 = 4 * d ^ 2 * (1 + t) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [ht_nonneg])]
            ring
          rw [hsq]
          exact hinside
        have hD_ge_sqrt : 2 * d * Real.sqrt (1 + t) ≤ D :=
          le_of_sq_le_sq hD2 hDnonneg
        have hsqrt_ge : 1 + t / 4 ≤ Real.sqrt (1 + t) :=
          sqrt_one_add_ge_quarter ht_nonneg ht_le_one
        have hD_ge : 2 * d + (Cfar / 2) * d ≤ D := by
          have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ 2 * d)
          have h1 : 2 * d * (1 + t / 4) = 2 * d + (Cfar / 2) * d + (2 * d) * (t - Cfar) / 4 := by ring
          have hdiff_nonneg : 0 ≤ (2 * d) * (t - Cfar) / 4 := by
            positivity
          nlinarith only [hD_ge_sqrt, hmul, h1, hdiff_nonneg]
        exact hD_ge
      have hD0_ge := hDnorm_ge_each _ (norm_nonneg _) hDnorm_sq
      have hD1_ge := hDnorm_ge_each _ (norm_nonneg _) hDnorm_sq1
      have hAB_far : 4 * d + Cfar * d ≤ A1 + B1 := by linarith only [hD0_le, hD1_le, hD0_ge, hD1_ge]
      exact hfinish Cfar (le_of_lt hCfar_pos) hAB_far hCA_le_far

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma complex_lagrange2 (a b c d : ℂ) :
    ‖a * (starRingEnd ℂ) c + b * (starRingEnd ℂ) d‖ ^ 2 + ‖a * d - b * c‖ ^ 2
      = (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a * (starRingEnd ℂ) c + b * (starRingEnd ℂ) d‖ ^ 2
      = Complex.normSq (a * (starRingEnd ℂ) c + b * (starRingEnd ℂ) d) := by
    rw [Complex.normSq_eq_norm_sq]
  have h2 : ‖a * d - b * c‖ ^ 2 = Complex.normSq (a * d - b * c) := by
    rw [Complex.normSq_eq_norm_sq]
  have ha : ‖a‖ ^ 2 = Complex.normSq a := by rw [Complex.normSq_eq_norm_sq]
  have hb : ‖b‖ ^ 2 = Complex.normSq b := by rw [Complex.normSq_eq_norm_sq]
  have hc : ‖c‖ ^ 2 = Complex.normSq c := by rw [Complex.normSq_eq_norm_sq]
  have hd : ‖d‖ ^ 2 = Complex.normSq d := by rw [Complex.normSq_eq_norm_sq]
  rw [h1, h2, ha, hb, hc, hd]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

lemma real_hilbert_core {A B c det M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : 0 < M) (hABM : A * B ≤ M ^ 2 / 4)
    (hgre : det ^ 2 ≤ (A * B) ^ 2 - c ^ 2) :
    c + 2 * det ^ 2 / M ^ 2 ≤ A * B := by
  have hABnonneg : 0 ≤ A * B := mul_nonneg hA hB
  have hdet_nonneg : 0 ≤ det ^ 2 := sq_nonneg det
  by_cases hzero : A * B = 0
  · have hc0 : c = 0 := by
      have hle : c ^ 2 ≤ 0 := by
        have h := hgre
        rw [hzero] at h
        nlinarith only [h, hdet_nonneg]
      nlinarith only [sq_nonneg c, hle]
    have hdet_le : det ^ 2 ≤ 0 := by
      have h := hgre
      rw [hzero, hc0] at h
      simpa using h
    have hdet0 : det ^ 2 = 0 := le_antisymm hdet_le hdet_nonneg
    rw [hzero, hc0, hdet0]
    simp
  · have hABpos : 0 < A * B := lt_of_le_of_ne hABnonneg (Ne.symm hzero)
    have hdet_le_ab : det ^ 2 ≤ (A * B) ^ 2 := by
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      linarith only [hgre, hc2]
    have hdiff_ge : det ^ 2 / (2 * (A * B)) ≤ A * B - c := by
      rcases le_total 0 c with hcpos | hcneg
      · have hc_le_ab : c ≤ A * B := by
          have hsq : c ^ 2 ≤ (A * B) ^ 2 := by linarith only [hgre, hdet_nonneg]
          have hcabs : |c| ≤ |A * B| := sq_le_sq.mp hsq
          rw [abs_of_nonneg hcpos, abs_of_nonneg hABnonneg] at hcabs
          exact hcabs
        have hdenpos : 0 < A * B + c := by linarith only [hABpos, hcpos]
        have hformula : A * B - c = ((A * B) ^ 2 - c ^ 2) / (A * B + c) := by
          field_simp [ne_of_gt hdenpos]
          ring
        have hnum : det ^ 2 ≤ (A * B) ^ 2 - c ^ 2 := hgre
        have hdiv1 : det ^ 2 / (A * B + c) ≤ ((A * B) ^ 2 - c ^ 2) / (A * B + c) :=
          div_le_div_of_nonneg_right hnum hdenpos.le
        have hden_le : A * B + c ≤ 2 * (A * B) := by linarith only [hc_le_ab]
        have hdiv2 : det ^ 2 / (2 * (A * B)) ≤ det ^ 2 / (A * B + c) := by
          apply div_le_div_of_nonneg_left hdet_nonneg (by positivity)
          exact hden_le
        rw [hformula]
        exact le_trans hdiv2 hdiv1
      · have hcalc : A * B ≤ A * B - c := by linarith only [hcneg]
        have hdiv : det ^ 2 / (2 * (A * B)) ≤ A * B / 2 := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * (A * B))]
          nlinarith only [hdet_le_ab, hABpos]
        have hhalf : A * B / 2 ≤ A * B := by linarith only [hABpos]
        exact le_trans hdiv (le_trans hhalf hcalc)
    have hscale : 2 * det ^ 2 / M ^ 2 ≤ det ^ 2 / (2 * (A * B)) := by
      have hM2pos : 0 < M ^ 2 := by positivity
      have hdenpos : 0 < 2 * (A * B) := by positivity
      rw [div_le_div_iff₀ hM2pos hdenpos]
      have hdiff : 0 ≤ det ^ 2 * (M ^ 2 - 4 * (A * B)) := by
        apply mul_nonneg hdet_nonneg
        linarith only [hABM]
      nlinarith only [hdiff]
    linarith only [hscale, hdiff_ge]

lemma hilbert_det_lower {u0 u1 w0 w1 : ℂ} {M : ℝ}
    (hM : 0 < M)
    (hsM : Real.sqrt (‖u0‖ ^ 2 + ‖u1‖ ^ 2) + Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2) ≤ M) :
    (Real.sqrt (‖u0 + w0‖ ^ 2 + ‖u1 + w1‖ ^ 2)) ^ 2
      + 4 * (‖u0 * w1 - u1 * w0‖) ^ 2 / M ^ 2
      ≤ (Real.sqrt (‖u0‖ ^ 2 + ‖u1‖ ^ 2)
          + Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2)) ^ 2 := by
  set A : ℝ := Real.sqrt (‖u0‖ ^ 2 + ‖u1‖ ^ 2)
  set B : ℝ := Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2)
  set H : ℂ := u0 * (starRingEnd ℂ) w0 + u1 * (starRingEnd ℂ) w1
  set c : ℝ := H.re
  set det : ℝ := ‖u0 * w1 - u1 * w0‖
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ‖u0‖ ^ 2 + ‖u1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = ‖w0‖ ^ 2 + ‖w1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hABM : A * B ≤ M ^ 2 / 4 := by
    have hs2 : (A + B) ^ 2 ≤ M ^ 2 := by
      have h₁ : 0 ≤ A + B := by positivity
      have hle : A + B ≤ M := by simpa [A, B] using hsM
      exact pow_le_pow_left₀ h₁ hle 2
    nlinarith only [hs2, sq_nonneg (A - B), hA, hB]
  have hsum0 : ‖u0 + w0‖ ^ 2
      = ‖u0‖ ^ 2 + ‖w0‖ ^ 2 + 2 * (u0 * (starRingEnd ℂ) w0).re := by
    have hns := Complex.normSq_add u0 w0
    have e0 : Complex.normSq (u0 + w0) = ‖u0 + w0‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have e1 : Complex.normSq u0 = ‖u0‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have e2 : Complex.normSq w0 = ‖w0‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [← e0, hns, e1, e2]
  have hsum1 : ‖u1 + w1‖ ^ 2
      = ‖u1‖ ^ 2 + ‖w1‖ ^ 2 + 2 * (u1 * (starRingEnd ℂ) w1).re := by
    have hns := Complex.normSq_add u1 w1
    have e0 : Complex.normSq (u1 + w1) = ‖u1 + w1‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have e1 : Complex.normSq u1 = ‖u1‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have e2 : Complex.normSq w1 = ‖w1‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [← e0, hns, e1, e2]
  have hD2 : (Real.sqrt (‖u0 + w0‖ ^ 2 + ‖u1 + w1‖ ^ 2)) ^ 2
      = A ^ 2 + B ^ 2 + 2 * c := by
    rw [Real.sq_sqrt (by positivity), hsum0, hsum1, hA2, hB2]
    simp only [H, c, Complex.add_re]
    ring
  have hlag := complex_lagrange2 u0 u1 w0 w1
  have hlag' : (A * B) ^ 2 = ‖H‖ ^ 2 + det ^ 2 := by
    have hAB2 : (A * B) ^ 2
        = (‖u0‖ ^ 2 + ‖u1‖ ^ 2) * (‖w0‖ ^ 2 + ‖w1‖ ^ 2) := by
      rw [← hA2, ← hB2]; ring
    rw [hAB2]
    have hH : ‖H‖ = ‖u0 * (starRingEnd ℂ) w0 + u1 * (starRingEnd ℂ) w1‖ := rfl
    rw [hH]
    have hdet : det = ‖u0 * w1 - u1 * w0‖ := rfl
    rw [hdet]
    linarith only [hlag]
  have hgre : det ^ 2 ≤ (A * B) ^ 2 - c ^ 2 := by
    have hcre : c ^ 2 ≤ ‖H‖ ^ 2 := by
      have h1 : |c| ≤ ‖H‖ := by simpa [c, H] using Complex.abs_re_le_norm H
      have h2 : |c| ≤ |‖H‖| := by simpa [abs_of_nonneg (norm_nonneg H)] using h1
      have := sq_le_sq.mpr h2
      simpa [sq_abs] using this
    linarith only [hlag', hcre]
  have hcore := real_hilbert_core hA hB hM hABM hgre
  have hs_sq : (Real.sqrt (‖u0‖ ^ 2 + ‖u1‖ ^ 2)
        + Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2)) ^ 2 = A ^ 2 + B ^ 2 + 2 * (A * B) := by
    simp only [A, B]; ring
  rw [hD2, hs_sq]
  have hmul := mul_le_mul_of_nonneg_left hcore (by norm_num : (0:ℝ) ≤ 2)
  have heq : 4 * det ^ 2 / M ^ 2 = 2 * (2 * det ^ 2 / M ^ 2) := by ring
  nlinarith only [hmul, heq]

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma det_span_formula (a eps σ : ℝ) (c z2 : ℂ) :
    (z2 * (1 + (σ : ℂ) * Complex.I) - ((a * (1 - eps) : ℝ) : ℂ))
      * (c * ((a * (1 - eps) : ℝ) : ℂ) - z2 * (1 - (σ : ℂ) * Complex.I))
    - (z2 * (1 - (σ : ℂ) * Complex.I) - ((a * (1 + eps) : ℝ) : ℂ))
      * (c * ((a * (1 + eps) : ℝ) : ℂ) - z2 * (1 + (σ : ℂ) * Complex.I))
    = -4 * (a : ℂ) * eps * (z2 - a)
      + 2 * (a : ℂ) * (c - 1)
        * (eps * ((2 * a : ℝ) : ℂ) - eps * z2
          + Complex.I * σ * z2) := by
  push_cast
  ring

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma eq_vec3_of_zero_outside {n : ℕ} (hn : 3 ≤ n) (z : Coordinates n)
    (hz : ∀ k, k ≠ i0 hn → k ≠ i1 hn → k ≠ i2 hn → z k = 0) :
    z = vec3 hn (z (i0 hn)) (z (i1 hn)) (z (i2 hn)) := by
  funext k
  by_cases h0 : k = i0 hn
  · subst h0; rw [vec3_i0]
  · by_cases h1 : k = i1 hn
    · subst h1; rw [vec3_i1]
    · by_cases h2 : k = i2 hn
      · subst h2; rw [vec3_i2]
      · rw [hz k h0 h1 h2, vec3_eq_zero_of_ne hn _ _ _ h0 h1 h2]

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma euclid_c2_triangle (u0 u1 w0 w1 : ℂ) :
    Real.sqrt (‖u0 + w0‖ ^ 2 + ‖u1 + w1‖ ^ 2)
      ≤ Real.sqrt (‖u0‖ ^ 2 + ‖u1‖ ^ 2) + Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2) := by
  set A := Real.sqrt (‖u0‖ ^ 2 + ‖u1‖ ^ 2)
  set B := Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2)
  set H : ℂ := u0 * (starRingEnd ℂ) w0 + u1 * (starRingEnd ℂ) w1
  set c : ℝ := H.re
  set det : ℝ := ‖u0 * w1 - u1 * w0‖
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ‖u0‖ ^ 2 + ‖u1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = ‖w0‖ ^ 2 + ‖w1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsum0 : ‖u0 + w0‖ ^ 2
      = ‖u0‖ ^ 2 + ‖w0‖ ^ 2 + 2 * (u0 * (starRingEnd ℂ) w0).re := by
    have hns := Complex.normSq_add u0 w0
    have e0 : Complex.normSq (u0 + w0) = ‖u0 + w0‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have e1 : Complex.normSq u0 = ‖u0‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have e2 : Complex.normSq w0 = ‖w0‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [← e0, hns, e1, e2]
  have hsum1 : ‖u1 + w1‖ ^ 2
      = ‖u1‖ ^ 2 + ‖w1‖ ^ 2 + 2 * (u1 * (starRingEnd ℂ) w1).re := by
    have hns := Complex.normSq_add u1 w1
    have e0 : Complex.normSq (u1 + w1) = ‖u1 + w1‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have e1 : Complex.normSq u1 = ‖u1‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have e2 : Complex.normSq w1 = ‖w1‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [← e0, hns, e1, e2]
  have hE2 : (Real.sqrt (‖u0 + w0‖ ^ 2 + ‖u1 + w1‖ ^ 2)) ^ 2
      = A ^ 2 + B ^ 2 + 2 * c := by
    rw [Real.sq_sqrt (by positivity), hsum0, hsum1, hA2, hB2]
    simp only [H, c, Complex.add_re]
    ring
  have hlag := complex_lagrange2 u0 u1 w0 w1
  have hHle : ‖H‖ ≤ A * B := by
    have hAB2 : (A * B) ^ 2 = ‖H‖ ^ 2 + det ^ 2 := by
      have hAB2' : (A * B) ^ 2 = (‖u0‖ ^ 2 + ‖u1‖ ^ 2) * (‖w0‖ ^ 2 + ‖w1‖ ^ 2) := by
        rw [← hA2, ← hB2]; ring
      rw [hAB2']
      have hH : ‖H‖ = ‖u0 * (starRingEnd ℂ) w0 + u1 * (starRingEnd ℂ) w1‖ := rfl
      rw [hH]
      have hdet : det = ‖u0 * w1 - u1 * w0‖ := rfl
      rw [hdet]
      linarith only [hlag]
    have hdet_nonneg : 0 ≤ det ^ 2 := sq_nonneg det
    have hsq : ‖H‖ ^ 2 ≤ (A * B) ^ 2 := by linarith only [hAB2, hdet_nonneg]
    have hHn : 0 ≤ ‖H‖ := norm_nonneg H
    have hABn : 0 ≤ A * B := mul_nonneg hA hB
    exact le_of_sq_le_sq hsq hABn
  have hc_le : c ≤ A * B := by
    have h1 : c ≤ ‖H‖ := Complex.re_le_norm H
    linarith only [h1, hHle]
  have hLnonneg : 0 ≤ Real.sqrt (‖u0 + w0‖ ^ 2 + ‖u1 + w1‖ ^ 2) := Real.sqrt_nonneg _
  have hRnonneg : 0 ≤ A + B := by positivity
  apply le_of_sq_le_sq _ hRnonneg
  rw [hE2]
  have hsqR : (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * (A * B) := by ring
  rw [hsqR]
  linarith only [hc_le]

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

set_option maxHeartbeats 2000000 in
lemma span_lower_subcaseB_gt2 {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (hpgt2 : 2 < p.toReal)
    (hq1 : 1 < q.toReal) (hq2 : q.toReal ≠ 2) :
    ∃ C > 0, ∃ δ > 0, ∀ (eps : ℝ) (z : Coordinates n) (c : ℂ),
      0 < eps → eps ≤ δ → ‖c‖ = 1 →
      z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n)) →
      ‖WithLp.toLp q z‖ = 1 →
      ‖z (i0 hn)‖ = ‖z (i1 hn)‖ →
      (hCq q.toReal + hA q.toReal eps) / 2 ≤ ‖z (i2 hn)‖ →
      2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * eps ^ 3
        ≤ ‖WithLp.toLp p (z - xm n hn q eps)‖
          + ‖WithLp.toLp p (c • xp n hn q eps - z)‖ := by
  obtain ⟨δA, hδA, cδ1, hcδ1, cδ2, hcδ2, hAb⟩ := hCq_sub_hA_bounds hq1 hq2
  obtain ⟨cR1, hcR1, cR2, hcR2, hRb⟩ := hR_bounds_le_one hq1
  obtain ⟨gR, hgR, hRgap⟩ := hR_gap_of_one_le_abs hq1
  obtain ⟨δS, hδS, mS, hmS, MS, hMS, hSB⟩ := hS_quadratic_bounds hq1 hq2
  have hqpos : 0 < q.toReal := by linarith
  have hcq_lt1 : hCq q.toReal < 1 := hCq_lt_one hqpos
  have hcq_pos : 0 < hCq q.toReal := hCq_pos
  let aLo : ℝ := (4 : ℝ) ^ (-1 / q.toReal)
  have haLo_pos : 0 < aLo := by unfold aLo; positivity
  let f2 : ℝ := (2 : ℝ) ^ (1 / p.toReal - 1 / 2)
  have hf2_pos : 0 < f2 := by unfold f2; positivity
  let Kσ : ℝ := cδ2 / (2 * cR1)
  have hKσ_pos : 0 < Kσ := by unfold Kσ; positivity
  let Cσ : ℝ := Kσ + 1
  have hCσ_pos : 0 < Cσ := by unfold Cσ; linarith
  let κ : ℝ := min 1 (cδ1 / (2 * (3 + Cσ)))
  have hκ_pos : 0 < κ := by
    apply lt_min (by norm_num)
    have hden : 0 < 2 * (3 + Cσ) := by positivity
    exact div_pos hcδ1 hden
  have hκ_le1 : κ ≤ 1 := min_le_left _ _
  have hκ_det : κ ≤ cδ1 / (2 * (3 + Cσ)) := min_le_right _ _
  let δg : ℝ := Real.sqrt (gR / (2 * cδ2))
  have hδg_pos : 0 < δg := by
    unfold δg
    apply Real.sqrt_pos.mpr
    positivity
  let Cdet : ℝ := f2 * cδ1 ^ 2 / 500
  have hCdet_pos : 0 < Cdet := by unfold Cdet; positivity
  let CfarB : ℝ := f2 * (2 * Real.sqrt 2) * (15 * κ ^ 2 / 256) * aLo
  have hCfarB_pos : 0 < CfarB := by unfold CfarB; positivity
  let C10 : ℝ := f2 * (10 - 2 * Real.sqrt 2) * aLo
  have h10pos : 0 < 10 - 2 * Real.sqrt 2 := by
    have hsqrt2_lt3 : Real.sqrt 2 < 3 := by
      have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) < 9)
      have h9 : Real.sqrt (9:ℝ) = 3 := by norm_num
      rwa [h9] at h
    linarith only [hsqrt2_lt3]
  have hC10_pos : 0 < C10 := by unfold C10; positivity
  let C : ℝ := min Cdet (min CfarB C10)
  have hCpos : 0 < C := by
    apply lt_min hCdet_pos
    apply lt_min hCfarB_pos hC10_pos
  have hC_le_det : C ≤ Cdet := min_le_left _ _
  have hC_le_far : C ≤ CfarB := le_trans (min_le_right _ _) (min_le_left _ _)
  have hC_le_10 : C ≤ C10 := le_trans (min_le_right _ _) (min_le_right _ _)
  let δM : ℝ := min (1/4) (min (1 / (MS + 1)) δS)
  have hδM_pos : 0 < δM := by
    apply lt_min (by norm_num)
    apply lt_min (by positivity) hδS
  let δ0 : ℝ := min δA (min δg δM)
  have hδ0_pos : 0 < δ0 := lt_min hδA (lt_min hδg_pos hδM_pos)
  refine ⟨C, hCpos, δ0, hδ0_pos, ?_⟩
  intro eps z c heps0 hepsδ hc hspan hunit heqnorm hcaseB
  have hepsδA : eps ≤ δA := le_trans hepsδ (min_le_left _ _)
  have hepsδg : eps ≤ δg := le_trans hepsδ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hepsδM : eps ≤ δM := by
    have h1 : eps ≤ min δg δM := le_trans hepsδ (min_le_right _ _)
    exact le_trans h1 (min_le_right _ _)
  have hepsle : eps ≤ 1/4 := le_trans hepsδM (min_le_left _ _)
  have heps_δS : eps ≤ δS := by
    have h1 : eps ≤ min (1 / (MS + 1)) δS := le_trans hepsδM (min_le_right _ _)
    exact le_trans h1 (min_le_right _ _)
  have heps_recip : eps ≤ 1 / (MS + 1) := by
    have h1 : eps ≤ min (1 / (MS + 1)) δS := le_trans hepsδM (min_le_right _ _)
    exact le_trans h1 (min_le_left _ _)
  obtain ⟨hδlower, hδupper, hAcq, hApos⟩ := hAb eps heps0 hepsδA
  let a := hA q.toReal eps
  let d := a * eps
  let δ := hCq q.toReal - a
  have ha0 : 0 < a := hApos
  have hd0 : 0 < d := mul_pos ha0 heps0
  have hδpos : 0 < δ := by linarith only [hAcq]
  have hδlow : cδ1 * eps ^ 2 ≤ δ := by simpa [δ, a] using hδlower
  have hδhigh : δ ≤ cδ2 * eps ^ 2 := by simpa [δ, a] using hδupper
  -- a ≥ aLo from S≤4
  have hSle4 : hS q.toReal eps ≤ 4 := by
    have hSbd := hSB eps (by rw [abs_of_pos heps0]; exact heps_δS)
    have hrecip_le1 : (1:ℝ) / (MS + 1) ≤ 1 := by
      rw [div_le_one (by linarith only [hMS])]
      linarith only [hMS]
    have hepsle1 : eps ≤ 1 := le_trans heps_recip hrecip_le1
    have hepsq_le : eps ^ 2 ≤ eps := by nlinarith only [heps0, hepsle1]
    have hepsq : eps ^ 2 ≤ 1 / (MS + 1) := le_trans hepsq_le heps_recip
    have hMeps : MS * eps ^ 2 ≤ MS * (1 / (MS + 1)) :=
      mul_le_mul_of_nonneg_left hepsq hMS.le
    have hratio : MS * (1 / (MS + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith only [hMS])]
      nlinarith only [hMS]
    linarith only [hSbd.2, hMeps, hratio]
  have ha_ge_aLo : aLo ≤ a := by
    have hSpos : 0 < hS q.toReal eps := hS_pos hq1 (by rw [abs_of_pos heps0]; exact hepsle)
    change (4:ℝ) ^ (-1 / q.toReal) ≤ (hS q.toReal eps) ^ (-1 / q.toReal)
    have hαpos : 0 < 1 / q.toReal := by positivity
    have hexp : -1 / q.toReal = -(1 / q.toReal) := by ring
    rw [hexp, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
      Real.rpow_neg hSpos.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) _)
      (Real.rpow_pos_of_pos hSpos _)).mpr
      (Real.rpow_le_rpow hSpos.le hSle4 hαpos.le)
  have hu3 : ∀ k, k ≠ i0 hn → k ≠ i1 hn → k ≠ i2 hn → (z - xm n hn q eps) k = 0 := by
    intro k h0 h1 h2
    have hz0 := mem_span_xm_xp_zero_outside hn q eps hspan h0 h1 h2
    have hxm0 := xm_zero_outside hn q eps h0 h1 h2
    simp [hz0, hxm0]
  have hw3 : ∀ k, k ≠ i0 hn → k ≠ i1 hn → k ≠ i2 hn → (c • xp n hn q eps - z) k = 0 := by
    intro k h0 h1 h2
    have hz0 := mem_span_xm_xp_zero_outside hn q eps hspan h0 h1 h2
    have hxp0 := xp_zero_outside hn q eps h0 h1 h2
    simp [hz0, hxp0]
  let u : Coordinates n := z - xm n hn q eps
  let w : Coordinates n := c • xp n hn q eps - z
  -- p-norm lower via Euclidean on coords 0,1
  have hueq : u = vec3 hn (u (i0 hn)) (u (i1 hn)) (u (i2 hn)) :=
    eq_vec3_of_zero_outside hn u hu3
  have hweq : w = vec3 hn (w (i0 hn)) (w (i1 hn)) (w (i2 hn)) :=
    eq_vec3_of_zero_outside hn w hw3
  let Ru := Real.sqrt (‖u (i0 hn)‖ ^ 2 + ‖u (i1 hn)‖ ^ 2)
  let Rw := Real.sqrt (‖w (i0 hn)‖ ^ 2 + ‖w (i1 hn)‖ ^ 2)
  let Eu := Real.sqrt (‖u (i0 hn) + w (i0 hn)‖ ^ 2 + ‖u (i1 hn) + w (i1 hn)‖ ^ 2)
  have hRu : f2 * Ru ≤ ‖WithLp.toLp p u‖ := by
    have h := norm_toLp_fin_vec3_ge_two_coords hn p hp0 (le_of_lt hpgt2)
      (u (i0 hn)) (u (i1 hn)) (u (i2 hn))
    rw [← hueq] at h
    simpa [f2, Ru] using h
  have hRw : f2 * Rw ≤ ‖WithLp.toLp p w‖ := by
    have h := norm_toLp_fin_vec3_ge_two_coords hn p hp0 (le_of_lt hpgt2)
      (w (i0 hn)) (w (i1 hn)) (w (i2 hn))
    rw [← hweq] at h
    simpa [f2, Rw] using h
  have hnorm_ge_f2 : f2 * (Ru + Rw) ≤
      ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
    have := add_le_add hRu hRw
    nlinarith only [this]
  have hRuRw_sum : Eu ≤ Ru + Rw := by
    exact euclid_c2_triangle (u (i0 hn)) (u (i1 hn)) (w (i0 hn)) (w (i1 hn))
  have hf2base : f2 * (2 * Real.sqrt 2 * d)
      = (2:ℝ) ^ (1 + 1 / p.toReal) * d := by
    have htwosqrt : (2:ℝ) * Real.sqrt 2 = (2:ℝ) ^ (1 + (1:ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      have h2one : (2:ℝ) = (2:ℝ) ^ (1:ℝ) := (Real.rpow_one 2).symm
      nth_rewrite 1 [h2one]
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    have hmulpow : (2:ℝ) ^ (1 / p.toReal - 1 / 2) * (2:ℝ) ^ (1 + (1:ℝ) / 2)
        = (2:ℝ) ^ (1 + 1 / p.toReal) := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
    calc f2 * (2 * Real.sqrt 2 * d)
        = (f2 * (2 * Real.sqrt 2)) * d := by ring
      _ = ((2:ℝ) ^ (1 / p.toReal - 1 / 2) * (2:ℝ) ^ (1 + (1:ℝ) / 2)) * d := by
            rw [htwosqrt]
      _ = (2:ℝ) ^ (1 + 1 / p.toReal) * d := by rw [hmulpow]
  let s := Ru + Rw
  have hs_nonneg : 0 ≤ s := by positivity
  -- D sums and Eu^2 formula
  have hD0_sum : u (i0 hn) + w (i0 hn)
      = c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ) := by
    simp [u, w, xm, xp, vec3_i0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
  have hD1_sum : u (i1 hn) + w (i1 hn)
      = c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ) := by
    simp [u, w, xm, xp, vec3_i1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
  have hEu_sq : Eu ^ 2 = 2 * a ^ 2 * (4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2) := by
    have hform0 := D_norm_sq_formula a eps c hc
    have hform1 := D1_norm_sq_formula a eps c hc
    unfold Eu
    rw [Real.sq_sqrt (by positivity)]
    rw [hD0_sum, hD1_sum, hform0, hform1]
    ring
  have heps2le : eps ^ 2 ≤ 1 := by nlinarith only [heps0, hepsle]
  have hfac_nonneg : 0 ≤ 1 - eps ^ 2 := by linarith only [heps2le]
  have hEu_ge_base : 2 * Real.sqrt 2 * d ≤ Eu := by
    have hsq : (2 * Real.sqrt 2 * d) ^ 2 ≤ Eu ^ 2 := by
      rw [hEu_sq]
      have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hc1sq : 0 ≤ ‖c - 1‖ ^ 2 := sq_nonneg _
      have hd2 : (2 * Real.sqrt 2 * d) ^ 2 = 8 * a ^ 2 * eps ^ 2 := by
        simp only [d]
        nlinarith only [hsqrt2sq]
      rw [hd2]
      have hle : 8 * a ^ 2 * eps ^ 2 ≤ 2 * a ^ 2 * (4 * eps ^ 2 + (1 - eps ^ 2) * ‖c - 1‖ ^ 2) := by
        have hnonnegterm : 0 ≤ 2 * a ^ 2 * ((1 - eps ^ 2) * ‖c - 1‖ ^ 2) := by
          apply mul_nonneg (by positivity)
          exact mul_nonneg hfac_nonneg hc1sq
        nlinarith only [hnonnegterm]
      exact hle
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  -- Auxiliary result: in near-c case, det lower bound
  -- First branch s >= 10d
  by_cases hsbig : 10 * d ≤ s
  · have hnorm_ge : f2 * s ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
      simpa [s, add_assoc] using hnorm_ge_f2
    have hbase_part : f2 * (2 * Real.sqrt 2 * d)
        = (2:ℝ) ^ (1 + 1 / p.toReal) * d := hf2base
    have hd_ge : aLo * eps ≤ d := by
      have := mul_le_mul_of_nonneg_right ha_ge_aLo heps0.le
      simpa [d] using this
    have heps_ge_eps3 : eps ^ 3 ≤ eps := by
      have h1 : eps ^ 2 ≤ 1 := heps2le
      nlinarith only [heps0, h1]
    have hlin : 10 * d - 2 * Real.sqrt 2 * d = (10 - 2 * Real.sqrt 2) * d := by ring
    have hnorm_ge2 : (2:ℝ) ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
          + C10 * eps ^ 3
        ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
      have h10 : f2 * (2 * Real.sqrt 2 * d) + C10 * eps ^ 3 ≤ f2 * s := by
        have h1 : f2 * (2 * Real.sqrt 2 * d) + f2 * ((10 - 2 * Real.sqrt 2) * d) = f2 * (10 * d) := by ring
        have hC10le : C10 * eps ^ 3 ≤ f2 * (10 - 2 * Real.sqrt 2) * (aLo * eps) := by
          unfold C10
          have h1 : eps ^ 3 ≤ eps := heps_ge_eps3
          have hcoef : 0 ≤ f2 * (10 - 2 * Real.sqrt 2) * aLo := by positivity
          calc f2 * (10 - 2 * Real.sqrt 2) * aLo * eps ^ 3
              ≤ f2 * (10 - 2 * Real.sqrt 2) * aLo * eps :=
                mul_le_mul_of_nonneg_left h1 hcoef
            _ = f2 * (10 - 2 * Real.sqrt 2) * (aLo * eps) := by ring
        have hdterm : f2 * (10 - 2 * Real.sqrt 2) * (aLo * eps) ≤ f2 * (10 - 2 * Real.sqrt 2) * d := by
          apply mul_le_mul_of_nonneg_left hd_ge
          positivity
        have hsd : f2 * (10 * d) ≤ f2 * s := by
          apply mul_le_mul_of_nonneg_left _ hf2_pos.le
          exact hsbig
        nlinarith only [h1, hC10le, hdterm, hsd]
      have := le_trans h10 hnorm_ge
      have hbaseeq : (2:ℝ) ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
          = f2 * (2 * Real.sqrt 2 * d) := by
        have hdd : d = hA q.toReal eps * eps := rfl
        rw [hdd, ← hf2base]
      rw [hbaseeq]
      exact this
    have hC_le : C ≤ C10 := hC_le_10
    have hCe3 : C * eps ^ 3 ≤ C10 * eps ^ 3 :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    have hfinal : (2:ℝ) ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * eps ^ 3
        ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by linarith only [hnorm_ge2, hCe3]
    simpa [u, w] using hfinal
  · push_neg at hsbig
    -- now s < 10d
    by_cases hfar : κ * eps ^ 2 ≤ ‖c - 1‖
    · -- far c
      let t : ℝ := (1 - eps ^ 2) * ‖c - 1‖ ^ 2 / (4 * eps ^ 2)
      have ht_nonneg : 0 ≤ t := by
        unfold t
        have h1 : 0 ≤ (1 - eps ^ 2) * ‖c - 1‖ ^ 2 := mul_nonneg hfac_nonneg (sq_nonneg _)
        have h2 : 0 < 4 * eps ^ 2 := by positivity
        exact div_nonneg h1 h2.le
      have ht_ge : 15 * κ ^ 2 * eps ^ 2 / 64 ≤ t := by
        unfold t
        have hc1sq : κ ^ 2 * eps ^ 4 ≤ ‖c - 1‖ ^ 2 := by
          have hnn : 0 ≤ κ * eps ^ 2 := mul_nonneg hκ_pos.le (sq_nonneg eps)
          have hpow := pow_le_pow_left₀ hnn hfar 2
          calc κ ^ 2 * eps ^ 4 = (κ * eps ^ 2) ^ 2 := by ring
            _ ≤ ‖c - 1‖ ^ 2 := hpow
        have hfac_ge : (15/16 : ℝ) ≤ 1 - eps ^ 2 := by
          have heps2le16 : eps ^ 2 ≤ 1/16 := by nlinarith only [heps0, hepsle]
          linarith only [heps2le16]
        have hprod : (15/16 : ℝ) * (κ ^ 2 * eps ^ 4) ≤ (1 - eps ^ 2) * ‖c - 1‖ ^ 2 := by
          have hleft : (15 / 16 : ℝ) * (κ ^ 2 * eps ^ 4) ≤ (1 - eps ^ 2) * (κ ^ 2 * eps ^ 4) :=
            mul_le_mul_of_nonneg_right hfac_ge (by positivity)
          have hright : κ ^ 2 * eps ^ 4 ≤ ‖c - 1‖ ^ 2 := hc1sq
          have hfacn : 0 ≤ 1 - eps ^ 2 := hfac_nonneg
          nlinarith only [hleft, hright, hfacn]
        have hdenpos : 0 < 4 * eps ^ 2 := by positivity
        rw [le_div_iff₀ hdenpos]
        calc (15 * κ ^ 2 * eps ^ 2 / 64) * (4 * eps ^ 2)
            = (15 / 16 : ℝ) * (κ ^ 2 * eps ^ 4) := by ring
          _ ≤ (1 - eps ^ 2) * ‖c - 1‖ ^ 2 := hprod
      have hEu_t : Eu ^ 2 = 8 * d ^ 2 * (1 + t) := by
        rw [hEu_sq]
        unfold t d
        field_simp [heps0.ne']
        ring
      have hEu_sqrt_ge : 2 * Real.sqrt 2 * d * Real.sqrt (1 + t) ≤ Eu := by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqrt1t : (Real.sqrt (1 + t)) ^ 2 = 1 + t := Real.sq_sqrt (by linarith only [ht_nonneg])
        have hsqL : (2 * Real.sqrt 2 * d * Real.sqrt (1 + t)) ^ 2 = 8 * d ^ 2 * (1 + t) := by
          calc (2 * Real.sqrt 2 * d * Real.sqrt (1 + t)) ^ 2
              = 4 * ((Real.sqrt 2) ^ 2) * d ^ 2 * ((Real.sqrt (1 + t)) ^ 2) := by ring
            _ = 8 * d ^ 2 * (1 + t) := by rw [hsqrt2sq, hsqrt1t]; ring
        rw [hsqL, hEu_t]
      have hnorm_Eu : f2 * Eu ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
        have h := le_trans (mul_le_mul_of_nonneg_left hRuRw_sum hf2_pos.le) hnorm_ge_f2
        simpa [Eu] using h
      by_cases ht1 : t ≤ 1
      · have hsqrt_ge : 1 + t / 4 ≤ Real.sqrt (1 + t) :=
          sqrt_one_add_ge_quarter ht_nonneg ht1
        have hEu_ge : 2 * Real.sqrt 2 * d + f2⁻¹ * CfarB * eps ^ 3 ≤ Eu := by
          -- f2 * (2 sqrt2 d * (t/4)) ≥ CfarB * eps^3
          have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ 2 * Real.sqrt 2 * d)
          have hterm : CfarB * eps ^ 3 ≤ f2 * (2 * Real.sqrt 2 * d * (t / 4)) := by
            unfold CfarB
            have ht_expr : (15 * κ ^ 2 / 256) * eps ^ 2 ≤ t / 4 := by
              have := ht_ge
              linarith only [this]
            have hd : aLo * eps ≤ d := by
              have := mul_le_mul_of_nonneg_right ha_ge_aLo heps0.le
              simpa [d] using this
            have hmul1 : (aLo * eps) * ((15 * κ ^ 2 / 256) * eps ^ 2) ≤ d * (t / 4) := by
              exact mul_le_mul hd ht_expr (by positivity) hd0.le
            have hfac1 : 0 ≤ f2 * (2 * Real.sqrt 2) := by positivity
            have hmm := mul_le_mul_of_nonneg_left hmul1 hfac1
            calc f2 * (2 * Real.sqrt 2) * (15 * κ ^ 2 / 256) * aLo * eps ^ 3
                = (f2 * (2 * Real.sqrt 2)) * ((aLo * eps) * ((15 * κ ^ 2 / 256) * eps ^ 2)) := by ring
              _ ≤ (f2 * (2 * Real.sqrt 2)) * (d * (t / 4)) := hmm
              _ = f2 * (2 * Real.sqrt 2 * d * (t / 4)) := by ring
          have hdecomp : 2 * Real.sqrt 2 * d + f2⁻¹ * CfarB * eps ^ 3
              ≤ 2 * Real.sqrt 2 * d + 2 * Real.sqrt 2 * d * (t / 4) := by
            have hf2pos := hf2_pos
            have h1 : f2⁻¹ * CfarB * eps ^ 3 ≤ 2 * Real.sqrt 2 * d * (t / 4) := by
              have hmul2 := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hf2_pos.le)
              field_simp [hf2_pos.ne'] at hmul2 ⊢
              linarith only [hmul2]
            linarith only [h1]
          have hEq : 2 * Real.sqrt 2 * d + 2 * Real.sqrt 2 * d * (t / 4)
              = 2 * Real.sqrt 2 * d * (1 + t / 4) := by ring
          nlinarith only [hmul, hEu_sqrt_ge, hdecomp, hEq]
        have hnorm_final : (2:ℝ) ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * eps ^ 3
            ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
          have h1 : f2 * (2 * Real.sqrt 2 * d) + C * eps ^ 3 ≤ f2 * Eu := by
            have hC_le' := hC_le_far
            have hC_e : C * eps ^ 3 ≤ CfarB * eps ^ 3 :=
              mul_le_mul_of_nonneg_right hC_le' (by positivity)
            have hmulE := mul_le_mul_of_nonneg_left hEu_ge hf2_pos.le
            have hsimp : f2 * (2 * Real.sqrt 2 * d + f2⁻¹ * CfarB * eps ^ 3)
                = f2 * (2 * Real.sqrt 2 * d) + CfarB * eps ^ 3 := by
              field_simp [hf2_pos.ne']
            linarith only [hmulE, hsimp, hC_e]
          have h2 := le_trans h1 hnorm_Eu
          have hbaseeq : (2:ℝ) ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
              = f2 * (2 * Real.sqrt 2 * d) := by
            have hdd : d = hA q.toReal eps * eps := rfl
            rw [hdd, ← hf2base]
          rw [hbaseeq]; exact h2
        simpa [u, w] using hnorm_final
      · -- t > 1, huge
        have htbig : 1 < t := lt_of_not_ge ht1
        have hsqrt_ge : (5/4 : ℝ) ≤ Real.sqrt (1 + t) := by
          have hle : Real.sqrt 2 ≤ Real.sqrt (1 + t) := by
            apply Real.sqrt_le_sqrt; linarith only [htbig]
          have hsqrt2_ge : (5/4 : ℝ) ≤ Real.sqrt 2 := by
            have hsq : (5/4 : ℝ) ^ 2 ≤ 2 := by norm_num
            have h := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 5/4) (by norm_num : (0:ℝ) ≤ 2)).mpr hsq
            exact h
          linarith only [hle, hsqrt2_ge]
        have hnorm_final : (2:ℝ) ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * eps ^ 3
            ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
          have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ 2 * Real.sqrt 2 * d)
          have hEu_ge2 : 2 * Real.sqrt 2 * d * (5/4) ≤ Eu := le_trans hmul hEu_sqrt_ge
          have hEu_ge : 2 * Real.sqrt 2 * d + f2⁻¹ * CfarB * eps ^ 3 ≤ Eu := by
            have hd : aLo * eps ≤ d := by
              have := mul_le_mul_of_nonneg_right ha_ge_aLo heps0.le
              simpa [d] using this
            have heps_le : eps ^ 3 ≤ eps := by nlinarith only [heps0, heps2le]
            have hterm : CfarB * eps ^ 3 ≤ (1/4 : ℝ) * f2 * (2 * Real.sqrt 2 * d) := by
              unfold CfarB
              have hcoef : 15 * κ ^ 2 / 256 ≤ 1 / 4 := by
                have hk2 : κ ^ 2 ≤ 1 := by nlinarith only [hκ_pos, hκ_le1]
                nlinarith only [hk2]
              have h1 : f2 * (2 * Real.sqrt 2) * (15 * κ ^ 2 / 256) * aLo * eps ^ 3
                  ≤ (15 * κ ^ 2 / 256) * (f2 * (2 * Real.sqrt 2) * aLo * eps) := by
                have hnn : 0 ≤ (15 * κ ^ 2 / 256) * (f2 * (2 * Real.sqrt 2) * aLo) := by positivity
                have hm := mul_le_mul_of_nonneg_left heps_le hnn
                nlinarith only [hm]
              have h2 : (15 * κ ^ 2 / 256) * (f2 * (2 * Real.sqrt 2) * aLo * eps)
                  ≤ (15 * κ ^ 2 / 256) * (f2 * (2 * Real.sqrt 2) * d) := by
                have hd2 : f2 * (2 * Real.sqrt 2) * (aLo * eps)
                    ≤ f2 * (2 * Real.sqrt 2) * d :=
                  mul_le_mul_of_nonneg_left hd (by positivity)
                simpa only [mul_assoc, mul_left_comm, mul_comm] using
                  mul_le_mul_of_nonneg_left hd2 (by positivity : (0:ℝ) ≤ 15 * κ ^ 2 / 256)
              have h3 : (15 * κ ^ 2 / 256) * (f2 * (2 * Real.sqrt 2) * d)
                  ≤ (1/4) * (f2 * (2 * Real.sqrt 2) * d) := by
                have hpos : 0 ≤ f2 * (2 * Real.sqrt 2) * d := by positivity
                nlinarith only [hcoef, hpos]
              calc f2 * (2 * Real.sqrt 2) * (15 * κ ^ 2 / 256) * aLo * eps ^ 3
                  = f2 * (2 * Real.sqrt 2) * (15 * κ ^ 2 / 256) * aLo * eps ^ 3 := rfl
                _ ≤ _ := h1
                _ ≤ _ := h2
                _ ≤ (1/4) * (f2 * (2 * Real.sqrt 2) * d) := h3
                _ = (1/4) * f2 * (2 * Real.sqrt 2 * d) := by ring
            have hleadd : 2 * Real.sqrt 2 * d + f2⁻¹ * CfarB * eps ^ 3
                ≤ 2 * Real.sqrt 2 * d + f2⁻¹ * ((1/4) * f2 * (2 * Real.sqrt 2 * d)) := by
              have hm2 := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hf2_pos.le)
              nlinarith only [hm2]
            have heq : 2 * Real.sqrt 2 * d + f2⁻¹ * ((1/4) * f2 * (2 * Real.sqrt 2 * d))
                = 2 * Real.sqrt 2 * d * (5/4) := by
              field_simp [hf2_pos.ne']; ring
            linarith only [hEu_ge2, hleadd, heq]
          have h1 : f2 * (2 * Real.sqrt 2 * d) + C * eps ^ 3 ≤ f2 * Eu := by
            have hC_le' := hC_le_far
            have hC_e : C * eps ^ 3 ≤ CfarB * eps ^ 3 :=
              mul_le_mul_of_nonneg_right hC_le' (by positivity)
            have hmulE := mul_le_mul_of_nonneg_left hEu_ge hf2_pos.le
            have hsimp : f2 * (2 * Real.sqrt 2 * d + f2⁻¹ * CfarB * eps ^ 3)
                = f2 * (2 * Real.sqrt 2 * d) + CfarB * eps ^ 3 := by
              field_simp [hf2_pos.ne']
            linarith only [hmulE, hsimp, hC_e]
          have h2 := le_trans h1 hnorm_Eu
          have hbaseeq : (2:ℝ) ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
              = f2 * (2 * Real.sqrt 2 * d) := by
            have hdd : d = hA q.toReal eps * eps := rfl
            rw [hdd, ← hf2base]
          rw [hbaseeq]; exact h2
        simpa [u, w] using hnorm_final
    · -- near c, s < 10d
      have hnear : ‖c - 1‖ < κ * eps ^ 2 := lt_of_not_ge hfar
      set rad := ‖z (i2 hn)‖
      have hrad_ge_a : a ≤ rad := by
        have h := hcaseB
        linarith only [h, hAcq.le]
      have hrad_pos : 0 < rad := lt_of_lt_of_le ha0 hrad_ge_a
      have hz2ne : z (i2 hn) ≠ 0 := norm_pos_iff.mp hrad_pos
      obtain ⟨σ, hz0eq, hz1eq, hrad_eq⟩ :=
        span_param_norm hn q eps hspan hunit heqnorm hz2ne hq1
      have hcq_rad_le : hCq q.toReal - rad ≤ δ / 2 := by
        have h := hcaseB
        have hδeq : δ = hCq q.toReal - a := rfl
        linarith only [h, hδeq]
      have hsig_abs_le1 : |σ| ≤ 1 := by
        by_contra h
        have hge : 1 ≤ |σ| := le_of_not_ge h
        have hgap := hRgap σ hge
        have hrad_le : rad ≤ hCq q.toReal - gR := by
          change ‖z (i2 hn)‖ ≤ hCq q.toReal - gR
          rw [hrad_eq]; exact hgap
        -- cδ2 eps² ≤ gR/2 from eps≤δg
        have hepsδg2 : eps ≤ Real.sqrt (gR / (2 * cδ2)) := hepsδg
        have hsqle : eps ^ 2 ≤ gR / (2 * cδ2) := by
          have h1 : 0 ≤ eps := heps0.le
          have h2 : eps ≤ Real.sqrt (gR / (2 * cδ2)) := hepsδg2
          have hsq := pow_le_pow_left₀ h1 h2 2
          rw [Real.sq_sqrt (by positivity)] at hsq
          exact hsq
        have hcδ2eps : cδ2 * eps ^ 2 ≤ gR / 2 := by
          have := mul_le_mul_of_nonneg_left hsqle hcδ2.le
          field_simp [hcδ2.ne'] at this
          linarith only [this]
        have hδhalf : δ / 2 ≤ (cδ2 * eps ^ 2) / 2 := by
          have := hδhigh
          linarith only [this]
        linarith only [hcq_rad_le, hrad_le, hδhalf, hcδ2eps, hgR]
      have hσsq_le : σ ^ 2 ≤ Kσ * eps ^ 2 := by
        have hrb := hRb σ hsig_abs_le1
        have hcr_le : cR1 * σ ^ 2 ≤ hCq q.toReal - rad := by
          have hEq : hR q.toReal σ = rad := hrad_eq.symm
          have h1 := hrb.1
          rwa [hEq] at h1
        have hδhb := hδhigh
        have h1 : σ ^ 2 ≤ (cδ2 * eps ^ 2 / 2) / cR1 := by
          have hposden : 0 < 2 * cR1 := by positivity
          have h2 : 2 * (cR1 * σ ^ 2) ≤ cδ2 * eps ^ 2 := by
            nlinarith only [hcr_le, hcq_rad_le, hδhb]
          have h3 : 2 * cR1 * σ ^ 2 ≤ cδ2 * eps ^ 2 := by nlinarith only [h2]
          rw [div_eq_mul_inv]
          have : σ ^ 2 ≤ (cδ2 * eps ^ 2) / (2 * cR1) := by
            rw [le_div_iff₀ hposden]; linarith only [h3]
          calc σ ^ 2 ≤ (cδ2 * eps ^ 2) / (2 * cR1) := this
            _ = (cδ2 * eps ^ 2 / 2) / cR1 := by ring
        have h2 : (cδ2 * eps ^ 2 / 2) / cR1 = Kσ * eps ^ 2 := by
          unfold Kσ; ring
        rw [h2] at h1; exact h1
      have hσ_abs_le : |σ| ≤ Cσ * eps := by
        have hCeps : 0 ≤ Cσ * eps := by positivity
        have hsq2 : |σ| ^ 2 ≤ (Cσ * eps) ^ 2 := by
          rw [sq_abs]
          have hC : Kσ ≤ Cσ ^ 2 := by
            unfold Cσ
            nlinarith only [hKσ_pos]
          calc σ ^ 2 ≤ Kσ * eps ^ 2 := hσsq_le
            _ ≤ Cσ ^ 2 * eps ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg eps)
            _ = (Cσ * eps) ^ 2 := by ring
        have h := sq_le_sq.mp hsq2
        rw [abs_of_nonneg (abs_nonneg σ), abs_of_nonneg hCeps] at h
        exact h
      -- coordinate equalities for determinant
      have hxm0c : xm n hn q eps (i0 hn) = ((a * (1 - eps) : ℝ) : ℂ) := by
        rw [xm, vec3_i0]
      have hxm1c : xm n hn q eps (i1 hn) = ((a * (1 + eps) : ℝ) : ℂ) := by
        rw [xm, vec3_i1]
      have hxp0c : xp n hn q eps (i0 hn) = ((a * (1 + eps) : ℝ) : ℂ) := by
        rw [xp, vec3_i0]
      have hxp1c : xp n hn q eps (i1 hn) = ((a * (1 - eps) : ℝ) : ℂ) := by
        rw [xp, vec3_i1]
      have hu0eq : u (i0 hn) = z (i2 hn) * (1 + (σ : ℂ) * Complex.I)
          - ((a * (1 - eps) : ℝ) : ℂ) := by
        change z (i0 hn) - xm n hn q eps (i0 hn) = _
        rw [hz0eq, hxm0c]
      have hu1eq : u (i1 hn) = z (i2 hn) * (1 - (σ : ℂ) * Complex.I)
          - ((a * (1 + eps) : ℝ) : ℂ) := by
        change z (i1 hn) - xm n hn q eps (i1 hn) = _
        rw [hz1eq, hxm1c]
      have hw0eq : w (i0 hn) = c * ((a * (1 + eps) : ℝ) : ℂ)
          - z (i2 hn) * (1 + (σ : ℂ) * Complex.I) := by
        change c * xp n hn q eps (i0 hn) - z (i0 hn) = _
        rw [hxp0c, hz0eq]
      have hw1eq : w (i1 hn) = c * ((a * (1 - eps) : ℝ) : ℂ)
          - z (i2 hn) * (1 - (σ : ℂ) * Complex.I) := by
        change c * xp n hn q eps (i1 hn) - z (i1 hn) = _
        rw [hxp1c, hz1eq]
      have hdet_comp : u (i0 hn) * w (i1 hn) - u (i1 hn) * w (i0 hn)
          = -4 * (a : ℂ) * eps * (z (i2 hn) - a)
            + 2 * (a : ℂ) * (c - 1)
              * (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn)
                + Complex.I * σ * z (i2 hn)) := by
        rw [hu0eq, hu1eq, hw0eq, hw1eq]
        exact det_span_formula a eps σ c (z (i2 hn))
      -- lower bound on det norm
      set detval := u (i0 hn) * w (i1 hn) - u (i1 hn) * w (i0 hn)
      have hdet_lower : d * δ ≤ ‖detval‖ := by
        have hLnorm : ‖-4 * (a : ℂ) * eps * (z (i2 hn) - a)‖
            = 4 * a * eps * ‖z (i2 hn) - a‖ := by
          rw [norm_mul, norm_mul, norm_mul]
          have h1 : ‖(-4 : ℂ)‖ = 4 := by norm_num
          have h2 : ‖(a : ℂ)‖ = a := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0.le]
          have h3 : ‖(eps : ℂ)‖ = eps := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos heps0]
          rw [h1, h2, h3]
          first | done | ring
        have hLge : 2 * d * δ ≤ ‖-4 * (a : ℂ) * eps * (z (i2 hn) - a)‖ := by
          rw [hLnorm]
          have hrad_diff : ‖z (i2 hn) - a‖ ≥ rad - a := by
            have h := abs_norm_sub_norm_le (z (i2 hn)) ((a:ℝ):ℂ)
            have han : ‖((a:ℝ):ℂ)‖ = a := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0.le]
            rw [han] at h
            have hsym : |rad - a| = rad - a := abs_of_nonneg (by linarith only [hrad_ge_a])
            simpa [rad, hsym] using h
          have hra : δ / 2 ≤ rad - a := by
            have h := hcaseB
            have hδeq : δ = hCq q.toReal - a := rfl
            linarith only [h, hδeq]
          have hcoef : 0 ≤ 4 * a * eps := by positivity
          have := mul_le_mul_of_nonneg_left (le_trans hra hrad_diff) hcoef
          have hleft : 4 * a * eps * (δ / 2) = 2 * d * δ := by
            simp only [d]; ring
          nlinarith only [this, hleft]
        have hEbound : ‖2 * (a : ℂ) * (c - 1)
              * (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn) + Complex.I * σ * z (i2 hn))‖
            ≤ d * δ := by
          have hnorm_a : ‖(a : ℂ)‖ = a := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0.le]
          have hnorm_bracket : ‖eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn)
                + Complex.I * σ * z (i2 hn)‖
              ≤ eps * (3 + Cσ) := by
            have h1 : ‖eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn)‖
                ≤ eps * (2 * a + rad) := by
              have hsub : eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn)
                  = eps * (((2 * a : ℝ) : ℂ) - z (i2 hn)) := by ring
              rw [hsub, norm_mul]
              have hepsnorm : ‖(eps : ℂ)‖ = eps := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos heps0]
              rw [hepsnorm]
              apply mul_le_mul_of_nonneg_left _ heps0.le
              have htri := norm_sub_le (((2 * a : ℝ) : ℂ)) (z (i2 hn))
              have hnorm2a : ‖((2 * a : ℝ) : ℂ)‖ = 2 * a := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              rw [hnorm2a] at htri
              simpa [rad] using htri
            have h2 : ‖Complex.I * σ * z (i2 hn)‖ = |σ| * rad := by
              rw [norm_mul, norm_mul]
              have hI : ‖Complex.I‖ = 1 := by norm_num
              have hσ : ‖(σ : ℂ)‖ = |σ| := by
                rw [Complex.norm_real, Real.norm_eq_abs]
              rw [hI, hσ, one_mul]
            have htri := norm_add_le (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn))
              (Complex.I * σ * z (i2 hn))
            rw [h2] at htri
            have hrad_le_cq : rad ≤ hCq q.toReal := by
              change ‖z (i2 hn)‖ ≤ hCq q.toReal
              rw [hrad_eq]; exact hR_le_hCq hq1
            have ha_le : a ≤ 1 := by linarith only [hAcq, hcq_lt1]
            have hrad_le1 : rad ≤ 1 := by linarith only [hrad_le_cq, hcq_lt1]
            have hσrad : |σ| * rad ≤ (Cσ * eps) * 1 := by
              apply mul_le_mul hσ_abs_le hrad_le1 (norm_nonneg _) (by positivity)
            have hsumle : eps * (2 * a + rad) + |σ| * rad ≤ eps * 3 + Cσ * eps := by
              have h2a : 2 * a + rad ≤ 3 := by linarith only [ha_le, hrad_le1]
              have h1' : eps * (2 * a + rad) ≤ eps * 3 :=
                mul_le_mul_of_nonneg_left h2a heps0.le
              linarith only [h1', hσrad, htri]
            have hsumle' : eps * (2 * a + rad) + |σ| * rad ≤ eps * (3 + Cσ) := by
              calc eps * (2 * a + rad) + |σ| * rad ≤ eps * 3 + Cσ * eps := hsumle
                _ = eps * (3 + Cσ) := by ring
            have htri2 : ‖eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn)
                  + Complex.I * σ * z (i2 hn)‖ ≤ eps * (2 * a + rad) + |σ| * rad := by
              calc _ ≤ ‖eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn)‖ + |σ| * rad := htri
                _ ≤ eps * (2 * a + rad) + |σ| * rad := by linarith only [h1]
            exact le_trans htri2 hsumle' 
          have h1 : ‖2 * (a : ℂ) * (c - 1)‖ = 2 * a * ‖c - 1‖ := by
            rw [norm_mul, norm_mul]
            have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
            rw [h2, hnorm_a]
          have hmul := mul_le_mul h1.le hnorm_bracket (norm_nonneg _) (by positivity)
          rw [h1] at hmul
          have hnear2 : 2 * a * ‖c - 1‖ * (eps * (3 + Cσ))
              ≤ 2 * a * (κ * eps ^ 2) * (eps * (3 + Cσ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left hnear.le (by positivity)
          have hκbound : 2 * a * (κ * eps ^ 2) * (eps * (3 + Cσ))
              ≤ 2 * a * (κ * eps ^ 2) * (eps * (3 + Cσ)) := le_rfl
          have h2 : a * (cδ1 * eps ^ 3) ≤ d * δ := by
            have hdδ : d * δ = a * eps * δ := rfl
            have hδlow' : a * (cδ1 * eps ^ 2) ≤ a * δ :=
              mul_le_mul_of_nonneg_left hδlow ha0.le
            have hmul2 := mul_le_mul_of_nonneg_left hδlow' heps0.le
            have heq : a * (cδ1 * eps ^ 2) * eps = a * (cδ1 * eps ^ 3) := by ring
            have heq2 : a * δ * eps = d * δ := by simp only [d]; ring
            linarith only [hmul2, heq, heq2]
          have hκle : 2 * (κ * (3 + Cσ)) ≤ cδ1 := by
            have h1κ := hκ_det
            have hden : 0 < 2 * (3 + Cσ) := by positivity
            have := (le_div_iff₀ hden).mp h1κ
            -- κ * (2*(3+Cσ)) ≤ cδ1
            nlinarith only [this]
          have hbound1 : 2 * a * (κ * eps ^ 2) * (eps * (3 + Cσ)) = a * (2 * κ * (3 + Cσ)) * eps ^ 3 := by ring
          have hfinal1 : 2 * a * (κ * eps ^ 2) * (eps * (3 + Cσ)) ≤ a * (cδ1 * eps ^ 3) := by
            rw [hbound1]
            have hcoef : 2 * κ * (3 + Cσ) ≤ cδ1 := by nlinarith only [hκle]
            have h := mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ a * eps ^ 3)
            nlinarith only [h]
          have hnormEeq : ‖2 * (a : ℂ) * (c - 1)
                * (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn) + Complex.I * σ * z (i2 hn))‖
              = ‖2 * (a : ℂ) * (c - 1)‖
                * ‖eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn) + Complex.I * σ * z (i2 hn)‖ := norm_mul _ _
          rw [hnormEeq, h1]
          linarith only [hmul, hnear2, hfinal1, h2]
        have htri := norm_sub_le (-4 * (a : ℂ) * eps * (z (i2 hn) - a) + 2 * (a : ℂ) * (c - 1)
              * (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn) + Complex.I * σ * z (i2 hn)))
          (2 * (a : ℂ) * (c - 1) * (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn) + Complex.I * σ * z (i2 hn)))
        -- better use triangle: ‖L‖ ≤ ‖L+E‖+‖E‖
        have htri2 : ‖-4 * (a : ℂ) * eps * (z (i2 hn) - a)‖
            ≤ ‖detval‖ + ‖2 * (a : ℂ) * (c - 1)
              * (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn) + Complex.I * σ * z (i2 hn))‖ := by
          have h := norm_sub_le detval
            (2 * (a : ℂ) * (c - 1) * (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn) + Complex.I * σ * z (i2 hn)))
          have hdet_sub : detval - 2 * (a : ℂ) * (c - 1)
              * (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn) + Complex.I * σ * z (i2 hn))
              = -4 * (a : ℂ) * eps * (z (i2 hn) - a) := by
            rw [show detval = -4 * (a : ℂ) * eps * (z (i2 hn) - a)
              + 2 * (a : ℂ) * (c - 1) * (eps * ((2 * a : ℝ) : ℂ) - eps * z (i2 hn)
                + Complex.I * σ * z (i2 hn)) from hdet_comp]
            ring
          rw [hdet_sub] at h
          exact h
        linarith only [hLge, hEbound, htri2]
      -- apply Hilbert determinant bound
      have hsM : Real.sqrt (‖u (i0 hn)‖ ^ 2 + ‖u (i1 hn)‖ ^ 2)
          + Real.sqrt (‖w (i0 hn)‖ ^ 2 + ‖w (i1 hn)‖ ^ 2) ≤ 10 * d := by
        have h := le_of_lt hsbig
        simpa [s, Ru, Rw] using h
      have hH := hilbert_det_lower (M := 10 * d) (by positivity) hsM
      have hEu_le_s : Eu ≤ s := by
        have : Eu ≤ Ru + Rw := hRuRw_sum
        simpa [s] using this
      have hEu_pos : 0 < Eu := lt_of_lt_of_le (by positivity : 0 < 2 * Real.sqrt 2 * d) hEu_ge_base
      have hsEu_pos : 0 < s + Eu := by linarith only [hEu_pos, hEu_le_s]
      have hEu_ge_base' : Eu ^ 2 ≥ 8 * d ^ 2 := by
        have hsq : (2 * Real.sqrt 2 * d) ^ 2 ≤ Eu ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) hEu_ge_base 2
        have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hd : (2 * Real.sqrt 2 * d) ^ 2 = 8 * d ^ 2 := by
          nlinarith only [hsqrt2sq]
        rwa [hd] at hsq
      have hEu_ge_base' : Eu ^ 2 ≥ 8 * d ^ 2 := by
        have hsq : (2 * Real.sqrt 2 * d) ^ 2 ≤ Eu ^ 2 :=
          pow_le_pow_left₀ (by positivity) hEu_ge_base 2
        have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hd : (2 * Real.sqrt 2 * d) ^ 2 = 8 * d ^ 2 := by
          nlinarith only [hsqrt2sq]
        rwa [hd] at hsq
      have hdiff : detval = u (i0 hn) * w (i1 hn) - u (i1 hn) * w (i0 hn) := rfl
      have hH := hilbert_det_lower (M := 10 * d) (by positivity) hsM
      -- hH uses exact det expression
      have hs_le10 : s ≤ 10 * d := le_of_lt hsbig
      have hsEu_pos : 0 < s + Eu := by
        have hEu_pos : 0 < Eu := lt_of_lt_of_le (by positivity : 0 < 2 * Real.sqrt 2 * d) hEu_ge_base
        linarith only [hEu_pos, hs_nonneg]
      have hEu_le_s : Eu ≤ s := by
        have : Eu ≤ Ru + Rw := hRuRw_sum
        simpa [s] using this
      have hsden_le : s + Eu ≤ 20 * d := by linarith only [hs_le10, hEu_le_s]
      have hH' : Eu ^ 2 + 4 * ‖detval‖ ^ 2 / (10 * d) ^ 2 ≤ s ^ 2 := by
        simpa [Eu, s, Ru, Rw, detval] using hH
      have hnum_ge : ‖detval‖ ^ 2 / (25 * d ^ 2) ≤ s ^ 2 - Eu ^ 2 := by
        have heq : 4 * ‖detval‖ ^ 2 / (10 * d) ^ 2 = ‖detval‖ ^ 2 / (25 * d ^ 2) := by
          have hdne : d ≠ 0 := hd0.ne'
          field_simp [hdne]; ring
        have hH'' := hH'
        rw [heq] at hH''
        linarith only [hH'']
      have hsdiff_ge : ‖detval‖ ^ 2 / (500 * d ^ 3) ≤ s - Eu := by
        have h1 : ‖detval‖ ^ 2 / (500 * d ^ 3) * (s + Eu) ≤ s ^ 2 - Eu ^ 2 := by
          have hlowmul : ‖detval‖ ^ 2 / (500 * d ^ 3) * (s + Eu)
              ≤ ‖detval‖ ^ 2 / (25 * d ^ 2) := by
            have hm := mul_le_mul_of_nonneg_left hsden_le (by positivity : 0 ≤ ‖detval‖ ^ 2 / (500 * d ^ 3))
            have heqL : ‖detval‖ ^ 2 / (500 * d ^ 3) * (20 * d) = ‖detval‖ ^ 2 / (25 * d ^ 2) := by
              have hdne : d ≠ 0 := hd0.ne'
              field_simp [hdne]; ring
            calc _ ≤ _ := hm
              _ = _ := heqL
          linarith only [hlowmul, hnum_ge]
        have hdenpos : 0 < s + Eu := hsEu_pos
        have hdiv := (le_div_iff₀ hdenpos).mpr h1
        have hdeq : (s ^ 2 - Eu ^ 2) / (s + Eu) = s - Eu := by
          field_simp [ne_of_gt hdenpos]; ring
        rwa [hdeq] at hdiv
      have hdet2_lower : (cδ1 ^ 2 * eps ^ 3) / 500
          ≤ ‖detval‖ ^ 2 / (500 * d ^ 3) := by
        have hdet_sq : (d * δ) ^ 2 ≤ ‖detval‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdet_lower 2
        have hδ_sq : cδ1 ^ 2 * eps ^ 4 ≤ δ ^ 2 := by
          have h0 : 0 ≤ cδ1 * eps ^ 2 := by positivity
          have hpow := pow_le_pow_left₀ h0 hδlow 2
          have heq : (cδ1 * eps ^ 2) ^ 2 = cδ1 ^ 2 * eps ^ 4 := by ring
          rwa [heq] at hpow
        have ha_le1 : a ≤ 1 := by linarith only [hAcq, hcq_lt1]
        have hd_le_eps : d ≤ eps := by
          simp only [d]; nlinarith only [ha0, ha_le1, heps0]
        have h1 : (cδ1 ^ 2 * eps ^ 3) / 500 ≤ δ ^ 2 / (500 * d) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity : 0 < 500 * d)]
          have hgoal : cδ1 ^ 2 * eps ^ 3 * d ≤ δ ^ 2 := by
            have hcpos : 0 ≤ cδ1 ^ 2 * eps ^ 3 := by positivity
            nlinarith only [hδ_sq, hd_le_eps, hcpos]
          nlinarith only [hgoal]
        have h2 : δ ^ 2 / (500 * d) = d ^ 2 * δ ^ 2 / (500 * d ^ 3) := by
          field_simp [hd0.ne']
          first | done | ring
        have h3 : d ^ 2 * δ ^ 2 / (500 * d ^ 3) ≤ ‖detval‖ ^ 2 / (500 * d ^ 3) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hdδ_sq : (d * δ) ^ 2 = d ^ 2 * δ ^ 2 := by ring
          rwa [← hdδ_sq]
        calc (cδ1 ^ 2 * eps ^ 3) / 500 ≤ δ ^ 2 / (500 * d) := h1
          _ = d ^ 2 * δ ^ 2 / (500 * d ^ 3) := h2
          _ ≤ ‖detval‖ ^ 2 / (500 * d ^ 3) := h3
      have hs_lower : Eu + (cδ1 ^ 2 * eps ^ 3) / 500 ≤ s := by
        linarith only [hsdiff_ge, hdet2_lower]
      have hfinal_norm : f2 * s ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ :=
        hnorm_ge_f2
      have hbase_eq : f2 * (2 * Real.sqrt 2 * d)
          = (2:ℝ) ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) := by
        have hdd : d = hA q.toReal eps * eps := rfl
        rw [hdd, hf2base]
      have hnorm_final : (2:ℝ) ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps)
          + C * eps ^ 3 ≤ ‖WithLp.toLp p u‖ + ‖WithLp.toLp p w‖ := by
        have hmul := mul_le_mul_of_nonneg_left hs_lower hf2_pos.le
        have hEu_part := mul_le_mul_of_nonneg_left hEu_ge_base hf2_pos.le
        have hC_le_det' : C ≤ f2 * cδ1 ^ 2 / 500 := by
          simpa [Cdet] using hC_le_det
        have hCterm : C * eps ^ 3 ≤ f2 * ((cδ1 ^ 2 * eps ^ 3) / 500) := by
          have := mul_le_mul_of_nonneg_right hC_le_det' (by positivity : 0 ≤ eps ^ 3)
          nlinarith only [this]
        have hsum : f2 * (2 * Real.sqrt 2 * d) + f2 * ((cδ1 ^ 2 * eps ^ 3) / 500)
            ≤ f2 * s := by
          have h := mul_le_mul_of_nonneg_left hs_lower hf2_pos.le
          nlinarith only [h, hEu_part]
        linarith only [hsum, hCterm, hbase_eq, hfinal_norm]
      simpa [u, w] using hnorm_final

namespace OMA.S_mo_199839_Proof

lemma cauchy_two {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  have hsq : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith only [sq_nonneg (a * d - b * c)]
  have hRnonneg : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by positivity
  have hRsq : (Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2)) ^ 2
      = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [← hRsq] at hsq
  exact le_of_sq_le_sq hsq hRnonneg

lemma euclid_triangle_sqrt {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2)
      ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have hca := cauchy_two ha hb hc hd
  have hLnonneg : 0 ≤ Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) := Real.sqrt_nonneg _
  have hRnonneg : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by positivity
  apply le_of_sq_le_sq _ hRnonneg
  rw [Real.sq_sqrt (by positivity)]
  have hsqL : a ^ 2 + b ^ 2 = (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
  have hsqR : c ^ 2 + d ^ 2 = (Real.sqrt (c ^ 2 + d ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
  nlinarith only [hca, hsqL, hsqR, Real.sqrt_nonneg (a^2+b^2), Real.sqrt_nonneg (c^2+d^2)]

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof


namespace OMA.S_mo_199839_Proof

lemma real_interval_deriv_bound {f f' : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hK : ∀ x ∈ Set.Icc a b, |f' x| ≤ K) :
    |f b - f a| ≤ K * (b - a) := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hcont : ContinuousOn f (Set.Icc a b) := by
      intro x hx
      exact (hf x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo a b) := by
      intro x hx
      exact (hf x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    have hcd := (hf c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
    have hKc := hK c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    have hmul : deriv f c * (b - a) = f b - f a := by
      rw [hslope]
      field_simp [ne_of_gt (sub_pos.mpr hlt)]
    have habs : |f b - f a| = |deriv f c| * (b - a) := by
      rw [← hmul, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    rw [habs, hcd]
    exact mul_le_mul_of_nonneg_right hKc (by linarith)
  · subst heq; simp

lemma complex_vec3_dist_le_of_deriv_bounds {n : ℕ} (hn : 3 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) {f0 f1 f2 f0' f1' f2' : ℝ → ℝ} {K0 K1 K2 : ℝ}
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hs : ∀ x ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt f0 (f0' x) x ∧ HasDerivAt f1 (f1' x) x ∧ HasDerivAt f2 (f2' x) x)
    (hbd : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |f0' x| ≤ K0 ∧ |f1' x| ≤ K1 ∧ |f2' x| ≤ K2)
    (s t : unitInterval) :
    dist (WithLp.toLp p (vec3 hn ((f0 (s:ℝ):ℝ):ℂ) ((f1 (s:ℝ):ℝ):ℂ) ((f2 (s:ℝ):ℝ):ℂ)))
        (WithLp.toLp p (vec3 hn ((f0 (t:ℝ):ℝ):ℂ) ((f1 (t:ℝ):ℝ):ℂ) ((f2 (t:ℝ):ℝ):ℂ)))
      ≤ ((K0 ^ p.toReal + K1 ^ p.toReal + K2 ^ p.toReal) ^ (1 / p.toReal))
        * |(s:ℝ) - (t:ℝ)| := by
  have hsub : WithLp.toLp p (vec3 hn ((f0 (s:ℝ):ℝ):ℂ) ((f1 (s:ℝ):ℝ):ℂ) ((f2 (s:ℝ):ℝ):ℂ))
      - WithLp.toLp p (vec3 hn ((f0 (t:ℝ):ℝ):ℂ) ((f1 (t:ℝ):ℝ):ℂ) ((f2 (t:ℝ):ℝ):ℂ))
      = WithLp.toLp p (vec3 hn
          ((((f0 (s:ℝ) - f0 (t:ℝ)) : ℝ) : ℂ))
          ((((f1 (s:ℝ) - f1 (t:ℝ)) : ℝ) : ℂ))
          ((((f2 (s:ℝ) - f2 (t:ℝ)) : ℝ) : ℂ))) := by
    have hz : vec3 hn ((f0 (s:ℝ):ℝ):ℂ) ((f1 (s:ℝ):ℝ):ℂ) ((f2 (s:ℝ):ℝ):ℂ)
        - vec3 hn ((f0 (t:ℝ):ℝ):ℂ) ((f1 (t:ℝ):ℝ):ℂ) ((f2 (t:ℝ):ℝ):ℂ)
        = vec3 hn ((((f0 (s:ℝ) - f0 (t:ℝ)) : ℝ) : ℂ))
            ((((f1 (s:ℝ) - f1 (t:ℝ)) : ℝ) : ℂ))
            ((((f2 (s:ℝ) - f2 (t:ℝ)) : ℝ) : ℂ)) := by
      funext i
      simp only [Pi.sub_apply, vec3]
      split_ifs <;> simp [Complex.ofReal_sub]
    rw [← WithLp.toLp_sub, hz]
  rw [dist_eq_norm, hsub, norm_toLp_fin_vec3 hn p hp0]
  have hcast : ∀ a : ℂ, ‖a‖ = ‖a‖ := fun _ => rfl
  have hrealnorm : ∀ x : ℝ, ‖((x : ℝ) : ℂ)‖ = |x| := by
    intro x; rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hrealnorm, hrealnorm, hrealnorm]
  have hval_bound : ∀ (f f' : ℝ → ℝ) (K : ℝ), 0 ≤ K →
      (∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f' x) x) →
      (∀ x ∈ Set.Icc (0:ℝ) 1, |f' x| ≤ K) →
      |f (s:ℝ) - f (t:ℝ)| ≤ K * |(s:ℝ) - (t:ℝ)| := by
    intro f f' K hK hfd hbdK
    rcases le_total (s:ℝ) (t:ℝ) with hst | hts
    · have h := real_interval_deriv_bound hst
        (fun x hx => hfd x ⟨le_trans s.2.1 hx.1, le_trans hx.2 t.2.2⟩)
        (fun x hx => hbdK x ⟨le_trans s.2.1 hx.1, le_trans hx.2 t.2.2⟩)
      have h' : |f (s:ℝ) - f (t:ℝ)| ≤ K * ((t:ℝ) - (s:ℝ)) := by
        rw [abs_sub_comm]; exact h
      calc |f (s:ℝ) - f (t:ℝ)| ≤ K * ((t:ℝ) - (s:ℝ)) := h'
        _ = K * |(s:ℝ) - (t:ℝ)| := by rw [abs_of_nonpos (sub_nonpos.mpr hst)]; ring
    · have h := real_interval_deriv_bound hts
        (fun x hx => hfd x ⟨le_trans t.2.1 hx.1, le_trans hx.2 s.2.2⟩)
        (fun x hx => hbdK x ⟨le_trans t.2.1 hx.1, le_trans hx.2 s.2.2⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact h
  have hb0 := hval_bound f0 f0' K0 hK0 (fun x hx => (hs x hx).1) (fun x hx => (hbd x hx).1)
  have hb1 := hval_bound f1 f1' K1 hK1 (fun x hx => (hs x hx).2.1) (fun x hx => (hbd x hx).2.1)
  have hb2 := hval_bound f2 f2' K2 hK2 (fun x hx => (hs x hx).2.2) (fun x hx => (hbd x hx).2.2)
  set δ := |(s:ℝ) - (t:ℝ)|
  have hδn : 0 ≤ δ := abs_nonneg _
  have hsum : |f0 (s:ℝ) - f0 (t:ℝ)| ^ p.toReal
      + |f1 (s:ℝ) - f1 (t:ℝ)| ^ p.toReal
      + |f2 (s:ℝ) - f2 (t:ℝ)| ^ p.toReal
      ≤ (K0 ^ p.toReal + K1 ^ p.toReal + K2 ^ p.toReal) * δ ^ p.toReal := by
    have h0 := Real.rpow_le_rpow (abs_nonneg _) hb0 hp0.le
    have h1 := Real.rpow_le_rpow (abs_nonneg _) hb1 hp0.le
    have h2 := Real.rpow_le_rpow (abs_nonneg _) hb2 hp0.le
    have hKδ0 : (K0 * δ) ^ p.toReal = K0 ^ p.toReal * δ ^ p.toReal :=
      Real.mul_rpow hK0 hδn
    have hKδ1 : (K1 * δ) ^ p.toReal = K1 ^ p.toReal * δ ^ p.toReal :=
      Real.mul_rpow hK1 hδn
    have hKδ2 : (K2 * δ) ^ p.toReal = K2 ^ p.toReal * δ ^ p.toReal :=
      Real.mul_rpow hK2 hδn
    rw [hKδ0] at h0; rw [hKδ1] at h1; rw [hKδ2] at h2
    nlinarith only [h0, h1, h2]
  have hstep := Real.rpow_le_rpow (by positivity) hsum (show 0 ≤ 1/p.toReal by positivity)
  have hleft : (|f0 (s:ℝ) - f0 (t:ℝ)| ^ p.toReal + |f1 (s:ℝ) - f1 (t:ℝ)| ^ p.toReal
        + |f2 (s:ℝ) - f2 (t:ℝ)| ^ p.toReal) ^ (1 / p.toReal)
      = (|f0 (s:ℝ) - f0 (t:ℝ)| ^ p.toReal + |f1 (s:ℝ) - f1 (t:ℝ)| ^ p.toReal
        + |f2 (s:ℝ) - f2 (t:ℝ)| ^ p.toReal) ^ (1 / p.toReal) := rfl
  have hRHS : ((K0 ^ p.toReal + K1 ^ p.toReal + K2 ^ p.toReal) * δ ^ p.toReal)
        ^ (1 / p.toReal)
      = (K0 ^ p.toReal + K1 ^ p.toReal + K2 ^ p.toReal) ^ (1 / p.toReal) * δ := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hδ : (δ ^ p.toReal) ^ (1 / p.toReal) = δ := by
      rw [← Real.rpow_mul hδn]
      have hm : p.toReal * (1 / p.toReal) = 1 := by field_simp
      rw [hm, Real.rpow_one]
    rw [hδ]
  rw [hRHS] at hstep
  simpa [δ] using hstep

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

noncomputable def hT (q s : ℝ) : ℝ := (1 + s) ^ q + (1 - s) ^ q
noncomputable def hTder (q s : ℝ) : ℝ := q * ((1 + s) ^ (q - 1) - (1 - s) ^ (q - 1))
noncomputable def hClt2 (q a : ℝ) : ℝ := 1 - a ^ q
noncomputable def rlt2 (q a s : ℝ) : ℝ := (hClt2 q a / hT q s) ^ (1 / q)
noncomputable def rgt2 (q a s : ℝ) : ℝ := (1 - a ^ q * hT q s) ^ (1 / q)

lemma hT_pos {q s : ℝ} (hq : 0 < q) (hs : |s| ≤ 1/4) : 0 < hT q s := by
  have h := abs_le.mp hs
  have h1 : 0 < 1 + s := by linarith only [h.1]
  have h2 : 0 < 1 - s := by linarith only [h.2]
  exact add_pos (Real.rpow_pos_of_pos h1 q) (Real.rpow_pos_of_pos h2 q)

lemma hT_pos' {q s : ℝ} (hq : 0 < q) (hs1 : -1 < s) (hs2 : s < 1) : 0 < hT q s := by
  unfold hT
  exact add_pos (Real.rpow_pos_of_pos (by linarith) q)
    (Real.rpow_pos_of_pos (by linarith) q)

lemma hT_hasDerivAt {q s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt (hT q) (hTder q s) s := by
  have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ q) (q * (1 + s) ^ (q - 1)) s :=
    hasDerivAt_one_add_rpow q s hs1
  have hinner : HasDerivAt (fun y : ℝ => 1 - y) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have houter : HasDerivAt (fun y : ℝ => y ^ q) (q * (1 - s) ^ (q - 1)) (1 - s) :=
    Real.hasDerivAt_rpow_const (x := 1 - s) (p := q) (Or.inl (ne_of_gt (by linarith : 0 < 1 - s)))
  have h2 := houter.comp s hinner
  have h2' : HasDerivAt (fun y : ℝ => (1 - y) ^ q) (-(q * (1 - s) ^ (q - 1))) s := by
    have hfun : (fun y : ℝ => (1 - y) ^ q) = ((fun y : ℝ => y ^ q) ∘ (fun y : ℝ => 1 - y)) := by
      funext y; rfl
    have hder : q * (1 - s) ^ (q - 1) * -1 = -(q * (1 - s) ^ (q - 1)) := by ring
    have h := h2.congr_deriv hder
    rwa [← hfun] at h
  have hsum := h1.add h2'
  have hsum' : HasDerivAt (fun y : ℝ => (1 + y) ^ q + (1 - y) ^ q)
      (q * (1 + s) ^ (q - 1) + -(q * (1 - s) ^ (q - 1))) s := by
    apply hsum.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (by intro y; simp [Pi.add_apply])
  have hT' : HasDerivAt (hT q) (q * (1 + s) ^ (q - 1) + -(q * (1 - s) ^ (q - 1))) s := by
    apply hsum'.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (by intro y; simp [hT])
  exact hT'.congr_deriv (by simp [hTder]; ring)

lemma hTder_bound {q : ℝ} (hq : 1 < q) (hq2 : q ≠ 2) :
    ∃ K > 0, ∀ s : ℝ, |s| ≤ 1/4 → |hTder q s| ≤ K * |s| := by
  have hqpos : 0 < q := by linarith
  obtain ⟨m0, hM0, hbounds⟩ := rpow_bounds_Icc (α := q - 2) (lo := 3/4) (hi := 5/4)
    (by norm_num) (by norm_num) (by norm_num) (sub_ne_zero.mpr hq2)
  let Kφ : ℝ := (q - 1) * (max ((3/4:ℝ)^(q-2)) ((5/4:ℝ)^(q-2)))
  have hKφ : 0 < Kφ := by
    have h1 : 0 < (q - 1) := by linarith
    have h2 : 0 < max ((3/4:ℝ)^(q-2)) ((5/4:ℝ)^(q-2)) := by
      apply lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<3/4) _) (le_max_left _ _)
    exact mul_pos h1 h2
  refine ⟨q * (2 * Kφ), by positivity, ?_⟩
  intro s hs
  have hsabs := abs_le.mp hs
  let φ : ℝ → ℝ := fun x => (1 + x) ^ (q - 1)
  have hφd : ∀ x ∈ Set.Icc (-|s|) |s|,
      HasDerivAt φ ((q - 1) * (1 + x) ^ (q - 2)) x := by
    intro x hx
    have hx1 : -1 < x := by
      nlinarith only [hx.1, abs_nonneg s, hs]
    have hbase := hasDerivAt_one_add_rpow (q - 1) x hx1
    have hder : (q - 1) * (1 + x) ^ (q - 1 - 1) = (q - 1) * (1 + x) ^ (q - 2) := by
      congr 2; ring
    have h' := hbase.congr_deriv hder
    simpa [φ] using h' 
  have hφbound : ∀ x ∈ Set.Icc (-|s|) |s|,
      |(q - 1) * (1 + x) ^ (q - 2)| ≤ Kφ := by
    intro x hx
    have hxabs : |x| ≤ 1/4 := by
      rw [abs_le]
      constructor <;> linarith only [hx.1, hx.2, hs, abs_nonneg s]
    have hxabs2 := abs_le.mp hxabs
    have hmem : 1 + x ∈ Set.Icc (3/4:ℝ) (5/4:ℝ) :=
      ⟨by linarith only [hxabs2.1], by linarith only [hxabs2.2]⟩
    have hb := hbounds (1 + x) hmem
    have hmax : (1 + x) ^ (q - 2) ≤ max ((3/4:ℝ)^(q-2)) ((5/4:ℝ)^(q-2)) := hb.2
    have h1 : 0 ≤ q - 1 := by linarith
    rw [abs_mul, abs_of_nonneg h1, abs_of_pos (Real.rpow_pos_of_pos (by linarith only [hxabs2.1] : (0:ℝ)<1+x) _)]
    exact mul_le_mul_of_nonneg_left hmax h1
  have hmain := real_interval_deriv_bound (by linarith [abs_nonneg s] : (-|s|) ≤ |s|) hφd hφbound
  have hdiff_eq : |φ |s| - φ (-|s|)| = |(1 + s) ^ (q - 1) - (1 - s) ^ (q - 1)| := by
    change |(1 + |s|) ^ (q - 1) - (1 + (-|s|)) ^ (q - 1)|
      = |(1 + s) ^ (q - 1) - (1 - s) ^ (q - 1)|
    rcases le_total 0 s with hs0 | hs0
    · have h1 : |s| = s := abs_of_nonneg hs0
      rw [h1]
      have heq : (1 + -s) = (1 - s) := by ring
      rw [heq]
    · have hsle : s ≤ 0 := hs0
      have h1 : |s| = -s := abs_of_nonpos hsle
      rw [h1]
      have heq1 : (1 + -s) = (1 - s) := by ring
      have heq2 : -(-s) = s := by ring
      rw [heq1, heq2, abs_sub_comm]
  rw [hdiff_eq] at hmain
  have hd : |s| - (-|s|) = 2 * |s| := by ring
  rw [hd] at hmain
  have hmul : |q * ((1 + s) ^ (q - 1) - (1 - s) ^ (q - 1))| ≤ q * |(1 + s) ^ (q - 1) - (1 - s) ^ (q - 1)| := by
    rw [abs_mul, abs_of_nonneg hqpos.le]
  have hKbound : q * |(1 + s) ^ (q - 1) - (1 - s) ^ (q - 1)|
      ≤ q * (Kφ * (2 * |s|)) := mul_le_mul_of_nonneg_left hmain hqpos.le
  have htarget : |hTder q s| ≤ q * (2 * Kφ) * |s| := by
    unfold hTder
    calc |q * ((1 + s) ^ (q - 1) - (1 - s) ^ (q - 1))|
        ≤ q * |(1 + s) ^ (q - 1) - (1 - s) ^ (q - 1)| := hmul
      _ ≤ q * (Kφ * (2 * |s|)) := hKbound
      _ = q * (2 * Kφ) * |s| := by ring
  exact htarget

namespace OMA.S_mo_199839_Proof

noncomputable def rlt2_deriv (q a s : ℝ) : ℝ :=
  (1 / q) * (hClt2 q a / hT q s) ^ (1 / q - 1)
    * (-(hClt2 q a) * hTder q s / (hT q s) ^ 2)

lemma rlt2_hasDerivAt {q a s : ℝ} (hq : 0 < q) (hCpos : 0 < hClt2 q a)
    (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt (rlt2 q a) (rlt2_deriv q a s) s := by
  have hTpos : 0 < hT q s := hT_pos' hq hs1 hs2
  have hTd := hT_hasDerivAt (q := q) hs1 hs2
  have hinv := hTd.inv (ne_of_gt hTpos)
  have hquot := hinv.const_mul (hClt2 q a)
  have hquot' : HasDerivAt (fun y : ℝ => hClt2 q a / hT q y)
      (-(hClt2 q a) * hTder q s / (hT q s) ^ 2) s := by
    have hfun : (fun y : ℝ => hClt2 q a / hT q y)
        = fun y : ℝ => hClt2 q a * (hT q y)⁻¹ := by funext y; rw [div_eq_mul_inv]
    have hd : hClt2 q a * (-hTder q s / hT q s ^ 2)
        = -(hClt2 q a) * hTder q s / (hT q s) ^ 2 := by ring
    have h := hquot.congr_deriv hd
    have h' : HasDerivAt (fun y : ℝ => hClt2 q a / hT q y)
        (-(hClt2 q a) * hTder q s / (hT q s)^2) s := by
      apply h.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall (by intro y; simp [div_eq_mul_inv])
    exact h' 
  have hbase_ne : hClt2 q a / hT q s ≠ 0 := ne_of_gt (div_pos hCpos hTpos)
  have hrp := hquot'.rpow_const (p := 1 / q) (Or.inl hbase_ne)
  have hfun : (fun y : ℝ => (hClt2 q a / hT q y) ^ (1 / q)) = rlt2 q a := rfl
  have hd : (-(hClt2 q a) * hTder q s / (hT q s) ^ 2)
        * (1 / q) * (hClt2 q a / hT q s) ^ (1 / q - 1)
      = rlt2_deriv q a s := by unfold rlt2_deriv; ring
  have h := hrp.congr_deriv hd
  rwa [hfun] at h

lemma rlt2_deriv_bound {q : ℝ} (hq : 1 < q) (hq2 : q ≠ 2) :
    ∃ K > 0, ∀ a s : ℝ, 0 < a → a < hCq q → |s| ≤ 1/4 →
      |deriv (rlt2 q a) s| ≤ K * |s| := by
  have hqpos : 0 < q := by linarith
  obtain ⟨KT, hKTpos, hKTbd⟩ := hTder_bound hq hq2
  let cT : ℝ := 2 * (3/4 : ℝ) ^ q
  let CT : ℝ := 2 * (5/4 : ℝ) ^ q
  have hcTpos : 0 < cT := by unfold cT; positivity
  have hCTpos : 0 < CT := by unfold CT; positivity
  have hT_bounds : ∀ s : ℝ, |s| ≤ 1/4 → cT ≤ hT q s ∧ hT q s ≤ CT := by
    intro s hs
    have hsabs := abs_le.mp hs
    have h1 : (3/4:ℝ) ≤ 1 + s := by linarith
    have h2 : (3/4:ℝ) ≤ 1 - s := by linarith
    have h3 : 1 + s ≤ (5/4:ℝ) := by linarith
    have h4 : 1 - s ≤ (5/4:ℝ) := by linarith
    unfold hT cT CT
    constructor
    · have := Real.rpow_le_rpow (by norm_num) h1 hqpos.le
      have := Real.rpow_le_rpow (by norm_num) h2 hqpos.le
      linarith only [this, ‹(3/4:ℝ) ^ q ≤ (1 + s) ^ q›]
    · have := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 1+s) h3 hqpos.le
      have := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 1-s) h4 hqpos.le
      linarith only [this, ‹(1 + s) ^ q ≤ (5/4:ℝ) ^ q›]
  have hC_bounds : ∀ a : ℝ, 0 < a → a < hCq q →
      (1/2 : ℝ) ≤ hClt2 q a ∧ hClt2 q a ≤ 1 := by
    intro a ha0 hlt
    have haq_lt : a ^ q < (hCq q) ^ q := Real.rpow_lt_rpow ha0.le hlt hqpos
    have hcqpow : (hCq q) ^ q = 1 / 3 := hCq_pow hqpos.ne'
    rw [hcqpow] at haq_lt
    have haq_nonneg : 0 ≤ a ^ q := Real.rpow_nonneg ha0.le q
    have haq_le1 : a ^ q ≤ 1 := by linarith
    unfold hClt2
    constructor <;> linarith only [haq_lt, haq_nonneg, haq_le1]
  let L : ℝ := (1/2 : ℝ) / CT
  let U : ℝ := (1 : ℝ) / cT
  have hLpos : 0 < L := by unfold L; positivity
  have hUpos : 0 < U := by unfold U; positivity
  have hLU : L ≤ U := by
    unfold L U
    rw [div_le_div_iff₀ hCTpos hcTpos]
    have : (1/2 : ℝ) * cT ≤ 1 * CT := by
      have h1 : (1/2 : ℝ) * cT ≤ cT := by linarith only [hcTpos]
      have h2 : cT ≤ CT := by
        unfold cT CT
        have hbase : (3/4:ℝ) ≤ 5/4 := by norm_num
        have hp := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3/4) hbase hqpos.le
        linarith only [hp]
      linarith only [h1, h2]
    linarith only [this]
  let MU : ℝ := max (L ^ (1/q - 1)) (U ^ (1/q - 1))
  have hMU_pos : 0 < MU := by
    have hres := rpow_bounds_Icc (α := 1/q - 1) (lo := L) (hi := U)
      hLpos hUpos hLU (by
        intro h; have : 1/q = 1 := by linarith
        have := congrArg (fun x => x * q) this
        field_simp [hqpos.ne'] at this
        linarith)
    exact hres.2.1
  have hbounds : ∀ x ∈ Set.Icc L U, x ^ (1/q - 1) ≤ MU := by
    intro x hx
    have hres := rpow_bounds_Icc (α := 1/q - 1) (lo := L) (hi := U)
      hLpos hUpos hLU (by
        intro h; have : 1/q = 1 := by linarith
        have := congrArg (fun x => x * q) this
        field_simp [hqpos.ne'] at this
        linarith)
    exact hres.2.2 x hx |>.2
  refine ⟨(1 / q) * MU * (1 / cT ^ 2) * KT, by positivity, ?_⟩
  intro a s ha0 hlt hs
  have hCbd := hC_bounds a ha0 hlt
  have hCpos : 0 < hClt2 q a := by linarith only [hCbd.1]
  have hTbd := hT_bounds s hs
  have hTpos : 0 < hT q s := lt_of_lt_of_le hcTpos hTbd.1
  have hs1 : -1 < s := by
    have := abs_le.mp hs; linarith only [this.1]
  have hs2 : s < 1 := by
    have := abs_le.mp hs; linarith only [this.2]
  have hder := (rlt2_hasDerivAt hqpos hCpos hs1 hs2).deriv
  have hratio_mem : hClt2 q a / hT q s ∈ Set.Icc L U := by
    constructor
    · unfold L
      rw [div_le_div_iff₀ hCTpos hTpos]
      nlinarith only [hCbd.1, hCbd.2, hTbd.1, hTbd.2, hTpos, hCpos, hCTpos]
    · unfold U
      rw [div_le_div_iff₀ hTpos hcTpos]
      nlinarith only [hCbd.1, hCbd.2, hTbd.1, hTbd.2, hTpos, hCpos, hcTpos]
  have hpowbd := hbounds (hClt2 q a / hT q s) hratio_mem
  have hTder_bd := hKTbd s hs
  have hT2ge : 1 / (hT q s)^2 ≤ 1 / cT ^ 2 := by
    have hc2 : 0 < cT ^ 2 := by positivity
    have hT2 : cT ^ 2 ≤ (hT q s)^2 := by
      have := pow_le_pow_left₀ hcTpos.le hTbd.1 2
      exact this
    exact one_div_le_one_div_of_le hc2 hT2
  have hTne : hT q s ≠ 0 := hTpos.ne'
  have hCabs_le1 : |hClt2 q a| ≤ 1 := by
    rw [abs_of_pos hCpos]; exact hCbd.2
  have hpow_pos : 0 < (hClt2 q a / hT q s) ^ (1 / q - 1) :=
    Real.rpow_pos_of_pos (div_pos hCpos hTpos) _
  have hpow_le : (hClt2 q a / hT q s) ^ (1 / q - 1) ≤ MU := by
    have := hbounds (hClt2 q a / hT q s) hratio_mem
    exact this
  have hTq2abs : |(hT q s) ^ 2| = (hT q s)^2 := abs_of_pos (by positivity)
  have hbound : |deriv (rlt2 q a) s| ≤ (1 / q) * MU * (1 / cT ^ 2) * (KT * |s|) := by
    rw [hder]
    change |(1 / q) * (hClt2 q a / hT q s) ^ (1 / q - 1)
      * (-(hClt2 q a) * hTder q s / (hT q s) ^ 2)| ≤ _
    simp only [abs_mul, abs_div, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/q),
      abs_of_pos hpow_pos, abs_of_pos hCpos, abs_of_pos hTpos,
      abs_of_pos (by positivity : (0:ℝ) < (hT q s)^2)]
    have hstep1 : (1 / q) * (hClt2 q a / hT q s) ^ (1 / q - 1)
        * (hClt2 q a * |hTder q s| / (hT q s)^2)
        ≤ (1 / q) * MU * (1 * |hTder q s| / (hT q s)^2) := by
      have hcoef1 : 0 ≤ (1/q) := by positivity
      have h1 : (hClt2 q a / hT q s) ^ (1/q - 1) * (hClt2 q a * |hTder q s| / (hT q s)^2)
          ≤ MU * (1 * |hTder q s| / (hT q s)^2) := by
        apply mul_le_mul hpow_le ?_ (by positivity) hMU_pos.le
        apply div_le_div_of_nonneg_right ?_ (by positivity)
        have hCT' : hClt2 q a * |hTder q s| ≤ |hTder q s| := by
          have hC_le1 : hClt2 q a ≤ 1 := by
            rw [← abs_of_pos hCpos]; exact hCabs_le1
          simpa using mul_le_mul_of_nonneg_right hC_le1 (abs_nonneg (hTder q s))
        simpa using hCT'
      calc (1/q) * (hClt2 q a / hT q s) ^ (1/q - 1)
            * (hClt2 q a * |hTder q s| / (hT q s)^2)
          = (1/q) * ((hClt2 q a / hT q s) ^ (1/q - 1)
              * (hClt2 q a * |hTder q s| / (hT q s)^2)) := by ring
        _ ≤ (1/q) * (MU * (1 * |hTder q s| / (hT q s)^2)) :=
            mul_le_mul_of_nonneg_left h1 hcoef1
        _ = (1 / q) * MU * (1 * |hTder q s| / (hT q s)^2) := by ring
    have hstep2 : (1/q) * MU * (1 * |hTder q s| / (hT q s)^2)
        ≤ (1/q) * MU * (1 / cT^2) * |hTder q s| := by
      have h1 : 1 * |hTder q s| / (hT q s)^2 ≤ (1 / cT^2) * |hTder q s| := by
        calc 1 * |hTder q s| / (hT q s)^2 = (1 / (hT q s)^2) * |hTder q s| := by ring
          _ ≤ (1 / cT^2) * |hTder q s| := mul_le_mul_of_nonneg_right hT2ge (abs_nonneg _)
      have hcoef2 : 0 ≤ (1/q) * MU := by positivity
      have hm := mul_le_mul_of_nonneg_left h1 hcoef2
      calc (1/q) * MU * (1 * |hTder q s| / (hT q s)^2)
          = ((1/q) * MU) * (1 * |hTder q s| / (hT q s)^2) := by ring
        _ ≤ ((1/q) * MU) * ((1 / cT^2) * |hTder q s|) := hm
        _ = (1/q) * MU * (1 / cT^2) * |hTder q s| := by ring
    have hfin := mul_le_mul_of_nonneg_left hTder_bd
      (by positivity : 0 ≤ (1/q) * MU * (1 / cT^2))
    have hstep3 : (1/q) * MU * (1 / cT^2) * |hTder q s|
        ≤ (1/q) * MU * (1 / cT^2) * (KT * |s|) := by
      simpa [mul_assoc] using hfin
    linarith only [hstep1, hstep2, hstep3]
  calc |deriv (rlt2 q a) s| ≤ (1 / q) * MU * (1 / cT ^ 2) * (KT * |s|) := hbound
    _ = (1 / q) * MU * (1 / cT ^ 2) * KT * |s| := by ring

namespace OMA.S_mo_199839_Proof

lemma hT_eq_hS_sub_one (q eps : ℝ) : hT q eps = hS q eps - 1 := by
  unfold hT hS; ring

lemma hClt2_eq {q eps : ℝ} (hq : 1 < q) (hq0 : q ≠ 0) (heps : |eps| ≤ 1/4) :
    hClt2 q (hA q eps) = hA q eps ^ q * hT q eps := by
  have hSpos : 0 < hS q eps := hS_pos hq heps
  have hAq : hA q eps ^ q = 1 / hS q eps := hA_pow hq hq0 heps
  unfold hClt2
  rw [hAq, hT_eq_hS_sub_one]
  field_simp [hSpos.ne']

lemma rlt2_eps_eq {q eps : ℝ} (hq : 1 < q) (hq2 : q ≠ 2) (heps0 : 0 < eps)
    (heps : eps ≤ 1/4) :
    rlt2 q (hA q eps) eps = hA q eps := by
  have hqpos : 0 < q := by linarith
  have hepsabs : |eps| ≤ 1/4 := by rw [abs_of_pos heps0]; exact heps
  have hCeq := hClt2_eq hq hqpos.ne' hepsabs
  have hCpos : 0 < hA q eps ^ q * hT q eps := by
    rw [← hCeq]
    have hapos : 0 < hA q eps := hA_pos hq hepsabs
    have hTpos : 0 < hT q eps := hT_pos' hqpos (by linarith only [heps0, heps]) (by linarith only [heps0, heps])
    have hlt : hA q eps ^ q < 1 := by
      rw [hA_pow hq hqpos.ne' hepsabs]
      have hSpos := hS_pos hq hepsabs
      rw [div_lt_one hSpos]
      have hbase1 : 0 < 1 + eps := by
        have := abs_le.mp hepsabs; linarith only [this.1]
      have hbase2 : 0 < 1 - eps := by
        have := abs_le.mp hepsabs; linarith only [this.2]
      have hp1 := Real.rpow_pos_of_pos hbase1 q
      have hp2 := Real.rpow_pos_of_pos hbase2 q
      unfold hS; linarith only [hp1, hp2]
    unfold hClt2
    linarith only [hlt]
  have hTpos : 0 < hT q eps := hT_pos' hqpos (by linarith only [heps0, heps]) (by linarith only [heps0, heps])
  have ha_pos : 0 ≤ hA q eps := (hA_pos hq hepsabs).le
  have hbase_pos : 0 < hClt2 q (hA q eps) / hT q eps := div_pos (by
    rw [hCeq]; positivity) hTpos
  have hratio : hClt2 q (hA q eps) / hT q eps = hA q eps ^ q := by
    rw [hCeq]
    field_simp [hTpos.ne']
  have hpow : ((hClt2 q (hA q eps) / hT q eps) ^ (1 / q)) ^ q = hA q eps ^ q := by
    have hm : (1 / q) * q = 1 := by field_simp [hqpos.ne']
    calc ((hClt2 q (hA q eps) / hT q eps) ^ (1 / q)) ^ q
        = (hClt2 q (hA q eps) / hT q eps) ^ ((1 / q) * q) :=
          (Real.rpow_mul hbase_pos.le (1 / q) q).symm
      _ = hA q eps ^ q := by rw [hm, Real.rpow_one, hratio]
  unfold rlt2
  exact (Real.rpow_left_inj (Real.rpow_nonneg hbase_pos.le _) ha_pos hqpos.ne').mp hpow

lemma rlt2_close {q : ℝ} (hq : 1 < q) (hq2 : q ≠ 2) :
    ∃ K > 0, ∃ δ > 0, ∀ eps s : ℝ, 0 < eps → eps ≤ δ → |s| ≤ eps →
      |rlt2 q (hA q eps) s - hA q eps| ≤ K * eps ^ 2 := by
  obtain ⟨K, hKpos, hKbd⟩ := rlt2_deriv_bound hq hq2
  obtain ⟨δA, hδA, cδ1, hcδ1, cδ2, hcδ2, hAb⟩ := hCq_sub_hA_bounds hq hq2
  have hqpos : 0 < q := by linarith
  refine ⟨2 * K, by positivity, min (1/4) δA, lt_min (by norm_num) hδA, ?_⟩
  intro eps s heps0 heps hs
  have hepsle : eps ≤ 1/4 := le_trans heps (min_le_left _ _)
  have hepsδA : eps ≤ δA := le_trans heps (min_le_right _ _)
  have hsabs : |s| ≤ 1/4 := le_trans hs hepsle
  have hCpos : 0 < hClt2 q (hA q eps) := by
    have h := hAb eps heps0 hepsδA
    have hapos := h.2.2.2
    have hlt := h.2.2.1
    have hpow_lt : (hA q eps) ^ q < (hCq q) ^ q :=
      Real.rpow_lt_rpow hapos.le hlt hqpos
    rw [hCq_pow hqpos.ne'] at hpow_lt
    have hnonneg : 0 ≤ (hA q eps) ^ q := Real.rpow_nonneg hapos.le _
    unfold hClt2
    linarith only [hpow_lt, hnonneg]
  have hTpos : 0 < hT q s := hT_pos' hqpos (by
    have := abs_le.mp hsabs; linarith only [this.1])
    (by have := abs_le.mp hsabs; linarith only [this.2])
  have hhas : ∀ x ∈ Set.Icc (min s eps) (max s eps),
      HasDerivAt (rlt2 q (hA q eps)) (deriv (rlt2 q (hA q eps)) x) x := by
    intro x hx
    have hxle : |x| ≤ eps := by
      rw [abs_le]
      constructor
      · have h1 : min s eps ≤ x := hx.1
        have h2 : -eps ≤ min s eps := by
          rcases le_total s eps with hse | hes
          · rw [min_eq_left hse]
            have := (abs_le.mp hs).1
            linarith only [this]
          · rw [min_eq_right hes]
            linarith
        linarith only [h1, h2]
      · have h1 : x ≤ max s eps := hx.2
        have h2 : max s eps ≤ eps := by
          rcases le_total s eps with hse | hes
          · rw [max_eq_right hse]
          · rw [max_eq_left hes]
            have := (abs_le.mp hs).2
            linarith only [this]
        linarith only [h1, h2]
    have hx4 : |x| ≤ 1/4 := le_trans hxle hepsle
    have hxabs := abs_le.mp hx4
    have hd := rlt2_hasDerivAt hqpos hCpos (by linarith only [hxabs.1]) (by linarith only [hxabs.2])
    exact hd.congr_deriv hd.deriv.symm
  have hbd : ∀ x ∈ Set.Icc (min s eps) (max s eps), |deriv (rlt2 q (hA q eps)) x| ≤ K * eps := by
    intro x hx
    have hxle : |x| ≤ eps := by
      rw [abs_le]
      constructor
      · have h1 : min s eps ≤ x := hx.1
        have h2 : -eps ≤ min s eps := by
          rcases le_total s eps with hse | hes
          · rw [min_eq_left hse]; linarith only [(abs_le.mp hs).1]
          · rw [min_eq_right hes]; linarith
        linarith only [h1, h2]
      · have h1 : x ≤ max s eps := hx.2
        have h2 : max s eps ≤ eps := by
          rcases le_total s eps with hse | hes
          · rw [max_eq_right hse]
          · rw [max_eq_left hes]; linarith only [(abs_le.mp hs).2]
        linarith only [h1, h2]
    have hx4 : |x| ≤ 1/4 := le_trans hxle hepsle
    have hAb_eps := hAb eps heps0 hepsδA
    have hApos : 0 < hA q eps := hAb_eps.2.2.2
    have hAlt : hA q eps < hCq q := hAb_eps.2.2.1
    have h1 := hKbd (hA q eps) x hApos hAlt hx4
    calc |deriv (rlt2 q (hA q eps)) x| ≤ K * |x| := h1
      _ ≤ K * eps := mul_le_mul_of_nonneg_left hxle hKpos.le
  have hminlemax : min s eps ≤ max s eps :=
    le_trans (min_le_left s eps) (le_max_left s eps)
  have hmain := real_interval_deriv_bound hminlemax hhas hbd
  set f := rlt2 q (hA q eps)
  have hminmax_abs : max s eps - min s eps = |s - eps| := by
    rcases le_total s eps with hse | hes
    · rw [min_eq_left hse, max_eq_right hse, abs_of_nonpos (sub_nonpos.mpr hse)]
      ring
    · rw [min_eq_right hes, max_eq_left hes, abs_of_nonneg (sub_nonneg.mpr hes)]
  have hmaxmin_val : |f (max s eps) - f (min s eps)| = |f s - f eps| := by
    rcases le_total s eps with hse | hes
    · rw [min_eq_left hse, max_eq_right hse, abs_sub_comm]
    · rw [min_eq_right hes, max_eq_left hes]
  have hmain' : |f (max s eps) - f (min s eps)| ≤ K * eps * (max s eps - min s eps) := by
    simpa [f] using hmain
  rw [hmaxmin_val, hminmax_abs] at hmain'
  have hsep : |s - eps| ≤ 2 * eps := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hs).1, (abs_le.mp hs).2, heps0]
  have hfeps : f eps = hA q eps := by
    simpa [f] using rlt2_eps_eq hq hq2 heps0 hepsle
  have hsum : |f s - hA q eps| ≤ K * eps * (2 * eps) := by
    rw [← hfeps]
    calc |f s - f eps| ≤ K * eps * |s - eps| := hmain' 
      _ ≤ K * eps * (2 * eps) := mul_le_mul_of_nonneg_left hsep (by positivity)
  linarith only [hsum]

namespace OMA.S_mo_199839_Proof

noncomputable def rgt2_deriv (q a s : ℝ) : ℝ :=
  (1 / q) * (1 - a ^ q * hT q s) ^ (1 / q - 1) * (-(a ^ q) * hTder q s)

lemma rgt2_hasDerivAt {q a s : ℝ} (hq : 0 < q)
    (hB : 0 < 1 - a ^ q * hT q s) (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt (rgt2 q a) (rgt2_deriv q a s) s := by
  have hTd := hT_hasDerivAt (q := q) hs1 hs2
  have hBfun : HasDerivAt (fun y : ℝ => 1 - a ^ q * hT q y)
      (-(a ^ q * hTder q s)) s := by
    have h := (hTd.const_mul (a ^ q)).const_sub 1
    have hfun : (fun y : ℝ => 1 - a ^ q * hT q y)
        = fun y : ℝ => 1 - a ^ q * hT q y := rfl
    have hd : -(a ^ q * hTder q s) = -(a ^ q * hTder q s) := rfl
    exact h.congr_deriv (by ring)
  have hne : 1 - a ^ q * hT q s ≠ 0 := ne_of_gt hB
  have hrp := hBfun.rpow_const (p := 1 / q) (Or.inl hne)
  have hfun : (fun y : ℝ => (1 - a ^ q * hT q y) ^ (1 / q)) = rgt2 q a := rfl
  have hd : (-(a ^ q * hTder q s)) * (1 / q)
        * (1 - a ^ q * hT q s) ^ (1 / q - 1) = rgt2_deriv q a s := by
    unfold rgt2_deriv
    ring
  have h := hrp.congr_deriv hd
  rwa [hfun] at h

lemma rgt2_eps_eq {q eps : ℝ} (hq : 1 < q) (heps0 : 0 < eps) (heps : eps ≤ 1/4) :
    rgt2 q (hA q eps) eps = hA q eps ∧ rgt2 q (hA q eps) (-eps) = hA q eps := by
  have hqpos : 0 < q := by linarith
  have hepsabs : |eps| ≤ 1/4 := by rw [abs_of_pos heps0]; exact heps
  have hepsabs_neg : |-eps| ≤ 1/4 := by simpa using hepsabs
  have hAq : hA q eps ^ q = 1 / hS q eps := hA_pow hq hqpos.ne' hepsabs
  have hTeps : hT q eps = hS q eps - 1 := hT_eq_hS_sub_one q eps
  have hTneg : hT q (-eps) = hT q eps := by unfold hT; ring
  have hbasepos : 0 < 1 - hA q eps ^ q * hT q eps := by
    rw [hAq, hTeps]
    have hSpos := hS_pos hq hepsabs
    field_simp [hSpos.ne']
    linarith only [hSpos]
  have hbasepos_neg : 0 < 1 - hA q eps ^ q * hT q (-eps) := by
    rw [hTneg]; exact hbasepos
  have hval : ∀ s, (1 - hA q eps ^ q * hT q s) = hA q eps ^ q →
      rgt2 q (hA q eps) s = hA q eps := by
    intro s hs
    have hpos : 0 < 1 - hA q eps ^ q * hT q s := by rw [hs]; exact Real.rpow_pos_of_pos (hA_pos hq hepsabs) q
    have ha_pos : 0 ≤ hA q eps := (hA_pos hq hepsabs).le
    have hpow : ((1 - hA q eps ^ q * hT q s) ^ (1 / q)) ^ q = hA q eps ^ q := by
      have hm : (1 / q) * q = 1 := by field_simp [hqpos.ne']
      calc ((1 - hA q eps ^ q * hT q s) ^ (1 / q)) ^ q
          = (1 - hA q eps ^ q * hT q s) ^ ((1 / q) * q) :=
            (Real.rpow_mul hpos.le (1 / q) q).symm
        _ = hA q eps ^ q := by rw [hm, Real.rpow_one, hs]
    unfold rgt2
    exact (Real.rpow_left_inj (Real.rpow_nonneg hpos.le _) ha_pos hqpos.ne').mp hpow
  have hs1 : 1 - hA q eps ^ q * hT q eps = hA q eps ^ q := by
    rw [hAq, hTeps]
    have hSpos := hS_pos hq hepsabs
    field_simp [hSpos.ne']; ring
  have hs2 : 1 - hA q eps ^ q * hT q (-eps) = hA q eps ^ q := by
    rw [hTneg]; exact hs1
  exact ⟨hval eps hs1, hval (-eps) hs2⟩

end OMA.S_mo_199839_Proof

namespace OMA.S_mo_199839_Proof

lemma rgt2_deriv_bounds {q : ℝ} (hq : 1 < q) (hq2 : q ≠ 2) :
    ∃ K > 0, ∃ δ > 0, ∀ eps s : ℝ, 0 < eps → eps ≤ δ → |s| ≤ eps →
      0 < 1 - hA q eps ^ q * hT q s ∧
      HasDerivAt (rgt2 q (hA q eps)) (rgt2_deriv q (hA q eps) s) s ∧
      |rgt2_deriv q (hA q eps) s| ≤ K * eps := by
  have hqpos : 0 < q := by linarith
  obtain ⟨KT, hKTpos, hKTbd⟩ := hTder_bound hq hq2
  obtain ⟨δS, hδS, mS, hmS, MS, hMS, hSB⟩ := hS_quadratic_bounds hq hq2
  obtain ⟨δA, hδA, cδ1, hcδ1, cδ2, hcδ2, hAb⟩ := hCq_sub_hA_bounds hq hq2
  let MB : ℝ := max ((1/6 : ℝ) ^ (1/q - 1)) (1 ^ (1/q - 1))
  have hMBpos : 0 < MB := by
    apply lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/6) _) (le_max_left _ _)
  let K : ℝ := (1/q) * MB * (1/3) * KT
  have hKpos : 0 < K := by unfold K; positivity
  let δ : ℝ := min (1/4) (min δS (min δA (1/(2*(MS+1)))))
  have hδpos : 0 < δ := by
    apply lt_min (by norm_num)
    apply lt_min hδS
    apply lt_min hδA
    positivity
  refine ⟨K, hKpos, δ, hδpos, ?_⟩
  intro eps s heps0 heps hs
  have hepsle : eps ≤ 1/4 := le_trans heps (min_le_left _ _)
  have houter : eps ≤ min δS (min δA (1/(2*(MS+1)))) := le_trans heps (min_le_right _ _)
  have hepsδS : eps ≤ δS := le_trans houter (min_le_left _ _)
  have hinner : eps ≤ min δA (1/(2*(MS+1))) := le_trans houter (min_le_right _ _)
  have hepsδA : eps ≤ δA := le_trans hinner (min_le_left _ _)
  have hepsr : eps ≤ 1/(2*(MS+1)) := le_trans hinner (min_le_right _ _)
  have hsabs : |s| ≤ 1/4 := le_trans hs hepsle
  have hAbeps := hAb eps heps0 hepsδA
  have hApos : 0 < hA q eps := hAbeps.2.2.2
  have hAlt : hA q eps < hCq q := hAbeps.2.2.1
  have hAqpos : 0 < hA q eps ^ q := Real.rpow_pos_of_pos hApos q
  have hAq_lt1_3 : hA q eps ^ q < 1/3 := by
    have h1 := Real.rpow_lt_rpow hApos.le hAlt hqpos
    rw [hCq_pow hqpos.ne'] at h1
    exact h1
  have hsa : |s| ≤ δS := le_trans hs hepsδS
  have hSle : hS q s ≤ 7 / 2 := by
    have h := (hSB s hsa).2
    have hle1 : 1 / (2 * (MS + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [hMS]
    have hesle1 : eps ≤ 1 := le_trans hepsr hle1
    have heps2le : eps ^ 2 ≤ eps := by nlinarith only [heps0, hesle1]
    have hs2le : s ^ 2 ≤ eps ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_pos heps0] using hs)
    have hes2le : eps ^ 2 ≤ 1 / (2 * (MS + 1)) := le_trans heps2le hepsr
    have hMeps : MS * eps ^ 2 ≤ MS * (1 / (2 * (MS + 1))) :=
      mul_le_mul_of_nonneg_left hes2le hMS.le
    have hratio : MS * (1 / (2 * (MS + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hMS]
    have hMSs : MS * s ^ 2 ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hs2le hMS.le) (le_trans hMeps hratio)
    linarith only [h, hMSs]
  have hTle : hT q s ≤ 5 / 2 := by
    rw [hT_eq_hS_sub_one]; linarith only [hSle]
  have hs1 : -1 < s := by
    have := abs_le.mp hsabs; linarith only [this.1]
  have hs2 : s < 1 := by
    have := abs_le.mp hsabs; linarith only [this.2]
  have hTpos : 0 < hT q s := hT_pos' hqpos hs1 hs2
  have hprod_le : hA q eps ^ q * hT q s ≤ 5 / 6 := by
    have h1 := mul_le_mul hAq_lt1_3.le hTle hTpos.le (by norm_num)
    have h2 : (1/3 : ℝ) * (5/2) = 5/6 := by norm_num
    linarith only [h1, h2]
  have hBpos : 0 < 1 - hA q eps ^ q * hT q s := by linarith only [hprod_le]
  have hBle1 : 1 - hA q eps ^ q * hT q s ≤ 1 := by
    have hnonneg : 0 ≤ hA q eps ^ q * hT q s := mul_nonneg hAqpos.le hTpos.le
    linarith only [hnonneg]
  have hBge : (1/6 : ℝ) ≤ 1 - hA q eps ^ q * hT q s := by linarith only [hprod_le]
  have hBmem : 1 - hA q eps ^ q * hT q s ∈ Set.Icc (1/6 : ℝ) 1 := ⟨hBge, hBle1⟩
  have hres := rpow_bounds_Icc (α := 1/q - 1) (lo := 1/6) (hi := 1)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro h; have : 1/q = 1 := by linarith
      have := congrArg (fun x => x * q) this
      field_simp [hqpos.ne'] at this
      linarith)
  have hpow_le : (1 - hA q eps ^ q * hT q s) ^ (1/q - 1) ≤ MB := by
    have := hres.2.2 (1 - hA q eps ^ q * hT q s) hBmem |>.2
    simpa [MB] using this
  have hTder_bd := hKTbd s hsabs
  have hder := rgt2_hasDerivAt (q := q) (a := hA q eps) hqpos hBpos hs1 hs2
  refine ⟨hBpos, hder, ?_⟩
  change |rgt2_deriv q (hA q eps) s| ≤ K * eps
  unfold rgt2_deriv
  have hBpow_pos : 0 < (1 - hA q eps ^ q * hT q s) ^ (1/q - 1) :=
    Real.rpow_pos_of_pos hBpos _
  have haq_nonneg : 0 ≤ hA q eps ^ q := hAqpos.le
  have hqinv_pos : 0 < 1 / q := by positivity
  have hTan := abs_nonneg (hTder q s)
  have hstep : |(1/q) * (1 - hA q eps ^ q * hT q s) ^ (1/q - 1)
        * (-(hA q eps ^ q) * hTder q s)|
      ≤ (1/q) * MB * (1/3) * (KT * eps) := by
    rw [abs_mul, abs_mul, abs_of_pos hqinv_pos, abs_of_pos hBpow_pos, abs_mul, abs_neg,
      abs_of_pos hAqpos]
    have hTder_le : |hTder q s| ≤ KT * eps := by
      calc |hTder q s| ≤ KT * |s| := hTder_bd
        _ ≤ KT * eps := mul_le_mul_of_nonneg_left hs hKTpos.le
    have hAB : (1 - hA q eps ^ q * hT q s) ^ (1/q - 1) * hA q eps ^ q
        ≤ MB * (1/3) := by
      apply mul_le_mul hpow_le hAq_lt1_3.le hAqpos.le (by positivity)
    have hABT : ((1 - hA q eps ^ q * hT q s) ^ (1/q - 1) * hA q eps ^ q)
          * |hTder q s| ≤ (MB * (1/3)) * (KT * eps) :=
      mul_le_mul hAB hTder_le (abs_nonneg _) (by positivity)
    calc (1/q) * (1 - hA q eps ^ q * hT q s) ^ (1/q - 1)
          * (hA q eps ^ q * |hTder q s|)
        = (1/q) * (((1 - hA q eps ^ q * hT q s) ^ (1/q - 1) * hA q eps ^ q)
            * |hTder q s|) := by ring
      _ ≤ (1/q) * ((MB * (1/3)) * (KT * eps)) :=
          mul_le_mul_of_nonneg_left hABT (by positivity)
      _ = (1/q) * MB * (1/3) * (KT * eps) := by ring
  calc |(1/q) * (1 - hA q eps ^ q * hT q s) ^ (1/q - 1)
        * (-(hA q eps ^ q) * hTder q s)|
      ≤ (1/q) * MB * (1/3) * (KT * eps) := hstep
    _ = K * eps := by unfold K; ring

namespace OMA.S_mo_199839_Proof

lemma continuous_hT (q : ℝ) (hq0 : 0 ≤ q) :
    Continuous (fun s : ℝ => hT q s) := by
  unfold hT
  apply Continuous.add
  · exact (Real.continuous_rpow_const hq0).comp (continuous_const.add continuous_id)
  · exact (Real.continuous_rpow_const hq0).comp (continuous_const.sub continuous_id)

set_option maxHeartbeats 1000000 in
lemma competitor_gt2 {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (hpgt2 : 2 < p.toReal)
    (hq1 : 1 < q.toReal) (hq2 : q.toReal ≠ 2) :
    ∃ C > 0, ∃ δ > 0, ∀ eps : ℝ, 0 < eps → eps ≤ δ →
      ∃ γ : Curve n,
        Admissible q (xm n hn q eps) (xp n hn q eps) γ ∧
        curveLength p γ ≤ ENNReal.ofReal
          (2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * eps ^ 3) := by
  let qr := q.toReal
  let pr := p.toReal
  have hqpos : 0 < qr := by linarith
  obtain ⟨K, hKpos, δr, hδr, hRb⟩ := rgt2_deriv_bounds (q := qr) hq1 hq2
  obtain ⟨δS, hδS, mS, hmS, MS, hMS, hSB⟩ := hS_quadratic_bounds hq1 hq2
  obtain ⟨δA, hδA, cδ1, hcδ1, cδ2, hcδ2, hAb⟩ := hCq_sub_hA_bounds hq1 hq2
  let aLo : ℝ := (4 : ℝ) ^ (-1 / qr)
  have haLo_pos : 0 < aLo := by unfold aLo; positivity
  let CB : ℝ := (1 / pr) * (2 ^ (1 + 1 / pr)) *
    (2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr + 1
  have hCBpos : 0 < CB := by unfold CB; positivity
  let δM : ℝ := min (1/4) (min (1/(2*(MS+1))) δS)
  have hδMpos : 0 < δM := by
    apply lt_min (by norm_num)
    apply lt_min (by positivity) hδS
  let δ : ℝ := min δr (min δA δM)
  have hδpos : 0 < δ := lt_min hδr (lt_min hδA hδMpos)
  refine ⟨CB, hCBpos, δ, hδpos, ?_⟩
  intro eps heps0 heps
  have hepsr : eps ≤ δr := le_trans heps (min_le_left _ _)
  have hinner : eps ≤ min δA δM := le_trans heps (min_le_right _ _)
  have hepsδA : eps ≤ δA := le_trans hinner (min_le_left _ _)
  have hepsδM : eps ≤ δM := le_trans hinner (min_le_right _ _)
  have hepsle : eps ≤ 1/4 := le_trans hepsδM (min_le_left _ _)
  have hepsδS : eps ≤ δS := le_trans hepsδM (le_trans (min_le_right _ _) (min_le_right _ _))
  have heps_recip : eps ≤ 1/(2*(MS+1)) := le_trans hepsδM (le_trans (min_le_right _ _) (min_le_left _ _))
  let a := hA qr eps
  have hepsabs : |eps| ≤ 1/4 := by rw [abs_of_pos heps0]; exact hepsle
  have ha_pos : 0 < a := hA_pos hq1 hepsabs
  have hAbeps := hAb eps heps0 hepsδA
  have hAlt : a < hCq qr := hAbeps.2.2.1
  have ha_ge_aLo : aLo ≤ a := by
    have hSle4 : hS qr eps ≤ 4 := by
      have hSbd := (hSB eps (by rw [abs_of_pos heps0]; exact hepsδS)).2
      have h1 : MS * eps ^ 2 ≤ 1 := by
        have hrecip_le1 : 1 / (2 * (MS + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [hMS]
        have heps1 : eps ≤ 1 := le_trans heps_recip hrecip_le1
        have h2 : eps ^ 2 ≤ eps := by nlinarith only [heps0, heps1]
        have h3 : eps ^ 2 ≤ 1/(2*(MS+1)) := le_trans h2 heps_recip
        have h4 := mul_le_mul_of_nonneg_left h3 hMS.le
        have h5 : MS * (1/(2*(MS+1))) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; linarith only [hMS]
        linarith only [h4,h5]
      linarith only [hSbd,h1]
    have hSpos : 0 < hS qr eps := hS_pos hq1 hepsabs
    change (4:ℝ) ^ (-1 / qr) ≤ (hS qr eps) ^ (-1 / qr)
    have hαpos : 0 < 1 / qr := by positivity
    have hexp : -1 / qr = -(1 / qr) := by ring
    rw [hexp, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), Real.rpow_neg hSpos.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<4) _)
      (Real.rpow_pos_of_pos hSpos _)).mpr (Real.rpow_le_rpow hSpos.le hSle4 hαpos.le)
  -- define curve function
  let sfun : ℝ → ℝ := fun t => (2 * t - 1) * eps
  let F0 : ℝ → ℝ := fun t => a * (1 + sfun t)
  let F1 : ℝ → ℝ := fun t => a * (1 - sfun t)
  let F2 : ℝ → ℝ := fun t => rgt2 qr a (sfun t)
  have hFcont : ∀ f : ℝ → ℝ, Continuous f → Continuous (fun t : unitInterval => f (t : ℝ)) :=
    fun f hf => hf.comp continuous_subtype_val
  have hs_cont : Continuous sfun := by
    unfold sfun; fun_prop
  have hrcont : Continuous (fun t : ℝ => rgt2 qr a (sfun t)) := by
    unfold rgt2 hT
    have h1 : Continuous (fun t : ℝ => (1 + sfun t) ^ qr) :=
      (Real.continuous_rpow_const hqpos.le).comp (continuous_const.add hs_cont)
    have h2 : Continuous (fun t : ℝ => (1 - sfun t) ^ qr) :=
      (Real.continuous_rpow_const hqpos.le).comp (continuous_const.sub hs_cont)
    have hTcont : Continuous (fun t : ℝ => hT qr (sfun t)) := h1.add h2
    have hbasecont : Continuous (fun t : ℝ => 1 - a ^ qr * hT qr (sfun t)) :=
      continuous_const.sub (continuous_const.mul hTcont)
    exact hbasecont.rpow_const (fun t => Or.inr (by positivity))
  have hcont0 : Continuous (fun t : unitInterval => F0 (t : ℝ)) := by
    unfold F0; exact continuous_const.mul (continuous_const.add (hs_cont.comp continuous_subtype_val))
  have hcont1 : Continuous (fun t : unitInterval => F1 (t : ℝ)) := by
    unfold F1; exact continuous_const.mul (continuous_const.sub (hs_cont.comp continuous_subtype_val))
  have hcont2 : Continuous (fun t : unitInterval => F2 (t : ℝ)) := by
    unfold F2; exact hrcont.comp continuous_subtype_val
  have htuple : Continuous (fun t : unitInterval =>
      (((F0 (t:ℝ):ℝ):ℂ), ((F1 (t:ℝ):ℝ):ℂ), ((F2 (t:ℝ):ℝ):ℂ))) := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact Complex.continuous_ofReal.comp hcont0
    · exact Complex.continuous_ofReal.comp hcont1
    · exact Complex.continuous_ofReal.comp hcont2
  let γ : Curve n := ContinuousMap.mk
    (toFun := fun t : unitInterval => vec3 hn
      ((F0 (t:ℝ):ℝ):ℂ) ((F1 (t:ℝ):ℝ):ℂ) ((F2 (t:ℝ):ℝ):ℂ))
    (continuous_toFun := by
      simpa [Function.comp_def] using (vec3_continuous hn).comp htuple)
  refine ⟨γ, ?_, ?_⟩
  · -- Admissible
    unfold Admissible
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have ht_abs : |sfun (t : ℝ)| ≤ eps := by
        have ht1 : 0 ≤ (t : ℝ) := t.2.1
        have ht2 : (t : ℝ) ≤ 1 := t.2.2
        have h2t : |2 * (t : ℝ) - 1| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        calc
          |sfun (t : ℝ)| = |2 * (t : ℝ) - 1| * |eps| := by
            unfold sfun; rw [abs_mul]
          _ = |2 * (t : ℝ) - 1| * eps := by rw [abs_of_pos heps0]
          _ ≤ 1 * eps := mul_le_mul_of_nonneg_right h2t heps0.le
          _ = eps := one_mul eps
      have hbase := (hRb eps (sfun (t : ℝ)) heps0 hepsr ht_abs).1
      have hs_small : |sfun (t : ℝ)| ≤ 1/4 := le_trans ht_abs hepsle
      have hsabs := abs_le.mp hs_small
      have hgt : γ t = vec3 hn
          ((F0 (t:ℝ):ℝ):ℂ) ((F1 (t:ℝ):ℝ):ℂ) ((F2 (t:ℝ):ℝ):ℂ) := by
        simp [γ]
      rw [hgt]
      have hq0 : 0 < q.toReal := by simpa [qr] using hqpos
      rw [norm_toLp_fin_vec3 hn q hq0]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have hF0pos : 0 < F0 (t:ℝ) := by
        unfold F0
        exact mul_pos ha_pos (by linarith only [hsabs.1])
      have hF1pos : 0 < F1 (t:ℝ) := by
        unfold F1
        exact mul_pos ha_pos (by linarith only [hsabs.2])
      have hF2pos : 0 < F2 (t:ℝ) := by
        unfold F2 rgt2
        exact Real.rpow_pos_of_pos hbase (1 / qr)
      have hF0q : |F0 (t:ℝ)| ^ q.toReal = a ^ q.toReal * (1 + sfun (t:ℝ)) ^ q.toReal := by
        rw [abs_of_pos hF0pos]
        unfold F0
        exact Real.mul_rpow ha_pos.le (by linarith only [hsabs.1])
      have hF1q : |F1 (t:ℝ)| ^ q.toReal = a ^ q.toReal * (1 - sfun (t:ℝ)) ^ q.toReal := by
        rw [abs_of_pos hF1pos]
        unfold F1
        exact Real.mul_rpow ha_pos.le (by linarith only [hsabs.2])
      have hF2q : |F2 (t:ℝ)| ^ q.toReal = 1 - a ^ q.toReal * hT q.toReal (sfun (t:ℝ)) := by
        rw [abs_of_pos hF2pos]
        change (rgt2 qr a (sfun (t:ℝ))) ^ qr = _
        unfold rgt2
        rw [← Real.rpow_mul hbase.le (1 / q.toReal) q.toReal]
        have hm : (1 / q.toReal) * q.toReal = 1 := by field_simp [hq0.ne']
        rw [hm, Real.rpow_one]
      have hsum : |F0 (t:ℝ)| ^ q.toReal + |F1 (t:ℝ)| ^ q.toReal
          + |F2 (t:ℝ)| ^ q.toReal = 1 := by
        rw [hF0q, hF1q, hF2q]
        change a ^ qr * (1 + sfun (t:ℝ)) ^ qr + a ^ qr * (1 - sfun (t:ℝ)) ^ qr
          + (1 - a ^ qr * hT qr (sfun (t:ℝ))) = 1
        unfold hT
        ring
      rw [hsum]
      change (1 : ℝ) ^ (1 / qr) = 1
      exact Real.one_rpow _
    · show γ 0 = xm n hn q eps
      have hrneg : rgt2 qr a (-eps) = a := by
        have h := (rgt2_eps_eq hq1 heps0 hepsle).2
        simpa [a, qr] using h
      have hco0 : ((0 : unitInterval) : ℝ) = 0 := by simp
      have hs0 : sfun 0 = -eps := by unfold sfun; ring
      apply funext
      intro i
      simp only [γ, ContinuousMap.coe_mk, xm, vec3, F0, F1, F2, hco0, hs0, hrneg, a, qr]
      split_ifs <;> simp_all only [Complex.ofReal_inj] <;> ring
    · refine ⟨1, by simp, ?_⟩
      have hrpos : rgt2 qr a eps = a := by
        have h := (rgt2_eps_eq hq1 heps0 hepsle).1
        simpa [a, qr] using h
      have hco1 : ((1 : unitInterval) : ℝ) = 1 := by simp
      have hs1 : sfun 1 = eps := by unfold sfun; ring
      show γ 1 = (1 : ℂ) • xp n hn q eps
      apply funext
      intro i
      simp only [γ, ContinuousMap.coe_mk, xp, vec3, F0, F1, F2, hco1, hs1, hrpos, one_smul, a, qr]
  · -- curveLength
    have hs_deriv : ∀ x ∈ Set.Icc (0:ℝ) 1,
        HasDerivAt F0 (2 * a * eps) x ∧
        HasDerivAt F1 (-(2 * a * eps)) x ∧
        HasDerivAt F2 (rgt2_deriv qr a (sfun x) * (2 * eps)) x := by
      intro x hx
      have htx_abs : |sfun x| ≤ eps := by
        have hx1 : 0 ≤ x := hx.1
        have hx2 : x ≤ 1 := hx.2
        have h2t : |2 * x - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        calc
          |sfun x| = |2 * x - 1| * |eps| := by unfold sfun; rw [abs_mul]
          _ = |2 * x - 1| * eps := by rw [abs_of_pos heps0]
          _ ≤ 1 * eps := mul_le_mul_of_nonneg_right h2t heps0.le
          _ = eps := one_mul eps
      have hsfd : HasDerivAt sfun (2 * eps) x := by
        unfold sfun
        have h := (((hasDerivAt_id x).const_mul 2).sub_const 1).mul_const eps
        have hder : 2 * 1 * eps = 2 * eps := by ring
        exact h.congr_deriv hder
      have hF0d : HasDerivAt F0 (2 * a * eps) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 + sfun y) (2 * eps) x := by
          simpa using hsfd.const_add 1
        have h2 := h1.const_mul a
        have hder : a * (2 * eps) = 2 * a * eps := by ring
        simpa [F0] using h2.congr_deriv hder
      have hF1d : HasDerivAt F1 (-(2 * a * eps)) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 - sfun y) (-(2 * eps)) x := by
          simpa using hsfd.const_sub 1
        have h2 := h1.const_mul a
        have hder : a * (-(2 * eps)) = -(2 * a * eps) := by ring
        simpa [F1] using h2.congr_deriv hder
      have hxRb := hRb eps (sfun x) heps0 hepsr htx_abs
      have hF2d0 : HasDerivAt ((rgt2 qr a) ∘ sfun)
          (rgt2_deriv qr a (sfun x) * (2 * eps)) x :=
        hxRb.2.1.comp x hsfd
      have hF2d : HasDerivAt F2 (rgt2_deriv qr a (sfun x) * (2 * eps)) x := by
        simpa [F2, Function.comp_def] using hF2d0
      exact ⟨hF0d, hF1d, hF2d⟩
    have hbd : ∀ x ∈ Set.Icc (0:ℝ) 1,
        |2 * a * eps| ≤ 2 * a * eps ∧
        |-(2 * a * eps)| ≤ 2 * a * eps ∧
        |rgt2_deriv qr a (sfun x) * (2 * eps)| ≤ 2 * K * eps ^ 2 := by
      intro x hx
      have htx_abs : |sfun x| ≤ eps := by
        have hx1 : 0 ≤ x := hx.1
        have hx2 : x ≤ 1 := hx.2
        have h2t : |2 * x - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        calc
          |sfun x| = |2 * x - 1| * |eps| := by unfold sfun; rw [abs_mul]
          _ = |2 * x - 1| * eps := by rw [abs_of_pos heps0]
          _ ≤ 1 * eps := mul_le_mul_of_nonneg_right h2t heps0.le
          _ = eps := one_mul eps
      have hxRb := hRb eps (sfun x) heps0 hepsr htx_abs
      have h2aeps_pos : 0 < 2 * a * eps := by positivity
      have h1 : |2 * a * eps| ≤ 2 * a * eps := by
        rw [abs_of_pos h2aeps_pos]
      have h2 : |-(2 * a * eps)| ≤ 2 * a * eps := by
        rw [abs_neg, abs_of_pos h2aeps_pos]
      have h3 : |rgt2_deriv qr a (sfun x) * (2 * eps)| ≤ 2 * K * eps ^ 2 := by
        rw [abs_mul]
        have h2eps_abs : |2 * eps| = 2 * eps := by
          rw [abs_of_pos (by positivity : 0 < 2 * eps)]
        rw [h2eps_abs]
        have hbd_r := hxRb.2.2
        calc |rgt2_deriv qr a (sfun x)| * (2 * eps)
            ≤ (K * eps) * (2 * eps) :=
              mul_le_mul_of_nonneg_right hbd_r (by positivity : 0 ≤ 2 * eps)
          _ = 2 * K * eps ^ 2 := by ring
      exact ⟨h1, h2, h3⟩
    have hK0 : 0 ≤ 2 * a * eps := by positivity
    have hK1 : 0 ≤ 2 * a * eps := by positivity
    have hK2 : 0 ≤ 2 * K * eps ^ 2 := by positivity
    have hdist : ∀ s t : unitInterval,
        dist (WithLp.toLp p (γ s)) (WithLp.toLp p (γ t))
          ≤ ((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
              + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal)
            * |(s:ℝ) - (t:ℝ)| := by
      have hd := complex_vec3_dist_le_of_deriv_bounds (n := n) hn p hp0
        (f0 := F0) (f1 := F1) (f2 := F2)
        (f0' := fun _ : ℝ => 2 * a * eps)
        (f1' := fun _ : ℝ => -(2 * a * eps))
        (f2' := fun x : ℝ => rgt2_deriv qr a (sfun x) * (2 * eps))
        (K0 := 2 * a * eps) (K1 := 2 * a * eps) (K2 := 2 * K * eps ^ 2)
        hK0 hK1 hK2 hs_deriv hbd
      intro s t
      have hsγ : γ s = vec3 hn
          ((F0 (s:ℝ):ℝ):ℂ) ((F1 (s:ℝ):ℝ):ℂ) ((F2 (s:ℝ):ℝ):ℂ) := by simp [γ]
      have htγ : γ t = vec3 hn
          ((F0 (t:ℝ):ℝ):ℂ) ((F1 (t:ℝ):ℝ):ℂ) ((F2 (t:ℝ):ℝ):ℂ) := by simp [γ]
      rw [hsγ, htγ]
      simpa [pr] using hd s t
    have hKtot_nonneg : 0 ≤ ((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
        + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal) := by
      apply Real.rpow_nonneg
      have h1 : 0 ≤ (2 * a * eps) ^ p.toReal := Real.rpow_nonneg hK0 _
      have h2 : 0 ≤ (2 * K * eps ^ 2) ^ p.toReal := Real.rpow_nonneg hK2 _
      linarith only [h1, h2]
    have hvar : curveLength p γ ≤ ENNReal.ofReal
        (((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
          + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal)) := by
      unfold curveLength
      exact eVariationOn_univ_le_of_dist_le
        (fun t : unitInterval => WithLp.toLp p (γ t)) hKtot_nonneg hdist
    let M : ℝ := 2 ^ (1 + 1 / pr) * (a * eps)
    let B : ℝ := 2 * K * eps ^ 2
    have hMpos : 0 < M := by unfold M; positivity
    have hBnonneg : 0 ≤ B := by unfold B; positivity
    have hprpos : 0 < pr := by linarith
    have heps1 : eps ≤ 1 := by linarith only [hepsle]
    have ha_le1 : a ≤ 1 := by
      have hS_ge3 : 3 ≤ hS qr eps := by
        have h := (hSB eps (by rw [abs_of_pos heps0]; exact hepsδS)).1
        have hmeps : 0 ≤ mS * eps ^ 2 := by positivity
        linarith only [h, hmeps]
      have hapow_lt1 : a ^ qr < 1 := by
        have hap := hA_pow hq1 hqpos.ne' hepsabs
        have hSpos := hS_pos hq1 hepsabs
        have haq : a ^ qr = 1 / hS qr eps := by simpa [a] using hap
        rw [haq, div_lt_one hSpos]
        linarith only [hS_ge3]
      by_contra hnot
      have hge : 1 ≤ a := le_of_lt (not_le.mp hnot)
      have h1le : (1:ℝ) ≤ a ^ qr := by
        have := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hge hqpos.le
        simpa using this
      linarith only [h1le, hapow_lt1]
    have hMpow : M ^ pr = 2 * (2 * a * eps) ^ pr := by
      unfold M
      have h1 : (2 ^ (1 + 1 / pr) * (a * eps)) ^ pr =
          (2 ^ (1 + 1 / pr)) ^ pr * (a * eps) ^ pr :=
        Real.mul_rpow (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).le
          (mul_nonneg ha_pos.le heps0.le)
      have h2 : (2 ^ (1 + 1 / pr)) ^ pr = 2 * (2 : ℝ) ^ pr := by
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (1 + 1 / pr) pr]
        have hexp : (1 + 1 / pr) * pr = pr + 1 := by
          field_simp [hprpos.ne']
        rw [hexp, Real.rpow_add (by norm_num : (0:ℝ) < 2) pr 1, Real.rpow_one]
        ring
      have h4 : (2 * a * eps) ^ pr = 2 ^ pr * (a * eps) ^ pr := by
        have h2a : (2 : ℝ) * (a * eps) = 2 * a * eps := by ring
        rw [← h2a]
        exact Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg ha_pos.le heps0.le)
      rw [h1, h2, h4]
      ring
    have hM_upper : M ≤ 2 ^ (1 + 1 / pr) * eps := by
      unfold M
      have h1 : a * eps ≤ 1 * eps := mul_le_mul_of_nonneg_right ha_le1 heps0.le
      have hpow_pos : 0 < (2:ℝ) ^ (1 + 1 / pr) :=
        Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1 + 1 / pr)
      have h2 := mul_le_mul_of_nonneg_left h1 hpow_pos.le
      simpa using h2
    let cM : ℝ := 2 ^ (1 + 1 / pr) * aLo
    have hcMpos : 0 < cM := by unfold cM; positivity
    have hM_lower : cM * eps ≤ M := by
      unfold M cM
      have h1 : aLo * eps ≤ a * eps := mul_le_mul_of_nonneg_right ha_ge_aLo heps0.le
      have hpow_pos : 0 < (2:ℝ) ^ (1 + 1 / pr) :=
        Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1 + 1 / pr)
      have h2 := mul_le_mul_of_nonneg_left h1 hpow_pos.le
      simpa [mul_assoc] using h2
    have hB_div : B / M ≤ (2 * K / cM) * eps := by
      have hdenpos : 0 < cM * eps := mul_pos hcMpos heps0
      have h1 : B / M ≤ B / (cM * eps) := by
        exact div_le_div_of_nonneg_left hBnonneg hdenpos hM_lower
      have h2 : B / (cM * eps) = (2 * K / cM) * eps := by
        unfold B
        field_simp [hdenpos.ne', hcMpos.ne']
      rw [h2] at h1
      exact h1
    have hpow_le : (B / M) ^ pr ≤ (2 * K / cM) ^ pr * eps ^ pr := by
      have hBM_nonneg : 0 ≤ B / M := div_nonneg hBnonneg hMpos.le
      have hratio_nonneg : 0 ≤ 2 * K / cM := by positivity
      have h1 : (B / M) ^ pr ≤ ((2 * K / cM) * eps) ^ pr :=
        Real.rpow_le_rpow hBM_nonneg hB_div hprpos.le
      have h2 : ((2 * K / cM) * eps) ^ pr = (2 * K / cM) ^ pr * eps ^ pr :=
        Real.mul_rpow hratio_nonneg heps0.le
      rwa [h2] at h1
    have hT_bound : (1 / pr) * M * (B / M) ^ pr ≤ CB * eps ^ 3 := by
      have hcoef : 0 ≤ (1 / pr) * M := by positivity
      have hstep1 : (1 / pr) * M * (B / M) ^ pr
          ≤ (1 / pr) * M * ((2 * K / cM) ^ pr * eps ^ pr) := by
        exact mul_le_mul_of_nonneg_left hpow_le hcoef
      have hstep2 : (1 / pr) * M * ((2 * K / cM) ^ pr * eps ^ pr)
          ≤ (1 / pr) * (2 ^ (1 + 1 / pr) * eps)
              * ((2 * K / cM) ^ pr * eps ^ pr) := by
        have hcoef2 : 0 ≤ (1 / pr) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hM_upper hcoef2
        exact mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 * K / cM) ^ pr * eps ^ pr)
      have hstep3 : (1 / pr) * (2 ^ (1 + 1 / pr) * eps)
              * ((2 * K / cM) ^ pr * eps ^ pr)
          = (CB - 1) * (eps ^ (1 + pr)) := by
        have heqpow : eps * eps ^ pr = eps ^ (1 + pr) := by
          calc eps * eps ^ pr = eps ^ (1:ℝ) * eps ^ pr := by rw [Real.rpow_one]
            _ = eps ^ ((1:ℝ) + pr) := (Real.rpow_add heps0 1 pr).symm
        unfold CB cM
        calc (1 / pr) * (2 ^ (1 + 1 / pr) * eps) *
              ((2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr * eps ^ pr)
            = (1 / pr) * (2 ^ (1 + 1 / pr)) *
                (2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr * (eps * eps ^ pr) := by ring
          _ = ((1 / pr) * (2 ^ (1 + 1 / pr)) *
                (2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr + 1 - 1) *
                (eps ^ (1 + pr)) := by rw [heqpow]; ring
      have heps_pow_le : eps ^ (1 + pr) ≤ eps ^ 3 := by
        have h := Real.rpow_le_rpow_of_exponent_ge heps0 heps1
          (show (3:ℝ) ≤ 1 + pr by linarith only [hpgt2])
        simpa [Real.rpow_natCast] using h
      have hCBm1_nonneg : 0 ≤ CB - 1 := by
        unfold CB
        have h1 : 0 ≤ (1 / pr) * (2 ^ (1 + 1 / pr)) *
            (2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr := by positivity
        linarith only [h1]
      have hstep4 : (CB - 1) * eps ^ (1 + pr) ≤ (CB - 1) * eps ^ 3 :=
        mul_le_mul_of_nonneg_left heps_pow_le hCBm1_nonneg
      have hstep5 : (CB - 1) * eps ^ 3 ≤ CB * eps ^ 3 := by
        have heps3_nonneg : 0 ≤ eps ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith only [hCBm1_nonneg]) heps3_nonneg
      calc (1 / pr) * M * (B / M) ^ pr
          ≤ (1 / pr) * M * ((2 * K / cM) ^ pr * eps ^ pr) := hstep1
        _ ≤ (1 / pr) * (2 ^ (1 + 1 / pr) * eps)
              * ((2 * K / cM) ^ pr * eps ^ pr) := hstep2
        _ = (CB - 1) * eps ^ (1 + pr) := hstep3
        _ ≤ (CB - 1) * eps ^ 3 := hstep4
        _ ≤ CB * eps ^ 3 := hstep5
    have hCoeff_le :
        ((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
          + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal)
        ≤ M + CB * eps ^ 3 := by
      change ((2 * a * eps) ^ pr + (2 * a * eps) ^ pr + B ^ pr) ^ (1 / pr)
        ≤ M + CB * eps ^ 3
      have hsum_eq : (2 * a * eps) ^ pr + (2 * a * eps) ^ pr + B ^ pr
          = M ^ pr + B ^ pr := by
        rw [hMpow]
        ring
      rw [hsum_eq]
      have hMpr_pos : 0 < M ^ pr := Real.rpow_pos_of_pos hMpos pr
      have hfactor : M ^ pr + B ^ pr = M ^ pr * (1 + (B / M) ^ pr) := by
        have hdiv : (B / M) ^ pr = B ^ pr / M ^ pr :=
          Real.div_rpow hBnonneg hMpos.le pr
        rw [hdiv, mul_add, mul_one]
        field_simp [hMpr_pos.ne']
      have hBMpow_nonneg : 0 ≤ (B / M) ^ pr :=
        Real.rpow_nonneg (div_nonneg hBnonneg hMpos.le) pr
      have hBern := rpow_one_add_le_one_add_mul_self (s := (B / M) ^ pr)
        (by linarith only [hBMpow_nonneg] : -1 ≤ (B / M) ^ pr)
        (by positivity : 0 ≤ 1 / pr)
        (by rw [div_le_one hprpos]; linarith only [hpgt2] : 1 / pr ≤ 1)
      calc (M ^ pr + B ^ pr) ^ (1 / pr)
          = (M ^ pr * (1 + (B / M) ^ pr)) ^ (1 / pr) := by rw [hfactor]
        _ = (M ^ pr) ^ (1 / pr) * (1 + (B / M) ^ pr) ^ (1 / pr) := by
          rw [Real.mul_rpow (le_of_lt hMpr_pos) (by positivity : 0 ≤ 1 + (B / M) ^ pr)]
        _ = M * (1 + (B / M) ^ pr) ^ (1 / pr) := by
          have hMroot : (M ^ pr) ^ (1 / pr) = M := by
            rw [← Real.rpow_mul hMpos.le pr (1 / pr)]
            have hm : pr * (1 / pr) = 1 := by field_simp [hprpos.ne']
            rw [hm, Real.rpow_one]
          rw [hMroot]
        _ ≤ M * (1 + (1 / pr) * (B / M) ^ pr) := by
          exact mul_le_mul_of_nonneg_left hBern hMpos.le
        _ = M + (1 / pr) * M * (B / M) ^ pr := by ring
        _ ≤ M + CB * eps ^ 3 := by
          linarith only [hT_bound]
    have hfinalK :
        ((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
          + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal)
        ≤ 2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + CB * eps ^ 3 := by
      simpa [M, a, qr, pr] using hCoeff_le
    exact le_trans hvar (ENNReal.ofReal_le_ofReal hfinalK)

lemma rpow_one_add_quad_bound {p t : ℝ} (hp1 : 1 < p) (hplt2 : p < 2)
    (h : 0 < 1 + t) :
    (1 + t) ^ p ≤ 1 + p * t + (p - 1) * t ^ 2 := by
  have ht : -1 ≤ t := by linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := t) (p := p - 1) ht
    (by linarith only [hp1]) (by linarith only [hplt2])
  calc (1 + t) ^ p
      = (1 + t) ^ ((1 : ℝ) + (p - 1)) := by congr 1; ring
    _ = (1 + t) ^ (1 : ℝ) * (1 + t) ^ (p - 1) := Real.rpow_add h 1 (p - 1)
    _ = (1 + t) * (1 + t) ^ (p - 1) := by rw [Real.rpow_one]
    _ ≤ (1 + t) * (1 + (p - 1) * t) := mul_le_mul_of_nonneg_left hb h.le
    _ = 1 + p * t + (p - 1) * t ^ 2 := by ring

lemma rpow_quad_bound {p x u : ℝ} (hp1 : 1 < p) (hplt2 : p < 2)
    (hx : 0 < x) (hxu : 0 < x + u) :
    (x + u) ^ p ≤ x ^ p + p * x ^ (p - 1) * u + (p - 1) * x ^ (p - 2) * u ^ 2 := by
  let t : ℝ := u / x
  have ht1 : 0 < 1 + t := by
    have hdiv : 0 < (x + u) / x := div_pos hxu hx
    have heq : (x + u) / x = 1 + t := by
      unfold t; field_simp [hx.ne']
    rwa [heq] at hdiv
  have hbase : x + u = x * (1 + t) := by
    unfold t; field_simp [hx.ne']
  have hq := rpow_one_add_quad_bound (p := p) hp1 hplt2 ht1
  calc (x + u) ^ p
      = (x * (1 + t)) ^ p := by rw [hbase]
    _ = x ^ p * (1 + t) ^ p := by rw [Real.mul_rpow hx.le ht1.le]
    _ ≤ x ^ p * (1 + p * t + (p - 1) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hx.le p)
    _ = x ^ p + p * x ^ (p - 1) * u + (p - 1) * x ^ (p - 2) * u ^ 2 := by
        have hxp1 : x ^ (p - 1) * x = x ^ p := by
          have h : x ^ p = x ^ ((p - 1) + 1) := by congr 1; ring
          rw [h, Real.rpow_add hx (p - 1) 1, Real.rpow_one]
        have hxp2 : x ^ (p - 2) * x ^ 2 = x ^ p := by
          have h : x ^ p = x ^ ((p - 2) + 2) := by congr 1; ring
          rw [h, Real.rpow_add hx (p - 2) 2]
          norm_num [Real.rpow_natCast]
        have h1 : x ^ p * (u / x) = x ^ (p - 1) * u := by
          have hdiv : x ^ p / x = x ^ (p - 1) := by
            rw [div_eq_iff hx.ne']; exact hxp1.symm
          calc x ^ p * (u / x) = (x ^ p / x) * u := by field_simp [hx.ne']
            _ = x ^ (p - 1) * u := by rw [hdiv]
        have h2 : x ^ p * (u / x) ^ 2 = x ^ (p - 2) * u ^ 2 := by
          have hdiv : x ^ p / x ^ 2 = x ^ (p - 2) := by
            rw [div_eq_iff (pow_ne_zero 2 hx.ne')]; exact hxp2.symm
          calc x ^ p * (u / x) ^ 2 = (x ^ p / x ^ 2) * u ^ 2 := by
                field_simp [hx.ne']
            _ = x ^ (p - 2) * u ^ 2 := by rw [hdiv]
        calc x ^ p * (1 + p * (u / x) + (p - 1) * (u / x) ^ 2)
            = x ^ p + p * (x ^ p * (u / x)) + (p - 1) * (x ^ p * (u / x) ^ 2) := by ring
          _ = x ^ p + p * x ^ (p - 1) * u + (p - 1) * x ^ (p - 2) * u ^ 2 := by
                rw [h1, h2]; ring

lemma complex_vec3_dist_le_of_deriv_norm_le {n : ℕ} (hn : 3 ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp0 : 0 < p.toReal)
    {f0 f1 f2 f0' f1' f2' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ x ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt f0 (f0' x) x ∧ HasDerivAt f1 (f1' x) x ∧ HasDerivAt f2 (f2' x) x)
    (hbd : ∀ x ∈ Set.Icc (0:ℝ) 1,
      ‖WithLp.toLp p (vec3 hn ((f0' x:ℝ):ℂ) ((f1' x:ℝ):ℂ) ((f2' x:ℝ):ℂ))‖ ≤ K)
    (s t : unitInterval) :
    dist (WithLp.toLp p (vec3 hn ((f0 (s:ℝ):ℝ):ℂ) ((f1 (s:ℝ):ℝ):ℂ) ((f2 (s:ℝ):ℝ):ℂ)))
        (WithLp.toLp p (vec3 hn ((f0 (t:ℝ):ℝ):ℂ) ((f1 (t:ℝ):ℝ):ℂ) ((f2 (t:ℝ):ℝ):ℂ)))
      ≤ K * |(s:ℝ) - (t:ℝ)| := by
  let G : ℝ → WithLp p (Coordinates n) := fun x =>
    WithLp.toLp p (vec3 hn ((f0 x:ℝ):ℂ) ((f1 x:ℝ):ℂ) ((f2 x:ℝ):ℂ))
  let G' : ℝ → WithLp p (Coordinates n) := fun x =>
    WithLp.toLp p (vec3 hn ((f0' x:ℝ):ℂ) ((f1' x:ℝ):ℂ) ((f2' x:ℝ):ℂ))
  have hG : ∀ x ∈ Set.Icc (0:ℝ) 1, HasDerivAt G (G' x) x := by
    intro x hx
    let H : ℝ → Coordinates n := fun y =>
      vec3 hn ((f0 y:ℝ):ℂ) ((f1 y:ℝ):ℂ) ((f2 y:ℝ):ℂ)
    let H' : Coordinates n :=
      vec3 hn ((f0' x:ℝ):ℂ) ((f1' x:ℝ):ℂ) ((f2' x:ℝ):ℂ)
    have hcoord : ∀ i : Fin n, HasDerivAt (fun y : ℝ => H y i) (H' i) x := by
      intro i
      by_cases h0 : i = i0 hn
      · simp only [H, H', h0, vec3, if_true]
        exact (hs x hx).1.ofReal_comp
      · by_cases h1 : i = i1 hn
        · simp only [H, H', h0, h1, vec3, if_true, if_false]
          exact (hs x hx).2.1.ofReal_comp
        · by_cases h2 : i = i2 hn
          · simp only [H, H', h0, h1, h2, vec3, if_true, if_false]
            exact (hs x hx).2.2.ofReal_comp
          · simp only [H, H', h0, h1, h2, vec3, if_true, if_false]
            exact hasDerivAt_const x (0:ℂ)
    have hH : HasDerivAt H H' x := hasDerivAt_pi.mpr hcoord
    let e : Coordinates n →L[ℂ] WithLp p (Coordinates n) :=
      (PiLp.continuousLinearEquiv p ℂ (fun _ : Fin n => ℂ)).symm
    let eR : Coordinates n →L[ℝ] WithLp p (Coordinates n) := e.restrictScalars ℝ
    have he : HasFDerivAt (eR : Coordinates n → WithLp p (Coordinates n)) eR (H x) :=
      eR.hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := H) (x := x) he hH
    have hder : eR H' = G' x := by simp [eR, e, G', H']
    have hfun : (eR ∘ H) = G := by
      funext y
      simp [eR, e, G, H, Function.comp_def]
    rw [hfun, hder] at hcomp
    exact hcomp
  have hmvt : ‖G (t:ℝ) - G (s:ℝ)‖ ≤ K * ‖(t:ℝ) - (s:ℝ)‖ := by
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc (0:ℝ) 1) (f := G) (f' := G')
      (fun x hx => (hG x hx).hasDerivWithinAt)
      (fun x hx => by simpa [G'] using hbd x hx)
      (convex_Icc (0:ℝ) 1)
      ⟨s.2.1, s.2.2⟩ ⟨t.2.1, t.2.2⟩
  have hdist : dist (WithLp.toLp p (vec3 hn
      ((f0 (s:ℝ):ℝ):ℂ) ((f1 (s:ℝ):ℝ):ℂ) ((f2 (s:ℝ):ℝ):ℂ)))
      (WithLp.toLp p (vec3 hn
      ((f0 (t:ℝ):ℝ):ℂ) ((f1 (t:ℝ):ℝ):ℂ) ((f2 (t:ℝ):ℝ):ℂ)))
      = ‖G (t:ℝ) - G (s:ℝ)‖ := by
    rw [dist_eq_norm]
    change ‖G (s:ℝ) - G (t:ℝ)‖ = ‖G (t:ℝ) - G (s:ℝ)‖
    rw [norm_sub_rev]
  calc dist (WithLp.toLp p (vec3 hn
        ((f0 (s:ℝ):ℝ):ℂ) ((f1 (s:ℝ):ℝ):ℂ) ((f2 (s:ℝ):ℝ):ℂ)))
        (WithLp.toLp p (vec3 hn
        ((f0 (t:ℝ):ℝ):ℂ) ((f1 (t:ℝ):ℝ):ℂ) ((f2 (t:ℝ):ℝ):ℂ)))
      = ‖G (t:ℝ) - G (s:ℝ)‖ := hdist
    _ ≤ K * ‖(t:ℝ) - (s:ℝ)‖ := hmvt
    _ = K * |(s:ℝ) - (t:ℝ)| := by rw [Real.norm_eq_abs, abs_sub_comm]

set_option maxHeartbeats 1000000 in
lemma competitor_lt2 {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (hpgt1 : 1 < p.toReal) (hplt2 : p.toReal < 2)
    (hq1 : 1 < q.toReal) (hq2 : q.toReal ≠ 2) :
    ∃ C > 0, ∃ δ > 0, ∀ eps : ℝ, 0 < eps → eps ≤ δ →
      ∃ γ : Curve n,
        Admissible q (xm n hn q eps) (xp n hn q eps) γ ∧
        curveLength p γ ≤ ENNReal.ofReal
          (2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * eps ^ 3) ∧
        γ ⟨1 / 2, by norm_num⟩ ∉ Submodule.span ℂ {xm n hn q eps, xp n hn q eps} := by
  let qr := q.toReal
  let pr := p.toReal
  have hqpos : 0 < qr := by linarith
  have hppos : 0 < pr := by linarith
  have hpr_gt1 : 1 < pr := hpgt1
  have hpr_lt2 : pr < 2 := hplt2
  obtain ⟨Kd, hKdpos, hKdbd⟩ := rlt2_deriv_bound (q := qr) hq1 hq2
  obtain ⟨Kc, hKcpos, δc, hδcpos, hClose⟩ := rlt2_close hq1 hq2
  obtain ⟨δS, hδS, mS, hmS, MS, hMS, hSB⟩ := hS_quadratic_bounds hq1 hq2
  obtain ⟨δA, hδA, cδ1, hcδ1, cδ2, hcδ2, hAb⟩ := hCq_sub_hA_bounds hq1 hq2
  let aLo : ℝ := (4 : ℝ) ^ (-1 / qr)
  have haLo_pos : 0 < aLo := by unfold aLo; positivity
  let L : ℝ := Kc + 2 * Kd
  have hLpos : 0 < L := by unfold L; positivity
  let S : ℝ := pr * (2 * (Kc + Kd))
    + 2 * (pr - 1) * aLo ^ (pr - 2) * L ^ 2
  have hSpos : 0 < S := by
    unfold S
    have hpow : 0 < aLo ^ (pr - 2) := Real.rpow_pos_of_pos haLo_pos _
    have hK : 0 < Kc + Kd := by positivity
    positivity
  let Qmain : ℝ := 2 ^ (1 / pr - 1) * aLo ^ (1 - pr)
  have hQpos : 0 < Qmain := by
    unfold Qmain
    have h1 : 0 < (2:ℝ) ^ (1 / pr - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < aLo ^ (1 - pr) := Real.rpow_pos_of_pos haLo_pos _
    positivity
  let C : ℝ := (2 / pr) * Qmain * S
  have hCpos : 0 < C := by unfold C; positivity
  let δ : ℝ := min (1 / 4)
    (min δS (min δA (min δc (min (1 / (2 * (MS + 1)))
      (min (aLo / (4 * (Kc + 1))) (aLo / (8 * (Kd + 1))))))))
  have hδpos : 0 < δ := by
    unfold δ
    apply lt_min (by norm_num)
    apply lt_min hδS
    apply lt_min hδA
    apply lt_min hδcpos
    apply lt_min (by positivity)
    apply lt_min (by positivity)
    positivity
  refine ⟨C, hCpos, δ, hδpos, ?_⟩
  intro eps heps0 heps
  have hepsle : eps ≤ 1/4 := le_trans heps (min_le_left _ _)
  have hR1 : eps ≤ min δS (min δA (min δc (min (1 / (2 * (MS + 1)))
      (min (aLo / (4 * (Kc + 1))) (aLo / (8 * (Kd + 1))))))) :=
    le_trans heps (min_le_right _ _)
  have hepsδS : eps ≤ δS := le_trans hR1 (min_le_left _ _)
  have hR2 : eps ≤ min δA (min δc (min (1 / (2 * (MS + 1)))
      (min (aLo / (4 * (Kc + 1))) (aLo / (8 * (Kd + 1)))))) :=
    le_trans hR1 (min_le_right _ _)
  have hepsδA : eps ≤ δA := le_trans hR2 (min_le_left _ _)
  have hR3 : eps ≤ min δc (min (1 / (2 * (MS + 1)))
      (min (aLo / (4 * (Kc + 1))) (aLo / (8 * (Kd + 1))))) :=
    le_trans hR2 (min_le_right _ _)
  have hepsδc : eps ≤ δc := le_trans hR3 (min_le_left _ _)
  have hR4 : eps ≤ min (1 / (2 * (MS + 1)))
      (min (aLo / (4 * (Kc + 1))) (aLo / (8 * (Kd + 1)))) :=
    le_trans hR3 (min_le_right _ _)
  have heps_recip : eps ≤ 1 / (2 * (MS + 1)) := le_trans hR4 (min_le_left _ _)
  have hR5 : eps ≤ min (aLo / (4 * (Kc + 1))) (aLo / (8 * (Kd + 1))) :=
    le_trans hR4 (min_le_right _ _)
  have heps_kc : eps ≤ aLo / (4 * (Kc + 1)) := le_trans hR5 (min_le_left _ _)
  have heps_kd : eps ≤ aLo / (8 * (Kd + 1)) := le_trans hR5 (min_le_right _ _)
  let a := hA qr eps
  have hepsabs : |eps| ≤ 1/4 := by rw [abs_of_pos heps0]; exact hepsle
  have ha_pos : 0 < a := hA_pos hq1 hepsabs
  have hAbeps := hAb eps heps0 hepsδA
  have hAlt : a < hCq qr := hAbeps.2.2.1
  have hS_lower : 3 + mS * eps ^ 2 ≤ hS qr eps :=
    (hSB eps (by rw [abs_of_pos heps0]; exact hepsδS)).1
  have hS_upper : hS qr eps ≤ 3 + MS * eps ^ 2 :=
    (hSB eps (by rw [abs_of_pos heps0]; exact hepsδS)).2
  have hS_gt3 : 3 < hS qr eps := by
    have hmeps : 0 < mS * eps ^ 2 := by positivity
    linarith only [hS_lower, hmeps]
  have ha_le1 : a ≤ 1 := by
    have hapow_lt1 : a ^ qr < 1 := by
      have hap := hA_pow hq1 hqpos.ne' hepsabs
      have hSpos := hS_pos hq1 hepsabs
      have haq : a ^ qr = 1 / hS qr eps := by simpa [a] using hap
      rw [haq, div_lt_one hSpos]
      linarith only [hS_gt3]
    by_contra hnot
    have hge : 1 ≤ a := le_of_lt (not_le.mp hnot)
    have h1le : (1:ℝ) ≤ a ^ qr := by
      have := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hge hqpos.le
      simpa using this
    linarith only [h1le, hapow_lt1]
  have ha_ge_aLo : aLo ≤ a := by
    have hSle4 : hS qr eps ≤ 4 := by
      have hrecip_le1 : 1 / (2 * (MS + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hMS]
      have heps1 : eps ≤ 1 := le_trans heps_recip hrecip_le1
      have h2 : eps ^ 2 ≤ eps := by nlinarith only [heps0, heps1]
      have h3 : eps ^ 2 ≤ 1 / (2 * (MS + 1)) := le_trans h2 heps_recip
      have h4 := mul_le_mul_of_nonneg_left h3 hMS.le
      have h5 : MS * (1 / (2 * (MS + 1))) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith only [hMS]
      linarith only [hS_upper, h4, h5]
    have hSpos : 0 < hS qr eps := hS_pos hq1 hepsabs
    change (4:ℝ) ^ (-1 / qr) ≤ (hS qr eps) ^ (-1 / qr)
    have hαpos : 0 < 1 / qr := by positivity
    have hexp : -1 / qr = -(1 / qr) := by ring
    rw [hexp, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), Real.rpow_neg hSpos.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<4) _)
      (Real.rpow_pos_of_pos hSpos _)).mpr (Real.rpow_le_rpow hSpos.le hSle4 hαpos.le)
  have hCpos : 0 < hClt2 qr a := by
    have hpow_lt : a ^ qr < (hCq qr) ^ qr := Real.rpow_lt_rpow ha_pos.le hAlt hqpos
    rw [hCq_pow hqpos.ne'] at hpow_lt
    have hnonneg : 0 ≤ a ^ qr := Real.rpow_nonneg ha_pos.le qr
    unfold hClt2
    linarith only [hpow_lt, hnonneg]
  let sfun : ℝ → ℝ := fun t => (2 * t - 1) * eps
  let rfun : ℝ → ℝ := fun t => rlt2 qr a (sfun t)
  let F0 : ℝ → ℝ := fun t => rfun t * (1 + sfun t)
  let F1 : ℝ → ℝ := fun t => rfun t * (1 - sfun t)
  let F2 : ℝ → ℝ := fun _ => a
  have hs_cont : Continuous sfun := by unfold sfun; fun_prop
  have hTcont : Continuous (fun t : ℝ => hT qr (sfun t)) := by
    have h1 : Continuous (fun t : ℝ => (1 + sfun t) ^ qr) :=
      (Real.continuous_rpow_const hqpos.le).comp (continuous_const.add hs_cont)
    have h2 : Continuous (fun t : ℝ => (1 - sfun t) ^ qr) :=
      (Real.continuous_rpow_const hqpos.le).comp (continuous_const.sub hs_cont)
    exact h1.add h2
  have hbasecont : Continuous (fun t : unitInterval =>
      hClt2 qr a / hT qr (sfun (t:ℝ))) := by
    apply Continuous.div continuous_const
    · exact hTcont.comp continuous_subtype_val
    · intro t
      have htx : |sfun (t:ℝ)| ≤ 1/4 := by
        have ht1 : 0 ≤ (t:ℝ) := t.2.1
        have ht2 : (t:ℝ) ≤ 1 := t.2.2
        have h2t : |2 * (t:ℝ) - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        have hcalc : |sfun (t:ℝ)| = |2 * (t:ℝ) - 1| * |eps| := by
          unfold sfun; rw [abs_mul]
        have hcalc2 : |sfun (t:ℝ)| = |2 * (t:ℝ) - 1| * eps := by
          rw [hcalc, abs_of_pos heps0]
        have : |sfun (t:ℝ)| ≤ 1 * eps := by
          rw [hcalc2]; exact mul_le_mul_of_nonneg_right h2t heps0.le
        linarith only [this, hepsle]
      exact ne_of_gt (hT_pos hqpos htx)
  have hrcont : Continuous (fun t : unitInterval => rfun (t:ℝ)) := by
    have h1 := hbasecont.rpow_const (p := 1 / qr)
      (fun t => Or.inr (by positivity : 0 ≤ 1 / qr))
    simpa [rfun, rlt2] using h1
  have hcont0 : Continuous (fun t : unitInterval => F0 (t:ℝ)) := by
    unfold F0
    exact hrcont.mul (continuous_const.add (hs_cont.comp continuous_subtype_val))
  have hcont1 : Continuous (fun t : unitInterval => F1 (t:ℝ)) := by
    unfold F1
    exact hrcont.mul (continuous_const.sub (hs_cont.comp continuous_subtype_val))
  have hcont2 : Continuous (fun t : unitInterval => F2 (t:ℝ)) := by
    unfold F2; exact continuous_const
  have htuple : Continuous (fun t : unitInterval =>
      (((F0 (t:ℝ):ℝ):ℂ), ((F1 (t:ℝ):ℝ):ℂ), ((F2 (t:ℝ):ℝ):ℂ))) := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact Complex.continuous_ofReal.comp hcont0
    · exact Complex.continuous_ofReal.comp hcont1
    · exact Complex.continuous_ofReal.comp hcont2
  let γ : Curve n := ContinuousMap.mk
    (toFun := fun t : unitInterval => vec3 hn
      ((F0 (t:ℝ):ℝ):ℂ) ((F1 (t:ℝ):ℝ):ℂ) ((F2 (t:ℝ):ℝ):ℂ))
    (continuous_toFun := by
      simpa [Function.comp_def] using (vec3_continuous hn).comp htuple)
  refine ⟨γ, ?_, ?_, ?_⟩
  · -- Admissible
    unfold Admissible
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have htx_abs : |sfun (t:ℝ)| ≤ eps := by
        have ht1 : 0 ≤ (t:ℝ) := t.2.1
        have ht2 : (t:ℝ) ≤ 1 := t.2.2
        have h2t : |2 * (t:ℝ) - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        calc
          |sfun (t:ℝ)| = |2 * (t:ℝ) - 1| * |eps| := by unfold sfun; rw [abs_mul]
          _ = |2 * (t:ℝ) - 1| * eps := by rw [abs_of_pos heps0]
          _ ≤ 1 * eps := mul_le_mul_of_nonneg_right h2t heps0.le
          _ = eps := one_mul eps
      have hs_small : |sfun (t:ℝ)| ≤ 1/4 := le_trans htx_abs hepsle
      have hsabs := abs_le.mp hs_small
      have hTpos : 0 < hT qr (sfun (t:ℝ)) := hT_pos hqpos hs_small
      have hrpos : 0 < rfun (t:ℝ) := by
        unfold rfun rlt2
        exact Real.rpow_pos_of_pos (div_pos hCpos hTpos) _
      have hF0pos : 0 < F0 (t:ℝ) := by
        unfold F0; exact mul_pos hrpos (by linarith only [hsabs.1])
      have hF1pos : 0 < F1 (t:ℝ) := by
        unfold F1; exact mul_pos hrpos (by linarith only [hsabs.2])
      have hF2pos : 0 < F2 (t:ℝ) := ha_pos
      have hq0 : 0 < q.toReal := by simpa [qr] using hqpos
      have hgt : γ t = vec3 hn
          ((F0 (t:ℝ):ℝ):ℂ) ((F1 (t:ℝ):ℝ):ℂ) ((F2 (t:ℝ):ℝ):ℂ) := by simp [γ]
      rw [hgt, norm_toLp_fin_vec3 hn q hq0]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have hF0q : |F0 (t:ℝ)| ^ q.toReal = (hClt2 qr a / hT qr (sfun (t:ℝ)))
          * (1 + sfun (t:ℝ)) ^ q.toReal := by
        rw [abs_of_pos hF0pos]
        change (rfun (t:ℝ) * (1 + sfun (t:ℝ))) ^ qr
          = (hClt2 qr a / hT qr (sfun (t:ℝ))) * (1 + sfun (t:ℝ)) ^ qr
        unfold rfun rlt2
        rw [Real.mul_rpow (x := (hClt2 qr a / hT qr (sfun (t:ℝ))) ^ (1 / qr))
          (y := 1 + sfun (t:ℝ)) (z := qr)
          (Real.rpow_nonneg (div_pos hCpos hTpos).le _)
          (by linarith only [hsabs.1] : (0:ℝ) ≤ 1 + sfun (t:ℝ))]
        have hqpow : ((hClt2 qr a / hT qr (sfun (t:ℝ))) ^ (1 / qr)) ^ qr
            = hClt2 qr a / hT qr (sfun (t:ℝ)) := by
          rw [← Real.rpow_mul (div_pos hCpos hTpos).le (1 / qr) qr]
          have hm : (1 / qr) * qr = 1 := by field_simp [hqpos.ne']
          rw [hm, Real.rpow_one]
        rw [hqpow]
      have hF1q : |F1 (t:ℝ)| ^ q.toReal = (hClt2 qr a / hT qr (sfun (t:ℝ)))
          * (1 - sfun (t:ℝ)) ^ q.toReal := by
        rw [abs_of_pos hF1pos]
        change (rfun (t:ℝ) * (1 - sfun (t:ℝ))) ^ qr
          = (hClt2 qr a / hT qr (sfun (t:ℝ))) * (1 - sfun (t:ℝ)) ^ qr
        unfold rfun rlt2
        rw [Real.mul_rpow (x := (hClt2 qr a / hT qr (sfun (t:ℝ))) ^ (1 / qr))
          (y := 1 - sfun (t:ℝ)) (z := qr)
          (Real.rpow_nonneg (div_pos hCpos hTpos).le _)
          (by linarith only [hsabs.2] : (0:ℝ) ≤ 1 - sfun (t:ℝ))]
        have hqpow : ((hClt2 qr a / hT qr (sfun (t:ℝ))) ^ (1 / qr)) ^ qr
            = hClt2 qr a / hT qr (sfun (t:ℝ)) := by
          rw [← Real.rpow_mul (div_pos hCpos hTpos).le (1 / qr) qr]
          have hm : (1 / qr) * qr = 1 := by field_simp [hqpos.ne']
          rw [hm, Real.rpow_one]
        rw [hqpow]
      have hF2q : |F2 (t:ℝ)| ^ q.toReal = a ^ q.toReal := by
        rw [abs_of_pos hF2pos]
      have hsum : |F0 (t:ℝ)| ^ q.toReal + |F1 (t:ℝ)| ^ q.toReal
          + |F2 (t:ℝ)| ^ q.toReal = 1 := by
        rw [hF0q, hF1q, hF2q]
        change (hClt2 qr a / hT qr (sfun (t:ℝ))) * (1 + sfun (t:ℝ)) ^ qr
          + (hClt2 qr a / hT qr (sfun (t:ℝ))) * (1 - sfun (t:ℝ)) ^ qr
          + a ^ qr = 1
        have hT_split : (1 + sfun (t:ℝ)) ^ qr + (1 - sfun (t:ℝ)) ^ qr
            = hT qr (sfun (t:ℝ)) := rfl
        have hCdef : hClt2 qr a = 1 - a ^ qr := rfl
        have hTne : hT qr (sfun (t:ℝ)) ≠ 0 := hTpos.ne'
        rw [← mul_add, hT_split, hCdef]
        field_simp [hTne]
        ring
      rw [hsum]
      change (1 : ℝ) ^ (1 / qr) = 1
      exact Real.one_rpow _
    · show γ 0 = xm n hn q eps
      have hrneg : rlt2 qr a (-eps) = a := by
        have hrpos : rlt2 qr a eps = a := by
          have h := rlt2_eps_eq hq1 hq2 heps0 hepsle
          simpa [a, qr] using h
        have hTneg : hT qr (-eps) = hT qr eps := by unfold hT; ring
        have heq : rlt2 qr a (-eps) = rlt2 qr a eps := by
          unfold rlt2; rw [hTneg]
        rw [heq]; exact hrpos
      have hco0 : ((0 : unitInterval) : ℝ) = 0 := by simp
      have hs0 : sfun 0 = -eps := by unfold sfun; ring
      apply funext
      intro i
      simp only [γ, ContinuousMap.coe_mk, xm, vec3, F0, F1, F2, rfun, hco0, hs0, hrneg, a, qr]
      split_ifs <;> simp_all only [Complex.ofReal_inj] <;> ring
    · refine ⟨1, by simp, ?_⟩
      have hrpos : rlt2 qr a eps = a := by
        have h := rlt2_eps_eq hq1 hq2 heps0 hepsle
        simpa [a, qr] using h
      have hco1 : ((1 : unitInterval) : ℝ) = 1 := by simp
      have hs1 : sfun 1 = eps := by unfold sfun; ring
      show γ 1 = (1 : ℂ) • xp n hn q eps
      apply funext
      intro i
      simp only [γ, ContinuousMap.coe_mk, xp, vec3, F0, F1, F2, rfun, hco1, hs1, hrpos, one_smul, a, qr]
  · -- curveLength
    have hsfun_abs_le : ∀ x ∈ Set.Icc (0:ℝ) 1, |sfun x| ≤ eps := by
      intro x hx
      have hx1 : 0 ≤ x := hx.1
      have hx2 : x ≤ 1 := hx.2
      have h2t : |2 * x - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc |sfun x| = |2 * x - 1| * |eps| := by unfold sfun; rw [abs_mul]
        _ = |2 * x - 1| * eps := by rw [abs_of_pos heps0]
        _ ≤ 1 * eps := mul_le_mul_of_nonneg_right h2t heps0.le
        _ = eps := one_mul eps
    have hsfun_deriv : ∀ x : ℝ, HasDerivAt sfun (2 * eps) x := by
      intro x
      unfold sfun
      have h := (((hasDerivAt_id x).const_mul 2).sub_const 1).mul_const eps
      have hder : 2 * 1 * eps = 2 * eps := by ring
      exact h.congr_deriv hder
    let rder : ℝ → ℝ := fun x => deriv (rlt2 qr a) (sfun x)
    let F0' : ℝ → ℝ := fun x => 2 * eps * (rfun x + (1 + sfun x) * rder x)
    let F1' : ℝ → ℝ := fun x => 2 * eps * (rder x * (1 - sfun x) - rfun x)
    let F2' : ℝ → ℝ := fun _ => 0
    have hs_deriv : ∀ x ∈ Set.Icc (0:ℝ) 1,
        HasDerivAt F0 (F0' x) x ∧ HasDerivAt F1 (F1' x) x ∧ HasDerivAt F2 (F2' x) x := by
      intro x hx
      have hx_abs : |sfun x| ≤ eps := hsfun_abs_le x hx
      have hx_small : |sfun x| ≤ 1/4 := le_trans hx_abs hepsle
      have hxabs := abs_le.mp hx_small
      have hd0 := rlt2_hasDerivAt (q := qr) (a := a) (s := sfun x) hqpos hCpos
        (by
          have h1 : (-1:ℝ) < -1/4 := by norm_num
          linarith only [hxabs.1, h1])
        (by
          have h2 : (1/4:ℝ) < 1 := by norm_num
          linarith only [hxabs.2, h2])
      have hrd : HasDerivAt (rlt2 qr a) (rder x) (sfun x) := by
        unfold rder
        exact hd0.congr_deriv hd0.deriv.symm
      have hrf : HasDerivAt rfun (rder x * (2 * eps)) x := by
        have hcomp := hrd.comp x (hsfun_deriv x)
        simpa [rfun, Function.comp_def] using hcomp
      have h1p : HasDerivAt (fun t : ℝ => 1 + sfun t) (2 * eps) x := by
        simpa using (hsfun_deriv x).const_add 1
      have h1m : HasDerivAt (fun t : ℝ => 1 - sfun t) (-(2 * eps)) x := by
        simpa using (hsfun_deriv x).const_sub 1
      have hF0d : HasDerivAt F0 (F0' x) x := by
        have hraw := hrf.mul h1p
        have hfun : (rfun * fun t : ℝ => 1 + sfun t) = F0 := by
          funext t; rfl
        rw [hfun] at hraw
        have hder : (rder x * (2 * eps)) * (1 + sfun x) + rfun x * (2 * eps) = F0' x := by
          unfold F0'; ring
        exact hraw.congr_deriv hder
      have hF1d : HasDerivAt F1 (F1' x) x := by
        have hraw := hrf.mul h1m
        have hfun : (rfun * fun t : ℝ => 1 - sfun t) = F1 := by
          funext t; rfl
        rw [hfun] at hraw
        have hder : (rder x * (2 * eps)) * (1 - sfun x) + rfun x * (-(2 * eps)) = F1' x := by
          unfold F1'; ring
        exact hraw.congr_deriv hder
      have hF2d : HasDerivAt F2 (F2' x) x := by
        have hc : HasDerivAt (fun _ : ℝ => a) 0 x := hasDerivAt_const x a
        simpa [F2, F2'] using hc
      exact ⟨hF0d, hF1d, hF2d⟩
    have hpoint : ∀ x ∈ Set.Icc (0:ℝ) 1,
        ‖WithLp.toLp p (vec3 hn ((F0' x:ℝ):ℂ) ((F1' x:ℝ):ℂ) ((F2' x:ℝ):ℂ))‖
          ≤ 2 ^ (1 + 1 / pr) * (a * eps) + C * eps ^ 3 := by
      intro x hx
      have hx_abs : |sfun x| ≤ eps := hsfun_abs_le x hx
      have hx_small : |sfun x| ≤ 1/4 := le_trans hx_abs hepsle
      have hxabs_small := abs_le.mp hx_small
      have heps1 : eps ≤ 1 := by linarith only [hepsle]
      have heps2_le : eps ^ 2 ≤ eps := by nlinarith only [heps0, heps1]
      let s := sfun x
      let r := rfun x
      let d := deriv (rlt2 qr a) (sfun x)
      have hclose_x : |r - a| ≤ Kc * eps ^ 2 := by
        have h := hClose eps (sfun x) heps0 hepsδc hx_abs
        simpa [r, s, a, qr] using h
      have hd_bd : |d| ≤ Kd * eps := by
        have h0 := hKdbd a (sfun x) ha_pos hAlt hx_small
        have h1 : |rder x| ≤ Kd * eps := by
          calc |rder x| ≤ Kd * |sfun x| := by simpa [d, rder] using h0
            _ ≤ Kd * eps := mul_le_mul_of_nonneg_left hx_abs hKdpos.le
        simpa [d, rder] using h1
      have hKc_eps_le : Kc * eps ≤ aLo / 4 := by
        have hmul : eps * (Kc + 1) ≤ aLo / 4 := by
          calc eps * (Kc + 1)
              ≤ (aLo / (4 * (Kc + 1))) * (Kc + 1) :=
                mul_le_mul_of_nonneg_right heps_kc (by positivity : 0 ≤ Kc + 1)
            _ = aLo / 4 := by
                field_simp [show Kc + 1 ≠ 0 by positivity]
        have hle : Kc * eps ≤ eps * (Kc + 1) := by nlinarith only [heps0, hKcpos]
        linarith only [hle, hmul]
      have hKc_eps2_le : Kc * eps ^ 2 ≤ aLo / 4 := by
        have h1 : Kc * eps ^ 2 ≤ Kc * eps := mul_le_mul_of_nonneg_left heps2_le hKcpos.le
        linarith only [h1, hKc_eps_le]
      have hKd_eps_le : Kd * eps ≤ aLo / 8 := by
        have hmul : eps * (Kd + 1) ≤ aLo / 8 := by
          calc eps * (Kd + 1)
              ≤ (aLo / (8 * (Kd + 1))) * (Kd + 1) :=
                mul_le_mul_of_nonneg_right heps_kd (by positivity : 0 ≤ Kd + 1)
            _ = aLo / 8 := by
                field_simp [show Kd + 1 ≠ 0 by positivity]
        have hle : Kd * eps ≤ eps * (Kd + 1) := by nlinarith only [heps0, hKdpos]
        linarith only [hle, hmul]
      have h1s_abs : |1 + s| ≤ 5/4 := by
        rw [abs_le]; constructor <;> linarith only [hxabs_small.1, hxabs_small.2]
      have h1m_abs : |1 - s| ≤ 5/4 := by
        rw [abs_le]; constructor <;> linarith only [hxabs_small.1, hxabs_small.2]
      have h1sd_le : |(1 + s) * d| ≤ (5/4) * (Kd * eps) := by
        rw [abs_mul]
        exact mul_le_mul h1s_abs hd_bd (abs_nonneg d) (by norm_num)
      have h1md_le : |(1 - s) * d| ≤ (5/4) * (Kd * eps) := by
        rw [abs_mul]
        exact mul_le_mul h1m_abs hd_bd (abs_nonneg d) (by norm_num)
      have hKd_quarter : (5/4) * (Kd * eps) ≤ aLo / 4 := by
        have h := mul_le_mul_of_nonneg_left hKd_eps_le (by norm_num : (0:ℝ) ≤ 5/4)
        nlinarith only [h, haLo_pos]
      have hr_lower : 3 * aLo / 4 ≤ r := by
        have h := abs_le.mp hclose_x
        linarith only [h.1, ha_ge_aLo, hKc_eps2_le]
      let u : ℝ := r - a + (1 + s) * d
      let v : ℝ := r - a - (1 - s) * d
      have hXeq : a + u = r + (1 + s) * d := by unfold u; ring
      have hYeq : a + v = r - (1 - s) * d := by unfold v; ring
      have hXpos : 0 < a + u := by
        rw [hXeq]
        have h := abs_le.mp h1sd_le
        linarith only [hr_lower, h.1, haLo_pos, hKd_quarter]
      have hYpos : 0 < a + v := by
        rw [hYeq]
        have h := abs_le.mp h1md_le
        linarith only [hr_lower, h.2, haLo_pos, hKd_quarter]
      have hquadX := rpow_quad_bound (p := pr) hpr_gt1 hpr_lt2 ha_pos hXpos
      have hquadY := rpow_quad_bound (p := pr) hpr_gt1 hpr_lt2 ha_pos hYpos
      have hdelta_abs_eps : |r - a| ≤ Kc * eps := by
        have h1 : Kc * eps ^ 2 ≤ Kc * eps := mul_le_mul_of_nonneg_left heps2_le hKcpos.le
        linarith only [hclose_x, h1]
      have h1sd_le2 : |(1 + s) * d| ≤ 2 * Kd * eps := by
        have hnonneg : 0 ≤ Kd * eps := mul_nonneg hKdpos.le heps0.le
        nlinarith only [h1sd_le, hnonneg]
      have h1md_le2 : |(1 - s) * d| ≤ 2 * Kd * eps := by
        have hnonneg : 0 ≤ Kd * eps := mul_nonneg hKdpos.le heps0.le
        nlinarith only [h1md_le, hnonneg]
      have huv_eq : u + v = 2 * (r - a) + 2 * (s * d) := by unfold u v; ring
      have hsd_abs : |s * d| ≤ Kd * eps ^ 2 := by
        rw [abs_mul]
        calc |s| * |d| ≤ eps * (Kd * eps) :=
              mul_le_mul hx_abs hd_bd (abs_nonneg d) heps0.le
          _ = Kd * eps ^ 2 := by ring
      have huv_abs : |u + v| ≤ 2 * (Kc + Kd) * eps ^ 2 := by
        rw [huv_eq]
        have h1 : |2 * (r - a)| ≤ 2 * (Kc * eps ^ 2) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left hclose_x (by norm_num)
        have h2 : |2 * (s * d)| ≤ 2 * (Kd * eps ^ 2) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left hsd_abs (by norm_num)
        calc |2 * (r - a) + 2 * (s * d)|
            ≤ |2 * (r - a)| + |2 * (s * d)| := abs_add_le _ _
          _ ≤ 2 * (Kc * eps ^ 2) + 2 * (Kd * eps ^ 2) := add_le_add h1 h2
          _ = 2 * (Kc + Kd) * eps ^ 2 := by ring
      have ha_pow_le1 : a ^ (pr - 1) ≤ 1 :=
        Real.rpow_le_one ha_pos.le ha_le1 (by linarith only [hpr_gt1])
      have ha_pow_nonneg : 0 ≤ a ^ (pr - 1) := Real.rpow_nonneg ha_pos.le _
      have hlin_term : pr * a ^ (pr - 1) * u + pr * a ^ (pr - 1) * v
          ≤ pr * (2 * (Kc + Kd)) * eps ^ 2 := by
        have hsum_eq : pr * a ^ (pr - 1) * u + pr * a ^ (pr - 1) * v
            = (pr * a ^ (pr - 1)) * (u + v) := by ring
        rw [hsum_eq]
        have hcoef_nonneg : 0 ≤ pr * a ^ (pr - 1) := mul_nonneg hppos.le ha_pow_nonneg
        have h1 : (pr * a ^ (pr - 1)) * (u + v)
            ≤ (pr * a ^ (pr - 1)) * |u + v| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hcoef_nonneg
        have hcoef_le : pr * a ^ (pr - 1) ≤ pr := by
          have h := mul_le_mul_of_nonneg_left ha_pow_le1 hppos.le
          simpa using h
        have h2 : (pr * a ^ (pr - 1)) * |u + v| ≤ pr * |u + v| :=
          mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)
        have h3 : pr * |u + v| ≤ pr * (2 * (Kc + Kd) * eps ^ 2) :=
          mul_le_mul_of_nonneg_left huv_abs hppos.le
        calc (pr * a ^ (pr - 1)) * (u + v)
            ≤ (pr * a ^ (pr - 1)) * |u + v| := h1
          _ ≤ pr * |u + v| := h2
          _ ≤ pr * (2 * (Kc + Kd) * eps ^ 2) := h3
          _ = pr * (2 * (Kc + Kd)) * eps ^ 2 := by ring
      have hu_abs : |u| ≤ L * eps := by
        unfold u
        calc |r - a + (1 + s) * d|
            ≤ |r - a| + |(1 + s) * d| := abs_add_le _ _
          _ ≤ Kc * eps + 2 * Kd * eps := add_le_add hdelta_abs_eps h1sd_le2
          _ = (Kc + 2 * Kd) * eps := by ring
          _ = L * eps := by unfold L; ring
      have hv_abs : |v| ≤ L * eps := by
        unfold v
        have hrew : r - a - (1 - s) * d = (r - a) + (-((1 - s) * d)) := by ring
        rw [hrew]
        calc |(r - a) + (-((1 - s) * d))|
            ≤ |r - a| + |(-((1 - s) * d))| := abs_add_le _ _
          _ = |r - a| + |(1 - s) * d| := by rw [abs_neg]
          _ ≤ Kc * eps + 2 * Kd * eps := add_le_add hdelta_abs_eps h1md_le2
          _ = (Kc + 2 * Kd) * eps := by ring
          _ = L * eps := by unfold L; ring
      have hu_sq : u ^ 2 ≤ (L * eps) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
        simpa [sq_abs] using h
      have hv_sq : v ^ 2 ≤ (L * eps) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg v) hv_abs 2
        simpa [sq_abs] using h
      have huv_sq_le : u ^ 2 + v ^ 2 ≤ 2 * L ^ 2 * eps ^ 2 := by
        have hsum := add_le_add hu_sq hv_sq
        calc u ^ 2 + v ^ 2 ≤ (L * eps) ^ 2 + (L * eps) ^ 2 := hsum
          _ = 2 * L ^ 2 * eps ^ 2 := by ring
      have ha2_le : a ^ (pr - 2) ≤ aLo ^ (pr - 2) :=
        Real.rpow_le_rpow_of_nonpos haLo_pos ha_ge_aLo (by linarith only [hpr_lt2])
      have ha2_nonneg : 0 ≤ a ^ (pr - 2) := Real.rpow_nonneg ha_pos.le _
      have hQ_nonneg : 0 ≤ aLo ^ (pr - 2) := Real.rpow_nonneg haLo_pos.le _
      have hcoefm1_nonneg : 0 ≤ pr - 1 := by linarith only [hpr_gt1]
      have hcoefle : (pr - 1) * a ^ (pr - 2) ≤ (pr - 1) * aLo ^ (pr - 2) :=
        mul_le_mul_of_nonneg_left ha2_le hcoefm1_nonneg
      have hcoefnonneg : 0 ≤ (pr - 1) * a ^ (pr - 2) :=
        mul_nonneg hcoefm1_nonneg ha2_nonneg
      have hQcoef_nonneg : 0 ≤ (pr - 1) * aLo ^ (pr - 2) :=
        mul_nonneg hcoefm1_nonneg hQ_nonneg
      have hterm := mul_le_mul hcoefle huv_sq_le (by positivity : 0 ≤ u ^ 2 + v ^ 2) hQcoef_nonneg
      have hquad_term : (pr - 1) * a ^ (pr - 2) * u ^ 2
            + (pr - 1) * a ^ (pr - 2) * v ^ 2
          ≤ 2 * (pr - 1) * aLo ^ (pr - 2) * L ^ 2 * eps ^ 2 := by
        calc (pr - 1) * a ^ (pr - 2) * u ^ 2 + (pr - 1) * a ^ (pr - 2) * v ^ 2
            = ((pr - 1) * a ^ (pr - 2)) * (u ^ 2 + v ^ 2) := by ring
          _ ≤ ((pr - 1) * aLo ^ (pr - 2)) * (2 * L ^ 2 * eps ^ 2) := hterm
          _ = 2 * (pr - 1) * aLo ^ (pr - 2) * L ^ 2 * eps ^ 2 := by ring
      have hsum_bound : (a + u) ^ pr + (a + v) ^ pr ≤ 2 * a ^ pr + S * eps ^ 2 := by
        have hsumxy := add_le_add hquadX hquadY
        have h_expand : 2 * a ^ pr + S * eps ^ 2
            = 2 * a ^ pr + pr * (2 * (Kc + Kd)) * eps ^ 2
              + 2 * (pr - 1) * aLo ^ (pr - 2) * L ^ 2 * eps ^ 2 := by
          unfold S; ring
        rw [h_expand]
        have hmid : (a ^ pr + pr * a ^ (pr - 1) * u + (pr - 1) * a ^ (pr - 2) * u ^ 2)
              + (a ^ pr + pr * a ^ (pr - 1) * v + (pr - 1) * a ^ (pr - 2) * v ^ 2)
            = 2 * a ^ pr + (pr * a ^ (pr - 1) * u + pr * a ^ (pr - 1) * v)
              + ((pr - 1) * a ^ (pr - 2) * u ^ 2
                + (pr - 1) * a ^ (pr - 2) * v ^ 2) := by ring
        linarith only [hsumxy, hmid, hlin_term, hquad_term]
      let Am : ℝ := 2 ^ (1 / pr) * a
      have hAmpos : 0 < Am := by
        unfold Am
        have h1 : 0 < (2:ℝ) ^ (1 / pr) := Real.rpow_pos_of_pos (by norm_num) _
        positivity
      have hAm_pow : Am ^ pr = 2 * a ^ pr := by
        unfold Am
        have h1 : (2 ^ (1 / pr) * a) ^ pr = (2 ^ (1 / pr)) ^ pr * a ^ pr :=
          Real.mul_rpow (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).le ha_pos.le
        have h2 : ((2:ℝ) ^ (1 / pr)) ^ pr = 2 := by
          rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (1 / pr) pr]
          have hm : (1 / pr) * pr = 1 := by field_simp [hppos.ne']
          rw [hm, Real.rpow_one]
        rw [h1, h2]
      have hsum_le_Am : (a + u) ^ pr + (a + v) ^ pr ≤ Am ^ pr + S * eps ^ 2 := by
        rw [hAm_pow]; exact hsum_bound
      have hXsum_nonneg : 0 ≤ (a + u) ^ pr + (a + v) ^ pr := by
        have h1 := Real.rpow_nonneg hXpos.le pr
        have h2 := Real.rpow_nonneg hYpos.le pr
        linarith only [h1, h2]
      have hroot_le1 : ((a + u) ^ pr + (a + v) ^ pr) ^ (1 / pr)
          ≤ (Am ^ pr + S * eps ^ 2) ^ (1 / pr) :=
        Real.rpow_le_rpow hXsum_nonneg hsum_le_Am (by positivity : 0 ≤ 1 / pr)
      have hAmpr_pos : 0 < Am ^ pr := Real.rpow_pos_of_pos hAmpos pr
      have hD_nonneg : 0 ≤ S * eps ^ 2 := mul_nonneg hSpos.le (sq_nonneg eps)
      have hfactor : Am ^ pr + S * eps ^ 2 = Am ^ pr * (1 + (S * eps ^ 2) / Am ^ pr) := by
        field_simp [hAmpr_pos.ne']
      have hDdiv_nonneg : 0 ≤ (S * eps ^ 2) / Am ^ pr := div_nonneg hD_nonneg hAmpr_pos.le
      have hBern2 := rpow_one_add_le_one_add_mul_self (s := (S * eps ^ 2) / Am ^ pr)
        (p := 1 / pr)
        (by linarith only [hDdiv_nonneg])
        (by positivity : 0 ≤ 1 / pr)
        (by rw [div_le_one hppos]; linarith only [hpr_gt1] : 1 / pr ≤ 1)
      have hroot_le2 : (Am ^ pr + S * eps ^ 2) ^ (1 / pr)
          ≤ Am * (1 + (1 / pr) * ((S * eps ^ 2) / Am ^ pr)) := by
        calc (Am ^ pr + S * eps ^ 2) ^ (1 / pr)
            = (Am ^ pr * (1 + (S * eps ^ 2) / Am ^ pr)) ^ (1 / pr) := by rw [hfactor]
          _ = (Am ^ pr) ^ (1 / pr) * (1 + (S * eps ^ 2) / Am ^ pr) ^ (1 / pr) := by
              rw [Real.mul_rpow (x := Am ^ pr) (y := 1 + (S * eps ^ 2) / Am ^ pr)
                (z := 1 / pr) hAmpr_pos.le (by positivity)]
          _ = Am * (1 + (S * eps ^ 2) / Am ^ pr) ^ (1 / pr) := by
              have hAmroot : (Am ^ pr) ^ (1 / pr) = Am := by
                rw [← Real.rpow_mul hAmpos.le pr (1 / pr)]
                have hm : pr * (1 / pr) = 1 := by field_simp [hppos.ne']
                rw [hm, Real.rpow_one]
              rw [hAmroot]
          _ ≤ Am * (1 + (1 / pr) * ((S * eps ^ 2) / Am ^ pr)) :=
              mul_le_mul_of_nonneg_left hBern2 hAmpos.le
      have hpow2_sub : (2:ℝ) ^ (1 / pr) / 2 = 2 ^ (1 / pr - 1) := by
        simpa [Real.rpow_one] using
          (Real.rpow_sub (by norm_num : (0:ℝ) < 2) (1 / pr) (1:ℝ)).symm
      have ha_ratio : a / a ^ pr = a ^ (1 - pr) := by
        rw [Real.rpow_sub ha_pos (1:ℝ) pr, Real.rpow_one]
      have ha_sub_le : a ^ (1 - pr) ≤ aLo ^ (1 - pr) :=
        Real.rpow_le_rpow_of_nonpos haLo_pos ha_ge_aLo (by linarith only [hpr_gt1])
      have hratio_le : Am / Am ^ pr ≤ Qmain := by
        have hpow2pos : 0 < (2:ℝ) ^ (1 / pr - 1) := Real.rpow_pos_of_pos (by norm_num) _
        have hratio : Am / Am ^ pr = 2 ^ (1 / pr - 1) * a ^ (1 - pr) := by
          unfold Am
          rw [hAm_pow]
          have hapr_pos : 0 < a ^ pr := Real.rpow_pos_of_pos ha_pos pr
          calc (2 ^ (1 / pr) * a) / (2 * a ^ pr)
              = ((2 ^ (1 / pr)) / 2) * (a / a ^ pr) := by
                field_simp [hapr_pos.ne'] <;> ring
            _ = 2 ^ (1 / pr - 1) * a ^ (1 - pr) := by rw [hpow2_sub, ha_ratio]
        rw [hratio]
        unfold Qmain
        exact mul_le_mul_of_nonneg_left ha_sub_le hpow2pos.le
      have hupper_eq : Am * (1 + (1 / pr) * ((S * eps ^ 2) / Am ^ pr))
          = Am + (1 / pr) * (Am / Am ^ pr) * (S * eps ^ 2) := by
        field_simp [hAmpr_pos.ne'] <;> ring
      have hratio_term : (1 / pr) * (Am / Am ^ pr) * (S * eps ^ 2)
          ≤ (1 / pr) * Qmain * (S * eps ^ 2) := by
        have hcoef : 0 ≤ 1 / pr := by positivity
        have h1 := mul_le_mul_of_nonneg_left hratio_le hcoef
        exact mul_le_mul_of_nonneg_right h1 hD_nonneg
      have hroot_le : ((a + u) ^ pr + (a + v) ^ pr) ^ (1 / pr)
          ≤ Am + ((1 / pr) * Qmain * S) * eps ^ 2 := by
        calc ((a + u) ^ pr + (a + v) ^ pr) ^ (1 / pr)
            ≤ (Am ^ pr + S * eps ^ 2) ^ (1 / pr) := hroot_le1
          _ ≤ Am * (1 + (1 / pr) * ((S * eps ^ 2) / Am ^ pr)) := hroot_le2
          _ = Am + (1 / pr) * (Am / Am ^ pr) * (S * eps ^ 2) := hupper_eq
          _ ≤ Am + (1 / pr) * Qmain * (S * eps ^ 2) := by
              linarith only [hratio_term]
          _ = Am + ((1 / pr) * Qmain * S) * eps ^ 2 := by ring
      have hF0'eq : F0' x = 2 * eps * (a + u) := by
        unfold F0' u; ring
      have hF1'eq : F1' x = -(2 * eps * (a + v)) := by
        unfold F1' v; ring
      have hF2'eq : F2' x = 0 := rfl
      have h2epos : 0 < 2 * eps := by positivity
      have hnorm_eq : ‖WithLp.toLp p
            (vec3 hn ((F0' x:ℝ):ℂ) ((F1' x:ℝ):ℂ) ((F2' x:ℝ):ℂ))‖
          = 2 * eps * ((a + u) ^ pr + (a + v) ^ pr) ^ (1 / pr) := by
        rw [norm_toLp_fin_vec3 hn p hp0]
        simp only [Complex.norm_real, Real.norm_eq_abs]
        change (|F0' x| ^ pr + |F1' x| ^ pr + |F2' x| ^ pr) ^ (1 / pr) = _
        rw [hF0'eq, hF1'eq, hF2'eq]
        rw [abs_of_pos (mul_pos h2epos hXpos), abs_neg,
          abs_of_pos (mul_pos h2epos hYpos), abs_zero]
        have hzero : (0:ℝ) ^ pr = 0 := Real.zero_rpow hppos.ne'
        have hpow0 : (2 * eps * (a + u)) ^ pr = (2 * eps) ^ pr * (a + u) ^ pr :=
          Real.mul_rpow (x := 2 * eps) (y := a + u) (z := pr)
            h2epos.le hXpos.le
        have hpow1 : (2 * eps * (a + v)) ^ pr = (2 * eps) ^ pr * (a + v) ^ pr :=
          Real.mul_rpow (x := 2 * eps) (y := a + v) (z := pr)
            h2epos.le hYpos.le
        rw [hpow0, hpow1, hzero, add_zero, ← mul_add]
        have h2epr_nonneg : 0 ≤ (2 * eps) ^ pr := Real.rpow_nonneg h2epos.le pr
        rw [Real.mul_rpow (x := (2 * eps) ^ pr)
          (y := (a + u) ^ pr + (a + v) ^ pr) (z := 1 / pr)
          h2epr_nonneg hXsum_nonneg]
        have h2eroot : ((2 * eps) ^ pr) ^ (1 / pr) = 2 * eps := by
          rw [← Real.rpow_mul h2epos.le pr (1 / pr)]
          have hm : pr * (1 / pr) = 1 := by field_simp [hppos.ne']
          rw [hm, Real.rpow_one]
        rw [h2eroot]
      have h2pow : (2:ℝ) * 2 ^ (1 / pr) = 2 ^ (1 + 1 / pr) := by
        calc (2:ℝ) * 2 ^ (1 / pr) = 2 ^ (1:ℝ) * 2 ^ (1 / pr) := by rw [Real.rpow_one]
          _ = 2 ^ ((1:ℝ) + 1 / pr) :=
              (Real.rpow_add (by norm_num : (0:ℝ) < 2) 1 (1 / pr)).symm
      calc ‖WithLp.toLp p
            (vec3 hn ((F0' x:ℝ):ℂ) ((F1' x:ℝ):ℂ) ((F2' x:ℝ):ℂ))‖
          = 2 * eps * ((a + u) ^ pr + (a + v) ^ pr) ^ (1 / pr) := hnorm_eq
        _ ≤ 2 * eps * (Am + ((1 / pr) * Qmain * S) * eps ^ 2) :=
            mul_le_mul_of_nonneg_left hroot_le h2epos.le
        _ = 2 * (2 ^ (1 / pr)) * (a * eps) + C * eps ^ 3 := by
            unfold Am C
            ring
        _ = 2 ^ (1 + 1 / pr) * (a * eps) + C * eps ^ 3 := by
            rw [h2pow]
    have hKbound_nonneg : 0 ≤ 2 ^ (1 + 1 / pr) * (a * eps) + C * eps ^ 3 := by
      have h1 : 0 < (2:ℝ) ^ (1 + 1 / pr) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    have hdist : ∀ s t : unitInterval,
        dist (WithLp.toLp p (γ s)) (WithLp.toLp p (γ t))
          ≤ (2 ^ (1 + 1 / pr) * (a * eps) + C * eps ^ 3) * |(s:ℝ) - (t:ℝ)| := by
      have hd := complex_vec3_dist_le_of_deriv_norm_le (n := n) hn p hp0
        (f0 := F0) (f1 := F1) (f2 := F2)
        (f0' := F0') (f1' := F1') (f2' := F2')
        hKbound_nonneg hs_deriv hpoint
      intro s t
      have hsγ : γ s = vec3 hn
          ((F0 (s:ℝ):ℝ):ℂ) ((F1 (s:ℝ):ℝ):ℂ) ((F2 (s:ℝ):ℝ):ℂ) := by simp [γ]
      have htγ : γ t = vec3 hn
          ((F0 (t:ℝ):ℝ):ℂ) ((F1 (t:ℝ):ℝ):ℂ) ((F2 (t:ℝ):ℝ):ℂ) := by simp [γ]
      rw [hsγ, htγ]
      simpa [pr] using hd s t
    have hvar : curveLength p γ ≤ ENNReal.ofReal
        (2 ^ (1 + 1 / pr) * (a * eps) + C * eps ^ 3) := by
      unfold curveLength
      exact eVariationOn_univ_le_of_dist_le
        (fun t : unitInterval => WithLp.toLp p (γ t)) hKbound_nonneg hdist
    have hfinal_bound : 2 ^ (1 + 1 / pr) * (a * eps) + C * eps ^ 3
        = 2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * eps ^ 3 := by
      simp [pr, a, qr]
    rwa [hfinal_bound] at hvar
  · -- midpoint not in span
    let tmid : unitInterval := ⟨1 / 2, by norm_num⟩
    let r0 : ℝ := rlt2 qr a 0
    have hr0pos : 0 < r0 := by
      unfold r0 rlt2
      have hT0pos : 0 < hT qr 0 := hT_pos hqpos (by norm_num : |(0:ℝ)| ≤ 1/4)
      exact Real.rpow_pos_of_pos (div_pos hCpos hT0pos) _
    have hT0 : hT qr 0 = 2 := by
      unfold hT
      simp only [add_zero, sub_zero, Real.one_rpow]
      norm_num
    have haq : a ^ qr = 1 / hS qr eps := by
      have hap := hA_pow hq1 hqpos.ne' hepsabs
      simpa [a] using hap
    have hSpos : 0 < hS qr eps := hS_pos hq1 hepsabs
    have hr0pow : r0 ^ qr = (hS qr eps - 1) / (2 * hS qr eps) := by
      unfold r0 rlt2
      have hbasepos : 0 < hClt2 qr a / hT qr 0 := by
        apply div_pos hCpos
        exact hT_pos hqpos (by norm_num : |(0:ℝ)| ≤ 1/4)
      rw [← Real.rpow_mul hbasepos.le (1 / qr) qr]
      have hm : (1 / qr) * qr = 1 := by field_simp [hqpos.ne']
      rw [hm, Real.rpow_one, hT0]
      unfold hClt2
      rw [haq]
      field_simp [hSpos.ne'] <;> ring
    have hdiff_pow : a ^ qr < r0 ^ qr := by
      rw [hr0pow, haq]
      have hnum : (2:ℝ) < hS qr eps - 1 := by linarith only [hS_gt3]
      have h2eq : (1:ℝ) / hS qr eps = 2 / (2 * hS qr eps) := by
        field_simp [hSpos.ne'] <;> ring
      rw [h2eq]
      have hdiff_frac : (2:ℝ) / (2 * hS qr eps) - (hS qr eps - 1) / (2 * hS qr eps)
          = (3 - hS qr eps) / (2 * hS qr eps) := by
        field_simp [hSpos.ne'] <;> ring
      have hneg : (3 - hS qr eps) / (2 * hS qr eps) < 0 := by
        apply div_neg_of_neg_of_pos
        · linarith only [hS_gt3]
        · positivity
      linarith only [hdiff_frac, hneg]
    have ha_lt_r0 : a < r0 := by
      by_contra hnot
      have hle : r0 ≤ a := not_lt.mp hnot
      have hrpow_le : r0 ^ qr ≤ a ^ qr :=
        Real.rpow_le_rpow hr0pos.le hle hqpos.le
      linarith only [hrpow_le, hdiff_pow]
    have hxm_eq : xm n hn q eps =
        vec3 hn ((a * (1 - eps) : ℝ):ℂ) ((a * (1 + eps) : ℝ):ℂ) ((a : ℝ):ℂ) := by
      simp [xm, a, qr]
    have hxp_eq : xp n hn q eps =
        vec3 hn ((a * (1 + eps) : ℝ):ℂ) ((a * (1 - eps) : ℝ):ℂ) ((a : ℝ):ℂ) := by
      simp [xp, a, qr]
    have hi01 : i0 hn ≠ i1 hn := by
      intro h
      have hv := congrArg Fin.val h
      norm_num [i0, i1] at hv
    have hi02 : i0 hn ≠ i2 hn := by
      intro h
      have hv := congrArg Fin.val h
      norm_num [i0, i2] at hv
    have hi12 : i1 hn ≠ i2 hn := by
      intro h
      have hv := congrArg Fin.val h
      norm_num [i1, i2] at hv
    have hxm_i0 : xm n hn q eps (i0 hn) = ((a * (1 - eps) : ℝ):ℂ) := by
      rw [hxm_eq]; simp [vec3]
    have hxm_i1 : xm n hn q eps (i1 hn) = ((a * (1 + eps) : ℝ):ℂ) := by
      rw [hxm_eq]
      simp [vec3, hi01.symm, hi12]
    have hxm_i2 : xm n hn q eps (i2 hn) = ((a : ℝ):ℂ) := by
      rw [hxm_eq]
      simp [vec3, hi02.symm, hi12.symm]
    have hxp_i0 : xp n hn q eps (i0 hn) = ((a * (1 + eps) : ℝ):ℂ) := by
      rw [hxp_eq]; simp [vec3]
    have hxp_i1 : xp n hn q eps (i1 hn) = ((a * (1 - eps) : ℝ):ℂ) := by
      rw [hxp_eq]
      simp [vec3, hi01.symm, hi12]
    have hxp_i2 : xp n hn q eps (i2 hn) = ((a : ℝ):ℂ) := by
      rw [hxp_eq]
      simp [vec3, hi02.symm, hi12.symm]
    have hsmid : sfun (tmid:ℝ) = 0 := by
      have hco : ((tmid : unitInterval) : ℝ) = 1 / 2 := by simp [tmid]
      unfold sfun
      rw [hco]; ring
    have hrmid : rfun (tmid:ℝ) = r0 := by
      unfold rfun r0
      rw [hsmid]
    have hF0mid : F0 (tmid:ℝ) = r0 := by
      unfold F0; rw [hrmid, hsmid]; ring
    have hF1mid : F1 (tmid:ℝ) = r0 := by
      unfold F1; rw [hrmid, hsmid]; ring
    have hF2mid : F2 (tmid:ℝ) = a := rfl
    have hγmid : γ tmid =
        vec3 hn ((r0:ℝ):ℂ) ((r0:ℝ):ℂ) ((a:ℝ):ℂ) := by
      simp [γ, hF0mid, hF1mid, hF2mid]
    have hγmid_i0 : γ tmid (i0 hn) = ((r0:ℝ):ℂ) := by
      rw [hγmid]; simp [vec3]
    have hγmid_i1 : γ tmid (i1 hn) = ((r0:ℝ):ℂ) := by
      rw [hγmid]
      simp [vec3, hi01.symm, hi12]
    have hγmid_i2 : γ tmid (i2 hn) = ((a:ℝ):ℂ) := by
      rw [hγmid]
      simp [vec3, hi02.symm, hi12.symm]
    change γ tmid ∉ Submodule.span ℂ {xm n hn q eps, xp n hn q eps}
    intro hmem
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨c1, c2, hcomb⟩ := hmem
    have hcoord0 := congrFun hcomb (i0 hn)
    have hcoord1 := congrFun hcomb (i1 hn)
    have hcoord2 := congrFun hcomb (i2 hn)
    have h0 : c1 * ((a * (1 - eps) : ℝ):ℂ) + c2 * ((a * (1 + eps) : ℝ):ℂ)
        = ((r0:ℝ):ℂ) := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxm_i0, hxp_i0, hγmid_i0]
        using hcoord0
    have h1 : c1 * ((a * (1 + eps) : ℝ):ℂ) + c2 * ((a * (1 - eps) : ℝ):ℂ)
        = ((r0:ℝ):ℂ) := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxm_i1, hxp_i1, hγmid_i1]
        using hcoord1
    have h2 : c1 * ((a:ℝ):ℂ) + c2 * ((a:ℝ):ℂ) = ((a:ℝ):ℂ) := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxm_i2, hxp_i2, hγmid_i2]
        using hcoord2
    have haC : ((a:ℝ):ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith only [ha_pos, hre]
    have hsumc : c1 + c2 = 1 := by
      have h2' : (c1 + c2) * ((a:ℝ):ℂ) = 1 * ((a:ℝ):ℂ) := by
        rw [add_mul, one_mul]
        exact h2
      exact mul_right_cancel₀ haC h2'
    have hrealcoeff : ∀ c1 c2 : ℂ,
        c1 * ((a * (1 - eps) : ℝ):ℂ) + c2 * ((a * (1 + eps) : ℝ):ℂ)
        + (c1 * ((a * (1 + eps) : ℝ):ℂ) + c2 * ((a * (1 - eps) : ℝ):ℂ))
        = ((2 * a : ℝ):ℂ) * (c1 + c2) := by
      intro c1 c2
      push_cast
      ring
    have hsum01 : ((2 * a : ℝ):ℂ) * (c1 + c2) = ((2 * r0 : ℝ):ℂ) := by
      have hsum : (c1 * ((a * (1 - eps) : ℝ):ℂ) + c2 * ((a * (1 + eps) : ℝ):ℂ))
          + (c1 * ((a * (1 + eps) : ℝ):ℂ) + c2 * ((a * (1 - eps) : ℝ):ℂ))
          = ((r0:ℝ):ℂ) + ((r0:ℝ):ℂ) := by rw [h0, h1]
      have hsum2 : ((r0:ℝ):ℂ) + ((r0:ℝ):ℂ) = ((2 * r0 : ℝ):ℂ) := by
        push_cast; ring
      calc ((2 * a : ℝ):ℂ) * (c1 + c2)
          = (c1 * ((a * (1 - eps) : ℝ):ℂ) + c2 * ((a * (1 + eps) : ℝ):ℂ))
            + (c1 * ((a * (1 + eps) : ℝ):ℂ) + c2 * ((a * (1 - eps) : ℝ):ℂ)) :=
              (hrealcoeff c1 c2).symm
        _ = ((r0:ℝ):ℂ) + ((r0:ℝ):ℂ) := hsum
        _ = ((2 * r0 : ℝ):ℂ) := hsum2
    have hr0_eq_a : r0 = a := by
      have h := hsum01
      rw [hsumc, mul_one] at h
      have hre := congrArg Complex.re h
      simp at hre
      linarith only [hre]
    linarith only [ha_lt_r0, hr0_eq_a]

end OMA.S_mo_199839_Proof

set_option maxHeartbeats 2000000 in
lemma span_lower_subcaseB_lt2 {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (hpgt1 : 1 < p.toReal) (hplt2 : p.toReal < 2)
    (hq1 : 1 < q.toReal) (hq2 : q.toReal ≠ 2) :
    ∃ C > 0, ∃ δ > 0, ∀ (eps : ℝ) (z : Coordinates n) (c : ℂ),
      0 < eps → eps ≤ δ → ‖c‖ = 1 →
      z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n)) →
      ‖WithLp.toLp q z‖ = 1 →
      ‖z (i0 hn)‖ = ‖z (i1 hn)‖ →
      (hCq q.toReal + hA q.toReal eps) / 2 ≤ ‖z (i2 hn)‖ →
      2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * eps ^ (p.toReal + 1)
        ≤ ‖WithLp.toLp p (z - xm n hn q eps)‖
          + ‖WithLp.toLp p (c • xp n hn q eps - z)‖ := by
  obtain ⟨δA, hδA, cδ1, hcδ1, cδ2, hcδ2, hAb⟩ := hCq_sub_hA_bounds hq1 hq2
  let pr := p.toReal
  have hqpos : 0 < q.toReal := by linarith
  have hcq_pos : 0 < hCq q.toReal := hCq_pos
  have hcq_lt1 : hCq q.toReal < 1 := hCq_lt_one hqpos
  have hprpos : 0 < pr := by unfold pr; linarith
  have hpr_gt1 : 1 < pr := hpgt1
  have hpr_lt2 : pr < 2 := hplt2
  let Q : ℝ := (1 / pr) * (2 : ℝ) ^ (1 / pr - 1)
  have hQpos : 0 < Q := by
    unfold Q
    have h1 : 0 < (2 : ℝ) ^ (1 / pr - 1) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  let K : ℝ := ((2 : ℝ) ^ (1 + 1 / pr)) ^ (pr - 1)
  have hKpos : 0 < K := by
    unfold K
    exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _) _
  let C : ℝ := Q * cδ1 ^ pr / K
  have hCpos : 0 < C := by
    unfold C
    exact div_pos (mul_pos hQpos (Real.rpow_pos_of_pos hcδ1 _)) hKpos
  let δ0 : ℝ := min δA (min 1 (hCq q.toReal / (2 * cδ2)))
  have hδ0pos : 0 < δ0 := by
    apply lt_min hδA
    apply lt_min (by norm_num)
    exact div_pos hcq_pos (by positivity)
  refine ⟨C, hCpos, δ0, hδ0pos, ?_⟩
  intro eps z c heps0 hepsδ hc hspan hunit heqnorm hcaseB
  have hepsδA : eps ≤ δA := le_trans hepsδ (min_le_left _ _)
  have hinner : eps ≤ min 1 (hCq q.toReal / (2 * cδ2)) :=
    le_trans hepsδ (min_le_right _ _)
  have heps1 : eps ≤ 1 := le_trans hinner (min_le_left _ _)
  have heps_ratio : eps ≤ hCq q.toReal / (2 * cδ2) :=
    le_trans hinner (min_le_right _ _)
  obtain ⟨hδlower, hδupper, hAcq, hApos⟩ := hAb eps heps0 hepsδA
  let a := hA q.toReal eps
  let d := a * eps
  let δ := hCq q.toReal - a
  have ha0 : 0 < a := hApos
  have hd0 : 0 < d := mul_pos ha0 heps0
  have hδpos : 0 < δ := by linarith only [hAcq]
  have hδlow : cδ1 * eps ^ 2 ≤ δ := by simpa [δ, a] using hδlower
  have hδhigh : δ ≤ cδ2 * eps ^ 2 := by simpa [δ, a] using hδupper
  have heps2le1 : eps ^ 2 ≤ 1 := by nlinarith only [heps0, heps1]
  have hratio_mul : cδ2 * eps ≤ hCq q.toReal / 2 := by
    have h := mul_le_mul_of_nonneg_right heps_ratio hcδ2.le
    have hs : cδ2 * (hCq q.toReal / (2 * cδ2)) = hCq q.toReal / 2 := by
      field_simp [hcδ2.ne']
    linarith only [h, hs]
  have ha_ge_half : hCq q.toReal / 2 ≤ a := by
    have hsq : eps ^ 2 ≤ eps := by nlinarith only [heps0, heps1]
    have hmul : cδ2 * eps ^ 2 ≤ cδ2 * eps :=
      mul_le_mul_of_nonneg_left hsq hcδ2.le
    have hδ_le : δ ≤ hCq q.toReal / 2 :=
      le_trans hδhigh (le_trans hmul hratio_mul)
    have hδeq : δ = hCq q.toReal - a := rfl
    linarith only [hδ_le, hδeq]
  have ha_le1 : a ≤ 1 := by linarith only [hAcq, hcq_lt1]
  have hd_le_eps : d ≤ eps := by
    have h : a * eps ≤ 1 * eps := mul_le_mul_of_nonneg_right ha_le1 heps0.le
    simpa [d] using h
  let M : ℝ := (2 : ℝ) ^ (1 + 1 / pr) * d
  have hδM : δ ≤ M := by
    have hδ_le_cde : δ ≤ (cδ2 * eps) * eps := by
      calc δ ≤ cδ2 * eps ^ 2 := hδhigh
        _ = (cδ2 * eps) * eps := by ring
    have hmul_eps : (cδ2 * eps) * eps ≤ (hCq q.toReal / 2) * eps :=
      mul_le_mul_of_nonneg_right hratio_mul heps0.le
    have hge_a : (hCq q.toReal / 2) * eps ≤ a * eps :=
      mul_le_mul_of_nonneg_right ha_ge_half heps0.le
    have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + 1 / pr) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hd_nonneg : 0 ≤ d := hd0.le
    have hfac0 := mul_le_mul_of_nonneg_right hpow_ge_one hd_nonneg
    have hfac : d ≤ (2 : ℝ) ^ (1 + 1 / pr) * d := by simpa using hfac0
    calc δ ≤ (cδ2 * eps) * eps := hδ_le_cde
      _ ≤ (hCq q.toReal / 2) * eps := hmul_eps
      _ ≤ a * eps := hge_a
      _ = d := rfl
      _ ≤ (2 : ℝ) ^ (1 + 1 / pr) * d := hfac
  have hMpos : 0 < M := by
    unfold M
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hd0
  have hMpow : M ^ pr = 2 * (2 * d) ^ pr := by
    have hd_nonneg : 0 ≤ d := hd0.le
    have hf_pos : 0 < (2 : ℝ) ^ (1 + 1 / pr) := Real.rpow_pos_of_pos (by norm_num) _
    calc M ^ pr
        = ((2 : ℝ) ^ (1 + 1 / pr)) ^ pr * d ^ pr := by
            unfold M
            exact Real.mul_rpow hf_pos.le hd_nonneg
      _ = (2 : ℝ) ^ (pr + 1) * d ^ pr := by
            have hmul : ((2 : ℝ) ^ (1 + 1 / pr)) ^ pr
                = (2 : ℝ) ^ ((1 + 1 / pr) * pr) :=
              (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (1 + 1 / pr) pr).symm
            have hexp : (1 + 1 / pr) * pr = pr + 1 := by field_simp [hprpos.ne']
            rw [hmul, hexp]
      _ = (2 * (2 : ℝ) ^ pr) * d ^ pr := by
            rw [Real.rpow_add (by norm_num : (0:ℝ) < 2) pr 1, Real.rpow_one]
            ring
      _ = 2 * ((2 * d) ^ pr) := by
            rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd_nonneg]
            ring
  have hu3 : ∀ k, k ≠ i0 hn → k ≠ i1 hn → k ≠ i2 hn → (z - xm n hn q eps) k = 0 := by
    intro k h0 h1 h2
    have hz0 := mem_span_xm_xp_zero_outside hn q eps hspan h0 h1 h2
    have hxm0 := xm_zero_outside hn q eps h0 h1 h2
    simp [hz0, hxm0]
  have hw3 : ∀ k, k ≠ i0 hn → k ≠ i1 hn → k ≠ i2 hn → (c • xp n hn q eps - z) k = 0 := by
    intro k h0 h1 h2
    have hz0 := mem_span_xm_xp_zero_outside hn q eps hspan h0 h1 h2
    have hxp0 := xp_zero_outside hn q eps h0 h1 h2
    simp [hz0, hxp0]
  let u : Coordinates n := z - xm n hn q eps
  let w : Coordinates n := c • xp n hn q eps - z
  have hAB0 : 2 * d ≤ ‖u (i0 hn)‖ + ‖w (i0 hn)‖ := by
    have hsum : u (i0 hn) + w (i0 hn)
        = c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ) := by
      simp [u, w, xm, xp, vec3_i0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
    have htri := norm_add_le (u (i0 hn)) (w (i0 hn))
    rw [hsum] at htri
    have hD2 := D_norm_sq_formula a eps c hc
    have hge : (2 * d) ^ 2 ≤ ‖c * ((a * (1 + eps) : ℝ) : ℂ) - ((a * (1 - eps) : ℝ) : ℂ)‖ ^ 2 := by
      rw [hD2]
      have hc1pos : 0 ≤ ‖c - 1‖ ^ 2 := sq_nonneg _
      have hfac : 0 ≤ 1 - eps ^ 2 := by linarith only [heps2le1]
      have hd2 : (2 * d) ^ 2 = a ^ 2 * (4 * eps ^ 2) := by simp only [d]; ring
      rw [hd2]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hfac hc1pos]) (sq_nonneg a)
    have hnorm_ge := le_of_sq_le_sq hge (norm_nonneg _)
    linarith only [htri, hnorm_ge]
  have hAB1 : 2 * d ≤ ‖u (i1 hn)‖ + ‖w (i1 hn)‖ := by
    have hsum : u (i1 hn) + w (i1 hn)
        = c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ) := by
      simp [u, w, xm, xp, vec3_i1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]
    have htri := norm_add_le (u (i1 hn)) (w (i1 hn))
    rw [hsum] at htri
    have hD2 := D1_norm_sq_formula a eps c hc
    have hge : (2 * d) ^ 2 ≤ ‖c * ((a * (1 - eps) : ℝ) : ℂ) - ((a * (1 + eps) : ℝ) : ℂ)‖ ^ 2 := by
      rw [hD2]
      have hc1pos : 0 ≤ ‖c - 1‖ ^ 2 := sq_nonneg _
      have hfac : 0 ≤ 1 - eps ^ 2 := by linarith only [heps2le1]
      have hd2 : (2 * d) ^ 2 = a ^ 2 * (4 * eps ^ 2) := by simp only [d]; ring
      rw [hd2]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hfac hc1pos]) (sq_nonneg a)
    have hnorm_ge := le_of_sq_le_sq hge (norm_nonneg _)
    linarith only [htri, hnorm_ge]
  have hC2 : δ ≤ ‖u (i2 hn)‖ + ‖w (i2 hn)‖ := by
    set rad := ‖z (i2 hn)‖
    have ha_norm : ‖((a : ℝ) : ℂ)‖ = a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0.le]
    have hca : ‖c * ((a : ℝ) : ℂ)‖ = a := by rw [norm_mul, hc, one_mul, ha_norm]
    have hrad_minus : δ / 2 ≤ rad - a := by
      have hδeq : δ = hCq q.toReal - a := rfl
      have h := hcaseB
      linarith only [h, hδeq]
    have h1 : rad - a ≤ ‖u (i2 hn)‖ := by
      have hu2 : u (i2 hn) = z (i2 hn) - ((a : ℝ) : ℂ) := by
        simp [u, xm, vec3_i2, a]
      rw [hu2]
      have htri := norm_add_le (z (i2 hn) - ((a : ℝ) : ℂ)) ((a : ℝ) : ℂ)
      have hsum : z (i2 hn) - ((a : ℝ) : ℂ) + ((a : ℝ) : ℂ) = z (i2 hn) := by ring
      rw [hsum, ha_norm] at htri
      linarith only [htri]
    have h2 : rad - a ≤ ‖w (i2 hn)‖ := by
      have hw2 : w (i2 hn) = c * ((a : ℝ) : ℂ) - z (i2 hn) := by
        simp [w, xp, vec3_i2, a]
      rw [hw2]
      have htri := norm_add_le (z (i2 hn) - c * ((a : ℝ) : ℂ)) (c * ((a : ℝ) : ℂ))
      have hsum : z (i2 hn) - c * ((a : ℝ) : ℂ) + c * ((a : ℝ) : ℂ) = z (i2 hn) := by ring
      rw [hsum, hca] at htri
      have hrev : ‖z (i2 hn) - c * ((a : ℝ) : ℂ)‖
          = ‖c * ((a : ℝ) : ℂ) - z (i2 hn)‖ := norm_sub_rev _ _
      rw [hrev] at htri
      linarith only [htri]
    linarith only [h1, h2, hrad_minus]
  have hmink := minkowski_coord_lower hn p hp0 u w hu3 hw3
    (2 * d) (2 * d) δ (by positivity) (by positivity) hδpos.le hAB0 hAB1 hC2
  have hbase_eq : ((2 * d) ^ pr + (2 * d) ^ pr + δ ^ pr) ^ (1 / pr)
      = (M ^ pr + δ ^ pr) ^ (1 / pr) := by
    rw [hMpow]
    congr 1
    ring
  have hconcave := rpow_add_lower_concave (r := pr) (A := M ^ pr) (B := δ ^ pr)
    hpr_gt1 hpr_lt2
    (Real.rpow_pos_of_pos hMpos pr)
    (Real.rpow_nonneg hδpos.le pr)
    (Real.rpow_le_rpow hδpos.le hδM hprpos.le)
  have hMroot : (M ^ pr) ^ (1 / pr) = M := by
    rw [← Real.rpow_mul hMpos.le pr (1 / pr)]
    have hm : pr * (1 / pr) = 1 := by field_simp [hprpos.ne']
    rw [hm, Real.rpow_one]
  have hMden : (M ^ pr) ^ (1 - 1 / pr) = M ^ (pr - 1) := by
    rw [← Real.rpow_mul hMpos.le pr (1 - 1 / pr)]
    congr 1
    field_simp [hprpos.ne']
  have hconcave' : M + Q * δ ^ pr / M ^ (pr - 1)
      ≤ (M ^ pr + δ ^ pr) ^ (1 / pr) := by
    have h := hconcave
    rw [hMroot, hMden] at h
    simpa [Q] using h
  have h_eps_div : eps ^ (2 * pr) / eps ^ (pr - 1) = eps ^ (pr + 1) := by
    calc eps ^ (2 * pr) / eps ^ (pr - 1)
        = eps ^ (2 * pr - (pr - 1)) := (Real.rpow_sub heps0 (2 * pr) (pr - 1)).symm
      _ = eps ^ (pr + 1) := by congr 1; ring
  have hδpow_ge : cδ1 ^ pr * eps ^ (2 * pr) ≤ δ ^ pr := by
    have hbase := Real.rpow_le_rpow (by positivity : 0 ≤ cδ1 * eps ^ 2) hδlow hprpos.le
    have hleft : (cδ1 * eps ^ 2) ^ pr = cδ1 ^ pr * eps ^ (2 * pr) := by
      rw [Real.mul_rpow hcδ1.le (sq_nonneg eps)]
      congr 1
      have hpow2 : (eps ^ 2) ^ pr = eps ^ (2 * pr) := by
        have h := (Real.rpow_mul heps0.le (2 : ℝ) pr).symm
        simpa [Real.rpow_natCast] using h
      exact hpow2
    rwa [hleft] at hbase
  have hM_le : M ≤ (2 : ℝ) ^ (1 + 1 / pr) * eps := by
    unfold M
    exact mul_le_mul_of_nonneg_left hd_le_eps (Real.rpow_pos_of_pos (by norm_num) _).le
  have hMden_le : M ^ (pr - 1) ≤ K * eps ^ (pr - 1) := by
    have h := Real.rpow_le_rpow hMpos.le hM_le (by linarith only [hpr_gt1] : 0 ≤ pr - 1)
    have hrhs : ((2 : ℝ) ^ (1 + 1 / pr) * eps) ^ (pr - 1)
        = K * eps ^ (pr - 1) := by
      unfold K
      exact Real.mul_rpow (Real.rpow_pos_of_pos (by norm_num) _).le heps0.le
    rwa [hrhs] at h
  have hKeps_pos : 0 < K * eps ^ (pr - 1) :=
    mul_pos hKpos (Real.rpow_pos_of_pos heps0 _)
  have hnum_ge : Q * (cδ1 ^ pr * eps ^ (2 * pr)) ≤ Q * δ ^ pr :=
    mul_le_mul_of_nonneg_left hδpow_ge hQpos.le
  have hfrac_eq : Q * (cδ1 ^ pr * eps ^ (2 * pr)) / (K * eps ^ (pr - 1))
      = C * eps ^ (pr + 1) := by
    unfold C
    have hdenK : K ≠ 0 := hKpos.ne'
    have hdenE : eps ^ (pr - 1) ≠ 0 := (Real.rpow_pos_of_pos heps0 _).ne'
    calc Q * (cδ1 ^ pr * eps ^ (2 * pr)) / (K * eps ^ (pr - 1))
        = (Q * cδ1 ^ pr / K) * (eps ^ (2 * pr) / eps ^ (pr - 1)) := by
          field_simp [hdenK, hdenE]
      _ = (Q * cδ1 ^ pr / K) * eps ^ (pr + 1) := by rw [h_eps_div]
      _ = C * eps ^ (pr + 1) := by unfold C; ring
  have hstep1 : C * eps ^ (pr + 1)
      ≤ Q * δ ^ pr / (K * eps ^ (pr - 1)) := by
    rw [← hfrac_eq]
    exact div_le_div_of_nonneg_right hnum_ge hKeps_pos.le
  have hQδ_nonneg : 0 ≤ Q * δ ^ pr :=
    mul_nonneg hQpos.le (Real.rpow_nonneg hδpos.le _)
  have hMden_pos : 0 < M ^ (pr - 1) := Real.rpow_pos_of_pos hMpos _
  have hstep2 : Q * δ ^ pr / (K * eps ^ (pr - 1))
      ≤ Q * δ ^ pr / M ^ (pr - 1) :=
    div_le_div_of_nonneg_left hQδ_nonneg hMden_pos hMden_le
  have hcorr_ge : C * eps ^ (pr + 1) ≤ Q * δ ^ pr / M ^ (pr - 1) :=
    le_trans hstep1 hstep2
  have hroot_ge : M + C * eps ^ (pr + 1)
      ≤ ((2 * d) ^ pr + (2 * d) ^ pr + δ ^ pr) ^ (1 / pr) := by
    rw [hbase_eq]
    linarith only [hconcave', hcorr_ge]
  have hfinal := le_trans hroot_ge hmink
  simpa [M, a, d, pr, u, w] using hfinal

lemma curveLength_ge_of_lower {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : Curve n) (c : ℂ) (t : unitInterval) {xm xp : Coordinates n}
    (hγ0 : γ 0 = xm) (hγ1 : γ 1 = c • xp) {L : ℝ}
    (hL : L ≤ ‖WithLp.toLp p (γ t - xm)‖ + ‖WithLp.toLp p (c • xp - γ t)‖) :
    ENNReal.ofReal L ≤ curveLength p γ := by
  have hed := edist_add_edist_le_curveLength (p := p) γ t
  have h0 : edist (WithLp.toLp p (γ 0)) (WithLp.toLp p (γ t))
      = ENNReal.ofReal ‖WithLp.toLp p (γ t - xm)‖ := by
    rw [hγ0, edist_toLp_eq]
    congr 1
    have hsub : WithLp.toLp p (xm - γ t)
        = - WithLp.toLp p (γ t - xm) := by
      rw [WithLp.toLp_sub, WithLp.toLp_sub]
      abel
    rw [hsub, norm_neg]
  have h1 : edist (WithLp.toLp p (γ t)) (WithLp.toLp p (γ 1))
      = ENNReal.ofReal ‖WithLp.toLp p (c • xp - γ t)‖ := by
    rw [hγ1, edist_toLp_eq]
    congr 1
    have hsub : WithLp.toLp p (γ t - c • xp)
        = - WithLp.toLp p (c • xp - γ t) := by
      rw [WithLp.toLp_sub, WithLp.toLp_sub]
      abel
    rw [hsub, norm_neg]
  calc ENNReal.ofReal L
      ≤ ENNReal.ofReal (‖WithLp.toLp p (γ t - xm)‖
          + ‖WithLp.toLp p (c • xp - γ t)‖) := ENNReal.ofReal_le_ofReal hL
    _ = ENNReal.ofReal ‖WithLp.toLp p (γ t - xm)‖
          + ENNReal.ofReal ‖WithLp.toLp p (c • xp - γ t)‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ = edist (WithLp.toLp p (γ 0)) (WithLp.toLp p (γ t))
          + edist (WithLp.toLp p (γ t)) (WithLp.toLp p (γ 1)) := by
        rw [h0, h1]
    _ ≤ curveLength p γ := hed

lemma exists_equal_norm_point {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hq1 : 1 < q.toReal) {eps : ℝ} (heps0 : 0 < eps) (heps : |eps| ≤ 1/4)
    (H : HasProjectiveGeodesics n p q) :
    ∃ (γ : Curve n) (c : ℂ) (t : unitInterval),
      IsShortest p q (xm n hn q eps) (xp n hn q eps) γ ∧
      γ 0 = xm n hn q eps ∧
      ‖c‖ = 1 ∧ γ 1 = c • xp n hn q eps ∧
      γ t ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n)) ∧
      ‖WithLp.toLp q (γ t)‖ = 1 ∧
      ‖(γ t) (i0 hn)‖ = ‖(γ t) (i1 hn)‖ := by
  have hxm1 : ‖WithLp.toLp q (xm n hn q eps)‖ = 1 :=
    xm_norm_one hn q hq1 heps
  have hxp1 : ‖WithLp.toLp q (xp n hn q eps)‖ = 1 :=
    xp_norm_one hn q hq1 heps
  have ha0 : 0 < hA q.toReal eps := hA_pos hq1 heps
  have hnonprop : ¬ ∃ c : ℂ, ‖c‖ = 1 ∧ xm n hn q eps = c • xp n hn q eps := by
    rintro ⟨c, hc, hEq⟩
    have haC : ((hA q.toReal eps : ℝ) : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith only [ha0, hre]
    have h2 := congrFun hEq (i2 hn)
    have h2' : c * ((hA q.toReal eps : ℝ) : ℂ)
        = ((hA q.toReal eps : ℝ) : ℂ) := by
      simpa [xm, xp, vec3_i2] using h2.symm
    have h2'' : c * ((hA q.toReal eps : ℝ) : ℂ)
        = 1 * ((hA q.toReal eps : ℝ) : ℂ) := by simpa using h2'
    have hc1 : c = 1 := mul_right_cancel₀ haC h2''
    have h0 := congrFun hEq (i0 hn)
    have h0' : ((hA q.toReal eps * (1 - eps) : ℝ) : ℂ)
        = ((hA q.toReal eps * (1 + eps) : ℝ) : ℂ) := by
      simpa [xm, xp, vec3_i0, hc1, Pi.smul_apply, smul_eq_mul] using h0
    have hre : hA q.toReal eps * (1 - eps)
        = hA q.toReal eps * (1 + eps) := Complex.ofReal_inj.mp h0'
    have haeps : 0 < hA q.toReal eps * eps := mul_pos ha0 heps0
    nlinarith only [hre, haeps]
  have hH := H (xm n hn q eps) (xp n hn q eps) hxm1 hxp1 hnonprop
  obtain ⟨γ, hshort⟩ := hH.1
  have hspan_all := hH.2 γ hshort
  obtain ⟨hunit, hγ0, c, hc, hγ1⟩ := hshort.1
  let f : unitInterval → ℝ := fun t => ‖γ t (i0 hn)‖ - ‖γ t (i1 hn)‖
  have hfcont : Continuous f := by
    unfold f
    apply Continuous.sub
    · exact continuous_norm.comp ((continuous_apply (i0 hn)).comp γ.continuous)
    · exact continuous_norm.comp ((continuous_apply (i1 hn)).comp γ.continuous)
  have he := abs_le.mp heps
  have h1me : 0 ≤ 1 - eps := by linarith only [he.2]
  have h1pe : 0 ≤ 1 + eps := by linarith only [he.1]
  have hxm0norm : ‖xm n hn q eps (i0 hn)‖ = hA q.toReal eps * (1 - eps) := by
    rw [xm, vec3_i0, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg ha0.le h1me)
  have hxm1norm : ‖xm n hn q eps (i1 hn)‖ = hA q.toReal eps * (1 + eps) := by
    rw [xm, vec3_i1, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg ha0.le h1pe)
  have hxp0norm : ‖xp n hn q eps (i0 hn)‖ = hA q.toReal eps * (1 + eps) := by
    rw [xp, vec3_i0, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg ha0.le h1pe)
  have hxp1norm : ‖xp n hn q eps (i1 hn)‖ = hA q.toReal eps * (1 - eps) := by
    rw [xp, vec3_i1, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg ha0.le h1me)
  have hf0 : f 0 < 0 := by
    unfold f
    rw [hγ0, hxm0norm, hxm1norm]
    have hdiff : hA q.toReal eps * (1 - eps) - hA q.toReal eps * (1 + eps)
        = -2 * (hA q.toReal eps * eps) := by ring
    rw [hdiff]
    have haeps : 0 < hA q.toReal eps * eps := mul_pos ha0 heps0
    linarith only [haeps]
  have hf1 : 0 < f 1 := by
    have hn0 : ‖(c • xp n hn q eps) (i0 hn)‖ = hA q.toReal eps * (1 + eps) := by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul, hxp0norm]
    have hn1 : ‖(c • xp n hn q eps) (i1 hn)‖ = hA q.toReal eps * (1 - eps) := by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul, hxp1norm]
    unfold f
    rw [hγ1, hn0, hn1]
    have hdiff : hA q.toReal eps * (1 + eps) - hA q.toReal eps * (1 - eps)
        = 2 * (hA q.toReal eps * eps) := by ring
    rw [hdiff]
    have haeps : 0 < hA q.toReal eps * eps := mul_pos ha0 heps0
    linarith only [haeps]
  have hmem0 : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨le_of_lt hf0, le_of_lt hf1⟩
  have hrange := intermediate_value_univ (0 : unitInterval) (1 : unitInterval) hfcont hmem0
  obtain ⟨t, ht⟩ := Set.mem_range.mp hrange
  have heqnorm : ‖γ t (i0 hn)‖ = ‖γ t (i1 hn)‖ := by
    unfold f at ht
    linarith only [ht]
  exact ⟨γ, c, t, hshort, hγ0, hc, hγ1, hspan_all t, hunit t, heqnorm⟩
lemma competitor_gt2_sharp {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (hpgt2 : 2 < p.toReal)
    (hq1 : 1 < q.toReal) (hq2 : q.toReal ≠ 2) :
    ∃ C > 0, ∃ δ > 0, ∀ eps : ℝ, 0 < eps → eps ≤ δ →
      ∃ γ : Curve n,
        Admissible q (xm n hn q eps) (xp n hn q eps) γ ∧
        curveLength p γ ≤ ENNReal.ofReal
          (2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + C * eps ^ (p.toReal + 1)) := by
  let qr := q.toReal
  let pr := p.toReal
  have hqpos : 0 < qr := by linarith
  obtain ⟨K, hKpos, δr, hδr, hRb⟩ := rgt2_deriv_bounds (q := qr) hq1 hq2
  obtain ⟨δS, hδS, mS, hmS, MS, hMS, hSB⟩ := hS_quadratic_bounds hq1 hq2
  obtain ⟨δA, hδA, cδ1, hcδ1, cδ2, hcδ2, hAb⟩ := hCq_sub_hA_bounds hq1 hq2
  let aLo : ℝ := (4 : ℝ) ^ (-1 / qr)
  have haLo_pos : 0 < aLo := by unfold aLo; positivity
  let CB : ℝ := (1 / pr) * (2 ^ (1 + 1 / pr)) *
    (2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr + 1
  have hCBpos : 0 < CB := by unfold CB; positivity
  let δM : ℝ := min (1/4) (min (1/(2*(MS+1))) δS)
  have hδMpos : 0 < δM := by
    apply lt_min (by norm_num)
    apply lt_min (by positivity) hδS
  let δ : ℝ := min δr (min δA δM)
  have hδpos : 0 < δ := lt_min hδr (lt_min hδA hδMpos)
  refine ⟨CB, hCBpos, δ, hδpos, ?_⟩
  intro eps heps0 heps
  have hepsr : eps ≤ δr := le_trans heps (min_le_left _ _)
  have hinner : eps ≤ min δA δM := le_trans heps (min_le_right _ _)
  have hepsδA : eps ≤ δA := le_trans hinner (min_le_left _ _)
  have hepsδM : eps ≤ δM := le_trans hinner (min_le_right _ _)
  have hepsle : eps ≤ 1/4 := le_trans hepsδM (min_le_left _ _)
  have hepsδS : eps ≤ δS := le_trans hepsδM (le_trans (min_le_right _ _) (min_le_right _ _))
  have heps_recip : eps ≤ 1/(2*(MS+1)) := le_trans hepsδM (le_trans (min_le_right _ _) (min_le_left _ _))
  let a := hA qr eps
  have hepsabs : |eps| ≤ 1/4 := by rw [abs_of_pos heps0]; exact hepsle
  have ha_pos : 0 < a := hA_pos hq1 hepsabs
  have hAbeps := hAb eps heps0 hepsδA
  have hAlt : a < hCq qr := hAbeps.2.2.1
  have ha_ge_aLo : aLo ≤ a := by
    have hSle4 : hS qr eps ≤ 4 := by
      have hSbd := (hSB eps (by rw [abs_of_pos heps0]; exact hepsδS)).2
      have h1 : MS * eps ^ 2 ≤ 1 := by
        have hrecip_le1 : 1 / (2 * (MS + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [hMS]
        have heps1 : eps ≤ 1 := le_trans heps_recip hrecip_le1
        have h2 : eps ^ 2 ≤ eps := by nlinarith only [heps0, heps1]
        have h3 : eps ^ 2 ≤ 1/(2*(MS+1)) := le_trans h2 heps_recip
        have h4 := mul_le_mul_of_nonneg_left h3 hMS.le
        have h5 : MS * (1/(2*(MS+1))) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; linarith only [hMS]
        linarith only [h4,h5]
      linarith only [hSbd,h1]
    have hSpos : 0 < hS qr eps := hS_pos hq1 hepsabs
    change (4:ℝ) ^ (-1 / qr) ≤ (hS qr eps) ^ (-1 / qr)
    have hαpos : 0 < 1 / qr := by positivity
    have hexp : -1 / qr = -(1 / qr) := by ring
    rw [hexp, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), Real.rpow_neg hSpos.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<4) _)
      (Real.rpow_pos_of_pos hSpos _)).mpr (Real.rpow_le_rpow hSpos.le hSle4 hαpos.le)
  -- define curve function
  let sfun : ℝ → ℝ := fun t => (2 * t - 1) * eps
  let F0 : ℝ → ℝ := fun t => a * (1 + sfun t)
  let F1 : ℝ → ℝ := fun t => a * (1 - sfun t)
  let F2 : ℝ → ℝ := fun t => rgt2 qr a (sfun t)
  have hFcont : ∀ f : ℝ → ℝ, Continuous f → Continuous (fun t : unitInterval => f (t : ℝ)) :=
    fun f hf => hf.comp continuous_subtype_val
  have hs_cont : Continuous sfun := by
    unfold sfun; fun_prop
  have hrcont : Continuous (fun t : ℝ => rgt2 qr a (sfun t)) := by
    unfold rgt2 hT
    have h1 : Continuous (fun t : ℝ => (1 + sfun t) ^ qr) :=
      (Real.continuous_rpow_const hqpos.le).comp (continuous_const.add hs_cont)
    have h2 : Continuous (fun t : ℝ => (1 - sfun t) ^ qr) :=
      (Real.continuous_rpow_const hqpos.le).comp (continuous_const.sub hs_cont)
    have hTcont : Continuous (fun t : ℝ => hT qr (sfun t)) := h1.add h2
    have hbasecont : Continuous (fun t : ℝ => 1 - a ^ qr * hT qr (sfun t)) :=
      continuous_const.sub (continuous_const.mul hTcont)
    exact hbasecont.rpow_const (fun t => Or.inr (by positivity))
  have hcont0 : Continuous (fun t : unitInterval => F0 (t : ℝ)) := by
    unfold F0; exact continuous_const.mul (continuous_const.add (hs_cont.comp continuous_subtype_val))
  have hcont1 : Continuous (fun t : unitInterval => F1 (t : ℝ)) := by
    unfold F1; exact continuous_const.mul (continuous_const.sub (hs_cont.comp continuous_subtype_val))
  have hcont2 : Continuous (fun t : unitInterval => F2 (t : ℝ)) := by
    unfold F2; exact hrcont.comp continuous_subtype_val
  have htuple : Continuous (fun t : unitInterval =>
      (((F0 (t:ℝ):ℝ):ℂ), ((F1 (t:ℝ):ℝ):ℂ), ((F2 (t:ℝ):ℝ):ℂ))) := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact Complex.continuous_ofReal.comp hcont0
    · exact Complex.continuous_ofReal.comp hcont1
    · exact Complex.continuous_ofReal.comp hcont2
  let γ : Curve n := ContinuousMap.mk
    (toFun := fun t : unitInterval => vec3 hn
      ((F0 (t:ℝ):ℝ):ℂ) ((F1 (t:ℝ):ℝ):ℂ) ((F2 (t:ℝ):ℝ):ℂ))
    (continuous_toFun := by
      simpa [Function.comp_def] using (vec3_continuous hn).comp htuple)
  refine ⟨γ, ?_, ?_⟩
  · -- Admissible
    unfold Admissible
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have ht_abs : |sfun (t : ℝ)| ≤ eps := by
        have ht1 : 0 ≤ (t : ℝ) := t.2.1
        have ht2 : (t : ℝ) ≤ 1 := t.2.2
        have h2t : |2 * (t : ℝ) - 1| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        calc
          |sfun (t : ℝ)| = |2 * (t : ℝ) - 1| * |eps| := by
            unfold sfun; rw [abs_mul]
          _ = |2 * (t : ℝ) - 1| * eps := by rw [abs_of_pos heps0]
          _ ≤ 1 * eps := mul_le_mul_of_nonneg_right h2t heps0.le
          _ = eps := one_mul eps
      have hbase := (hRb eps (sfun (t : ℝ)) heps0 hepsr ht_abs).1
      have hs_small : |sfun (t : ℝ)| ≤ 1/4 := le_trans ht_abs hepsle
      have hsabs := abs_le.mp hs_small
      have hgt : γ t = vec3 hn
          ((F0 (t:ℝ):ℝ):ℂ) ((F1 (t:ℝ):ℝ):ℂ) ((F2 (t:ℝ):ℝ):ℂ) := by
        simp [γ]
      rw [hgt]
      have hq0 : 0 < q.toReal := by simpa [qr] using hqpos
      rw [norm_toLp_fin_vec3 hn q hq0]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have hF0pos : 0 < F0 (t:ℝ) := by
        unfold F0
        exact mul_pos ha_pos (by linarith only [hsabs.1])
      have hF1pos : 0 < F1 (t:ℝ) := by
        unfold F1
        exact mul_pos ha_pos (by linarith only [hsabs.2])
      have hF2pos : 0 < F2 (t:ℝ) := by
        unfold F2 rgt2
        exact Real.rpow_pos_of_pos hbase (1 / qr)
      have hF0q : |F0 (t:ℝ)| ^ q.toReal = a ^ q.toReal * (1 + sfun (t:ℝ)) ^ q.toReal := by
        rw [abs_of_pos hF0pos]
        unfold F0
        exact Real.mul_rpow ha_pos.le (by linarith only [hsabs.1])
      have hF1q : |F1 (t:ℝ)| ^ q.toReal = a ^ q.toReal * (1 - sfun (t:ℝ)) ^ q.toReal := by
        rw [abs_of_pos hF1pos]
        unfold F1
        exact Real.mul_rpow ha_pos.le (by linarith only [hsabs.2])
      have hF2q : |F2 (t:ℝ)| ^ q.toReal = 1 - a ^ q.toReal * hT q.toReal (sfun (t:ℝ)) := by
        rw [abs_of_pos hF2pos]
        change (rgt2 qr a (sfun (t:ℝ))) ^ qr = _
        unfold rgt2
        rw [← Real.rpow_mul hbase.le (1 / q.toReal) q.toReal]
        have hm : (1 / q.toReal) * q.toReal = 1 := by field_simp [hq0.ne']
        rw [hm, Real.rpow_one]
      have hsum : |F0 (t:ℝ)| ^ q.toReal + |F1 (t:ℝ)| ^ q.toReal
          + |F2 (t:ℝ)| ^ q.toReal = 1 := by
        rw [hF0q, hF1q, hF2q]
        change a ^ qr * (1 + sfun (t:ℝ)) ^ qr + a ^ qr * (1 - sfun (t:ℝ)) ^ qr
          + (1 - a ^ qr * hT qr (sfun (t:ℝ))) = 1
        unfold hT
        ring
      rw [hsum]
      change (1 : ℝ) ^ (1 / qr) = 1
      exact Real.one_rpow _
    · show γ 0 = xm n hn q eps
      have hrneg : rgt2 qr a (-eps) = a := by
        have h := (rgt2_eps_eq hq1 heps0 hepsle).2
        simpa [a, qr] using h
      have hco0 : ((0 : unitInterval) : ℝ) = 0 := by simp
      have hs0 : sfun 0 = -eps := by unfold sfun; ring
      apply funext
      intro i
      simp only [γ, ContinuousMap.coe_mk, xm, vec3, F0, F1, F2, hco0, hs0, hrneg, a, qr]
      split_ifs <;> simp_all only [Complex.ofReal_inj] <;> ring
    · refine ⟨1, by simp, ?_⟩
      have hrpos : rgt2 qr a eps = a := by
        have h := (rgt2_eps_eq hq1 heps0 hepsle).1
        simpa [a, qr] using h
      have hco1 : ((1 : unitInterval) : ℝ) = 1 := by simp
      have hs1 : sfun 1 = eps := by unfold sfun; ring
      show γ 1 = (1 : ℂ) • xp n hn q eps
      apply funext
      intro i
      simp only [γ, ContinuousMap.coe_mk, xp, vec3, F0, F1, F2, hco1, hs1, hrpos, one_smul, a, qr]
  · -- curveLength
    have hs_deriv : ∀ x ∈ Set.Icc (0:ℝ) 1,
        HasDerivAt F0 (2 * a * eps) x ∧
        HasDerivAt F1 (-(2 * a * eps)) x ∧
        HasDerivAt F2 (rgt2_deriv qr a (sfun x) * (2 * eps)) x := by
      intro x hx
      have htx_abs : |sfun x| ≤ eps := by
        have hx1 : 0 ≤ x := hx.1
        have hx2 : x ≤ 1 := hx.2
        have h2t : |2 * x - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        calc
          |sfun x| = |2 * x - 1| * |eps| := by unfold sfun; rw [abs_mul]
          _ = |2 * x - 1| * eps := by rw [abs_of_pos heps0]
          _ ≤ 1 * eps := mul_le_mul_of_nonneg_right h2t heps0.le
          _ = eps := one_mul eps
      have hsfd : HasDerivAt sfun (2 * eps) x := by
        unfold sfun
        have h := (((hasDerivAt_id x).const_mul 2).sub_const 1).mul_const eps
        have hder : 2 * 1 * eps = 2 * eps := by ring
        exact h.congr_deriv hder
      have hF0d : HasDerivAt F0 (2 * a * eps) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 + sfun y) (2 * eps) x := by
          simpa using hsfd.const_add 1
        have h2 := h1.const_mul a
        have hder : a * (2 * eps) = 2 * a * eps := by ring
        simpa [F0] using h2.congr_deriv hder
      have hF1d : HasDerivAt F1 (-(2 * a * eps)) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 - sfun y) (-(2 * eps)) x := by
          simpa using hsfd.const_sub 1
        have h2 := h1.const_mul a
        have hder : a * (-(2 * eps)) = -(2 * a * eps) := by ring
        simpa [F1] using h2.congr_deriv hder
      have hxRb := hRb eps (sfun x) heps0 hepsr htx_abs
      have hF2d0 : HasDerivAt ((rgt2 qr a) ∘ sfun)
          (rgt2_deriv qr a (sfun x) * (2 * eps)) x :=
        hxRb.2.1.comp x hsfd
      have hF2d : HasDerivAt F2 (rgt2_deriv qr a (sfun x) * (2 * eps)) x := by
        simpa [F2, Function.comp_def] using hF2d0
      exact ⟨hF0d, hF1d, hF2d⟩
    have hbd : ∀ x ∈ Set.Icc (0:ℝ) 1,
        |2 * a * eps| ≤ 2 * a * eps ∧
        |-(2 * a * eps)| ≤ 2 * a * eps ∧
        |rgt2_deriv qr a (sfun x) * (2 * eps)| ≤ 2 * K * eps ^ 2 := by
      intro x hx
      have htx_abs : |sfun x| ≤ eps := by
        have hx1 : 0 ≤ x := hx.1
        have hx2 : x ≤ 1 := hx.2
        have h2t : |2 * x - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        calc
          |sfun x| = |2 * x - 1| * |eps| := by unfold sfun; rw [abs_mul]
          _ = |2 * x - 1| * eps := by rw [abs_of_pos heps0]
          _ ≤ 1 * eps := mul_le_mul_of_nonneg_right h2t heps0.le
          _ = eps := one_mul eps
      have hxRb := hRb eps (sfun x) heps0 hepsr htx_abs
      have h2aeps_pos : 0 < 2 * a * eps := by positivity
      have h1 : |2 * a * eps| ≤ 2 * a * eps := by
        rw [abs_of_pos h2aeps_pos]
      have h2 : |-(2 * a * eps)| ≤ 2 * a * eps := by
        rw [abs_neg, abs_of_pos h2aeps_pos]
      have h3 : |rgt2_deriv qr a (sfun x) * (2 * eps)| ≤ 2 * K * eps ^ 2 := by
        rw [abs_mul]
        have h2eps_abs : |2 * eps| = 2 * eps := by
          rw [abs_of_pos (by positivity : 0 < 2 * eps)]
        rw [h2eps_abs]
        have hbd_r := hxRb.2.2
        calc |rgt2_deriv qr a (sfun x)| * (2 * eps)
            ≤ (K * eps) * (2 * eps) :=
              mul_le_mul_of_nonneg_right hbd_r (by positivity : 0 ≤ 2 * eps)
          _ = 2 * K * eps ^ 2 := by ring
      exact ⟨h1, h2, h3⟩
    have hK0 : 0 ≤ 2 * a * eps := by positivity
    have hK1 : 0 ≤ 2 * a * eps := by positivity
    have hK2 : 0 ≤ 2 * K * eps ^ 2 := by positivity
    have hdist : ∀ s t : unitInterval,
        dist (WithLp.toLp p (γ s)) (WithLp.toLp p (γ t))
          ≤ ((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
              + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal)
            * |(s:ℝ) - (t:ℝ)| := by
      have hd := complex_vec3_dist_le_of_deriv_bounds (n := n) hn p hp0
        (f0 := F0) (f1 := F1) (f2 := F2)
        (f0' := fun _ : ℝ => 2 * a * eps)
        (f1' := fun _ : ℝ => -(2 * a * eps))
        (f2' := fun x : ℝ => rgt2_deriv qr a (sfun x) * (2 * eps))
        (K0 := 2 * a * eps) (K1 := 2 * a * eps) (K2 := 2 * K * eps ^ 2)
        hK0 hK1 hK2 hs_deriv hbd
      intro s t
      have hsγ : γ s = vec3 hn
          ((F0 (s:ℝ):ℝ):ℂ) ((F1 (s:ℝ):ℝ):ℂ) ((F2 (s:ℝ):ℝ):ℂ) := by simp [γ]
      have htγ : γ t = vec3 hn
          ((F0 (t:ℝ):ℝ):ℂ) ((F1 (t:ℝ):ℝ):ℂ) ((F2 (t:ℝ):ℝ):ℂ) := by simp [γ]
      rw [hsγ, htγ]
      simpa [pr] using hd s t
    have hKtot_nonneg : 0 ≤ ((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
        + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal) := by
      apply Real.rpow_nonneg
      have h1 : 0 ≤ (2 * a * eps) ^ p.toReal := Real.rpow_nonneg hK0 _
      have h2 : 0 ≤ (2 * K * eps ^ 2) ^ p.toReal := Real.rpow_nonneg hK2 _
      linarith only [h1, h2]
    have hvar : curveLength p γ ≤ ENNReal.ofReal
        (((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
          + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal)) := by
      unfold curveLength
      exact eVariationOn_univ_le_of_dist_le
        (fun t : unitInterval => WithLp.toLp p (γ t)) hKtot_nonneg hdist
    let M : ℝ := 2 ^ (1 + 1 / pr) * (a * eps)
    let B : ℝ := 2 * K * eps ^ 2
    have hMpos : 0 < M := by unfold M; positivity
    have hBnonneg : 0 ≤ B := by unfold B; positivity
    have hprpos : 0 < pr := by linarith
    have heps1 : eps ≤ 1 := by linarith only [hepsle]
    have ha_le1 : a ≤ 1 := by
      have hS_ge3 : 3 ≤ hS qr eps := by
        have h := (hSB eps (by rw [abs_of_pos heps0]; exact hepsδS)).1
        have hmeps : 0 ≤ mS * eps ^ 2 := by positivity
        linarith only [h, hmeps]
      have hapow_lt1 : a ^ qr < 1 := by
        have hap := hA_pow hq1 hqpos.ne' hepsabs
        have hSpos := hS_pos hq1 hepsabs
        have haq : a ^ qr = 1 / hS qr eps := by simpa [a] using hap
        rw [haq, div_lt_one hSpos]
        linarith only [hS_ge3]
      by_contra hnot
      have hge : 1 ≤ a := le_of_lt (not_le.mp hnot)
      have h1le : (1:ℝ) ≤ a ^ qr := by
        have := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hge hqpos.le
        simpa using this
      linarith only [h1le, hapow_lt1]
    have hMpow : M ^ pr = 2 * (2 * a * eps) ^ pr := by
      unfold M
      have h1 : (2 ^ (1 + 1 / pr) * (a * eps)) ^ pr =
          (2 ^ (1 + 1 / pr)) ^ pr * (a * eps) ^ pr :=
        Real.mul_rpow (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).le
          (mul_nonneg ha_pos.le heps0.le)
      have h2 : (2 ^ (1 + 1 / pr)) ^ pr = 2 * (2 : ℝ) ^ pr := by
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (1 + 1 / pr) pr]
        have hexp : (1 + 1 / pr) * pr = pr + 1 := by
          field_simp [hprpos.ne']
        rw [hexp, Real.rpow_add (by norm_num : (0:ℝ) < 2) pr 1, Real.rpow_one]
        ring
      have h4 : (2 * a * eps) ^ pr = 2 ^ pr * (a * eps) ^ pr := by
        have h2a : (2 : ℝ) * (a * eps) = 2 * a * eps := by ring
        rw [← h2a]
        exact Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg ha_pos.le heps0.le)
      rw [h1, h2, h4]
      ring
    have hM_upper : M ≤ 2 ^ (1 + 1 / pr) * eps := by
      unfold M
      have h1 : a * eps ≤ 1 * eps := mul_le_mul_of_nonneg_right ha_le1 heps0.le
      have hpow_pos : 0 < (2:ℝ) ^ (1 + 1 / pr) :=
        Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1 + 1 / pr)
      have h2 := mul_le_mul_of_nonneg_left h1 hpow_pos.le
      simpa using h2
    let cM : ℝ := 2 ^ (1 + 1 / pr) * aLo
    have hcMpos : 0 < cM := by unfold cM; positivity
    have hM_lower : cM * eps ≤ M := by
      unfold M cM
      have h1 : aLo * eps ≤ a * eps := mul_le_mul_of_nonneg_right ha_ge_aLo heps0.le
      have hpow_pos : 0 < (2:ℝ) ^ (1 + 1 / pr) :=
        Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1 + 1 / pr)
      have h2 := mul_le_mul_of_nonneg_left h1 hpow_pos.le
      simpa [mul_assoc] using h2
    have hB_div : B / M ≤ (2 * K / cM) * eps := by
      have hdenpos : 0 < cM * eps := mul_pos hcMpos heps0
      have h1 : B / M ≤ B / (cM * eps) := by
        exact div_le_div_of_nonneg_left hBnonneg hdenpos hM_lower
      have h2 : B / (cM * eps) = (2 * K / cM) * eps := by
        unfold B
        field_simp [hdenpos.ne', hcMpos.ne']
      rw [h2] at h1
      exact h1
    have hpow_le : (B / M) ^ pr ≤ (2 * K / cM) ^ pr * eps ^ pr := by
      have hBM_nonneg : 0 ≤ B / M := div_nonneg hBnonneg hMpos.le
      have hratio_nonneg : 0 ≤ 2 * K / cM := by positivity
      have h1 : (B / M) ^ pr ≤ ((2 * K / cM) * eps) ^ pr :=
        Real.rpow_le_rpow hBM_nonneg hB_div hprpos.le
      have h2 : ((2 * K / cM) * eps) ^ pr = (2 * K / cM) ^ pr * eps ^ pr :=
        Real.mul_rpow hratio_nonneg heps0.le
      rwa [h2] at h1
    have hT_bound : (1 / pr) * M * (B / M) ^ pr ≤ CB * eps ^ (pr + 1) := by
      have hcoef : 0 ≤ (1 / pr) * M := by positivity
      have hstep1 : (1 / pr) * M * (B / M) ^ pr
          ≤ (1 / pr) * M * ((2 * K / cM) ^ pr * eps ^ pr) := by
        exact mul_le_mul_of_nonneg_left hpow_le hcoef
      have hstep2 : (1 / pr) * M * ((2 * K / cM) ^ pr * eps ^ pr)
          ≤ (1 / pr) * (2 ^ (1 + 1 / pr) * eps)
              * ((2 * K / cM) ^ pr * eps ^ pr) := by
        have hcoef2 : 0 ≤ (1 / pr) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hM_upper hcoef2
        exact mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 * K / cM) ^ pr * eps ^ pr)
      have hstep3 : (1 / pr) * (2 ^ (1 + 1 / pr) * eps)
              * ((2 * K / cM) ^ pr * eps ^ pr)
          = (CB - 1) * (eps ^ (1 + pr)) := by
        have heqpow : eps * eps ^ pr = eps ^ (1 + pr) := by
          calc eps * eps ^ pr = eps ^ (1:ℝ) * eps ^ pr := by rw [Real.rpow_one]
            _ = eps ^ ((1:ℝ) + pr) := (Real.rpow_add heps0 1 pr).symm
        unfold CB cM
        calc (1 / pr) * (2 ^ (1 + 1 / pr) * eps) *
              ((2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr * eps ^ pr)
            = (1 / pr) * (2 ^ (1 + 1 / pr)) *
                (2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr * (eps * eps ^ pr) := by ring
          _ = ((1 / pr) * (2 ^ (1 + 1 / pr)) *
                (2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr + 1 - 1) *
                (eps ^ (1 + pr)) := by rw [heqpow]; ring
      have hCBm1_nonneg : 0 ≤ CB - 1 := by
        unfold CB
        have h1 : 0 ≤ (1 / pr) * (2 ^ (1 + 1 / pr)) *
            (2 * K / (2 ^ (1 + 1 / pr) * aLo)) ^ pr := by positivity
        linarith only [h1]
      have hstep3' : (1 / pr) * (2 ^ (1 + 1 / pr) * eps)
            * ((2 * K / cM) ^ pr * eps ^ pr)
          = (CB - 1) * eps ^ (pr + 1) := by
        have h := hstep3
        rwa [show (1:ℝ) + pr = pr + 1 by ring] at h
      have hstep5 : (CB - 1) * eps ^ (pr + 1) ≤ CB * eps ^ (pr + 1) := by
        have hep : 0 ≤ eps ^ (pr + 1) := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith only [hCBm1_nonneg]) hep
      calc (1 / pr) * M * (B / M) ^ pr
          ≤ (1 / pr) * M * ((2 * K / cM) ^ pr * eps ^ pr) := hstep1
        _ ≤ (1 / pr) * (2 ^ (1 + 1 / pr) * eps)
              * ((2 * K / cM) ^ pr * eps ^ pr) := hstep2
        _ = (CB - 1) * eps ^ (pr + 1) := hstep3'
        _ ≤ CB * eps ^ (pr + 1) := hstep5
    have hCoeff_le :
        ((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
          + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal)
        ≤ M + CB * eps ^ (pr + 1) := by
      change ((2 * a * eps) ^ pr + (2 * a * eps) ^ pr + B ^ pr) ^ (1 / pr)
        ≤ M + CB * eps ^ (pr + 1)
      have hsum_eq : (2 * a * eps) ^ pr + (2 * a * eps) ^ pr + B ^ pr
          = M ^ pr + B ^ pr := by
        rw [hMpow]
        ring
      rw [hsum_eq]
      have hMpr_pos : 0 < M ^ pr := Real.rpow_pos_of_pos hMpos pr
      have hfactor : M ^ pr + B ^ pr = M ^ pr * (1 + (B / M) ^ pr) := by
        have hdiv : (B / M) ^ pr = B ^ pr / M ^ pr :=
          Real.div_rpow hBnonneg hMpos.le pr
        rw [hdiv, mul_add, mul_one]
        field_simp [hMpr_pos.ne']
      have hBMpow_nonneg : 0 ≤ (B / M) ^ pr :=
        Real.rpow_nonneg (div_nonneg hBnonneg hMpos.le) pr
      have hBern := rpow_one_add_le_one_add_mul_self (s := (B / M) ^ pr)
        (by linarith only [hBMpow_nonneg] : -1 ≤ (B / M) ^ pr)
        (by positivity : 0 ≤ 1 / pr)
        (by rw [div_le_one hprpos]; linarith only [hpgt2] : 1 / pr ≤ 1)
      calc (M ^ pr + B ^ pr) ^ (1 / pr)
          = (M ^ pr * (1 + (B / M) ^ pr)) ^ (1 / pr) := by rw [hfactor]
        _ = (M ^ pr) ^ (1 / pr) * (1 + (B / M) ^ pr) ^ (1 / pr) := by
          rw [Real.mul_rpow (le_of_lt hMpr_pos) (by positivity : 0 ≤ 1 + (B / M) ^ pr)]
        _ = M * (1 + (B / M) ^ pr) ^ (1 / pr) := by
          have hMroot : (M ^ pr) ^ (1 / pr) = M := by
            rw [← Real.rpow_mul hMpos.le pr (1 / pr)]
            have hm : pr * (1 / pr) = 1 := by field_simp [hprpos.ne']
            rw [hm, Real.rpow_one]
          rw [hMroot]
        _ ≤ M * (1 + (1 / pr) * (B / M) ^ pr) := by
          exact mul_le_mul_of_nonneg_left hBern hMpos.le
        _ = M + (1 / pr) * M * (B / M) ^ pr := by ring
        _ ≤ M + CB * eps ^ (pr + 1) := by
          linarith only [hT_bound]
    have hfinalK :
        ((2 * a * eps) ^ p.toReal + (2 * a * eps) ^ p.toReal
          + (2 * K * eps ^ 2) ^ p.toReal) ^ (1 / p.toReal)
        ≤ 2 ^ (1 + 1 / p.toReal) * (hA q.toReal eps * eps) + CB * eps ^ (p.toReal + 1) := by
      simpa [M, a, qr, pr] using hCoeff_le
    exact le_trans hvar (ENNReal.ofReal_le_ofReal hfinalK)

set_option maxHeartbeats 2000000 in
lemma fails_gt2 {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (hpgt2 : 2 < p.toReal)
    (hq1 : 1 < q.toReal) (hq2 : q.toReal ≠ 2) :
    ¬ HasProjectiveGeodesics n p q := by
  intro H
  have hp1 : 1 < p.toReal := by linarith
  let pr := p.toReal
  have hqpos : 0 < q.toReal := by linarith
  have hcq_pos : 0 < hCq q.toReal := hCq_pos
  have hprpos : 0 < pr := by unfold pr; linarith
  obtain ⟨C_A, hCApos, δA, hδApos, hAspan⟩ :=
    span_lower_subcaseA hn p q hp0 hp1 hq1 hq2
  obtain ⟨C_B, hCBpos, δB, hδBpos, hBspan⟩ :=
    span_lower_subcaseB_gt2 hn p q hp0 hpgt2 hq1 hq2
  obtain ⟨C_hi, hChipos, δhi, hδhipos, hcomp⟩ :=
    competitor_gt2_sharp hn p q hp0 hpgt2 hq1 hq2
  obtain ⟨δQ, hδQpos, cδ1, hcδ1, cδ2, hcδ2, hQbounds⟩ :=
    hCq_sub_hA_bounds hq1 hq2
  let K_lo : ℝ := min C_B (C_A * (hCq q.toReal / 2))
  have hKlo_pos : 0 < K_lo := by
    apply lt_min hCBpos
    exact mul_pos hCApos (by linarith only [hcq_pos] : 0 < hCq q.toReal / 2)
  let δall : ℝ :=
    min δA (min δB (min δhi (min δQ (min (1/4) (min 1 (hCq q.toReal / (2 * cδ2)))))))
  have hδall_pos : 0 < δall := by
    unfold δall
    apply lt_min hδApos
    apply lt_min hδBpos
    apply lt_min hδhipos
    apply lt_min hδQpos
    apply lt_min (by norm_num)
    apply lt_min (by norm_num)
    exact div_pos hcq_pos (by positivity)
  have hpexp : 0 < pr - 2 := by unfold pr; linarith
  let e2 : ℝ := (K_lo / (2 * C_hi)) ^ (1 / (pr - 2))
  have he2pos : 0 < e2 := by
    unfold e2
    exact Real.rpow_pos_of_pos (div_pos hKlo_pos (by positivity)) _
  let eps : ℝ := min (δall / 2) e2
  have heps0 : 0 < eps := lt_min (by linarith only [hδall_pos]) he2pos
  have heps_dall : eps ≤ δall :=
    le_trans (min_le_left _ _) (by linarith only [hδall_pos])
  have heps_e2 : eps ≤ e2 := min_le_right _ _
  have hepsδA : eps ≤ δA := le_trans heps_dall (min_le_left _ _)
  have hR1 := le_trans heps_dall (min_le_right _ _)
  have hepsδB : eps ≤ δB := le_trans hR1 (min_le_left _ _)
  have hR2 := le_trans hR1 (min_le_right _ _)
  have hepsδhi : eps ≤ δhi := le_trans hR2 (min_le_left _ _)
  have hR3 := le_trans hR2 (min_le_right _ _)
  have hepsδQ : eps ≤ δQ := le_trans hR3 (min_le_left _ _)
  have hR4 := le_trans hR3 (min_le_right _ _)
  have heps14 : eps ≤ 1/4 := le_trans hR4 (min_le_left _ _)
  have hR5 := le_trans hR4 (min_le_right _ _)
  have heps1 : eps ≤ 1 := le_trans hR5 (min_le_left _ _)
  have heps_ratio : eps ≤ hCq q.toReal / (2 * cδ2) :=
    le_trans hR5 (min_le_right _ _)
  have he2pow : e2 ^ (pr - 2) = K_lo / (2 * C_hi) := by
    unfold e2
    have hbase_nonneg : 0 ≤ K_lo / (2 * C_hi) :=
      div_nonneg hKlo_pos.le (by positivity)
    rw [← Real.rpow_mul hbase_nonneg (1 / (pr - 2)) (pr - 2)]
    have hmul : (1 / (pr - 2)) * (pr - 2) = 1 := by field_simp [hpexp.ne']
    rw [hmul, Real.rpow_one]
  have hpow_lt : C_hi * eps ^ (pr - 2) < K_lo := by
    have hle : eps ^ (pr - 2) ≤ e2 ^ (pr - 2) :=
      Real.rpow_le_rpow heps0.le heps_e2 hpexp.le
    have hm := mul_le_mul_of_nonneg_left hle hChipos.le
    have heq : C_hi * e2 ^ (pr - 2) = K_lo / 2 := by
      rw [he2pow]
      field_simp [hChipos.ne']
    linarith only [hm, heq, hKlo_pos]
  obtain ⟨hδlower, hδupper, hAcq, hApos⟩ := hQbounds eps heps0 hepsδQ
  let a := hA q.toReal eps
  let d := a * eps
  have ha0 : 0 < a := hApos
  have hd0 : 0 < d := mul_pos ha0 heps0
  have ha_ge_half : hCq q.toReal / 2 ≤ a := by
    have hsq_le : eps ^ 2 ≤ eps := by nlinarith only [heps0, heps1]
    have hmul : cδ2 * eps ^ 2 ≤ cδ2 * eps :=
      mul_le_mul_of_nonneg_left hsq_le hcδ2.le
    have hratio_mul : cδ2 * eps ≤ hCq q.toReal / 2 := by
      have h := mul_le_mul_of_nonneg_right heps_ratio hcδ2.le
      have hs : cδ2 * (hCq q.toReal / (2 * cδ2)) = hCq q.toReal / 2 := by
        field_simp [hcδ2.ne']
      linarith only [h, hs]
    have hupper : hCq q.toReal - a ≤ cδ2 * eps ^ 2 := by
      simpa [a] using hδupper
    linarith only [hupper, hmul, hratio_mul]
  let base : ℝ := 2 ^ (1 + 1 / p.toReal) * d
  let upper : ℝ := base + C_hi * eps ^ (p.toReal + 1)
  have hbase_pos : 0 < base := by
    unfold base
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hd0
  have heps_abs : |eps| ≤ 1/4 := by
    rw [abs_of_pos heps0]
    exact heps14
  obtain ⟨γ, c, t, hshort, hγ0, hc, hγ1, hspan, hunit, heqnorm⟩ :=
    exists_equal_norm_point hn p q hq1 heps0 heps_abs H
  obtain ⟨γc, hadm_c, hlen_c⟩ := hcomp eps heps0 hepsδhi
  have hlen_le : curveLength p γ ≤ ENNReal.ofReal upper := by
    have hle1 : curveLength p γ ≤ curveLength p γc := hshort.2.2 γc hadm_c
    have hle2 : curveLength p γc ≤ ENNReal.ofReal upper := by
      simpa [upper, base, d, a] using hlen_c
    exact le_trans hle1 hle2
  let z : Coordinates n := γ t
  have hzspan : z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n)) := by
    simpa [z] using hspan
  have hzunit : ‖WithLp.toLp q z‖ = 1 := by simpa [z] using hunit
  have hzeq : ‖z (i0 hn)‖ = ‖z (i1 hn)‖ := by simpa [z] using heqnorm
  have h3r : eps ^ (3 : ℝ) = eps ^ 3 := Real.rpow_natCast eps 3
  have hsplit_pow : eps ^ (p.toReal + 1) = eps ^ (pr - 2) * eps ^ (3 : ℝ) := by
    have hexp : p.toReal + 1 = (pr - 2) + (3 : ℝ) := by unfold pr; ring
    rw [hexp, Real.rpow_add heps0 (pr - 2) (3 : ℝ)]
  by_cases hcaseB : (hCq q.toReal + hA q.toReal eps) / 2 ≤ ‖z (i2 hn)‖
  · have hlow0 := hBspan eps z c heps0 hepsδB hc hzspan hzunit hzeq hcaseB
    have hlow : base + C_B * eps ^ 3 ≤
        ‖WithLp.toLp p (z - xm n hn q eps)‖ +
          ‖WithLp.toLp p (c • xp n hn q eps - z)‖ := by
      simpa [base, a, d] using hlow0
    have hlow_len : ENNReal.ofReal (base + C_B * eps ^ 3) ≤ curveLength p γ :=
      curveLength_ge_of_lower (p := p) γ c t hγ0 hγ1 (by simpa [z] using hlow)
    have hupper_lt : upper < base + C_B * eps ^ 3 := by
      unfold upper
      have h1 : C_hi * eps ^ (p.toReal + 1) < C_B * eps ^ 3 := by
        calc C_hi * eps ^ (p.toReal + 1)
            = (C_hi * eps ^ (pr - 2)) * eps ^ (3 : ℝ) := by
                rw [hsplit_pow]; ring
          _ < K_lo * eps ^ (3 : ℝ) :=
              mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos heps0 3)
          _ ≤ C_B * eps ^ (3 : ℝ) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg heps0.le 3)
          _ = C_B * eps ^ 3 := by rw [h3r]
      linarith only [h1]
    have hLpos : 0 < base + C_B * eps ^ 3 := by
      have hCeps : 0 < C_B * eps ^ 3 := mul_pos hCBpos (pow_pos heps0 3)
      linarith only [hbase_pos, hCeps]
    have hof_lt : ENNReal.ofReal upper < ENNReal.ofReal (base + C_B * eps ^ 3) :=
      (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr hupper_lt
    have hle : ENNReal.ofReal (base + C_B * eps ^ 3) ≤ ENNReal.ofReal upper :=
      le_trans hlow_len hlen_le
    exact (not_lt_of_ge hle) hof_lt
  · have hcaseA : ‖z (i2 hn)‖ < (hCq q.toReal + hA q.toReal eps) / 2 :=
      lt_of_not_ge hcaseB
    have hlow0 := hAspan eps z c heps0 hepsδA hc hzspan hzunit hzeq hcaseA
    have hlow : base + C_A * d ≤
        ‖WithLp.toLp p (z - xm n hn q eps)‖ +
          ‖WithLp.toLp p (c • xp n hn q eps - z)‖ := by
      simpa [base, a, d] using hlow0
    have hlow_len : ENNReal.ofReal (base + C_A * d) ≤ curveLength p γ :=
      curveLength_ge_of_lower (p := p) γ c t hγ0 hγ1 (by simpa [z] using hlow)
    have hsq_lt1 : eps ^ 2 < 1 := by nlinarith only [heps0, heps14]
    have heps3_lt_eps : eps ^ 3 < eps := by
      have hmul := mul_lt_mul_of_pos_left hsq_lt1 heps0
      calc eps ^ 3 = eps * eps ^ 2 := by ring
        _ < eps * 1 := hmul
        _ = eps := by ring
    have hupper_lt : upper < base + C_A * d := by
      unfold upper
      have h1 : C_hi * eps ^ (p.toReal + 1) < C_A * d := by
        have hterm2 : K_lo * eps ^ (3 : ℝ)
            ≤ (C_A * (hCq q.toReal / 2)) * eps ^ (3 : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg heps0.le 3)
        have hcoef_pos : 0 < C_A * (hCq q.toReal / 2) :=
          mul_pos hCApos (by linarith only [hcq_pos] : 0 < hCq q.toReal / 2)
        have hterm3 : (C_A * (hCq q.toReal / 2)) * eps ^ (3 : ℝ)
            < (C_A * (hCq q.toReal / 2)) * eps := by
          rw [h3r]
          exact mul_lt_mul_of_pos_left heps3_lt_eps hcoef_pos
        have hterm4 : (C_A * (hCq q.toReal / 2)) * eps ≤ C_A * d := by
          have hhalf_eps : (hCq q.toReal / 2) * eps ≤ a * eps :=
            mul_le_mul_of_nonneg_right ha_ge_half heps0.le
          calc (C_A * (hCq q.toReal / 2)) * eps
              = C_A * ((hCq q.toReal / 2) * eps) := by ring
            _ ≤ C_A * (a * eps) := mul_le_mul_of_nonneg_left hhalf_eps hCApos.le
            _ = C_A * d := by simp [d]
        calc C_hi * eps ^ (p.toReal + 1)
            = (C_hi * eps ^ (pr - 2)) * eps ^ (3 : ℝ) := by
                rw [hsplit_pow]; ring
          _ < K_lo * eps ^ (3 : ℝ) :=
              mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos heps0 3)
          _ ≤ (C_A * (hCq q.toReal / 2)) * eps ^ (3 : ℝ) := hterm2
          _ < (C_A * (hCq q.toReal / 2)) * eps := hterm3
          _ ≤ C_A * d := hterm4
      linarith only [h1]
    have hLpos : 0 < base + C_A * d := by
      have hCd : 0 < C_A * d := mul_pos hCApos hd0
      linarith only [hbase_pos, hCd]
    have hof_lt : ENNReal.ofReal upper < ENNReal.ofReal (base + C_A * d) :=
      (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr hupper_lt
    have hle : ENNReal.ofReal (base + C_A * d) ≤ ENNReal.ofReal upper :=
      le_trans hlow_len hlen_le
    exact (not_lt_of_ge hle) hof_lt

set_option maxHeartbeats 2000000 in
lemma fails_lt2 {n : ℕ} (hn : 3 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) (hpgt1 : 1 < p.toReal) (hplt2 : p.toReal < 2)
    (hq1 : 1 < q.toReal) (hq2 : q.toReal ≠ 2) :
    ¬ HasProjectiveGeodesics n p q := by
  intro H
  let pr := p.toReal
  have hqpos : 0 < q.toReal := by linarith
  have hcq_pos : 0 < hCq q.toReal := hCq_pos
  have hprpos : 0 < pr := by unfold pr; linarith
  obtain ⟨C_A, hCApos, δA, hδApos, hAspan⟩ :=
    span_lower_subcaseA hn p q hp0 hpgt1 hq1 hq2
  obtain ⟨C_B, hCBpos, δB, hδBpos, hBspan⟩ :=
    span_lower_subcaseB_lt2 hn p q hp0 hpgt1 hplt2 hq1 hq2
  obtain ⟨C_hi, hChipos, δhi, hδhipos, hcomp⟩ :=
    OMA.S_mo_199839_Proof.competitor_lt2 hn p q hp0 hpgt1 hplt2 hq1 hq2
  obtain ⟨δQ, hδQpos, cδ1, hcδ1, cδ2, hcδ2, hQbounds⟩ :=
    hCq_sub_hA_bounds hq1 hq2
  let K_lo : ℝ := min C_B (C_A * (hCq q.toReal / 2))
  have hKlo_pos : 0 < K_lo := by
    apply lt_min hCBpos
    exact mul_pos hCApos (by linarith only [hcq_pos] : 0 < hCq q.toReal / 2)
  let δall : ℝ :=
    min δA (min δB (min δhi (min δQ (min (1/4) (min 1 (hCq q.toReal / (2 * cδ2)))))))
  have hδall_pos : 0 < δall := by
    unfold δall
    apply lt_min hδApos
    apply lt_min hδBpos
    apply lt_min hδhipos
    apply lt_min hδQpos
    apply lt_min (by norm_num)
    apply lt_min (by norm_num)
    exact div_pos hcq_pos (by positivity)
  have hpexp : 0 < 2 - pr := by unfold pr; linarith
  let e2 : ℝ := (K_lo / (2 * C_hi)) ^ (1 / (2 - pr))
  have he2pos : 0 < e2 := by
    unfold e2
    exact Real.rpow_pos_of_pos (div_pos hKlo_pos (by positivity)) _
  let eps : ℝ := min (δall / 2) e2
  have heps0 : 0 < eps := lt_min (by linarith only [hδall_pos]) he2pos
  have heps_dall : eps ≤ δall :=
    le_trans (min_le_left _ _) (by linarith only [hδall_pos])
  have heps_e2 : eps ≤ e2 := min_le_right _ _
  have hepsδA : eps ≤ δA := le_trans heps_dall (min_le_left _ _)
  have hR1 := le_trans heps_dall (min_le_right _ _)
  have hepsδB : eps ≤ δB := le_trans hR1 (min_le_left _ _)
  have hR2 := le_trans hR1 (min_le_right _ _)
  have hepsδhi : eps ≤ δhi := le_trans hR2 (min_le_left _ _)
  have hR3 := le_trans hR2 (min_le_right _ _)
  have hepsδQ : eps ≤ δQ := le_trans hR3 (min_le_left _ _)
  have hR4 := le_trans hR3 (min_le_right _ _)
  have heps14 : eps ≤ 1/4 := le_trans hR4 (min_le_left _ _)
  have hR5 := le_trans hR4 (min_le_right _ _)
  have heps1 : eps ≤ 1 := le_trans hR5 (min_le_left _ _)
  have heps_ratio : eps ≤ hCq q.toReal / (2 * cδ2) :=
    le_trans hR5 (min_le_right _ _)
  have he2pow : e2 ^ (2 - pr) = K_lo / (2 * C_hi) := by
    unfold e2
    have hbase_nonneg : 0 ≤ K_lo / (2 * C_hi) :=
      div_nonneg hKlo_pos.le (by positivity)
    rw [← Real.rpow_mul hbase_nonneg (1 / (2 - pr)) (2 - pr)]
    have hmul : (1 / (2 - pr)) * (2 - pr) = 1 := by field_simp [hpexp.ne']
    rw [hmul, Real.rpow_one]
  have hpow_lt : C_hi * eps ^ (2 - pr) < K_lo := by
    have hle : eps ^ (2 - pr) ≤ e2 ^ (2 - pr) :=
      Real.rpow_le_rpow heps0.le heps_e2 hpexp.le
    have hm := mul_le_mul_of_nonneg_left hle hChipos.le
    have heq : C_hi * e2 ^ (2 - pr) = K_lo / 2 := by
      rw [he2pow]
      field_simp [hChipos.ne']
    linarith only [hm, heq, hKlo_pos]
  obtain ⟨hδlower, hδupper, hAcq, hApos⟩ := hQbounds eps heps0 hepsδQ
  let a := hA q.toReal eps
  let d := a * eps
  have ha0 : 0 < a := hApos
  have hd0 : 0 < d := mul_pos ha0 heps0
  have ha_ge_half : hCq q.toReal / 2 ≤ a := by
    have hsq_le : eps ^ 2 ≤ eps := by nlinarith only [heps0, heps1]
    have hmul : cδ2 * eps ^ 2 ≤ cδ2 * eps :=
      mul_le_mul_of_nonneg_left hsq_le hcδ2.le
    have hratio_mul : cδ2 * eps ≤ hCq q.toReal / 2 := by
      have h := mul_le_mul_of_nonneg_right heps_ratio hcδ2.le
      have hs : cδ2 * (hCq q.toReal / (2 * cδ2)) = hCq q.toReal / 2 := by
        field_simp [hcδ2.ne']
      linarith only [h, hs]
    have hupper : hCq q.toReal - a ≤ cδ2 * eps ^ 2 := by
      simpa [a] using hδupper
    linarith only [hupper, hmul, hratio_mul]
  let base : ℝ := 2 ^ (1 + 1 / p.toReal) * d
  let upper : ℝ := base + C_hi * eps ^ 3
  have hbase_pos : 0 < base := by
    unfold base
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hd0
  have heps_abs : |eps| ≤ 1/4 := by
    rw [abs_of_pos heps0]
    exact heps14
  obtain ⟨γ, c, t, hshort, hγ0, hc, hγ1, hspan, hunit, heqnorm⟩ :=
    exists_equal_norm_point hn p q hq1 heps0 heps_abs H
  obtain ⟨γc, hadm_c, hlen_c, hmid_c⟩ := hcomp eps heps0 hepsδhi
  have hlen_le : curveLength p γ ≤ ENNReal.ofReal upper := by
    have hle1 : curveLength p γ ≤ curveLength p γc := hshort.2.2 γc hadm_c
    have hle2 : curveLength p γc ≤ ENNReal.ofReal upper := by
      simpa [upper, base, d, a] using hlen_c
    exact le_trans hle1 hle2
  let z : Coordinates n := γ t
  have hzspan : z ∈ Submodule.span ℂ ({xm n hn q eps, xp n hn q eps} : Set (Coordinates n)) := by
    simpa [z] using hspan
  have hzunit : ‖WithLp.toLp q z‖ = 1 := by simpa [z] using hunit
  have hzeq : ‖z (i0 hn)‖ = ‖z (i1 hn)‖ := by simpa [z] using heqnorm
  have hsplit_pow : eps ^ 3 = eps ^ (2 - pr) * eps ^ (pr + 1) := by
    have h3r : eps ^ (3 : ℝ) = eps ^ 3 := Real.rpow_natCast eps 3
    rw [← h3r, ← Real.rpow_add heps0 (2 - pr) (pr + 1)]
    congr 1
    ring
  by_cases hcaseB : (hCq q.toReal + hA q.toReal eps) / 2 ≤ ‖z (i2 hn)‖
  · have hlow0 := hBspan eps z c heps0 hepsδB hc hzspan hzunit hzeq hcaseB
    have hlow : base + C_B * eps ^ (p.toReal + 1) ≤
        ‖WithLp.toLp p (z - xm n hn q eps)‖ +
          ‖WithLp.toLp p (c • xp n hn q eps - z)‖ := by
      simpa [base, a, d] using hlow0
    have hlow_len : ENNReal.ofReal (base + C_B * eps ^ (p.toReal + 1)) ≤ curveLength p γ :=
      curveLength_ge_of_lower (p := p) γ c t hγ0 hγ1 (by simpa [z] using hlow)
    have hupper_lt : upper < base + C_B * eps ^ (p.toReal + 1) := by
      unfold upper
      have h1 : C_hi * eps ^ 3 < C_B * eps ^ (pr + 1) := by
        have hpr1pos : 0 < pr + 1 := by linarith only [hprpos]
        calc C_hi * eps ^ 3
            = (C_hi * eps ^ (2 - pr)) * eps ^ (pr + 1) := by
                rw [hsplit_pow]; ring
          _ < K_lo * eps ^ (pr + 1) :=
              mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos heps0 (pr + 1))
          _ ≤ C_B * eps ^ (pr + 1) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _)
                (Real.rpow_nonneg heps0.le (pr + 1))
      have htarget : C_B * eps ^ (p.toReal + 1) = C_B * eps ^ (pr + 1) := by
        unfold pr; rfl
      rw [htarget]
      linarith only [h1]
    have hLpos : 0 < base + C_B * eps ^ (p.toReal + 1) := by
      have hCeps : 0 < C_B * eps ^ (p.toReal + 1) := by
        exact mul_pos hCBpos (Real.rpow_pos_of_pos heps0 (p.toReal + 1))
      linarith only [hbase_pos, hCeps]
    have hof_lt : ENNReal.ofReal upper
        < ENNReal.ofReal (base + C_B * eps ^ (p.toReal + 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr hupper_lt
    have hle : ENNReal.ofReal (base + C_B * eps ^ (p.toReal + 1)) ≤ ENNReal.ofReal upper :=
      le_trans hlow_len hlen_le
    exact (not_lt_of_ge hle) hof_lt
  · have hcaseA : ‖z (i2 hn)‖ < (hCq q.toReal + hA q.toReal eps) / 2 :=
      lt_of_not_ge hcaseB
    have hlow0 := hAspan eps z c heps0 hepsδA hc hzspan hzunit hzeq hcaseA
    have hlow : base + C_A * d ≤
        ‖WithLp.toLp p (z - xm n hn q eps)‖ +
          ‖WithLp.toLp p (c • xp n hn q eps - z)‖ := by
      simpa [base, a, d] using hlow0
    have hlow_len : ENNReal.ofReal (base + C_A * d) ≤ curveLength p γ :=
      curveLength_ge_of_lower (p := p) γ c t hγ0 hγ1 (by simpa [z] using hlow)
    have heps_pow_lt_eps : eps ^ (pr + 1) < eps := by
      have heps_lt1 : eps < 1 := by linarith only [heps14]
      have hexp_gt1 : (1 : ℝ) < pr + 1 := by linarith only [hprpos]
      have h := Real.rpow_lt_rpow_of_exponent_gt heps0 heps_lt1 hexp_gt1
      simpa [Real.rpow_one] using h
    have hcoef_pos : 0 < C_A * (hCq q.toReal / 2) :=
      mul_pos hCApos (by linarith only [hcq_pos] : 0 < hCq q.toReal / 2)
    have hupper_lt : upper < base + C_A * d := by
      unfold upper
      have h1 : C_hi * eps ^ 3 < C_A * d := by
        have hterm2 : K_lo * eps ^ (pr + 1)
            ≤ (C_A * (hCq q.toReal / 2)) * eps ^ (pr + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg heps0.le (pr + 1))
        have hterm3 : (C_A * (hCq q.toReal / 2)) * eps ^ (pr + 1)
            < (C_A * (hCq q.toReal / 2)) * eps :=
          mul_lt_mul_of_pos_left heps_pow_lt_eps hcoef_pos
        have hterm4 : (C_A * (hCq q.toReal / 2)) * eps ≤ C_A * d := by
          have hhalf_eps : (hCq q.toReal / 2) * eps ≤ a * eps :=
            mul_le_mul_of_nonneg_right ha_ge_half heps0.le
          calc (C_A * (hCq q.toReal / 2)) * eps
              = C_A * ((hCq q.toReal / 2) * eps) := by ring
            _ ≤ C_A * (a * eps) := mul_le_mul_of_nonneg_left hhalf_eps hCApos.le
            _ = C_A * d := by simp [d]
        calc C_hi * eps ^ 3
            = (C_hi * eps ^ (2 - pr)) * eps ^ (pr + 1) := by
                rw [hsplit_pow]; ring
          _ < K_lo * eps ^ (pr + 1) :=
              mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos heps0 (pr + 1))
          _ ≤ (C_A * (hCq q.toReal / 2)) * eps ^ (pr + 1) := hterm2
          _ < (C_A * (hCq q.toReal / 2)) * eps := hterm3
          _ ≤ C_A * d := hterm4
      linarith only [h1]
    have hLpos : 0 < base + C_A * d := by
      have hCd : 0 < C_A * d := mul_pos hCApos hd0
      linarith only [hbase_pos, hCd]
    have hof_lt : ENNReal.ofReal upper < ENNReal.ofReal (base + C_A * d) :=
      (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr hupper_lt
    have hle : ENNReal.ofReal (base + C_A * d) ≤ ENNReal.ofReal upper :=
      le_trans hlow_len hlen_le
    exact (not_lt_of_ge hle) hof_lt

end OMA.S_mo_199839_Proof
end OMA.S_mo_199839_Proof
end OMA.S_mo_199839_Proof
end OMA.S_mo_199839_Proof
end OMA.S_mo_199839_Proof
end OMA.S_mo_199839_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199839.main) := by
  intro h
  obtain ⟨n, p, q, hp, hn, hq, hp2, hpq, hgeo⟩ := h
  letI : Fact (1 ≤ p) := ⟨hp⟩
  have hgeo' : HasProjectiveGeodesics n p q := by simpa using hgeo
  have hqne2 : q.toReal ≠ 2 := by
    intro hq2r
    have hq_ne_top : q ≠ ⊤ := by
      intro ht
      rw [ht] at hq2r
      norm_num at hq2r
    have hq_eq_two : q = 2 := by
      have hof := ENNReal.ofReal_toReal hq_ne_top
      rw [hq2r] at hof
      norm_num at hof
      exact hof.symm
    rcases hpq with hqp | hconj
    · exact hp2 (hqp ▸ hq_eq_two)
    · subst hq_eq_two
      have h22 : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
      have hsym : (2 : ℝ≥0∞).HolderConjugate p := hconj.symm
      have hp_eq_two : p = 2 :=
        ENNReal.HolderConjugate.unique (p := (2 : ℝ≥0∞)) (q := p) 2
      exact hp2 hp_eq_two
  by_cases hp_one : p = 1
  · subst hp_one
    rcases hpq with hq_one | hconj
    · subst hq_one
      exact (OMA.S_mo_199839_Proof.fails_p1_q1 n hn) hgeo'
    · have hqtop : q = ⊤ := by
        have htop : ENNReal.HolderConjugate (1 : ℝ≥0∞) (⊤ : ℝ≥0∞) :=
          ENNReal.HolderConjugate.one_top
        exact ENNReal.HolderConjugate.unique (p := (1 : ℝ≥0∞)) (q := q) ⊤
      rw [hqtop] at hgeo'
      exact (OMA.S_mo_199839_Proof.fails_p1_qtop n hn) hgeo'
  · by_cases hp_top : p = ⊤
    · subst hp_top
      rcases hpq with hq_top | hconj
      · subst hq_top
        exact (OMA.S_mo_199839_Proof.fails_ptop_qtop n hn) hgeo'
      · have hqone : q = 1 := by
          have hone : ENNReal.HolderConjugate (⊤ : ℝ≥0∞) (1 : ℝ≥0∞) :=
            ENNReal.HolderConjugate.top_one
          exact ENNReal.HolderConjugate.unique (p := (⊤ : ℝ≥0∞)) (q := q) 1
        rw [hqone] at hgeo'
        exact (OMA.S_mo_199839_Proof.fails_ptop_q1 n hn) hgeo'
    · have hp_gt_one : (1 : ℝ≥0∞) < p :=
        lt_of_le_of_ne hp (Ne.symm hp_one)
      have hplt : 1 < p.toReal := by
        have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt_one
        simpa using h
      have hp0 : 0 < p.toReal := by linarith only [hplt]
      have hpne2real : p.toReal ≠ 2 := by
        intro hpr2
        apply hp2
        have hof := ENNReal.ofReal_toReal hp_top
        rw [hpr2] at hof
        norm_num at hof
        exact hof.symm
      have hq1 : 1 < q.toReal := by
        rcases hpq with hqp | hconj
        · rw [hqp]
          exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt_one
        · have hq_ne_one : q ≠ 1 := by
            intro hqone
            have hp_top' : p = ⊤ := (hconj.eq_top_iff_eq_one).mpr hqone
            exact hp_top hp_top'
          have hq_ne_top : q ≠ ⊤ := by
            intro hqtop
            have hp_one' : p = 1 := (hconj.symm.eq_top_iff_eq_one).mp hqtop
            exact hp_one hp_one'
          have hqle : (1 : ℝ≥0∞) ≤ q :=
            @ENNReal.HolderConjugate.one_le q p hconj.symm
          have hq_gt_one : (1 : ℝ≥0∞) < q :=
            lt_of_le_of_ne hqle (Ne.symm hq_ne_one)
          have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_ne_top).mpr hq_gt_one
          simpa using h
      rcases lt_trichotomy p.toReal 2 with hlt | heq | hgt
      · have hlt2 : p.toReal < 2 := hlt
        exact (OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.fails_lt2 hn p q hp0 hplt hlt2 hq1 hqne2) hgeo'
      · exact hpne2real heq
      · have hpgt2 : 2 < p.toReal := hgt
        exact (OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.OMA.S_mo_199839_Proof.fails_gt2 hn p q hp0 hpgt2 hq1 hqne2) hgeo'
