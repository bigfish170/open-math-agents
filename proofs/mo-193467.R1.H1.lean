import OMAReductions.R_mo_193467_R1

-- Step mo-193467.R1.H1: hypothesis H1 of reduction mo-193467.R1
-- Credit: @bigfish170
-- H1 := (∀ (n : ℕ) (a b c : Vec n), Antitone a → Antitone b → Antitone c →
--       (∀ i,0<a i) → (∀ i,0<b i) → (∀ i,0<c i) → strongBounds a b c →
--       ((∀ i j,a i=a j) ∨ (∀ i j,b i=b j)) ∧ c=aligned a b ∧ realizes a b c)

open Matrix Finset OMA.S_mo_193467

namespace Mo193467H1

private lemma sum_rev (n : ℕ) (f : Fin n → ℝ) : ∑ i, f (Fin.rev i) = ∑ i, f i := by
  simpa [Fin.revPerm] using Equiv.sum_comp Fin.revPerm f

private lemma sum_opposite_reindex (n : ℕ) (a b : Vec n) :
    ∑ i, opposite a b i = ∑ i, a (Fin.rev i) * b i := by
  unfold opposite
  have h := Equiv.sum_comp Fin.revPerm (fun i => a i * b (Fin.rev i))
  simpa [Fin.revPerm, Fin.rev_rev] using h.symm

private lemma diag_identity (n : ℕ) (a b : Vec n) :
    ∑ i, (a i - a (Fin.rev i)) * (b i - b (Fin.rev i)) =
      2 * ((∑ i, a i * b i) - (∑ i, opposite a b i)) := by
  have h1 : ∑ i, (a i - a (Fin.rev i)) * (b i - b (Fin.rev i)) =
      (∑ i, a i * b i) - (∑ i, a i * b (Fin.rev i)) -
      (∑ i, a (Fin.rev i) * b i) + (∑ i, a (Fin.rev i) * b (Fin.rev i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : ∑ i, a (Fin.rev i) * b (Fin.rev i) = ∑ i, a i * b i := by
    simpa [Fin.revPerm] using Equiv.sum_comp Fin.revPerm (fun i => a i * b i)
  have h3 : ∑ i, a (Fin.rev i) * b i = ∑ i, a i * b (Fin.rev i) :=
    (sum_opposite_reindex n a b).symm
  rw [h1, h2, h3]
  unfold opposite
  ring

private lemma term_nonneg {n : ℕ} {a b : Vec n} (ha : Antitone a) (hb : Antitone b) (i : Fin n) :
    0 ≤ (a i - a (Fin.rev i)) * (b i - b (Fin.rev i)) := by
  by_cases hle : i ≤ Fin.rev i
  · apply mul_nonneg
    · exact sub_nonneg.mpr (ha hle)
    · exact sub_nonneg.mpr (hb hle)
  · have hge : Fin.rev i ≤ i := le_of_not_ge hle
    apply mul_nonneg_of_nonpos_of_nonpos
    · exact sub_nonpos.mpr (ha hge)
    · exact sub_nonpos.mpr (hb hge)

private lemma eq_or_eq_of_sum_eq {n : ℕ} {a b : Vec n} (ha : Antitone a) (hb : Antitone b)
    (hsum : ∑ i, opposite a b i = ∑ i, aligned a b i) :
    (∀ i j, a i = a j) ∨ (∀ i j, b i = b j) := by
  have hzero : ∑ i, (a i - a (Fin.rev i)) * (b i - b (Fin.rev i)) = 0 := by
    rw [diag_identity n a b]
    have hsame : (∑ i, aligned a b i) = (∑ i, a i * b i) := rfl
    have hsub : (∑ i, a i * b i) - (∑ i, opposite a b i) = 0 := by
      rw [hsum, hsame, sub_self]
    rw [hsub, mul_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => term_nonneg ha hb i)).mp hzero
  by_cases hn : n = 0
  · left
    intro i
    exact Fin.elim0 (hn ▸ i)
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let i0 : Fin n := ⟨0, hnpos⟩
    have hterm0 := hall i0 (Finset.mem_univ i0)
    rcases mul_eq_zero.mp hterm0 with ha0 | hb0
    · left
      have hrev0_val : (Fin.rev i0).val = n - 1 := by simp [i0, Fin.val_rev]
      intro i j
      have htop : ∀ x : Fin n, x ≤ Fin.rev i0 := by
        intro x
        apply Fin.le_def.mpr
        rw [hrev0_val]
        have := x.isLt
        omega
      have hbot : ∀ x : Fin n, i0 ≤ x := by
        intro x
        apply Fin.le_def.mpr
        exact Nat.zero_le x.val
      have hA : a i0 = a (Fin.rev i0) := sub_eq_zero.mp ha0
      have hi : a i = a i0 := le_antisymm (ha (hbot i)) (by
        have := ha (htop i)
        linarith)
      have hj : a j = a i0 := le_antisymm (ha (hbot j)) (by
        have := ha (htop j)
        linarith)
      rw [hi, hj]
    · right
      have hrev0_val : (Fin.rev i0).val = n - 1 := by simp [i0, Fin.val_rev]
      intro i j
      have htop : ∀ x : Fin n, x ≤ Fin.rev i0 := by
        intro x
        apply Fin.le_def.mpr
        rw [hrev0_val]
        have := x.isLt
        omega
      have hbot : ∀ x : Fin n, i0 ≤ x := by
        intro x
        apply Fin.le_def.mpr
        exact Nat.zero_le x.val
      have hB : b i0 = b (Fin.rev i0) := sub_eq_zero.mp hb0
      have hi : b i = b i0 := le_antisymm (hb (hbot i)) (by
        have := hb (htop i)
        linarith)
      have hj : b j = b i0 := le_antisymm (hb (hbot j)) (by
        have := hb (htop j)
        linarith)
      rw [hi, hj]

private lemma card_filter_fin_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  classical
  have heq : Finset.univ.filter (fun i : Fin n => i.val < k) =
      (Finset.univ : Finset (Fin k)).image (fun i : Fin k => i.castLE hk) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

private lemma card_filter_ge (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)).card = k := by
  classical
  have heq : Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) =
      (Finset.univ : Finset (Fin k)).image (fun j : Fin k => ⟨n - k + j.val, by omega⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      have hlt : i.val - (n - k) < k := by omega
      refine ⟨⟨i.val - (n - k), hlt⟩, ?_⟩
      apply Fin.ext
      simp
      have := i.isLt
      omega
    · rintro ⟨j, hEq⟩
      rw [← hEq]
      simp
  rw [heq, Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro a b hab
  apply Fin.ext
  have := congrArg Fin.val hab
  simpa using this

private lemma prefixSum_succ {n : ℕ} (x : Vec n) {k : ℕ} (hk : k < n) :
    prefixSum x (k + 1) = prefixSum x k + x ⟨k, hk⟩ := by
  unfold prefixSum
  have hset : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · simp
      · omega
  have hnotmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

private lemma prefixSum_eq_of_weak_of_const {n : ℕ} {a b c : Vec n}
    (hconst : (∀ i j, a i = a j) ∨ (∀ i j, b i = b j))
    (hweak : weakBounds a b c) :
    ∀ k ≤ n, prefixSum c k = prefixSum (aligned a b) k := by
  intro k hk
  apply le_antisymm (hweak.2 k)
  rcases hconst with ha | hb
  · cases n with
    | zero => simp [prefixSum] at hk ⊢
    | succ m =>
      let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
      let α := a i0
      have ha_eq : ∀ i, a i = α := fun i => ha i i0
      let S := Finset.univ.filter (fun i : Fin (m + 1) => (m + 1) - k ≤ i.val)
      have hcard : S.card = k := card_filter_ge (m + 1) k hk
      have h1 := hweak.1 S
      rw [hcard] at h1
      have hS : ∑ i ∈ S, opposite a b i = prefixSum (aligned a b) k := by
        let T := Finset.univ.filter (fun j : Fin (m + 1) => j.val < k)
        have hsum_alpha : ∑ i ∈ S, opposite a b i = α * ∑ i ∈ S, b (Fin.rev i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          unfold opposite
          rw [ha_eq i]
        rw [hsum_alpha]
        have hbij : ∑ i ∈ S, b (Fin.rev i) = ∑ j ∈ T, b j := by
          refine Finset.sum_bij (fun (i : Fin (m + 1)) (_ : i ∈ S) => Fin.rev i) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [Fin.val_rev]
            omega
          · intro i1 _ i2 _ h
            exact Fin.rev_injective h
          · intro j hj
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Fin.val_rev]
            omega
          · intro i _
            rfl
        rw [hbij]
        unfold prefixSum aligned
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [ha_eq j]
      rw [hS] at h1
      exact h1
  · cases n with
    | zero => simp [prefixSum] at hk ⊢
    | succ m =>
      let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
      let β := b i0
      have hb_eq : ∀ i, b i = β := fun i => hb i i0
      let T := Finset.univ.filter (fun j : Fin (m + 1) => j.val < k)
      have hcard : T.card = k := card_filter_fin_lt (m + 1) k hk
      have h1 := hweak.1 T
      rw [hcard] at h1
      have hT : ∑ i ∈ T, opposite a b i = prefixSum (aligned a b) k := by
        unfold prefixSum
        apply Finset.sum_congr rfl
        intro i _
        unfold opposite aligned
        rw [hb_eq (Fin.rev i), hb_eq i]
      rw [hT] at h1
      exact h1

private lemma c_eq_aligned_of_bounds {n : ℕ} {a b c : Vec n}
    (hconst : (∀ i j, a i = a j) ∨ (∀ i j, b i = b j))
    (hweak : weakBounds a b c) :
    c = aligned a b := by
  funext i
  have h1 := prefixSum_eq_of_weak_of_const hconst hweak i.val (Nat.le_of_lt i.isLt)
  have h2 := prefixSum_eq_of_weak_of_const hconst hweak (i.val + 1) (Nat.succ_le_of_lt i.isLt)
  have hs1 := prefixSum_succ c i.isLt
  have hs2 := prefixSum_succ (aligned a b) i.isLt
  linarith

private lemma one_mem_unitary (n : ℕ) : (1 : Mat n) ∈ unitary (Mat n) := by
  constructor <;> simp

private lemma realizes_aligned (n : ℕ) (a b : Vec n) : realizes a b (aligned a b) := by
  refine ⟨⟨1, one_mem_unitary n⟩, ?_⟩
  intro t
  have hmat : (t • (1 : Mat n) - ((1 : Mat n) * diagonal a * (1 : Mat n)ᵀ) * diagonal b) =
      diagonal (fun i => t - aligned a b i) := by
    ext i j
    by_cases h : i = j <;> simp [h, aligned]
  rw [hmat, Matrix.det_diagonal]

end Mo193467H1

theorem OMA.solution : OMA.R_mo_193467_R1.H1 := by
  intro n a b c ha hb hc hpa hpb hpc hs
  obtain ⟨hweak, hsum_opp, hsum_al⟩ := hs
  have hsum : (∑ i, opposite a b i) = (∑ i, aligned a b i) := by
    rw [hsum_opp, hsum_al]
  have hconst := Mo193467H1.eq_or_eq_of_sum_eq ha hb hsum
  have hcal : c = aligned a b := Mo193467H1.c_eq_aligned_of_bounds hconst hweak
  have hreal : realizes a b c := by
    rw [hcal]
    exact Mo193467H1.realizes_aligned n a b
  exact ⟨hconst, hcal, hreal⟩
