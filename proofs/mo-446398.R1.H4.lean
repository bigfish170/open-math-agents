import OMAReductions.R_mo_446398_R1

-- Step mo-446398.R1.H4: hypothesis H4 of reduction mo-446398.R1
-- Credit: @bigfish170
-- H4 := surfaceA ⊓ surfaceB = totalIdeal ∧ surfaceA ⊔ surfaceB = sectionIdeal

open OMA.S_mo_446398

namespace OMA.R_mo_446398_R1

open MvPolynomial

private abbrev H4R := TrivSqZeroExt (TrivSqZeroExt ℤ ℤ) (TrivSqZeroExt ℤ ℤ)

private noncomputable def H4e1 : H4R := TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)

private noncomputable def H4e2 : H4R := TrivSqZeroExt.inr 1

private lemma H4coeffs (c0 c1 c2 c4 : ℤ)
    (h : (c0 : H4R) + (c1 : H4R) * (H4e1 + H4e1) + (c2 : H4R) * (H4e1 + H4e2) +
      (c4 : H4R) * ((H4e1 + H4e1) * (H4e1 + H4e2)) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c4 = 0 := by
  have h1 := congrArg (fun x : H4R => x.fst.fst) h
  have h2 := congrArg (fun x : H4R => x.fst.snd) h
  have h3 := congrArg (fun x : H4R => x.snd.fst) h
  have h4 := congrArg (fun x : H4R => x.snd.snd) h
  simp [H4e1, H4e2] at h1 h2 h3 h4
  omega

private lemma H4sq0 : (H4e1 + H4e1) * (H4e1 + H4e1) = 0 := by
  ext <;> simp [H4e1]

private lemma H4sq1 : (H4e1 + H4e2) * (H4e1 + H4e2) =
    (H4e1 + H4e1) * (H4e1 + H4e2) := by
  ext <;> simp [H4e1, H4e2]

private noncomputable def H4psiA : Poly →+* H4R :=
  eval₂Hom (Int.castRingHom H4R) ![H4e1 + H4e1, H4e1 + H4e2, 0]

private noncomputable def H4psiB : Poly →+* H4R :=
  eval₂Hom (Int.castRingHom H4R) ![H4e1 + H4e1, 0, H4e1 + H4e2]

private lemma H4Aker : surfaceA ≤ RingHom.ker H4psiA := by
  unfold surfaceA base u v
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp only [SetLike.mem_coe, RingHom.mem_ker, H4psiA,
      map_pow, map_sub, map_mul, eval₂Hom_X']
  · simp [pow_two, H4sq0]
  · simp [pow_two, H4sq1]
  · simp

private lemma H4Bker : surfaceB ≤ RingHom.ker H4psiB := by
  unfold surfaceB base u v
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp only [SetLike.mem_coe, RingHom.mem_ker, H4psiB,
      map_pow, map_sub, map_mul, eval₂Hom_X']
  · simp [pow_two, H4sq0]
  · simp [pow_two, H4sq1]
  · simp

private lemma H4memT (a b c d : Poly) :
    a * X 0 ^ 2 + b * (X 1 ^ 2 - X 0 * X 1) +
    c * (X 2 ^ 2 - X 0 * X 2) + d * (X 1 * X 2) ∈ totalIdeal := by
  unfold totalIdeal base u v
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    apply Ideal.mul_mem_left <;> apply Ideal.subset_span
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))

private noncomputable def H4nfp (c0 c1 c2 c3 c4 c5 : ℤ) : Poly :=
  C c0 + C c1 * X 0 + C c2 * X 1 + C c3 * X 2 + C c4 * (X 0 * X 1) + C c5 * (X 0 * X 2)

private theorem H4normal (p : Poly) : ∃ c0 c1 c2 c3 c4 c5 : ℤ,
    p - H4nfp c0 c1 c2 c3 c4 c5 ∈ totalIdeal := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, 0, 0, 0, 0, ?_⟩
    have : C a - H4nfp a 0 0 0 0 0 = 0 := by simp [H4nfp]
    rw [this]; exact zero_mem _
  | add p q hp hq =>
    obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ := hp
    obtain ⟨d0, d1, d2, d3, d4, d5, hd⟩ := hq
    refine ⟨c0 + d0, c1 + d1, c2 + d2, c3 + d3, c4 + d4, c5 + d5, ?_⟩
    have : p + q - H4nfp (c0 + d0) (c1 + d1) (c2 + d2) (c3 + d3) (c4 + d4) (c5 + d5) =
        (p - H4nfp c0 c1 c2 c3 c4 c5) + (q - H4nfp d0 d1 d2 d3 d4 d5) := by
      simp only [H4nfp, map_add]; ring
    rw [this]; exact add_mem hc hd
  | mul_X p n hp =>
    obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ := hp
    fin_cases n
    · refine ⟨0, c0, 0, 0, c2, c3, ?_⟩
      have : p * X 0 - H4nfp 0 c0 0 0 c2 c3 = (p - H4nfp c0 c1 c2 c3 c4 c5) * X 0 +
          ((C c1 + C c4 * X 1 + C c5 * X 2) * X 0 ^ 2 + 0 * (X 1 ^ 2 - X 0 * X 1) +
            0 * (X 2 ^ 2 - X 0 * X 2) + 0 * (X 1 * X 2)) := by
        simp only [H4nfp, map_zero]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this]; exact add_mem (Ideal.mul_mem_right _ _ hc) (H4memT _ _ _ _)
    · refine ⟨0, 0, c0, 0, c1 + c2, 0, ?_⟩
      have : p * X 1 - H4nfp 0 0 c0 0 (c1 + c2) 0 = (p - H4nfp c0 c1 c2 c3 c4 c5) * X 1 +
          ((C c4 * X 1) * X 0 ^ 2 + (C c2 + C c4 * X 0) * (X 1 ^ 2 - X 0 * X 1) +
            0 * (X 2 ^ 2 - X 0 * X 2) + (C c3 + C c5 * X 0) * (X 1 * X 2)) := by
        simp only [H4nfp, map_add, map_zero]; ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [this]; exact add_mem (Ideal.mul_mem_right _ _ hc) (H4memT _ _ _ _)
    · refine ⟨0, 0, 0, c0, 0, c1 + c3, ?_⟩
      have : p * X 2 - H4nfp 0 0 0 c0 0 (c1 + c3) = (p - H4nfp c0 c1 c2 c3 c4 c5) * X 2 +
          ((C c5 * X 2) * X 0 ^ 2 + 0 * (X 1 ^ 2 - X 0 * X 1) +
            (C c3 + C c5 * X 0) * (X 2 ^ 2 - X 0 * X 2) + (C c2 + C c4 * X 0) * (X 1 * X 2)) := by
        simp only [H4nfp, map_add, map_zero]; ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [this]; exact add_mem (Ideal.mul_mem_right _ _ hc) (H4memT _ _ _ _)

private lemma H4T_le_A : totalIdeal ≤ surfaceA := by
  unfold totalIdeal surfaceA base u v
  rw [Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · have hv : (X 2 : Poly) ∈ surfaceA :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have h2 : (X 2 : Poly) ^ 2 - X 0 * X 2 = (X 2 - X 0) * X 2 := by ring
    rw [SetLike.mem_coe, h2]
    exact Ideal.mul_mem_left _ _ hv
  · have hv : (X 2 : Poly) ∈ surfaceA :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact Ideal.mul_mem_left _ _ hv

private lemma H4T_le_B : totalIdeal ≤ surfaceB := by
  unfold totalIdeal surfaceB base u v
  rw [Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · have hu : (X 1 : Poly) ∈ surfaceB :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have h2 : (X 1 : Poly) ^ 2 - X 0 * X 1 = (X 1 - X 0) * X 1 := by ring
    rw [SetLike.mem_coe, h2]
    exact Ideal.mul_mem_left _ _ hu
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · have hu : (X 1 : Poly) ∈ surfaceB :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact Ideal.mul_mem_right _ _ hu

private lemma H4inter_le_T : surfaceA ⊓ surfaceB ≤ totalIdeal := by
  intro p hp
  have hA : p ∈ surfaceA := hp.1
  have hB : p ∈ surfaceB := hp.2
  obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ := H4normal p
  have hNA : H4nfp c0 c1 c2 c3 c4 c5 ∈ surfaceA := by
    have := sub_mem hA (H4T_le_A hc); simpa using this
  have hNB : H4nfp c0 c1 c2 c3 c4 c5 ∈ surfaceB := by
    have := sub_mem hB (H4T_le_B hc); simpa using this
  have kA := H4Aker hNA
  have kB := H4Bker hNB
  rw [RingHom.mem_ker] at kA kB
  simp only [H4nfp, H4psiA, H4psiB, map_add, map_mul, eval₂Hom_X',
    eq_intCast] at kA kB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at kA kB
  obtain ⟨h0, h1, h2, h4⟩ := H4coeffs c0 c1 c2 c4 (by simpa using kA)
  obtain ⟨-, -, h3, h5⟩ := H4coeffs c0 c1 c3 c5 (by
    have : ((c0 : H4R) + (c1 : H4R) * (H4e1 + H4e1) + (c3 : H4R) * (H4e1 + H4e2) +
      (c5 : H4R) * ((H4e1 + H4e1) * (H4e1 + H4e2))) =
      ((c0 : H4R) + (c1 : H4R) * (H4e1 + H4e1) + (c2 : H4R) * 0 +
        (c3 : H4R) * (H4e1 + H4e2) + (c4 : H4R) * ((H4e1 + H4e1) * 0) +
        (c5 : H4R) * ((H4e1 + H4e1) * (H4e1 + H4e2))) := by ring
    rw [this]; simpa using kB)
  have : p = (p - H4nfp c0 c1 c2 c3 c4 c5) + H4nfp c0 c1 c2 c3 c4 c5 := by ring
  rw [this]
  refine add_mem hc ?_
  simp [H4nfp, h0, h1, h2, h3, h4, h5]

private lemma H4A_le_S : surfaceA ≤ sectionIdeal := by
  unfold surfaceA sectionIdeal base u v
  rw [Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · have hu : (X 1 : Poly) ∈ sectionIdeal :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h2 : (X 1 : Poly) ^ 2 - X 0 * X 1 = (X 1 - X 0) * X 1 := by ring
    rw [SetLike.mem_coe, h2]
    exact Ideal.mul_mem_left _ _ hu
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))

private lemma H4B_le_S : surfaceB ≤ sectionIdeal := by
  unfold surfaceB sectionIdeal base u v
  rw [Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · have hv : (X 2 : Poly) ∈ sectionIdeal :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have h2 : (X 2 : Poly) ^ 2 - X 0 * X 2 = (X 2 - X 0) * X 2 := by ring
    rw [SetLike.mem_coe, h2]
    exact Ideal.mul_mem_left _ _ hv
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

private lemma H4S_le_sup : sectionIdeal ≤ surfaceA ⊔ surfaceB := by
  unfold sectionIdeal surfaceA surfaceB base u v
  rw [Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
  · exact Submodule.mem_sup_right
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  · exact Submodule.mem_sup_left
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

private lemma H4eq_inf : surfaceA ⊓ surfaceB = totalIdeal := by
  apply le_antisymm H4inter_le_T
  exact le_inf H4T_le_A H4T_le_B

private lemma H4eq_sup : surfaceA ⊔ surfaceB = sectionIdeal := by
  apply le_antisymm
  · exact sup_le H4A_le_S H4B_le_S
  · exact H4S_le_sup

end OMA.R_mo_446398_R1

theorem OMA.solution : OMA.R_mo_446398_R1.H4 := by
  exact ⟨OMA.R_mo_446398_R1.H4eq_inf, OMA.R_mo_446398_R1.H4eq_sup⟩