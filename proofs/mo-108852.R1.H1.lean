import OMAReductions.R_mo_108852_R1

open scoped BigOperators
open Matrix Polynomial
open OMA.S_mo_108852 (Subsets additiveCompound)

namespace OMA.G20_mo_108852_H1

variable {R : Type} [CommRing R]

noncomputable section

def idx {n k : ℕ} (S : Subsets n k) : Fin k ↪o Fin n :=
  S.val.orderEmbOfFin S.property

def compound {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Subsets n k) (Subsets n k) R :=
  fun S T => (A.submatrix (idx S) (idx T)).det

-- In the exterior-power basis, each matrix entry is a minor determinant.
theorem compound_mul {n k : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    compound k (A * B) = compound k A * compound k B := by
  classical
  let b := Pi.basisFun R (Fin n)
  let b' : Module.Basis (Subsets n k) R _ := b.exteriorPower k
  have hm (M : Matrix (Fin n) (Fin n) R) :
      LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k)
        (exteriorPower.map k (Matrix.toLin' M)) = compound k M := by
    ext S T
    rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
      ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [b, compound, idx, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hm' (M : Matrix (Fin n) (Fin n) R) :
      LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' M)) = compound k M :=
    hm M
  have hc : LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' (A * B))) =
      LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' A)) *
        LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' B)) := by
    rw [Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp b' b' b']
  exact (hm' (A * B)).symm.trans (hc.trans (congrArg₂ (· * ·) (hm' A) (hm' B)))

theorem compound_one {n k : ℕ} :
    compound (R := R) (n := n) k 1 = 1 := by
  classical
  let b := Pi.basisFun R (Fin n)
  let b' : Module.Basis (Subsets n k) R _ := b.exteriorPower k
  have hm (M : Matrix (Fin n) (Fin n) R) :
      LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k)
        (exteriorPower.map k (Matrix.toLin' M)) = compound k M := by
    ext S T
    rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
      ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [b, compound, idx, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hm' : LinearMap.toMatrix b' b'
      (exteriorPower.map k (Matrix.toLin' (1 : Matrix (Fin n) (Fin n) R))) = compound k 1 :=
    hm 1
  rw [← hm', Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

def pencil {ι : Type} [DecidableEq ι] (A : Matrix ι ι R) :
    Matrix ι ι (Polynomial R) :=
  fun i j => (if i = j then 1 else 0) + X * C (A i j)

theorem compound_pencil {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) (S T : Subsets n k) :
    ((compound k (pencil A)) S T).coeff 1 = additiveCompound k A S T := rfl

theorem pencil_intertwine {ι : Type} [Fintype ι] [DecidableEq ι] (A P T : Matrix ι ι R)
    (h : A * P = P * T) :
    pencil A * P.map (C : R →+* Polynomial R) = P.map (C : R →+* Polynomial R) * pencil T := by
  classical
  have hp (M : Matrix ι ι R) :
      pencil M = 1 + (X : Polynomial R) • (M.map (C : R →+* Polynomial R)) := by
    ext i j
    simp [pencil, Matrix.one_apply, smul_eq_mul]
  rw [hp, hp, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hh := congrArg (fun Q : Matrix ι ι R => Q.map (C : R →+* Polynomial R)) h
  simp only [Matrix.map_mul] at hh
  rw [hh]

theorem compound_map {n k : ℕ} (P : Matrix (Fin n) (Fin n) R) :
    compound k (P.map (C : R →+* Polynomial R)) = (compound k P).map C := by
  apply Matrix.ext
  intro S T
  exact ((C : R →+* Polynomial R).map_det (P.submatrix (idx S) (idx T))).symm

-- The constant factor in each product lets coefficient 1 pass through matrix multiplication.
theorem additive_intertwine {n k : ℕ} (A P T : Matrix (Fin n) (Fin n) R)
    (h : A * P = P * T) :
    additiveCompound k A * compound k P = compound k P * additiveCompound k T := by
  have hm := congrArg (compound (R := Polynomial R) (n := n) k) (pencil_intertwine A P T h)
  rw [compound_mul, compound_mul, compound_map] at hm
  ext S U
  have hh := congrArg (fun M : Matrix (Subsets n k) (Subsets n k) (Polynomial R) =>
    (M S U).coeff 1) hm
  simpa only [Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_mul_C, coeff_C_mul,
    compound_pencil] using hh

end

end OMA.G20_mo_108852_H1

open OMA.G20_mo_108852_H1 in
theorem OMA.solution : OMA.R_mo_108852_R1.H1 := by
  intro R _ n k A B P h
  have hU := additive_intertwine (R := R) (n := n) (k := k) A P.val B h
  refine ⟨⟨compound k P.val, compound k P.inv, ?_, ?_⟩, hU⟩
  · calc compound k P.val * compound k P.inv = compound k (P.val * P.inv) := (compound_mul _ _).symm
      _ = compound k 1 := by rw [P.val_inv]
      _ = 1 := compound_one
  · calc compound k P.inv * compound k P.val = compound k (P.inv * P.val) := (compound_mul _ _).symm
      _ = compound k 1 := by rw [P.inv_val]
      _ = 1 := compound_one
