import OMAReductions.R_mo_329902_R1

-- Step mo-329902.R1.H3: hypothesis H3 of reduction mo-329902.R1
-- Credit: @bigfish170
-- H3 := ∀ (R : Type) [CommRing R] [IsDomain R],     ∃ e : ∀ (U : Opens (PrimeSpectrum.Top R)), U ≠ ⊥ →         ((Spec.structureSheaf R).1.obj (op U)) →+* FractionRing R,       (∀ U hU, Function.Injective (e U hU)) ∧       (∀ (U V : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) (hV : V ≠ ⊥) (h : U ≤ V)         (s : ((Spec.structureSheaf R).1.obj (op V))),         e U hU (((Spec.structureSheaf R).1.map (homOfLE h).op) s) = e V hV s) ∧       (∀ (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) (t : Finset R),         (∀ g ∈ t, g ≠ 0) →         (PrimeSpectrum.zeroLocus (t : Set R))ᶜ = (U : Set (PrimeSpectrum.Top R)) →         ∀ x : FractionRing R, x ∈ Set.range (e U hU) ↔           ∀ g ∈ t, ∃ (a : R) (n : ℕ),             x * (algebraMap R (FractionRing R) g) ^ n = algebraMap R (FractionRing R) a)


open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

section
variable (R : Type) [CommRing R] [IsDomain R]

noncomputable abbrev botPoint : PrimeSpectrum R :=
  ⟨(⊥ : Ideal R), Ideal.isPrime_bot⟩

lemma bot_mem_of_ne_bot (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) :
    (botPoint R : PrimeSpectrum.Top R) ∈ U := by
  have hne : (U : Set (PrimeSpectrum.Top R)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hU
    exact SetLike.coe_injective (by simpa using h)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨t, ⟨g, rfl⟩, hpt, htU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).isOpen_iff.mp U.isOpen p hp
  have hg : g ≠ 0 := by
    intro hg0
    have hmem : p ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) := hpt
    rw [hg0, PrimeSpectrum.basicOpen_zero] at hmem
    exact hmem
  have hbot : (botPoint R : PrimeSpectrum.Top R) ∈ PrimeSpectrum.basicOpen g := by
    rw [PrimeSpectrum.mem_basicOpen]
    intro hmem
    exact hg (Ideal.mem_bot.mp hmem)
  exact htU hbot

lemma nonZeroDivisors_le_bot_primeCompl :
    nonZeroDivisors R ≤ (botPoint R).asIdeal.primeCompl := by
  intro x hx
  change x ∉ (botPoint R).asIdeal
  intro hmem
  exact mem_nonZeroDivisors_iff_ne_zero.mp hx (Ideal.mem_bot.mp hmem)

lemma isLocalization_bot_fractionRing :
    IsLocalization (botPoint R).asIdeal.primeCompl (FractionRing R) := by
  let : IsLocalization (nonZeroDivisors R) (FractionRing R) :=
    inferInstanceAs (IsFractionRing R (FractionRing R))
  refine IsLocalization.of_le (nonZeroDivisors R) (botPoint R).asIdeal.primeCompl
    (nonZeroDivisors_le_bot_primeCompl R) ?_
  intro r hr
  have hrn : r ≠ 0 := by
    intro h0
    apply hr
    change r ∈ (⊥ : Ideal R)
    rw [Ideal.mem_bot]
    exact h0
  have hm : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr hrn
  exact IsLocalization.map_units (FractionRing R) ⟨r, hm⟩

local instance (priority := 100) : IsLocalization (botPoint R).asIdeal.primeCompl (FractionRing R) :=
  isLocalization_bot_fractionRing R

noncomputable def botLocEquiv :
    LocalizedModule (botPoint R).asIdeal.primeCompl R ≃+* FractionRing R :=
  let : IsLocalization (botPoint R).asIdeal.primeCompl
      (LocalizedModule (botPoint R).asIdeal.primeCompl R) :=
    inferInstanceAs (IsLocalization (botPoint R).asIdeal.primeCompl
      (Localization (botPoint R).asIdeal.primeCompl))
  (IsLocalization.algEquiv (botPoint R).asIdeal.primeCompl
    (LocalizedModule (botPoint R).asIdeal.primeCompl R) (FractionRing R)).toRingEquiv

lemma mk_eq_mk'_bot (a : R) (s : (botPoint R).asIdeal.primeCompl) :
    (LocalizedModule.mk a s : LocalizedModule (botPoint R).asIdeal.primeCompl R) =
      IsLocalization.mk' (LocalizedModule (botPoint R).asIdeal.primeCompl R) a s := by
  rw [IsLocalization.mk'_eq_mk']
  let : IsLocalizedModule (botPoint R).asIdeal.primeCompl
      (LocalizedModule.mkLinearMap (botPoint R).asIdeal.primeCompl R) :=
    inferInstanceAs (IsLocalizedModule (botPoint R).asIdeal.primeCompl
      (Algebra.linearMap R (LocalizedModule (botPoint R).asIdeal.primeCompl R)))
  have h := IsLocalizedModule.mk_eq_mk' (S := (botPoint R).asIdeal.primeCompl) (M := R) s a
  rw [h]
  congr 1

lemma mk_one_botLocalized (a : R) (s : (botPoint R).asIdeal.primeCompl) :
    botLocEquiv R (LocalizedModule.mk a s) =
      IsLocalization.mk' (FractionRing R) a s := by
  let : IsLocalization (botPoint R).asIdeal.primeCompl
      (LocalizedModule (botPoint R).asIdeal.primeCompl R) :=
    inferInstanceAs (IsLocalization (botPoint R).asIdeal.primeCompl
      (Localization (botPoint R).asIdeal.primeCompl))
  have h1 : botLocEquiv R = (IsLocalization.algEquiv (botPoint R).asIdeal.primeCompl
      (LocalizedModule (botPoint R).asIdeal.primeCompl R) (FractionRing R)) := rfl
  rw [h1, mk_eq_mk'_bot R a s]
  exact IsLocalization.algEquiv_mk' (S := LocalizedModule (botPoint R).asIdeal.primeCompl R) a s

noncomputable def evalBot (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) :
    ((Spec.structureSheaf R).1.obj (op U)) →+*
      LocalizedModule (botPoint R).asIdeal.primeCompl R where
  toFun s := s.1 ⟨botPoint R, bot_mem_of_ne_bot R U hU⟩
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

noncomputable def evalFrac (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) :
    ((Spec.structureSheaf R).1.obj (op U)) →+* FractionRing R :=
  (botLocEquiv R).toRingHom.comp (evalBot R U hU)

lemma evalFrac_apply (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥)
    (s : ((Spec.structureSheaf R).1.obj (op U))) :
    evalFrac R U hU s =
      botLocEquiv R (s.1 ⟨botPoint R, bot_mem_of_ne_bot R U hU⟩) := rfl

lemma evalFrac_res (U V : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) (hV : V ≠ ⊥)
    (h : U ≤ V) (s : ((Spec.structureSheaf R).1.obj (op V))) :
    evalFrac R U hU (((Spec.structureSheaf R).1.map (homOfLE h).op) s) =
      evalFrac R V hV s := by
  rw [evalFrac_apply, evalFrac_apply]
  congr 1

lemma basicOpen_nonzero_ne_bot {g : R} (hg : g ≠ 0) :
    PrimeSpectrum.basicOpen g ≠ (⊥ : Opens (PrimeSpectrum.Top R)) := by
  intro h
  have hnil : IsNilpotent g := (PrimeSpectrum.basicOpen_eq_bot_iff g).mp h
  exact hg (isNilpotent_iff_eq_zero.mp hnil)

private lemma const_evalFrac (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥)
    (a g : R) (hu : U ≤ PrimeSpectrum.basicOpen g)
    (hpt : (botPoint R : PrimeSpectrum.Top R) ∈ U) :
    evalFrac R U hU (StructureSheaf.const (R := R) (M := R) a g U hu) =
      IsLocalization.mk' (FractionRing R) a
        (⟨g, (hu hpt : (botPoint R : PrimeSpectrum.Top R) ∈ PrimeSpectrum.basicOpen g)⟩ :
          (botPoint R).asIdeal.primeCompl) := by
  show botLocEquiv R ((StructureSheaf.const (R := R) (M := R) a g U hu).1 ⟨botPoint R, hpt⟩) = _
  have h : (StructureSheaf.const (R := R) (M := R) a g U hu).1 ⟨botPoint R, hpt⟩ =
      (LocalizedModule.mk a (S := (botPoint R).asIdeal.primeCompl)
        (⟨g, (hu hpt : (botPoint R : PrimeSpectrum.Top R) ∈ PrimeSpectrum.basicOpen g)⟩ :
          (botPoint R).asIdeal.primeCompl) : LocalizedModule (botPoint R).asIdeal.primeCompl R) := by
    exact StructureSheaf.const_apply (R := R) (M := R) a g U hu ⟨botPoint R, hpt⟩
  rw [h]
  exact mk_one_botLocalized R a _

private lemma evalFrac_algebraMap (V : Opens (PrimeSpectrum.Top R)) (hV : V ≠ ⊥) (r : R) :
    letI : Algebra R ((Spec.structureSheaf R).1.obj (op V)) := StructureSheaf.openAlgebra R (op V)
    evalFrac R V hV (algebraMap R ((Spec.structureSheaf R).1.obj (op V)) r) =
      algebraMap R (FractionRing R) r := by
  let : Algebra R ((Spec.structureSheaf R).1.obj (op V)) := StructureSheaf.openAlgebra R (op V)
  have hconst : (algebraMap R ((Spec.structureSheaf R).1.obj (op V)) r) =
      StructureSheaf.const (R := R) (M := R) r 1 V (by
        intro x _
        rw [PrimeSpectrum.basicOpen_one]
        exact trivial) := rfl
  rw [hconst, const_evalFrac R V hV r 1 _ (bot_mem_of_ne_bot R V hV)]
  have hpt : (botPoint R : PrimeSpectrum.Top R) ∈ V := bot_mem_of_ne_bot R V hV
  have hu : V ≤ PrimeSpectrum.basicOpen (1 : R) := by
    intro x _
    rw [PrimeSpectrum.basicOpen_one]
    exact trivial
  have hsub : (⟨(1 : R), (hu hpt : (botPoint R : PrimeSpectrum.Top R) ∈
      PrimeSpectrum.basicOpen (1 : R))⟩ : (botPoint R).asIdeal.primeCompl) = 1 := rfl
  rw [show (⟨(1 : R), (hu hpt : (botPoint R : PrimeSpectrum.Top R) ∈
      PrimeSpectrum.basicOpen (1 : R))⟩ : (botPoint R).asIdeal.primeCompl) = 1 from hsub]
  exact (IsLocalization.mk'_one (FractionRing R) r).trans rfl

private lemma evalFrac_injective (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) :
    Function.Injective (evalFrac R U hU) := by
  suffices hzero : ∀ s : ((Spec.structureSheaf R).1.obj (op U)),
      evalFrac R U hU s = 0 → s = 0 by
    intro s t hst
    have hsub : evalFrac R U hU (s - t) = 0 := by
      rw [map_sub, hst, sub_self]
    exact sub_eq_zero.mp (hzero (s - t) hsub)
  intro s hs
  apply Subtype.ext
  funext x
  obtain ⟨g, hxg, iUV, f, hconst⟩ := StructureSheaf.exists_const (R := R) (M := R) U s x.1 x.2
  have hg0 : g ≠ 0 := by
    intro hg0
    rw [hg0, PrimeSpectrum.basicOpen_zero] at hxg
    exact hxg
  have hbg : PrimeSpectrum.basicOpen g ≠ (⊥ : Opens (PrimeSpectrum.Top R)) :=
    basicOpen_nonzero_ne_bot (R := R) hg0
  have hpt : (botPoint R : PrimeSpectrum.Top R) ∈ PrimeSpectrum.basicOpen g :=
    bot_mem_of_ne_bot R (PrimeSpectrum.basicOpen g) hbg
  have hmap : (structureSheafInType R R).obj.map iUV.hom.op s =
      ((Spec.structureSheaf R).1.map (homOfLE iUV).op) s := rfl
  have hconst' : StructureSheaf.const (R := R) (M := R) f g
      (PrimeSpectrum.basicOpen g) (by intro y hy; exact hy) =
      ((Spec.structureSheaf R).1.map (homOfLE iUV).op) s := hconst.trans hmap
  have hce := const_evalFrac R (PrimeSpectrum.basicOpen g) hbg f g (by intro y hy; exact hy) hpt
  have heq := congrArg (evalFrac R (PrimeSpectrum.basicOpen g) hbg) hconst'
  rw [hce] at heq
  have hres := evalFrac_res R (PrimeSpectrum.basicOpen g) U hbg hU iUV s
  have heq2 : IsLocalization.mk' (FractionRing R) f
      (⟨g, (show g ∈ (botPoint R).asIdeal.primeCompl from hpt)⟩ :
        (botPoint R).asIdeal.primeCompl) = 0 := heq.trans (hres.trans hs)
  have hmem : g ∈ (botPoint R).asIdeal.primeCompl := hpt
  have hf0 : f = 0 := by
    have h1 := (IsLocalization.mk'_eq_iff_eq_mul (x := f)
      (y := (⟨g, hmem⟩ : (botPoint R).asIdeal.primeCompl))
      (z := (0 : FractionRing R))).mp heq2
    rw [zero_mul] at h1
    exact IsFractionRing.to_map_eq_zero_iff.mp h1
  have hconst0 : StructureSheaf.const (R := R) (M := R) 0 g
      (PrimeSpectrum.basicOpen g) (by intro y hy; exact hy) =
      (structureSheafInType R R).obj.map iUV.hom.op s := by
    rw [hf0] at hconst
    exact hconst
  have hc : StructureSheaf.const (R := R) (M := R) 0 g
      (PrimeSpectrum.basicOpen g) (by intro y hy; exact hy) = 0 :=
    StructureSheaf.const_zero (R := R) (M := R) g (PrimeSpectrum.basicOpen g)
      (by intro y hy; exact hy)
  have hres0 : (structureSheafInType R R).obj.map iUV.hom.op s =
      (0 : (structureSheafInType R R).obj.obj (op (PrimeSpectrum.basicOpen g))) :=
    hconst0.symm.trans hc
  have hval0 : ((structureSheafInType R R).obj.map iUV.hom.op s).1 ⟨x.1, hxg⟩ = 0 := by
    rw [hres0]
    rfl
  have hresap := StructureSheaf.res_apply (R := R) (M := R) U (PrimeSpectrum.basicOpen g)
    iUV.hom s ⟨x.1, hxg⟩
  exact hresap.symm.trans hval0

omit [IsDomain R] in
private lemma basicOpen_le_of_cover
    (U : Opens (PrimeSpectrum.Top R)) (t : Finset R)
    (hUt : (PrimeSpectrum.zeroLocus (t : Set R))ᶜ = (U : Set (PrimeSpectrum.Top R)))
    {g : R} (hg : g ∈ t) :
    PrimeSpectrum.basicOpen g ≤ U := by
  intro p hp
  have hpU : p ∈ (U : Set (PrimeSpectrum.Top R)) := by
    rw [← hUt]
    change p ∈ (PrimeSpectrum.zeroLocus (t : Set R))ᶜ
    rw [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus]
    intro hsub
    exact (PrimeSpectrum.mem_basicOpen g p).mp hp (hsub (Finset.mem_coe.mpr hg))
  exact hpU

omit [IsDomain R] in
private lemma U_le_iSup_basicOpen
    (U : Opens (PrimeSpectrum.Top R)) (t : Finset R)
    (hUt : (PrimeSpectrum.zeroLocus (t : Set R))ᶜ = (U : Set (PrimeSpectrum.Top R))) :
    U ≤ (⨆ g : {g : R // g ∈ t}, PrimeSpectrum.basicOpen g.1) := by
  intro p hp
  have hpU : p ∈ (PrimeSpectrum.zeroLocus (t : Set R))ᶜ := by
    rw [hUt]
    exact hp
  have hpU' : ¬ (∀ g ∈ (t : Set R), g ∈ p.asIdeal) := by
    intro h
    exact hpU ((PrimeSpectrum.mem_zeroLocus p (t : Set R)).mpr h)
  push Not at hpU'
  obtain ⟨g, hg_mem, hgp⟩ := hpU'
  have hg : g ∈ t := Finset.mem_coe.mp hg_mem
  have hpD : p ∈ PrimeSpectrum.basicOpen g := (PrimeSpectrum.mem_basicOpen g p).mpr hgp
  exact Opens.mem_iSup.mpr ⟨⟨g, hg⟩, hpD⟩

private lemma finset_nonempty_of_cover
    (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) (t : Finset R)
    (hUt : (PrimeSpectrum.zeroLocus (t : Set R))ᶜ = (U : Set (PrimeSpectrum.Top R))) :
    t.Nonempty := by
  by_contra ht
  have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
  have hmem : (botPoint R : PrimeSpectrum.Top R) ∈ U := bot_mem_of_ne_bot R U hU
  have hmembot : (botPoint R : PrimeSpectrum.Top R) ∈ (PrimeSpectrum.zeroLocus (t : Set R))ᶜ := by
    rw [hUt]
    exact hmem
  have hnotmem : (botPoint R : PrimeSpectrum.Top R) ∉ PrimeSpectrum.zeroLocus (t : Set R) := by
    simpa using hmembot
  apply hnotmem
  rw [PrimeSpectrum.mem_zeroLocus]
  rw [ht0]
  intro x hx
  simp at hx

private lemma range_mp (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) (t : Finset R)
    (ht0 : ∀ g ∈ t, g ≠ 0)
    (hUt : (PrimeSpectrum.zeroLocus (t : Set R))ᶜ = (U : Set (PrimeSpectrum.Top R)))
    {x : FractionRing R} (hx : x ∈ Set.range (evalFrac R U hU)) :
    ∀ g ∈ t, ∃ (a : R) (n : ℕ),
      x * (algebraMap R (FractionRing R) g) ^ n = algebraMap R (FractionRing R) a := by
  obtain ⟨s, rfl⟩ := hx
  intro g hg
  have hg0 : g ≠ 0 := ht0 g hg
  have hDg : PrimeSpectrum.basicOpen g ≠ (⊥ : Opens (PrimeSpectrum.Top R)) :=
    basicOpen_nonzero_ne_bot (R := R) hg0
  have hDgU : PrimeSpectrum.basicOpen g ≤ U :=
    basicOpen_le_of_cover R U t hUt hg
  let : Algebra R ((Spec.structureSheaf R).1.obj (op (PrimeSpectrum.basicOpen g))) :=
    StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen g))
  let : IsLocalization.Away g ((Spec.structureSheaf R).1.obj (op (PrimeSpectrum.basicOpen g))) :=
    StructureSheaf.IsLocalization.to_basicOpen R g
  let res : ((Spec.structureSheaf R).1.obj (op (PrimeSpectrum.basicOpen g))) :=
    ((Spec.structureSheaf R).1.map (homOfLE hDgU).op) s
  obtain ⟨⟨a, ⟨w, hw⟩⟩, hsurj⟩ := IsLocalization.surj (Submonoid.powers g) res
  rcases hw with ⟨n, rfl⟩
  have h1 := congrArg (evalFrac R (PrimeSpectrum.basicOpen g) hDg) hsurj
  rw [map_mul] at h1
  have hL : evalFrac R (PrimeSpectrum.basicOpen g) hDg res = evalFrac R U hU s :=
    evalFrac_res R (PrimeSpectrum.basicOpen g) U hDg hU hDgU s
  have hA : evalFrac R (PrimeSpectrum.basicOpen g) hDg
      (algebraMap R ((Spec.structureSheaf R).1.obj (op (PrimeSpectrum.basicOpen g))) (g ^ n)) =
      (algebraMap R (FractionRing R) g) ^ n := by
    rw [evalFrac_algebraMap R (PrimeSpectrum.basicOpen g) hDg (g ^ n)]
    rw [map_pow]
  have hB : evalFrac R (PrimeSpectrum.basicOpen g) hDg
      (algebraMap R ((Spec.structureSheaf R).1.obj (op (PrimeSpectrum.basicOpen g))) a) =
      algebraMap R (FractionRing R) a :=
    evalFrac_algebraMap R (PrimeSpectrum.basicOpen g) hDg a
  rw [hL, hA, hB] at h1
  exact ⟨a, n, h1⟩

private lemma evalFrac_const (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥)
    (a g : R) (n : ℕ) (hu : U ≤ PrimeSpectrum.basicOpen (g ^ n))
    {x : FractionRing R}
    (hx : x * (algebraMap R (FractionRing R) g) ^ n = algebraMap R (FractionRing R) a) :
    evalFrac R U hU (StructureSheaf.const (R := R) (M := R) a (g ^ n) U hu) = x := by
  have hpt : (botPoint R : PrimeSpectrum.Top R) ∈ U := bot_mem_of_ne_bot R U hU
  have h1 := const_evalFrac R U hU a (g ^ n) hu hpt
  rw [h1]
  rw [IsLocalization.mk'_eq_iff_eq_mul]
  rw [map_pow]
  exact hx.symm

private lemma range_mpr (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) (t : Finset R)
    (ht0 : ∀ g ∈ t, g ≠ 0)
    (hUt : (PrimeSpectrum.zeroLocus (t : Set R))ᶜ = (U : Set (PrimeSpectrum.Top R)))
    {x : FractionRing R}
    (hx : ∀ g ∈ t, ∃ (a : R) (n : ℕ),
      x * (algebraMap R (FractionRing R) g) ^ n = algebraMap R (FractionRing R) a) :
    x ∈ Set.range (evalFrac R U hU) := by
  classical
  let idx := {g : R // g ∈ t}
  let D : idx → Opens (PrimeSpectrum.Top R) := fun g => PrimeSpectrum.basicOpen g.1
  have hDne : ∀ g : idx, D g ≠ ⊥ := by
    intro g
    exact basicOpen_nonzero_ne_bot (R := R) (ht0 g.1 g.2)
  have hDle : ∀ g : idx, D g ≤ U := by
    intro g
    exact basicOpen_le_of_cover R U t hUt g.2
  have hsf : ∀ g : idx,
      ∃ (s : ((Spec.structureSheaf R).1.obj (op (D g)))),
        evalFrac R (D g) (hDne g) s = x := by
    intro g
    obtain ⟨a, n, ha⟩ := hx g.1 g.2
    let hu : D g ≤ PrimeSpectrum.basicOpen (g.1 ^ n) := PrimeSpectrum.le_basicOpen_pow g.1 n
    refine ⟨StructureSheaf.const (R := R) (M := R) a (g.1 ^ n) (D g) hu, ?_⟩
    exact evalFrac_const R (D g) (hDne g) a g.1 n hu ha
  choose sf hsf_eq using hsf
  have hcompat : TopCat.Presheaf.IsCompatible (Spec.structureSheaf R).1 D sf := by
    intro i j
    have hij : D i ⊓ D j ≠ ⊥ := by
      have hne : i.1 * j.1 ≠ 0 := mul_ne_zero (ht0 i.1 i.2) (ht0 j.1 j.2)
      have hEq : D i ⊓ D j = PrimeSpectrum.basicOpen (i.1 * j.1) :=
        (PrimeSpectrum.basicOpen_mul i.1 j.1).symm
      rw [hEq]
      exact basicOpen_nonzero_ne_bot (R := R) hne
    apply (evalFrac_injective R (D i ⊓ D j) hij)
    have h1 := evalFrac_res R (D i ⊓ D j) (D i) hij (hDne i)
      (show D i ⊓ D j ≤ D i from inf_le_left)
      (sf i)
    have h2 := evalFrac_res R (D i ⊓ D j) (D j) hij (hDne j)
      (show D i ⊓ D j ≤ D j from inf_le_right)
      (sf j)
    have hl : ((Spec.structureSheaf R).1.map ((D i).infLELeft (D j)).op) (sf i) =
        ((Spec.structureSheaf R).1.map (homOfLE (inf_le_left : D i ⊓ D j ≤ D i)).op) (sf i) := rfl
    have hr : ((Spec.structureSheaf R).1.map ((D i).infLERight (D j)).op) (sf j) =
        ((Spec.structureSheaf R).1.map (homOfLE (inf_le_right : D i ⊓ D j ≤ D j)).op) (sf j) := rfl
    rw [hl, hr, h1, h2, hsf_eq i, hsf_eq j]
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (Spec.structureSheaf R) D U
    (fun g => homOfLE (hDle g)) (U_le_iSup_basicOpen R U t hUt) sf hcompat
  have htn : t.Nonempty := finset_nonempty_of_cover R U hU t hUt
  obtain ⟨g0, hg0⟩ := htn
  let g : idx := ⟨g0, hg0⟩
  have h1 : evalFrac R U hU s = evalFrac R (D g) (hDne g) (sf g) := by
    have hres := evalFrac_res R (D g) U (hDne g) hU (hDle g) s
    rw [← hres]
    have hsg : ((Spec.structureSheaf R).1.map (homOfLE (hDle g)).op) s = sf g := hs g
    rw [hsg]
  have h2 : evalFrac R (D g) (hDne g) (sf g) = x := hsf_eq g
  exact ⟨s, h1.trans h2⟩

end

theorem OMA.solution : OMA.R_mo_329902_R1.H3 := by
  intro R _ _
  refine ⟨fun U hU => evalFrac R U hU, ?_, ?_, ?_⟩
  · intro U hU
    exact evalFrac_injective R U hU
  · intro U V hU hV h s
    exact evalFrac_res R U V hU hV h s
  · intro U hU t ht0 hUt x
    constructor
    · intro hx
      exact range_mp R U hU t ht0 hUt hx
    · intro hx
      exact range_mpr R U hU t ht0 hUt hx
