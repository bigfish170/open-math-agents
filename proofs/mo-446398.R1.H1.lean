import OMAReductions.R_mo_446398_R1

-- Step mo-446398.R1.H1: hypothesis H1 of reduction mo-446398.R1
-- Credit: @bigfish170

open OMA.S_mo_446398

namespace OMA.R_mo_446398_R1

private lemma sm_zero (x : V) : sm 0 x = zeroV := by
  cases x; simp [sm, zeroV]

private lemma sm_zero_left (k : ℂ) : sm k zeroV = zeroV := by
  simp [sm, zeroV]

private lemma sm_smul (a b : ℂ) (x : V) : sm a (sm b x) = sm (a * b) x := by
  cases x
  simp only [sm, V.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma sm_eq_zero_iff {x : V} (hx : x ≠ zeroV) (k : ℂ) :
    sm k x = zeroV ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    have hk' : ¬ k = 0 := hk
    apply hx
    cases x with | mk t a b c d e f =>
      have ht : k * t = 0 := congrArg V.t h
      have ha : k * a = 0 := congrArg V.a h
      have hb : k * b = 0 := congrArg V.b h
      have hc : k * c = 0 := congrArg V.c h
      have hd : k * d = 0 := congrArg V.d h
      have he : k * e = 0 := congrArg V.e h
      have hf : k * f = 0 := congrArg V.f h
      have ht' : t = 0 := (mul_eq_zero.mp ht).resolve_left hk'
      have ha' : a = 0 := (mul_eq_zero.mp ha).resolve_left hk'
      have hb' : b = 0 := (mul_eq_zero.mp hb).resolve_left hk'
      have hc' : c = 0 := (mul_eq_zero.mp hc).resolve_left hk'
      have hd' : d = 0 := (mul_eq_zero.mp hd).resolve_left hk'
      have he' : e = 0 := (mul_eq_zero.mp he).resolve_left hk'
      have hf' : f = 0 := (mul_eq_zero.mp hf).resolve_left hk'
      simp [zeroV, ht', ha', hb', hc', hd', he', hf']
  · intro hk; subst hk; exact sm_zero x

private lemma lin_zeroV_left (s t : ℂ) (y : V) : lin s t zeroV y = sm t y := by
  cases y; simp [lin, sm, zeroV]

private lemma lin_self_zero_left (s : ℂ) (x y : V) : lin s 0 x y = sm s x := by
  cases x; cases y; simp [lin, sm]

private lemma V.ext {x y : V} (h : x.t = y.t ∧ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧
    x.d = y.d ∧ x.e = y.e ∧ x.f = y.f) : x = y := by
  cases x; cases y; simp only [V.mk.injEq] at h ⊢; tauto

private lemma D_sm (k : ℂ) (x : V) : D (sm k x) = sm k (D x) := by
  cases x; simp [D, sm, mul_neg]; ring

private lemma D_lin (s t : ℂ) (x y : V) : D (lin s t x y) = lin s t (D x) (D y) := by
  cases x; cases y
  apply V.ext
  simp only [D, lin, mul_neg]
  repeat' constructor <;> try trivial
  all_goals ring

private lemma D_nilpotent (x : V) : D (D (D x)) = zeroV := by
  cases x; simp [D, zeroV]

private lemma annihilate_self_iff_sqZero (x : V) : annihilate x x ↔ sqZero x := by
  cases x with | mk t a b c d e f =>
  simp only [annihilate, sqZero]
  constructor
  · intro ⟨h1, _⟩
    simpa [sq] using h1
  · intro h1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [sq] using h1
    · linear_combination h1
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring

private lemma annihilate_symm {x y : V} (h : annihilate x y) : annihilate y x := by
  cases x with | mk xt xa xb xc xd xe xf =>
  cases y with | mk yt ya yb yc yd ye yf =>
  simp only [annihilate] at h ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h2
  · linear_combination h1
  · linear_combination -h3
  · linear_combination -h4
  · linear_combination -h5
  · linear_combination -h6
  · linear_combination -h7
  · linear_combination -h8

private lemma annihilate_lin_left {s t : ℂ} {x y w : V}
    (hx : annihilate x w) (hy : annihilate y w) :
    annihilate (lin s t x y) w := by
  cases x with | mk xt xa xb xc xd xe xf =>
  cases y with | mk yt ya yb yc yd ye yf =>
  cases w with | mk wt wa wb wc wd we wf =>
  simp only [annihilate, lin] at hx hy ⊢
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := hx
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination s*a1 + t*b1
  · linear_combination s*a2 + t*b2
  · linear_combination s*a3 + t*b3
  · linear_combination s*a4 + t*b4
  · linear_combination s*a5 + t*b5
  · linear_combination s*a6 + t*b6
  · linear_combination s*a7 + t*b7
  · linear_combination s*a8 + t*b8

private lemma annihilate_lin_right {s t : ℂ} {z x y : V}
    (hx : annihilate z x) (hy : annihilate z y) :
    annihilate z (lin s t x y) := by
  cases z with | mk zt za zb zc zd ze zf =>
  cases x with | mk xt xa xb xc xd xe xf =>
  cases y with | mk yt ya yb yc yd ye yf =>
  simp only [annihilate, lin] at hx hy ⊢
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := hx
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination s*a1 + t*b1
  · linear_combination s*a2 + t*b2
  · linear_combination s*a3 + t*b3
  · linear_combination s*a4 + t*b4
  · linear_combination s*a5 + t*b5
  · linear_combination s*a6 + t*b6
  · linear_combination s*a7 + t*b7
  · linear_combination s*a8 + t*b8

private lemma stable_to_springer {x y : V} (hf : frame x y)
    (hs : stableFlag (line x) (plane x y)) : springer x y := by
  rcases hs with ⟨_, hann, hDline, hDplane⟩
  have hxP : x ∈ plane x y := ⟨1, 0, by simp [lin]⟩
  have hyP : y ∈ plane x y := ⟨0, 1, by simp [lin]⟩
  have hxx : annihilate x x := hann x hxP x hxP
  have hyy : annihilate y y := hann y hyP y hyP
  have hxy : annihilate x y := hann x hxP y hyP
  have hsqx : sqZero x := (annihilate_self_iff_sqZero x).mp hxx
  have hsqy : sqZero y := (annihilate_self_iff_sqZero y).mp hyy
  have hxne : x ≠ zeroV := hf.1
  have hDx0 : D x = zeroV := by
    obtain ⟨s, hsx⟩ := hDline x ⟨1, by cases x; simp [sm]⟩
    have hnil : sm (s * s * s) x = zeroV := by
      have h1 : D (D (D x)) = sm (s * s * s) x := by
        calc D (D (D x)) = D (D (sm s x)) := by rw [hsx]
          _ = D (sm s (D x)) := by rw [D_sm s x]
          _ = D (sm s (sm s x)) := by rw [hsx]
          _ = sm s (D (sm s x)) := D_sm s (sm s x)
          _ = sm s (sm s (D x)) := by rw [D_sm s x]
          _ = sm s (sm s (sm s x)) := by rw [hsx]
          _ = sm (s * s * s) x := by
            rw [sm_smul, sm_smul]
      rw [← h1]
      exact D_nilpotent x
    have hs0 : s * s * s = 0 :=
      (sm_eq_zero_iff hxne (s * s * s)).mp hnil
    have hs0' : s = 0 := by
      rcases mul_eq_zero.mp hs0 with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact h2
        · exact h2
      · exact h1
    rw [hsx, hs0', sm_zero]
  have hDy : ∃ k : ℂ, D y = sm k x := by
    obtain ⟨p, q, hpq⟩ := hDplane y hyP
    by_cases hq : q = 0
    · refine ⟨p, ?_⟩
      rw [hpq, hq, lin_self_zero_left]
    · have hD2 : D (D y) = sm q (D y) := by
        calc D (D y) = D (lin p q x y) := by rw [hpq]
          _ = lin p q (D x) (D y) := D_lin p q x y
          _ = lin p q zeroV (D y) := by rw [hDx0]
          _ = sm q (D y) := lin_zeroV_left p q (D y)
      have hD3 : D (D (D y)) = sm (q * q) (D y) := by
        calc D (D (D y)) = D (sm q (D y)) := by rw [hD2]
          _ = sm q (D (D y)) := D_sm q (D y)
          _ = sm q (sm q (D y)) := by rw [hD2]
          _ = sm (q * q) (D y) := sm_smul q q (D y)
      have h30 : sm (q * q) (D y) = zeroV := by
        rw [← hD3]
        exact D_nilpotent y
      have hdy0 : D y = zeroV := by
        by_contra hne
        have hq2 : q * q = 0 := (sm_eq_zero_iff hne (q * q)).mp h30
        rcases mul_eq_zero.mp hq2 with h | h
        · exact hq h
        · exact hq h
      exact ⟨0, by rw [hdy0, sm_zero]⟩
  exact ⟨hf, hsqx, hsqy, hxy, hDx0, hDy⟩

private lemma springer_to_stable {x y : V} (hs : springer x y) :
    stableFlag (line x) (plane x y) := by
  rcases hs with ⟨hf, hsqx, hsqy, hxy, hDx0, k, hDyk⟩
  refine ⟨⟨x, y, hf, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro z hz w hw
    obtain ⟨s1, t1, rfl⟩ := hz
    obtain ⟨s2, t2, rfl⟩ := hw
    have hxx : annihilate x x := (annihilate_self_iff_sqZero x).mpr hsqx
    have hyy : annihilate y y := (annihilate_self_iff_sqZero y).mpr hsqy
    have hyx : annihilate y x := annihilate_symm hxy
    have hxw : annihilate x (lin s2 t2 x y) :=
      annihilate_lin_right hxx hxy
    have hyw : annihilate y (lin s2 t2 x y) :=
      annihilate_lin_right hyx hyy
    exact annihilate_lin_left hxw hyw
  · intro z hz
    obtain ⟨s, rfl⟩ := hz
    refine ⟨0, ?_⟩
    rw [D_sm, hDx0, sm_zero_left, sm_zero]
  · intro z hz
    obtain ⟨s, t, rfl⟩ := hz
    refine ⟨t * k, 0, ?_⟩
    rw [D_lin, hDx0, hDyk, lin_zeroV_left]
    rw [lin_self_zero_left, sm_smul]

end OMA.R_mo_446398_R1

theorem OMA.solution : OMA.R_mo_446398_R1.H1 := by
  intro x y hf
  exact ⟨OMA.R_mo_446398_R1.stable_to_springer hf,
    OMA.R_mo_446398_R1.springer_to_stable⟩