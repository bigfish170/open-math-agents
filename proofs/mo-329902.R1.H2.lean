import OMAReductions.R_mo_329902_R1

-- Step mo-329902.R1.H2: hypothesis H2 of reduction mo-329902.R1
-- Credit: @bigfish170
-- H2 := ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
--     (t : Finset R), t.Nonempty → (∀ g ∈ t, g ≠ 0) →
--     ∃ f : R, f ≠ 0 ∧ (∀ g ∈ t, f ∣ g) ∧
--       ∀ x : FractionRing R,
--         (∀ g ∈ t, ∃ (a : R) (n : ℕ),
--           x * (algebraMap R (FractionRing R) g) ^ n = algebraMap R (FractionRing R) a) ↔
--         ∃ (a : R) (n : ℕ),
--           x * (algebraMap R (FractionRing R) f) ^ n = algebraMap R (FractionRing R) a

namespace OMA.Proof_mo_329902_R1_H2

open UniqueFactorizationMonoid

private lemma reduced_fraction_rep
    (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (x : FractionRing R) :
    ∃ p q : R, q ≠ 0 ∧ IsRelPrime p q ∧
      x * algebraMap R (FractionRing R) q = algebraMap R (FractionRing R) p := by
  classical
  have : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  obtain ⟨a, b, hb_mem, hx⟩ := IsFractionRing.div_surjective R x
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  obtain ⟨a', b', ha', hb', hunit⟩ := extract_gcd a b
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    apply hb
    rw [hb', mul_zero]
  refine ⟨a', b', hb'0, ?_, ?_⟩
  · rw [gcd_isUnit_iff_isRelPrime] at hunit
    exact hunit
  · have hd : gcd a b ≠ 0 := ne_zero_of_dvd_ne_zero hb (gcd_dvd_right a b)
    have hmap_d : algebraMap R (FractionRing R) (gcd a b) ≠ 0 := by
      intro h
      apply hd
      exact IsFractionRing.to_map_eq_zero_iff.mp h
    have hmap_b' : algebraMap R (FractionRing R) b' ≠ 0 := by
      intro h
      apply hb'0
      exact IsFractionRing.to_map_eq_zero_iff.mp h
    have hxa : x = algebraMap R (FractionRing R) a' / algebraMap R (FractionRing R) b' := by
      have h1 : algebraMap R (FractionRing R) a = algebraMap R (FractionRing R) (gcd a b * a') :=
        congrArg (algebraMap R (FractionRing R)) ha'
      have h2 : algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) (gcd a b * b') :=
        congrArg (algebraMap R (FractionRing R)) hb'
      calc
        x = algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b := hx.symm
        _ = algebraMap R (FractionRing R) (gcd a b * a') /
              algebraMap R (FractionRing R) (gcd a b * b') := by rw [h1, h2]
        _ = (algebraMap R (FractionRing R) (gcd a b) * algebraMap R (FractionRing R) a') /
              (algebraMap R (FractionRing R) (gcd a b) * algebraMap R (FractionRing R) b') := by
                rw [map_mul, map_mul]
        _ = algebraMap R (FractionRing R) a' / algebraMap R (FractionRing R) b' := by
              rw [mul_div_mul_left _ _ hmap_d]
    calc
      x * algebraMap R (FractionRing R) b'
          = (algebraMap R (FractionRing R) a' / algebraMap R (FractionRing R) b') *
              algebraMap R (FractionRing R) b' := by rw [hxa]
      _ = algebraMap R (FractionRing R) a' := div_mul_cancel₀ _ hmap_b'

private lemma away_iff_dvd_pow
    (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (x : FractionRing R) (p q g : R)
    (hx : x * algebraMap R (FractionRing R) q = algebraMap R (FractionRing R) p)
    (hrel : IsRelPrime p q) :
    (∃ (a : R) (n : ℕ),
        x * (algebraMap R (FractionRing R) g) ^ n = algebraMap R (FractionRing R) a) ↔
      ∃ n : ℕ, q ∣ g ^ n := by
  constructor
  · rintro ⟨a, n, ha⟩
    refine ⟨n, ?_⟩
    have h1 : x * algebraMap R (FractionRing R) (g ^ n) = algebraMap R (FractionRing R) a := by
      rwa [map_pow]
    have h4 : algebraMap R (FractionRing R) (p * g ^ n) =
        algebraMap R (FractionRing R) (a * q) := by
      rw [map_mul, map_mul]
      calc
        algebraMap R (FractionRing R) p * algebraMap R (FractionRing R) (g ^ n)
            = (x * algebraMap R (FractionRing R) q) *
                algebraMap R (FractionRing R) (g ^ n) := by rw [hx]
        _ = x * algebraMap R (FractionRing R) (g ^ n) * algebraMap R (FractionRing R) q := by
              ring
        _ = algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) q := by rw [h1]
    have h5 : p * g ^ n = a * q := IsFractionRing.injective R (FractionRing R) h4
    have hq_dvd : q ∣ p * g ^ n := h5.symm ▸ dvd_mul_left q a
    exact hrel.symm.dvd_of_dvd_mul_left hq_dvd
  · rintro ⟨n, hdvd⟩
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨p * c, n, ?_⟩
    calc
      x * (algebraMap R (FractionRing R) g) ^ n
          = x * algebraMap R (FractionRing R) (g ^ n) := by rw [map_pow]
      _ = x * algebraMap R (FractionRing R) (q * c) := by rw [hc]
      _ = x * (algebraMap R (FractionRing R) q * algebraMap R (FractionRing R) c) := by
            rw [map_mul]
      _ = (x * algebraMap R (FractionRing R) q) * algebraMap R (FractionRing R) c := by
            ring
      _ = algebraMap R (FractionRing R) p * algebraMap R (FractionRing R) c := by rw [hx]
      _ = algebraMap R (FractionRing R) (p * c) := by rw [map_mul]

private lemma mul_pow_eq_of_dvd_pow
    (R : Type) [CommRing R] [IsDomain R]
    (x : FractionRing R) (p q f : R) (n : ℕ)
    (hx : x * algebraMap R (FractionRing R) q = algebraMap R (FractionRing R) p)
    (hd : q ∣ f ^ n) :
    ∃ a : R,
      x * (algebraMap R (FractionRing R) f) ^ n = algebraMap R (FractionRing R) a := by
  obtain ⟨c, hc⟩ := hd
  refine ⟨p * c, ?_⟩
  calc
    x * (algebraMap R (FractionRing R) f) ^ n
        = x * algebraMap R (FractionRing R) (f ^ n) := by rw [map_pow]
    _ = x * algebraMap R (FractionRing R) (q * c) := by rw [hc]
    _ = x * (algebraMap R (FractionRing R) q * algebraMap R (FractionRing R) c) := by
          rw [map_mul]
    _ = (x * algebraMap R (FractionRing R) q) * algebraMap R (FractionRing R) c := by
          ring
    _ = algebraMap R (FractionRing R) p * algebraMap R (FractionRing R) c := by rw [hx]
    _ = algebraMap R (FractionRing R) (p * c) := by rw [map_mul]

private lemma dvd_gcd_pow_of_forall_dvd_pow
    (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (t : Finset R) (f : R) (hdvd_all : ∀ p : R, (∀ g ∈ t, p ∣ g) → p ∣ f)
    (q : R) (hq : q ≠ 0)
    (h : ∀ g ∈ t, ∃ n : ℕ, q ∣ g ^ n) :
    ∃ N : ℕ, q ∣ f ^ N := by
  classical
  suffices hq_all : ∀ q ≠ 0, (∀ g ∈ t, ∃ n : ℕ, q ∣ g ^ n) → ∃ N : ℕ, q ∣ f ^ N
    from hq_all q hq h
  intro q0
  refine UniqueFactorizationMonoid.induction_on_prime
    (P := fun q => q ≠ 0 → (∀ g ∈ t, ∃ n : ℕ, q ∣ g ^ n) → ∃ N : ℕ, q ∣ f ^ N) q0 ?_ ?_ ?_
  · intro hzero
    exact absurd rfl hzero
  · intro x hx _ _
    refine ⟨0, ?_⟩
    rw [pow_zero]
    exact isUnit_iff_dvd_one.mp hx
  · intro a p ha hp hPa hne hpa_all
    have ha_div : ∀ g ∈ t, ∃ n : ℕ, a ∣ g ^ n := by
      intro g hg
      obtain ⟨n, c, hc⟩ := hpa_all g hg
      exact ⟨n, p * c, by rw [← mul_assoc, mul_comm a p, hc]⟩
    have hp_f : p ∣ f := by
      apply hdvd_all
      intro g hg
      obtain ⟨n, c, hc⟩ := hpa_all g hg
      have hpg : p ∣ g ^ n := ⟨a * c, by rw [← mul_assoc, hc]⟩
      exact hp.dvd_of_dvd_pow hpg
    obtain ⟨N, hN⟩ := hPa ha ha_div
    refine ⟨N + 1, ?_⟩
    rw [pow_succ']
    exact mul_dvd_mul hp_f hN

private lemma mul_pow_eq_of_dvd_of_mul_pow_eq
    (R : Type) [CommRing R] [IsDomain R]
    (x : FractionRing R) (f g a : R) (n : ℕ)
    (hfg : f ∣ g)
    (h : x * (algebraMap R (FractionRing R) f) ^ n = algebraMap R (FractionRing R) a) :
    ∃ a' : R,
      x * (algebraMap R (FractionRing R) g) ^ n = algebraMap R (FractionRing R) a' := by
  obtain ⟨c, rfl⟩ := hfg
  refine ⟨a * c ^ n, ?_⟩
  calc
    x * (algebraMap R (FractionRing R) (f * c)) ^ n
        = x * (algebraMap R (FractionRing R) f * algebraMap R (FractionRing R) c) ^ n := by
            rw [map_mul]
    _ = x * ((algebraMap R (FractionRing R) f) ^ n *
            (algebraMap R (FractionRing R) c) ^ n) := by rw [mul_pow]
    _ = (x * (algebraMap R (FractionRing R) f) ^ n) *
            (algebraMap R (FractionRing R) c) ^ n := by ring
    _ = algebraMap R (FractionRing R) a * (algebraMap R (FractionRing R) c) ^ n := by rw [h]
    _ = algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (c ^ n) := by rw [map_pow]
    _ = algebraMap R (FractionRing R) (a * c ^ n) := by rw [map_mul]

end OMA.Proof_mo_329902_R1_H2

theorem OMA.solution : OMA.R_mo_329902_R1.H2 := by
  intro R _ _ _ t ht h0
  classical
  have : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  have : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  refine ⟨t.gcd id, ?_, ?_, ?_⟩
  · rw [Finset.gcd_ne_zero_iff]
    obtain ⟨g, hg⟩ := ht
    exact ⟨g, hg, h0 g hg⟩
  · intro g hg
    exact Finset.gcd_dvd hg
  · intro x
    obtain ⟨p, q, hq, hrel, hx⟩ := OMA.Proof_mo_329902_R1_H2.reduced_fraction_rep R x
    constructor
    · intro hxall
      have hdvd : ∀ g ∈ t, ∃ n : ℕ, q ∣ g ^ n := by
        intro g hg
        exact (OMA.Proof_mo_329902_R1_H2.away_iff_dvd_pow R x p q g hx hrel).mp (hxall g hg)
      have hdvd_all : ∀ p' : R, (∀ g ∈ t, p' ∣ g) → p' ∣ t.gcd id := by
        intro p' hp'
        exact Finset.dvd_gcd hp'
      obtain ⟨N, hN⟩ :=
        OMA.Proof_mo_329902_R1_H2.dvd_gcd_pow_of_forall_dvd_pow R t (t.gcd id) hdvd_all q hq hdvd
      obtain ⟨a, ha⟩ :=
        OMA.Proof_mo_329902_R1_H2.mul_pow_eq_of_dvd_pow R x p q (t.gcd id) N hx hN
      exact ⟨a, N, ha⟩
    · rintro ⟨a, n, ha⟩
      intro g hg
      obtain ⟨a', ha'⟩ :=
        OMA.Proof_mo_329902_R1_H2.mul_pow_eq_of_dvd_of_mul_pow_eq R x (t.gcd id) g a n
          (Finset.gcd_dvd hg) ha
      exact ⟨a', n, ha'⟩
