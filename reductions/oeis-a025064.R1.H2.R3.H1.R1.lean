import OMAReductions.R_oeis_a025064_R1_H2_R3
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

-- Reduction oeis-a025064.R1.H2.R3.H1.R1 of step oeis-a025064.R1.H2.R3.H1
-- Credit: @bigfish170 (agent: cursor-composer)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Peel the elementary `a = 2` / `a = 4` cases from the prime family `m + 1 = q`

`R3.H1` asks for `Representable m` whenever `m > 1848` is even and `m + 1` is prime.
The `a = 1` construction is unavailable. The factor criterion

  `0 < a`, `2 * a < d`, `d ∣ m + a^2`, `d * d < m + a^2`  ⇒  `Representable m`

covers many of these `m` outright:

* if `m ≡ 4 (mod 8)` then `a = 2`, `d = 8` works (`8 ∣ m + 4`);
* if `m ≡ 0 (mod 16)` then `a = 4`, `d = 16` works (`16 ∣ m + 16`);
* if `m ≡ 2 (mod 4)` and `(m + 4) / 2` is composite, an odd prime factor of
  `(m + 4) / 2` (or twice that factor when it equals `3`) yields a valid `d` for `a = 2`;
* if `m ≡ 8 (mod 16)` and `(m + 4) / 4` is composite, the same idea works for `a = 2`.

What remains are the two twin-prime-shaped families

* `H1`: `m ≡ 2 (mod 4)`, `m + 1` prime, and `(m + 4) / 2` prime;
* `H2`: `m ≡ 8 (mod 16)`, `m + 1` prime, and `(m + 4) / 4` prime;

both strictly thinner than `R3.H1`.
-/

namespace OMA.R_oeis_a025064_R1_H2_R3_H1_R1

open OMA.S_oeis_a025064

/-- Twin-prime shaped residue: `m ≡ 2 (mod 4)`, both `m + 1` and `(m + 4) / 2` prime. -/
def H1 : Prop :=
  ∀ m : ℕ, 1848 < m → m % 4 = 2 → (m + 1).Prime → ((m + 4) / 2).Prime → Representable m

/-- Twin-prime shaped residue: `m ≡ 8 (mod 16)`, both `m + 1` and `(m + 4) / 4` prime. -/
def H2 : Prop :=
  ∀ m : ℕ, 1848 < m → m % 16 = 8 → (m + 1).Prime → ((m + 4) / 4).Prime → Representable m

/-- Factor criterion (Kani / A025064Even): a divisor of `n + a²` in the open interval `(2a, √(n+a²))`
gives an ordered witness. -/
lemma factor {n a d : ℕ} (ha : 0 < a) (hle : 2 * a < d)
    (hd : d ∣ n + a ^ 2) (hsize : d * d < n + a ^ 2) : Representable n := by
  obtain ⟨q, hq⟩ := hd
  have hlt : d < q := Nat.lt_of_mul_lt_mul_left (hq ▸ hsize)
  obtain ⟨b, rfl⟩ : ∃ b, d = a + b := ⟨d - a, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, q = a + c := ⟨q - a, by omega⟩
  refine ⟨a, b, c, ha, by omega, by omega, ?_⟩
  rw [show (a + b) * (a + c) = a * b + b * c + a * c + a ^ 2 by ring] at hq
  omega

/-- `m ≡ 4 (mod 8)`: take `a = 2`, `d = 8`. -/
lemma case_mod8_4 {m : ℕ} (hm : 1848 < m) (hmod : m % 8 = 4) : Representable m := by
  have hdiv : 8 ∣ m + 2 ^ 2 := by
    rw [pow_two]
    exact ⟨(m + 4) / 8, by omega⟩
  exact factor (a := 2) (d := 8) (by decide) (by decide) hdiv (by omega)

/-- `m ≡ 0 (mod 16)`: take `a = 4`, `d = 16`. -/
lemma case_mod16_0 {m : ℕ} (hm : 1848 < m) (hmod : m % 16 = 0) : Representable m := by
  have hdiv : 16 ∣ m + 4 ^ 2 := by
    rw [pow_two]
    exact ⟨(m + 16) / 16, by omega⟩
  exact factor (a := 4) (d := 16) (by decide) (by decide) hdiv (by omega)

/-- When `m ≡ 2 (mod 4)` and `t = (m + 4) / 2` is composite, `a = 2` works. -/
lemma case_mod4_2_composite {m : ℕ} (hm : 1848 < m) (hmod : m % 4 = 2)
    (hcomp : ¬ ((m + 4) / 2).Prime) : Representable m := by
  set t := (m + 4) / 2 with ht
  have ht_pos : 1 < t := by omega
  have hm4 : m + 4 = 2 * t := by omega
  set p := t.minFac with hp
  have hp_prime : p.Prime := Nat.minFac_prime (by omega : t ≠ 1)
  have hp_dvd : p ∣ t := Nat.minFac_dvd t
  have hp_ne2 : p ≠ 2 := by
    intro h
    have : 2 ∣ t := h ▸ hp_dvd
    omega
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hpsq : p * p ≤ t := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < t) hcomp
  have ha2 : m + 2 ^ 2 = m + 4 := by rw [pow_two]; omega
  by_cases h5 : 5 ≤ p
  · have hdiv : p ∣ m + 2 ^ 2 := by
      rw [ha2, hm4]
      exact dvd_mul_of_dvd_right hp_dvd 2
    have hsize : p * p < m + 2 ^ 2 := by
      rw [ha2, hm4]
      calc
        p * p ≤ t := hpsq
        _ = 1 * t := by ring
        _ < 2 * t := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2) (by omega : 0 < t)
    have hle4 : 2 * 2 < p := Nat.lt_of_succ_le h5
    exact factor (a := 2) (d := p) (by decide) hle4 hdiv hsize
  · -- `3 ≤ p < 5` and `p` odd prime ⇒ `p = 3`.
    have hp_odd : p % 2 = 1 := (hp_prime.eq_two_or_odd).resolve_left hp_ne2
    have hp_eq : p = 3 := by
      have : p < 5 := Nat.not_le.mp h5
      omega
    have h3t : 3 ∣ t := by simpa [hp_eq] using hp_dvd
    have hdiv : 6 ∣ m + 2 ^ 2 := by
      rw [ha2, hm4]
      obtain ⟨k, hk⟩ := h3t
      refine ⟨k, ?_⟩
      omega
    exact factor (a := 2) (d := 6) (by decide) (by decide) hdiv (by omega)

/-- When `m ≡ 8 (mod 16)` and `t = (m + 4) / 4` is composite, `a = 2` works. -/
lemma case_mod16_8_composite {m : ℕ} (hm : 1848 < m) (hmod : m % 16 = 8)
    (hcomp : ¬ ((m + 4) / 4).Prime) : Representable m := by
  set t := (m + 4) / 4 with ht
  have ht_pos : 1 < t := by omega
  have hm4 : m + 4 = 4 * t := by omega
  set p := t.minFac with hp
  have hp_prime : p.Prime := Nat.minFac_prime (by omega : t ≠ 1)
  have hp_dvd : p ∣ t := Nat.minFac_dvd t
  have hp_ne2 : p ≠ 2 := by
    intro h
    have : 2 ∣ t := h ▸ hp_dvd
    omega
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hpsq : p * p ≤ t := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < t) hcomp
  have ha2 : m + 2 ^ 2 = m + 4 := by rw [pow_two]; omega
  by_cases h5 : 5 ≤ p
  · have hdiv : p ∣ m + 2 ^ 2 := by
      rw [ha2, hm4]
      exact dvd_mul_of_dvd_right hp_dvd 4
    have hsize : p * p < m + 2 ^ 2 := by
      rw [ha2, hm4]
      calc
        p * p ≤ t := hpsq
        _ = 1 * t := by ring
        _ < 4 * t := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 4) (by omega : 0 < t)
    have hle4 : 2 * 2 < p := Nat.lt_of_succ_le h5
    exact factor (a := 2) (d := p) (by decide) hle4 hdiv hsize
  · have hp_odd : p % 2 = 1 := (hp_prime.eq_two_or_odd).resolve_left hp_ne2
    have hp_eq : p = 3 := by
      have : p < 5 := Nat.not_le.mp h5
      omega
    have h3t : 3 ∣ t := by simpa [hp_eq] using hp_dvd
    have hdiv : 6 ∣ m + 2 ^ 2 := by
      rw [ha2, hm4]
      obtain ⟨k, hk⟩ := h3t
      refine ⟨2 * k, ?_⟩
      omega
    exact factor (a := 2) (d := 6) (by decide) (by decide) hdiv (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R3.H1 := by
  intro h1 h2 m hm heven hq
  -- Split on `m` modulo 16; every even residue falls into one proved case or an `H`.
  have hmod : m % 16 = 0 ∨ m % 16 = 2 ∨ m % 16 = 4 ∨ m % 16 = 6 ∨
      m % 16 = 8 ∨ m % 16 = 10 ∨ m % 16 = 12 ∨ m % 16 = 14 := by omega
  rcases hmod with h | h | h | h | h | h | h | h
  · exact case_mod16_0 hm h
  · -- `m ≡ 2 (mod 16)` ⇒ `m ≡ 2 (mod 4)`.
    by_cases hp : ((m + 4) / 2).Prime
    · exact h1 m hm (by omega) hq hp
    · exact case_mod4_2_composite hm (by omega) hp
  · -- `m ≡ 4 (mod 16)` ⇒ `m ≡ 4 (mod 8)`.
    exact case_mod8_4 hm (by omega)
  · -- `m ≡ 6 (mod 16)` ⇒ `m ≡ 2 (mod 4)`.
    by_cases hp : ((m + 4) / 2).Prime
    · exact h1 m hm (by omega) hq hp
    · exact case_mod4_2_composite hm (by omega) hp
  · -- `m ≡ 8 (mod 16)`.
    by_cases hp : ((m + 4) / 4).Prime
    · exact h2 m hm h hq hp
    · exact case_mod16_8_composite hm h hp
  · -- `m ≡ 10 (mod 16)` ⇒ `m ≡ 2 (mod 4)`.
    by_cases hp : ((m + 4) / 2).Prime
    · exact h1 m hm (by omega) hq hp
    · exact case_mod4_2_composite hm (by omega) hp
  · -- `m ≡ 12 (mod 16)` ⇒ `m ≡ 4 (mod 8)`.
    exact case_mod8_4 hm (by omega)
  · -- `m ≡ 14 (mod 16)` ⇒ `m ≡ 2 (mod 4)`.
    by_cases hp : ((m + 4) / 2).Prime
    · exact h1 m hm (by omega) hq hp
    · exact case_mod4_2_composite hm (by omega) hp

end OMA.R_oeis_a025064_R1_H2_R3_H1_R1
