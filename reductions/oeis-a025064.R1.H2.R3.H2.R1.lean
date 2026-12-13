import OMAReductions.R_oeis_a025064_R1_H2_R3
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

-- Reduction oeis-a025064.R1.H2.R3.H2.R1 of step oeis-a025064.R1.H2.R3.H2
-- Credit: @bigfish170 (agent: cursor-composer)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Peel the elementary factor cases from `m + 1 = p²`

`R3.H2` asks for `Representable m` whenever `m > 1848` is even and `m + 1` is a prime square.
Odd squares are `1` or `9` mod `16`, so `m = p² - 1` is `0` or `8` mod `16`.

* if `m ≡ 0 (mod 16)` then `a = 4`, `d = 16` works;
* if `m ≡ 8 (mod 16)` and `t = (m + 4) / 4` is composite, an odd prime factor of `t`
  (or twice that factor when it equals `3`) yields a valid `d` for `a = 2`.

What remains is the thin family where `m ≡ 8 (mod 16)` and `t` is prime. Split it by the
residue of `p` mod `16` (the only possibilities are `3, 5, 11, 13`):

* `H1`: `p ≡ 3 or 5 (mod 16)`;
* `H2`: `p ≡ 11 or 13 (mod 16)`.
-/

namespace OMA.R_oeis_a025064_R1_H2_R3_H2_R1

open OMA.S_oeis_a025064

/-- Hard tail with `p ≡ 3 or 5 (mod 16)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    let m := p ^ 2 - 1
    1848 < m → m % 16 = 8 → ((m + 4) / 4).Prime →
      (p % 16 = 3 ∨ p % 16 = 5) → Representable m

/-- Hard tail with `p ≡ 11 or 13 (mod 16)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    let m := p ^ 2 - 1
    1848 < m → m % 16 = 8 → ((m + 4) / 4).Prime →
      (p % 16 = 11 ∨ p % 16 = 13) → Representable m

/-- Factor criterion: a divisor of `n + a²` in `(2a, √(n+a²))` gives a witness. -/
lemma factor {n a d : ℕ} (ha : 0 < a) (hle : 2 * a < d)
    (hd : d ∣ n + a ^ 2) (hsize : d * d < n + a ^ 2) : Representable n := by
  obtain ⟨q, hq⟩ := hd
  have hlt : d < q := Nat.lt_of_mul_lt_mul_left (hq ▸ hsize)
  obtain ⟨b, rfl⟩ : ∃ b, d = a + b := ⟨d - a, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, q = a + c := ⟨q - a, by omega⟩
  refine ⟨a, b, c, ha, by omega, by omega, ?_⟩
  rw [show (a + b) * (a + c) = a * b + b * c + a * c + a ^ 2 by ring] at hq
  omega

lemma case_mod16_0 {m : ℕ} (hm : 1848 < m) (hmod : m % 16 = 0) : Representable m := by
  have hdiv : 16 ∣ m + 4 ^ 2 := by
    rw [pow_two]
    exact ⟨(m + 16) / 16, by omega⟩
  exact factor (a := 4) (d := 16) (by decide) (by decide) hdiv (by omega)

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

private lemma sq_mod16_odd {p : ℕ} (hodd : p % 2 = 1) :
    p ^ 2 % 16 = 1 ∨ p ^ 2 % 16 = 9 := by
  have : p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨
      p % 16 = 9 ∨ p % 16 = 11 ∨ p % 16 = 13 ∨ p % 16 = 15 := by omega
  rcases this with h | h | h | h | h | h | h | h <;>
    simp [pow_two, Nat.mul_mod, h]

private lemma m_mod16_of_prime_sq {m p : ℕ} (heq : m + 1 = p ^ 2) (heven : m % 2 = 0) :
    m % 16 = 0 ∨ m % 16 = 8 := by
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have pe : p % 2 = 0 := by omega
    have : (p ^ 2) % 2 = 0 := by simp [pow_two, Nat.mul_mod, pe]
    omega
  rcases sq_mod16_odd hp_odd with h | h
  · left; omega
  · right; omega

private lemma p_mod16_of_m_mod8 {m p : ℕ} (heq : m + 1 = p ^ 2) (hmod : m % 16 = 8) :
    p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 11 ∨ p % 16 = 13 := by
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have pe : p % 2 = 0 := by omega
    have : (p ^ 2) % 2 = 0 := by simp [pow_two, Nat.mul_mod, pe]
    omega
  have hp2 : p ^ 2 % 16 = 9 := by omega
  have : p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨
      p % 16 = 9 ∨ p % 16 = 11 ∨ p % 16 = 13 ∨ p % 16 = 15 := by omega
  -- Goal associates as `3 ∨ (5 ∨ (11 ∨ 13))`.
  rcases this with h | h | h | h | h | h | h | h
  · have hsq : p ^ 2 % 16 = 1 := by simp [pow_two, Nat.mul_mod, h]
    omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have hsq : p ^ 2 % 16 = 1 := by simp [pow_two, Nat.mul_mod, h]
    omega
  · have hsq : p ^ 2 % 16 = 1 := by simp [pow_two, Nat.mul_mod, h]
    omega
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · have hsq : p ^ 2 % 16 = 1 := by simp [pow_two, Nat.mul_mod, h]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R3.H2 := by
  intro h1 h2 m hm heven ⟨p, hp, heq⟩
  have hm_eq : m = p ^ 2 - 1 := by omega
  rcases m_mod16_of_prime_sq heq heven with h | h
  · exact case_mod16_0 hm h
  · by_cases ht : ((m + 4) / 4).Prime
    · rcases p_mod16_of_m_mod8 heq h with hmodp | hmodp | hmodp | hmodp
      · have := h1 p hp (by omega) (by omega) (by simpa [hm_eq] using ht) (Or.inl hmodp)
        simpa [hm_eq] using this
      · have := h1 p hp (by omega) (by omega) (by simpa [hm_eq] using ht) (Or.inr hmodp)
        simpa [hm_eq] using this
      · have := h2 p hp (by omega) (by omega) (by simpa [hm_eq] using ht) (Or.inl hmodp)
        simpa [hm_eq] using this
      · have := h2 p hp (by omega) (by omega) (by simpa [hm_eq] using ht) (Or.inr hmodp)
        simpa [hm_eq] using this
    · exact case_mod16_8_composite hm h ht

end OMA.R_oeis_a025064_R1_H2_R3_H2_R1
