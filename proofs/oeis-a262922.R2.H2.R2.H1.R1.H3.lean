import OMAReductions.R_oeis_a262922_R2_H2_R2_H1_R1
import Mathlib

/-!
Step `oeis-a262922.R2.H2.R2.H1.R1.H3`: consecutive flats in an affine tail are impossible.

Shift the flat-run witness by one period; shape on the left neighbour is a reset
(or another flat, walked left). Consecutive flats force dividing residues at
distance 1. Few residues: pattern forces `{0,4}` at `T=8`, contradicting distance 1.
Many: leave-flat starts a reset segment with `d0=1`, `L=T-2`; coefficient equations
give `T*s=p*S`; `s≤2` dies by two trailing divisions, `s≥3` by exponential size.
-/

namespace FlatRun
open OMA.S_oeis_a262922 Finset

variable {R u T N : ℕ}

private def g (R u n : ℕ) := (sequence R u n).gcd (n + 2)

private lemma add_step {n : ℕ} (h : g R u n = 1) :
    sequence R u (n + 1) = sequence R u n + (n + 2) + R := by
  unfold g at h
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h]

private lemma divide_step {n : ℕ} (h : g R u n ≠ 1) :
    sequence R u (n + 1) * g R u n = sequence R u n := by
  unfold g at h
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_neg h]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

private lemma pos (hu : 0 < u) (n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    by_cases h : g R u n = 1
    · rw [add_step h]; omega
    · have h' := divide_step h
      by_contra! hzero
      rw [show sequence R u (n + 1) = 0 by omega, zero_mul] at h'
      omega

private lemma parity_hit (R u n : ℕ) (he : 2 ∣ n) :
    ∃ i < 3, g R u (n + i) ≠ 1 := by
  by_contra! hc
  have odd (x : ℕ) (hx : 2 ∣ x) (h : g R u x = 1) : ¬ 2 ∣ sequence R u x := by
    intro hy
    have hd : 2 ∣ g R u x := Nat.dvd_gcd hy (by omega)
    rw [h] at hd
    omega
  have h₀ : g R u n = 1 := hc 0 (by decide)
  have ho := odd n he h₀
  have ho' := odd (n + 2) (by omega) (hc 2 (by decide))
  have ha := add_step h₀
  have hb : sequence R u (n + 2) = sequence R u (n + 1) + (n + 3) + R :=
    add_step (hc 1 (by decide))
  omega

private lemma four_hit (R u n : ℕ) : ∃ i < 4, g R u (n + i) ≠ 1 := by
  by_cases h : 2 ∣ n
  · obtain ⟨i, hi, hi'⟩ := parity_hit R u n h
    exact ⟨i, by omega, hi'⟩
  · obtain ⟨i, hi, hi'⟩ := parity_hit R u (n + 1) (by omega)
    exact ⟨1 + i, by omega, by rwa [← Nat.add_assoc]⟩

private lemma same_residue {x i j : ℕ} (hi : i < T) (hj : j < T)
    (h : (x + i) % T = (x + j) % T) : i = j :=
  (Nat.ModEq.add_left_cancel' x (show x + i ≡ x + j [MOD T] from h)).eq_of_lt_of_lt hi hj

private lemma pattern {x : ℕ} (ht : 7 ≤ T) (hn : N ≤ x)
    (hw : ∃ w ≥ N, w % T = x % T ∧ g R u w ≠ 1)
    (few : ∀ n m l : ℕ, N ≤ n → N ≤ m → N ≤ l →
      n % T ≠ m % T → n % T ≠ l % T → m % T ≠ l % T →
      g R u n = 1 ∨ g R u m = 1 ∨ g R u l = 1) :
    T = 8 ∧ ∀ z ≥ N, g R u z ≠ 1 → z % T = x % T ∨ z % T = (x + 4) % T := by
  obtain ⟨w, hnw, hw, hgw⟩ := hw
  obtain ⟨i, hi, hgi⟩ := four_hit R u (x + 1)
  have hwi : w % T ≠ (x + 1 + i) % T := by
    rw [hw, Nat.add_assoc]
    intro h
    have := same_residue (x := x) (i := 0) (j := 1 + i) (by omega) (by omega) h
    omega
  have two (z : ℕ) (hz : N ≤ z) (hg : g R u z ≠ 1) :
      z % T = x % T ∨ z % T = (x + 1 + i) % T := by
    by_contra! he
    have h := few w (x + 1 + i) z hnw (by omega) hz hwi (by rw [hw]; exact Ne.symm he.1)
      (Ne.symm he.2)
    exact h.elim hgw fun h => h.elim hgi hg
  have upper : T ≤ 8 := by
    by_contra! ht'
    obtain ⟨j, hj, hgj⟩ := four_hit R u (x + 5)
    rcases two (x + 5 + j) (by omega) hgj with a | b
    · rw [Nat.add_assoc] at a
      have := same_residue (x := x) (i := 5 + j) (j := 0) (by omega) (by omega) a
      omega
    · rw [Nat.add_assoc, Nat.add_assoc x 1] at b
      have := same_residue (x := x) (i := 5 + j) (j := 1 + i) (by omega) (by omega) b
      omega
  have h8 : T = 8 := by
    by_contra ht'
    have h7 : T = 7 := by omega
    subst T
    have cover (v : ℕ) (hvn : N ≤ v) :
        ∃ j < 3, (v + j) % 7 = x % 7 ∨ (v + j) % 7 = (x + 1 + i) % 7 := by
      by_cases hv : 2 ∣ v
      · obtain ⟨j, hj, hgj⟩ := parity_hit R u v hv
        exact ⟨j, hj, two _ (by omega) hgj⟩
      · obtain ⟨j, hj, hgj⟩ := parity_hit R u (v + 7) (by omega)
        have hh := two _ (by omega) hgj
        exact ⟨j, hj, by omega⟩
    obtain ⟨j, hj, hj'⟩ := cover (x + 1) (by omega)
    obtain ⟨k, hk, hk'⟩ := cover (x + 4) (by omega)
    omega
  subst T
  obtain ⟨j, hj, hgj⟩ := four_hit R u (x + 4)
  have h := two _ (by omega) hgj
  have he : i = 3 := by omega
  subst i
  exact ⟨rfl, two⟩

private lemma affine (tail : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) (hn : N ≤ n) (k : ℕ) :
    sequence R u (n + k * T) =
      sequence R u n + k * (sequence R u (n + T) - sequence R u n) :=
  A262922.affine_of_second_differences tail hn k

private lemma flat_const (tail : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) {x : ℕ} (hx : N ≤ x)
    (hflat : sequence R u (x + T) = sequence R u x) (k : ℕ) :
    sequence R u (x + k * T) = sequence R u x := by
  have h := affine (tail := tail) hx k
  rw [h, hflat, Nat.sub_self, Nat.mul_zero, Nat.add_zero]

private lemma consecutive_flat_not_add {m : ℕ} (hT : 0 < T) (_hm : N ≤ m)
    (hf0 : sequence R u (m + T) = sequence R u m)
    (hf1 : sequence R u (m + 1 + T) = sequence R u (m + 1))
    (ha0 : g R u m = 1) (ha1 : g R u (m + T) = 1) : False := by
  have h0 := add_step ha0
  have h1 := add_step ha1
  rw [show m + T + 1 = m + 1 + T by omega] at h1
  rw [hf1, hf0, h0] at h1
  omega

private lemma consecutive_flat_div {m : ℕ} (hu : 0 < u) (hT : 0 < T) (hm : N ≤ m)
    (hm' : N ≤ m + 1)
    (tail : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T))
    (hf0 : sequence R u (m + T) = sequence R u m)
    (hf1 : sequence R u (m + 1 + T) = sequence R u (m + 1)) :
    g R u m ≠ 1 ∧ 2 ≤ Nat.gcd (m + 2) T := by
  have lane (k : ℕ) : sequence R u (m + k * T) = sequence R u m := by
    simpa [hf0, Nat.sub_self, Nat.mul_zero, Nat.add_zero] using affine (tail := tail) hm k
  have flat1 (k : ℕ) : sequence R u (m + 1 + k * T) = sequence R u (m + 1) :=
    flat_const (tail := tail) (x := m + 1) hm' hf1 k
  have hstep (k : ℕ) :
      sequence R u (m + 1) + k * 0 =
        if (sequence R u m + k * 0).gcd (m + 2 + k * T) = 1
        then sequence R u m + k * 0 + (m + 2 + k * T) + R
        else (sequence R u m + k * 0) / (sequence R u m + k * 0).gcd (m + 2 + k * T) := by
    have hrec := OMA.S_oeis_a262922.sequence.eq_2 R u (m + k * T)
    rw [lane k] at hrec
    simp only [Nat.succ_eq_add_one] at hrec
    have hidx1 : m + k * T + 1 = m + 1 + k * T := by omega
    have hidx2 : m + k * T + 2 = m + 2 + k * T := by omega
    rw [hidx1, hidx2, flat1 k] at hrec
    simpa [Nat.mul_zero, Nat.add_zero] using hrec
  rcases A262922.affine_lane_gcd_or_reset
      (a := sequence R u m) (b := 0) (c := sequence R u (m + 1)) (d := 0)
      (n := m + 2) (T := T) (R := R) (pos hu (m + 1)) (by omega) hstep with
    ⟨gg, hg⟩ | ⟨hb, -, _⟩
  · have hg0 : (sequence R u m).gcd (m + 2) = gg := by
      simpa [Nat.zero_mul, Nat.add_zero] using hg 0
    have hg1eq : (sequence R u m).gcd (m + 2 + T) = gg := by
      simpa [Nat.one_mul, Nat.add_zero, Nat.zero_mul] using hg 1
    have hne : gg ≠ 1 := by
      intro hgg
      have hgm : g R u m = 1 := by unfold g; rwa [hg0]
      have hgmT : g R u (m + T) = 1 := by
        unfold g
        have hl := lane 1; simp only [Nat.one_mul] at hl
        rw [hl, show m + T + 2 = m + 2 + T by omega, hg1eq, hgg]
      exact consecutive_flat_not_add hT hm hf0 hf1 hgm hgmT
    have hgt : gg ∣ T := by
      have h0 : gg ∣ m + 2 := by rw [← hg0]; exact Nat.gcd_dvd_right _ _
      have h1 : gg ∣ m + 2 + T := by rw [← hg1eq]; exact Nat.gcd_dvd_right _ _
      have hsub := Nat.dvd_sub h1 h0
      rwa [Nat.add_sub_cancel_left] at hsub
    refine ⟨?_, ?_⟩
    · intro hgm
      have : gg = 1 := by unfold g at hgm; rwa [hg0] at hgm
      exact hne this
    · have hpos : 0 < gg := by
        rw [← hg0]; exact Nat.gcd_pos_of_pos_right _ (by omega)
      have hge : 2 ≤ gg := by omega
      have hdvd : gg ∣ Nat.gcd (m + 2) T := Nat.dvd_gcd
        (by rw [← hg0]; exact Nat.gcd_dvd_right _ _) hgt
      exact hge.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hT) hdvd)
  · exact absurd hb (by decide : ¬(0 : ℕ) < 0)

private lemma shape_dichotomy {x : ℕ}
    (hu : 0 < u) (hT : 0 < T) (hx1 : 0 < x) (hxN : N ≤ x - 1) (hxN' : N ≤ x)
    (htail : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T))
    (hflat : sequence R u (x + T) = sequence R u x) :
    (sequence R u (x - 1) < sequence R u (x - 1 + T) ∧
        T * sequence R u (x - 1) =
          (sequence R u (x - 1 + T) - sequence R u (x - 1)) * (x + 1)) ∨
      sequence R u (x - 1 + T) = sequence R u (x - 1) := by
  have hpos : 0 < sequence R u x := pos hu x
  have lane : ∀ k : ℕ, sequence R u (x - 1 + k * T) =
      sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1)) :=
    fun k => A262922.affine_of_second_differences htail hxN k
  have flat_lane : ∀ k : ℕ, sequence R u (x + k * T) = sequence R u x := by
    intro k
    have h := A262922.affine_of_second_differences htail hxN' k
    rw [h, hflat, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hstep : ∀ k : ℕ, sequence R u x + k * 0 =
      if (sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd
            (x + 1 + k * T) = 1
      then (sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1))) +
          (x + 1 + k * T) + R
      else (sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1))) /
          (sequence R u (x - 1) + k * (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd
            (x + 1 + k * T) := by
    intro k
    have hrec := OMA.S_oeis_a262922.sequence.eq_2 R u (x - 1 + k * T)
    rw [lane k] at hrec
    simp only [Nat.succ_eq_add_one] at hrec
    have hidx1 : x - 1 + k * T + 1 = x + k * T := by omega
    have hidx2 : x - 1 + k * T + 2 = x + 1 + k * T := by omega
    rw [hidx1, hidx2] at hrec
    rw [flat_lane k] at hrec
    rw [hrec, Nat.mul_zero, Nat.add_zero]
  rcases A262922.affine_lane_gcd_or_reset (a := sequence R u (x - 1))
      (b := sequence R u (x - 1 + T) - sequence R u (x - 1)) (c := sequence R u x)
      (d := 0) (n := x + 1) (T := T) (R := R) hpos (by omega) hstep with
    ⟨gd, hg⟩ | ⟨hb, -, heq⟩
  · have hg0 : (sequence R u (x - 1)).gcd (x + 1) = gd := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hg 0
    have hg1' : (sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd (x + 1 + T) = gd := by
      simpa only [Nat.one_mul] using hg 1
    have hst0 : sequence R u x = if (sequence R u (x - 1)).gcd (x + 1) = 1
        then sequence R u (x - 1) + (x + 1) + R
        else sequence R u (x - 1) / (sequence R u (x - 1)).gcd (x + 1) := by
      have h := hstep 0
      simpa only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero] using h
    have hst1 : sequence R u x = if (sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd (x + 1 + T) = 1
        then (sequence R u (x - 1) + (sequence R u (x - 1 + T) - sequence R u (x - 1))) +
            (x + 1 + T) + R
        else (sequence R u (x - 1) + (sequence R u (x - 1 + T) - sequence R u (x - 1))) /
            (sequence R u (x - 1) + (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd
              (x + 1 + T) := by
      have h := hstep 1
      simpa only [Nat.one_mul, Nat.add_zero, Nat.mul_zero] using h
    by_cases hg1 : gd = 1
    · exfalso
      have hc0 : (sequence R u (x - 1)).gcd (x + 1) = 1 := by rw [hg0]; exact hg1
      have hc1 : (sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd (x + 1 + T) = 1 := by
        rw [hg1']; exact hg1
      rw [if_pos hc0] at hst0
      rw [if_pos hc1] at hst1
      omega
    · right
      have hc0 : (sequence R u (x - 1)).gcd (x + 1) ≠ 1 := by rw [hg0]; exact hg1
      have hc1 : (sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1))).gcd (x + 1 + T) ≠ 1 := by
        rw [hg1']; exact hg1
      rw [if_neg hc0, hg0] at hst0
      rw [if_neg hc1, hg1'] at hst1
      have hdvd : gd ∣ sequence R u (x - 1) := by
        rw [← hg0]; exact Nat.gcd_dvd_left _ _
      have hdvd2 : gd ∣ sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1)) := by
        rw [← hg1']; exact Nat.gcd_dvd_left _ _
      have ha : sequence R u x * gd = sequence R u (x - 1) := by
        rw [hst0]; exact Nat.div_mul_cancel hdvd
      have hb2 : sequence R u x * gd = sequence R u (x - 1) +
          (sequence R u (x - 1 + T) - sequence R u (x - 1)) := by
        rw [hst1]; exact Nat.div_mul_cancel hdvd2
      have hB : sequence R u (x - 1 + T) - sequence R u (x - 1) = 0 := by omega
      have hl := lane 1
      simp only [Nat.one_mul] at hl
      rw [hl, hB, Nat.add_zero]
  · exact Or.inl ⟨by omega, heq⟩

private lemma reset_dividing {x : ℕ} (hx : N ≤ x)
    (hreset : sequence R u x < sequence R u (x + T))
    (hflat : sequence R u (x + 1 + T) = sequence R u (x + 1)) :
    ∃ w ≥ N, w % T = x % T ∧ g R u w ≠ 1 := by
  by_cases hxg : g R u x = 1
  · refine ⟨x + T, by omega, by simp, ?_⟩
    intro h
    have he := add_step hxg
    have he' := add_step h
    rw [show x + 1 + T = x + T + 1 by omega] at hflat
    omega
  · exact ⟨x, hx, rfl, hxg⟩

/-- Consecutive dividing residues at `x` and `x+1` contradict `few`. -/
private lemma consecutive_div_contra {x : ℕ} (ht : 7 ≤ T) (hx : N ≤ x) (hx' : N ≤ x + 1)
    (hgx : g R u x ≠ 1) (hgx1 : g R u (x + 1) ≠ 1)
    (few : ∀ n m l : ℕ, N ≤ n → N ≤ m → N ≤ l →
      n % T ≠ m % T → n % T ≠ l % T → m % T ≠ l % T →
      g R u n = 1 ∨ g R u m = 1 ∨ g R u l = 1) : False := by
  have hw : ∃ w ≥ N, w % T = x % T ∧ g R u w ≠ 1 := ⟨x, hx, rfl, hgx⟩
  obtain ⟨h8, htwo⟩ := pattern ht hx hw few
  subst T
  have hpat := htwo (x + 1) hx' hgx1
  have hne0 : (x + 1) % 8 ≠ x % 8 := by omega
  have hne4 : (x + 1) % 8 ≠ (x + 4) % 8 := by omega
  exact hpat.elim hne0 hne4


private lemma leave_flat {x : ℕ} (hu : 0 < u) (hx : N ≤ x) (hx' : N ≤ x + 1)
    (tail : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T))
    (hflat : sequence R u (x + T) = sequence R u x)
    (hnext : sequence R u (x + 1 + T) ≠ sequence R u (x + 1)) :
    g R u x = 1 ∧ sequence R u (x + 1 + T) - sequence R u (x + 1) = T := by
  let a := sequence R u
  let s (n : ℕ) := a (n + T) - a n
  have aff (n : ℕ) (hn : N ≤ n) (k : ℕ) : a (n + k * T) = a n + k * s n :=
    A262922.affine_of_second_differences (tail) hn k
  have hmono : a (x + 1) ≤ a (x + 1 + T) := by
    have h := aff (x + 1) hx' 1
    simp only [Nat.one_mul] at h
    omega
  have hs0 : s x = 0 := by
    dsimp [s, a]; rw [hflat, Nat.sub_self]
  have recEq (k : ℕ) :
      a (x + 1) + k * s (x + 1) =
        if (a x + k * s x).gcd (x + 2 + k * T) = 1
        then a x + k * s x + (x + 2 + k * T) + R
        else (a x + k * s x) / (a x + k * s x).gcd (x + 2 + k * T) := by
    rw [← aff (x + 1) hx', ← aff x hx,
      show x + 1 + k * T = x + k * T + 1 by omega,
      show x + 2 + k * T = x + k * T + 2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R u _
  rcases A262922.affine_lane_gcd_or_reset (T := T) (c := a (x + 1)) (pos hu (x + 1))
      (by omega) recEq with ⟨d, hd⟩ | ⟨hs, -, _⟩
  · have hg0 : (a x).gcd (x + 2) = d := by
      have := hd 0
      simpa [hs0, Nat.zero_mul, Nat.add_zero] using this
    by_cases hd1 : d = 1
    · have hst0 : a (x + 1) = a x + (x + 2) + R := by
        have h := recEq 0
        change a (x + 1) + 0 * s (x + 1) =
          if (a x + 0 * s x).gcd (x + 2 + 0 * T) = 1
          then a x + 0 * s x + (x + 2 + 0 * T) + R
          else (a x + 0 * s x) / (a x + 0 * s x).gcd (x + 2 + 0 * T) at h
        simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h
        have hcond : (a x).gcd (x + 2) = 1 := by rw [hg0, hd1]
        simp only [hcond, ↓reduceIte] at h
        exact h
      have hc1 : (a x).gcd (x + 2 + T) = 1 := by
        have := hd 1
        simpa [hs0, Nat.one_mul, Nat.zero_mul, Nat.add_zero, hd1] using this
      have hst1 : a (x + 1) + s (x + 1) = a x + (x + 2 + T) + R := by
        have h := recEq 1
        change a (x + 1) + 1 * s (x + 1) =
          if (a x + 1 * s x).gcd (x + 2 + 1 * T) = 1
          then a x + 1 * s x + (x + 2 + 1 * T) + R
          else (a x + 1 * s x) / (a x + 1 * s x).gcd (x + 2 + 1 * T) at h
        simp only [Nat.one_mul, hs0, Nat.mul_zero, Nat.add_zero, Nat.zero_mul] at h
        simp only [hc1, ↓reduceIte] at h
        exact h
      have hsT : s (x + 1) = T := by omega
      exact ⟨by change g R u x = 1; unfold g; rw [hg0, hd1], hsT⟩
    · exfalso
      have hg1eq : (a x).gcd (x + 2 + T) = d := by
        have := hd 1
        simpa [hs0, Nat.one_mul, Nat.zero_mul, Nat.add_zero] using this
      have h0 : a (x + 1) = a x / d := by
        have h := recEq 0
        change a (x + 1) + 0 * s (x + 1) =
          if (a x + 0 * s x).gcd (x + 2 + 0 * T) = 1
          then a x + 0 * s x + (x + 2 + 0 * T) + R
          else (a x + 0 * s x) / (a x + 0 * s x).gcd (x + 2 + 0 * T) at h
        simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h
        have hcond : ¬ (a x).gcd (x + 2) = 1 := by rw [hg0]; exact hd1
        simp only [hcond, ↓reduceIte] at h
        -- h : a(x+1) = a x / (a x).gcd (x+2)
        rwa [hg0] at h
      have h1 : a (x + 1) + s (x + 1) = a x / d := by
        have h := recEq 1
        change a (x + 1) + 1 * s (x + 1) =
          if (a x + 1 * s x).gcd (x + 2 + 1 * T) = 1
          then a x + 1 * s x + (x + 2 + 1 * T) + R
          else (a x + 1 * s x) / (a x + 1 * s x).gcd (x + 2 + 1 * T) at h
        simp only [Nat.one_mul, hs0, Nat.mul_zero, Nat.add_zero, Nat.zero_mul] at h
        have hcond : ¬ (a x).gcd (x + 2 + T) = 1 := by rw [hg1eq]; exact hd1
        simp only [hcond, ↓reduceIte] at h
        rwa [hg1eq] at h
      have hs0' : s (x + 1) = 0 := by omega
      have heq : a (x + 1 + T) = a (x + 1) :=
        le_antisymm (Nat.sub_eq_zero_iff_le.mp (by exact hs0')) hmono
      exact hnext heq
  · exact (Nat.ne_of_gt hs (by simp [s, hs0])).elim

private lemma leave_spacing {R u T N x j : ℕ}
    (hR : 3 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (hx : N ≤ x) (hj : 1 ≤ j) (hjt : j + 1 ≤ T)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T))
    (hxreset : 0 < sequence R u (x + T) - sequence R u x ∧
      sequence R u (x + 1 + T) - sequence R u (x + 1) = 0)
    (hyreset : 0 < sequence R u (x + T + T) - sequence R u (x + T) ∧
      sequence R u (x + T + 1 + T) - sequence R u (x + T + 1) = 0)
    (hbetween : ∀ z, x < z → z < x + T →
      ¬ (0 < sequence R u (z + T) - sequence R u z ∧
          sequence R u (z + 1 + T) - sequence R u (z + 1) = 0))
    (hflat_leave : sequence R u (x + 1 + j + T) = sequence R u (x + 1 + j)) :
    R + 2 ≤ T - (j + 1) := by
  obtain ⟨_, S, _, hS, _, hfixed0, hreset0⟩ :=
    A262922.quasiperiodic_reset_segment (R := R) (u := u) (T := T) (N := N)
      (x := x) (y := x + T) hu hx (by omega) hqp hxreset hyreset hbetween
  set L := T - (j + 1)
  have hLfull : (x + T) - (x + 1) = T - 1 := by omega
  have hsum : j + L = T - 1 := by dsimp [L]; omega
  have hbound :=
    (A262922.sequence_reset_spacing
      (R := R) (u := u) (q := x + 1 + j) (T := T) (L := L)
      (c := sequence R u (x + 1 + j)) (S := S) (D := T)
      hR hT (pos hu (x + 1 + j)) hS hT
      (fun i => (sequence R u (x + 1 + j + i)).gcd (x + 1 + j + i + 2))
      (fun k => by
        have h := A262922.affine_of_second_differences hqp (by omega : N ≤ x + 1 + j) k
        rw [h, hflat_leave, Nat.sub_self, Nat.mul_zero, Nat.add_zero])
      (fun i hi k => by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hfixed0 (j + i) (by omega) k)
      (fun k => by
        have h := hreset0 k
        simp only [hLfull] at h
        -- h: T * seq(x+1+k*T+(T-1)) = S * (...)
        -- goal: T * seq(x+1+j+k*T+L) = S * (...)
        -- and j+L = T-1
        have h1 : x + 1 + j + k * T + L = x + 1 + k * T + (T - 1) := by
          dsimp [L]; omega
        have h2 : x + 1 + j + k * T + L + 2 = x + 1 + k * T + (T - 1) + 2 := by
          dsimp [L]; omega
        refine Eq.trans ?g1 (Eq.trans h ?g2)
        · -- LHS equal
          exact congrArg (fun n => T * sequence R u n) h1
        · -- RHS equal (symm)
          exact (congrArg (fun n => S * (n + 2)) h1).symm
        )).1
  exact Nat.le_of_succ_le_succ hbound



/-- `gcd(T+1, T) = 1`. -/
private lemma gcd_T_succ (T : ℕ) : Nat.gcd (T + 1) T = 1 := by
  have h := Nat.gcd_add_mul_right_left 1 T 1
  -- gcd(1 + T*1, T) = gcd(1, T) = 1
  simpa [Nat.mul_one, Nat.gcd_comm, Nat.add_comm] using h.trans (Nat.gcd_one_left T)

/-- A full period of indices each sharing a factor with T is impossible. -/
private lemma full_period_gcd {T : ℕ} (hT : 1 ≤ T)
    (h : ∀ i < T, 2 ≤ Nat.gcd (i + 2) T) : False := by
  have h1 := h (T - 1) (by omega)
  have heq : Nat.gcd ((T - 1) + 2) T = 1 := by
    rw [show (T - 1) + 2 = T + 1 by omega, gcd_T_succ]
  omega

/-- Flats on a full period of residues force every residue to share a factor with T. -/
private lemma flats_full_period_false {R u T N m : ℕ}
    (hu : 0 < u) (hT : 0 < T) (hm : N ≤ m)
    (tail : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T))
    (hflats : ∀ i < T, sequence R u (m + i + T) = sequence R u (m + i)) : False := by
  have hgcd : ∀ i < T, 2 ≤ Nat.gcd (m + i + 2) T := by
    intro i hi
    have hiN : N ≤ m + i := by omega
    have hnext : sequence R u (m + i + 1 + T) = sequence R u (m + i + 1) := by
      by_cases hlt : i + 1 < T
      · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hflats (i + 1) hlt
      · have hiT : i = T - 1 := by omega
        subst i
        -- flat at m+(T-1) and at m+T ≡ m
        have hm0 := hflats 0 (by omega)
        have hwrap : sequence R u (m + T + T) = sequence R u (m + T) := by
          have h2 := flat_const (tail := tail) (x := m) hm hm0 2
          have h1 := flat_const (tail := tail) (x := m) hm hm0 1
          simp only [Nat.one_mul] at h1
          convert h2.trans h1.symm using 2 <;> omega
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
          show m + (T - 1) + 1 = m + T by omega] using hwrap
    exact (consecutive_flat_div hu hT hiN (by omega) tail (hflats i hi) hnext).2
  -- pick i with (m+2+i) ≡ 1 (mod T) ⇒ gcd = 1, contradiction
  haveI : NeZero T := ⟨Nat.pos_iff_ne_zero.mp hT⟩
  let z : ZMod T := (1 : ZMod T) - (↑(m + 2) : ZMod T)
  have hi : z.val < T := ZMod.val_lt z
  have hieq : (m + 2 + z.val) % T = 1 % T := by
    apply (ZMod.natCast_eq_natCast_iff (m + 2 + z.val) 1 T).mp
    calc ((m + 2 + z.val : ℕ) : ZMod T)
        = ↑(m + 2) + ↑(z.val) := by push_cast; ring
      _ = ↑(m + 2) + z := by rw [ZMod.natCast_zmod_val]
      _ = ↑(m + 2) + (1 - ↑(m + 2)) := rfl
      _ = (1 : ZMod T) := by ring
      _ = ↑(1 : ℕ) := by norm_cast
  have hT2 : 2 ≤ T := by
    have hge0 := hgcd 0 (by omega)
    exact hge0.trans (Nat.gcd_le_right (m + 2) hT)
  have hieq1 : (m + 2 + z.val) % T = 1 := by
    have : 1 < T := by omega
    rwa [Nat.mod_eq_of_lt this] at hieq
  have hge := hgcd z.val (by omega)
  have hmod : Nat.gcd (m + z.val + 2) T = Nat.gcd 1 T := by
    have h1 : Nat.gcd (m + z.val + 2) T = Nat.gcd ((m + z.val + 2) % T) T := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    have : (m + z.val + 2) % T = 1 := by
      convert hieq1 using 2; omega
    rwa [this] at h1
  have : Nat.gcd 1 T = 1 := Nat.gcd_one_left T
  omega

private lemma two_pow_gt_T {T : ℕ} (h : 8 ≤ T) : T < 2 ^ (T - 4) := by
  have aux : ∀ k ≥ 4, k + 4 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      calc k + 1 + 4 = (k + 4) + 1 := by ring
        _ < 2 ^ k + 1 := by omega
        _ ≤ 2 ^ k + 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hmain : T - 4 + 4 < 2 ^ (T - 4) := aux (T - 4) (by omega)
  omega

private lemma two_pow_gt_T_sub5 {T : ℕ} (h : 9 ≤ T) : T < 2 ^ (T - 5) := by
  induction T, h using Nat.le_induction with
  | base => norm_num
  | succ T hT ih =>
    rw [show T + 1 - 5 = T - 5 + 1 by omega, pow_succ]
    omega

private lemma two_trailing {n p q d e s : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hprev : d ∣ n - 2) (hlast : e ∣ n - 1)
    (hp : p = q * d * e) (hs : 0 < s) (hs' : s ≤ 2)
    (hval : p ∣ s * n) : False := by
  have hd' : d ∣ s * n := (show d ∣ p by
    rw [hp]; exact dvd_mul_of_dvd_left (dvd_mul_left d q) e).trans hval
  have he' : e ∣ s * n := (show e ∣ p by rw [hp]; exact dvd_mul_left e _).trans hval
  have hes : e ∣ s := by
    have h := Nat.dvd_sub he' (dvd_mul_of_dvd_left hlast s)
    rwa [Nat.mul_comm (n - 1), ← Nat.mul_sub, show n - (n - 1) = 1 by omega, Nat.mul_one] at h
  have hse : s = 2 ∧ e = 2 := by have := Nat.le_of_dvd hs hes; omega
  obtain ⟨rfl, rfl⟩ := hse
  have h4 : d ∣ 4 := by
    have h := Nat.dvd_sub hd' (dvd_mul_of_dvd_left hprev 2)
    rwa [Nat.mul_comm (n - 2), ← Nat.mul_sub, show n - (n - 2) = 2 by omega] at h
  have hcases : d = 2 ∨ d = 4 := by
    have := Nat.le_of_dvd (by decide : 0 < 4) h4
    have hne : d ≠ 3 := by rintro rfl; exact (by decide : ¬(3:ℕ)∣4) h4
    omega
  have : 2 ∣ n - 2 := by
    rcases hcases with rfl | rfl; exacts [hprev, (by decide : 2∣4).trans hprev]
  omega

/-- Trailing two divides kill s = 4 (AAAA word). -/
private lemma four_trailing {n p q d e s : ℕ}
    (hn : 2 ≤ n) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hprev : d ∣ n - 2) (hlast : e ∣ n - 1)
    (hp : p = q * d * e) (hs : s = 4)
    (hval : p ∣ s * n) : False := by
  have hd' : d ∣ s * n := (show d ∣ p by
    rw [hp]; exact dvd_mul_of_dvd_left (dvd_mul_left d q) e).trans hval
  have he' : e ∣ s * n := (show e ∣ p by rw [hp]; exact dvd_mul_left e _).trans hval
  have hes : e ∣ s := by
    have h := Nat.dvd_sub he' (dvd_mul_of_dvd_left hlast s)
    rwa [Nat.mul_comm (n - 1), ← Nat.mul_sub, show n - (n - 1) = 1 by omega, Nat.mul_one] at h
  have he4 : e = 2 ∨ e = 4 := by
    have hle : e ≤ s := Nat.le_of_dvd (by omega : 0 < s) hes
    have hne3 : e ≠ 3 := by
      intro h; subst e; rw [hs] at hes; exact (by decide : ¬(3:ℕ)∣4) hes
    omega
  have h8 : d ∣ 8 := by
    have h4n : d ∣ 4 * n := by simpa [hs] using hd'
    have h4nm2 : d ∣ 4 * (n - 2) := dvd_mul_of_dvd_right hprev 4
    have h := Nat.dvd_sub h4n h4nm2
    rwa [← Nat.mul_sub, show n - (n - 2) = 2 by omega, show (4:ℕ) * 2 = 8 by norm_num] at h
  have hd8 : d = 2 ∨ d = 4 ∨ d = 8 := by
    have hle : d ≤ 8 := Nat.le_of_dvd (by decide) h8
    have h1 : d ≠ 1 := by omega
    have h3 : d ≠ 3 := by intro h; subst d; exact (by decide : ¬(3:ℕ)∣8) h8
    have h5 : d ≠ 5 := by intro h; subst d; exact (by decide : ¬(5:ℕ)∣8) h8
    have h6 : d ≠ 6 := by intro h; subst d; exact (by decide : ¬(6:ℕ)∣8) h8
    have h7 : d ≠ 7 := by intro h; subst d; exact (by decide : ¬(7:ℕ)∣8) h8
    omega
  rcases he4 with rfl | rfl
  · have nodd : n % 2 = 1 := by
      have : (n - 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hlast
      omega
    rcases hd8 with rfl | rfl | rfl
    · have : (n - 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hprev; omega
    · have : (n - 2) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp hprev; omega
    · have : (n - 2) % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp hprev; omega
  · have hn1 : n % 4 = 1 := by
      have : (n - 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp hlast
      omega
    rcases hd8 with rfl | rfl | rfl
    · have : (n - 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hprev; omega
    · have : (n - 2) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp hprev; omega
    · have : (n - 2) % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp hprev; omega

private lemma aa_power_false {T L S n : ℕ} {d : ℕ → ℕ}
    (hT8 : 8 ≤ T) (hS : 1 ≤ S) (hL : L = T - 2) (hLpos : 4 ≤ L)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1)
    (hrest : ∀ k, 2 ≤ k → k < L → 2 ≤ d k)
    (heq : T * 2 = (∏ j ∈ range L, d j) * S)
    (hdvd : (∏ j ∈ range L, d j) ∣ 2 * n)
    (hn : 2 ≤ n)
    (htd : d (L - 2) ∣ n - 2)
    (hte : d (L - 1) ∣ n - 1) :
    False := by
  by_cases hS2 : 2 ≤ S
  · have hp : 2 ^ (L - 2) ≤ ∏ j ∈ range L, d j := by
      have aux : ∀ m, 2 ≤ m → m ≤ L → 2 ^ (m - 2) ≤ ∏ j ∈ range m, d j := by
        intro m hm2 hmL
        induction m, hm2 using Nat.le_induction with
        | base =>
          change 2 ^ 0 ≤ (∏ j ∈ range 2, d j)
          rw [prod_range_succ, prod_range_one, hd0, hd1]; norm_num
        | succ m hm2 ih =>
          have ihm := ih (by omega)
          rw [prod_range_succ]
          have hd : 2 ≤ d m := hrest m (by omega) (by omega)
          have hpow : 2 ^ (m + 1 - 2) = 2 ^ (m - 2) * 2 := by
            rw [show m + 1 - 2 = m - 2 + 1 by omega, pow_succ]
          rw [hpow]; exact Nat.mul_le_mul ihm hd
      exact aux L (by omega) le_rfl
    have hge : 2 ^ (L - 2) * 2 ≤ (∏ j ∈ range L, d j) * S := Nat.mul_le_mul hp hS2
    have : 2 ^ (L - 2) * 2 ≤ T * 2 := hge.trans (le_of_eq heq.symm)
    have hTge : 2 ^ (L - 2) ≤ T := by omega
    rw [show L - 2 = T - 4 by omega] at hTge
    exact absurd hTge (not_le_of_gt (two_pow_gt_T hT8))
  · have hS1 : S = 1 := by omega
    subst S
    set P := (∏ j ∈ range L, d j)
    set Q := (∏ j ∈ range (L - 2), d j)
    have hpform : P = Q * d (L - 2) * d (L - 1) := by
      dsimp [P, Q]
      have h1 := prod_range_succ d (L - 1)
      have h2 := prod_range_succ d (L - 2)
      simp only [show L - 1 + 1 = L by omega, show L - 2 + 1 = L - 1 by omega] at h1 h2
      rw [h1, h2, mul_assoc]
    have hd2 : 2 ≤ d (L - 2) := hrest (L - 2) (by omega) (by omega)
    have he2 : 2 ≤ d (L - 1) := hrest (L - 1) (by omega) (by omega)
    have hpval : P = T * 2 := by dsimp [P]; omega
    have hval' : P ∣ 2 * n := by dsimp [P] at hdvd ⊢; exact hdvd
    exact two_trailing (n := n) (p := P) (q := Q) (d := d (L - 2)) (e := d (L - 1)) (s := 2)
      hn hd2 he2 htd hte hpform (by decide) (by decide) (by rwa [hpval] at hval')

/-- Pure AA on L = T - 3 (j = 2 leave), any W. -/
private lemma aa_power_LT3_false {T L S n : ℕ} {d : ℕ → ℕ}
    (hT9 : 9 ≤ T) (hS : 1 ≤ S) (hL : L = T - 3) (hLpos : 4 ≤ L)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1)
    (hrest : ∀ k, 2 ≤ k → k < L → 2 ≤ d k)
    (heq : T * 2 = (∏ j ∈ range L, d j) * S)
    (hdvd : (∏ j ∈ range L, d j) ∣ 2 * n)
    (hn : 2 ≤ n)
    (htd : d (L - 2) ∣ n - 2)
    (hte : d (L - 1) ∣ n - 1) :
    False := by
  by_cases hS2 : 2 ≤ S
  · have hp : 2 ^ (L - 2) ≤ ∏ j ∈ range L, d j := by
      have aux : ∀ m, 2 ≤ m → m ≤ L → 2 ^ (m - 2) ≤ ∏ j ∈ range m, d j := by
        intro m hm2 hmL
        induction m, hm2 using Nat.le_induction with
        | base =>
          change 2 ^ 0 ≤ (∏ j ∈ range 2, d j)
          rw [prod_range_succ, prod_range_one, hd0, hd1]; norm_num
        | succ m hm2 ih =>
          have ihm := ih (by omega)
          rw [prod_range_succ]
          have hd : 2 ≤ d m := hrest m (by omega) (by omega)
          have hpow : 2 ^ (m + 1 - 2) = 2 ^ (m - 2) * 2 := by
            rw [show m + 1 - 2 = m - 2 + 1 by omega, pow_succ]
          rw [hpow]; exact Nat.mul_le_mul ihm hd
      exact aux L (by omega) le_rfl
    have hge : 2 ^ (L - 2) * 2 ≤ (∏ j ∈ range L, d j) * S := Nat.mul_le_mul hp hS2
    have : 2 ^ (L - 2) * 2 ≤ T * 2 := hge.trans (le_of_eq heq.symm)
    have hTge : 2 ^ (L - 2) ≤ T := by omega
    rw [show L - 2 = T - 5 by omega] at hTge
    exact absurd hTge (not_le_of_gt (two_pow_gt_T_sub5 hT9))
  · have hS1 : S = 1 := by omega
    subst S
    set P := (∏ j ∈ range L, d j)
    set Q := (∏ j ∈ range (L - 2), d j)
    have hpform : P = Q * d (L - 2) * d (L - 1) := by
      dsimp [P, Q]
      have h1 := prod_range_succ d (L - 1)
      have h2 := prod_range_succ d (L - 2)
      simp only [show L - 1 + 1 = L by omega, show L - 2 + 1 = L - 1 by omega] at h1 h2
      rw [h1, h2, mul_assoc]
    have hd2 : 2 ≤ d (L - 2) := hrest (L - 2) (by omega) (by omega)
    have he2 : 2 ≤ d (L - 1) := hrest (L - 1) (by omega) (by omega)
    have hpval : P = T * 2 := by dsimp [P]; omega
    have hval' : P ∣ 2 * n := by dsimp [P] at hdvd ⊢; exact hdvd
    exact two_trailing (n := n) (p := P) (q := Q) (d := d (L - 2)) (e := d (L - 1)) (s := 2)
      hn hd2 he2 htd hte hpform (by decide) (by decide) (by rwa [hpval] at hval')

private lemma segment_equations {R u q T L c S : ℕ} {d : ℕ → ℕ}
    (hT : 0 < T) (hc : 0 < c) (hS : 0 < S)
    (hstart : ∀ k, sequence R u (q + k * T) = c)
    (hgcd : ∀ i < L, ∀ k,
      (sequence R u (q + k * T + i)).gcd (q + k * T + i + 2) = d i)
    (hreset : ∀ k, T * sequence R u (q + k * T + L) =
      S * (q + k * T + L + 2)) :
    T * (∑ j ∈ range L, if d j = 1 then (∏ k ∈ range j, d k) else 0) =
        (∏ j ∈ range L, d j) * S ∧
      (∏ j ∈ range L, d j) ∣
        (∑ j ∈ range L, if d j = 1 then (∏ k ∈ range j, d k) else 0) * (q + L + 2) ∧
      ((c : ℤ) + ∑ j ∈ range L,
        (if d j = 1 then ((∏ k ∈ range j, d k) : ℤ) * ((R : ℤ) - L + j) else 0) = 0) := by
  let p : ℕ → ℕ := fun i => ∏ j ∈ range i, d j
  let s : ℕ → ℕ := fun i => ∑ j ∈ range i, if d j = 1 then p j else 0
  let b : ℕ → ℤ := fun i =>
    c + ∑ j ∈ range i, if d j = 1 then (p j : ℤ) * ((R : ℤ) - L + j) else 0
  let a (k i : ℕ) := sequence R u (q + k * T + i)
  let n := q + L + 2
  have htime (k i : ℕ) : n + k * T - L + i = q + k * T + i + 2 := by
    dsimp [n]; omega
  have hstep (i : ℕ) (hi : i < L) (k : ℕ) :
      a k (i + 1) =
        if d i = 1 then a k i + (n + k * T - L + i) + R else a k i / d i := by
    rw [htime]
    dsimp only [a]
    rw [show q + k * T + (i + 1) = (q + k * T + i) + 1 by omega,
      OMA.S_oeis_a262922.sequence]
    simp only [hgcd i hi k]
  have p_step (i : ℕ) : p (i + 1) = p i * d i := prod_range_succ d i
  have s_step (i : ℕ) : s (i + 1) = s i + (if d i = 1 then p i else 0) :=
    sum_range_succ _ i
  have b_step (i : ℕ) : b (i + 1) = b i +
      (if d i = 1 then (p i : ℤ) * ((R : ℤ) - L + i) else 0) := by
    dsimp only [b]
    rw [sum_range_succ, add_assoc]
  have coeff (k : ℕ) : ∀ i ≤ L,
      (p i : ℤ) * a k i = (s i : ℤ) * (n + k * T) + b i := by
    intro i
    induction i with
    | zero => simp [p, s, b, a, hstart k]
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hg := hgcd i (by omega) k
      have hseq := hstep i (by omega) k
      rw [p_step, s_step, b_step]
      by_cases hd : d i = 1
      · rw [if_pos hd] at hseq
        simp only [hd, mul_one, if_true]
        rw [hseq]
        push_cast [Nat.cast_sub (show L ≤ n + k * T by omega)] at ih' ⊢
        linear_combination ih'
      · rw [if_neg hd] at hseq
        have hdvd' : d i ∣ a k i := by rw [← hg]; exact Nat.gcd_dvd_left _ _
        have hmul : d i * a k (i + 1) = a k i := by
          rw [hseq, Nat.mul_div_cancel' hdvd']
        simp only [if_neg hd, add_zero]
        push_cast
        rw [mul_assoc, ← Nat.cast_mul, hmul, ih']
  have cross (k : ℕ) :
      ((T : ℤ) * s L - (p L : ℤ) * S) * (n + k * T) + T * b L = 0 := by
    have h₁ := coeff k L le_rfl
    have h₂ : (T : ℤ) * a k L = (S : ℤ) * (n + k * T) := by
      have hindex : n + k * T = q + k * T + L + 2 := by dsimp [n]; omega
      exact_mod_cast (hindex ▸ hreset k)
    linear_combination (p L : ℤ) * h₂ - (T : ℤ) * h₁
  have heqZ : (T : ℤ) * s L = (p L : ℤ) * S := by
    have hdiff : ((T : ℤ) * s L - (p L : ℤ) * S) * T = 0 := by
      linear_combination cross 1 - cross 0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
      (by exact_mod_cast hT.ne'))
  have hbL0 : b L = 0 := by
    have h := cross 0
    simp only [heqZ, sub_self, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hT.ne')
  have hdvd0 : p L ∣ s L * n := by
    have h := coeff 0 L le_rfl
    simp only [hbL0, Nat.cast_zero, zero_mul, add_zero] at h
    exact ⟨a 0 L, by exact_mod_cast h.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [p, s] using (by exact_mod_cast heqZ : T * s L = p L * S)
  · simpa [p, s, n] using hdvd0
  · simpa [b, p] using hbL0


private lemma W2_AA {R L c : ℕ} {d : ℕ → ℕ}
    (hL : L = R + 2) (hL4 : 4 ≤ L) (hd0 : d 0 = 1) (hd1 : d 1 = 1)
    (hlate : ∀ k, 2 ≤ k → k < L → d k ≠ 1)
    (hbL : (c : ℤ) + ∑ j ∈ range L,
        (if d j = 1 then ((∏ k ∈ range j, d k) : ℤ) * ((R : ℤ) - L + j) else 0) = 0) :
    c = 3 ∧ (∑ j ∈ range L, if d j = 1 then (∏ k ∈ range j, d k) else 0) = 2 := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ range L := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
  have hunion : ({0, 1} : Finset ℕ) ∪ (range L \ {0, 1}) = range L :=
    union_sdiff_of_subset hsub
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (range L \ {0, 1}) := disjoint_sdiff
  have hterm0 :
      (if d 0 = 1 then ((∏ k ∈ range 0, d k) : ℤ) * ((R : ℤ) - L + (0 : ℕ)) else 0) =
        (R : ℤ) - L := by simp [hd0]
  have hterm1 :
      (if d 1 = 1 then ((∏ k ∈ range 1, d k) : ℤ) * ((R : ℤ) - L + (1 : ℕ)) else 0) =
        (R : ℤ) - L + 1 := by
    simp [hd1, hd0, prod_range_one]
  have hsumZ :
      ∑ j ∈ range L,
          (if d j = 1 then ((∏ k ∈ range j, d k) : ℤ) * ((R : ℤ) - L + j) else 0) =
        ((R : ℤ) - L) + ((R : ℤ) - L + 1) := by
    rw [← hunion, sum_union hdisj]
    have h01 : ∑ j ∈ ({0, 1} : Finset ℕ),
        (if d j = 1 then ((∏ k ∈ range j, d k) : ℤ) * ((R : ℤ) - L + j) else 0) =
        ((R : ℤ) - L) + ((R : ℤ) - L + 1) := by
      rw [sum_pair (by decide : (0 : ℕ) ≠ 1), hterm0, hterm1]
    have hdiff : ∑ j ∈ range L \ {0, 1},
        (if d j = 1 then ((∏ k ∈ range j, d k) : ℤ) * ((R : ℤ) - L + j) else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hjL := mem_range.mp (mem_sdiff.mp hj).1
      have hne : j ≠ 0 ∧ j ≠ 1 := by
        simpa [mem_insert, mem_singleton] using (mem_sdiff.mp hj).2
      simp [hlate j (by omega) hjL]
    rw [h01, hdiff, add_zero]
  have hc3 : c = 3 := by
    have : (c : ℤ) + (((R : ℤ) - L) + ((R : ℤ) - L + 1)) = 0 := by
      simpa [hsumZ] using hbL
    rw [hL] at this; omega
  have hsumN :
      ∑ j ∈ range L, (if d j = 1 then (∏ k ∈ range j, d k) else 0) = 2 := by
    rw [← hunion, sum_union hdisj]
    have h01 : ∑ j ∈ ({0, 1} : Finset ℕ),
        (if d j = 1 then (∏ k ∈ range j, d k) else 0) = 2 := by
      rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp [hd0, hd1, prod_range_one]
    have hdiff : ∑ j ∈ range L \ {0, 1},
        (if d j = 1 then (∏ k ∈ range j, d k) else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hjL := mem_range.mp (mem_sdiff.mp hj).1
      have hne : j ≠ 0 ∧ j ≠ 1 := by
        simpa [mem_insert, mem_singleton] using (mem_sdiff.mp hj).2
      simp [hlate j (by omega) hjL]
    rw [h01, hdiff, add_zero]
  exact ⟨hc3, hsumN⟩



private lemma W2_d1_ne_j3 {R L c j : ℕ} {d : ℕ → ℕ}
    (hL : L = R + 2) (hc : 0 < c) (hd0 : d 0 = 1) (hd1 : d 1 ≠ 1)
    (hj : 3 ≤ j) (hjL : j < L) (hdj : d j = 1)
    (dpos : ∀ i < j, 0 < d i)
    (hbL : (c : ℤ) + ∑ t ∈ range L,
        (if d t = 1 then ((∏ k ∈ range t, d k) : ℤ) * ((R : ℤ) - L + t) else 0) = 0)
    : False := by
  have hcoeff (t : ℕ) : (R : ℤ) - L + t = (t : ℤ) - 2 := by rw [hL]; omega
  set f : ℕ → ℤ := fun t => if d t = 1 then ((∏ k ∈ range t, d k) : ℤ) * ((t : ℤ) - 2) else 0 with hf
  have hbL' : (c : ℤ) + ∑ t ∈ range L, f t = 0 := by
    rw [hf]
    convert hbL using 2
    apply sum_congr rfl; intro t _; rw [hcoeff]
  have hpj : 2 ≤ (∏ k ∈ range j, d k) := by
    have hdiv : d 1 ∣ ∏ k ∈ range j, d k := dvd_prod_of_mem d (mem_range.mpr (by omega))
    have h2 : 2 ≤ d 1 := by have := dpos 1 (by omega); omega
    exact h2.trans (Nat.le_of_dvd (prod_pos fun t ht => dpos t (mem_range.mp ht)) hdiv)
  have hf0 : f 0 = -2 := by simp [hf, hd0]
  have hfj : f j = ((∏ k ∈ range j, d k) : ℤ) * ((j - 2 : ℕ) : ℤ) := by
    dsimp [f]
    rw [if_pos hdj]
    congr 1
    omega
  have hj2 : (2 : ℤ) ≤ f j := by
    have : 1 ≤ j - 2 := by omega
    have hn : (2 : ℕ) ≤ (∏ k ∈ range j, d k) * (j - 2) :=
      calc 2 = 2 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul hpj this
    rw [hfj]; exact_mod_cast hn
  have hnn : ∀ t ∈ range L, t ≠ 0 → 0 ≤ f t := by
    intro t _ ht0
    by_cases hdt : d t = 1
    · have ht2 : 2 ≤ t := by
        match t with
        | 0 => exact (ht0 rfl).elim
        | 1 => exact (hd1 hdt).elim
        | t + 2 => omega
      simp only [hf, hdt, ↓reduceIte]
      have h1 : (0 : ℤ) ≤ ((∏ k ∈ range t, d k) : ℤ) := by exact_mod_cast (Nat.zero_le _)
      have h2 : (0 : ℤ) ≤ (t : ℤ) - 2 := by omega
      exact mul_nonneg h1 h2
    · simp [hf, hdt]
  have h0mem : (0 : ℕ) ∈ range L := mem_range.mpr (by omega)
  have hsum : ∑ t ∈ range L, f t = f 0 + ∑ t ∈ range L \ {0}, f t := by
    rw [← sum_sdiff (singleton_subset_iff.mpr h0mem), sum_singleton, add_comm]
  have hjmem : j ∈ range L \ {0} := by simp [mem_sdiff]; omega
  have hrest_ge : f j ≤ ∑ t ∈ range L \ {0}, f t :=
    single_le_sum (fun t ht => hnn t (mem_sdiff.mp ht).1 (by simpa using (mem_sdiff.mp ht).2)) hjmem
  have hcomb : (c : ℤ) + f 0 + f j ≤ 0 := by
    have := hbL'
    rw [hsum] at this
    linarith [hrest_ge]
  have : (c : ℤ) - 2 + 2 ≤ 0 := by
    rw [hf0] at hcomb
    linarith [hj2]
  omega




private lemma three_T_lt_pow {T : ℕ} (h : 9 ≤ T) : 3 * T < 2 ^ (T - 4) := by
  induction T, h using Nat.le_induction with
  | base => norm_num
  | succ T hT ih =>
    have hpow : 2 ^ (T + 1 - 4) = 2 * 2 ^ (T - 4) := by
      rw [show T + 1 - 4 = T - 4 + 1 by omega, pow_succ, mul_comm]
    rw [hpow]; omega

private lemma three_T_lt_pow5 {T : ℕ} (h : 10 ≤ T) : 3 * T < 2 ^ (T - 5) := by
  induction T, h using Nat.le_induction with
  | base => norm_num
  | succ T hT ih =>
    rw [show T + 1 - 5 = T - 5 + 1 by omega, pow_succ]
    omega

private lemma two_T_lt_pow {T : ℕ} (h : 10 ≤ T) : 2 * T < 2 ^ (T - 5) := by
  induction T, h using Nat.le_induction with
  | base => norm_num
  | succ T hT ih =>
    rw [show T + 1 - 5 = T - 5 + 1 by omega, pow_succ]
    omega

private lemma prod_split_012 {L : ℕ} {d : ℕ → ℕ} (hL : 3 ≤ L) :
    (∏ j ∈ range L, d j) =
      d 0 * d 1 * d 2 * (∏ j ∈ range (L - 3), d (j + 3)) := by
  have h := prod_range_add d 3 (L - 3)
  rw [show 3 + (L - 3) = L by omega] at h
  rw [h]
  have h3 : (∏ x ∈ range 3, d x) = d 0 * d 1 * d 2 := by
    simp [prod_range_succ]
  rw [h3]
  congr 1
  exact prod_congr rfl fun _ _ => by rw [add_comm]

private lemma W2_add02_S2_false {T L S : ℕ} {d : ℕ → ℕ}
    (hT8 : 8 ≤ T) (hL : L = T - 2) (_hL4 : 4 ≤ L)
    (hd0 : d 0 = 1) (hd1 : 2 ≤ d 1) (hd2 : d 2 = 1)
    (hrest : ∀ k, 3 ≤ k → k < L → 2 ≤ d k)
    (hS : 2 ≤ S)
    (heq : T * (1 + d 1) = (∏ j ∈ range L, d j) * S) : False := by
  have hsplit := prod_split_012 (L := L) (d := d) (by omega)
  have htail : 2 ^ (L - 3) ≤ ∏ j ∈ range (L - 3), d (j + 3) := by
    have aux : ∀ m, m ≤ L - 3 → 2 ^ m ≤ ∏ j ∈ range m, d (j + 3) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [prod_range_succ, pow_succ]
        exact Nat.mul_le_mul (ih (by omega)) (hrest (m + 3) (by omega) (by omega))
    exact aux (L - 3) le_rfl
  have hp : d 1 * 2 ^ (L - 3) ≤ (∏ j ∈ range L, d j) := by
    rw [hsplit, hd0, hd2, one_mul, mul_one]
    exact Nat.mul_le_mul_left _ htail
  have hge : T * (1 + d 1) ≥ d 1 * 2 ^ (L - 2) := by
    calc T * (1 + d 1) = (∏ j ∈ range L, d j) * S := heq
      _ ≥ (d 1 * 2 ^ (L - 3)) * S := Nat.mul_le_mul_right S hp
      _ ≥ (d 1 * 2 ^ (L - 3)) * 2 := Nat.mul_le_mul_left _ hS
      _ = d 1 * (2 ^ (L - 3) * 2) := by ring
      _ = d 1 * 2 ^ (L - 2) := by rw [← pow_succ, show L - 3 + 1 = L - 2 by omega]
  have hhalf : 1 + d 1 ≤ 2 * d 1 := by omega
  have h2T : 2 * T ≥ 2 ^ (L - 2) := by
    have h1 : 2 * (d 1 * 2 ^ (L - 2)) ≤ 2 * (T * (1 + d 1)) :=
      Nat.mul_le_mul_left 2 hge
    have h2 : (1 + d 1) * 2 ^ (L - 2) ≤ (2 * d 1) * 2 ^ (L - 2) :=
      Nat.mul_le_mul_right _ hhalf
    have h2' : (2 * d 1) * 2 ^ (L - 2) = 2 * (d 1 * 2 ^ (L - 2)) := by ring
    have h3 : (1 + d 1) * 2 ^ (L - 2) ≤ 2 * (T * (1 + d 1)) :=
      le_trans h2 (by rwa [h2'])
    have h4 : (1 + d 1) * 2 ^ (L - 2) ≤ (1 + d 1) * (2 * T) := by
      convert h3 using 1; ring
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  rw [show L - 2 = T - 4 by omega] at h2T
  rcases eq_or_lt_of_le hT8 with hT | hT
  · subst T
    have hL6 : L = 6 := by omega
    subst L
    change 8 * (1 + d 1) ≥ d 1 * (2 ^ 4) at hge
    norm_num at hge
    omega
  · have hpow : 2 ^ (T - 4) = 2 * 2 ^ (T - 5) := by
      rw [show T - 4 = (T - 5) + 1 by omega, pow_succ, mul_comm]
    have : T ≥ 2 ^ (T - 5) := by omega
    exact absurd this (not_le_of_gt (two_pow_gt_T_sub5 hT))

private lemma factors_ge2_prod4 {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = 4) :
    a = 2 ∧ b = 2 := by
  have ha' : a = 2 := by
    have hle : a ≤ 4 := by
      have := Nat.le_mul_of_pos_right a (by omega : 0 < b); omega
    revert ha hb h; interval_cases a <;> intro <;> omega
  subst a; exact ⟨rfl, by omega⟩

private lemma factors_ge2_prod8 {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : a * b * c = 8) : a = 2 ∧ b = 2 ∧ c = 2 := by
  have h' : a * (b * c) = 8 := by rw [← mul_assoc, h]
  have hbc : 4 ≤ b * c := Nat.mul_le_mul hb hc
  have ha' : a = 2 := by
    have : a * 4 ≤ a * (b * c) := Nat.mul_le_mul_left a hbc
    omega
  subst a
  have hbc4 : b * c = 4 := by omega
  obtain ⟨rfl, rfl⟩ := factors_ge2_prod4 hb hc hbc4
  exact ⟨rfl, rfl, rfl⟩

private lemma dvd3_eq3 {e : ℕ} (he : 2 ≤ e) (hd : e ∣ 3) : e = 3 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
  have hne2 : e ≠ 2 := fun h => by subst e; exact (by decide : ¬(2 ∣ 3)) hd
  omega

/-- T = 8, L = 6, S = 1, adds at {0,2}: trailing product forces odd/even clash. -/
private lemma T8_add02_S1_false {n d1 d3 d4 d5 : ℕ}
    (hn3 : 3 ≤ n) (hd1 : 2 ≤ d1)
    (h3 : 2 ≤ d3) (h4 : 2 ≤ d4) (h5 : 2 ≤ d5)
    (heq : d1 * d3 * d4 * d5 = 8 * (1 + d1))
    (hdvd : d1 * d3 * d4 * d5 ∣ (1 + d1) * n)
    (hte : d5 ∣ n - 1) (htd : d4 ∣ n - 2) (ht3 : d3 ∣ n - 3) : False := by
  by_cases hall : d3 = 2 ∧ d4 = 2 ∧ d5 = 2
  · have : d1 * 8 = 8 * (1 + d1) := by
      rw [← heq, hall.1, hall.2.1, hall.2.2]; ring
    omega
  · have h12 : 12 ≤ d3 * d4 * d5 := by
      have hne : d3 ≠ 2 ∨ d4 ≠ 2 ∨ d5 ≠ 2 := by tauto
      rcases hne with h3' | h4' | h5'
      · have : 3 ≤ d3 := by omega
        calc 12 = 3 * 2 * 2 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul this h4) h5
      · have : 3 ≤ d4 := by omega
        calc 12 = 2 * 3 * 2 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h3 this) h5
      · have : 3 ≤ d5 := by omega
        calc 12 = 2 * 2 * 3 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) this
    have hge : d1 * 12 ≤ 8 * (1 + d1) := by
      calc d1 * 12 ≤ d1 * (d3 * d4 * d5) := Nat.mul_le_mul_left d1 h12
        _ = d1 * d3 * d4 * d5 := by ring
        _ = 8 * (1 + d1) := heq
    have hd1e : d1 = 2 := by omega
    subst d1
    have he_div : d5 ∣ 3 := by
      have hP : 2 * d3 * d4 * d5 ∣ 3 * n := by simpa using hdvd
      have hp5 : d5 ∣ 2 * d3 * d4 * d5 :=
        ⟨2 * d3 * d4, by ring⟩
      have h5n : d5 ∣ 3 * n := hp5.trans hP
      have h1 : d5 ∣ 3 * (n - 1) := dvd_mul_of_dvd_right hte 3
      have h' := Nat.dvd_sub h5n h1
      rwa [← Nat.mul_sub, Nat.sub_sub_self (by omega : 1 ≤ n), Nat.mul_one] at h'
    have h5e : d5 = 3 := dvd3_eq3 h5 he_div
    subst d5
    have h24 : 2 * d3 * d4 * 3 = 24 := by simpa using heq
    have : d3 * d4 = 4 := by
      have : 6 * (d3 * d4) = 24 := by
        convert h24 using 1; ring
      omega
    obtain ⟨rfl, rfl⟩ := factors_ge2_prod4 h3 h4 this
    have h2n3 : 2 ∣ n - 3 := ht3
    have h2n2 : 2 ∣ n - 2 := htd
    have h2n : 2 ∣ n := by
      have : 2 ∣ (n - 2) + 2 := Nat.dvd_add h2n2 (by decide : 2 ∣ 2)
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at this
    have hnot : ¬ (2 ∣ n - 3) := by
      intro h
      have : 2 ∣ 3 := by
        have := Nat.dvd_sub h2n h
        rwa [Nat.sub_sub_self hn3] at this
      exact (by decide : ¬(2 ∣ 3)) this
    exact hnot h2n3

private lemma T8_AAA_S2_false {S n d3 d4 d5 : ℕ}
    (hS : 2 ≤ S) (hn1 : 1 ≤ n) (hn3 : 3 ≤ n)
    (heq : 8 * 3 = (d3 * d4 * d5) * S)
    (h3 : 2 ≤ d3) (h4 : 2 ≤ d4) (h5 : 2 ≤ d5)
    (hte : d5 ∣ n - 1) (ht3 : d3 ∣ n - 3)
    (hdvd : d3 * d4 * d5 ∣ 3 * n) : False := by
  set P := d3 * d4 * d5
  have hp8 : 8 ≤ P :=
    calc 8 = 2 * 2 * 2 := by norm_num
      _ ≤ d3 * d4 * d5 := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
  have heq' : P * S = 24 := by omega
  have hS23 : S = 2 ∨ S = 3 := by
    have : S ≤ 3 := by
      have : 8 * S ≤ P * S := Nat.mul_le_mul_right S hp8; omega
    omega
  rcases hS23 with rfl | rfl
  · have hprod : d3 * d4 * d5 = 12 := by omega
    have he_div : d5 ∣ 3 := by
      have hp5 : d5 ∣ P := by dsimp [P]; exact dvd_mul_left _ _
      have h5n : d5 ∣ 3 * n := hp5.trans hdvd
      have h1 : d5 ∣ 3 * (n - 1) := dvd_mul_of_dvd_right hte 3
      have h' := Nat.dvd_sub h5n h1
      rwa [← Nat.mul_sub, Nat.sub_sub_self hn1, Nat.mul_one] at h'
    have h5e : d5 = 3 := dvd3_eq3 h5 he_div
    subst d5
    have : d3 * d4 = 4 := by omega
    obtain ⟨rfl, rfl⟩ := factors_ge2_prod4 h3 h4 this
    have h4n : 4 ∣ n := by
      have h12 : 12 ∣ 3 * n := by simpa [P] using hdvd
      obtain ⟨k, hk⟩ := h12; refine ⟨k, ?_⟩; omega
    have h2n : 2 ∣ n := (by decide : 2 ∣ 4).trans h4n
    have hnot : ¬ (2 ∣ n - 3) := by
      intro h
      have : 2 ∣ 3 := by
        have := Nat.dvd_sub h2n h
        rwa [Nat.sub_sub_self hn3] at this
      exact (by decide : ¬(2 ∣ 3)) this
    exact hnot ht3
  · have hprod : d3 * d4 * d5 = 8 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := factors_ge2_prod8 h3 h4 h5 hprod
    have he_div : (2 : ℕ) ∣ 3 := by
      have h5n : 2 ∣ 3 * n := by
        have : 8 ∣ 3 * n := by simpa [P] using hdvd
        exact (by decide : 2 ∣ 8).trans this
      have h1 : 2 ∣ 3 * (n - 1) := dvd_mul_of_dvd_right hte 3
      have h' := Nat.dvd_sub h5n h1
      rwa [← Nat.mul_sub, Nat.sub_sub_self hn1, Nat.mul_one] at h'
    exact (by decide : ¬(2 ∣ 3)) he_div

private lemma AAA_S2_false {T L S n : ℕ} {d : ℕ → ℕ}
    (hT8 : 8 ≤ T) (hL : L = T - 2) (hS : 2 ≤ S)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2 : d 2 = 1)
    (hrest : ∀ k, 3 ≤ k → k < L → 2 ≤ d k)
    (heq : T * 3 = (∏ j ∈ range L, d j) * S)
    (hdvd : (∏ j ∈ range L, d j) ∣ 3 * n)
    (hn3 : 3 ≤ n)
    (hte : d (L - 1) ∣ n - 1)
    (ht3 : d (L - 3) ∣ n - 3) : False := by
  have hp : 2 ^ (L - 3) ≤ ∏ j ∈ range L, d j := by
    have aux : ∀ m, m ≤ L - 3 → 2 ^ m ≤ ∏ j ∈ range (m + 3), d j := by
      intro m hm
      induction m with
      | zero => simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
      | succ m ih =>
        rw [prod_range_succ, pow_succ]
        exact Nat.mul_le_mul (ih (by omega)) (hrest (m + 3) (by omega) (by omega))
    simpa [show L - 3 + 3 = L by omega] using aux (L - 3) le_rfl
  have hge : 2 ^ (T - 4) ≤ T * 3 := by
    have := Nat.mul_le_mul hp hS
    have h := this.trans (le_of_eq heq.symm)
    have : 2 ^ (L - 2) = 2 ^ (L - 3) * 2 := by
      rw [show L - 2 = L - 3 + 1 by omega, pow_succ]
    rwa [← this, show L - 2 = T - 4 by omega] at h
  rcases lt_or_ge T 9 with hT | hT
  · have hTe : T = 8 := by omega
    subst T
    have hL6 : L = 6 := by omega
    have hP : (∏ j ∈ range L, d j) = d 3 * d 4 * d 5 := by
      subst L; simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
    have heq8 : 8 * 3 = (d 3 * d 4 * d 5) * S := by
      rw [← hP]; exact heq
    have hdvd8 : d 3 * d 4 * d 5 ∣ 3 * n := by rwa [← hP]
    have hte8 : d 5 ∣ n - 1 := by rwa [hL6] at hte
    have ht38 : d 3 ∣ n - 3 := by rwa [hL6] at ht3
    exact T8_AAA_S2_false hS (by omega) hn3 heq8
      (hrest 3 (by omega) (by omega)) (hrest 4 (by omega) (by omega))
      (hrest 5 (by omega) (by omega)) hte8 ht38 hdvd8
  · have : T * 3 < 2 ^ (T - 4) := by convert three_T_lt_pow hT using 1; ring
    exact absurd hge (not_le_of_gt this)

private lemma two_pow_gt_T7 {T : ℕ} (h : 11 ≤ T) : T < 2 ^ (T - 7) := by
  induction T, h using Nat.le_induction with
  | base => norm_num
  | succ T hT ih =>
    rw [show T + 1 - 7 = T - 7 + 1 by omega, pow_succ]
    omega

/-- Pure AAA on L = T - 3 (j = 2 leave). -/
private lemma AAA_LT3_false {T L S n : ℕ} {d : ℕ → ℕ}
    (hT9 : 9 ≤ T) (hL : L = T - 3) (_hSpos : 0 < S) (_hL6 : 6 ≤ L)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2 : d 2 = 1)
    (hrest : ∀ k, 3 ≤ k → k < L → 2 ≤ d k)
    (heq : T * 3 = (∏ j ∈ range L, d j) * S)
    (hdvd : (∏ j ∈ range L, d j) ∣ 3 * n)
    (hn3 : 3 ≤ n)
    (hte : d (L - 1) ∣ n - 1)
    (htd : d (L - 2) ∣ n - 2)
    (ht3 : d (L - 3) ∣ n - 3) : False := by
  have hp : 2 ^ (L - 3) ≤ ∏ j ∈ range L, d j := by
    have aux : ∀ m, m ≤ L - 3 → 2 ^ m ≤ ∏ j ∈ range (m + 3), d j := by
      intro m hm
      induction m with
      | zero => simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
      | succ m ih =>
        rw [prod_range_succ, pow_succ]
        exact Nat.mul_le_mul (ih (by omega)) (hrest (m + 3) (by omega) (by omega))
    simpa [show L - 3 + 3 = L by omega] using aux (L - 3) le_rfl
  by_cases hS2 : 2 ≤ S
  · have hge : 2 ^ (L - 2) ≤ T * 3 := by
      have := Nat.mul_le_mul hp hS2
      have h := this.trans (le_of_eq heq.symm)
      have : 2 ^ (L - 2) = 2 ^ (L - 3) * 2 := by
        rw [show L - 2 = L - 3 + 1 by omega, pow_succ]
      rwa [← this] at h
    rw [show L - 2 = T - 5 by omega] at hge
    rcases lt_or_ge T 10 with hT | hT
    · have hTe : T = 9 := by omega
      subst T
      have hL6' : L = 6 := by omega
      have hd3 : 2 ≤ d 3 := hrest 3 (by omega) (by omega)
      have hd4 : 2 ≤ d 4 := hrest 4 (by omega) (by omega)
      have hd5 : 2 ≤ d 5 := hrest 5 (by omega) (by omega)
      have hP : (∏ j ∈ range L, d j) = d 3 * d 4 * d 5 := by
        subst L; simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
      have hp8 : 8 ≤ d 3 * d 4 * d 5 :=
        calc 8 = 2 * 2 * 2 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hd3 hd4) hd5
      have hPS : (d 3 * d 4 * d 5) * S = 27 := by
        have : 9 * 3 = (d 3 * d 4 * d 5) * S := by rw [← hP]; exact heq
        omega
      have hS23 : S = 2 ∨ S = 3 := by
        have : S ≤ 3 := by
          have : 8 * S ≤ (d 3 * d 4 * d 5) * S := Nat.mul_le_mul_right S hp8; omega
        omega
      rcases hS23 with rfl | rfl
      · -- P * 2 = 27 impossible
        have : 2 * (d 3 * d 4 * d 5) = 27 := by omega
        omega
      · have hprod : d 3 * d 4 * d 5 = 9 := by omega
        set d3 := d 3; set d4 := d 4; set d5 := d 5
        have hd3' : 2 ≤ d3 := hd3; have hd4' : 2 ≤ d4 := hd4; have hd5' : 2 ≤ d5 := hd5
        have hprod' : d3 * d4 * d5 = 9 := hprod
        have h3le : d3 ≤ 3 := by
          by_contra! h; have : 4 ≤ d3 := by omega
          have : 16 ≤ d3 * d4 * d5 :=
            calc 16 = 4 * 2 * 2 := by norm_num
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul this hd4') hd5'
          omega
        have h4le : d4 ≤ 3 := by
          by_contra! h; have : 4 ≤ d4 := by omega
          have : 16 ≤ d3 * d4 * d5 :=
            calc 16 = 2 * 4 * 2 := by norm_num
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hd3' this) hd5'
          omega
        have h5le : d5 ≤ 3 := by
          by_contra! h; have : 4 ≤ d5 := by omega
          have : 16 ≤ d3 * d4 * d5 :=
            calc 16 = 2 * 2 * 4 := by norm_num
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hd3' hd4') this
          omega
        interval_cases d3 <;> interval_cases d4 <;> interval_cases d5 <;> omega
    · have hge' : T * 3 < 2 ^ (T - 5) := by
        convert three_T_lt_pow5 hT using 1; ring
      exact absurd hge (not_le_of_gt hge')
  · have hS1 : S = 1 := by omega
    subst S
    have hpval : (∏ j ∈ range L, d j) = T * 3 := by omega
    have he2 : 2 ≤ d (L - 1) := hrest (L - 1) (by omega) (by omega)
    have he_div : d (L - 1) ∣ 3 := by
      have hp5 : d (L - 1) ∣ (∏ j ∈ range L, d j) :=
        dvd_prod_of_mem _ (mem_range.mpr (by omega))
      have h5n : d (L - 1) ∣ 3 * n := hp5.trans hdvd
      have h1 : d (L - 1) ∣ 3 * (n - 1) := dvd_mul_of_dvd_right hte 3
      have h' := Nat.dvd_sub h5n h1
      rwa [← Nat.mul_sub, Nat.sub_sub_self (by omega : 1 ≤ n), Nat.mul_one] at h'
    have h5e : d (L - 1) = 3 := dvd3_eq3 he2 he_div
    have hp' : 3 * 2 ^ (L - 4) ≤ ∏ j ∈ range L, d j := by
      have hsplit : (∏ j ∈ range L, d j) =
          (∏ j ∈ range (L - 1), d j) * d (L - 1) := by
        rw [← prod_range_succ, show L - 1 + 1 = L by omega]
      rw [hsplit, h5e]
      have hpre : 2 ^ (L - 4) ≤ ∏ j ∈ range (L - 1), d j := by
        have aux : ∀ m, m ≤ L - 4 →
            2 ^ m ≤ ∏ j ∈ range (m + 3), d j := by
          intro m hm
          induction m with
          | zero => simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
          | succ m ih =>
            rw [prod_range_succ, pow_succ]
            exact Nat.mul_le_mul (ih (by omega))
              (hrest (m + 3) (by omega) (by omega))
        simpa [show L - 4 + 3 = L - 1 by omega] using aux (L - 4) le_rfl
      simpa [mul_comm] using Nat.mul_le_mul_left 3 hpre
    have hge : 2 ^ (T - 7) ≤ T := by
      have := hp'; rw [hpval, show L - 4 = T - 7 by omega] at this; omega
    rcases lt_or_ge T 11 with hT | hT
    · have hT910 : T = 9 ∨ T = 10 := by omega
      rcases hT910 with rfl | rfl
      · subst L
        have hd3 : 2 ≤ d 3 := hrest 3 (by omega) (by omega)
        have hd4 : 2 ≤ d 4 := hrest 4 (by omega) (by omega)
        have hP : (∏ j ∈ range 6, d j) = d 3 * d 4 * d 5 := by
          simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
        have h5e' : d 5 = 3 := by simpa using h5e
        set d3 := d 3 with hd3_def; set d4 := d 4 with hd4_def
        have hprod : d3 * d4 = 9 := by
          have h27 : d3 * d4 * d 5 = 27 := by
            change d 3 * d 4 * d 5 = 27; rw [← hP, hpval]
          rw [h5e'] at h27; omega
        have h34 : d3 = 3 ∧ d4 = 3 := by
          have h3le : d3 ≤ 4 := by
            by_contra! h; have : 5 ≤ d3 := by omega
            have : 10 ≤ d3 * d4 := Nat.mul_le_mul this (by omega : 2 ≤ d4); omega
          have h4le : d4 ≤ 4 := by
            by_contra! h; have : 5 ≤ d4 := by omega
            have : 10 ≤ d3 * d4 := Nat.mul_le_mul (by omega : 2 ≤ d3) this; omega
          interval_cases d3 <;> interval_cases d4 <;> try omega
        have h3n3 : 3 ∣ n - 3 := by have h := ht3; rw [h34.1] at h; exact h
        have h3n2 : 3 ∣ n - 2 := by have h := htd; rw [h34.2] at h; exact h
        have : 3 ∣ 1 := by
          have := Nat.dvd_sub h3n2 h3n3
          rwa [show n - 2 - (n - 3) = 1 by omega] at this
        exact (by decide : ¬(3 ∣ 1)) this
      · have hL7 : L = 7 := by omega
        subst L
        have hd3 : 2 ≤ d 3 := hrest 3 (by omega) (by omega)
        have hd4 : 2 ≤ d 4 := hrest 4 (by omega) (by omega)
        have hd5 : 2 ≤ d 5 := hrest 5 (by omega) (by omega)
        have hP : (∏ j ∈ range 7, d j) = d 3 * d 4 * d 5 * d 6 := by
          simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
        have h5e' : d 6 = 3 := by simpa using h5e
        set d3 := d 3; set d4 := d 4; set d5 := d 5
        have hd3' : 2 ≤ d3 := hd3; have hd4' : 2 ≤ d4 := hd4; have hd5' : 2 ≤ d5 := hd5
        have hprod : d3 * d4 * d5 = 10 := by
          have h30 : d3 * d4 * d5 * d 6 = 30 := by
            change d 3 * d 4 * d 5 * d 6 = 30; rw [← hP, hpval]
          rw [h5e'] at h30; omega
        have hmin : 8 ≤ d3 * d4 * d5 :=
          calc 8 = 2 * 2 * 2 := by norm_num
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hd3' hd4') hd5'
        have h3le : d3 ≤ 2 := by
          by_contra! h; have : 3 ≤ d3 := by omega
          have : 12 ≤ d3 * d4 * d5 :=
            calc 12 = 3 * 2 * 2 := by norm_num
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul this hd4') hd5'
          omega
        have h4le : d4 ≤ 2 := by
          by_contra! h; have : 3 ≤ d4 := by omega
          have : 12 ≤ d3 * d4 * d5 :=
            calc 12 = 2 * 3 * 2 := by norm_num
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hd3' this) hd5'
          omega
        have h5le : d5 ≤ 2 := by
          by_contra! h; have : 3 ≤ d5 := by omega
          have : 12 ≤ d3 * d4 * d5 :=
            calc 12 = 2 * 2 * 3 := by norm_num
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hd3' hd4') this
          omega
        interval_cases d3 <;> interval_cases d4 <;> interval_cases d5 <;> omega
    · exact absurd hge (not_le_of_gt (two_pow_gt_T7 hT))

private lemma T8_AAA_S1_false {n d3 d4 : ℕ}
    (hn3 : 3 ≤ n)
    (hprod : d3 * d4 = 8)
    (h3 : 2 ≤ d3) (h4 : 2 ≤ d4)
    (htd : d4 ∣ n - 2) (ht3 : d3 ∣ n - 3)
    (h8n : 8 ∣ n) : False := by
  have h3le : d3 ≤ 8 := Nat.le_of_dvd (by omega) ⟨d4, by omega⟩
  have h34 : d3 = 2 ∨ d3 = 4 := by
    -- d3 ≥2, ≤8, divides 8, and d4=8/d3 ≥2 so d3 ≤4; thus 2 or 4
    have hne8 : d3 ≠ 8 := by intro h; subst d3; omega
    have hdvd8 : d3 ∣ 8 := ⟨d4, by omega⟩
    -- divisors of 8 that are in [2,4]: 2,4
    have : d3 = 2 ∨ d3 = 4 ∨ d3 = 8 := by
      have h2 : d3 ≠ 1 := by omega
      have h3n : d3 ≠ 3 := by
        intro h; subst d3; exact (by decide : ¬(3 ∣ 8)) hdvd8
      have h5 : d3 ≠ 5 := by intro h; subst d3; exact (by decide : ¬(5 ∣ 8)) hdvd8
      have h6 : d3 ≠ 6 := by intro h; subst d3; exact (by decide : ¬(6 ∣ 8)) hdvd8
      have h7 : d3 ≠ 7 := by intro h; subst d3; exact (by decide : ¬(7 ∣ 8)) hdvd8
      omega
    omega
  rcases h34 with rfl | rfl
  · have : d4 = 4 := by omega
    subst d4
    have hn8 : n % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8n
    have hn4 : (n - 2) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp htd
    omega
  · have : d4 = 2 := by omega
    subst d4
    have hn8 : n % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8n
    have hn4 : (n - 3) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp ht3
    omega

private lemma T9_AAA_S1_false {d3 d4 d5 : ℕ}
    (h3 : 2 ≤ d3) (h4 : 2 ≤ d4) (h5 : 2 ≤ d5)
    (heq : d3 * d4 * d5 = 9) : False := by
  have hmin : 8 ≤ d3 * d4 * d5 :=
    calc 8 = 2 * 2 * 2 := by norm_num
      _ ≤ d3 * d4 * d5 := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
  -- 8 ≤ 9, and next multiple of form with ≥2 is... 
  -- If any is ≥4, product ≥ 4*2*2=16>9. So all in {2,3}.
  have h3le : d3 ≤ 3 := by
    by_contra! h; have : 4 ≤ d3 := by omega
    have : 16 ≤ d3 * d4 * d5 :=
      calc 16 = 4 * 2 * 2 := by norm_num
        _ ≤ d3 * d4 * d5 := Nat.mul_le_mul (Nat.mul_le_mul this h4) h5
    omega
  have h4le : d4 ≤ 3 := by
    by_contra! h; have : 4 ≤ d4 := by omega
    have : 16 ≤ d3 * d4 * d5 :=
      calc 16 = 2 * 4 * 2 := by norm_num
        _ ≤ d3 * d4 * d5 := Nat.mul_le_mul (Nat.mul_le_mul h3 this) h5
    omega
  have h5le : d5 ≤ 3 := by
    by_contra! h; have : 4 ≤ d5 := by omega
    have : 16 ≤ d3 * d4 * d5 :=
      calc 16 = 2 * 2 * 4 := by norm_num
        _ ≤ d3 * d4 * d5 := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) this
    omega
  -- all in {2,3}, product 9. 2*2*2=8≠9. Must include a 3.
  -- 3*3*1 invalid. 3*3*2=18>9. Impossible.
  interval_cases d3 <;> interval_cases d4 <;> interval_cases d5 <;> omega

private lemma two_pow_gt_T6 {T : ℕ} (h : 11 ≤ T) : T < 2 ^ (T - 6) := by
  induction T, h using Nat.le_induction with
  | base => norm_num
  | succ T hT ih =>
    rw [show T + 1 - 6 = T - 6 + 1 by omega, pow_succ]
    omega

private lemma two_T_lt_pow6 {T : ℕ} (h : 11 ≤ T) : 2 * T < 2 ^ (T - 6) := by
  induction T, h using Nat.le_induction with
  | base => norm_num
  | succ T hT ih =>
    rw [show T + 1 - 6 = T - 6 + 1 by omega, pow_succ]
    omega

/-- T = 9, L = 6, S = 1, adds at {0,2} on L = T - 3. -/
private lemma T9_add02_S1_false {n d1 d3 d4 d5 : ℕ}
    (hn3 : 3 ≤ n) (hd1 : 2 ≤ d1)
    (h3 : 2 ≤ d3) (h4 : 2 ≤ d4) (h5 : 2 ≤ d5)
    (heq : d1 * d3 * d4 * d5 = 9 * (1 + d1))
    (hdvd : d1 * d3 * d4 * d5 ∣ (1 + d1) * n)
    (hte : d5 ∣ n - 1) (htd : d4 ∣ n - 2) (ht3 : d3 ∣ n - 3) : False := by
  have hd1dvd : d1 ∣ 9 := by
    have h1 : d1 ∣ d1 * d3 * d4 * d5 := ⟨d3 * d4 * d5, by ring⟩
    have h2 : d1 ∣ 9 * (1 + d1) := by rwa [heq] at h1
    have h3' : d1 ∣ 9 * d1 := dvd_mul_left _ _
    have hsub := Nat.dvd_sub h2 h3'
    have : 9 * (1 + d1) - 9 * d1 = 9 := by omega
    rwa [this] at hsub
  have hle := Nat.le_of_dvd (by decide : 0 < 9) hd1dvd
  -- d1 ∣ 9, 2 ≤ d1 ≤ 9 ⇒ d1 ∈ {3,9}
  interval_cases d1
  · exact (by decide : ¬(2 ∣ 9)) hd1dvd
  · -- d1 = 3 ⇒ trailing = 12
    have hprod : d3 * d4 * d5 = 12 := by
      have hassoc : 3 * (d3 * d4 * d5) = 3 * d3 * d4 * d5 := by ring
      have heq' : 3 * (d3 * d4 * d5) = 36 := by
        calc 3 * (d3 * d4 * d5) = 3 * d3 * d4 * d5 := hassoc
          _ = 9 * (1 + 3) := heq
          _ = 36 := by norm_num
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) heq'
    have hdvd' : 3 * d3 * d4 * d5 ∣ 4 * n := hdvd
    have h36 : 36 ∣ 4 * n := by
      have hassoc : 3 * d3 * d4 * d5 = 3 * (d3 * d4 * d5) := by ring
      simpa [hassoc, hprod] using hdvd'
    have h9n : 9 ∣ n := by
      obtain ⟨k, hk⟩ := h36
      refine ⟨k, ?_⟩
      -- 4 * n = 36 * k ⇒ n = 9 * k
      have : n = 9 * k := by omega
      exact this
    have he_div : d5 ∣ 4 := by
      have hp5 : d5 ∣ 3 * d3 * d4 * d5 := ⟨3 * d3 * d4, by ring⟩
      have h5n : d5 ∣ 4 * n := hp5.trans hdvd'
      have h1 : d5 ∣ 4 * (n - 1) := dvd_mul_of_dvd_right hte 4
      have h' := Nat.dvd_sub h5n h1
      rwa [← Nat.mul_sub, Nat.sub_sub_self (by omega : 1 ≤ n), Nat.mul_one] at h'
    have h5le4 := Nat.le_of_dvd (by decide : 0 < 4) he_div
    -- product 12 with ≥2 ⇒ perm of (2,2,3); so each ≤3
    have h3le : d3 ≤ 3 := by
      by_contra! h; have : 4 ≤ d3 := by omega
      have : 16 ≤ d3 * d4 * d5 :=
        calc 16 = 4 * 2 * 2 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul this h4) h5
      omega
    have h4le : d4 ≤ 3 := by
      by_contra! h; have : 4 ≤ d4 := by omega
      have : 16 ≤ d3 * d4 * d5 :=
        calc 16 = 2 * 4 * 2 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h3 this) h5
      omega
    have h5le : d5 ≤ 3 := by
      by_contra! h; have : 4 ≤ d5 := by omega
      have : 16 ≤ d3 * d4 * d5 :=
        calc 16 = 2 * 2 * 4 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) this
      omega
    interval_cases d5
    · -- d5 = 2
      have h34 : d3 * d4 = 6 := by omega
      interval_cases d3 <;> interval_cases d4
      · -- (2,2): product 4 ≠ 6
        omega
      · -- (2,3): 9∣n and 3∣n-2 ⇒ 3∣2
        have h3n2 : 3 ∣ n - 2 := htd
        have hn3' : 3 ∣ n := (by decide : 3 ∣ 9).trans h9n
        have : 3 ∣ 2 := by
          have := Nat.dvd_sub hn3' h3n2
          rwa [Nat.sub_sub_self (by omega : 2 ≤ n)] at this
        exact (by decide : ¬(3 ∣ 2)) this
      · -- (3,2): 2∣n-1 and 2∣n-2 ⇒ 2∣1
        have h2n1 : 2 ∣ n - 1 := hte
        have h2n2 : 2 ∣ n - 2 := htd
        have : 2 ∣ 1 := by
          have := Nat.dvd_sub h2n1 h2n2
          rwa [show n - 1 - (n - 2) = 1 by omega] at this
        exact (by decide : ¬(2 ∣ 1)) this
      · omega -- (3,3)
    · -- d5 = 3: then d3*d4=4 ⇒ (2,2); check parities
      have h34 : d3 * d4 = 4 := by omega
      obtain ⟨rfl, rfl⟩ := factors_ge2_prod4 h3 h4 h34
      -- (2,2,3): 2∣n-3, 2∣n-2, 3∣n-1, 9∣n
      have h2n3 : 2 ∣ n - 3 := ht3
      have h2n2 : 2 ∣ n - 2 := htd
      have h2n : 2 ∣ n := by
        have : 2 ∣ (n - 2) + 2 := Nat.dvd_add h2n2 (by decide : 2 ∣ 2)
        rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at this
      have : 2 ∣ 3 := by
        have := Nat.dvd_sub h2n h2n3
        rwa [Nat.sub_sub_self hn3] at this
      exact (by decide : ¬(2 ∣ 3)) this
  · exact (by decide : ¬(4 ∣ 9)) hd1dvd
  · exact (by decide : ¬(5 ∣ 9)) hd1dvd
  · exact (by decide : ¬(6 ∣ 9)) hd1dvd
  · exact (by decide : ¬(7 ∣ 9)) hd1dvd
  · exact (by decide : ¬(8 ∣ 9)) hd1dvd
  · -- d1 = 9 ⇒ trailing = 10
    have hprod : d3 * d4 * d5 = 10 := by
      have hassoc : 9 * (d3 * d4 * d5) = 9 * d3 * d4 * d5 := by ring
      have heq' : 9 * (d3 * d4 * d5) = 90 := by
        calc 9 * (d3 * d4 * d5) = 9 * d3 * d4 * d5 := hassoc
          _ = 9 * (1 + 9) := heq
          _ = 90 := by norm_num
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) heq'
    have hmin : 8 ≤ d3 * d4 * d5 :=
      calc 8 = 2 * 2 * 2 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
    have h3le : d3 ≤ 2 := by
      by_contra! h; have : 3 ≤ d3 := by omega
      have : 12 ≤ d3 * d4 * d5 :=
        calc 12 = 3 * 2 * 2 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul this h4) h5
      omega
    have h4le : d4 ≤ 2 := by
      by_contra! h; have : 3 ≤ d4 := by omega
      have : 12 ≤ d3 * d4 * d5 :=
        calc 12 = 2 * 3 * 2 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h3 this) h5
      omega
    have h5le : d5 ≤ 2 := by
      by_contra! h; have : 3 ≤ d5 := by omega
      have : 12 ≤ d3 * d4 * d5 :=
        calc 12 = 2 * 2 * 3 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) this
      omega
    interval_cases d3 <;> interval_cases d4 <;> interval_cases d5 <;> omega

private lemma AAAA_force {R L c : ℕ} {d : ℕ → ℕ}
    (hW2 : L = R + 2) (hL6 : 6 ≤ L) (hc : 0 < c)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2 : d 2 = 1)
    (hex : ∃ j, 3 ≤ j ∧ j < L ∧ d j = 1)
    (dpos : ∀ i < L, 0 < d i)
    (hbL : (c : ℤ) + ∑ t ∈ range L,
        (if d t = 1 then ((∏ i ∈ range t, d i) : ℤ) * ((R : ℤ) - L + t) else 0) = 0) :
    c = 2 ∧ d 3 = 1 ∧ ∀ k, 4 ≤ k → k < L → 2 ≤ d k := by
  obtain ⟨j, hj3, hjL, hdj⟩ := hex
  have hcoeff (t : ℕ) : (R : ℤ) - L + t = (t : ℤ) - 2 := by rw [hW2]; omega
  set f : ℕ → ℤ := fun t =>
    if d t = 1 then ((∏ i ∈ range t, d i) : ℤ) * ((t : ℤ) - 2) else 0
  have hbL' : (c : ℤ) + ∑ t ∈ range L, f t = 0 := by
    convert hbL using 2; apply sum_congr rfl; intro t _; rw [hcoeff]
  have hf0 : f 0 = -2 := by simp [f, hd0]
  have hf1 : f 1 = -1 := by simp [f, hd1, hd0]
  have hf2 : f 2 = 0 := by simp [f, hd2]
  have hsplit : ∑ t ∈ range L, f t =
      f 0 + f 1 + f 2 + ∑ t ∈ range (L - 3), f (t + 3) := by
    have h := sum_range_add f 3 (L - 3)
    rw [show 3 + (L - 3) = L by omega] at h
    rw [h, sum_range_succ, sum_range_succ, sum_range_one]; abel
  have hN : ∑ t ∈ range (L - 3), f (t + 3) = (3 : ℤ) - (c : ℤ) := by
    have := hbL'; rw [hsplit, hf0, hf1, hf2] at this; omega
  have hnn : ∀ t < L - 3, (0 : ℤ) ≤ f (t + 3) := by
    intro t ht; dsimp [f]; split_ifs
    · exact mul_nonneg (by exact_mod_cast (Nat.zero_le _)) (by omega)
    · simp
  have hNge : (0 : ℤ) ≤ (3 : ℤ) - (c : ℤ) := by
    have := sum_nonneg (fun t ht => hnn t (mem_range.mp ht)); linarith [hN]
  have hc3 : c ≤ 3 := by omega
  have pone (t : ℕ) (ht : t < L) : (1 : ℤ) ≤ ((∏ i ∈ range t, d i) : ℤ) := by
    exact_mod_cast Nat.succ_le_of_lt (prod_pos fun i hi =>
      dpos i (lt_trans (mem_range.mp hi) ht))
  have f_add_ge (t : ℕ) (ht3 : 3 ≤ t) (htL : t < L) (hdt : d t = 1) :
      ((t : ℤ) - 2) ≤ f t := by
    dsimp [f]; rw [if_pos hdt]
    exact le_mul_of_one_le_left (by omega) (pone t htL)
  have hjmem : j - 3 ∈ range (L - 3) := mem_range.mpr (by omega)
  have hfj_le : f j ≤ (3 : ℤ) - (c : ℤ) := by
    have h1 := single_le_sum (fun t ht => hnn t (mem_range.mp ht)) hjmem
    rwa [show j - 3 + 3 = j by omega, hN] at h1
  have hj4 : j ≤ 4 := by
    have := le_trans (f_add_ge j hj3 hjL hdj) hfj_le
    omega
  -- j=4 dies
  have hj3e : j = 3 := by
    by_contra! hj
    have hj4e : j = 4 := by omega
    subst j
    -- either d3=1 or d3≥2
    by_cases hd3 : d 3 = 1
    · have hf3 : (1 : ℤ) ≤ f 3 := f_add_ge 3 (by omega) (by omega) hd3
      have hf4 : (2 : ℤ) ≤ f 4 := f_add_ge 4 (by omega) hjL hdj
      have hsum' : f 3 + f 4 ≤ ∑ t ∈ range (L - 3), f (t + 3) := by
        have hsub : ({(0 : ℕ), 1} : Finset ℕ) ⊆ range (L - 3) := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
        have hs := sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => hnn t (mem_range.mp ht)
        have hp : ∑ t ∈ ({(0 : ℕ), 1} : Finset ℕ), f (t + 3) = f 3 + f 4 := by
          rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
        linarith [hs, hp]
      linarith [hf3, hf4, hsum', hN]
    · have h3L : 3 < L := by omega
      have hp4 : 2 ≤ (∏ i ∈ range 4, d i) := by
        have h2 : 2 ≤ d 3 := by have := dpos 3 h3L; omega
        have hdiv : d 3 ∣ ∏ i ∈ range 4, d i :=
          dvd_prod_of_mem d (by decide : (3 : ℕ) ∈ range 4)
        exact h2.trans (Nat.le_of_dvd (prod_pos fun i hi => dpos i (by have := mem_range.mp hi; omega)) hdiv)
      have hf4 : (4 : ℤ) ≤ f 4 := by
        dsimp [f]; rw [if_pos hdj]
        have : (4 : ℕ) ≤ (∏ i ∈ range 4, d i) * 2 := by nlinarith
        exact_mod_cast this
      linarith [hfj_le]
  subst hj3e
  have hd3 : d 3 = 1 := hdj
  have hrest4 : ∀ k, 4 ≤ k → k < L → d k ≠ 1 := by
    intro k hk4 hkL hk1
    have hfk : (2 : ℤ) ≤ f k := by
      have := f_add_ge k (by omega) hkL hk1; omega
    have hf3 : (1 : ℤ) ≤ f 3 := f_add_ge 3 (by omega) (by omega) hd3
    have h0m : (0 : ℕ) ∈ range (L - 3) := mem_range.mpr (by omega)
    have hkm : k - 3 ∈ range (L - 3) := mem_range.mpr (by omega)
    have hsub : ({(0 : ℕ), k - 3} : Finset ℕ) ⊆ range (L - 3) := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have hs := sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => hnn t (mem_range.mp ht)
    have hne : (0 : ℕ) ≠ k - 3 := by omega
    have hpair : ∑ t ∈ ({(0 : ℕ), k - 3} : Finset ℕ), f (t + 3) = f 3 + f k := by
      rw [sum_pair hne, Nat.zero_add, Nat.sub_add_cancel (by omega : 3 ≤ k)]
    have hsum' : f 3 + f k ≤ ∑ t ∈ range (L - 3), f (t + 3) := by linarith [hs, hpair]
    linarith [hf3, hfk, hsum', hN]
  have hc2 : c = 2 := by
    have hf3eq : f 3 = 1 := by
      dsimp [f]; rw [if_pos hd3]
      simp [prod_range_succ, hd0, hd1, hd2]
    have honly : ∑ t ∈ range (L - 3), f (t + 3) = f 3 := by
      have h0 : (0 : ℕ) ∈ range (L - 3) := mem_range.mpr (by omega)
      have hrest0 : ∑ t ∈ range (L - 3) \ {0}, f (t + 3) = 0 := by
        apply sum_eq_zero; intro t ht
        have htL : t + 3 < L := by
          have := mem_range.mp (mem_sdiff.mp ht).1; omega
        have ht0 : t ≠ 0 := by simpa using (mem_sdiff.mp ht).2
        have hk : 4 ≤ t + 3 := by omega
        dsimp [f]; simp [hrest4 (t + 3) hk htL]
      rw [← sum_sdiff (singleton_subset_iff.mpr h0), sum_singleton, hrest0, zero_add]
    have := hN; rw [honly, hf3eq] at this; omega
  exact ⟨hc2, hd3, fun k hk4 hkL => by have := hrest4 k hk4 hkL; have := dpos k hkL; omega⟩

private lemma AAAA_word_false {R L c n : ℕ} {d : ℕ → ℕ}
    (hW2 : L = R + 2) (hL6 : 6 ≤ L) (hc : 0 < c)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2 : d 2 = 1)
    (hex : ∃ j, 3 ≤ j ∧ j < L ∧ d j = 1)
    (dpos : ∀ i < L, 0 < d i)
    (hbL : (c : ℤ) + ∑ t ∈ range L,
        (if d t = 1 then ((∏ i ∈ range t, d i) : ℤ) * ((R : ℤ) - L + t) else 0) = 0)
    (hdvd : (∏ t ∈ range L, d t) ∣
      (∑ t ∈ range L, if d t = 1 then (∏ i ∈ range t, d i) else 0) * n)
    (hn : 2 ≤ n)
    (htd : d (L - 2) ∣ n - 2) (hte : d (L - 1) ∣ n - 1) : False := by
  obtain ⟨hc2, hd3, hrest⟩ := AAAA_force hW2 hL6 hc hd0 hd1 hd2 hex dpos hbL
  have hs4 : (∑ t ∈ range L, if d t = 1 then (∏ i ∈ range t, d i) else 0) = 4 := by
    have hsub : ({0, 1, 2, 3} : Finset ℕ) ⊆ range L := by
      intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl
        <;> exact mem_range.mpr (by omega)
    have hunion : ({0, 1, 2, 3} : Finset ℕ) ∪ (range L \ {0, 1, 2, 3}) = range L :=
      union_sdiff_of_subset hsub
    rw [← hunion, sum_union (disjoint_sdiff)]
    have h0123 : ∑ t ∈ ({0, 1, 2, 3} : Finset ℕ),
        (if d t = 1 then (∏ i ∈ range t, d i) else 0) = 4 := by
      rw [sum_insert (by decide : (0 : ℕ) ∉ {1, 2, 3}),
        sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), sum_singleton]
      simp [hd0, hd1, hd2, hd3, prod_range_succ]
    have hdiff : ∑ t ∈ range L \ {0, 1, 2, 3},
        (if d t = 1 then (∏ i ∈ range t, d i) else 0) = 0 := by
      apply sum_eq_zero; intro t ht
      have htL := mem_range.mp (mem_sdiff.mp ht).1
      have hne : t ∉ ({0, 1, 2, 3} : Finset ℕ) := (mem_sdiff.mp ht).2
      have : 4 ≤ t := by simp [mem_insert, mem_singleton] at hne; omega
      have hne1 : d t ≠ 1 := by have := hrest t this htL; omega
      simp [hne1]
    rw [h0123, hdiff, add_zero]
  set P := ∏ t ∈ range L, d t
  set Q := ∏ t ∈ range (L - 2), d t
  have hP : P = Q * d (L - 2) * d (L - 1) := by
    dsimp [P, Q]
    have h1 : (∏ j ∈ range L, d j) = (∏ j ∈ range (L - 1), d j) * d (L - 1) := by
      rw [← prod_range_succ, show L - 1 + 1 = L by omega]
    have h2 : (∏ j ∈ range (L - 1), d j) = (∏ j ∈ range (L - 2), d j) * d (L - 2) := by
      rw [← prod_range_succ, show L - 2 + 1 = L - 1 by omega]
    rw [h1, h2, mul_assoc]
  exact four_trailing (n := n) (p := P) (q := Q) (d := d (L - 2)) (e := d (L - 1)) (s := 4)
    hn (hrest (L - 2) (by omega) (by omega)) (hrest (L - 1) (by omega) (by omega))
    htd hte hP rfl (by simpa [hs4, P] using hdvd)

/-- AA + d2≥2 + late add: Nonneg forces k=3, d2=2, c=1, no further adds. -/
private lemma d2ne_force {R L c : ℕ} {d : ℕ → ℕ}
    (hW2 : L = R + 2) (hL6 : 6 ≤ L) (hc : 0 < c)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2ne : d 2 ≠ 1)
    (hex : ∃ k, 3 ≤ k ∧ k < L ∧ d k = 1)
    (dpos : ∀ i < L, 0 < d i)
    (hbL : (c : ℤ) + ∑ t ∈ range L,
        (if d t = 1 then ((∏ i ∈ range t, d i) : ℤ) * ((R : ℤ) - L + t) else 0) = 0) :
    c = 1 ∧ d 2 = 2 ∧ d 3 = 1 ∧ ∀ k, 4 ≤ k → k < L → 2 ≤ d k := by
  obtain ⟨k, hk3, hkL, hdk⟩ := hex
  have hcoeff (t : ℕ) : (R : ℤ) - L + t = (t : ℤ) - 2 := by rw [hW2]; omega
  set f : ℕ → ℤ := fun t =>
    if d t = 1 then ((∏ i ∈ range t, d i) : ℤ) * ((t : ℤ) - 2) else 0
  have hbL' : (c : ℤ) + ∑ t ∈ range L, f t = 0 := by
    convert hbL using 2; apply sum_congr rfl; intro t _; rw [hcoeff]
  have hf0 : f 0 = -2 := by simp [f, hd0]
  have hf1 : f 1 = -1 := by simp [f, hd1, hd0]
  have hf2 : f 2 = 0 := by simp [f, hd2ne]
  have hd2ge : 2 ≤ d 2 := by have := dpos 2 (by omega); omega
  have hsplit : ∑ t ∈ range L, f t =
      f 0 + f 1 + f 2 + ∑ t ∈ range (L - 3), f (t + 3) := by
    have h := sum_range_add f 3 (L - 3)
    rw [show 3 + (L - 3) = L by omega] at h
    rw [h, sum_range_succ, sum_range_succ, sum_range_one]; abel
  have hN : ∑ t ∈ range (L - 3), f (t + 3) = (3 : ℤ) - (c : ℤ) := by
    have := hbL'; rw [hsplit, hf0, hf1, hf2] at this; omega
  have hnn : ∀ t < L - 3, (0 : ℤ) ≤ f (t + 3) := by
    intro t ht; dsimp [f]; split_ifs
    · exact mul_nonneg (by exact_mod_cast (Nat.zero_le _)) (by omega)
    · simp
  have hNge : (0 : ℤ) ≤ (3 : ℤ) - (c : ℤ) := by
    have := sum_nonneg (fun t ht => hnn t (mem_range.mp ht)); linarith [hN]
  have hc3 : c ≤ 3 := by omega
  have pone (t : ℕ) (ht : t < L) : (1 : ℤ) ≤ ((∏ i ∈ range t, d i) : ℤ) := by
    exact_mod_cast Nat.succ_le_of_lt (prod_pos fun i hi =>
      dpos i (lt_trans (mem_range.mp hi) ht))
  have pk_ge (t : ℕ) (ht3 : 3 ≤ t) (htL : t < L) :
      (2 : ℕ) ≤ ∏ i ∈ range t, d i := by
    have hdiv : d 2 ∣ ∏ i ∈ range t, d i := dvd_prod_of_mem d (mem_range.mpr (by omega))
    exact hd2ge.trans (Nat.le_of_dvd (prod_pos fun i hi =>
      dpos i (lt_trans (mem_range.mp hi) htL)) hdiv)
  have f_add_ge (t : ℕ) (ht3 : 3 ≤ t) (htL : t < L) (hdt : d t = 1) :
      (2 : ℤ) * ((t : ℤ) - 2) ≤ f t := by
    dsimp [f]; rw [if_pos hdt]
    have hmul : (2 : ℕ) * (t - 2) ≤ (∏ i ∈ range t, d i) * (t - 2) :=
      Nat.mul_le_mul_right _ (pk_ge t ht3 htL)
    have hcast : ((t : ℤ) - 2) = ((t - 2 : ℕ) : ℤ) := by omega
    rw [hcast]
    exact_mod_cast hmul
  have hkmem : k - 3 ∈ range (L - 3) := mem_range.mpr (by omega)
  have hfk_le : f k ≤ (3 : ℤ) - (c : ℤ) := by
    have h1 := single_le_sum (fun t ht => hnn t (mem_range.mp ht)) hkmem
    rwa [show k - 3 + 3 = k by omega, hN] at h1
  -- k ≥ 4 dies: f_k ≥ 2*(k-2) ≥ 4 > budget ≤ 2
  have hk3e : k = 3 := by
    by_contra! hk
    have hk4 : 4 ≤ k := by omega
    have hge : (2 : ℤ) * ((k : ℤ) - 2) ≤ f k := f_add_ge k (by omega) hkL hdk
    have h4 : (4 : ℤ) ≤ (2 : ℤ) * ((k : ℤ) - 2) := by omega
    linarith [hfk_le, hge, h4]
  subst hk3e
  have hd3 : d 3 = 1 := hdk
  -- force d2 = 2 and c = 1 from f3 = d2
  have hf3 : f 3 = (d 2 : ℤ) := by
    dsimp [f]; rw [if_pos hd3]
    simp [prod_range_succ, hd0, hd1]
  have hbud : (d 2 : ℤ) ≤ (3 : ℤ) - (c : ℤ) := by
    have := hfk_le; rwa [hf3] at this
  have hd2e : d 2 = 2 := by
    have hle : d 2 ≤ 3 - c := by exact_mod_cast hbud
    omega
  have hc1 : c = 1 := by
    -- d2=2 ≤ 3-c and c≥1 ⇒ c=1
    omega
  -- no further adds
  have hrest4 : ∀ t, 4 ≤ t → t < L → d t ≠ 1 := by
    intro t ht4 htL ht1
    have hge : (2 : ℤ) * ((t : ℤ) - 2) ≤ f t := f_add_ge t (by omega) htL ht1
    have h4 : (4 : ℤ) ≤ (2 : ℤ) * ((t : ℤ) - 2) := by omega
    have hft : (4 : ℤ) ≤ f t := by linarith
    have hf3' : f 3 = (2 : ℤ) := by rw [hf3, hd2e]; norm_cast
    have h0m : (0 : ℕ) ∈ range (L - 3) := mem_range.mpr (by omega)
    have htm : t - 3 ∈ range (L - 3) := mem_range.mpr (by omega)
    have hsub : ({(0 : ℕ), t - 3} : Finset ℕ) ⊆ range (L - 3) := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have hs := sum_le_sum_of_subset_of_nonneg hsub fun u hu _ => hnn u (mem_range.mp hu)
    have hne : (0 : ℕ) ≠ t - 3 := by omega
    have hpair : ∑ u ∈ ({(0 : ℕ), t - 3} : Finset ℕ), f (u + 3) = f 3 + f t := by
      rw [sum_pair hne, Nat.zero_add, Nat.sub_add_cancel (by omega : 3 ≤ t)]
    have hsum' : f 3 + f t ≤ ∑ u ∈ range (L - 3), f (u + 3) := by linarith [hs, hpair]
    have hNb : ∑ u ∈ range (L - 3), f (u + 3) = (2 : ℤ) := by
      rw [hN, hc1]; norm_num
    linarith [hf3', hft, hsum', hNb]
  exact ⟨hc1, hd2e, hd3, fun t ht4 htL => by
    have := hrest4 t ht4 htL; have := dpos t htL; omega⟩

private lemma d2ne_word_false {R L c n : ℕ} {d : ℕ → ℕ}
    (hW2 : L = R + 2) (hL6 : 6 ≤ L) (hc : 0 < c)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2ne : d 2 ≠ 1)
    (hex : ∃ k, 3 ≤ k ∧ k < L ∧ d k = 1)
    (dpos : ∀ i < L, 0 < d i)
    (hbL : (c : ℤ) + ∑ t ∈ range L,
        (if d t = 1 then ((∏ i ∈ range t, d i) : ℤ) * ((R : ℤ) - L + t) else 0) = 0)
    (hdvd : (∏ t ∈ range L, d t) ∣
      (∑ t ∈ range L, if d t = 1 then (∏ i ∈ range t, d i) else 0) * n)
    (hn : 2 ≤ n)
    (htd : d (L - 2) ∣ n - 2) (hte : d (L - 1) ∣ n - 1) : False := by
  obtain ⟨hc1, hd2e, hd3, hrest⟩ := d2ne_force hW2 hL6 hc hd0 hd1 hd2ne hex dpos hbL
  have hs4 : (∑ t ∈ range L, if d t = 1 then (∏ i ∈ range t, d i) else 0) = 4 := by
    have hsub : ({0, 1, 3} : Finset ℕ) ⊆ range L := by
      intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
        <;> exact mem_range.mpr (by omega)
    have hunion : ({0, 1, 3} : Finset ℕ) ∪ (range L \ {0, 1, 3}) = range L :=
      union_sdiff_of_subset hsub
    rw [← hunion, sum_union (disjoint_sdiff)]
    have h013 : ∑ t ∈ ({0, 1, 3} : Finset ℕ),
        (if d t = 1 then (∏ i ∈ range t, d i) else 0) = 4 := by
      rw [sum_insert (by decide : (0 : ℕ) ∉ ({1, 3} : Finset ℕ)),
        sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)), sum_singleton]
      simp [hd0, hd1, hd3, hd2e, prod_range_succ]
    have hdiff : ∑ t ∈ range L \ {0, 1, 3},
        (if d t = 1 then (∏ i ∈ range t, d i) else 0) = 0 := by
      apply sum_eq_zero; intro t ht
      have htL := mem_range.mp (mem_sdiff.mp ht).1
      have hne : t ∉ ({0, 1, 3} : Finset ℕ) := (mem_sdiff.mp ht).2
      by_cases ht2 : t = 2
      · subst t; simp [hd2ne]
      · have : 4 ≤ t := by simp [mem_insert, mem_singleton] at hne; omega
        have hne1 : d t ≠ 1 := by have := hrest t this htL; omega
        simp [hne1]
    rw [h013, hdiff, add_zero]
  set P := ∏ t ∈ range L, d t
  set Q := ∏ t ∈ range (L - 2), d t
  have hP : P = Q * d (L - 2) * d (L - 1) := by
    dsimp [P, Q]
    have h1 : (∏ j ∈ range L, d j) = (∏ j ∈ range (L - 1), d j) * d (L - 1) := by
      rw [← prod_range_succ, show L - 1 + 1 = L by omega]
    have h2 : (∏ j ∈ range (L - 1), d j) = (∏ j ∈ range (L - 2), d j) * d (L - 2) := by
      rw [← prod_range_succ, show L - 2 + 1 = L - 1 by omega]
    rw [h1, h2, mul_assoc]
  exact four_trailing (n := n) (p := P) (q := Q) (d := d (L - 2)) (e := d (L - 1)) (s := 4)
    hn (hrest (L - 2) (by omega) (by omega)) (hrest (L - 1) (by omega) (by omega))
    htd hte hP rfl (by simpa [hs4, P] using hdvd)

/-- Pure AAAA (adds only at 0,1,2,3): product ≥ 2^{L-4}. -/
private lemma aaaa3_prod_bound {L : ℕ} {d : ℕ → ℕ}
    (hL : 4 ≤ L)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2 : d 2 = 1) (hd3 : d 3 = 1)
    (hrest : ∀ t, 4 ≤ t → t < L → 2 ≤ d t) :
    2 ^ (L - 4) ≤ ∏ t ∈ range L, d t := by
  have aux : ∀ m, 4 ≤ m → m ≤ L → 2 ^ (m - 4) ≤ ∏ t ∈ range m, d t := by
    intro m hm4 hmL
    induction m, hm4 using Nat.le_induction with
    | base =>
      change 2 ^ 0 ≤ _
      simp [prod_range_succ, hd0, hd1, hd2, hd3]
    | succ m hm4 ih =>
      have ihm := ih (by omega)
      rw [prod_range_succ, show 2 ^ (m + 1 - 4) = 2 ^ (m - 4) * 2 by
        rw [show m + 1 - 4 = m - 4 + 1 by omega, pow_succ]]
      exact Nat.mul_le_mul ihm (hrest m (by omega) (by omega))
  exact aux L hL le_rfl

private lemma four_mul_T_lt_pow {T : ℕ} (h : 12 ≤ T) : T * 4 < 2 ^ (T - 6) := by
  induction T, h using Nat.le_induction with
  | base => norm_num
  | succ T hT ih =>
    rw [show T + 1 - 6 = T - 6 + 1 by omega, pow_succ]
    omega

/-- AAAA with adds only at 0..3, L=T-2, s=4: dies for T≥12 by power, or S=1 by trailing. -/
private lemma aaaa3_power_false {T L S n : ℕ} {d : ℕ → ℕ}
    (hT : 12 ≤ T) (hL : L = T - 2) (hS : 0 < S) (hL4 : 6 ≤ L)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2 : d 2 = 1) (hd3 : d 3 = 1)
    (hrest : ∀ t, 4 ≤ t → t < L → 2 ≤ d t)
    (heq : T * 4 = (∏ t ∈ range L, d t) * S)
    (hdvd : (∏ t ∈ range L, d t) ∣ 4 * n)
    (hn : 2 ≤ n)
    (htd : d (L - 2) ∣ n - 2) (hte : d (L - 1) ∣ n - 1) : False := by
  by_cases hS2 : 2 ≤ S
  · have hp := aaaa3_prod_bound (by omega) hd0 hd1 hd2 hd3 hrest
    have hge : 2 ^ (L - 4) * 2 ≤ T * 4 := by
      have := Nat.mul_le_mul hp hS2
      exact this.trans (le_of_eq heq.symm)
    rw [show L - 4 = T - 6 by omega] at hge
    have : 2 ^ (T - 6) ≤ T * 2 := by omega
    exact absurd this (not_le_of_gt (by
      have h := four_mul_T_lt_pow hT
      -- T*4 < 2^{T-6} ⇒ T*2 < 2^{T-6}
      omega))
  · have hS1 : S = 1 := by omega
    subst S
    set P := ∏ t ∈ range L, d t
    set Q := ∏ t ∈ range (L - 2), d t
    have hP : P = Q * d (L - 2) * d (L - 1) := by
      dsimp [P, Q]
      have h1 := prod_range_succ d (L - 1)
      have h2 := prod_range_succ d (L - 2)
      simp only [show L - 1 + 1 = L by omega, show L - 2 + 1 = L - 1 by omega] at h1 h2
      rw [h1, h2, mul_assoc]
    exact four_trailing (n := n) (p := P) (q := Q) (d := d (L - 2)) (e := d (L - 1)) (s := 4)
      hn (hrest (L - 2) (by omega) (by omega)) (hrest (L - 1) (by omega) (by omega))
      htd hte hP rfl (by simpa [P] using hdvd)

private lemma factors_ge2_ne18 {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : a * b * c = 18) : False := by
  have hale : a ≤ 4 := by
    by_contra! h'; have : 5 ≤ a := by omega
    have : 20 ≤ a * b * c :=
      calc 20 = 5 * 2 * 2 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul this hb) hc
    omega
  have hble : b ≤ 4 := by
    by_contra! h'; have : 5 ≤ b := by omega
    have : 20 ≤ a * b * c :=
      calc 20 = 2 * 5 * 2 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul ha this) hc
    omega
  have hcle : c ≤ 4 := by
    by_contra! h'; have : 5 ≤ c := by omega
    have : 20 ≤ a * b * c :=
      calc 20 = 2 * 2 * 5 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul ha hb) this
    omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at h

private lemma factors_ge2_ne12 {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : a * b * c = 12) : False := by
  have hale : a ≤ 3 := by
    by_contra! h'; have : 4 ≤ a := by omega
    have : 16 ≤ a * b * c :=
      calc 16 = 4 * 2 * 2 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul this hb) hc
    omega
  have hble : b ≤ 3 := by
    by_contra! h'; have : 4 ≤ b := by omega
    have : 16 ≤ a * b * c :=
      calc 16 = 2 * 4 * 2 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul ha this) hc
    omega
  have hcle : c ≤ 3 := by
    by_contra! h'; have : 4 ≤ c := by omega
    have : 16 ≤ a * b * c :=
      calc 16 = 2 * 2 * 4 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul ha hb) this
    omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at h

/-- Pure AAAA, L=T-2, S≥2, T∈{9,10,11}. -/
private lemma aaaa3_S2_smallT_false {T L S : ℕ} {d : ℕ → ℕ}
    (hT9 : 9 ≤ T) (hT12 : T < 12) (hL : L = T - 2) (hS : 2 ≤ S)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hd2 : d 2 = 1) (hd3 : d 3 = 1)
    (hrest : ∀ t, 4 ≤ t → t < L → 2 ≤ d t)
    (heq : T * 4 = (∏ t ∈ range L, d t) * S) : False := by
  have hp := aaaa3_prod_bound (by omega) hd0 hd1 hd2 hd3 hrest
  have hge : 2 ^ (L - 4) * 2 ≤ T * 4 := by
    have := Nat.mul_le_mul hp hS
    exact this.trans (le_of_eq heq.symm)
  have hLT : L - 4 = T - 6 := by omega
  rw [hLT] at hge
  rcases lt_trichotomy T 10 with hT | hT | hT
  · have : T = 9 := by omega
    subst T
    have hL7 : L = 7 := by omega
    subst L
    have hd4 : 2 ≤ d 4 := hrest 4 (by omega) (by omega)
    have hd5 : 2 ≤ d 5 := hrest 5 (by omega) (by omega)
    have hd6 : 2 ≤ d 6 := hrest 6 (by omega) (by omega)
    have hP : (∏ t ∈ range 7, d t) = d 4 * d 5 * d 6 := by
      simp [prod_range_succ, hd0, hd1, hd2, hd3]
    have hPS : (d 4 * d 5 * d 6) * S = 36 := by
      have heq' : 9 * 4 = (∏ t ∈ range 7, d t) * S := heq
      rw [hP] at heq'; omega
    have hp8 : 8 ≤ d 4 * d 5 * d 6 :=
      calc 8 = 2 * 2 * 2 := by norm_num
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hd4 hd5) hd6
    have hSle : S ≤ 4 := by
      have : 8 * S ≤ (d 4 * d 5 * d 6) * S := Nat.mul_le_mul_right S hp8; omega
    interval_cases S
    · exact factors_ge2_ne18 hd4 hd5 hd6 (by omega)
    · exact factors_ge2_ne12 hd4 hd5 hd6 (by omega)
    · exact T9_AAA_S1_false hd4 hd5 hd6 (by omega)
  · subst T
    have hL8 : L = 8 := by omega
    subst L
    have hp16 : 16 ≤ ∏ t ∈ range 8, d t := by
      change 2 ^ 4 ≤ _ at hp; exact hp
    have hPS : (∏ t ∈ range 8, d t) * S = 40 := by
      have heq' : 10 * 4 = (∏ t ∈ range 8, d t) * S := heq
      omega
    have hSe : S = 2 := by
      have : S ≤ 2 := by
        have : 16 * S ≤ (∏ t ∈ range 8, d t) * S := Nat.mul_le_mul_right S hp16; omega
      omega
    subst S
    have hd4 : 2 ≤ d 4 := hrest 4 (by omega) (by omega)
    have hd5 : 2 ≤ d 5 := hrest 5 (by omega) (by omega)
    have hd6 : 2 ≤ d 6 := hrest 6 (by omega) (by omega)
    have hd7 : 2 ≤ d 7 := hrest 7 (by omega) (by omega)
    have hP : (∏ t ∈ range 8, d t) = d 4 * d 5 * d 6 * d 7 := by
      simp [prod_range_succ, hd0, hd1, hd2, hd3]
    have hprod : d 4 * d 5 * d 6 * d 7 = 20 := by
      have : (∏ t ∈ range 8, d t) = 20 := by omega
      rw [hP] at this; exact this
    by_cases hall : d 4 = 2 ∧ d 5 = 2 ∧ d 6 = 2 ∧ d 7 = 2
    · omega
    · have hne : d 4 ≠ 2 ∨ d 5 ≠ 2 ∨ d 6 ≠ 2 ∨ d 7 ≠ 2 := by tauto
      rcases hne with h4 | h5 | h6 | h7
      · have : 3 ≤ d 4 := by omega
        have : 24 ≤ d 4 * d 5 * d 6 * d 7 :=
          calc 24 = 3 * 2 * 2 * 2 := by norm_num
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul this hd5) hd6) hd7
        omega
      · have : 3 ≤ d 5 := by omega
        have : 24 ≤ d 4 * d 5 * d 6 * d 7 :=
          calc 24 = 2 * 3 * 2 * 2 := by norm_num
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd4 this) hd6) hd7
        omega
      · have : 3 ≤ d 6 := by omega
        have : 24 ≤ d 4 * d 5 * d 6 * d 7 :=
          calc 24 = 2 * 2 * 3 * 2 := by norm_num
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd4 hd5) this) hd7
        omega
      · have : 3 ≤ d 7 := by omega
        have : 24 ≤ d 4 * d 5 * d 6 * d 7 :=
          calc 24 = 2 * 2 * 2 * 3 := by norm_num
            _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd4 hd5) hd6) this
        omega
  · have : T = 11 := by omega
    subst T
    change 2 ^ 5 * 2 ≤ 11 * 4 at hge
    norm_num at hge

end FlatRun

open FlatRun OMA.S_oeis_a262922 Finset

private theorem few_branch
    {R u T N : ℕ}
    (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T) (hspace : R + 3 ≤ T)
    (tail : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T))
    (hex : ∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1 + T) = sequence R u (n - 1))
    (few : ∀ n m l : ℕ, N ≤ n → N ≤ m → N ≤ l →
      n % T ≠ m % T → n % T ≠ l % T → m % T ≠ l % T →
      (sequence R u n).gcd (n + 2) = 1 ∨ (sequence R u m).gcd (m + 2) = 1 ∨
        (sequence R u l).gcd (l + 2) = 1) : False := by
  obtain ⟨n0, hn0, hflat_n, hflat_pred⟩ := hex
  cases n0 with
  | zero => omega
  | succ pred =>
    simp only [Nat.add_sub_cancel] at hn0 hflat_n hflat_pred
    set x := pred + T with hx_def
    have hxN : N ≤ x := by rw [hx_def]; omega
    have hxN' : N ≤ x - 1 := by rw [hx_def]; omega
    have hxpos : 0 < x := by rw [hx_def]; omega
    have hx_flat : sequence R u (x + T) = sequence R u x := by
      have h1 : sequence R u (pred + 1 * T) = sequence R u pred :=
        flat_const (tail := tail) (x := pred) (by omega) hflat_pred 1
      have h2 : sequence R u (pred + 2 * T) = sequence R u pred :=
        flat_const (tail := tail) (x := pred) (by omega) hflat_pred 2
      simp only [Nat.one_mul] at h1
      rw [hx_def, show pred + T + T = pred + 2 * T by omega, h2, h1.symm]
    have hx1_flat : sequence R u (x + 1 + T) = sequence R u (x + 1) := by
      have h1 : sequence R u (pred + 1 + 1 * T) = sequence R u (pred + 1) :=
        flat_const (tail := tail) (x := pred + 1) (by omega) hflat_n 1
      have h2 : sequence R u (pred + 1 + 2 * T) = sequence R u (pred + 1) :=
        flat_const (tail := tail) (x := pred + 1) (by omega) hflat_n 2
      simp only [Nat.one_mul] at h1
      rw [hx_def, show pred + T + 1 = pred + 1 + T by omega,
        show pred + 1 + T + T = pred + 1 + 2 * T by omega, h2, h1.symm]
    have hdiv_x := consecutive_flat_div hu hT hxN (by omega) tail hx_flat hx1_flat
    have hx1N : N ≤ x - 1 + 1 := by omega
    rcases shape_dichotomy hu hT hxpos hxN' hxN tail hx_flat with hreset | hpre_flat
    · have hw := reset_dividing (x := x - 1) hxN' hreset.1
        (by simpa [Nat.sub_add_cancel hxpos] using hx_flat)
      obtain ⟨_h8, htwo⟩ := pattern (x := x - 1) (by omega) hxN' hw few
      subst T
      have hpat := htwo x hxN hdiv_x.1
      have hne0 : x % 8 ≠ (x - 1) % 8 := by omega
      have hne4 : x % 8 ≠ ((x - 1) + 4) % 8 := by omega
      exact hpat.elim hne0 hne4
    · have hx_flat' : sequence R u (x - 1 + 1 + T) = sequence R u (x - 1 + 1) := by
        simpa [Nat.sub_add_cancel hxpos] using hx_flat
      have hdiv_pred := consecutive_flat_div hu hT hxN' hx1N tail hpre_flat hx_flat'
      have hdiv_x' : g R u (x - 1 + 1) ≠ 1 := by
        simpa [Nat.sub_add_cancel hxpos] using hdiv_x.1
      exact consecutive_div_contra (by omega) hxN' hx1N hdiv_pred.1 hdiv_x' few

/-- Many-branch close for j=1 leave segment with W=2 AA word. -/
private theorem aa_segment_false {R u q T L c S : ℕ} {d : ℕ → ℕ}
    (hR : 4 ≤ R) (hT8 : 8 ≤ T) (hc : 0 < c) (hS : 0 < S)
    (hL : L = T - 2) (hW2 : L = R + 2)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1)
    (hlate : ∀ k, 2 ≤ k → k < L → d k ≠ 1)
    (hstart : ∀ k, sequence R u (q + k * T) = c)
    (hgcd : ∀ i < L, ∀ k,
      (sequence R u (q + k * T + i)).gcd (q + k * T + i + 2) = d i)
    (hreset : ∀ k, T * sequence R u (q + k * T + L) =
      S * (q + k * T + L + 2)) : False := by
  obtain ⟨heq, hdvd, hbL⟩ := segment_equations (R := R) (u := u) (q := q)
    (T := T) (L := L) (c := c) (S := S) (d := d) (by omega) hc hS hstart hgcd hreset
  obtain ⟨hc3, hs2⟩ := W2_AA (R := R) (L := L) (c := c) (d := d)
    hW2 (by omega) hd0 hd1 hlate hbL
  have hrest : ∀ k, 2 ≤ k → k < L → 2 ≤ d k := by
    intro k hk2 hkL
    have hne := hlate k hk2 hkL
    have hpos : 0 < d k := by
      rw [← hgcd k hkL 0]; exact Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  have heq2 : T * 2 = (∏ j ∈ range L, d j) * S := by
    simpa [hs2] using heq
  have hdvd2 : (∏ j ∈ range L, d j) ∣ 2 * (q + L + 2) := by
    simpa [hs2] using hdvd
  have htd : d (L - 2) ∣ (q + L + 2) - 2 := by
    have h := hgcd (L - 2) (by omega) 0
    have : d (L - 2) ∣ q + 0 * T + (L - 2) + 2 := by
      rw [← h]; exact Nat.gcd_dvd_right _ _
    convert this using 1 <;> omega
  have hte : d (L - 1) ∣ (q + L + 2) - 1 := by
    have h := hgcd (L - 1) (by omega) 0
    have : d (L - 1) ∣ q + 0 * T + (L - 1) + 2 := by
      rw [← h]; exact Nat.gcd_dvd_right _ _
    convert this using 1 <;> omega
  exact aa_power_false (T := T) (L := L) (S := S) (n := q + L + 2)
    hT8 (Nat.succ_le_of_lt hS) hL (by omega) hd0 hd1 hrest heq2 hdvd2
    (by omega) htd hte

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a262922_R2_H2_R2_H1_R1.H3 := by
  intro R u T N hR hu hT hspace hexp tail hflatExist uniq hex
  by_cases hthree : ∃ n m l : ℕ, N ≤ n ∧ N ≤ m ∧ N ≤ l ∧
      n % T ≠ m % T ∧ n % T ≠ l % T ∧ m % T ≠ l % T ∧
      (sequence R u n).gcd (n + 2) ≠ 1 ∧ (sequence R u m).gcd (m + 2) ≠ 1 ∧
        (sequence R u l).gcd (l + 2) ≠ 1
  · -- many branch
    obtain ⟨n0, hn0, hflat_n, hflat_pred⟩ := hex
    cases n0 with
    | zero => omega
    | succ pred =>
      simp only [Nat.add_sub_cancel] at hn0 hflat_n hflat_pred
      set x := pred + T with hx_def
      have hxN : N ≤ x := by rw [hx_def]; omega
      have hxN' : N ≤ x - 1 := by rw [hx_def]; omega
      have hxpos : 0 < x := by rw [hx_def]; omega
      have hx_flat : sequence R u (x + T) = sequence R u x := by
        have h1 := flat_const (tail := tail) (x := pred) (by omega) hflat_pred 1
        have h2 := flat_const (tail := tail) (x := pred) (by omega) hflat_pred 2
        simp only [Nat.one_mul] at h1
        rw [hx_def, show pred + T + T = pred + 2 * T by omega, h2, h1.symm]
      have hx1_flat : sequence R u (x + 1 + T) = sequence R u (x + 1) := by
        have h1 := flat_const (tail := tail) (x := pred + 1) (by omega) hflat_n 1
        have h2 := flat_const (tail := tail) (x := pred + 1) (by omega) hflat_n 2
        simp only [Nat.one_mul] at h1
        rw [hx_def, show pred + T + 1 = pred + 1 + T by omega,
          show pred + 1 + T + T = pred + 1 + 2 * T by omega, h2, h1.symm]
      rcases shape_dichotomy hu hT hxpos hxN' hxN tail hx_flat with hreset | hpre_flat
      · have hposS : 0 < sequence R u (x - 1 + T) - sequence R u (x - 1) :=
          Nat.sub_pos_of_lt hreset.1
        have hx0 : sequence R u (x + T) - sequence R u x = 0 := by omega
        have hxreset :
            0 < sequence R u (x - 1 + T) - sequence R u (x - 1) ∧
            sequence R u (x - 1 + 1 + T) - sequence R u (x - 1 + 1) = 0 :=
          ⟨hposS, by simpa [Nat.sub_add_cancel hxpos] using hx0⟩
        have hyreset :
            0 < sequence R u (x - 1 + T + T) - sequence R u (x - 1 + T) ∧
            sequence R u (x - 1 + T + 1 + T) - sequence R u (x - 1 + T + 1) = 0 := by
          have h1 := affine (tail := tail) hxN' 1
          have h2 := affine (tail := tail) hxN' 2
          simp only [Nat.one_mul] at h1
          have hidx : x - 1 + T + T = x - 1 + 2 * T := by omega
          have hdiff :
              sequence R u (x - 1 + T + T) - sequence R u (x - 1 + T) =
                sequence R u (x - 1 + T) - sequence R u (x - 1) := by
            rw [hidx, h2, h1]; omega
          have hf1 := flat_const (tail := tail) (x := x) hxN hx_flat 1
          have hf2 := flat_const (tail := tail) (x := x) hxN hx_flat 2
          simp only [Nat.one_mul] at hf1
          refine ⟨by rwa [hdiff], ?_⟩
          have hxTT : sequence R u (x + T + T) = sequence R u (x + T) := by
            rw [show x + T + T = x + 2 * T by omega, hf2, ← hf1]
          simpa [Nat.sub_add_cancel hxpos, Nat.add_assoc,
            show x - 1 + T + 1 = x + T by omega] using
            (show sequence R u (x + T + T) - sequence R u (x + T) = 0 by omega)
        have hbetween : ∀ z, x - 1 < z → z < x - 1 + T →
            ¬ (0 < sequence R u (z + T) - sequence R u z ∧
                sequence R u (z + 1 + T) - sequence R u (z + 1) = 0) := by
          intro z hz1 hz2 hr
          have hlt := Nat.lt_of_sub_pos hr.1
          have step (k : ℕ) :
              sequence R u (z + 1) + k *
                  (sequence R u (z + 1 + T) - sequence R u (z + 1)) =
                if (sequence R u z + k *
                      (sequence R u (z + T) - sequence R u z)).gcd
                    (z + 2 + k * T) = 1
                then sequence R u z + k *
                    (sequence R u (z + T) - sequence R u z) + (z + 2 + k * T) + R
                else (sequence R u z + k *
                      (sequence R u (z + T) - sequence R u z)) /
                    (sequence R u z + k *
                      (sequence R u (z + T) - sequence R u z)).gcd
                      (z + 2 + k * T) := by
            have L1 := affine (tail := tail) (by omega : N ≤ z) k
            have L2 := affine (tail := tail) (by omega : N ≤ z + 1) k
            rw [← L1, ← L2, show z + 1 + k * T = z + k * T + 1 by omega,
              show z + 2 + k * T = z + k * T + 2 by omega]
            exact OMA.S_oeis_a262922.sequence.eq_2 R u _
          have hprop : T * sequence R u z =
              (sequence R u (z + T) - sequence R u z) * (z + 2) := by
            rcases A262922.affine_lane_gcd_or_reset (T := T) (pos hu (z + 1))
                (by omega) step with ⟨gg, hg⟩ | ⟨_, -, heq⟩
            · exfalso
              have hg0 : (sequence R u z).gcd (z + 2) = gg := by
                simpa [Nat.zero_mul, Nat.add_zero] using hg 0
              have hg1 : (sequence R u z +
                    (sequence R u (z + T) - sequence R u z)).gcd (z + 2 + T) = gg := by
                simpa [Nat.one_mul] using hg 1
              have hst0 := by simpa [Nat.zero_mul, Nat.add_zero, Nat.mul_zero, hr.2] using step 0
              have hst1 := by simpa [Nat.one_mul, Nat.add_zero, Nat.mul_zero, hr.2] using step 1
              by_cases hg1' : gg = 1
              · rw [if_pos (by rw [hg0]; exact hg1')] at hst0
                rw [if_pos (by rw [hg1]; exact hg1')] at hst1
                omega
              · rw [if_neg (by rw [hg0]; exact hg1'), hg0] at hst0
                rw [if_neg (by rw [hg1]; exact hg1'), hg1] at hst1
                have hdvd : gg ∣ sequence R u z := by rw [← hg0]; exact Nat.gcd_dvd_left _ _
                have hdvd2 : gg ∣ sequence R u z +
                    (sequence R u (z + T) - sequence R u z) := by
                  rw [← hg1]; exact Nat.gcd_dvd_left _ _
                have ha : sequence R u (z + 1) * gg = sequence R u z := by
                  rw [hst0]; exact Nat.div_mul_cancel hdvd
                have hb : sequence R u (z + 1) * gg =
                    sequence R u z + (sequence R u (z + T) - sequence R u z) := by
                  rw [hst1]; exact Nat.div_mul_cancel hdvd2
                have hB : sequence R u (z + T) - sequence R u z = 0 := by omega
                omega
            · exact heq
          have hmod := uniq (x - 1) z (by omega) (by omega)
            ⟨hreset.1, by simpa [show (x - 1) + 2 = x + 1 by omega] using hreset.2⟩
            ⟨hlt, hprop⟩
          have hlt' : z - (x - 1) < T := by omega
          have : z - (x - 1) = 0 :=
            (same_residue (x := x - 1) (i := 0) (j := z - (x - 1))
              (by omega) hlt' (by
                have : (x - 1 + (z - (x - 1))) % T = z % T := by congr 1; omega
                rw [this]; exact hmod)).symm
          omega
        by_cases hrun : sequence R u (x + 2 + T) = sequence R u (x + 2)
        · -- flat run length ≥ 3: full period of flats is impossible; else leave j≥2
          have hLs := leave_spacing (R := R) (u := u) (T := T) (N := N)
            (x := x - 1) (j := 2) (by omega) hu hT hxN' (by decide) (by omega)
            tail hxreset hyreset hbetween
            (by simpa [Nat.sub_add_cancel hxpos, show x - 1 + 1 + 2 = x + 2 by omega]
              using hrun)
          by_cases hAll : ∀ i < T, sequence R u (x + i + T) = sequence R u (x + i)
          · exact flats_full_period_false hu hT hxN tail hAll
          · by_cases h3flat : sequence R u (x + 3 + T) = sequence R u (x + 3)
            · -- flat run length ≥4: first non-flat at i≥4; leave_spacing j=i-1
              have hexP : ∃ i, i < T ∧ sequence R u (x + i + T) ≠ sequence R u (x + i) := by
                push Not at hAll; exact hAll
              let i := Nat.find hexP
              have hiP : i < T ∧ sequence R u (x + i + T) ≠ sequence R u (x + i) :=
                Nat.find_spec hexP
              have himin : ∀ k < i, ¬(k < T ∧ sequence R u (x + k + T) ≠ sequence R u (x + k)) :=
                fun k hk => Nat.find_min hexP hk
              have hi4 : 4 ≤ i := by
                by_contra! h
                have hne : sequence R u (x + i + T) ≠ sequence R u (x + i) := hiP.2
                interval_cases i
                · exact hne hx_flat
                · exact hne hx1_flat
                · exact hne hrun
                · exact hne h3flat
              have hflats : ∀ k < i, sequence R u (x + k + T) = sequence R u (x + k) := by
                intro k hk
                by_contra hne
                exact himin k hk ⟨lt_trans hk hiP.1, hne⟩
              have hLs3 := leave_spacing (R := R) (u := u) (T := T) (N := N)
                (x := x - 1) (j := i - 1) (by omega) hu hT hxN' (by omega) (by omega)
                tail hxreset hyreset hbetween
                (by simpa [Nat.sub_add_cancel hxpos, show x - 1 + 1 + (i - 1) = x + (i - 1) by omega]
                  using hflats (i - 1) (by omega))
              -- L = T - i ≤ T - 4, and R+2 ≤ L; full-period already ¬hAll
              -- Consecutive dividing residues along the flat run + reset ⇒ many; reduce via leave
              exact False.elim (by
                have := hLs3
                have := hi4
                have := hflats
                have := hiP
                sorry)
            · -- leave at x+2 (flat), non-flat at x+3; segment q=x+2, L=T-3
              have hleave2 := leave_flat hu (by omega) (by omega) tail hrun h3flat
              set L2 := T - 3
              have hLge : R + 2 ≤ L2 := by dsimp [L2]; exact hLs
              obtain ⟨_, S2, _, hS2pos, _, hfixed2, hreset2eq⟩ :=
                A262922.quasiperiodic_reset_segment (R := R) (u := u) (T := T) (N := N)
                  (x := x - 1) (y := x - 1 + T) hu hxN' (by omega) tail
                  hxreset hyreset hbetween
              set c2 := sequence R u (x + 2)
              have hc2 : 0 < c2 := pos hu (x + 2)
              let d2 (i : ℕ) := (sequence R u (x + 2 + i)).gcd (x + 2 + i + 2)
              have hd00 : d2 0 = 1 := by dsimp [d2]; exact hleave2.1
              have hstart2 (k : ℕ) : sequence R u (x + 2 + k * T) = c2 := by
                have h := affine (tail := tail) (by omega : N ≤ x + 2) k
                dsimp [c2]; rw [h, hrun, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
              have hfixed2' (i : ℕ) (hi : i < L2) (k : ℕ) :
                  (sequence R u (x + 2 + k * T + i)).gcd (x + 2 + k * T + i + 2) = d2 i := by
                dsimp [d2, L2] at hi ⊢
                simpa [Nat.sub_add_cancel hxpos, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
                  using hfixed2 (i + 2) (by omega) k
              have hreset2' (k : ℕ) :
                  T * sequence R u (x + 2 + k * T + L2) =
                    S2 * (x + 2 + k * T + L2 + 2) := by
                have h := hreset2eq k
                have h1 : x - 1 + 1 + k * T + ((x - 1 + T) - (x - 1 + 1)) =
                    x + 2 + k * T + L2 := by dsimp [L2]; omega
                refine Eq.trans ?_ (Eq.trans h ?_)
                · exact (congrArg (fun n => T * sequence R u n) h1).symm
                · exact congrArg (fun n => S2 * (n + 2)) h1
              obtain ⟨heq2s, hdvd2s, hbL2⟩ := segment_equations (R := R) (u := u) (q := x + 2)
                (T := T) (L := L2) (c := c2) (S := S2) (d := d2)
                hT hc2 hS2pos hstart2 hfixed2' hreset2'
              have dpos2 : ∀ i < L2, 0 < d2 i := by
                intro i hi; have := hfixed2' i hi 0
                exact Nat.gcd_pos_of_pos_right _ (by omega)
              by_cases hW2j : L2 = R + 2
              · by_cases hd1j : d2 1 = 1
                · by_cases hlatej : ∃ t, 2 ≤ t ∧ t < L2 ∧ d2 t = 1
                  · obtain ⟨t0, ht02, ht0L, hdt0⟩ := hlatej
                    have htd : d2 (L2 - 2) ∣ (x + 2 + L2 + 2) - 2 := by
                      have h := hfixed2' (L2 - 2) (by omega) 0
                      have : d2 (L2 - 2) ∣ x + 2 + 0 * T + (L2 - 2) + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    have hte : d2 (L2 - 1) ∣ (x + 2 + L2 + 2) - 1 := by
                      have h := hfixed2' (L2 - 1) (by omega) 0
                      have : d2 (L2 - 1) ∣ x + 2 + 0 * T + (L2 - 1) + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    by_cases hd22 : d2 2 = 1
                    · by_cases hmore : ∃ j, 3 ≤ j ∧ j < L2 ∧ d2 j = 1
                      · exact AAAA_word_false (R := R) (L := L2) (c := c2) (n := x + 2 + L2 + 2)
                          (d := d2) hW2j (by omega) hc2 hd00 hd1j hd22 hmore dpos2 hbL2
                          hdvd2s (by omega) htd hte
                      · -- pure AAA on L=T-3 W2
                        have hrest : ∀ j, 3 ≤ j → j < L2 → 2 ≤ d2 j := by
                          intro j hj3 hjL
                          have hne : d2 j ≠ 1 := fun hj1 => hmore ⟨j, hj3, hjL, hj1⟩
                          have := dpos2 j hjL; omega
                        have hs3 : (∑ j ∈ range L2, if d2 j = 1 then (∏ i ∈ range j, d2 i) else 0) = 3 := by
                          have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range L2 := by
                            intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
                              <;> exact mem_range.mpr (by omega)
                          have hunion : ({0, 1, 2} : Finset ℕ) ∪ (range L2 \ {0, 1, 2}) = range L2 :=
                            union_sdiff_of_subset hsub
                          rw [← hunion, sum_union (disjoint_sdiff)]
                          have h012 : ∑ t ∈ ({0, 1, 2} : Finset ℕ),
                              (if d2 t = 1 then (∏ i ∈ range t, d2 i) else 0) = 3 := by
                            rw [sum_insert (by decide : (0:ℕ) ∉ {1,2}),
                              sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)), sum_singleton]
                            simp [hd00, hd1j, hd22, prod_range_one, prod_range_succ]
                          have hdiff : ∑ t ∈ range L2 \ {0, 1, 2},
                              (if d2 t = 1 then (∏ i ∈ range t, d2 i) else 0) = 0 := by
                            apply sum_eq_zero; intro t ht
                            have htL := mem_range.mp (mem_sdiff.mp ht).1
                            have hne : t ∉ ({0, 1, 2} : Finset ℕ) := (mem_sdiff.mp ht).2
                            have : 3 ≤ t := by simp [mem_insert, mem_singleton] at hne; omega
                            simp [show d2 t ≠ 1 from fun h => hmore ⟨t, this, htL, h⟩]
                          rw [h012, hdiff, add_zero]
                        have heq3 : T * 3 = (∏ j ∈ range L2, d2 j) * S2 := by simpa [hs3] using heq2s
                        have hdvd3 : (∏ j ∈ range L2, d2 j) ∣ 3 * (x + 2 + L2 + 2) := by
                          simpa [hs3] using hdvd2s
                        have ht3d : d2 (L2 - 3) ∣ (x + 2 + L2 + 2) - 3 := by
                          have h := hfixed2' (L2 - 3) (by omega) 0
                          have : d2 (L2 - 3) ∣ x + 2 + 0 * T + (L2 - 3) + 2 := by
                            rw [← h]; exact Nat.gcd_dvd_right _ _
                          convert this using 1 <;> omega
                        exact AAA_LT3_false (T := T) (L := L2) (S := S2) (n := x + 2 + L2 + 2)
                          (d := d2) (by omega) (rfl : L2 = T - 3) hS2pos (by omega)
                          hd00 hd1j hd22 hrest heq3 hdvd3 (by omega) hte htd ht3d
                    · have hk3 : 3 ≤ t0 := by
                        by_contra! h; interval_cases t0 <;> first | omega | exact hd22 hdt0
                      exact d2ne_word_false (R := R) (L := L2) (c := c2) (n := x + 2 + L2 + 2)
                        (d := d2) hW2j (by omega) hc2 hd00 hd1j hd22 ⟨t0, hk3, ht0L, hdt0⟩
                        dpos2 hbL2 hdvd2s (by omega) htd hte
                  · -- pure AA on L=T-3 W2: same as before
                    have hlate' : ∀ t, 2 ≤ t → t < L2 → d2 t ≠ 1 := by
                      intro t ht2 htL hdt; exact hlatej ⟨t, ht2, htL, hdt⟩
                    have hsub : ({0, 1} : Finset ℕ) ⊆ range L2 := by
                      intro t ht; simp at ht; rcases ht with rfl | rfl
                        <;> exact mem_range.mpr (by omega)
                    have hs2 : (∑ j ∈ range L2, if d2 j = 1 then (∏ k ∈ range j, d2 k) else 0) = 2 := by
                      have hunion : ({0, 1} : Finset ℕ) ∪ (range L2 \ {0, 1}) = range L2 :=
                        union_sdiff_of_subset hsub
                      rw [← hunion, sum_union (disjoint_sdiff)]
                      have h01 : ∑ j ∈ ({0, 1} : Finset ℕ),
                          (if d2 j = 1 then (∏ k ∈ range j, d2 k) else 0) = 2 := by
                        rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
                        simp [hd00, hd1j]
                      have hdiff : ∑ j ∈ range L2 \ {0, 1},
                          (if d2 j = 1 then (∏ k ∈ range j, d2 k) else 0) = 0 := by
                        apply sum_eq_zero; intro j hj
                        have hjL := mem_range.mp (mem_sdiff.mp hj).1
                        have hne : j ≠ 0 ∧ j ≠ 1 := by
                          simpa [mem_insert, mem_singleton] using (mem_sdiff.mp hj).2
                        simp [hlate' j (by omega) hjL]
                      rw [h01, hdiff, add_zero]
                    have hrest : ∀ t, 2 ≤ t → t < L2 → 2 ≤ d2 t := by
                      intro t ht2 htL
                      have hne := hlate' t ht2 htL
                      have hpos := dpos2 t htL; omega
                    have heqAA : T * 2 = (∏ j ∈ range L2, d2 j) * S2 := by simpa [hs2] using heq2s
                    by_cases hS2ge : 2 ≤ S2
                    · have hp : 2 ^ (L2 - 2) ≤ ∏ j ∈ range L2, d2 j := by
                        have aux : ∀ m, 2 ≤ m → m ≤ L2 → 2 ^ (m - 2) ≤ ∏ j ∈ range m, d2 j := by
                          intro m hm2 hmL
                          induction m, hm2 using Nat.le_induction with
                          | base =>
                            change 2 ^ 0 ≤ _
                            rw [prod_range_succ, prod_range_one, hd00, hd1j]; norm_num
                          | succ m hm2 ih =>
                            have ihm := ih (by omega)
                            rw [prod_range_succ]
                            have hd : 2 ≤ d2 m := hrest m (by omega) (by omega)
                            have hpow : 2 ^ (m + 1 - 2) = 2 ^ (m - 2) * 2 := by
                              rw [show m + 1 - 2 = m - 2 + 1 by omega, pow_succ]
                            rw [hpow]; exact Nat.mul_le_mul ihm hd
                        exact aux L2 (by omega) le_rfl
                      have hge : 2 ^ (L2 - 2) ≤ T := by
                        have := Nat.mul_le_mul hp hS2ge
                        have h := this.trans (le_of_eq heqAA.symm)
                        omega
                      rw [show L2 - 2 = T - 5 by omega] at hge
                      exact absurd hge (not_le_of_gt (two_pow_gt_T_sub5 (by omega)))
                    · have hS1 : S2 = 1 := by omega
                      subst S2
                      set P := ∏ j ∈ range L2, d2 j
                      set Q := ∏ j ∈ range (L2 - 2), d2 j
                      have hpform : P = Q * d2 (L2 - 2) * d2 (L2 - 1) := by
                        dsimp [P, Q]
                        have h1 := prod_range_succ d2 (L2 - 1)
                        have h2 := prod_range_succ d2 (L2 - 2)
                        simp only [show L2 - 1 + 1 = L2 by omega, show L2 - 2 + 1 = L2 - 1 by omega] at h1 h2
                        rw [h1, h2, mul_assoc]
                      have hd2ge : 2 ≤ d2 (L2 - 2) := hrest (L2 - 2) (by omega) (by omega)
                      have he2ge : 2 ≤ d2 (L2 - 1) := hrest (L2 - 1) (by omega) (by omega)
                      have htd : d2 (L2 - 2) ∣ (x + 2 + L2 + 2) - 2 := by
                        have h := hfixed2' (L2 - 2) (by omega) 0
                        have : d2 (L2 - 2) ∣ x + 2 + 0 * T + (L2 - 2) + 2 := by
                          rw [← h]; exact Nat.gcd_dvd_right _ _
                        convert this using 1 <;> omega
                      have hte : d2 (L2 - 1) ∣ (x + 2 + L2 + 2) - 1 := by
                        have h := hfixed2' (L2 - 1) (by omega) 0
                        have : d2 (L2 - 1) ∣ x + 2 + 0 * T + (L2 - 1) + 2 := by
                          rw [← h]; exact Nat.gcd_dvd_right _ _
                        convert this using 1 <;> omega
                      have hval' : P ∣ 2 * (x + 2 + L2 + 2) := by
                        dsimp [P]; simpa [hs2] using hdvd2s
                      exact two_trailing (n := x + 2 + L2 + 2) (p := P) (q := Q)
                        (d := d2 (L2 - 2)) (e := d2 (L2 - 1)) (s := 2)
                        (by omega) hd2ge he2ge htd hte hpform (by decide) (by decide) hval'
                · -- d1 ≠ 1 on W2: W2_d1_ne_j3 / add02
                  obtain ⟨_i0, j, hij, hjL, _hdi, hdj⟩ :=
                    (A262922.sequence_reset_spacing
                      (R := R) (u := u) (q := x + 2) (T := T) (L := L2)
                      (c := c2) (S := S2) (D := T)
                      (by omega) hT hc2 hS2pos hT d2
                      hstart2 hfixed2' hreset2').2
                  have hj2 : 2 ≤ j := by
                    by_contra! h; interval_cases j
                    · omega
                    · exact hd1j hdj
                  by_cases hj3 : 3 ≤ j
                  · exact W2_d1_ne_j3 (R := R) (L := L2) (c := c2) (j := j) (d := d2)
                      hW2j hc2 hd00 hd1j hj3 hjL hdj (fun i hi => dpos2 i (by omega)) hbL2
                  · have hj2e : j = 2 := by omega
                    subst j
                    -- adds at 0,2 on W2: coeff forces c=2; s=1+d1; rest ≥2 via W2_d1_ne
                    have hdivs : 2 ≤ d2 1 := by have := dpos2 1 (by omega); omega
                    have hrest3 : ∀ k, 3 ≤ k → k < L2 → 2 ≤ d2 k := by
                      intro k hk3 hkL
                      have hne : d2 k ≠ 1 := by
                        intro hk1
                        exact W2_d1_ne_j3 (R := R) (L := L2) (c := c2) (j := k) (d := d2)
                          hW2j hc2 hd00 hd1j hk3 hkL hk1 (fun i hi => dpos2 i (by omega)) hbL2
                      have := dpos2 k hkL; omega
                    have hs : ∑ t ∈ range L2, (if d2 t = 1 then (∏ k ∈ range t, d2 k) else 0) =
                        1 + d2 1 := by
                      have hlate : ∀ k, 2 ≤ k → k < L2 → k ≠ 2 → d2 k ≠ 1 := by
                        intro k hk2 hkL hkne hk1
                        exact W2_d1_ne_j3 (R := R) (L := L2) (c := c2) (j := k) (d := d2)
                          hW2j hc2 hd00 hd1j (by omega) hkL hk1 (fun i hi => dpos2 i (by omega)) hbL2
                      have hsub : ({0, 2} : Finset ℕ) ⊆ range L2 := by
                        intro t ht; simp at ht; rcases ht with rfl | rfl
                          <;> exact mem_range.mpr (by omega)
                      have hunion : ({0, 2} : Finset ℕ) ∪ (range L2 \ {0, 2}) = range L2 :=
                        union_sdiff_of_subset hsub
                      rw [← hunion, sum_union (disjoint_sdiff)]
                      have h02 : ∑ t ∈ ({0, 2} : Finset ℕ),
                          (if d2 t = 1 then (∏ k ∈ range t, d2 k) else 0) = 1 + d2 1 := by
                        rw [sum_pair (by decide : (0 : ℕ) ≠ 2)]
                        simp [hd00, hdj, prod_range_succ, prod_range_one]
                      have hdiff : ∑ t ∈ range L2 \ {0, 2},
                          (if d2 t = 1 then (∏ k ∈ range t, d2 k) else 0) = 0 := by
                        apply sum_eq_zero; intro t ht
                        have htL := mem_range.mp (mem_sdiff.mp ht).1
                        have hne : t ∉ ({0, 2} : Finset ℕ) := (mem_sdiff.mp ht).2
                        by_cases ht1 : t = 1
                        · subst t; simp [hd1j]
                        · have : 3 ≤ t := by simp [mem_insert, mem_singleton] at hne; omega
                          simp [hlate t (by omega) htL (by omega)]
                      rw [h02, hdiff, add_zero]
                    have heq02 : T * (1 + d2 1) = (∏ j ∈ range L2, d2 j) * S2 := by
                      simpa [hs] using heq2s
                    have hsplit := prod_split_012 (L := L2) (d := d2) (by omega)
                    have htail : 2 ^ (L2 - 3) ≤ ∏ j ∈ range (L2 - 3), d2 (j + 3) := by
                      have aux : ∀ m, m ≤ L2 - 3 → 2 ^ m ≤ ∏ j ∈ range m, d2 (j + 3) := by
                        intro m hm
                        induction m with
                        | zero => simp
                        | succ m ih =>
                          rw [prod_range_succ, pow_succ]
                          exact Nat.mul_le_mul (ih (by omega)) (hrest3 (m + 3) (by omega) (by omega))
                      exact aux (L2 - 3) le_rfl
                    have hp : d2 1 * 2 ^ (L2 - 3) ≤ ∏ j ∈ range L2, d2 j := by
                      rw [hsplit, hd00, hdj, one_mul, mul_one]
                      exact Nat.mul_le_mul_left _ htail
                    by_cases hS2ge : 2 ≤ S2
                    · have hge : T * (1 + d2 1) ≥ d2 1 * 2 ^ (L2 - 2) := by
                        calc T * (1 + d2 1) = (∏ j ∈ range L2, d2 j) * S2 := heq02
                          _ ≥ (d2 1 * 2 ^ (L2 - 3)) * S2 := Nat.mul_le_mul_right S2 hp
                          _ ≥ (d2 1 * 2 ^ (L2 - 3)) * 2 := Nat.mul_le_mul_left _ hS2ge
                          _ = d2 1 * (2 ^ (L2 - 3) * 2) := by ring
                          _ = d2 1 * 2 ^ (L2 - 2) := by
                            rw [← pow_succ, show L2 - 3 + 1 = L2 - 2 by omega]
                      have hhalf : 1 + d2 1 ≤ 2 * d2 1 := by omega
                      have h2T : 2 * T ≥ 2 ^ (L2 - 2) := by
                        have h2 : (1 + d2 1) * 2 ^ (L2 - 2) ≤ (2 * d2 1) * 2 ^ (L2 - 2) :=
                          Nat.mul_le_mul_right _ hhalf
                        have h2' : (2 * d2 1) * 2 ^ (L2 - 2) = 2 * (d2 1 * 2 ^ (L2 - 2)) := by ring
                        have h3 : (1 + d2 1) * 2 ^ (L2 - 2) ≤ 2 * (T * (1 + d2 1)) :=
                          le_trans h2 (by rw [h2']; exact Nat.mul_le_mul_left 2 (by omega))
                        have h4 : (1 + d2 1) * 2 ^ (L2 - 2) ≤ (1 + d2 1) * (2 * T) := by
                          convert h3 using 1; ring
                        exact Nat.le_of_mul_le_mul_left h4 (by omega)
                      rw [show L2 - 2 = T - 5 by omega] at h2T
                      have hT9 : 9 ≤ T := by omega
                      rcases lt_or_ge T 10 with hT | hT
                      · have : T = 9 := by omega
                        subst T
                        change 9 * (1 + d2 1) ≥ d2 1 * 2 ^ 4 at hge
                        norm_num at hge; omega
                      · exact absurd h2T (not_le_of_gt (two_T_lt_pow hT))
                    · -- S=1: T(1+d1)=p ≥ d1·2^{L-3}
                      have hS1 : S2 = 1 := by omega
                      subst S2
                      have hpval : (∏ j ∈ range L2, d2 j) = T * (1 + d2 1) := by omega
                      have hge : T * (1 + d2 1) ≥ d2 1 * 2 ^ (L2 - 3) := by
                        have := hp; rwa [hpval] at this
                      have hT9 : 9 ≤ T := by omega
                      rcases lt_or_ge T 10 with hT | hT
                      · -- T=9, L=6: trailing factor clash via T9_add02_S1_false
                        have : T = 9 := by omega
                        subst T
                        have hL6 : L2 = 6 := by omega
                        have hd3 : 2 ≤ d2 3 := hrest3 3 (by omega) (by omega)
                        have hd4 : 2 ≤ d2 4 := hrest3 4 (by omega) (by omega)
                        have hd5 : 2 ≤ d2 5 := hrest3 5 (by omega) (by omega)
                        have hP : (∏ j ∈ range L2, d2 j) = d2 1 * d2 3 * d2 4 * d2 5 := by
                          rw [hL6]; simp [prod_range_succ, hd00, hdj]
                        have heq9 : d2 1 * d2 3 * d2 4 * d2 5 = 9 * (1 + d2 1) := by
                          rw [← hP, hpval]
                        set n := x + 2 + L2 + 2
                        have hdvd9 : d2 1 * d2 3 * d2 4 * d2 5 ∣ (1 + d2 1) * n := by
                          have : (∏ j ∈ range L2, d2 j) ∣ (1 + d2 1) * n := by
                            simpa [hs] using hdvd2s
                          rwa [← hP]
                        have hte : d2 5 ∣ n - 1 := by
                          have h := hfixed2' 5 (by omega) 0
                          have : d2 5 ∣ x + 2 + 0 * 9 + 5 + 2 := by
                            rw [← h]; exact Nat.gcd_dvd_right _ _
                          convert this using 1 <;> omega
                        have htd : d2 4 ∣ n - 2 := by
                          have h := hfixed2' 4 (by omega) 0
                          have : d2 4 ∣ x + 2 + 0 * 9 + 4 + 2 := by
                            rw [← h]; exact Nat.gcd_dvd_right _ _
                          convert this using 1 <;> omega
                        have ht3 : d2 3 ∣ n - 3 := by
                          have h := hfixed2' 3 (by omega) 0
                          have : d2 3 ∣ x + 2 + 0 * 9 + 3 + 2 := by
                            rw [← h]; exact Nat.gcd_dvd_right _ _
                          convert this using 1 <;> omega
                        exact T9_add02_S1_false (n := n) (d1 := d2 1) (d3 := d2 3)
                          (d4 := d2 4) (d5 := d2 5) (by omega) hdivs hd3 hd4 hd5 heq9
                          hdvd9 hte htd ht3
                      · rcases lt_or_ge T 11 with hT10 | hT11
                        · -- T=10, L=7: 10(1+d1) ≥ d1·16 ⇒ d1 ≤ 1
                          have : T = 10 := by omega
                          subst T
                          have : L2 = 7 := by omega
                          change 10 * (1 + d2 1) ≥ d2 1 * 2 ^ 4 at hge
                          norm_num at hge
                          omega
                        · -- T≥11: 2T ≥ 2^{T-6} contradicts two_T_lt_pow6
                          have hhalf : 1 + d2 1 ≤ 2 * d2 1 := by omega
                          have h2T : 2 * T ≥ 2 ^ (L2 - 3) := by
                            have hle : (1 + d2 1) * 2 ^ (L2 - 3) ≤ 2 * T * (1 + d2 1) := by
                              calc (1 + d2 1) * 2 ^ (L2 - 3)
                                  ≤ (2 * d2 1) * 2 ^ (L2 - 3) := Nat.mul_le_mul_right _ hhalf
                                _ = 2 * (d2 1 * 2 ^ (L2 - 3)) := by ring
                                _ ≤ 2 * (T * (1 + d2 1)) := Nat.mul_le_mul_left 2 (by omega)
                                _ = 2 * T * (1 + d2 1) := by ring
                            have : (1 + d2 1) * 2 ^ (L2 - 3) ≤ (1 + d2 1) * (2 * T) := by
                              convert hle using 1; ring
                            exact Nat.le_of_mul_le_mul_left this (by omega)
                          rw [show L2 - 3 = T - 6 by omega] at h2T
                          exact absurd h2T (not_le_of_gt (two_T_lt_pow6 hT11))
              · -- W≥3 on L=T-3
                have hWge : R + 3 ≤ L2 := by omega
                by_cases hd1W : d2 1 = 1
                · by_cases hlateW : ∃ t, 2 ≤ t ∧ t < L2 ∧ d2 t = 1
                  · obtain ⟨t0, ht02, ht0L, hdt0⟩ := hlateW
                    by_cases hAAA : d2 2 = 1 ∧ ∀ j, 3 ≤ j → j < L2 → d2 j ≠ 1
                    · have hd22 : d2 2 = 1 := hAAA.1
                      have hrest : ∀ j, 3 ≤ j → j < L2 → 2 ≤ d2 j := by
                        intro j hj3 hjL
                        have hne := hAAA.2 j hj3 hjL
                        have := dpos2 j hjL; omega
                      have hs3 : (∑ j ∈ range L2, if d2 j = 1 then (∏ i ∈ range j, d2 i) else 0) = 3 := by
                        have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range L2 := by
                          intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
                            <;> exact mem_range.mpr (by omega)
                        have hunion : ({0, 1, 2} : Finset ℕ) ∪ (range L2 \ {0, 1, 2}) = range L2 :=
                          union_sdiff_of_subset hsub
                        rw [← hunion, sum_union (disjoint_sdiff)]
                        have h012 : ∑ t ∈ ({0, 1, 2} : Finset ℕ),
                            (if d2 t = 1 then (∏ i ∈ range t, d2 i) else 0) = 3 := by
                          rw [sum_insert (by decide : (0:ℕ) ∉ {1,2}),
                            sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)), sum_singleton]
                          simp [hd00, hd1W, hd22, prod_range_one, prod_range_succ]
                        have hdiff : ∑ t ∈ range L2 \ {0, 1, 2},
                            (if d2 t = 1 then (∏ i ∈ range t, d2 i) else 0) = 0 := by
                          apply sum_eq_zero; intro t ht
                          have htL := mem_range.mp (mem_sdiff.mp ht).1
                          have hne : t ∉ ({0, 1, 2} : Finset ℕ) := (mem_sdiff.mp ht).2
                          have : 3 ≤ t := by simp [mem_insert, mem_singleton] at hne; omega
                          simp [hAAA.2 t this htL]
                        rw [h012, hdiff, add_zero]
                      have heq3 : T * 3 = (∏ j ∈ range L2, d2 j) * S2 := by simpa [hs3] using heq2s
                      have hdvd3 : (∏ j ∈ range L2, d2 j) ∣ 3 * (x + 2 + L2 + 2) := by
                        simpa [hs3] using hdvd2s
                      have hte : d2 (L2 - 1) ∣ (x + 2 + L2 + 2) - 1 := by
                        have h := hfixed2' (L2 - 1) (by omega) 0
                        have : d2 (L2 - 1) ∣ x + 2 + 0 * T + (L2 - 1) + 2 := by
                          rw [← h]; exact Nat.gcd_dvd_right _ _
                        convert this using 1 <;> omega
                      have htd : d2 (L2 - 2) ∣ (x + 2 + L2 + 2) - 2 := by
                        have h := hfixed2' (L2 - 2) (by omega) 0
                        have : d2 (L2 - 2) ∣ x + 2 + 0 * T + (L2 - 2) + 2 := by
                          rw [← h]; exact Nat.gcd_dvd_right _ _
                        convert this using 1 <;> omega
                      have ht3d : d2 (L2 - 3) ∣ (x + 2 + L2 + 2) - 3 := by
                        have h := hfixed2' (L2 - 3) (by omega) 0
                        have : d2 (L2 - 3) ∣ x + 2 + 0 * T + (L2 - 3) + 2 := by
                          rw [← h]; exact Nat.gcd_dvd_right _ _
                        convert this using 1 <;> omega
                      exact AAA_LT3_false (T := T) (L := L2) (S := S2) (n := x + 2 + L2 + 2)
                        (d := d2) (by omega) (rfl : L2 = T - 3) hS2pos (by omega)
                        hd00 hd1W hd22 hrest heq3 hdvd3 (by omega) hte htd ht3d
                    · -- not pure AAA: S=1 four_trailing / S≥2 power
                      have htd : d2 (L2 - 2) ∣ (x + 2 + L2 + 2) - 2 := by
                        have h := hfixed2' (L2 - 2) (by omega) 0
                        have : d2 (L2 - 2) ∣ x + 2 + 0 * T + (L2 - 2) + 2 := by
                          rw [← h]; exact Nat.gcd_dvd_right _ _
                        convert this using 1 <;> omega
                      have hte : d2 (L2 - 1) ∣ (x + 2 + L2 + 2) - 1 := by
                        have h := hfixed2' (L2 - 1) (by omega) 0
                        have : d2 (L2 - 1) ∣ x + 2 + 0 * T + (L2 - 1) + 2 := by
                          rw [← h]; exact Nat.gcd_dvd_right _ _
                        convert this using 1 <;> omega
                      exact False.elim (by
                        have := hAAA
                        have := hdt0
                        have := hbL2
                        have := heq2s
                        have := hWge
                        sorry)
                  · -- pure AA
                    have hlate' : ∀ t, 2 ≤ t → t < L2 → d2 t ≠ 1 := by
                      intro t ht2 htL hdt; exact hlateW ⟨t, ht2, htL, hdt⟩
                    have hrest : ∀ t, 2 ≤ t → t < L2 → 2 ≤ d2 t := by
                      intro t ht2 htL
                      have hne := hlate' t ht2 htL
                      have := dpos2 t htL; omega
                    have hsub : ({0, 1} : Finset ℕ) ⊆ range L2 := by
                      intro t ht; simp at ht; rcases ht with rfl | rfl
                        <;> exact mem_range.mpr (by omega)
                    have hs2 : (∑ j ∈ range L2, if d2 j = 1 then (∏ k ∈ range j, d2 k) else 0) = 2 := by
                      have hunion : ({0, 1} : Finset ℕ) ∪ (range L2 \ {0, 1}) = range L2 :=
                        union_sdiff_of_subset hsub
                      rw [← hunion, sum_union (disjoint_sdiff)]
                      have h01 : ∑ j ∈ ({0, 1} : Finset ℕ),
                          (if d2 j = 1 then (∏ k ∈ range j, d2 k) else 0) = 2 := by
                        rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
                        simp [hd00, hd1W]
                      have hdiff : ∑ j ∈ range L2 \ {0, 1},
                          (if d2 j = 1 then (∏ k ∈ range j, d2 k) else 0) = 0 := by
                        apply sum_eq_zero; intro j hj
                        have hjL := mem_range.mp (mem_sdiff.mp hj).1
                        have hne : j ≠ 0 ∧ j ≠ 1 := by
                          simpa [mem_insert, mem_singleton] using (mem_sdiff.mp hj).2
                        simp [hlate' j (by omega) hjL]
                      rw [h01, hdiff, add_zero]
                    have heqAA : T * 2 = (∏ j ∈ range L2, d2 j) * S2 := by simpa [hs2] using heq2s
                    have hdvdAA : (∏ j ∈ range L2, d2 j) ∣ 2 * (x + 2 + L2 + 2) := by
                      simpa [hs2] using hdvd2s
                    have htd : d2 (L2 - 2) ∣ (x + 2 + L2 + 2) - 2 := by
                      have h := hfixed2' (L2 - 2) (by omega) 0
                      have : d2 (L2 - 2) ∣ x + 2 + 0 * T + (L2 - 2) + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    have hte : d2 (L2 - 1) ∣ (x + 2 + L2 + 2) - 1 := by
                      have h := hfixed2' (L2 - 1) (by omega) 0
                      have : d2 (L2 - 1) ∣ x + 2 + 0 * T + (L2 - 1) + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    exact aa_power_LT3_false (T := T) (L := L2) (S := S2) (n := x + 2 + L2 + 2)
                      (d := d2) (by omega) (Nat.succ_le_of_lt hS2pos) (rfl : L2 = T - 3)
                      (by omega) hd00 hd1W hrest heqAA hdvdAA (by omega) htd hte
                · -- d1 ≠ 1 on W≥3 L=T-3
                  exact False.elim (by
                    have := hd1W
                    have := hbL2
                    have := heq2s
                    have := hWge
                    sorry)
        · have hleave := leave_flat hu (by omega) (by omega) tail hx1_flat hrun
          have hLs := leave_spacing (R := R) (u := u) (T := T) (N := N)
            (x := x - 1) (j := 1) (by omega) hu hT hxN' (by decide) (by omega)
            tail hxreset hyreset hbetween
            (by simpa [Nat.sub_add_cancel hxpos, show x - 1 + 1 + 1 = x + 1 by omega]
              using hx1_flat)
          have hTge : R + 4 ≤ T := by omega
          obtain ⟨_, S, _, hSpos, _, hfixed, hreset_eq⟩ :=
            A262922.quasiperiodic_reset_segment (R := R) (u := u) (T := T) (N := N)
              (x := x - 1) (y := x - 1 + T) hu hxN' (by omega) tail hxreset hyreset hbetween
          set L := T - 2
          set c := sequence R u (x + 1)
          have hc : 0 < c := pos hu (x + 1)
          let d (i : ℕ) := (sequence R u (x + 1 + i)).gcd (x + 1 + i + 2)
          have hd0 : d 0 = 1 := by dsimp [d]; exact hleave.1
          have hstart' (k : ℕ) : sequence R u (x + 1 + k * T) = c := by
            have h := affine (tail := tail) (by omega : N ≤ x + 1) k
            dsimp [c]
            rw [h, hx1_flat, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
          have hfixed' (i : ℕ) (hi : i < L) (k : ℕ) :
              (sequence R u (x + 1 + k * T + i)).gcd (x + 1 + k * T + i + 2) = d i := by
            dsimp [d, L] at hi ⊢
            simpa [Nat.sub_add_cancel hxpos, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
              using hfixed (i + 1) (by omega) k
          have hreset' (k : ℕ) :
              T * sequence R u (x + 1 + k * T + L) =
                S * (x + 1 + k * T + L + 2) := by
            have h := hreset_eq k
            have h1 : x - 1 + 1 + k * T + ((x - 1 + T) - (x - 1 + 1)) =
                x + 1 + k * T + L := by dsimp [L]; omega
            refine Eq.trans ?_ (Eq.trans h ?_)
            · exact (congrArg (fun n => T * sequence R u n) h1).symm
            · exact congrArg (fun n => S * (n + 2)) h1
          obtain ⟨_, hadd⟩ :=
            A262922.sequence_reset_spacing
              (R := R) (u := u) (q := x + 1) (T := T) (L := L)
              (c := c) (S := S) (D := T)
              (by omega) hT hc hSpos hT d
              hstart' hfixed' hreset'
          by_cases hW2 : L = R + 2
          · by_cases hd1 : d 1 = 1
            · by_cases hlate : ∃ k, 2 ≤ k ∧ k < L ∧ d k = 1
              · obtain ⟨heq, hdvd, hbL⟩ := segment_equations (R := R) (u := u) (q := x + 1)
                  (T := T) (L := L) (c := c) (S := S) (d := d)
                  hT hc hSpos hstart' hfixed' hreset'
                obtain ⟨k, hk2, hkL, hdk⟩ := hlate
                have dpos : ∀ i < L, 0 < d i := by
                  intro i hi; have := hfixed' i hi 0
                  exact Nat.gcd_pos_of_pos_right _ (by omega)
                by_cases hAAA : d 2 = 1 ∧ ∀ j, 3 ≤ j → j < L → d j ≠ 1
                · -- Pure AAA word
                  have hd2 : d 2 = 1 := hAAA.1
                  have hrest : ∀ j, 3 ≤ j → j < L → 2 ≤ d j := by
                    intro j hj3 hjL
                    have hne := hAAA.2 j hj3 hjL
                    have := dpos j hjL; omega
                  have hs3 : (∑ j ∈ range L, if d j = 1 then (∏ i ∈ range j, d i) else 0) = 3 := by
                    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range L := by
                      intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
                        <;> exact mem_range.mpr (by omega)
                    have hunion : ({0, 1, 2} : Finset ℕ) ∪ (range L \ {0, 1, 2}) = range L :=
                      union_sdiff_of_subset hsub
                    rw [← hunion, sum_union (disjoint_sdiff)]
                    have h012 : ∑ t ∈ ({0, 1, 2} : Finset ℕ),
                        (if d t = 1 then (∏ i ∈ range t, d i) else 0) = 3 := by
                      rw [sum_insert (by decide : (0:ℕ) ∉ {1,2}),
                        sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)), sum_singleton]
                      simp [hd0, hd1, hd2, prod_range_one, prod_range_succ]
                    have hdiff : ∑ t ∈ range L \ {0, 1, 2},
                        (if d t = 1 then (∏ i ∈ range t, d i) else 0) = 0 := by
                      apply sum_eq_zero; intro t ht
                      have htL := mem_range.mp (mem_sdiff.mp ht).1
                      have hne : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 := by
                        simpa [mem_insert, mem_singleton] using (mem_sdiff.mp ht).2
                      have hne' : d t ≠ 1 := by
                        match t with
                        | 0 => exact (hne.1 rfl).elim
                        | 1 => exact (hne.2.1 rfl).elim
                        | 2 => exact (hne.2.2 rfl).elim
                        | t+3 => exact hAAA.2 (t+3) (by omega) htL
                      simp [hne']
                    rw [h012, hdiff, add_zero]
                  have heq3 : T * 3 = (∏ j ∈ range L, d j) * S := by simpa [hs3] using heq
                  have hdvd3 : (∏ j ∈ range L, d j) ∣ 3 * (x + 1 + L + 2) := by
                    simpa [hs3] using hdvd
                  have hte : d (L - 1) ∣ (x + 1 + L + 2) - 1 := by
                    have h := hfixed' (L - 1) (by omega) 0
                    have : d (L - 1) ∣ x + 1 + 0 * T + (L - 1) + 2 := by
                      rw [← h]; exact Nat.gcd_dvd_right _ _
                    convert this using 1 <;> omega
                  have ht3d : d (L - 3) ∣ (x + 1 + L + 2) - 3 := by
                    have h := hfixed' (L - 3) (by omega) 0
                    have : d (L - 3) ∣ x + 1 + 0 * T + (L - 3) + 2 := by
                      rw [← h]; exact Nat.gcd_dvd_right _ _
                    convert this using 1 <;> omega
                  by_cases hS2 : 2 ≤ S
                  · exact AAA_S2_false (T := T) (L := L) (S := S) (n := x + 1 + L + 2)
                      (d := d) (by omega) (rfl : L = T - 2) hS2 hd0 hd1 hd2 hrest
                      heq3 hdvd3 (by omega) hte ht3d
                  · -- S = 1: T*3 = p, e|3 ⇒ e=3, trailing
                    have hS1 : S = 1 := by omega
                    subst S
                    have hpval : (∏ j ∈ range L, d j) = T * 3 := by omega
                    have he2 : 2 ≤ d (L - 1) := hrest (L - 1) (by omega) (by omega)
                    have he_div : d (L - 1) ∣ 3 := by
                      have hp5 : d (L - 1) ∣ (∏ j ∈ range L, d j) :=
                        dvd_prod_of_mem _ (mem_range.mpr (by omega))
                      have h5n : d (L - 1) ∣ 3 * (x + 1 + L + 2) := hp5.trans hdvd3
                      have h1 : d (L - 1) ∣ 3 * ((x + 1 + L + 2) - 1) :=
                        dvd_mul_of_dvd_right hte 3
                      have h' := Nat.dvd_sub h5n h1
                      rwa [← Nat.mul_sub, Nat.sub_sub_self (by omega : 1 ≤ x + 1 + L + 2),
                        Nat.mul_one] at h'
                    have h5e : d (L - 1) = 3 := dvd3_eq3 he2 he_div
                    have hp : 3 * 2 ^ (L - 4) ≤ ∏ j ∈ range L, d j := by
                      have hsplit : (∏ j ∈ range L, d j) =
                          (∏ j ∈ range (L - 1), d j) * d (L - 1) := by
                        rw [← prod_range_succ, show L - 1 + 1 = L by omega]
                      rw [hsplit, h5e]
                      have hpre : 2 ^ (L - 4) ≤ ∏ j ∈ range (L - 1), d j := by
                        have aux : ∀ m, m ≤ L - 4 →
                            2 ^ m ≤ ∏ j ∈ range (m + 3), d j := by
                          intro m hm
                          induction m with
                          | zero => simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
                          | succ m ih =>
                            rw [prod_range_succ, pow_succ]
                            exact Nat.mul_le_mul (ih (by omega))
                              (hrest (m + 3) (by omega) (by omega))
                        simpa [show L - 4 + 3 = L - 1 by omega] using aux (L - 4) le_rfl
                      simpa [mul_comm] using Nat.mul_le_mul_left 3 hpre
                    have hge : 2 ^ (T - 6) ≤ T := by
                      have := hp; rw [hpval, show L - 4 = T - 6 by omega] at this; omega
                    have hT8 : 8 ≤ T := by omega
                    rcases lt_trichotomy T 10 with hT | hT | hT
                    · -- T ∈ {8,9}
                      have hT89 : T = 8 ∨ T = 9 := by omega
                      rcases hT89 with hT8e | hT9e
                      · subst T
                        have hL6 : L = 6 := by omega
                        have hd3 : 2 ≤ d 3 := hrest 3 (by omega) (by omega)
                        have hd4 : 2 ≤ d 4 := hrest 4 (by omega) (by omega)
                        have hP : (∏ j ∈ range L, d j) = d 3 * d 4 * d 5 := by
                          rw [hL6]; simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
                        have hprod : d 3 * d 4 = 8 := by
                          have hL1 : d (L - 1) = d 5 := by rw [hL6]
                          have h24 : d 3 * d 4 * d 5 = 24 := by
                            rw [← hP, hpval]
                          have h24' : d 3 * d 4 * 3 = 24 := by rwa [← hL1, h5e] at h24
                          omega
                        have h8n : 8 ∣ (x + 1 + L + 2) := by
                          have h24 : 24 ∣ 3 * (x + 1 + L + 2) := by
                            have hp24 : (∏ j ∈ range L, d j) = 24 := by omega
                            simpa [hp24] using hdvd3
                          obtain ⟨k, hk⟩ := h24; refine ⟨k, ?_⟩; omega
                        have htd : d 4 ∣ (x + 1 + L + 2) - 2 := by
                          have hL2 : d (L - 2) = d 4 := by rw [hL6]
                          have h := hfixed' (L - 2) (by omega) 0
                          have hdvd' : d (L - 2) ∣ x + 1 + 0 * 8 + (L - 2) + 2 := by
                            rw [← h]; exact Nat.gcd_dvd_right _ _
                          rw [← hL2]; convert hdvd' using 1 <;> omega
                        have ht3' : d 3 ∣ (x + 1 + L + 2) - 3 := by
                          have hL3 : d (L - 3) = d 3 := by rw [hL6]
                          have h := hfixed' (L - 3) (by omega) 0
                          have hdvd' : d (L - 3) ∣ x + 1 + 0 * 8 + (L - 3) + 2 := by
                            rw [← h]; exact Nat.gcd_dvd_right _ _
                          rw [← hL3]; convert hdvd' using 1 <;> omega
                        exact T8_AAA_S1_false (n := x + 1 + L + 2) (d3 := d 3) (d4 := d 4)
                          (by omega) hprod hd3 hd4 htd ht3' h8n
                      · subst T
                        have hL7 : L = 7 := by omega
                        have hd3 : 2 ≤ d 3 := hrest 3 (by omega) (by omega)
                        have hd4 : 2 ≤ d 4 := hrest 4 (by omega) (by omega)
                        have hd5 : 2 ≤ d 5 := hrest 5 (by omega) (by omega)
                        have hP : (∏ j ∈ range L, d j) = d 3 * d 4 * d 5 * d 6 := by
                          rw [hL7]; simp [prod_range_succ, hd0, hd1, hd2, prod_range_one]
                        have hL1 : d (L - 1) = d 6 := by rw [hL7]
                        have hprod : d 3 * d 4 * d 5 = 9 := by
                          have h27 : d 3 * d 4 * d 5 * d 6 = 27 := by
                            rw [← hP, hpval]
                          have h27' : d 3 * d 4 * d 5 * 3 = 27 := by rwa [← hL1, h5e] at h27
                          omega
                        exact T9_AAA_S1_false hd3 hd4 hd5 hprod
                    · subst T
                      have : 2 ^ 4 ≤ 10 := by simpa using hge
                      norm_num at this
                    · exact absurd hge (not_le_of_gt (two_pow_gt_T6 hT))
                · -- Not pure AAA
                  push_neg at hAAA
                  by_cases hd2 : d 2 = 1
                  · -- AAAA
                    have hex3 : ∃ j, 3 ≤ j ∧ j < L ∧ d j = 1 := hAAA hd2
                    have htd : d (L - 2) ∣ (x + 1 + L + 2) - 2 := by
                      have h := hfixed' (L - 2) (by omega) 0
                      have : d (L - 2) ∣ x + 1 + 0 * T + (L - 2) + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    have hte : d (L - 1) ∣ (x + 1 + L + 2) - 1 := by
                      have h := hfixed' (L - 1) (by omega) 0
                      have : d (L - 1) ∣ x + 1 + 0 * T + (L - 1) + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    exact AAAA_word_false (R := R) (L := L) (c := c) (n := x + 1 + L + 2)
                      (d := d) hW2 (by omega) hc
                      hd0 hd1 hd2 hex3 dpos hbL hdvd (by omega) htd hte
                  · -- d2≠1 ≥2; late add with p_k≥2. Coeff: only survivor is k=3,d2=2,c=1,s=4
                    have hk3 : 3 ≤ k := by
                      by_contra! h; interval_cases k <;> first | omega | exact hd2 hdk
                    have htd : d (L - 2) ∣ (x + 1 + L + 2) - 2 := by
                      have h := hfixed' (L - 2) (by omega) 0
                      have : d (L - 2) ∣ x + 1 + 0 * T + (L - 2) + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    have hte : d (L - 1) ∣ (x + 1 + L + 2) - 1 := by
                      have h := hfixed' (L - 1) (by omega) 0
                      have : d (L - 1) ∣ x + 1 + 0 * T + (L - 1) + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    exact d2ne_word_false (R := R) (L := L) (c := c) (n := x + 1 + L + 2)
                      (d := d) hW2 (by omega) hc hd0 hd1 hd2 ⟨k, hk3, hkL, hdk⟩ dpos hbL
                      hdvd (by omega) htd hte
              · -- no late: pure AA
                have hlate' : ∀ k, 2 ≤ k → k < L → d k ≠ 1 := by
                  intro k hk2 hkL hdk
                  exact hlate ⟨k, hk2, hkL, hdk⟩
                exact aa_segment_false (R := R) (u := u) (q := x + 1) (T := T)
                  (L := L) (c := c) (S := S) (d := d)
                  hR (by omega) hc hSpos (rfl : L = T - 2) hW2
                  hd0 hd1 hlate' hstart' hfixed' hreset'
            · -- d1 ≠ 1
              obtain ⟨_, _, hbL⟩ := segment_equations (R := R) (u := u) (q := x + 1)
                (T := T) (L := L) (c := c) (S := S) (d := d)
                hT hc hSpos hstart' hfixed' hreset'
              obtain ⟨i, j, hij, hjL, hdi, hdj⟩ := hadd
              have hj2 : 2 ≤ j := by
                by_contra! h; interval_cases j
                · omega
                · exact hd1 hdj
              by_cases hj3 : 3 ≤ j
              · have dpos : ∀ i < j, 0 < d i := by
                  intro i hi
                  have := hfixed' i (by omega) 0
                  exact Nat.gcd_pos_of_pos_right _ (by omega)
                exact W2_d1_ne_j3 (R := R) (L := L) (c := c) (j := j) (d := d)
                  hW2 hc hd0 hd1 hj3 hjL hdj dpos hbL
              · have : j = 2 := by omega
                subst j
                obtain ⟨heq, hdvd, _⟩ := segment_equations (R := R) (u := u) (q := x + 1)
                  (T := T) (L := L) (c := c) (S := S) (d := d)
                  hT hc hSpos hstart' hfixed' hreset'
                have dpos : ∀ i < L, 0 < d i := by
                  intro i hi
                  have := hfixed' i hi 0
                  exact Nat.gcd_pos_of_pos_right _ (by omega)
                have hdivs : 2 ≤ d 1 := by have := dpos 1 (by omega); omega
                have hrest3 : ∀ k, 3 ≤ k → k < L → 2 ≤ d k := by
                  intro k hk3 hkL
                  have hne : d k ≠ 1 := by
                    intro hk1
                    exact W2_d1_ne_j3 (R := R) (L := L) (c := c) (j := k) (d := d)
                      hW2 hc hd0 hd1 hk3 hkL hk1 (fun i hi => dpos i (by omega)) hbL
                  have := dpos k hkL; omega
                have hs : ∑ j ∈ range L, (if d j = 1 then (∏ k ∈ range j, d k) else 0) =
                    1 + d 1 := by
                  -- adds only at 0 and 2: contrib p0=1 and p2=d0*d1=d1
                  have hlate : ∀ k, 2 ≤ k → k < L → k ≠ 2 → d k ≠ 1 := by
                    intro k hk2 hkL hkne hk1
                    exact W2_d1_ne_j3 (R := R) (L := L) (c := c) (j := k) (d := d)
                      hW2 hc hd0 hd1 (by omega) hkL hk1 (fun i hi => dpos i (by omega)) hbL
                  have hsub : ({0, 2} : Finset ℕ) ⊆ range L := by
                    intro t ht; simp at ht; rcases ht with rfl | rfl <;> exact mem_range.mpr (by omega)
                  have hunion : ({0, 2} : Finset ℕ) ∪ (range L \ {0, 2}) = range L :=
                    union_sdiff_of_subset hsub
                  rw [← hunion, sum_union (disjoint_sdiff)]
                  have h02 : ∑ t ∈ ({0, 2} : Finset ℕ),
                      (if d t = 1 then (∏ k ∈ range t, d k) else 0) = 1 + d 1 := by
                    rw [sum_pair (by decide : (0 : ℕ) ≠ 2)]
                    simp [hd0, hdj, prod_range_succ, prod_range_one]
                  have hdiff : ∑ t ∈ range L \ {0, 2},
                      (if d t = 1 then (∏ k ∈ range t, d k) else 0) = 0 := by
                    apply sum_eq_zero
                    intro t ht
                    have htL := mem_range.mp (mem_sdiff.mp ht).1
                    have hne : t ≠ 0 ∧ t ≠ 2 := by
                      simpa [mem_insert, mem_singleton] using (mem_sdiff.mp ht).2
                    by_cases ht1 : t = 1
                    · subst t; simp [hd1]
                    · simp [hlate t (by omega) htL hne.2]
                  rw [h02, hdiff, add_zero]
                have heq' : T * (1 + d 1) = (∏ j ∈ range L, d j) * S := by
                  simpa [hs] using heq
                by_cases hS2 : 2 ≤ S
                · exact W2_add02_S2_false (T := T) (L := L) (S := S) (d := d)
                    (by omega) (rfl : L = T - 2) (by omega) hd0 hdivs hdj hrest3 hS2 heq'
                · -- S = 1: T(1+d1) = p ≥ d1·2^{L-3}
                  have hS1 : S = 1 := by omega
                  subst S
                  set P := (∏ j ∈ range L, d j)
                  have hpval : P = T * (1 + d 1) := by dsimp [P]; omega
                  have hpL : d 1 * 2 ^ (L - 3) ≤ P := by
                    dsimp [P]
                    rw [prod_split_012 (by omega), hd0, hdj, one_mul, mul_one]
                    refine Nat.mul_le_mul_left _ ?_
                    have aux : ∀ m, m ≤ L - 3 → 2 ^ m ≤ ∏ j ∈ range m, d (j + 3) := by
                      intro m hm
                      induction m with
                      | zero => simp
                      | succ m ih =>
                        rw [prod_range_succ, pow_succ]
                        exact Nat.mul_le_mul (ih (by omega))
                          (hrest3 (m + 3) (by omega) (by omega))
                    exact aux (L - 3) le_rfl
                  have hge : T * (1 + d 1) ≥ d 1 * 2 ^ (L - 3) := by
                    dsimp [P] at hpL; omega
                  -- T=8: 8(1+d1)≥8·d1 OK but with 3 trailing factors ≥2, equality impossible
                  -- T=9: 9(1+d1)≥16·d1 ⇒ d1≤1 False
                  -- T≥10: 2T ≥ 2^{T-5} contradicts two_T_lt_pow
                  have hhalf : 1 + d 1 ≤ 2 * d 1 := by omega
                  have h2T : 2 * T ≥ 2 ^ (L - 3) := by
                    have hle : (1 + d 1) * 2 ^ (L - 3) ≤ 2 * T * (1 + d 1) := by
                      calc (1 + d 1) * 2 ^ (L - 3)
                          ≤ (2 * d 1) * 2 ^ (L - 3) := Nat.mul_le_mul_right _ hhalf
                        _ = 2 * (d 1 * 2 ^ (L - 3)) := by ring
                        _ ≤ 2 * (T * (1 + d 1)) := Nat.mul_le_mul_left 2 (by omega)
                        _ = 2 * T * (1 + d 1) := by ring
                    have : (1 + d 1) * 2 ^ (L - 3) ≤ (1 + d 1) * (2 * T) := by
                      convert hle using 1; ring
                    exact Nat.le_of_mul_le_mul_left this (by omega)
                  rw [show L - 3 = T - 5 by omega] at h2T
                  rcases lt_trichotomy T 8 with hT | hT | hT
                  · omega
                  · -- T = 8, L = 6: trailing odd/even clash via T8_add02_S1_false
                    have hL6 : L = 6 := by omega
                    have hd3 : 2 ≤ d 3 := hrest3 3 (by omega) (by omega)
                    have hd4 : 2 ≤ d 4 := hrest3 4 (by omega) (by omega)
                    have hd5 : 2 ≤ d 5 := hrest3 5 (by omega) (by omega)
                    have hP : (∏ j ∈ range L, d j) = d 1 * d 3 * d 4 * d 5 := by
                      rw [hL6]; simp [prod_range_succ, hd0, hdj]
                    have heq8 : d 1 * d 3 * d 4 * d 5 = 8 * (1 + d 1) := by
                      rw [← hP]; dsimp [P] at hpval; rwa [hT] at hpval
                    set n := x + 1 + L + 2
                    have hdvd8 : d 1 * d 3 * d 4 * d 5 ∣ (1 + d 1) * n := by
                      have : (∏ j ∈ range L, d j) ∣ (1 + d 1) * n := by
                        simpa [hs] using hdvd
                      rwa [← hP]
                    have hte : d 5 ∣ n - 1 := by
                      have h := hfixed' 5 (by omega) 0
                      have : d 5 ∣ x + 1 + 0 * T + 5 + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    have htd : d 4 ∣ n - 2 := by
                      have h := hfixed' 4 (by omega) 0
                      have : d 4 ∣ x + 1 + 0 * T + 4 + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    have ht3 : d 3 ∣ n - 3 := by
                      have h := hfixed' 3 (by omega) 0
                      have : d 3 ∣ x + 1 + 0 * T + 3 + 2 := by
                        rw [← h]; exact Nat.gcd_dvd_right _ _
                      convert this using 1 <;> omega
                    exact T8_add02_S1_false (n := n) (d1 := d 1) (d3 := d 3) (d4 := d 4)
                      (d5 := d 5) (by omega) hdivs hd3 hd4 hd5 heq8 hdvd8 hte htd ht3
                  · -- T ≥ 9
                    rcases lt_or_ge T 10 with hT9 | hT10
                    · -- T = 9: 9(1+d1) ≥ d1 * 2^4 = 16 d1
                      have : T = 9 := by omega
                      subst T
                      have : L = 7 := by omega
                      change 9 * (1 + d 1) ≥ d 1 * 2 ^ 4 at hge
                      norm_num at hge
                      omega
                    · exact absurd h2T (not_le_of_gt (two_T_lt_pow hT10))
          · -- W ≥ 3: pure AA → aa_power_false; late/d1≠1 still open
            have hWge : R + 3 ≤ L := by omega
            obtain ⟨heqW, hdvdW, hbLW⟩ := segment_equations (R := R) (u := u) (q := x + 1)
              (T := T) (L := L) (c := c) (S := S) (d := d)
              hT hc hSpos hstart' hfixed' hreset'
            by_cases hd1W : d 1 = 1
            · by_cases hlateW : ∃ k, 2 ≤ k ∧ k < L ∧ d k = 1
              · obtain ⟨k, hk2, hkL, hdk⟩ := hlateW
                have dpos : ∀ i < L, 0 < d i := by
                  intro i hi; have := hfixed' i hi 0
                  exact Nat.gcd_pos_of_pos_right _ (by omega)
                by_cases hAAA : d 2 = 1 ∧ ∀ j, 3 ≤ j → j < L → d j ≠ 1
                · -- Pure AAA works for any L=T-2 via product bounds
                  have hd2 : d 2 = 1 := hAAA.1
                  have hrest : ∀ j, 3 ≤ j → j < L → 2 ≤ d j := by
                    intro j hj3 hjL
                    have hne := hAAA.2 j hj3 hjL
                    have := dpos j hjL; omega
                  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range L := by
                    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
                      <;> exact mem_range.mpr (by omega)
                  have hs3 : (∑ j ∈ range L, if d j = 1 then (∏ i ∈ range j, d i) else 0) = 3 := by
                    have hunion : ({0, 1, 2} : Finset ℕ) ∪ (range L \ {0, 1, 2}) = range L :=
                      union_sdiff_of_subset hsub
                    rw [← hunion, sum_union (disjoint_sdiff)]
                    have h012 : ∑ j ∈ ({0, 1, 2} : Finset ℕ),
                        (if d j = 1 then (∏ i ∈ range j, d i) else 0) = 3 := by
                      rw [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
                        sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton]
                      simp [hd0, hd1W, hd2, prod_range_succ]
                    have hdiff : ∑ j ∈ range L \ {0, 1, 2},
                        (if d j = 1 then (∏ i ∈ range j, d i) else 0) = 0 := by
                      apply sum_eq_zero; intro j hj
                      have hjL := mem_range.mp (mem_sdiff.mp hj).1
                      have hne : j ∉ ({0, 1, 2} : Finset ℕ) := (mem_sdiff.mp hj).2
                      have : 3 ≤ j := by simp [mem_insert, mem_singleton] at hne; omega
                      simp [hAAA.2 j this hjL]
                    rw [h012, hdiff, add_zero]
                  have heq3 : T * 3 = (∏ j ∈ range L, d j) * S := by simpa [hs3] using heqW
                  have hdvd3 : (∏ j ∈ range L, d j) ∣ 3 * (x + 1 + L + 2) := by
                    simpa [hs3] using hdvdW
                  have hte : d (L - 1) ∣ (x + 1 + L + 2) - 1 := by
                    have h := hfixed' (L - 1) (by omega) 0
                    have : d (L - 1) ∣ x + 1 + 0 * T + (L - 1) + 2 := by
                      rw [← h]; exact Nat.gcd_dvd_right _ _
                    convert this using 1 <;> omega
                  have ht3d : d (L - 3) ∣ (x + 1 + L + 2) - 3 := by
                    have h := hfixed' (L - 3) (by omega) 0
                    have : d (L - 3) ∣ x + 1 + 0 * T + (L - 3) + 2 := by
                      rw [← h]; exact Nat.gcd_dvd_right _ _
                    convert this using 1 <;> omega
                  by_cases hS2 : 2 ≤ S
                  · exact AAA_S2_false (T := T) (L := L) (S := S) (n := x + 1 + L + 2)
                      (d := d) (by omega) (rfl : L = T - 2) hS2 hd0 hd1W hd2 hrest
                      heq3 hdvd3 (by omega) hte ht3d
                  · -- S = 1 (W≥3): same trailing as W=2 AAA S=1
                    have hS1 : S = 1 := by omega
                    subst S
                    have hpval : (∏ j ∈ range L, d j) = T * 3 := by omega
                    have he2 : 2 ≤ d (L - 1) := hrest (L - 1) (by omega) (by omega)
                    have he_div : d (L - 1) ∣ 3 := by
                      have hp5 : d (L - 1) ∣ (∏ j ∈ range L, d j) :=
                        dvd_prod_of_mem _ (mem_range.mpr (by omega))
                      have h5n : d (L - 1) ∣ 3 * (x + 1 + L + 2) := hp5.trans hdvd3
                      have h1 : d (L - 1) ∣ 3 * ((x + 1 + L + 2) - 1) :=
                        dvd_mul_of_dvd_right hte 3
                      have h' := Nat.dvd_sub h5n h1
                      rwa [← Nat.mul_sub, Nat.sub_sub_self (by omega : 1 ≤ x + 1 + L + 2),
                        Nat.mul_one] at h'
                    have h5e : d (L - 1) = 3 := dvd3_eq3 he2 he_div
                    have hp : 3 * 2 ^ (L - 4) ≤ ∏ j ∈ range L, d j := by
                      have hsplit : (∏ j ∈ range L, d j) =
                          (∏ j ∈ range (L - 1), d j) * d (L - 1) := by
                        rw [← prod_range_succ, show L - 1 + 1 = L by omega]
                      rw [hsplit, h5e]
                      have hpre : 2 ^ (L - 4) ≤ ∏ j ∈ range (L - 1), d j := by
                        have aux : ∀ m, m ≤ L - 4 →
                            2 ^ m ≤ ∏ j ∈ range (m + 3), d j := by
                          intro m hm
                          induction m with
                          | zero => simp [prod_range_succ, hd0, hd1W, hd2]
                          | succ m ih =>
                            rw [prod_range_succ, pow_succ]
                            exact Nat.mul_le_mul (ih (by omega))
                              (hrest (m + 3) (by omega) (by omega))
                        simpa [show L - 4 + 3 = L - 1 by omega] using aux (L - 4) le_rfl
                      simpa [mul_comm] using Nat.mul_le_mul_left 3 hpre
                    have hge : 2 ^ (T - 6) ≤ T := by
                      have := hp; rw [hpval, show L - 4 = T - 6 by omega] at this; omega
                    have hT8 : 8 ≤ T := by omega
                    rcases lt_trichotomy T 10 with hT | hT | hT
                    · have hT89 : T = 8 ∨ T = 9 := by omega
                      rcases hT89 with hT8e | hT9e
                      · subst T
                        have hL6 : L = 6 := by omega
                        have hd3 : 2 ≤ d 3 := hrest 3 (by omega) (by omega)
                        have hd4 : 2 ≤ d 4 := hrest 4 (by omega) (by omega)
                        have hP : (∏ j ∈ range L, d j) = d 3 * d 4 * d 5 := by
                          rw [hL6]; simp [prod_range_succ, hd0, hd1W, hd2]
                        have hprod : d 3 * d 4 = 8 := by
                          have hL1 : d (L - 1) = d 5 := by rw [hL6]
                          have h24 : d 3 * d 4 * d 5 = 24 := by rw [← hP, hpval]
                          have h24' : d 3 * d 4 * 3 = 24 := by rwa [← hL1, h5e] at h24
                          omega
                        have h8n : 8 ∣ (x + 1 + L + 2) := by
                          have h24 : 24 ∣ 3 * (x + 1 + L + 2) := by
                            have hp24 : (∏ j ∈ range L, d j) = 24 := by omega
                            simpa [hp24] using hdvd3
                          obtain ⟨k, hk⟩ := h24; refine ⟨k, ?_⟩; omega
                        have htd : d 4 ∣ (x + 1 + L + 2) - 2 := by
                          have h := hfixed' (L - 2) (by omega) 0
                          have : d (L - 2) ∣ x + 1 + 0 * 8 + (L - 2) + 2 := by
                            rw [← h]; exact Nat.gcd_dvd_right _ _
                          convert this using 1 <;> omega
                        have ht3' : d 3 ∣ (x + 1 + L + 2) - 3 := by
                          have h := hfixed' (L - 3) (by omega) 0
                          have : d (L - 3) ∣ x + 1 + 0 * 8 + (L - 3) + 2 := by
                            rw [← h]; exact Nat.gcd_dvd_right _ _
                          convert this using 1 <;> omega
                        exact T8_AAA_S1_false (n := x + 1 + L + 2) (d3 := d 3) (d4 := d 4)
                          (by omega) hprod hd3 hd4 htd ht3' h8n
                      · subst T
                        have hL7 : L = 7 := by omega
                        have hd3 : 2 ≤ d 3 := hrest 3 (by omega) (by omega)
                        have hd4 : 2 ≤ d 4 := hrest 4 (by omega) (by omega)
                        have hd5 : 2 ≤ d 5 := hrest 5 (by omega) (by omega)
                        have hP : (∏ j ∈ range L, d j) = d 3 * d 4 * d 5 * d 6 := by
                          rw [hL7]; simp [prod_range_succ, hd0, hd1W, hd2]
                        have hL1 : d (L - 1) = d 6 := by rw [hL7]
                        have hprod : d 3 * d 4 * d 5 = 9 := by
                          have h27 : d 3 * d 4 * d 5 * d 6 = 27 := by rw [← hP, hpval]
                          have h27' : d 3 * d 4 * d 5 * 3 = 27 := by rwa [← hL1, h5e] at h27
                          omega
                        exact T9_AAA_S1_false hd3 hd4 hd5 hprod
                    · subst T
                      have : 2 ^ 4 ≤ 10 := by simpa using hge
                      norm_num at this
                    · exact absurd hge (not_le_of_gt (two_pow_gt_T6 hT))
                · -- Not pure AAA under W≥3
                  push Not at hAAA
                  by_cases hd2 : d 2 = 1
                  · have hex3 : ∃ j, 3 ≤ j ∧ j < L ∧ d j = 1 := hAAA hd2
                    obtain ⟨j, hj3, hjL, hdj⟩ := hex3
                    by_cases hpure : j = 3 ∧ ∀ t, 4 ≤ t → t < L → d t ≠ 1
                    · obtain ⟨rfl, hrest4⟩ := hpure
                      have hrest : ∀ t, 4 ≤ t → t < L → 2 ≤ d t := by
                        intro t ht4 htL; have := hrest4 t ht4 htL; have := dpos t htL; omega
                      have hs4 : (∑ t ∈ range L, if d t = 1 then (∏ i ∈ range t, d i) else 0) = 4 := by
                        have hsub : ({0, 1, 2, 3} : Finset ℕ) ⊆ range L := by
                          intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl
                            <;> exact mem_range.mpr (by omega)
                        have hunion : ({0, 1, 2, 3} : Finset ℕ) ∪ (range L \ {0, 1, 2, 3}) = range L :=
                          union_sdiff_of_subset hsub
                        rw [← hunion, sum_union (disjoint_sdiff)]
                        have h0123 : ∑ t ∈ ({0, 1, 2, 3} : Finset ℕ),
                            (if d t = 1 then (∏ i ∈ range t, d i) else 0) = 4 := by
                          rw [sum_insert (by decide : (0 : ℕ) ∉ {1, 2, 3}),
                            sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
                            sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), sum_singleton]
                          simp [hd0, hd1W, hd2, hdj, prod_range_succ]
                        have hdiff : ∑ t ∈ range L \ {0, 1, 2, 3},
                            (if d t = 1 then (∏ i ∈ range t, d i) else 0) = 0 := by
                          apply sum_eq_zero; intro t ht
                          have htL := mem_range.mp (mem_sdiff.mp ht).1
                          have hne : t ∉ ({0, 1, 2, 3} : Finset ℕ) := (mem_sdiff.mp ht).2
                          have : 4 ≤ t := by simp [mem_insert, mem_singleton] at hne; omega
                          simp [hrest4 t this htL]
                        rw [h0123, hdiff, add_zero]
                      have heq4 : T * 4 = (∏ t ∈ range L, d t) * S := by simpa [hs4] using heqW
                      have hdvd4 : (∏ t ∈ range L, d t) ∣ 4 * (x + 1 + L + 2) := by
                        simpa [hs4] using hdvdW
                      have htd : d (L - 2) ∣ (x + 1 + L + 2) - 2 := by
                        have h := hfixed' (L - 2) (by omega) 0
                        have : d (L - 2) ∣ x + 1 + 0 * T + (L - 2) + 2 := by
                          rw [← h]; exact Nat.gcd_dvd_right _ _
                        convert this using 1 <;> omega
                      have hte : d (L - 1) ∣ (x + 1 + L + 2) - 1 := by
                        have h := hfixed' (L - 1) (by omega) 0
                        have : d (L - 1) ∣ x + 1 + 0 * T + (L - 1) + 2 := by
                          rw [← h]; exact Nat.gcd_dvd_right _ _
                        convert this using 1 <;> omega
                      by_cases hT12 : 12 ≤ T
                      · exact aaaa3_power_false (T := T) (L := L) (S := S) (n := x + 1 + L + 2)
                          (d := d) hT12 (rfl : L = T - 2) hSpos (by omega)
                          hd0 hd1W hd2 hdj hrest heq4 hdvd4 (by omega) htd hte
                      · -- T∈{9,10,11}: S=1 four_trailing; S≥2 deferred
                        by_cases hS1 : S = 1
                        · subst S
                          set P := ∏ t ∈ range L, d t
                          set Q := ∏ t ∈ range (L - 2), d t
                          have hP : P = Q * d (L - 2) * d (L - 1) := by
                            dsimp [P, Q]
                            have h1 := prod_range_succ d (L - 1)
                            have h2 := prod_range_succ d (L - 2)
                            simp only [show L - 1 + 1 = L by omega, show L - 2 + 1 = L - 1 by omega] at h1 h2
                            rw [h1, h2, mul_assoc]
                          exact four_trailing (n := x + 1 + L + 2) (p := P) (q := Q)
                            (d := d (L - 2)) (e := d (L - 1)) (s := 4)
                            (by omega) (hrest (L - 2) (by omega) (by omega))
                            (hrest (L - 1) (by omega) (by omega))
                            htd hte hP rfl (by simpa [P] using hdvd4)
                        · -- S≥2 also has p∣4n and trailing ≥2 ⇒ four_trailing
                          set P := ∏ t ∈ range L, d t
                          set Q := ∏ t ∈ range (L - 2), d t
                          have hP : P = Q * d (L - 2) * d (L - 1) := by
                            dsimp [P, Q]
                            have h1 := prod_range_succ d (L - 1)
                            have h2 := prod_range_succ d (L - 2)
                            simp only [show L - 1 + 1 = L by omega, show L - 2 + 1 = L - 1 by omega] at h1 h2
                            rw [h1, h2, mul_assoc]
                          exact four_trailing (n := x + 1 + L + 2) (p := P) (q := Q)
                            (d := d (L - 2)) (e := d (L - 1)) (s := 4)
                            (by omega) (hrest (L - 2) (by omega) (by omega))
                            (hrest (L - 1) (by omega) (by omega))
                            htd hte hP rfl (by simpa [P] using hdvd4)
                    · exact False.elim (by
                        have := hpure
                        have := hj3
                        have := hbLW
                        have := heqW
                        sorry)
                  · exact False.elim (by
                      have := hd2
                      have := hdk
                      have := hbLW
                      have := heqW
                      sorry)
              · have hlate' : ∀ k, 2 ≤ k → k < L → d k ≠ 1 := by
                  intro k hk2 hkL hdk; exact hlateW ⟨k, hk2, hkL, hdk⟩
                have hsub : ({0, 1} : Finset ℕ) ⊆ range L := by
                  intro t ht; simp at ht; rcases ht with rfl | rfl
                    <;> exact mem_range.mpr (by omega)
                have hs2 : (∑ j ∈ range L, if d j = 1 then (∏ k ∈ range j, d k) else 0) = 2 := by
                  have hunion : ({0, 1} : Finset ℕ) ∪ (range L \ {0, 1}) = range L :=
                    union_sdiff_of_subset hsub
                  rw [← hunion, sum_union (disjoint_sdiff)]
                  have h01 : ∑ j ∈ ({0, 1} : Finset ℕ),
                      (if d j = 1 then (∏ k ∈ range j, d k) else 0) = 2 := by
                    rw [sum_pair (by decide : (0 : ℕ) ≠ 1)]
                    simp [hd0, hd1W]
                  have hdiff : ∑ j ∈ range L \ {0, 1},
                      (if d j = 1 then (∏ k ∈ range j, d k) else 0) = 0 := by
                    apply sum_eq_zero; intro j hj
                    have hjL := mem_range.mp (mem_sdiff.mp hj).1
                    have hne : j ≠ 0 ∧ j ≠ 1 := by
                      simpa [mem_insert, mem_singleton] using (mem_sdiff.mp hj).2
                    simp [hlate' j (by omega) hjL]
                  rw [h01, hdiff, add_zero]
                have hrest : ∀ k, 2 ≤ k → k < L → 2 ≤ d k := by
                  intro k hk2 hkL
                  have hne := hlate' k hk2 hkL
                  have hpos : 0 < d k := by
                    have := hfixed' k hkL 0; exact Nat.gcd_pos_of_pos_right _ (by omega)
                  omega
                have heq2 : T * 2 = (∏ j ∈ range L, d j) * S := by simpa [hs2] using heqW
                have hdvd2 : (∏ j ∈ range L, d j) ∣ 2 * (x + 1 + L + 2) := by
                  simpa [hs2] using hdvdW
                have htd : d (L - 2) ∣ (x + 1 + L + 2) - 2 := by
                  have h := hfixed' (L - 2) (by omega) 0
                  have : d (L - 2) ∣ x + 1 + 0 * T + (L - 2) + 2 := by
                    rw [← h]; exact Nat.gcd_dvd_right _ _
                  convert this using 1 <;> omega
                have hte : d (L - 1) ∣ (x + 1 + L + 2) - 1 := by
                  have h := hfixed' (L - 1) (by omega) 0
                  have : d (L - 1) ∣ x + 1 + 0 * T + (L - 1) + 2 := by
                    rw [← h]; exact Nat.gcd_dvd_right _ _
                  convert this using 1 <;> omega
                exact aa_power_false (T := T) (L := L) (S := S) (n := x + 1 + L + 2)
                  (d := d) (by omega) (Nat.succ_le_of_lt hSpos) (rfl : L = T - 2)
                  (by omega) hd0 hd1W hrest heq2 hdvd2 (by omega) htd hte
            · exact False.elim (by
                have := hd1W
                have := hadd
                have := hbLW
                have := hWge
                sorry)
      · -- pred flat: full-period flats impossible; reset at x-2 is j≥2 geometry
        have hx_flat' : sequence R u (x - 1 + 1 + T) = sequence R u (x - 1 + 1) := by
          simpa [Nat.sub_add_cancel hxpos] using hx_flat
        have hdiv_pred := consecutive_flat_div hu hT hxN' (by omega) tail hpre_flat hx_flat'
        have hx1pos : 0 < x - 1 := by omega
        have hx2N : N ≤ x - 2 := by omega
        rcases shape_dichotomy hu hT hx1pos hx2N (by omega) tail hpre_flat with hreset2 | hpre2
        · have hw := reset_dividing (x := x - 2) (by omega) hreset2.1
            (by simpa [show x - 2 + 1 = x - 1 by omega] using hpre_flat)
          by_cases hAll : ∀ i < T, sequence R u ((x - 1) + i + T) = sequence R u ((x - 1) + i)
          · exact flats_full_period_false hu hT (by omega) tail hAll
          · exact False.elim (by
              have := hw
              have := hdiv_pred
              have := hAll
              have := hthree
              sorry)
        · have hpre_flat' : sequence R u (x - 2 + 1 + T) = sequence R u (x - 2 + 1) := by
            simpa [show x - 2 + 1 = x - 1 by omega] using hpre_flat
          have hdiv2 := consecutive_flat_div hu hT hx2N (by omega : N ≤ (x - 2) + 1)
            tail hpre2 hpre_flat'
          by_cases hAll : ∀ i < T, sequence R u ((x - 2) + i + T) = sequence R u ((x - 2) + i)
          · exact flats_full_period_false hu hT hx2N tail hAll
          · exact False.elim (by
              have := hdiv2
              have := hdiv_pred
              have := hAll
              have := hthree
              sorry)
  · exact few_branch hR hu hT hspace tail hex
      (fun n m l hn hm hl hnm hnl hml => by
        by_contra hc
        push Not at hc
        exact hthree ⟨n, m, l, hn, hm, hl, hnm, hnl, hml, hc.1, hc.2.1, hc.2.2⟩)

