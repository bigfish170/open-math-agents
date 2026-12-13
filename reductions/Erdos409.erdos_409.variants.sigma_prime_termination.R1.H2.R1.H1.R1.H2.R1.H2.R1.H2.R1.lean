import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step
--   Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- (the odd SQUARE tail `n > 9801` of the Erdős 409 σ-orbit chain).
-- Credit: @bigfish170
-- Reuses the `step`/`step_eq` kernel-evaluation pattern and the idx/val window method of
-- reductions/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean.

/-!
# Erdős 409 (σ-prime termination): next kernel-checked window of the odd SQUARE tail

The parent step asks: every odd square `n > 9801` reaches a prime under `m ↦ σ m - 1`.

This file proves outright, with no `sorry`, no extra axiom and no `native_decide`, the window
`9801 < n ≤ 14641` — all 11 odd squares `101^2 … 121^2` — and leaves the strictly narrower
residual tail `n > 14641` as `H2`:

* `H1` — the window `9801 < n ≤ 14641` for odd squares (proved below, `window`);
* `H2` — the open tail `n > 14641` for odd squares;
* `main` — `H1 → H2 →` the parent step.

Method. Each case carries its explicit stopping index and its endpoint prime. The iterate
`step^[…] ((101 + 2 i)^2)` is evaluated by the kernel (`decide +kernel`) and the endpoint
primality is checked by `norm_num`. Largest endpoint here: `53759`.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- The window `9801 < n ≤ 14641` of the odd square tail, proved below. -/
def H1 : Prop := ∀ n : ℕ, 9801 < n → n ≤ 14641 → Odd n → IsSquare n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- The open odd square tail `n > 14641`. -/
def H2 : Prop := ∀ n : ℕ, 14641 < n → Odd n → IsSquare n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- `σ n - 1`, evaluated from the factorization formula so that the kernel never unfolds the
noncomputable divisor set. -/
private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq : step = fun n => ArithmeticFunction.sigma 1 n - 1 := by
  funext n
  by_cases h : n = 0
  · simp [h, step]
  · rw [step, if_neg h, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h]

private theorem step_pow (k n : ℕ) :
    step^[k] n = (fun m => ArithmeticFunction.sigma 1 m - 1)^[k] n := by
  rw [step_eq]

/-- The stopping index of the odd square `(101 + 2 i)^2`. -/
private def idx : List ℕ := [2, 2, 3, 3, 8, 3, 6, 5, 3, 2, 5]

/-- The endpoint prime reached by the odd square `(101 + 2 i)^2`. -/
private def val : List ℕ :=
  [22031, 21839, 49919, 32999, 51599, 39503, 35159, 53759, 49727, 28307, 53759]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Odd squares `9801 < k^2 ≤ 14641` (`k = 101, 103, …, 121`) reach their listed prime at their
listed index. -/
private theorem table (i : Fin 11) :
    (step^[idx.getD i.val 0] ((101 + 2 * i.val) ^ 2)) = val.getD i.val 0 ∧
      Nat.Prime (val.getD i.val 0) := by
  refine ⟨?_, ?_⟩
  · fin_cases i <;> decide +kernel
  · fin_cases i <;> (simp only [val, List.getD_cons_zero, List.getD_cons_succ]; norm_num)

/-- The reduction: the kernel-checked window plus the strictly narrower open tail. -/
theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hodd hsq
  by_cases hw : n ≤ 14641
  · exact h1 n (by omega) hw hodd hsq
  · exact h2 n (by omega) hodd hsq

/-- The window: odd squares `9801 < n ≤ 14641` reach a prime. -/
theorem window : H1 := by
  intro n h9801 hB hodd hsq
  obtain ⟨k, hk⟩ := hsq.exists_sq
  have hko : Odd k := by
    rcases Nat.even_or_odd k with he | ho
    · exfalso
      obtain ⟨r, hr⟩ := he
      have h2 : Even (k ^ 2) := ⟨2 * (r * r), by rw [hr]; ring⟩
      rw [hk] at hodd
      exact (Nat.not_odd_iff_even.mpr h2) hodd
    · exact ho
  obtain ⟨u, hu⟩ := hko
  have hk101 : 101 ≤ k := by
    by_contra! h
    have hle : k ≤ 99 := by omega
    have hle' : k ^ 2 ≤ 99 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← hk] at hle'
    omega
  have hkB : k ≤ 121 := by
    by_contra! h
    have hge : 123 ≤ k := by omega
    have hge' : 123 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← hk] at hge'
    omega
  set i : Fin 11 := ⟨(k - 101) / 2, by omega⟩ with hi
  have hival : i.val = (k - 101) / 2 := by rw [hi]
  obtain ⟨hval, hprime⟩ := table i
  refine ⟨idx.getD i.val 0, ?_⟩
  have hidx : 101 + 2 * i.val = k := by omega
  rw [← step_pow, hk, ← hidx, hval]
  exact hprime

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
