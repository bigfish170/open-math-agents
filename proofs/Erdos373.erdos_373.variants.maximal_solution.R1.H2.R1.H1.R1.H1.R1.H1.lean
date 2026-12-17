import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

-- Step Erdos373....R1.H1: mid-range sieve impossible for 64 < n ≤ 442 (finite decide).
-- Credit: @bigfish170

namespace Erdos373Mid

open Nat

/-- For every `n` with `64 < n ≤ 442`, some prime `p ≤ 442` divides
`n.descFactorial 3` but `p.factorial` does not. -/
lemma sieve_fails_upto_442 :
    ∀ n : Fin 443, 64 < n.val →
      ∃ p : Fin 443, p.val.Prime ∧
        p.val ∣ n.val.descFactorial 3 ∧
        ¬ p.val.factorial ∣ n.val.descFactorial 3 := by
  set_option maxRecDepth 8192 in
  decide +kernel

end Erdos373Mid

theorem OMA.solution :
    OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hn h442 _hprimefree hsieve
  obtain ⟨p, hp, hdiv, hnot⟩ :=
    Erdos373Mid.sieve_fails_upto_442 ⟨n, Nat.lt_succ_of_le h442⟩ hn
  exact hnot (hsieve p.val hp hdiv)
-- nudge3