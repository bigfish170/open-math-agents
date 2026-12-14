import OMAReductions.R_oeis_a279144_R1_H2_R2_H2_R1_H2_R1

-- Step oeis-a279144.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a279144.R1.H2.R2.H2.R1.H2.R1
-- Credit: @bigfish170
-- Finite window t = 13..18: XOR of cells (6,1), (8,1), (7,2) is false.
-- Uses @qu1r0ra's checked grid (via open private cell_eq_gridVal).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a279144.R1.lean#L144-L177 (via LTS Wiki)

open private cell_eq_gridVal from OMAReductions.R_oeis_a279144_R1
open OMA.S_oeis_a279144

theorem OMA.solution : OMA.R_oeis_a279144_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro t hl hu
  have h₁ := cell_eq_gridVal t (by omega) (6 : ℤ) 1
  have h₂ := cell_eq_gridVal t (by omega) (8 : ℤ) 1
  have h₃ := cell_eq_gridVal t (by omega) (7 : ℤ) 2
  simp only [h₁, h₂, h₃]
  interval_cases t <;> decide +kernel
