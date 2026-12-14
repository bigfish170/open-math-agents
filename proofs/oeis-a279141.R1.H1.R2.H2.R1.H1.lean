import OMAReductions.R_oeis_a279141_R1_H1_R2_H2_R1

-- Step oeis-a279141.R1.H1.R2.H2.R1.H1
-- Credit: @bigfish170
-- Odd-x sibling of the even window; grid encoding adapted from @abulafia123.

open OMA.S_oeis_a279141

namespace Rule137WindowOdd

private def grid : ℕ → ℕ → ℕ → Bool
  | 0, i, j => decide (i = 32 ∧ j = 32)
  | t + 1, i + 1, j + 1 =>
    (137 : ℕ).testBit ((grid t (i+1) (j+1)).toNat + 2 *
      ((grid t (i+2) (j+1)).toNat + (grid t i (j+1)).toNat +
       (grid t (i+1) (j+2)).toNat + (grid t (i+1) j).toNat))
  | _ + 1, _, _ => false

private theorem grid_eq (t i j : ℕ) (hi : t ≤ i) (hj : t ≤ j) :
    grid t i j = cell 137 t ((i : ℤ) - 32) ((j : ℤ) - 32) := by
  induction t generalizing i j with
  | zero =>
    rw [grid, cell, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    omega
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [grid, cell, ih (i+1) (j+1) (by omega) (by omega),
          ih (i+2) (j+1) (by omega) (by omega), ih i (j+1) (by omega) (by omega),
          ih (i+1) (j+2) (by omega) (by omega), ih (i+1) j (by omega) (by omega)]
        rw [show (↑(i+2 : ℕ) : ℤ) - 32 = ↑(i+1 : ℕ) - 32 + 1 by omega,
          show (i : ℤ) - 32 = ↑(i+1 : ℕ) - 32 - 1 by omega,
          show (↑(j+2 : ℕ) : ℤ) - 32 = ↑(j+1 : ℕ) - 32 + 1 by omega,
          show (j : ℤ) - 32 = ↑(j+1 : ℕ) - 32 - 1 by omega]

private theorem row (t x : ℕ) (ht : t ≤ 26) :
    cell 137 t x 4 = grid t (x + 32) 36 := by
  rw [grid_eq t _ _ (by omega) (by omega),
    show (↑(x+32 : ℕ) : ℤ) - 32 = x by omega]
  rfl

-- Write t = 15 + u and x = 2v + 1. Pairs with 2v+1 ≤ u < 10.
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem window : ∀ u : Fin 10, ∀ v : Fin 5, 2 * v.val + 1 ≤ u.val →
    grid (u.val + 17) (2 * v.val + 1 + 32) 36 =
      grid (u.val + 15) (2 * v.val + 1 + 32) 36 := by
  decide +kernel

end Rule137WindowOdd

theorem OMA.solution : OMA.R_oeis_a279141_R1_H1_R2_H2_R1.H1 := by
  intro t x hx hxt ht
  have hxbound : x ≤ 9 := by omega
  have hxodd : 2 * (x / 2) + 1 = x := by omega
  let u : Fin 10 := ⟨t - 15, by omega⟩
  let v : Fin 5 := ⟨x / 2, by omega⟩
  have hu : u.val = t - 15 := rfl
  have hv : v.val = x / 2 := rfl
  have hPrem : 2 * v.val + 1 ≤ u.val := by
    rw [hu, hv, hxodd]
    omega
  have h := Rule137WindowOdd.window u v hPrem
  rw [hu, hv, hxodd] at h
  have ht2 : t - 15 + 17 = t + 2 := by omega
  have ht0 : t - 15 + 15 = t := by omega
  rw [ht2, ht0] at h
  rw [Rule137WindowOdd.row (t + 2) x (by omega), Rule137WindowOdd.row t x (by omega)]
  exact h
