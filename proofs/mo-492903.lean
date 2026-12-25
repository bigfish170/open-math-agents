import OMAStatements.S_mo_492903

-- Problem: Girard's alternate proof-theoretic ordinals
-- Upstream: formal-conjectures statements/mo-492903.lean:0 (declaration OMA.S_mo_492903.main)
-- Credit: @bigfish170 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open ONote Filter OMA.S_mo_492903

private lemma slowGrowing_def {o : ONote} {x} (e : fundamentalSequence o = x) :
    slowGrowing o =
      match
        (motive := (x : Option ONote ⊕ (ℕ → ONote)) → FundamentalSequenceProp o x → ℕ → ℕ)
        x, e ▸ fundamentalSequence_has_prop o with
      | Sum.inl none, _ => fun _ => 0
      | Sum.inl (some a), _ => fun i => slowGrowing a i + 1
      | Sum.inr f, _ => fun i => slowGrowing (f i) i := by
  subst x
  rw [slowGrowing]

private lemma slowGrowing_zero' {o : ONote} (h : fundamentalSequence o = Sum.inl none) :
    slowGrowing o = fun _ => 0 := by
  rw [slowGrowing_def h]

private lemma slowGrowing_succ' {o a : ONote} (h : fundamentalSequence o = Sum.inl (some a)) :
    slowGrowing o = fun i => slowGrowing a i + 1 := by
  rw [slowGrowing_def h]

private lemma slowGrowing_limit' {o : ONote} {f : ℕ → ONote}
    (h : fundamentalSequence o = Sum.inr f) :
    slowGrowing o = fun i => slowGrowing (f i) i := by
  rw [slowGrowing_def h]

private lemma slowGrowing_zero (i : ℕ) : slowGrowing 0 i = 0 := by
  rw [slowGrowing_zero' (o := 0) rfl]

private lemma slowGrowing_oadd (a : ONote) (m : ℕ+) (b : ONote) (i : ℕ) :
    slowGrowing (oadd a m b) i = (m : ℕ) * slowGrowing (oadd a 1 0) i + slowGrowing b i := by
  induction b generalizing a m with
  | zero =>
    rw [slowGrowing_zero, add_zero]
    induction m using PNat.recOn with
    | one => simp
    | succ m' ih =>
      have hm : (m' + 1 : ℕ+).natPred = (m' : ℕ) := by simp
      have hsucc : (m' : ℕ).succPNat = m' + 1 := by
        apply PNat.coe_inj.mp; simp
      have hpred : ((m' : ℕ) - 1).succPNat = m' := by
        apply PNat.coe_inj.mp; have := m'.pos; simp; omega
      have hfs_one := (rfl : fundamentalSequence (oadd a 1 0) = fundamentalSequence (oadd a 1 0))
      have hfs_m := (rfl : fundamentalSequence (oadd a (m' + 1) 0) = fundamentalSequence (oadd a (m' + 1) 0))
      rcases ea : fundamentalSequence a with (⟨_ | a'⟩ | f)
      · -- a = 0
        have ha : a = 0 := by
          have := fundamentalSequence_has_prop a
          rw [ea] at this; exact this
        subst ha
        have h1 : fundamentalSequence (oadd 0 1 0) = Sum.inl (some 0) := by
          simp [fundamentalSequence]
        have h2 : fundamentalSequence (oadd 0 (m' + 1) 0) = Sum.inl (some (oadd 0 m' 0)) := by
          simp [fundamentalSequence, ← PNat.natPred_add_one m']
          rcases hm' : m'.natPred with _ | k
          · have : m' = 1 := PNat.coe_inj.mp (by have := PNat.natPred_add_one m'; omega)
            subst this; rfl
          · have : (k + 1).succPNat = m' := PNat.coe_inj.mp (by have := PNat.natPred_add_one m'; simp; omega)
            rw [this]
        rw [slowGrowing_succ' h1, slowGrowing_succ' h2, slowGrowing_zero, ih]
        simp [Nat.add_mul]
      · -- a is successor of a'
        have hm1 : (1 : ℕ+).natPred = 0 := rfl
        have hmp : (m' + 1 : ℕ+).natPred = m'.natPred + 1 := by
          have := PNat.natPred_add_one m'; simp; omega
        have h1 : fundamentalSequence (oadd a 1 0) =
            Sum.inr (fun j => oadd a' j.succPNat 0) := by
          simp [fundamentalSequence, ea, hm1, zero_def]
        have h2 : fundamentalSequence (oadd a (m' + 1) 0) =
            Sum.inr (fun j => oadd a m' (oadd a' j.succPNat 0)) := by
          simp [fundamentalSequence, ea, hmp, zero_def]
          have : m'.natPred.succPNat = m' := by
            apply PNat.coe_inj.mp; exact PNat.natPred_add_one m'
          rw [this]
        rw [slowGrowing_limit' h1, slowGrowing_limit' h2]
        have hlt : oadd a' i.succPNat 0 < oadd a (m' + 1) 0 := by
          have := fundamentalSequence_has_prop (oadd a (m' + 1) 0)
          rw [h2] at this
          have hstep : oadd a' i.succPNat 0 < oadd a m' (oadd a' i.succPNat 0) := by
            have ha_pos : 0 < a.repr := by
              have hpa := fundamentalSequence_has_prop a
              rw [ea, fundamentalSequenceProp_inl_some] at hpa
              rw [hpa.1]; exact Order.succ_pos _
            rw [lt_def, repr, repr, repr_zero, add_zero]
            have hle : (a'.repr : Ordinal) < a.repr := by
              have hpa := fundamentalSequence_has_prop a
              rw [ea, fundamentalSequenceProp_inl_some] at hpa
              rw [hpa.1]; exact Order.lt_succ _
            have hterm_lt : Ordinal.omega0 ^ a'.repr * ((i.succPNat : ℕ) : Ordinal) <
                Ordinal.omega0 ^ a.repr * (m' : Ordinal) := by
              have h1 : Ordinal.omega0 ^ a'.repr * ((i.succPNat : ℕ) : Ordinal) <
                  Ordinal.omega0 ^ (a'.repr + 1) := by
                rw [Ordinal.opow_add, Ordinal.opow_one]
                exact (mul_lt_mul_iff_right₀ (Ordinal.opow_pos _ Ordinal.omega0_pos)).mpr
                  (Ordinal.natCast_lt_omega0 _)
              have h2 : Ordinal.omega0 ^ (a'.repr + 1) ≤ Ordinal.omega0 ^ a.repr := by
                apply Ordinal.opow_le_opow_right Ordinal.omega0_pos
                exact Order.add_one_le_of_lt hle
              have h3 : Ordinal.omega0 ^ a.repr ≤ Ordinal.omega0 ^ a.repr * (m' : Ordinal) := by
                calc Ordinal.omega0 ^ a.repr = Ordinal.omega0 ^ a.repr * 1 := (mul_one _).symm
                  _ ≤ Ordinal.omega0 ^ a.repr * (m' : Ordinal) := by
                    gcongr; exact_mod_cast m'.pos
              exact h1.trans_le (h2.trans h3)
            exact lt_add_of_pos_left _ (Ordinal.mul_pos (Ordinal.opow_pos _ Ordinal.omega0_pos)
              (by exact_mod_cast m'.pos))
          exact hstep.trans (this.2.1 i).2.1
        have hih_inner := slowGrowing_oadd a m' (oadd a' i.succPNat 0) i
        rw [hih_inner, ih]
        simp [Nat.add_mul]
        ring
      · -- a is limit f
        have hm1 : (1 : ℕ+).natPred = 0 := rfl
        have hmp : (m' + 1 : ℕ+).natPred = m'.natPred + 1 := by
          have := PNat.natPred_add_one m'; simp; omega
        have h1 : fundamentalSequence (oadd a 1 0) =
            Sum.inr (fun j => oadd (f j) 1 0) := by
          simp [fundamentalSequence, ea, hm1, zero_def]
        have h2 : fundamentalSequence (oadd a (m' + 1) 0) =
            Sum.inr (fun j => oadd a m' (oadd (f j) 1 0)) := by
          simp [fundamentalSequence, ea, hmp, zero_def]
          have : m'.natPred.succPNat = m' := by
            apply PNat.coe_inj.mp; exact PNat.natPred_add_one m'
          rw [this]
        rw [slowGrowing_limit' h1, slowGrowing_limit' h2]
        have hih_inner := slowGrowing_oadd a m' (oadd (f i) 1 0) i
        rw [hih_inner, ih]
        simp [Nat.add_mul]
        ring
  | oadd c n d ihc ihd =>
    rcases eb : fundamentalSequence (oadd c n d) with (⟨_ | b'⟩ | f)
    · have hprop := fundamentalSequence_has_prop (oadd c n d)
      rw [eb] at hprop
      exact absurd hprop (by simp)
    · have hfs : fundamentalSequence (oadd a m (oadd c n d)) =
          Sum.inl (some (oadd a m b')) := by
        simp [fundamentalSequence, eb]
      rw [slowGrowing_succ' hfs, slowGrowing_succ' eb]
      have hprop := fundamentalSequence_has_prop (oadd c n d)
      rw [eb, fundamentalSequenceProp_inl_some] at hprop
      have hb_lt : b' < oadd c n d := by
        rw [lt_def, hprop.1]; exact Order.lt_succ _
      have := slowGrowing_oadd a m b' i
      rw [this]; ring
    · have hfs : fundamentalSequence (oadd a m (oadd c n d)) =
          Sum.inr (fun j => oadd a m (f j)) := by
        simp [fundamentalSequence, eb]
      rw [slowGrowing_limit' hfs, slowGrowing_limit' eb]
      have hprop := fundamentalSequence_has_prop (oadd c n d)
      rw [eb, fundamentalSequenceProp_inr] at hprop
      have hb_lt : f i < oadd c n d := (hprop.2.1 i).2.1
      have := slowGrowing_oadd a m (f i) i
      exact this
termination_by (b, m)
decreasing_by
  all_goals first | (apply Prod.Lex.left; assumption) | (apply Prod.Lex.right; omega)

private lemma slowGrowing_omega_pow (a : ONote) (i : ℕ) :
    slowGrowing (oadd a 1 0) i = (i + 1) ^ slowGrowing a i := by
  rcases ea : fundamentalSequence a with (⟨_ | a'⟩ | f)
  · have ha : a = 0 := by
      have := fundamentalSequence_has_prop a
      rw [ea] at this; exact this
    subst ha
    have h1 : fundamentalSequence (oadd 0 1 0) = Sum.inl (some 0) := by
      simp [fundamentalSequence]
    rw [slowGrowing_succ' h1, slowGrowing_zero, slowGrowing_zero, pow_zero]
  · have h1 : fundamentalSequence (oadd a 1 0) =
        Sum.inr (fun j => oadd a' j.succPNat 0) := by
      simp [fundamentalSequence, ea, zero_def]
    rw [slowGrowing_limit' h1, slowGrowing_succ' ea]
    rw [slowGrowing_oadd, slowGrowing_zero, add_zero]
    have hlt : a' < a := by
      have := fundamentalSequence_has_prop a
      rw [ea, fundamentalSequenceProp_inl_some] at this
      rw [lt_def, this.1]; exact Order.lt_succ _
    rw [slowGrowing_omega_pow a' i]
    simp [pow_succ']
  · have h1 : fundamentalSequence (oadd a 1 0) =
        Sum.inr (fun j => oadd (f j) 1 0) := by
      simp [fundamentalSequence, ea, zero_def]
    rw [slowGrowing_limit' h1, slowGrowing_limit' ea]
    have hlt : f i < a := by
      have := fundamentalSequence_has_prop a
      rw [ea, fundamentalSequenceProp_inr] at this
      exact (this.2.1 i).2.1
    exact slowGrowing_omega_pow (f i) i
termination_by a

private def exp2 (m : ℕ) : ℕ := 2 ^ m

private def tower (k : ℕ) : ONote := (fun a => a.oadd 1 0)^[k] 0

private lemma tower_NF (k : ℕ) : (tower k).NF := by
  induction k with
  | zero => exact NF.zero
  | succ k ih =>
    change ((tower k).oadd 1 0).NF
    exact NF.oadd_zero _ ih

private lemma slowGrowing_tower (k i : ℕ) :
    slowGrowing (tower k) i = (fun m => (i + 1) ^ m)^[k] 0 := by
  induction k with
  | zero => simp [tower, slowGrowing_zero]
  | succ k ih =>
    simp only [tower, Function.iterate_succ_apply']
    rw [slowGrowing_omega_pow, ih]

private lemma id_le_pow (b m : ℕ) (hb : 2 ≤ b) : m ≤ b ^ m :=
  (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left hb m)

private lemma iter_mono {g : ℕ → ℕ} (hg_mono : Monotone g) (hg_le : ∀ m, m ≤ g m)
    {a b : ℕ} (hab : a ≤ b) (x : ℕ) : g^[a] x ≤ g^[b] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, Function.iterate_add_apply]
  exact Nat.le_of_le_of_eq (by
    induction d with
    | zero => simp
    | succ d ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.trans (hg_le _)) rfl

private lemma exp2_strict_lt (m : ℕ) : m < exp2 m :=
  Nat.lt_two_pow_self

private lemma exp2_mono : Monotone exp2 :=
  fun _ _ h => Nat.pow_le_pow_right (by norm_num) h

private lemma sq_le_two_pow (x : ℕ) (hx : 4 ≤ x) : x * x ≤ 2 ^ x := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h : x < 4
    · interval_cases x <;> norm_num at hx ⊢
    · have ih' := ih (by omega)
      have h1 : 2 * x + 1 ≤ x * x := by nlinarith
      calc (x + 1) * (x + 1) = x * x + (2 * x + 1) := by ring
        _ ≤ x * x + x * x := by omega
        _ = 2 * (x * x) := by ring
        _ ≤ 2 * 2 ^ x := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (x + 1) := by rw [pow_succ']

private lemma slowGrowing_le_exp2_iter (o : ONote) :
    ∃ k : ℕ, ∀ᶠ i in atTop, slowGrowing o i ≤ exp2^[k] i := by
  induction o with
  | zero =>
    exact ⟨0, Eventually.of_forall fun i => by simp [slowGrowing_zero]⟩
  | oadd a m b iha ihb =>
    obtain ⟨ka, hka⟩ := iha
    obtain ⟨kb, hkb⟩ := ihb
    let k := max ka kb
    refine ⟨k + 3, ?_⟩
    have hka' : ∀ᶠ i in atTop, slowGrowing a i ≤ exp2^[k] i := by
      filter_upwards [hka] with i hi
      exact hi.trans (iter_mono exp2_mono (fun x => (exp2_strict_lt x).le) (le_max_left _ _) i)
    have hkb' : ∀ᶠ i in atTop, slowGrowing b i ≤ exp2^[k] i := by
      filter_upwards [hkb] with i hi
      exact hi.trans (iter_mono exp2_mono (fun x => (exp2_strict_lt x).le) (le_max_right _ _) i)
    filter_upwards [hka', hkb', eventually_ge_atTop (max 4 (m : ℕ))] with i ha hb hi
    rw [slowGrowing_oadd, slowGrowing_omega_pow]
    set x := exp2^[k] i
    have hx_ge_i : i ≤ x := by
      have := iter_mono exp2_mono (fun t => (exp2_strict_lt t).le) (Nat.zero_le k) i
      simpa using this
    have hx4 : 4 ≤ x := (le_max_left 4 (m : ℕ)).trans (hi.trans hx_ge_i)
    have hxm : (m : ℕ) ≤ x := (le_max_right 4 (m : ℕ)).trans (hi.trans hx_ge_i)
    have hstep1 : (i + 1) ^ slowGrowing a i ≤ (i + 1) ^ x :=
      Nat.pow_le_pow_right (by omega) ha
    have hi1 : i + 1 ≤ 2 ^ x :=
      (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := i))).trans
        (Nat.pow_le_pow_right (by norm_num) hx_ge_i)
    have hstep2 : (i + 1) ^ x ≤ 2 ^ (2 ^ x) := by
      calc (i + 1) ^ x ≤ (2 ^ x) ^ x := Nat.pow_le_pow_left hi1 x
        _ = 2 ^ (x * x) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 ^ x) := Nat.pow_le_pow_right (by norm_num) (sq_le_two_pow x hx4)
    have hstep3 : (m : ℕ) * 2 ^ (2 ^ x) + x ≤ 2 ^ (2 ^ (2 ^ x)) := by
      have hm1 : (m : ℕ) + 1 ≤ 2 ^ x := by
        have := Nat.lt_two_pow_self (n := x); omega
      have h2x_le : x ≤ 2 ^ (2 ^ x) :=
        (Nat.lt_two_pow_self (n := x)).le.trans (Nat.lt_two_pow_self (n := 2 ^ x)).le
      have hsum : (m : ℕ) * 2 ^ (2 ^ x) + x ≤ ((m : ℕ) + 1) * 2 ^ (2 ^ x) := by
        rw [add_mul, one_mul]; omega
      have hpow_sum : 2 ^ x + 2 ^ x ≤ 2 ^ (2 ^ x) := by
        have hx2 : 2 ≤ 2 ^ x := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2x_ge : 2 * 2 ^ x ≤ 2 ^ (2 ^ x) := by
          have : 2 ^ (x + 1) ≤ 2 ^ (2 ^ x) := by
            apply Nat.pow_le_pow_right (by norm_num)
            have := sq_le_two_pow x hx4; nlinarith
          simpa [pow_succ'] using this
        omega
      calc (m : ℕ) * 2 ^ (2 ^ x) + x ≤ ((m : ℕ) + 1) * 2 ^ (2 ^ x) := hsum
        _ ≤ 2 ^ x * 2 ^ (2 ^ x) := Nat.mul_le_mul_right _ hm1
        _ = 2 ^ (2 ^ x + 2 ^ x) := by rw [← pow_add]
        _ ≤ 2 ^ (2 ^ (2 ^ x)) := Nat.pow_le_pow_right (by norm_num) hpow_sum
    have htarget : exp2^[k + 3] i = 2 ^ (2 ^ (2 ^ x)) := by
      simp [exp2, x, Function.iterate_succ_apply']
    rw [htarget]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ (hstep1.trans hstep2)) hb).trans hstep3

theorem OMA.solution : type_of% @OMA.S_mo_492903.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Part 1: Elementary f ↔ ∃ o : ONote, o.NF ∧ ∀ᶠ n, f n ≤ slowGrowing o n
    intro f
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨tower (k + 2), tower_NF (k + 2), ?_⟩
      filter_upwards [hk, eventually_ge_atTop 1] with n hn hn1
      rw [slowGrowing_tower]
      exact hn.trans (by
        have h1 : ∀ m, (fun x => 2 ^ x)^[k] m ≤ (fun x => (n + 1) ^ x)^[k] m := by
          induction k with
          | zero => intro m; simp
          | succ k ih =>
            intro m
            simp only [Function.iterate_succ_apply']
            exact (Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) _).trans
              (Nat.pow_le_pow_right (by omega) (ih m))
        have h2 : n ≤ (n + 1) ^ 1 := by omega
        have h3 : n ≤ (fun x => (n + 1) ^ x)^[2] 0 := by
          simp [Function.iterate_succ_apply']; omega
        have h4 : (fun x => (n + 1) ^ x)^[k] n ≤ (fun x => (n + 1) ^ x)^[k + 2] 0 := by
          rw [Function.iterate_add_apply]
          have hm : Monotone (fun x => (n + 1) ^ x) :=
            fun x y hxy => Nat.pow_le_pow_right (by omega) hxy
          exact hm.iterate k h3
        exact (h1 n).trans h4)
    · rintro ⟨o, _, ho⟩
      obtain ⟨k, hk⟩ := slowGrowing_le_exp2_iter o
      refine ⟨k, ?_⟩
      filter_upwards [ho, hk] with n h1 h2
      exact h1.trans h2
  · -- ¬ Dominates (fastGrowing 0)
    intro h
    have hf : Elementary exp2 := ⟨1, Eventually.of_forall fun n => by simp [exp2]⟩
    have := (h exp2 hf).and (eventually_ge_atTop 2)
    obtain ⟨n, hn, hn2⟩ := this.exists
    rw [fastGrowing_zero] at hn
    have : n + 1 < 2 ^ n := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h' : n < 2
        · interval_cases n <;> norm_num at hn2 ⊢
        · have := ih (by omega); simp [pow_succ'] at this ⊢; omega
    exact not_lt_of_ge hn this
  · -- ¬ Dominates (fastGrowing 1)
    intro h
    have hf : Elementary exp2 := ⟨1, Eventually.of_forall fun n => by simp [exp2]⟩
    obtain ⟨n, hn, hn3⟩ := ((h exp2 hf).and (eventually_ge_atTop 3)).exists
    rw [fastGrowing_one] at hn
    have : 2 * n < 2 ^ n := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h' : n < 3
        · interval_cases n <;> norm_num at hn3 ⊢
        · have := ih (by omega); simp [pow_succ'] at this ⊢; omega
    exact not_lt_of_ge hn this
  · -- ¬ Dominates (fastGrowing 2)
    intro h
    let f2 := fun n => exp2^[2] n
    have hf2 : Elementary f2 := ⟨2, Eventually.of_forall fun n => by simp [f2, exp2]⟩
    obtain ⟨n, hn, hn3⟩ := ((h f2 hf2).and (eventually_ge_atTop 3)).exists
    rw [fastGrowing_two] at hn
    have hlt1 : 2 * n < 2 ^ n := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h' : n < 3
        · interval_cases n <;> norm_num at hn3 ⊢
        · have := ih (by omega); simp [pow_succ'] at this ⊢; omega
    have hlt2 : 2 ^ n * n < 2 ^ (2 ^ n) := by
      calc 2 ^ n * n < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self) (by positivity)
        _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
        _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by norm_num) hlt1
    have hf2_eq : f2 n = 2 ^ (2 ^ n) := by simp [f2, exp2, Function.iterate_succ_apply']
    rw [hf2_eq] at hn
    exact not_lt_of_ge hn hlt2
  · -- Dominates (fastGrowing 3)
    intro f ⟨k, hk⟩
    have hfg3 : fastGrowing 3 = fun n => (fastGrowing 2)^[n] n := by
      rw [show (3 : ONote) = oadd 0 3 0 from rfl]
      exact @fastGrowing_succ (oadd 0 3 0) 2 rfl
    filter_upwards [hk, eventually_ge_atTop (max 1 k)] with n hn hn_ge
    rw [hfg3]
    have hn1 : 1 ≤ n := (le_max_left 1 k).trans hn_ge
    have hnk : k ≤ n := (le_max_right 1 k).trans hn_ge
    have hfg2_mono : Monotone (fastGrowing 2) := by
      rw [fastGrowing_two]
      intro a b hab
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hab) hab
    have hfg2_ge : ∀ m, m ≤ fastGrowing 2 m := by
      intro m; rw [fastGrowing_two]
      calc m = 1 * m := (one_mul m).symm
        _ ≤ 2 ^ m * m := Nat.mul_le_mul_right m (Nat.one_le_pow _ _ (by norm_num))
    have hcomp : ∀ j m, 1 ≤ m → (fun x => 2 ^ x)^[j] m ≤ (fastGrowing 2)^[j] m := by
      intro j
      induction j with
      | zero => intro m _; simp
      | succ j ih =>
        intro m hm
        simp only [Function.iterate_succ_apply']
        have hstep : 2 ^ (fun x => 2 ^ x)^[j] m ≤ fastGrowing 2 ((fun x => 2 ^ x)^[j] m) := by
          rw [fastGrowing_two]
          have hpos : 1 ≤ (fun x => 2 ^ x)^[j] m := by
            clear ih; induction j with
            | zero => exact hm
            | succ j ih' =>
              simp only [Function.iterate_succ_apply']
              exact Nat.one_le_pow _ _ (by norm_num)
          exact Nat.le_mul_of_pos_right _ hpos
        exact hstep.trans (hfg2_mono (ih m hm))
    exact hn.trans ((hcomp k n hn1).trans (iter_mono hfg2_mono hfg2_ge hnk n))
  · -- ∀ o : ONote, o.NF → ¬ Dominates (slowGrowing o)
    intro o _ hdom
    obtain ⟨k, hk⟩ := slowGrowing_le_exp2_iter o
    let fk := fun n => exp2^[k + 1] n
    have hfk : Elementary fk := ⟨k + 1, Eventually.of_forall fun n => by simp [fk, exp2]⟩
    obtain ⟨n, hn1, hn2⟩ := ((hdom fk hfk).and hk).exists
    have hlt : exp2^[k] n < exp2^[k + 1] n := by
      simp only [Function.iterate_succ_apply']
      exact exp2_strict_lt _
    exact not_lt_of_ge (hn1.trans hn2) hlt
  · -- Dominates slowGrowingEps
    intro f ⟨k, hk⟩
    filter_upwards [hk, eventually_ge_atTop (max 1 (k + 2))] with n hn hn_ge
    change f n ≤ slowGrowing (tower n) n
    rw [slowGrowing_tower]
    have hn1 : 1 ≤ n := (le_max_left 1 (k + 2)).trans hn_ge
    have hnk : k + 2 ≤ n := (le_max_right 1 (k + 2)).trans hn_ge
    have hm : Monotone (fun x => (n + 1) ^ x) :=
      fun x y hxy => Nat.pow_le_pow_right (by omega) hxy
    have h1 : (fun x => 2 ^ x)^[k] n ≤ (fun x => (n + 1) ^ x)^[k] n := by
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        exact (Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) _).trans
          (Nat.pow_le_pow_right (by omega) (ih hn (by omega)))
    have h3 : n ≤ (fun x => (n + 1) ^ x)^[2] 0 := by
      simp [Function.iterate_succ_apply']; omega
    have h4 : (fun x => (n + 1) ^ x)^[k] n ≤ (fun x => (n + 1) ^ x)^[k + 2] 0 := by
      rw [Function.iterate_add_apply]
      exact hm.iterate k h3
    have h5 : (fun x => (n + 1) ^ x)^[k + 2] 0 ≤ (fun x => (n + 1) ^ x)^[n] 0 :=
      iter_mono hm (fun x => id_le_pow (n + 1) x (by omega)) hnk 0
    exact hn.trans ((h1.trans h4).trans h5)
