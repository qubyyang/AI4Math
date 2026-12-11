import Mathlib

private lemma ptc_tail_prod_ge (M : ℕ) :
    (39 : ℝ) / 40 + 1 / (4 * ((M + 10 : ℕ) : ℝ)) ≤
      ∏ m ∈ Finset.Icc 11 (M + 10), (1 - 1 / (4 * (m : ℝ) ^ 2)) := by
  induction M with
  | zero =>
    have hEmp : Finset.Icc 11 10 = ∅ := by decide
    rw [hEmp, Finset.prod_empty]
    norm_num
  | succ M ih =>
    have hIcc : Finset.Icc 11 (M + 1 + 10) = insert (M + 11) (Finset.Icc 11 (M + 10)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 11 ∉ Finset.Icc 11 (M + 10) := by simp
    rw [hIcc, Finset.prod_insert hnot]
    have hm_pos : (0 : ℝ) < (M + 11 : ℕ) := by positivity
    have hfac_nn : 0 ≤ (1 : ℝ) - 1 / (4 * ((M + 11 : ℕ) : ℝ) ^ 2) := by
      have h1 : (1 : ℝ) ≤ 4 * ((M + 11 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((M + 11 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M + 11 by omega)
        nlinarith
      rw [sub_nonneg, div_le_one (by positivity)]
      exact h1
    have hstep : ((39 : ℝ) / 40 + 1 / (4 * ((M + 1 + 10 : ℕ) : ℝ))) ≤
        (1 - 1 / (4 * ((M + 11 : ℕ) : ℝ) ^ 2)) * ((39 : ℝ) / 40 + 1 / (4 * ((M + 10 : ℕ) : ℝ))) := by
      have ha_pos : (0 : ℝ) < (M + 10 : ℕ) := by positivity
      have h1 : (1 - 1 / (4 * ((M + 11 : ℕ) : ℝ) ^ 2)) *
          ((39 : ℝ) / 40 + 1 / (4 * ((M + 10 : ℕ) : ℝ))) -
          ((39 : ℝ) / 40 + 1 / (4 * ((M + 1 + 10 : ℕ) : ℝ))) =
          (((M + 10 : ℕ) : ℝ) + 30) / (160 * ((M + 10 : ℕ) : ℝ) * ((M + 11 : ℕ) : ℝ) ^ 2) := by
        have hEq : ((M + 1 + 10 : ℕ) : ℝ) = ((M + 11 : ℕ) : ℝ) := by push_cast; ring
        have hEq2 : ((M + 11 : ℕ) : ℝ) = ((M + 10 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hEq]
        field_simp [ha_pos.ne', hm_pos.ne']
        rw [hEq2]
        ring
      have hpos : 0 ≤ (((M + 10 : ℕ) : ℝ) + 30) /
          (160 * ((M + 10 : ℕ) : ℝ) * ((M + 11 : ℕ) : ℝ) ^ 2) := by positivity
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hfac_nn)

private lemma ptc_prod_le_one {α : Type*} (w : Finset α) {f : α → ℝ}
    (hf0 : ∀ x ∈ w, 0 ≤ f x) (hf1 : ∀ x ∈ w, f x ≤ 1) :
    ∏ x ∈ w, f x ≤ 1 := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a u)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a u)
    have hu0 : 0 ≤ ∏ x ∈ u, f x :=
      Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
    have hu1 : ∏ x ∈ u, f x ≤ 1 :=
      ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
         (fun x hx => hf1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma ptc_prod_antitone {α : Type*} {s t : Finset α} {f : α → ℝ}
    (hst : s ⊆ t) (hf0 : ∀ x ∈ t, 0 ≤ f x) (hf1 : ∀ x ∈ t, f x ≤ 1) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hle1 : ∏ x ∈ t \ s, f x ≤ 1 :=
    ptc_prod_le_one (t \ s) (fun x hx => hf0 x (Finset.sdiff_subset hx))
      (fun x hx => hf1 x (Finset.sdiff_subset hx))
  have hnn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => hf0 x (hst hx)
  nlinarith

private lemma ptc_prime_le_19 {p : ℕ} (h3 : 3 ≤ p) (h19 : p ≤ 19) (hp : Nat.Prime p) :
    p ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
  interval_cases p <;> first | exact absurd hp (by decide) | decide

theorem Conjectures.Goldbach.ExploreDyadic2kPrimePowerTwinConstantLowerBound : (letI := Classical.propDecidable;
∀ (k P : ℕ), 1 ≤ k → 3 ≤ P →
  ((13 : ℝ) / 10) <
    2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 ^ k)),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)))) := by
  intro k P _ _
  -- Step 1: The second product is empty (no prime p ≥ 3 divides 2^k), hence equals 1.
  have hprod2 :
      (∏ p ∈ @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ p ∣ 2 ^ k)
          (fun _ => Classical.propDecidable _) (Finset.Icc 3 P),
        (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp2 : p ∣ 2 := hp.2.1.dvd_of_dvd_pow hp.2.2
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    exact absurd (le_trans hp.1.1 hle2) (by decide)
  rw [hprod2, mul_one]
  -- Step 2: Split primes in [3, P] into p ≤ 19 and p > 19.
  set S : Finset ℕ := (Finset.Icc 3 P).filter Nat.Prime
  have hS_congr :
      (∏ p ∈ @Finset.filter ℕ Nat.Prime (fun _ => Classical.propDecidable _) (Finset.Icc 3 P),
        (1 - 1 / (((p : ℝ) - 1) ^ 2))) =
      ∏ p ∈ S, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp [S]
  rw [hS_congr]
  set S_small : Finset ℕ := S.filter (fun p => p ≤ 19)
  set S_big : Finset ℕ := S.filter (fun p => ¬ p ≤ 19)
  let f : ℕ → ℝ := fun p => 1 - 1 / (((p : ℝ) - 1) ^ 2)
  have hf_bounds : ∀ p : ℕ, 3 ≤ p → 0 ≤ f p ∧ f p ≤ 1 := by
    intro p hp
    have hp1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.2 hp
      linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    dsimp [f]
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ ((p : ℝ) - 1) ^ 2)]
  have hsplit : (∏ p ∈ S, f p) = (∏ p ∈ S_small, f p) * (∏ p ∈ S_big, f p) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ 19) f).symm
  -- Step 3: Lower-bound S_small by the explicit product over {3, 5, 7, 11, 13, 17, 19}.
  let P7 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}
  have hsmall_sub : S_small ⊆ P7 := by
    intro p hp
    have h1 := Finset.mem_filter.1 hp
    have h2 := Finset.mem_filter.1 h1.1
    have h3 := Finset.mem_Icc.1 h2.1
    exact ptc_prime_le_19 h3.1 h1.2 h2.2
  have hsmall_lb : ∏ p ∈ P7, f p ≤ ∏ p ∈ S_small, f p :=
    ptc_prod_antitone hsmall_sub
      (fun p hp => (hf_bounds p (by fin_cases hp <;> decide)).1)
      (fun p hp => (hf_bounds p (by fin_cases hp <;> decide)).2)
  have hP7_val : ∏ p ∈ P7, f p =
      (3 / 4 : ℝ) * (15 / 16) * (35 / 36) * (99 / 100) * (143 / 144) * (255 / 256) * (323 / 324) := by
    simp only [P7, f]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    norm_num
  -- Step 4: Lower-bound S_big by mapping p ↦ p / 2 into Icc 11 (P / 2 + 10).
  let g : ℕ → ℝ := fun m => 1 - 1 / (4 * (m : ℝ) ^ 2)
  have hbig_odd : ∀ p ∈ S_big, 20 ≤ p ∧ p ≤ P ∧ Nat.Prime p ∧ p % 2 = 1 := by
    intro p hp
    have h1 := Finset.mem_filter.1 hp
    have h2 := Finset.mem_filter.1 h1.1
    have h3 := Finset.mem_Icc.1 h2.1
    have h20 : 20 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_not_ge h1.2)
    have hodd : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd h2.2 with rfl | hodd
      · exact absurd h20 (by decide)
      · exact hodd
    exact ⟨h20, h3.2, h2.2, hodd⟩
  have hbig_eq : ∏ p ∈ S_big, f p = ∏ m ∈ S_big.image (fun p => p / 2), g m := by
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hodd := (hbig_odd p hp).2.2.2
      have h2m : p = 2 * (p / 2) + 1 := by
        have := Nat.div_add_mod p 2
        rw [hodd] at this
        exact this.symm
      dsimp [f, g]
      have hcast : ((p : ℝ) - 1) = 2 * ((p / 2 : ℕ) : ℝ) := by
        have : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2m
        linarith
      rw [hcast]; ring
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 := (hbig_odd p₁ hp₁).2.2.2
      have h2 := (hbig_odd p₂ hp₂).2.2.2
      have e1 := Nat.div_add_mod p₁ 2
      have e2 := Nat.div_add_mod p₂ 2
      rw [h1] at e1; rw [h2] at e2; rw [heq] at e1
      exact e1.symm.trans e2
  have himg_sub : S_big.image (fun p => p / 2) ⊆ Finset.Icc 11 (P / 2 + 10) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨h20, hP, hprime, hodd⟩ := hbig_odd p hp
    have h23 : 22 ≤ p := by
      rcases Nat.eq_or_lt_of_le h20 with rfl | h21
      · exact absurd hodd (by decide)
      · rcases Nat.eq_or_lt_of_le h21 with rfl | h22
        · exact absurd hprime (by decide)
        · exact h22
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · exact Nat.le_div_iff_mul_le (by decide) |>.2 h23
    · exact le_trans (Nat.div_le_div_right hP) (Nat.le_add_right _ 10)
  have hbig_lb : (39 : ℝ) / 40 < ∏ p ∈ S_big, f p := by
    rw [hbig_eq]
    have h1 : ∏ m ∈ Finset.Icc 11 (P / 2 + 10), g m ≤ ∏ m ∈ S_big.image (fun p => p / 2), g m := by
      refine ptc_prod_antitone himg_sub ?_ ?_
      · intro m hm
        have hm11 : 11 ≤ m := (Finset.mem_Icc.1 hm).1
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (le_trans (by decide) hm11)
        dsimp [g]; rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
      · intro m hm
        dsimp [g]; linarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) ^ 2)]
    have h2 := ptc_tail_prod_ge (P / 2)
    have hpos : (0 : ℝ) < 1 / (4 * ((P / 2 + 10 : ℕ) : ℝ)) := by positivity
    linarith
  -- Step 5: Multiply lower bounds and close numerically.
  rw [hsplit]
  have hsmall_pos : (0 : ℝ) < ∏ p ∈ P7, f p := by rw [hP7_val]; norm_num
  have hmul : (∏ p ∈ P7, f p) * (39 / 40 : ℝ) < (∏ p ∈ S_small, f p) * (∏ p ∈ S_big, f p) := by
    nlinarith [hsmall_pos, hsmall_lb, hbig_lb]
  rw [hP7_val] at hmul
  linarith
