import Mathlib

theorem Conjectures.EdgePublic.TothKilledPropagation : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d →
(∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ β : ℝ, 1 ≤ β → ∀ j : ℕ,
  C * β ≤ (j : ℝ) →
  (4 * (d : ℝ) * β) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (-c * β)) ∧
(∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β →
  ∀ (V : Type) [Fintype V] (u v : V → ℝ),
  let profile := fun (z : V → ℝ) =>
    ∃ (n : ℕ) (s : ℕ → ℝ) (H : ℕ → ℝ → ℝ),
      s 0 = 0 ∧ β / 10 ≤ s n ∧
      H 0 0 ≤ 1 ∧ (∑ x, (z x) ^ 2) ≤ H n (s n) ∧
      (∀ i, i < n →
        s i ≤ s (i+1) ∧ ContinuousOn (H i) (Set.Icc (s i) (s (i+1))) ∧
        (∀ t ∈ Set.Icc (s i) (s (i+1)), 0 ≤ H i t) ∧
        H (i+1) (s (i+1)) ≤ H i (s (i+1)) ∧
        (∀ t ∈ Set.Ioo (s i) (s (i+1)), ∃ b : ℝ,
          HasDerivAt (H i) b t ∧ b ≤ -a * (H i t) ^ (1 + 2 / (d : ℝ))))
  profile u → profile v →
  |∑ x, u x * v x| ≤ C * β ^ (-(d : ℝ) / 2)))) := by
  classical
  intro d hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  constructor
  · refine ⟨1 + Real.exp 1 * (4 * d), 1, le_add_of_nonneg_right (by positivity),
      by norm_num, ?_⟩
    intro β hβ j hj
    have hp : 0 < β := by linarith
    apply le_of_mul_le_mul_left _ (Real.exp_pos (j : ℝ))
    rw [← Real.exp_add, show Real.exp (j : ℝ) = Real.exp 1 ^ j by
      simpa using Real.exp_nat_mul 1 j, ← mul_div_assoc, ← mul_pow]
    exact (Real.pow_div_factorial_le_exp (Real.exp 1 * (4 * (d : ℝ) * β)) (by positivity) j).trans
      (Real.exp_le_exp.mpr (by linarith))
  intro a ha
  let p := 2 / (d : ℝ)
  have hp : 0 < p := by unfold p; positivity
  let q := -(d : ℝ) / 2
  have hq : q ≤ 0 := by unfold q; linarith
  refine ⟨(a * p / 10) ^ q, by positivity, ?_⟩
  intro β hβ V inst u v profile hu hv
  have hβ' : 0 < β := by linarith
  have bound : ∀ z, profile z → (∑ x, (z x) ^ 2) ≤ (a * p / 10) ^ q * β ^ q := by
    intro z hz
    obtain ⟨n,s,H,hs,ht,_,he,steps⟩ := hz
    have aux : ∀ i, i ≤ n → 0 < H i (s i) → a * p * s i ≤ H i (s i) ^ (-p) := by
      intro i
      induction i with
      | zero =>
        intro _ h
        rw [hs] at h ⊢
        rw [mul_zero]
        positivity
      | succ i ih =>
        intro hi h
        obtain ⟨hle,hc,hn,drop,der⟩ := steps i hi
        have anti : AntitoneOn (H i) (Set.Icc (s i) (s (i+1))) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
          · rw [interior_Icc]
            intro t ht'
            obtain ⟨b,hb,_⟩ := der t ht'
            exact hb.differentiableAt.differentiableWithinAt
          · rw [interior_Icc]
            intro t ht'
            obtain ⟨b,hb,hb'⟩ := der t ht'
            rw [hb.deriv]
            exact hb'.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
              (Real.rpow_nonneg (hn t (Set.Ioo_subset_Icc_self ht')) _))
        have pos : ∀ t ∈ Set.Icc (s i) (s (i+1)), 0 < H i t :=
          fun t ht' => (h.trans_le drop).trans_le
            (anti ht' (Set.right_mem_Icc.mpr hle) ht'.2)
        have dc : ContinuousOn (fun t => H i t ^ (-p)) (Set.Icc (s i) (s (i+1))) :=
          hc.rpow_const (fun t ht' => Or.inl (pos t ht').ne')
        have diff : ∀ t ∈ Set.Ioo (s i) (s (i+1)), ∃ b : ℝ,
            HasDerivAt (fun x => H i x ^ (-p)) b t ∧ a * p ≤ b := by
          intro t ht'
          have hx := pos t (Set.Ioo_subset_Icc_self ht')
          obtain ⟨b,hb,hb'⟩ := der t ht'
          refine ⟨_, hb.rpow_const (p := -p) (Or.inl hx.ne'), ?_⟩
          change b ≤ -a * H i t ^ (1 + p) at hb'
          calc
            a * p = a * p * (H i t ^ (1+p) * H i t ^ (-p-1)) := by
              rw [← Real.rpow_add hx, show 1+p+(-p-1) = 0 by ring, Real.rpow_zero, mul_one]
            _ = (-a * H i t ^ (1+p)) * (-p) * H i t ^ (-p-1) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonpos_right hb' (by linarith)) (by positivity)
        have gain := (convex_Icc (s i) (s (i+1))).mul_sub_le_image_sub_of_le_deriv
          dc (C := a*p) (by
            rw [interior_Icc]
            intro t ht'
            obtain ⟨b,hb,_⟩ := diff t ht'
            exact hb.differentiableAt.differentiableWithinAt) (by
            rw [interior_Icc]
            intro t ht'
            obtain ⟨b,hb,hb'⟩ := diff t ht'
            rw [hb.deriv]
            exact hb') _ (Set.left_mem_Icc.mpr hle) _ (Set.right_mem_Icc.mpr hle) hle
        apply le_trans _ (Real.rpow_le_rpow_of_nonpos h drop (neg_nonpos.mpr hp.le))
        linarith [ih (by omega) (pos _ (Set.left_mem_Icc.mpr hle))]
    by_cases h : 0 < H n (s n)
    · have lower : a*p/10 * β ≤ H n (s n) ^ (-p) := by
        apply le_trans _ (aux n le_rfl h)
        linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ a*p by positivity)]
      have r := Real.rpow_le_rpow_of_nonpos (by positivity) lower hq
      rw [← Real.rpow_mul h.le, show -p * q = 1 by
        unfold p q
        field_simp
        <;> ring, Real.rpow_one, Real.mul_rpow (by positivity) hβ'.le] at r
      exact he.trans r
    exact he.trans ((le_of_not_gt h).trans (by positivity))
  have hu' := bound u hu
  have hv' := bound v hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  change _ ≤ ((a*p/10)^q * β^q)^2
  rw [sq ((a*p/10)^q * β^q)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v).trans
    (mul_le_mul hu' hv' (by positivity) (by positivity))
