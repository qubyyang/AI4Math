import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreVaughanType1Type2ExponentialSumSplit : (letI := Classical.propDecidable;
∀ (U V X : ℕ) (Λ μ : ℕ → ℝ) (e : ℕ → ℂ),
  1 ≤ U → 1 ≤ V → U < X →
  (∀ k : ℕ, 1 ≤ k → (∑ d ∈ k.divisors, μ d) = if k = 1 then 1 else 0) →
  let L : ℕ → ℝ := fun m => ∑ d ∈ m.divisors, Λ d;
  let T₁ : ℕ → ℝ := fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ V), μ d * L (n / d);
  let T₂ : ℕ → ℝ := fun n => ∑ c ∈ n.divisors, ∑ a ∈ c.divisors.filter (fun a : ℕ => a ≤ U ∧ c / a ≤ V), Λ a * μ (c / a);
  let T₃ : ℕ → ℝ := fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => U < m ∧ V < n / m), Λ m * (∑ d ∈ (n / m).divisors.filter (fun d : ℕ => d ≤ V), μ d);
  ‖∑ n ∈ Finset.Ioc U X, (Λ n : ℂ) * e n‖ ≤
    ‖∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n‖ +
    ‖∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n‖ +
    ‖∑ n ∈ Finset.Ioc U X, (T₃ n : ℂ) * e n‖) := by
  intro U V X Λ μ e hU hV _ hμ L T₁ T₂ T₃
  have hvaughan : ∀ n ∈ Finset.Ioc U X, Λ n = T₁ n - T₂ n - T₃ n := by
    intro n hn
    have hUn : U < n := (Finset.mem_Ioc.mp hn).1
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le U) hUn)
    let M (m : ℕ) : ℝ :=
      ∑ d ∈ @Finset.filter ℕ (fun d : ℕ => d ≤ V) (fun _ => Classical.propDecidable _) (n / m).divisors, μ d
    -- Step 1: T₁ n = ∑ m ∈ n.divisors, Λ m * M m
    have hT1 : T₁ n = ∑ m ∈ n.divisors, Λ m * M m := by
      let S1 := (@Finset.filter ℕ (fun d : ℕ => d ≤ V) (fun _ => Classical.propDecidable _) n.divisors).sigma
        (fun d => (n / d).divisors)
      let S2 := n.divisors.sigma
        (fun m => @Finset.filter ℕ (fun d : ℕ => d ≤ V) (fun _ => Classical.propDecidable _) (n / m).divisors)
      have hL : T₁ n = ∑ x ∈ S1, μ x.1 * Λ x.2 := by
        dsimp only [T₁, L, S1]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma']
      have hR : (∑ m ∈ n.divisors, Λ m * M m) = ∑ y ∈ S2, Λ y.1 * μ y.2 := by
        dsimp only [M, S2]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma']
      rw [hL, hR]
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨d, m⟩ hx
        simp only [S1, S2, Finset.mem_sigma] at hx ⊢
        obtain ⟨hd, hm⟩ := hx
        have hd' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hd
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd'.1).1
        have hm_dvd : m ∣ n / d := (Nat.mem_divisors.mp hm).1
        have hdm_dvd : d * m ∣ n := by
          obtain ⟨q, hq⟩ := hm_dvd
          refine ⟨q, ?_⟩
          have h1 : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
          calc n = d * (n / d) := h1.symm
            _ = d * (m * q) := by rw [hq]
            _ = d * m * q := by ring
        have hm_dvd_n : m ∣ n := dvd_trans (dvd_mul_left m d) hdm_dvd
        have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd_n (Nat.pos_of_ne_zero hn0)
        have hd_dvd_nm : d ∣ n / m := by
          obtain ⟨q, hq⟩ := hdm_dvd
          refine ⟨q, ?_⟩
          have h2 : m * (n / m) = m * (d * q) := by
            rw [Nat.mul_div_cancel' hm_dvd_n, hq]; ring
          exact Nat.eq_of_mul_eq_mul_left hm_pos h2
        have hnm0 : n / m ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hm_dvd_n) hm_pos)
        exact ⟨Nat.mem_divisors.mpr ⟨hm_dvd_n, hn0⟩,
          (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
            ⟨Nat.mem_divisors.mpr ⟨hd_dvd_nm, hnm0⟩, hd'.2⟩⟩
      · intro ⟨d₁, m₁⟩ _ ⟨d₂, m₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Sigma.ext heq.2 (heq_of_eq heq.1)
      · intro ⟨m, d⟩ hy
        simp only [S1, S2, Finset.mem_sigma] at hy ⊢
        obtain ⟨hm, hd⟩ := hy
        have hd' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hd
        have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm).1
        have hd_dvd : d ∣ n / m := (Nat.mem_divisors.mp hd'.1).1
        have hdm_dvd : d * m ∣ n := by
          obtain ⟨q, hq⟩ := hd_dvd
          refine ⟨q, ?_⟩
          have h1 : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
          calc n = m * (n / m) := h1.symm
            _ = m * (d * q) := by rw [hq]
            _ = d * m * q := by ring
        have hd_dvd_n : d ∣ n := dvd_trans (dvd_mul_right d m) hdm_dvd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_n (Nat.pos_of_ne_zero hn0)
        have hm_dvd_nd : m ∣ n / d := by
          obtain ⟨q, hq⟩ := hdm_dvd
          refine ⟨q, ?_⟩
          have h2 : d * (n / d) = d * (m * q) := by
            rw [Nat.mul_div_cancel' hd_dvd_n, hq]; ring
          exact Nat.eq_of_mul_eq_mul_left hd_pos h2
        have hnd0 : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd_n) hd_pos)
        exact ⟨⟨d, m⟩, ⟨(@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
            ⟨Nat.mem_divisors.mpr ⟨hd_dvd_n, hn0⟩, hd'.2⟩,
          Nat.mem_divisors.mpr ⟨hm_dvd_nd, hnd0⟩⟩, rfl⟩
      · intro ⟨d, m⟩ _; ring
    -- Step 2: T₂ n = ∑ m ∈ n.divisors.filter (· ≤ U), Λ m * M m
    have hT2 : T₂ n =
        ∑ m ∈ @Finset.filter ℕ (fun m : ℕ => m ≤ U) (fun _ => Classical.propDecidable _) n.divisors,
          Λ m * M m := by
      let S1 := n.divisors.sigma (fun c =>
        @Finset.filter ℕ (fun a : ℕ => a ≤ U ∧ c / a ≤ V) (fun _ => Classical.propDecidable _) c.divisors)
      let S2 := (@Finset.filter ℕ (fun m : ℕ => m ≤ U) (fun _ => Classical.propDecidable _) n.divisors).sigma
        (fun m => @Finset.filter ℕ (fun d : ℕ => d ≤ V) (fun _ => Classical.propDecidable _) (n / m).divisors)
      have hL : T₂ n = ∑ x ∈ S1, Λ x.2 * μ (x.1 / x.2) := by
        dsimp only [T₂, S1]
        rw [Finset.sum_sigma']
      have hR : (∑ m ∈ @Finset.filter ℕ (fun m : ℕ => m ≤ U) (fun _ => Classical.propDecidable _) n.divisors,
          Λ m * M m) = ∑ y ∈ S2, Λ y.1 * μ y.2 := by
        dsimp only [M, S2]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma']
      rw [hL, hR]
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨c, a⟩ hx
        simp only [S1, S2, Finset.mem_sigma] at hx ⊢
        obtain ⟨hc, ha⟩ := hx
        have ha' := Finset.mem_filter.mp ha
        have hc_dvd : c ∣ n := (Nat.mem_divisors.mp hc).1
        have ha_dvd_c : a ∣ c := (Nat.mem_divisors.mp ha'.1).1
        have ha_dvd_n : a ∣ n := dvd_trans ha_dvd_c hc_dvd
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd_n (Nat.pos_of_ne_zero hn0)
        have hca_dvd_na : c / a ∣ n / a := by
          obtain ⟨q, hq⟩ := hc_dvd
          refine ⟨q, ?_⟩
          have h2 : a * (n / a) = a * (c / a * q) := by
            rw [Nat.mul_div_cancel' ha_dvd_n, ← mul_assoc, Nat.mul_div_cancel' ha_dvd_c, hq]
          exact Nat.eq_of_mul_eq_mul_left ha_pos h2
        have hna0 : n / a ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ha_dvd_n) ha_pos)
        exact ⟨(@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
            ⟨Nat.mem_divisors.mpr ⟨ha_dvd_n, hn0⟩, ha'.2.1⟩,
          (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
            ⟨Nat.mem_divisors.mpr ⟨hca_dvd_na, hna0⟩, ha'.2.2⟩⟩
      · intro ⟨c₁, a₁⟩ h1 ⟨c₂, a₂⟩ h2 heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        simp only [S1, Finset.mem_sigma] at h1 h2
        have ha₁ : a₁ ∣ c₁ := (Nat.mem_divisors.mp (Finset.mem_filter.mp h1.2).1).1
        have ha₂ : a₂ ∣ c₂ := (Nat.mem_divisors.mp (Finset.mem_filter.mp h2.2).1).1
        have hc : c₁ = c₂ := by
          rw [← Nat.mul_div_cancel' ha₁, ← Nat.mul_div_cancel' ha₂, heq.2, heq.1]
        exact Sigma.ext hc (heq_of_eq heq.1)
      · intro ⟨m, d⟩ hy
        simp only [S1, S2, Finset.mem_sigma] at hy ⊢
        obtain ⟨hm, hd⟩ := hy
        have hm' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm
        have hd' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hd
        have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm'.1).1
        have hd_dvd : d ∣ n / m := (Nat.mem_divisors.mp hd'.1).1
        have hmd_dvd : m * d ∣ n := by
          obtain ⟨q, hq⟩ := hd_dvd
          refine ⟨q, ?_⟩
          have h1 : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
          calc n = m * (n / m) := h1.symm
            _ = m * (d * q) := by rw [hq]
            _ = m * d * q := by ring
        have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (Nat.pos_of_ne_zero hn0)
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hm_dvd) hm_pos)
        have hmd0 : m * d ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hm_pos) (Nat.ne_of_gt hd_pos)
        refine ⟨⟨m * d, m⟩, ⟨Nat.mem_divisors.mpr ⟨hmd_dvd, hn0⟩,
          (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right m d, hmd0⟩, hm'.2,
              by rw [Nat.mul_div_cancel_left d hm_pos]; exact hd'.2⟩⟩, ?_⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Nat.mul_div_cancel_left d hm_pos
      · intro ⟨c, a⟩ _; rfl
    -- Step 3: Split ∑ m ∈ n.divisors, Λ m * M m into (m ≤ U), (U < m ∧ n/m ≤ V), (U < m ∧ V < n/m)
    let F_le := @Finset.filter ℕ (fun m : ℕ => m ≤ U) (fun _ => Classical.propDecidable _) n.divisors
    let F_mid := @Finset.filter ℕ (fun m : ℕ => U < m ∧ n / m ≤ V) (fun _ => Classical.propDecidable _) n.divisors
    let F_hi := @Finset.filter ℕ (fun m : ℕ => U < m ∧ V < n / m) (fun _ => Classical.propDecidable _) n.divisors
    have hdisj1 : Disjoint F_le F_mid := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm1).2
      have h2 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm2).2.1
      exact Nat.not_lt.mpr h1 h2
    have hdisj2 : Disjoint (F_le ∪ F_mid) F_hi := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h2 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm2).2
      rcases Finset.mem_union.mp hm1 with hm1' | hm1'
      · exact Nat.not_lt.mpr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm1').2 h2.1
      · exact Nat.not_lt.mpr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm1').2.2 h2.2
    have hunion : n.divisors = (F_le ∪ F_mid) ∪ F_hi := by
      ext m
      simp only [Finset.mem_union]
      constructor
      · intro hm
        by_cases h1 : m ≤ U
        · exact Or.inl (Or.inl ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hm, h1⟩))
        · have h1' : U < m := Nat.lt_of_not_le h1
          by_cases h2 : n / m ≤ V
          · exact Or.inl (Or.inr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hm, h1', h2⟩))
          · exact Or.inr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hm, h1', Nat.lt_of_not_le h2⟩)
      · rintro ((hm | hm) | hm)
        · exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm).1
        · exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm).1
        · exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm).1
    have hmid : (∑ m ∈ F_mid, Λ m * M m) = Λ n := by
      have hn_mem : n ∈ F_mid :=
        (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
          ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩, hUn, by rw [Nat.div_self (Nat.pos_of_ne_zero hn0)]; exact hV⟩
      rw [Finset.sum_eq_single n]
      · have hM_n : M n = 1 := by
          dsimp only [M]
          rw [Nat.div_self (Nat.pos_of_ne_zero hn0)]
          have hfilt : @Finset.filter ℕ (fun d : ℕ => d ≤ V) (fun _ => Classical.propDecidable _) (1 : ℕ).divisors = (1 : ℕ).divisors := by
            ext d
            simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), and_iff_left_iff_imp]
            intro hd
            exact (Nat.le_of_dvd Nat.zero_lt_one (Nat.mem_divisors.mp hd).1).trans hV
          rw [hfilt, hμ 1 le_rfl]
          simp
        rw [hM_n, mul_one]
      · intro m hm hmn
        have hm' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm
        have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm'.1).1
        have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (Nat.pos_of_ne_zero hn0)
        have hnm_pos : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hm_dvd) hm_pos
        have hnm_ne1 : n / m ≠ 1 := by
          intro h1
          apply hmn
          have := Nat.mul_div_cancel' hm_dvd
          rw [h1, mul_one] at this
          exact this
        have hM_m : M m = 0 := by
          dsimp only [M]
          have hfilt : @Finset.filter ℕ (fun d : ℕ => d ≤ V) (fun _ => Classical.propDecidable _) (n / m).divisors = (n / m).divisors := by
            ext d
            simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), and_iff_left_iff_imp]
            intro hd
            exact (Nat.le_of_dvd hnm_pos (Nat.mem_divisors.mp hd).1).trans hm'.2.2
          rw [hfilt, hμ (n / m) hnm_pos, ite_eq_right hnm_ne1]
        rw [hM_m, mul_zero]
      · intro hnot; exact (hnot hn_mem).elim
    have hsplit : T₁ n = T₂ n + Λ n + T₃ n := by
      rw [hT1, hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, ← hT2, hmid]
    linarith
  have hsum_eq :
      (∑ n ∈ Finset.Ioc U X, (Λ n : ℂ) * e n) =
        (∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n) -
        (∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n) -
        (∑ n ∈ Finset.Ioc U X, (T₃ n : ℂ) * e n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hvaughan n hn]
    push_cast
    ring
  rw [hsum_eq]
  have h1 := norm_sub_le
    ((∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n) - (∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n))
    (∑ n ∈ Finset.Ioc U X, (T₃ n : ℂ) * e n)
  have h2 := norm_sub_le
    (∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n)
    (∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n)
  linarith
