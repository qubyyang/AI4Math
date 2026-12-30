import Mathlib

theorem Conjectures.Bsd.ClosureHwLegalStepPlanckOscillatorMalusDiagonalCharge : (∀ {ι : Type} (s : Finset ι) (m b l : ι → ℝ)
    (Ax Bx reward gap N Gg : ℝ),
    let base : ι → ℝ := fun i => (m i ^ 2 * b i ^ 2 * (1 - Real.exp (-(l i))) * (Real.sin (2 * l i) / 2) ^ 2 / (2 + l i ^ 2) ^ 3 / (1 + Real.log (1 + l i)) * Real.exp (-Real.sqrt (l i)) / Real.cosh (l i) / (1 + Real.exp (-(l i))) * Real.exp (-Real.exp (1 / l i)));
    let Ψ : ℝ := ∑ i ∈ s, (base i * (l i / (Real.exp (l i) - 1)));
    let ΨM : ℝ := ∑ i ∈ s, base i;
    let mass : ℝ := ∑ i ∈ s, m i ^ 2 / (1 + l i);
    (∀ i ∈ s, 0 < l i) →
    (0 ≤ Ax ∧ 0 ≤ Bx ∧ 2 ≤ N ∧ 0 ≤ Gg ∧ Ψ ≤ Ax * Bx) →
    (min (max Ψ |reward|) mass / (1 + Real.exp (-gap / 2)) ≤ (1 + Real.exp (-gap / 2)) * ((2 - 2 / N) * Gg) * mass) →
    0 ≤ Ψ ∧ Ψ ≤ ΨM ∧
    (min (max Ψ |reward|) mass) / (1 + Real.exp (-gap / 2)) ^ 2 ≤ ((2 - 2 / N) * Gg) * mass ∧
    Ψ / mass ≤ Ax * Bx / mass ∧
    min (max (Ψ / mass) (|reward| / mass)) 1 / (1 + Real.exp (-gap / 2)) ^ 2 ≤ ((2 - 2 / N) * Gg) ∧
    (∀ i ∈ s, 0 < l i / (Real.exp (l i) - 1) ∧ l i / (Real.exp (l i) - 1) < 1) ∧
    (∀ i ∈ s, (base i * (l i / (Real.exp (l i) - 1))) ≤ base i ∧ 0 ≤ base i) ∧
    0 ≤ mass ∧ 0 ≤ ΨM ∧ Ψ ≤ Ax * Bx ∧
    (min (max Ψ |reward|) mass) ≤ mass ∧ (min (max Ψ |reward|) mass) ≤ max Ψ |reward| ∧
    1 < (1 + Real.exp (-gap / 2)) ∧ 0 ≤ ((2 - 2 / N) * Gg) ∧ (min (max Ψ |reward|) mass) / ((1 + Real.exp (-gap / 2)) ^ 2 * mass) ≤ ((2 - 2 / N) * Gg)) := by
  intro ι s m b l Ax Bx reward gap N Gg base Ψ ΨM mass hl hlegal hgate
  rcases hlegal with ⟨_, _, hN, hG, hcap⟩
  have hratio : ∀ i ∈ s, 0 < l i / (Real.exp (l i) - 1) ∧
      l i / (Real.exp (l i) - 1) < 1 := by
    intro i hi
    have hx := hl i hi
    have he : l i + 1 < Real.exp (l i) := by
      first
      | exact Real.add_one_lt_exp (ne_of_gt hx)
      | have hh := Real.add_one_lt_exp (ne_of_gt hx)
        linarith
    have hd : 0 < Real.exp (l i) - 1 := by linarith
    exact ⟨div_pos hx hd, (div_lt_iff₀ hd).2 (by linarith)⟩
  have hbase : ∀ i ∈ s, 0 ≤ base i := by
    intro i hi
    have hx := hl i hi
    have he : 0 ≤ 1 - Real.exp (-(l i)) := by
      apply sub_nonneg.mpr
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hlog : 0 ≤ Real.log (1 + l i) :=
      Real.log_nonneg (by linarith)
    have hc := Real.cosh_pos (l i)
    dsimp [base]
    positivity
  have hterm : ∀ i ∈ s, base i * (l i / (Real.exp (l i) - 1)) ≤ base i ∧
      0 ≤ base i := by
    intro i hi
    refine ⟨?_, hbase i hi⟩
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hratio i hi).2.le (hbase i hi)
  have hΨ : 0 ≤ Ψ := by
    dsimp [Ψ]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hbase i hi) (hratio i hi).1.le
  have hΨM : Ψ ≤ ΨM := by
    dsimp [Ψ, ΨM]
    exact Finset.sum_le_sum fun i hi => (hterm i hi).1
  have hm : 0 ≤ mass := by
    dsimp [mass]
    apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (sq_nonneg _) (by linarith [hl i hi])
  let d : ℝ := 1 + Real.exp (-gap / 2)
  let c : ℝ := (2 - 2 / N) * Gg
  let q : ℝ := min (max Ψ |reward|) mass
  have hd₁ : 1 < d := by
    dsimp [d]
    linarith [Real.exp_pos (-gap / 2)]
  have hd : 0 < d := by linarith
  have hc : 0 ≤ c := by
    dsimp [c]
    have hn : 0 < N := by linarith
    have hh : (2 : ℝ) / N ≤ 2 := (div_le_iff₀ hn).2 (by linarith)
    exact mul_nonneg (sub_nonneg.mpr hh) hG
  change q / d ≤ d * c * mass at hgate
  have hq : q / d ^ 2 ≤ c * mass := by
    apply (div_le_iff₀ (pow_pos hd 2)).2
    calc
      q ≤ (d * c * mass) * d := (div_le_iff₀ hd).1 hgate
      _ = (c * mass) * d ^ 2 := by ring
  have hlast : q / (d ^ 2 * mass) ≤ c := by
    rcases hm.eq_or_lt with hz | hp
    · have hz' : mass = 0 := hz.symm
      simpa [hz'] using hc
    · calc
        q / (d ^ 2 * mass) = (q / d ^ 2) / mass := by rw [div_div]
        _ ≤ c := (div_le_iff₀ hp).2 hq
  have hnorm : min (max (Ψ / mass) (|reward| / mass)) 1 / d ^ 2 ≤ c := by
    rcases hm.eq_or_lt with hz | hp
    · have hz' : mass = 0 := hz.symm
      simpa [hz'] using hc
    · have hmax : max Ψ |reward| / mass = max (Ψ / mass) (|reward| / mass) := by
        by_cases h : Ψ ≤ |reward|
        · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hm)]
        · have h' : |reward| ≤ Ψ := le_of_not_ge h
          rw [max_eq_left h', max_eq_left (div_le_div_of_nonneg_right h' hm)]
      have hone : mass / mass = 1 := div_self hp.ne'
      have hmin : q / mass = min (max (Ψ / mass) (|reward| / mass)) 1 := by
        unfold q
        by_cases h : max Ψ |reward| ≤ mass
        · have h' := div_le_div_of_nonneg_right h hm
          rw [min_eq_left h, ← hmax, ← hone, min_eq_left h']
        · have h' : mass ≤ max Ψ |reward| := le_of_not_ge h
          have h'' := div_le_div_of_nonneg_right h' hm
          rw [min_eq_right h', ← hmax, ← hone, min_eq_right h'']
      rw [← hmin, div_div, mul_comm mass (d ^ 2)]
      exact hlast
  exact ⟨hΨ, hΨM, hq, div_le_div_of_nonneg_right hcap hm, hnorm, hratio, hterm,
    hm, hΨ.trans hΨM, hcap, min_le_right _ _, min_le_left _ _, hd₁, hc, hlast⟩
