import Mathlib

open MeasureTheory

theorem Conjectures.EdgePublic.TothReturnEnergyAbsorption : (by
  classical
  exact (∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧
∀ (d : ℕ), 3 ≤ d → ∀ (β L q m b δ r D J N direct : ℝ),
0 < β → 0 < L → 0 < q → q ≤ 1 → 1 ≤ m → 0 ≤ b →
0 ≤ δ → 0 ≤ D → 0 ≤ J → 0 ≤ N → q * N ≤ D →
∀ (U : Type) [MeasurableSpace U] (ν : MeasureTheory.Measure U) [MeasureTheory.IsProbabilityMeasure ν]
  (E F : Bool → U → ℝ),
let avg := fun h : U → ℝ => MeasureTheory.integral ν h
(∀ i, MeasureTheory.Integrable (E i) ν ∧ MeasureTheory.Integrable (F i) ν ∧
  avg (E i) ≤ 3 * D / β ∧
  (∀ u, 0 ≤ E i u ∧ F i u ≤ C * m * δ + Real.sqrt (J * E i u) +
    C * m * L ^ (-(d : ℝ) / 2) * Real.sqrt N)) →
direct ≤ C * m * (δ + b * β ^ (-(d : ℝ) / 2)) →
m * r = direct + avg (F false) + avg (F true) - D →
r + D / (2 * m) ≤ K * (δ + b * β ^ (-(d : ℝ) / 2) + J / (m * β) +
  m * L ^ (-(d : ℝ)) / q))) := by
  intro C hC
  let K := 12 + 3 * C + 4 * C ^ 2
  have hc : 0 < C := by linarith
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro d _ β L q m b δ r D J N direct hβ hL hq _ hm hb hδ hD hJ hN hpin
  intro U _ ν _ E F
  dsimp only
  intro h hd hr
  have hm' : 0 < m := by linarith
  have young (x a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z)
      (hs : x ^ 2 ≤ 4 * a * z) : x ≤ a + z := by
    by_contra! ht
    nlinarith [sq_nonneg (a - z), mul_pos (sub_pos.mpr ht) (show 0 < x + (a + z) by linarith)]
  let P := L ^ (-(d : ℝ))
  have hp : 0 < P := by unfold P; positivity
  have hs : (L ^ (-(d : ℝ) / 2)) ^ 2 = P := by
    rw [sq, ← Real.rpow_add hL, add_halves]
  have pin : C * m * L ^ (-(d : ℝ) / 2) * Real.sqrt N ≤
      D / 8 + 2 * C ^ 2 * (m ^ 2 * P / q) := by
    apply young _ _ _ (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt hN, mul_pow, hs]
    field_simp
    linarith only [hpin]
  have bound (i : Bool) : integral ν (F i) ≤
      C * m * δ + 6 * (J / β) + 2 * C ^ 2 * (m ^ 2 * P / q) + D / 4 := by
    obtain ⟨he, hf, hav, hu⟩ := h i
    let A := C * m * δ + 6 * (J / β) + 2 * C ^ 2 * (m ^ 2 * P / q) + D / 8
    have hi : integral ν (F i) ≤ ∫ u, A + (β / 24) * E i u ∂ν := by
      apply integral_mono hf ((integrable_const A).add (he.const_mul (β / 24)))
      intro u
      obtain ⟨he0, hfu⟩ := hu u
      have hj : Real.sqrt (J * E i u) ≤ β / 24 * E i u + 6 * (J / β) := by
        apply young _ _ _ (by positivity) (by positivity)
        rw [Real.sq_sqrt (by positivity)]
        exact le_of_eq (by field_simp <;> ring)
      change F i u ≤ A + β / 24 * E i u
      unfold A
      linarith
    rw [integral_add (integrable_const A) (he.const_mul (β / 24)),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hi
    unfold A at hi
    linarith [(le_div_iff₀ hβ).mp hav]
  let B := b * β ^ (-(d : ℝ) / 2)
  have hB : 0 ≤ B := by unfold B; positivity
  have h1 : 3 * C ≤ K := by unfold K; nlinarith
  have h2 : 12 ≤ K := by unfold K; nlinarith
  have h3 : 4 * C ^ 2 ≤ K := by unfold K; linarith
  apply (mul_le_mul_iff_right₀ hm').mp
  change m * (r + D / (2 * m)) ≤ m * (K * (δ + B + J / (m * β) + m * P / q))
  rw [show m * (r + D / (2 * m)) = m * r + D / 2 by field_simp <;> ring,
      show m * (K * (δ + B + J / (m * β) + m * P / q)) =
        K * (m * (δ + B) + J / β + m ^ 2 * P / q) by field_simp <;> ring]
  change direct ≤ C * m * (δ + B) at hd
  linarith only [hr, hd, bound false, bound true,
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ m * (δ + B) by positivity),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ J / β by positivity),
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ m ^ 2 * P / q by positivity),
    show 0 ≤ C * m * B by positivity]
