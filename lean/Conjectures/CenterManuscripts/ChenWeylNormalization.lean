import Mathlib

open Filter

theorem Conjectures.CenterManuscripts.ChenWeylNormalization : (by
  classical
  exact ∀ (ι : Type) (e : ι → ℝ) (a c : ℝ), 0 < a → (∀ i, 0 < e i) → Filter.Tendsto (fun x : ℝ => (Nat.card {i : ι // a*e i ≤ x} : ℝ)/x) Filter.atTop (nhds c) → Filter.Tendsto (fun t : ℝ => (Nat.card {i : ι // Real.sqrt |e i - 1/4| ≤ t} : ℝ)/t^2) Filter.atTop (nhds (a*c))) := by
  intro ι e a c ha he h
  have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide)
  have hshift : Tendsto (fun t : ℝ => t ^ 2 + 1 / 4) atTop atTop :=
    tendsto_atTop_mono (fun t => by linarith) hsq
  have hsmall : Tendsto (fun t : ℝ => (a / 4) / t ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hscale : Tendsto (fun t : ℝ => a * (t ^ 2 + 1 / 4) / t ^ 2) atTop (nhds a) := by
    have hsum : Tendsto (fun t : ℝ => a + (a / 4) / t ^ 2) atTop (nhds a) := by
      simpa only [add_zero] using hsmall.const_add a
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp <;> ring
  rw [mul_comm a c]
  refine ((h.comp (hshift.const_mul_atTop ha)).mul hscale).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hcard : Nat.card {i : ι // a * e i ≤ a * (t ^ 2 + 1 / 4)} =
      Nat.card {i : ι // Real.sqrt |e i - 1 / 4| ≤ t} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    rw [mul_le_mul_iff_right₀ ha, Real.sqrt_le_iff, abs_le]
    constructor
    · intro hi
      exact ⟨by linarith, by nlinarith [he i], by linarith⟩
    · rintro ⟨_, _, hi⟩
      linarith
  have hx : a * (t ^ 2 + 1 / 4) ≠ 0 := by positivity
  rw [Function.comp_apply, hcard, ← mul_div_assoc, div_mul_cancel₀ _ hx]
