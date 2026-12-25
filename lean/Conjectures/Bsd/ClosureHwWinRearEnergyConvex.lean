import Mathlib
import Conjectures.Bsd.ClosureExportErZeromacro

open Conjectures.Bsd.ErZeroMacro.Win

theorem Conjectures.Bsd.ClosureHwWinRearEnergyConvex : (∀ f : ℝ → ℝ, Conjectures.Bsd.ErZeroMacro.Win.IsTap f → IsClosed (Conjectures.Bsd.ErZeroMacro.Win.cone Conjectures.Bsd.ErZeroMacro.Win.cell) ∧ (∀ x y : ℝ × ℝ, x ∈ Conjectures.Bsd.ErZeroMacro.Win.cone Conjectures.Bsd.ErZeroMacro.Win.cell → y ∈ Conjectures.Bsd.ErZeroMacro.Win.cone Conjectures.Bsd.ErZeroMacro.Win.cell → Conjectures.Bsd.ErZeroMacro.Win.energy (Conjectures.Bsd.ErZeroMacro.Win.rear f) (x + y) ≤ Conjectures.Bsd.ErZeroMacro.Win.energy (Conjectures.Bsd.ErZeroMacro.Win.rear f) x + Conjectures.Bsd.ErZeroMacro.Win.energy (Conjectures.Bsd.ErZeroMacro.Win.rear f) y) ∧ ConvexOn ℝ (Conjectures.Bsd.ErZeroMacro.Win.cone Conjectures.Bsd.ErZeroMacro.Win.cell) (Conjectures.Bsd.ErZeroMacro.Win.energy (Conjectures.Bsd.ErZeroMacro.Win.rear f))) := by
  intro f hf
  have mem (x : ℝ × ℝ) : x ∈ cone cell ↔ 0 ≤ x.2 ∧ x.2 ≤ x.1 := by
    constructor
    · rintro (rfl | ⟨hx, hlo, hhi⟩)
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨by simpa using (le_div_iff₀ hx).mp hlo,
               by simpa using (div_le_iff₀ hx).mp hhi⟩
    · rintro ⟨hlo, hhi⟩
      rcases (hlo.trans hhi).eq_or_lt with hz | hp
      · exact Or.inl (Prod.ext hz.symm (le_antisymm (hhi.trans hz.ge) hlo))
      · exact Or.inr ⟨hp, div_nonneg hlo hp.le, (div_le_iff₀ hp).mpr (by simpa using hhi)⟩
  have closed : IsClosed (cone cell) := by
    have he : cone cell = {x : ℝ × ℝ | 0 ≤ x.2} ∩ {x : ℝ × ℝ | x.2 ≤ x.1} :=
      Set.ext mem
    rw [he]
    exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_fst)
  have scale (a : ℝ) (ha : 0 ≤ a) (x : ℝ × ℝ) (hx : x ∈ cone cell) :
      a • x ∈ cone cell := by
    obtain ⟨hl, hu⟩ := (mem x).mp hx
    apply (mem _).mpr
    change 0 ≤ a * x.2 ∧ a * x.2 ≤ a * x.1
    exact ⟨mul_nonneg ha hl, mul_le_mul_of_nonneg_left hu ha⟩
  have hom (a : ℝ) (x : ℝ × ℝ) : energy (rear f) (a • x) = a * energy (rear f) x := by
    change a * x.1 * f (a * x.2 / (a * x.1)) = a * (x.1 * f (x.2 / x.1))
    by_cases ha : a = 0
    · simp [ha]
    · rw [mul_div_mul_left _ _ ha, mul_assoc]
  have subadd (x y : ℝ × ℝ) (hx : x ∈ cone cell) (hy : y ∈ cone cell) :
      energy (rear f) (x + y) ≤ energy (rear f) x + energy (rear f) y := by
    rcases hx with rfl | ⟨hx, hxc⟩
    · simp [energy]
    rcases hy with rfl | ⟨hy, hyc⟩
    · simp [energy]
    have hs := add_pos hx hy
    have hw : x.1 / (x.1 + y.1) + y.1 / (x.1 + y.1) = 1 := by
      rw [← add_div, div_self hs.ne']
    have hj := hf.convex.2 hxc hyc (div_nonneg hx.le hs.le) (div_nonneg hy.le hs.le) hw
    simp only [smul_eq_mul] at hj
    have havg : x.1 / (x.1 + y.1) * (x.2 / x.1) +
        y.1 / (x.1 + y.1) * (y.2 / y.1) = (x.2 + y.2) / (x.1 + y.1) := by
      apply mul_left_cancel₀ hs.ne'
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs.ne',
        ← mul_assoc (x.1 + y.1), mul_div_cancel₀ _ hs.ne',
        mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne', mul_div_cancel₀ _ hs.ne']
    rw [havg] at hj
    have h := mul_le_mul_of_nonneg_left hj hs.le
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs.ne',
      ← mul_assoc (x.1 + y.1), mul_div_cancel₀ _ hs.ne'] at h
    exact h
  refine ⟨closed, subadd, ?_, ?_⟩
  · intro x hx y hy a b ha hb _
    obtain ⟨hxl, hxu⟩ := (mem _).mp (scale a ha x hx)
    obtain ⟨hyl, hyu⟩ := (mem _).mp (scale b hb y hy)
    exact (mem _).mpr ⟨add_nonneg hxl hyl, add_le_add hxu hyu⟩
  · intro x hx y hy a b ha hb _
    have h := subadd _ _ (scale a ha x hx) (scale b hb y hy)
    rw [hom a x, hom b y] at h
    exact h
