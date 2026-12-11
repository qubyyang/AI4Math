import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.AntZneg2UnitsAndNormNonneg : (by
  classical
  exact (∀ z : Zsqrtd (-2), 0 ≤ z.norm) ∧
    (∀ z : Zsqrtd (-2), IsUnit z ↔ (z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩))) := by
  have hnn : ∀ z : Zsqrtd (-2), 0 ≤ z.norm := by
    intro z
    rw [Zsqrtd.norm_def]
    nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  refine ⟨hnn, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hz
    have hmul : z.norm * w.norm = 1 := by
      rw [← Zsqrtd.norm_mul, hw]
      decide
    have hz1 : z.norm = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · linarith [hnn z]
    rw [Zsqrtd.norm_def] at hz1
    have him : z.im = 0 := by nlinarith
    have hre : z.re = 1 ∨ z.re = -1 := by
      have : z.re * z.re = 1 := by nlinarith
      rcases mul_self_eq_one_iff.mp this with h | h <;> simp [h]
    rcases hre with h | h
    · left; ext <;> simp [h, him]
    · right; ext <;> simp [h, him]
  · rintro (rfl | rfl)
    · exact isUnit_iff_exists_inv.mpr ⟨⟨1, 0⟩, by decide⟩
    · exact isUnit_iff_exists_inv.mpr ⟨⟨-1, 0⟩, by decide⟩
