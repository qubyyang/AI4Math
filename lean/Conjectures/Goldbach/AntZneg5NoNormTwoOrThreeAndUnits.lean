import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AntZneg5NoNormTwoOrThreeAndUnits : (by
  classical
  exact (∀ z : Zsqrtd (-5), z.norm ≠ 2 ∧ z.norm ≠ 3) ∧
    (∀ z : Zsqrtd (-5), IsUnit z ↔ (z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩))) := by
  have hnorm : ∀ z : Zsqrtd (-5), z.norm = z.re * z.re + 5 * (z.im * z.im) := by
    intro z
    change z.re * z.re - (-5) * z.im * z.im = z.re * z.re + 5 * (z.im * z.im)
    ring
  refine ⟨?_, ?_⟩
  · intro z
    have hz := hnorm z
    have him : z.im ≤ -1 ∨ z.im = 0 ∨ 1 ≤ z.im := by omega
    rcases him with h | h | h
    · constructor <;> nlinarith
    · have hre : z.re ≤ -2 ∨ z.re = -1 ∨ z.re = 0 ∨ z.re = 1 ∨ 2 ≤ z.re := by omega
      rcases hre with h1 | h1 | h1 | h1 | h1 <;> constructor <;> nlinarith
    · constructor <;> nlinarith
  · intro z
    constructor
    · rintro ⟨⟨a, b, hab, _⟩, rfl⟩
      have hmul : a.norm * b.norm = 1 := by
        have h := congr_arg Zsqrtd.norm hab
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at h
        exact h
      have ha0 : 0 ≤ a.norm := by have := hnorm a; nlinarith
      have hb0 : 0 ≤ b.norm := by have := hnorm b; nlinarith
      have ha1 : a.norm = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · omega
      have hz := hnorm a
      have him : a.im ≤ -1 ∨ a.im = 0 ∨ 1 ≤ a.im := by omega
      rcases him with h | h | h
      · exfalso; nlinarith
      · have hre : a.re ≤ -2 ∨ a.re = -1 ∨ a.re = 0 ∨ a.re = 1 ∨ 2 ≤ a.re := by omega
        rcases hre with h1 | h1 | h1 | h1 | h1
        · exfalso; nlinarith
        · right; exact Zsqrtd.ext h1 h
        · exfalso; nlinarith
        · left; exact Zsqrtd.ext h1 h
        · exfalso; nlinarith
      · exfalso; nlinarith
    · rintro (rfl | rfl)
      · exact isUnit_one
      · exact isUnit_one.neg
