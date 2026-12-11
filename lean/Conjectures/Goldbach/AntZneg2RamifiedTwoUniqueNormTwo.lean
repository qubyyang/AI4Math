import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith

private lemma zneg2_ramified_two :
    ((⟨2, 0⟩ : Zsqrtd (-2)) = -((⟨0, 1⟩ : Zsqrtd (-2)) ^ 2)) ∧
    Prime (⟨0, 1⟩ : Zsqrtd (-2)) ∧
    (∀ z : Zsqrtd (-2), z.norm = 2 ↔ (z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩)) := by
  have hdvd_iff : ∀ z : Zsqrtd (-2), (⟨0, 1⟩ : Zsqrtd (-2)) ∣ z ↔ 2 ∣ z.re := by
    intro z
    constructor
    · rintro ⟨w, hw⟩
      have hre : z.re = -2 * w.im := by
        have := congrArg Zsqrtd.re hw
        simpa using this
      exact ⟨-w.im, by linarith⟩
    · rintro ⟨k, hk⟩
      refine ⟨⟨z.im, -k⟩, ?_⟩
      ext <;> simp; linarith
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [sq]
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg Zsqrtd.im h
      simp at this
    · intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have hnorm : ((⟨0, 1⟩ : Zsqrtd (-2)) * w).norm = 1 := by rw [hw]; simp [Zsqrtd.norm]
      rw [Zsqrtd.norm_mul] at hnorm
      have h01 : (⟨0, 1⟩ : Zsqrtd (-2)).norm = 2 := by simp [Zsqrtd.norm]
      rw [h01] at hnorm
      omega
    · intro x y hxy
      simp_rw [hdvd_iff] at hxy ⊢
      have hre : (x * y).re = x.re * y.re - 2 * x.im * y.im := by
        change x.re * y.re + (-2) * x.im * y.im = _
        linarith
      rw [hre] at hxy
      obtain ⟨k, hk⟩ := hxy
      have hprod : 2 ∣ x.re * y.re := ⟨k + x.im * y.im, by linarith⟩
      by_cases ha : 2 ∣ x.re
      · exact Or.inl ha
      · right
        have hx1 : x.re % 2 = 1 := by omega
        have hmod : (x.re * y.re) % 2 = 0 := by omega
        rw [Int.mul_emod, hx1, one_mul, Int.emod_emod] at hmod
        omega
  · intro z
    constructor
    · intro hnorm
      have hEq : z.re * z.re + 2 * (z.im * z.im) = 2 := by
        simp only [Zsqrtd.norm] at hnorm
        linarith
      have hre0 : z.re = 0 := by
        by_contra hne
        have hre2 : 1 ≤ z.re * z.re := by rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
        by_cases him0 : z.im = 0
        · rw [him0] at hEq
          have : z.re * z.re = 2 := by linarith
          have hlt : z.re ≤ 1 ∧ -1 ≤ z.re → z.re * z.re ≤ 1 := fun ⟨h1, h2⟩ => by nlinarith
          have hge : 2 ≤ z.re ∨ z.re ≤ -2 → 4 ≤ z.re * z.re := by
            rintro (h | h) <;> nlinarith
          omega
        · have him2 : 1 ≤ z.im * z.im := by rcases lt_or_gt_of_ne him0 with h | h <;> nlinarith
          linarith
      rw [hre0] at hEq
      have him2 : z.im * z.im = 1 := by linarith
      have him_cases : z.im = 1 ∨ z.im = -1 := by
        have hfac : (z.im - 1) * (z.im + 1) = 0 := by linarith
        rcases mul_eq_zero.1 hfac with h1 | h2
        · left; linarith
        · right; linarith
      rcases him_cases with h1 | h2
      · left; ext <;> simp [hre0, h1]
      · right; ext <;> simp [hre0, h2]
    · rintro (rfl | rfl) <;> simp [Zsqrtd.norm]

theorem Conjectures.Goldbach.AntZneg2RamifiedTwoUniqueNormTwo : (by
  classical
  exact ((⟨2, 0⟩ : Zsqrtd (-2)) = -((⟨0, 1⟩ : Zsqrtd (-2)) ^ 2)) ∧
    Prime (⟨0, 1⟩ : Zsqrtd (-2)) ∧
    (∀ z : Zsqrtd (-2), z.norm = 2 ↔ (z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩))) := by
  exact zneg2_ramified_two
