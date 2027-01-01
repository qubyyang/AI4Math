import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

theorem Conjectures.RationalDistanceSquare.NearDivisors : (by
  classical
  exact ∀ h x y : ℤ, 0 < x → x < y → y < h →
    IsSquare (h ^ 2 + x ^ 2) → IsSquare (h ^ 2 + y ^ 2) →
    ∃ r s : ℤ, 0 < s ∧ s < r ∧ r < h ∧ h < 3 * s ∧
      r * (r + 2 * x) = h ^ 2 ∧ s * (s + 2 * y) = h ^ 2) := by
  intro h x y hx hxy hyh hsqx hsqy
  have hy : 0 < y := lt_trans hx hxy
  have hh : 0 < h := lt_trans hy hyh
  have hhSq : 0 < h ^ 2 := pow_pos hh 2
  have factor (t : ℤ) (ht : 0 < t) (hsq : IsSquare (h ^ 2 + t ^ 2)) :
      ∃ d : ℤ, 0 < d ∧ d < h ∧ d * (d + 2 * t) = h ^ 2 := by
    obtain ⟨a, ha⟩ := (isSquare_iff_exists_sq _).mp hsq
    have habs : |a| ^ 2 = h ^ 2 + t ^ 2 := by
      rw [sq_abs, ← ha]
    have hta : t < |a| := by
      by_contra hn
      have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
        (add_nonneg ht.le (abs_nonneg a))
      nlinarith only [hprod, habs, hhSq]
    let d : ℤ := |a| - t
    have hd : 0 < d := sub_pos.mpr hta
    have hfac : d * (d + 2 * t) = h ^ 2 := by
      dsimp only [d]
      nlinarith only [habs]
    have hdh : d < h := by
      by_contra hn
      have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
        (add_nonneg hd.le hh.le)
      nlinarith only [hprod, mul_pos hd ht, hfac]
    exact ⟨d, hd, hdh, hfac⟩
  obtain ⟨r, hr, hrh, hrf⟩ := factor x hx hsqx
  obtain ⟨s, hs, _, hsf⟩ := factor y hy hsqy
  have hsr : s < r := by
    by_contra hn
    have hsum : 0 ≤ s + r + 2 * x := by linarith only [hs, hr, hx]
    have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) hsum
    have hstrict := mul_pos hs (sub_pos.mpr hxy)
    nlinarith only [hprod, hstrict, hrf, hsf]
  have hbound : h < 3 * s := by
    by_contra hn
    have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
      (add_nonneg hh.le hs.le)
    have hstrict := mul_pos hs (sub_pos.mpr hyh)
    nlinarith only [hprod, hstrict, sq_nonneg s, hsf]
  exact ⟨r, s, hs, hsr, hrh, hbound, hrf, hsf⟩
