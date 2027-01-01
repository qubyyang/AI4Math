import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.EdgeProduct : (by
  classical
  exact ∀ z : ℚ, IsSquare (1 + z ^ 2) → IsSquare (1 + (z - 1) ^ 2) →
    ∃ s t : ℚ, 0 < s ∧ 0 < t ∧ (s + t) * (s * t - 1) = 2 * (s * t) ∧
      IsSquare ((s * t) * (3 * (s * t) - (s * t) ^ 2 - 1))) := by
  intro z hz hw
  have conjugates (x : ℚ) (hx : IsSquare (1 + x ^ 2)) :
      ∃ s u : ℚ, 0 < s ∧ s * u = 1 ∧ s - u = 2 * x := by
    obtain ⟨a, ha⟩ := hx
    have haSq : |a| ^ 2 = 1 + x ^ 2 := by
      rw [sq_abs]
      simpa only [pow_two] using ha.symm
    have hprod : (|a| + x) * (|a| - x) = 1 := calc
      (|a| + x) * (|a| - x) = |a| ^ 2 - x ^ 2 := by ring
      _ = 1 := by rw [haSq] <;> ring
    have hpos : 0 < |a| + x := by
      by_contra hn
      have hle : |a| + x ≤ 0 := le_of_not_gt hn
      have hc : 0 ≤ |a| - x := by linarith only [abs_nonneg a, hle]
      have hbad := mul_nonpos_of_nonpos_of_nonneg hle hc
      rw [hprod] at hbad
      exact (not_le_of_gt zero_lt_one) hbad
    exact ⟨|a| + x, |a| - x, hpos, hprod, by ring⟩
  have hw' : IsSquare (1 + (1 - z) ^ 2) := by
    rwa [show 1 + (1 - z) ^ 2 = 1 + (z - 1) ^ 2 by ring]
  obtain ⟨s, u, hs, hsu, hdiffs⟩ := conjugates z hz
  obtain ⟨t, v, ht, htv, hdifft⟩ := conjugates (1 - z) hw'
  have hsum : s + t - (u + v) = 2 := by linarith only [hdiffs, hdifft]
  have hprod : (u + v) * (s * t) = s + t := calc
    (u + v) * (s * t) = (s * u) * t + (t * v) * s := by ring
    _ = s + t := by rw [hsu, htv] <;> ring
  have hrel : (s + t) * (s * t - 1) = 2 * (s * t) := calc
    (s + t) * (s * t - 1) =
        (s + t - (u + v)) * (s * t) + ((u + v) * (s * t) - (s + t)) := by ring
    _ = 2 * (s * t) := by rw [hsum, hprod, sub_self, add_zero]
  have hsq : ((s + t) * (s * t - 1)) ^ 2 = (2 * (s * t)) ^ 2 :=
    congrArg (fun q : ℚ => q ^ 2) hrel
  refine ⟨s, t, hs, ht, hrel, ?_⟩
  refine ⟨(s - t) * (s * t - 1) / 2, ?_⟩
  calc
    (s * t) * (3 * (s * t) - (s * t) ^ 2 - 1) =
        ((2 * (s * t)) ^ 2 - 4 * (s * t) * (s * t - 1) ^ 2) / 4 := by ring
    _ = (((s + t) * (s * t - 1)) ^ 2 - 4 * (s * t) * (s * t - 1) ^ 2) / 4 := by
      rw [hsq]
    _ = ((s - t) * (s * t - 1) / 2) * ((s - t) * (s * t - 1) / 2) := by ring
