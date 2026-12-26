import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ParityZmodInvolutionPolarization : (by
  classical
  exact ∀ (N : ℕ) [NeZero N] (w : ZMod N → ℝ),
    let D : ℝ := ∑ a : ZMod N, (w a) ^ 2;
    let G : ℝ := ∑ a : ZMod N, w a * w (-a);
    let P_pos : ℝ := 2 * ∑ a : ZMod N, ((w a + w (-a)) / 2) ^ 2;
    let P_neg : ℝ := 2 * ∑ a : ZMod N, ((w a - w (-a)) / 2) ^ 2;
    (P_pos = D + G ∧ P_neg = D - G) ∧ (G = D - P_neg ∧ G = (P_pos - P_neg) / 2)) := by
  classical
  intro N inst w D G P_pos P_neg
  have hreflect : (∑ a : ZMod N, (w (-a)) ^ 2) = D :=
    Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => (w a) ^ 2)
  have hdiag : (∑ a : ZMod N, ((w a) ^ 2 + (w (-a)) ^ 2) / 2) = D := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hreflect]
    unfold D
    ring
  have hpos : P_pos = D + G := by
    unfold P_pos G
    rw [← hdiag, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hneg : P_neg = D - G := by
    unfold P_neg G
    rw [← hdiag, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  refine ⟨⟨hpos, hneg⟩, ?_, ?_⟩
  · rw [hneg]
    ring
  · rw [hpos, hneg]
    ring
