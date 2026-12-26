import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open scoped BigOperators

theorem Conjectures.Bsd.ShaAvArenaEdgeComplement : (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i, (1 - |e i|)) = (u.d : ℤ) - ∑ i, |e i| ∧ 0 ≤ ∑ i, (1 - |e i|) ∧ (∑ i, (1 - |e i|)) + (∑ i, |e i|) = (u.d : ℤ)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i, |-e i|) = ∑ i, |e i| ∧ (∑ i, -e i) = -∑ i, e i ∧ (∑ i, |e i - -e i|) = 2 * ∑ i, |e i| ∧ (∑ i, (e i + -e i)) = 0) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ i, (1 - |e i|) = 0 ∨ (1 - |e i|) = 1 ∧ |e i| + (1 - |e i|) = 1 ∧ (e i) ^ 2 + (1 - |e i|) = 1))) := by
  have edgeValues {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ} (he : Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e) :
      ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 (u := u) (e := e) he).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro u e he
    have hsum : (∑ i, (1 - |e i|)) = (u.d : ℤ) - ∑ i, |e i| := by
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    refine ⟨hsum, ?_, ?_⟩
    · apply Finset.sum_nonneg
      intro i _
      rcases edgeValues (u := u) he i with hi | hi | hi <;> norm_num [hi]
    · rw [hsum, sub_add_cancel]
  · intro u e _
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [abs_neg]
    · exact Finset.sum_neg_distrib e
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hdiff : e i - -e i = 2 * e i := by ring
      have habs : |(2 : ℤ)| = 2 := abs_of_nonneg (by norm_num)
      rw [hdiff, abs_mul, habs]
    · simp
  · intro u e he i
    rcases edgeValues (u := u) he i with hi | hi | hi <;> norm_num [hi]
