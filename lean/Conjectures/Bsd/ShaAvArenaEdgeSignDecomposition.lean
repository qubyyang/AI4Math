import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeSignDecomposition : (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ i, e i = max (e i) 0 - max (-e i) 0 ∧ |e i| = max (e i) 0 + max (-e i) 0 ∧ max (e i) 0 * max (-e i) 0 = 0 ∧ (max (e i) 0 = 0 ∨ max (e i) 0 = 1) ∧ (max (-e i) 0 = 0 ∨ max (-e i) 0 = 1)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → 2 * (∑ i, max (e i) 0) = (∑ i, |e i|) + ∑ i, e i ∧ 2 * (∑ i, max (-e i) 0) = (∑ i, |e i|) - ∑ i, e i ∧ (∑ i, max (e i) 0) + (∑ i, max (-e i) 0) = ∑ i, |e i| ∧ (∑ i, max (e i) 0) - (∑ i, max (-e i) 0) = ∑ i, e i) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i, max (e i) 0) ≤ (u.d : ℤ) ∧ (∑ i, max (-e i) 0) ≤ (u.d : ℤ) ∧ (∑ i, max (e i) 0 * max (-e i) 0) = 0 ∧ ((∀ i, e i ≤ 0) → (∑ i, max (e i) 0) = 0) ∧ ((∀ i, 0 ≤ e i) → (∑ i, max (-e i) 0) = 0)))) := by
  have hpoint : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ∀ i,
      e i = max (e i) 0 - max (-e i) 0 ∧
      |e i| = max (e i) 0 + max (-e i) 0 ∧
      max (e i) 0 * max (-e i) 0 = 0 ∧
      (max (e i) 0 = 0 ∨ max (e i) 0 = 1) ∧
      (max (-e i) 0 = 0 ∨ max (-e i) 0 = 1) := by
    intro u e he i
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1 i with hi | hi | hi <;>
      norm_num [hi, max_def, abs_neg]
  refine ⟨@hpoint, ?_, ?_⟩
  · intro u e he
    have hadd : (∑ i, max (e i) 0) + (∑ i, max (-e i) 0) = ∑ i, |e i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hpoint he i).2.1.symm
    have hsub : (∑ i, max (e i) 0) - (∑ i, max (-e i) 0) = ∑ i, e i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (hpoint he i).1.symm
    exact ⟨by omega, by omega, hadd, hsub⟩
  · intro u e he
    have hbound := (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc
        (∑ i, max (e i) 0) ≤ ∑ i, |e i| :=
          Finset.sum_le_sum fun i _ => max_le_iff.mpr ⟨le_abs_self _, abs_nonneg _⟩
        _ ≤ (u.d : ℤ) := hbound
    · calc
        (∑ i, max (-e i) 0) ≤ ∑ i, |e i| :=
          Finset.sum_le_sum fun i _ => max_le_iff.mpr ⟨neg_le_abs _, abs_nonneg _⟩
        _ ≤ (u.d : ℤ) := hbound
    · exact Finset.sum_eq_zero fun i _ => (hpoint he i).2.2.1
    · intro h
      exact Finset.sum_eq_zero fun i _ => max_eq_right (h i)
    · intro h
      exact Finset.sum_eq_zero fun i _ => max_eq_right (neg_nonpos.mpr (h i))
