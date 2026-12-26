import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open scoped BigOperators

theorem Conjectures.Bsd.ShaAvArenaEdgeHadamard : (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, |e i * f i|) = ∑ i, |e i| * |f i| ∧ (∑ i, (e i * f i) ^ 2) = ∑ i, |e i| * |f i| ∧ (∑ i, |e i * f i|) ≤ ∑ i, |e i| ∧ (∑ i, |e i * f i|) ≤ ∑ i, |f i|) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → ∀ i, e i * f i = -1 ∨ e i * f i = 0 ∨ e i * f i = 1 ∧ |e i * f i| = |e i| * |f i| ∧ (e i * f i) * f i = |f i| * e i) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, e i * f i) ^ 2 ≤ (∑ i, |e i * f i|) ^ 2 ∧ |(∑ i, e i * f i)| ≤ ∑ i, |e i * f i| ∧ (∑ i, |e i * f i|) ≤ (u.d : ℤ)))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e →
      ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hpoint (a b : ℤ) (ha : a = -1 ∨ a = 0 ∨ a = 1)
      (hb : b = -1 ∨ b = 0 ∨ b = 1) :
      (a * b) ^ 2 = |a| * |b| ∧ |a * b| ≤ |a| ∧ |a * b| ≤ |b| ∧
      (a * b = -1 ∨ a * b = 0 ∨
        a * b = 1 ∧ |a * b| = |a| * |b| ∧ (a * b) * b = |b| * a) := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      norm_num [ha, hb]
  have hfirst : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e →
      Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f →
      (∑ i, |e i * f i|) = ∑ i, |e i| * |f i| ∧
      (∑ i, (e i * f i) ^ 2) = ∑ i, |e i| * |f i| ∧
      (∑ i, |e i * f i|) ≤ ∑ i, |e i| ∧
      (∑ i, |e i * f i|) ≤ ∑ i, |f i| := by
    intro u e f he hf
    have hp (i : Fin u.d) := hpoint (e i) (f i) (hcoord he i) (hcoord hf i)
    exact ⟨Finset.sum_congr rfl (fun i _ => abs_mul (e i) (f i)),
      Finset.sum_congr rfl (fun i _ => (hp i).1),
      Finset.sum_le_sum (fun i _ => (hp i).2.1),
      Finset.sum_le_sum (fun i _ => (hp i).2.2.1)⟩
  refine ⟨hfirst, ?_, ?_⟩
  · intro u e f he hf i
    exact (hpoint (e i) (f i) (hcoord he i) (hcoord hf i)).2.2.2
  · intro u e f he hf
    have hsum : |(∑ i, e i * f i)| ≤ ∑ i, |e i * f i| :=
      Finset.abs_sum_le_sum_abs (fun i => e i * f i) Finset.univ
    refine ⟨?_, hsum, (hfirst he hf).2.2.1.trans
      (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.2⟩
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hsum 2)
