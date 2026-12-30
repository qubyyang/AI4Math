import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.PowerSeries.Basic

theorem Conjectures.LanglandsBridges.DanusHighestCorootFrameJet : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharP k 3] [Fintype I] [DecidableEq I]
      (A : I → PowerSeries k) (g : Matrix I I (PowerSeries k)) (j : I)
      (L : Submodule k (I → k)),
      (∀ i l, PowerSeries.coeff 0 (g i l) = if i = l then 1 else 0) →
      (fun i => PowerSeries.coeff 1 (g i j)) ∈ L →
      (∀ x ∈ L, ∑ i, PowerSeries.coeff 0 (A i) * x i = 0) →
      PowerSeries.coeff 0 (A j) = 0 → PowerSeries.coeff 1 (A j) ≠ 0 →
      let b := ∑ i, A i * g i j
      PowerSeries.coeff 1 b = PowerSeries.coeff 1 (A j) ∧
        PowerSeries.X ∣ b ∧ ¬ PowerSeries.X ^ 2 ∣ b) := by
  intro k I _ _ _ _ A g j L hFrame hMem hPair hA0 hA1 b
  have hPick (n : ℕ) :
      (∑ i, PowerSeries.coeff n (A i) * PowerSeries.coeff 0 (g i j)) =
        PowerSeries.coeff n (A j) := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [hFrame j j, if_pos rfl, mul_one]
    · intro i _ hi
      rw [hFrame i j, if_neg hi, mul_zero]
  have hb0 : PowerSeries.coeff 0 b = 0 := by
    calc
      PowerSeries.coeff 0 b =
          ∑ i, PowerSeries.coeff 0 (A i) * PowerSeries.coeff 0 (g i j) := by
        simp only [b, map_sum, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton]
      _ = 0 := (hPick 0).trans hA0
  have hPair' : (∑ i, PowerSeries.coeff 1 (g i j) * PowerSeries.coeff 0 (A i)) = 0 := by
    simpa only [mul_comm] using hPair (fun i => PowerSeries.coeff 1 (g i j)) hMem
  have hb1 : PowerSeries.coeff 1 b = PowerSeries.coeff 1 (A j) := by
    simp only [b, map_sum, PowerSeries.coeff_one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Finset.sum_add_distrib]
    rw [hPick 1, hPair', add_zero]
  refine ⟨hb1, PowerSeries.X_dvd_iff.mpr ?_, ?_⟩
  · exact (PowerSeries.coeff_zero_eq_constantCoeff_apply b).symm.trans hb0
  · intro h
    exact hA1 (hb1.symm.trans (PowerSeries.X_pow_dvd_iff.mp h 1 (Nat.lt_succ_self 1)))
