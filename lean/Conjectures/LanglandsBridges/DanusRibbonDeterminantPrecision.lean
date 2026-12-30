import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring.Basic

theorem Conjectures.LanglandsBridges.DanusRibbonDeterminantPrecision : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (n : ℕ) (t b c : PowerSeries k)
      (E : Matrix (Fin 2) (Fin 2) (PowerSeries k)),
      0 < n → PowerSeries.constantCoeff t ≠ 0 →
      PowerSeries.X ∣ b → PowerSeries.X ∣ c →
      let Z := (!![t,b;c,t] : Matrix (Fin 2) (Fin 2) (PowerSeries k))
      let W := Z + (PowerSeries.X ^ n : PowerSeries k) • E
      PowerSeries.X ^ n ∣ W.det - Z.det ∧ IsUnit W.det ∧
        (∀ m : ℕ, (PowerSeries.X ^ m ∣ PowerSeries.X ^ (2*n) * W.det ↔ m ≤ 2*n))) := by
  classical
  intro k _ _ n t b c E hn ht hb hc
  let Z : Matrix (Fin 2) (Fin 2) (PowerSeries k) := !![t, b; c, t]
  let q : PowerSeries k := PowerSeries.X ^ n
  let W := Z + q • E
  change q ∣ W.det - Z.det ∧ IsUnit W.det ∧
    (∀ m : ℕ, PowerSeries.X ^ m ∣ PowerSeries.X ^ (2*n) * W.det ↔ m ≤ 2*n)
  have hZ : Z.det = t * t - b * c := Matrix.det_fin_two_of t b c t
  have hW : W.det = (t + q * E 0 0) * (t + q * E 1 1) -
      (b + q * E 0 1) * (c + q * E 1 0) := by
    simp only [W, Z, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdet : q ∣ W.det - Z.det := by
    refine ⟨E 0 0 * (t + q * E 1 1) + t * E 1 1 -
      (E 0 1 * (c + q * E 1 0) + b * E 1 0), ?_⟩
    rw [hW, hZ]
    ring
  have hq : PowerSeries.constantCoeff q = 0 := by
    simp only [q, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt hn)]
  have hb0 := PowerSeries.X_dvd_iff.mp hb
  have hc0 := PowerSeries.X_dvd_iff.mp hc
  have hunit : IsUnit W.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hW]
    simp only [map_sub, map_mul, map_add, hq, hb0, hc0, zero_mul, add_zero, sub_zero]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero ht ht)
  refine ⟨hdet, hunit, ?_⟩
  intro m
  have hX : ¬IsUnit (PowerSeries.X : PowerSeries k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  rw [hunit.dvd_mul_right]
  exact pow_dvd_pow_iff PowerSeries.X_ne_zero hX
