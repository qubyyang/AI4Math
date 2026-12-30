import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.PowerSeries.Basic

theorem Conjectures.LanglandsBridges.DanusLeadingHeckeVector : (by
  classical
  exact
    ∀ (k I J : Type) [Field k] [Fintype J]
      (A : I → Matrix J J k) (lam : I → PowerSeries k) (v : J → PowerSeries k) (d : ℕ),
      (∀ j n, n < d → PowerSeries.coeff n (v j) = 0) →
      (∃ j, PowerSeries.coeff d (v j) ≠ 0) →
      (∀ i j, (∑ l, PowerSeries.C (A i j l) * v l) = lam i * v j) →
      ∃ w : J → k, w ≠ 0 ∧ ∀ i, (A i).mulVec w = PowerSeries.constantCoeff (lam i) • w) := by
  classical
  intro k I J _ _ A lam v d hbelow hnonzero hrow
  have hcoeff (i : I) (j : J) :
      PowerSeries.coeff d (lam i * v j) =
        PowerSeries.constantCoeff (lam i) * PowerSeries.coeff d (v j) := by
    rw [PowerSeries.coeff_mul]
    calc
      _ = PowerSeries.coeff 0 (lam i) * PowerSeries.coeff d (v j) := by
        refine Finset.sum_eq_single_of_mem (0, d)
          (Finset.mem_antidiagonal.mpr (Nat.zero_add d)) ?_
        rintro ⟨a, b⟩ hp hne
        have hab : a + b = d := Finset.mem_antidiagonal.mp hp
        have ha : a ≠ 0 := by
          intro hz
          have hb : b = d := by simpa only [hz, Nat.zero_add] using hab
          exact hne (Prod.ext hz hb)
        have hlt : b < d := calc
          b < a + b := Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero ha)
          _ = d := hab
        rw [hbelow j b hlt, mul_zero]
      _ = _ := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine ⟨fun j => PowerSeries.coeff d (v j), ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hnonzero
    intro hw
    exact hj (congrFun hw j)
  · intro i
    funext j
    have heq := congrArg (fun p : PowerSeries k => PowerSeries.coeff d p) (hrow i j)
    simpa only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, map_sum,
      PowerSeries.coeff_C_mul, hcoeff] using heq
