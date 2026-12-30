import Mathlib.Analysis.Normed.Ring.Lemmas
import Conjectures.LanglandsBridges.ValuationSeparation

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusGroupedDegreeFactors : (by
  classical
  exact
    ∀ (k X I J S : Type) [NormedField k] [TopologicalSpace X] [CompactSpace X]
      [Fintype I] [Fintype J] (x : S → X) (d : S → ℕ) (a : I → k) (F : I → X → k)
      (b : J → k) (g : I → J) (u : I → X → k),
      (∀ j, b j ≠ 0) → Function.Injective (fun j => ‖b j‖) →
      (∀ i, Continuous (F i)) → (∀ i, Continuous (u i)) →
      (∀ i s, (a i)^d s = (b (g i))^d s * u i (x s)) →
      (∀ U : Set X, IsOpen U → U.Nonempty → ∀ N : ℕ, ∃ s : S, x s ∈ U ∧ N ≤ d s) →
      (∀ s, (∑ i, (a i)^d s * F i (x s)) = 0) →
      ∀ j y, (∑ i, if g i = j then u i y * F i y else 0) = 0) := by
  classical
  intro k X I J S _ _ _ _ _ x d a F b g u hb hinj hF hu hfactor hsample hsum
  let coefficient (j : J) (y : X) : k :=
    ∑ i, if g i = j then u i y * F i y else 0
  have hcontinuous (j : J) : Continuous (coefficient j) := by
    dsimp only [coefficient]
    refine continuous_finsetSum
      (f := fun i (y : X) => if g i = j then u i y * F i y else 0) Finset.univ ?_
    intro i _
    by_cases hij : g i = j
    · simp only [ite_eq_left hij]
      exact continuous_mul.comp₂ (hu i) (hF i)
    · simp only [ite_eq_right hij]
      exact continuous_const
  have hgrouped (s : S) : (∑ j, b j ^ d s * coefficient j (x s)) = 0 := by
    calc
      (∑ j, b j ^ d s * coefficient j (x s)) =
          ∑ j : J, ∑ i : I,
            if g i = j then b j ^ d s * (u i (x s) * F i (x s)) else 0 := by
        simp only [coefficient, Finset.mul_sum, mul_ite, mul_zero]
      _ = ∑ i : I, ∑ j : J,
            if g i = j then b j ^ d s * (u i (x s) * F i (x s)) else 0 := Finset.sum_comm
      _ = ∑ i : I, a i ^ d s * F i (x s) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_ite_eq, hfactor i s, mul_assoc]
      _ = 0 := hsum s
  exact Conjectures.LanglandsBridges.ValuationSeparation k X J S x d b coefficient
    hb hinj hcontinuous hsample hgrouped
