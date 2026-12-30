import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Interval.Finset.Fin

theorem Conjectures.LanglandsBridges.DanusTruncatedWeightInvertibility : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (m : ℕ) (A : ℕ → Module.End k V)
      (T : Module.End k (Fin m → V)),
      Function.Bijective (A 0) →
      (∀ x i, T x i = ∑ j ∈ Finset.Iic i, A (i.val - j.val) (x j)) →
      Function.Bijective T ∧
        ∀ (r : ℕ) x, ((∀ i : Fin m, i.val < r → T x i = 0) ↔
          (∀ i : Fin m, i.val < r → x i = 0))) := by
  classical
  intro k V _ _ _ _ m A T hA hT
  have hprefix (r : ℕ) (x : Fin m → V) :
      (∀ i : Fin m, i.val < r → T x i = 0) ↔
        (∀ i : Fin m, i.val < r → x i = 0) := by
    constructor
    · intro hTx index
      refine Fin.strong_induction_on
        (motive := fun i : Fin m => i.val < r → x i = 0) ?_ index
      intro i ih hi
      have hsum : ∑ j ∈ (Finset.Iic i).erase i, A (i.val - j.val) (x j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hji : j < i :=
          lt_of_le_of_ne (Finset.mem_Iic.mp (Finset.mem_erase.mp hj).2)
            (Finset.mem_erase.mp hj).1
        rw [ih j hji (lt_trans (Fin.lt_iff_val_lt_val.mp hji) hi), map_zero]
      have hmem : i ∈ Finset.Iic i := Finset.mem_Iic.mpr le_rfl
      apply hA.1
      calc
        A 0 (x i) = ∑ j ∈ Finset.Iic i, A (i.val - j.val) (x j) := by
          simpa only [hsum, zero_add, Nat.sub_self] using
            Finset.sum_erase_add (Finset.Iic i) (fun j : Fin m => A (i.val - j.val) (x j)) hmem
        _ = T x i := (hT x i).symm
        _ = 0 := hTx i hi
        _ = A 0 0 := (map_zero (A 0)).symm
    · intro hx i hi
      rw [hT x i]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j.val ≤ i.val := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)
      rw [hx j (lt_of_le_of_lt hji hi), map_zero]
  have hinjective : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro x hx
    funext i
    exact (hprefix m x).mp (fun j _ => congrFun hx j) i i.isLt
  exact ⟨⟨hinjective, (LinearMap.injective_iff_surjective (f := T)).mp hinjective⟩, hprefix⟩
