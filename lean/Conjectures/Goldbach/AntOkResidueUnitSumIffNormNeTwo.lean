import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

theorem Conjectures.Goldbach.AntOkResidueUnitSumIffNormNeTwo : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)),
    P.IsPrime → P ≠ ⊥ →
    ((∀ a : NumberField.RingOfIntegers K ⧸ P,
        ∃ u v : NumberField.RingOfIntegers K ⧸ P, IsUnit u ∧ IsUnit v ∧ u + v = a) ↔
      P.absNorm ≠ 2)) := by
  classical
  intro K _ _ P hP hP₀
  let F := NumberField.RingOfIntegers K ⧸ P
  have : P.IsMaximal := hP.isMaximal hP₀
  let : Field F := Ideal.Quotient.field P
  have : Finite F := Ring.HasFiniteQuotients.finiteQuotient hP₀
  let : Fintype F := Fintype.ofFinite F
  have hcard : P.absNorm = Fintype.card F := by
    rw [Ideal.absNorm_of_ne_bot hP₀, Submodule.cardQuot_apply]
    exact Nat.card_eq_fintype_card
  constructor
  · intro hsum htwo
    have hall : ({0, 1} : Finset F) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_pair zero_ne_one, ← Fintype.card, ← hcard, htwo]
    have heither (x : F) : x = 0 ∨ x = 1 := by
      have hx : x ∈ ({0, 1} : Finset F) := hall ▸ Finset.mem_univ x
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    have hone (x : F) (hx : x ≠ 0) : x = 1 := (heither x).resolve_left hx
    have hneg : -(1 : F) = 1 := hone (-1) (neg_ne_zero.mpr one_ne_zero)
    obtain ⟨u, v, hu, hv, huv⟩ := hsum 1
    rw [hone u hu.ne_zero, hone v hv.ne_zero] at huv
    have hzero : (1 : F) + 1 = 0 := calc
      (1 : F) + 1 = -1 + 1 := congrArg (· + 1) hneg.symm
      _ = 0 := neg_add_cancel 1
    exact zero_ne_one (hzero.symm.trans huv)
  · intro htwo a
    by_cases ha : a = 0
    · exact ⟨1, -1, isUnit_one, isUnit_one.neg, by rw [ha, add_neg_cancel]⟩
    · have hlarge : 2 < Fintype.card F := by
        have := Fintype.one_lt_card (α := F)
        omega
      obtain ⟨u, -, hu⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card
          (s := ({0, a} : Finset F)) (t := Finset.univ) (by
            rw [Finset.card_pair (Ne.symm ha), ← Fintype.card]
            exact hlarge)
      have hu₀ : u ≠ 0 := fun h => hu (by simp [h])
      have hua : u ≠ a := fun h => hu (by simp [h])
      exact ⟨u, a - u, hu₀.isUnit, (sub_ne_zero.mpr hua.symm).isUnit, add_sub_cancel u a⟩
