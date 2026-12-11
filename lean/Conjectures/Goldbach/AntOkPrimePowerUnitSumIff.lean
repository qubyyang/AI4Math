import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

theorem Conjectures.Goldbach.AntOkPrimePowerUnitSumIff : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (k : ℕ),
    P.IsPrime → P ≠ ⊥ → 1 ≤ k →
    ((∀ a : NumberField.RingOfIntegers K ⧸ (P ^ k),
        ∃ u v : NumberField.RingOfIntegers K ⧸ (P ^ k), IsUnit u ∧ IsUnit v ∧ u + v = a) ↔
      P.absNorm ≠ 2)) := by
  classical
  intro K _ _ P k hP hP₀ hk
  let F := NumberField.RingOfIntegers K ⧸ P
  have hMax : P.IsMaximal := hP.isMaximal hP₀
  let : Field F := Ideal.Quotient.field P
  have : Finite F := Ring.HasFiniteQuotients.finiteQuotient hP₀
  let : Fintype F := Fintype.ofFinite F
  have hcard : P.absNorm = Fintype.card F := by
    rw [Ideal.absNorm_of_ne_bot hP₀, Submodule.cardQuot_apply]
    exact Nat.card_eq_fintype_card
  have hpow_le : P ^ k ≤ P := Ideal.pow_le_self (by omega)
  let φ : NumberField.RingOfIntegers K ⧸ (P ^ k) →+* F := Ideal.Quotient.factor hpow_le
  have hunit_lift : ∀ x : NumberField.RingOfIntegers K,
      Ideal.Quotient.mk P x ≠ 0 → IsUnit (Ideal.Quotient.mk (P ^ k) x) := by
    intro x hx
    have hxP : x ∉ P := fun h => hx ((Ideal.Quotient.eq_zero_iff_mem).mpr h)
    have hsup : Ideal.span {x} ⊔ P = ⊤ := by
      by_contra hne
      have heq : P = Ideal.span {x} ⊔ P := hMax.eq_of_le hne le_sup_right
      exact hxP (heq ▸ Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton x)))
    have hcop : IsCoprime (Ideal.span {x}) P := Ideal.isCoprime_iff_sup_eq.mpr hsup
    have hcopk : Ideal.span {x} ⊔ P ^ k = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (hcop.pow_right)
    have h1 : (1 : NumberField.RingOfIntegers K) ∈ Ideal.span {x} ⊔ P ^ k := by
      rw [hcopk]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (P ^ k) r, ?_⟩
    have hz0 : Ideal.Quotient.mk (P ^ k) z = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    have hmk := congrArg (Ideal.Quotient.mk (P ^ k)) hyz
    simp only [map_add, map_mul, map_one, hz0, add_zero] at hmk
    exact hmk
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
    have hφ : φ u + φ v = 1 := by rw [← map_add, huv, map_one]
    rw [hone (φ u) (hu.map φ).ne_zero, hone (φ v) (hv.map φ).ne_zero] at hφ
    have hzero : (1 : F) + 1 = 0 := calc
      (1 : F) + 1 = -1 + 1 := congrArg (· + 1) hneg.symm
      _ = 0 := neg_add_cancel 1
    exact zero_ne_one (hzero.symm.trans hφ)
  · intro htwo a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    let aF : F := Ideal.Quotient.mk P x
    have hF : ∃ u₀ v₀ : F, u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ u₀ + v₀ = aF := by
      by_cases ha : aF = 0
      · exact ⟨1, -1, one_ne_zero, neg_ne_zero.mpr one_ne_zero, by rw [ha, add_neg_cancel]⟩
      · have hlarge : 2 < Fintype.card F := by
          have := Fintype.one_lt_card (α := F)
          omega
        obtain ⟨u₀, -, hu₀⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card
            (s := ({0, aF} : Finset F)) (t := Finset.univ) (by
              rw [Finset.card_pair (Ne.symm ha), ← Fintype.card]
              exact hlarge)
        have hu₀_ne0 : u₀ ≠ 0 := fun h => hu₀ (by simp [h])
        have hu₀_nea : u₀ ≠ aF := fun h => hu₀ (by simp [h])
        exact ⟨u₀, aF - u₀, hu₀_ne0, sub_ne_zero.mpr hu₀_nea.symm, add_sub_cancel u₀ aF⟩
    obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ := hF
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective u₀
    have hy_ne0 : Ideal.Quotient.mk P y ≠ 0 := by rwa [hy]
    have hxy_ne0 : Ideal.Quotient.mk P (x - y) ≠ 0 := by
      rw [map_sub, hy]
      have : aF - u₀ = v₀ := by rw [← huv₀, add_sub_cancel_left]
      change aF - u₀ ≠ 0
      rwa [this]
    refine ⟨Ideal.Quotient.mk (P ^ k) y, Ideal.Quotient.mk (P ^ k) (x - y),
      hunit_lift y hy_ne0, hunit_lift (x - y) hxy_ne0, ?_⟩
    rw [← map_add, add_sub_cancel]
