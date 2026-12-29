import Mathlib

theorem Conjectures.GeneralizedRamanujan.FiniteResidueAgreement : (by
  classical
  exact ∀ (k L : Type) [Field k] [Finite k] [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] (σ : L ≃ₐ[k] L) (S : Finset L),
    ∃ n : ℕ, ∀ x ∈ S, σ x = x ^ (Nat.card k ^ n)) := by
  classical
  intro k L _ _ _ _ alg σ S
  letI := Fintype.ofFinite k
  let E := IntermediateField.adjoin k (S : Set L)
  haveI : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin (S := (S : Set L))
      fun x _ => alg.isIntegral.1 x
  haveI : Finite E := Module.finite_of_finite k
  obtain ⟨n, hn⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E).2 (σ.restrictNormal E)
  refine ⟨n.val, ?_⟩
  intro x hx
  let y : E := ⟨x, IntermediateField.subset_adjoin k (S : Set L) hx⟩
  have h := AlgEquiv.restrictNormal_apply E σ y
  change FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ n.val = σ.restrictNormal E at hn
  rw [← hn, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at h
  rw [Nat.card_eq_fintype_card]
  exact h.symm
