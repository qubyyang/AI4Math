import Mathlib

open scoped Pointwise

theorem Conjectures.GeneralizedRamanujan.FrobeniusLiftTransport : (by
  classical
  exact ∀ (K E L : Type) [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    (e : E ≃ₐ[K] L) (A : ValuationSubring E) (g : A.decompositionSubgroup K) (q : ℕ),
    (∀ x : A, IsLocalRing.residue A (g • x) = IsLocalRing.residue A x ^ q) →
    ∃ (B : ValuationSubring L) (h : B.decompositionSubgroup K),
      B = A.comap e.symm.toRingEquiv.toRingHom ∧
      B.comap (algebraMap K L) = A.comap (algebraMap K E) ∧
      (∀ x : E, h.val (e x) = e (g.val x)) ∧
      ∀ y : B, IsLocalRing.residue B (h • y) = IsLocalRing.residue B y ^ q) := by
  intro K E L _ _ _ _ _ e A g q hg
  let B := A.comap e.symm.toRingEquiv.toRingHom
  let t := (e.symm.trans g.val).trans e
  have ht : t • B = B := by
    apply SetLike.ext
    intro y
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change e.symm (e (g.val.symm (e.symm y))) ∈ A ↔ e.symm y ∈ A
    rw [e.symm_apply_apply]
    change g.val⁻¹ • (e.symm y) ∈ A ↔ e.symm y ∈ A
    have hs : g.val • A = A := g.property
    rw [← ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hs]
  let h : B.decompositionSubgroup K := ⟨t, ht⟩
  refine ⟨B, h, rfl, ?_, ?_, ?_⟩
  · apply SetLike.ext
    intro k
    change e.symm (algebraMap K L k) ∈ A ↔ algebraMap K E k ∈ A
    rw [e.symm.commutes]
  · intro x
    change e (g.val (e.symm (e x))) = e (g.val x)
    rw [e.symm_apply_apply]
  · let f : B ≃+* A :=
      { toFun := fun y => ⟨e.symm y.val, y.property⟩
        invFun := fun x => ⟨e x.val, by
          change e.symm (e x.val) ∈ A
          rw [e.symm_apply_apply]
          exact x.property⟩
        left_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
        right_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
        map_add' := fun x y => Subtype.ext (map_add e.symm x.val y.val)
        map_mul' := fun x y => Subtype.ext (map_mul e.symm x.val y.val) }
    intro y
    have hf : f (h • y) = g • f y := by
      apply Subtype.ext
      exact e.symm_apply_apply (g.val (e.symm y.val))
    apply (IsLocalRing.ResidueField.mapEquiv f).injective
    rw [map_pow]
    change IsLocalRing.residue A (f (h • y)) = IsLocalRing.residue A (f y) ^ q
    rw [hf, hg]
