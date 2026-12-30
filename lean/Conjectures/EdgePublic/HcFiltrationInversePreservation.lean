import Mathlib

theorem Conjectures.EdgePublic.HcFiltrationInversePreservation : (∀ (F : Type*) [NontriviallyNormedField F]
    (n : ℕ) (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ)
    (g : (Matrix (Fin n) (Fin n) F)ˣ),
    (∀ k x, x ∈ Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧ y = fun j => (A : Matrix (Fin n) (Fin n) F) j i} →
      (g : Matrix (Fin n) (Fin n) F).mulVec x ∈ Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧ y = fun j => (A : Matrix (Fin n) (Fin n) F) j i}) →
    ∀ k x, x ∈ Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧ y = fun j => (A : Matrix (Fin n) (Fin n) F) j i} →
      (↑g⁻¹ : Matrix (Fin n) (Fin n) F).mulVec x ∈ Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧ y = fun j => (A : Matrix (Fin n) (Fin n) F) j i}) := by
  intro F _ n A w g h k x hx
  let P : Submodule F (Fin n → F) :=
    Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧ y = fun j => (A : Matrix (Fin n) (Fin n) F) j i}
  change x ∈ P at hx
  change (↑g⁻¹ : Matrix (Fin n) (Fin n) F).mulVec x ∈ P
  let T : P →ₗ[F] (Fin n → F) :=
    (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)).comp P.subtype
  have hinv (v : Fin n → F) :
      (↑g⁻¹ : Matrix (Fin n) (Fin n) F).mulVec
        ((g : Matrix (Fin n) (Fin n) F).mulVec v) = v := by
    have hm : (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) = 1 := by
      exact congrArg (fun u : (Matrix (Fin n) (Fin n) F)ˣ => (u : Matrix (Fin n) (Fin n) F))
        (inv_mul_cancel g)
    simpa only [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
  have hT : Function.Injective T := by
    intro u v huv
    change (g : Matrix (Fin n) (Fin n) F).mulVec (u : Fin n → F) =
      (g : Matrix (Fin n) (Fin n) F).mulVec (v : Fin n → F) at huv
    apply Subtype.ext
    exact (hinv ↑u).symm.trans ((congrArg
      (fun z => (↑g⁻¹ : Matrix (Fin n) (Fin n) F).mulVec z) huv).trans (hinv ↑v))
  have hle : LinearMap.range T ≤ P := by
    rintro _ ⟨v, rfl⟩
    exact h k (v : Fin n → F) v.property
  have hrank : Module.finrank F (LinearMap.range T) = Module.finrank F P := by
    first
    | exact (LinearEquiv.ofInjective T hT).finrank_eq.symm
    | exact LinearMap.finrank_range_of_inj hT
    | exact LinearMap.finrank_range_of_inj T hT
  have heq : LinearMap.range T = P := by
    apply Submodule.eq_of_le_of_finrank_le hle
    exact hrank.ge
  have hxr : x ∈ LinearMap.range T := heq.symm ▸ hx
  rcases hxr with ⟨v, hv⟩
  change (g : Matrix (Fin n) (Fin n) F).mulVec (v : Fin n → F) = x at hv
  rw [← hv, hinv]
  exact v.property
