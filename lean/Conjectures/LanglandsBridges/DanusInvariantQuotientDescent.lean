import Mathlib.LinearAlgebra.Isomorphisms

theorem Conjectures.LanglandsBridges.DanusInvariantQuotientDescent : (by
  classical
  exact
    ∀ (R V W : Type) [CommRing R] [AddCommGroup V] [Module R V]
      [AddCommGroup W] [Module R W] (c : R)
      (a : Module.End R V) (b : Module.End R W) (q : V →ₗ[R] W)
      (U : Submodule R V) (D : Submodule R W),
      2 * c = 1 → Function.Involutive a → Function.Involutive b →
      Function.Surjective q → (∀ x, q (a x) = b (q x)) →
      (∀ x, x ∈ U ↔ a x = x) → (∀ y, y ∈ D ↔ b y = y) →
      ∃ e : (↥U ⧸ LinearMap.ker (q.comp U.subtype)) ≃ₗ[R] D,
        ∀ x : ↥U, (e ((LinearMap.ker (q.comp U.subtype)).mkQ x)).val = q x.val) := by
  classical
  intro R V W _ _ _ _ _ c a b q U D hc ha _hb hq hcomm hU hD
  have hmaps (x : ↥U) : (q.comp U.subtype) x ∈ D := by
    change q x.val ∈ D
    apply (hD (q x.val)).2
    rw [← hcomm x.val, (hU x.val).1 x.property]
  let f : ↥U →ₗ[R] ↥D := LinearMap.codRestrict D (q.comp U.subtype) hmaps
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨v, hv⟩ := hq y.val
    have hy : b y.val = y.val := (hD y.val).1 y.property
    have hu : c • (v + a v) ∈ U := by
      apply (hU (c • (v + a v))).2
      rw [map_smul, map_add, ha v, add_comm (a v) v]
    refine ⟨⟨c • (v + a v), hu⟩, Subtype.ext ?_⟩
    change q (c • (v + a v)) = y.val
    have hc' : c * 2 = 1 := (mul_comm c 2).trans hc
    rw [map_smul, map_add, hcomm v, hv, hy, ← two_smul R, smul_smul, hc', one_smul]
  have hk : LinearMap.ker (q.comp U.subtype) = LinearMap.ker f :=
    (LinearMap.ker_codRestrict D (q.comp U.subtype) hmaps).symm
  refine ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf), ?_⟩
  intro x
  rw [LinearEquiv.trans_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk] <;> rfl
