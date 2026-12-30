import Mathlib.LinearAlgebra.Dual.Lemmas

theorem Conjectures.LanglandsBridges.DanusHorizontalFlagLift : (by
  classical
  exact
    ∀ (k E B : Type) [Field k] [AddCommGroup E] [Module k E] [AddCommGroup B] [Module k B]
      (p : E →ₗ[k] B) (T : Submodule k E),
      T ⊔ LinearMap.ker p = ⊤ →
      ∃ e : (Submodule.dualAnnihilator T) ≃ₗ[k]
        (Submodule.dualAnnihilator (Submodule.comap (LinearMap.ker p).subtype T)),
        ∀ f v, (e f).val v = f.val v.val) := by
  classical
  intro k E B _ _ _ _ _ p T h
  let V : Submodule k E := LinearMap.ker p
  let S : Submodule k V := T.comap V.subtype
  let q : (V ⧸ S) →ₗ[k] (E ⧸ T) := S.mapQ T V.subtype le_rfl
  have hq_injective : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    change LinearMap.ker (S.mapQ T V.subtype le_rfl) = ⊥
    rw [Submodule.ker_mapQ]
    exact Submodule.mkQ_map_self S
  have hq_surjective : Function.Surjective q := by
    apply LinearMap.range_eq_top.mp
    change LinearMap.range (S.mapQ T V.subtype le_rfl) = ⊤
    rw [Submodule.range_mapQ, Submodule.range_subtype, Submodule.map_mkQ_eq_top]
    exact h
  let u : (V ⧸ S) ≃ₗ[k] (E ⧸ T) := LinearEquiv.ofBijective q ⟨hq_injective, hq_surjective⟩
  refine ⟨(T.dualQuotEquivDualAnnihilator.symm.trans u.dualMap).trans
    S.dualQuotEquivDualAnnihilator, ?_⟩
  intro f v
  have hu : u (Submodule.Quotient.mk v) = Submodule.Quotient.mk (p := T) v.val := rfl
  change S.dualQuotEquivDualAnnihilator (u.dualMap (T.dualQuotEquivDualAnnihilator.symm f)) v =
    f v.val
  simp only [Submodule.dualQuotEquivDualAnnihilator_apply, LinearEquiv.dualMap_apply, hu,
    Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
