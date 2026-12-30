import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

theorem Conjectures.LanglandsBridges.DanusCentralGraphFibreProduct : (by
  classical
  exact
    ∀ (k Z H : Type) [Field k] [AddCommGroup Z] [Module k Z]
      [AddCommGroup H] [Module k H] (D : Submodule k Z) (σ : Z →ₗ[k] H),
      Disjoint D (LinearMap.ker σ) →
      let A := D.map σ
      let s : (Z ⧸ D) →ₗ[k] (H ⧸ A) := D.liftQ (A.mkQ.comp σ) (by
        intro x hx
        exact (Submodule.Quotient.mk_eq_zero A).mpr ⟨x,hx,rfl⟩)
      ∃ e : Z ≃ {p : (Z ⧸ D) × H // s p.1 = A.mkQ p.2},
        ∀ z, (e z).val = (D.mkQ z, σ z)) := by
  intro k Z H _ _ _ _ _ D σ hD A s
  have hs (z : Z) : s (D.mkQ z) = A.mkQ (σ z) := rfl
  let f : Z → {p : (Z ⧸ D) × H // s p.1 = A.mkQ p.2} :=
    fun z => ⟨(D.mkQ z, σ z), hs z⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hpair : (D.mkQ x, σ x) = (D.mkQ y, σ y) := congrArg Subtype.val hxy
    have hq : D.mkQ x = D.mkQ y := congrArg Prod.fst hpair
    have hσ : σ x = σ y := congrArg Prod.snd hpair
    have hsub : x - y ∈ D := (Submodule.Quotient.eq D).mp hq
    have hzero : σ (x - y) = 0 := by
      rw [map_sub, hσ, sub_self]
    exact sub_eq_zero.mp ((LinearMap.disjoint_ker.mp hD) (x - y) hsub hzero)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨q, y⟩, hp⟩
    change s q = A.mkQ y at hp
    obtain ⟨z, hz⟩ := D.mkQ_surjective q
    have hq : A.mkQ y = A.mkQ (σ z) := calc
      A.mkQ y = s q := hp.symm
      _ = s (D.mkQ z) := congrArg (fun t => s t) hz.symm
      _ = A.mkQ (σ z) := hs z
    have hmem : y - σ z ∈ D.map σ := (Submodule.Quotient.eq A).mp hq
    obtain ⟨d, hd, hdσ⟩ := Submodule.mem_map.mp hmem
    have hd0 : D.mkQ d = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hd
    refine ⟨d + z, Subtype.ext ?_⟩
    change (D.mkQ (d + z), σ (d + z)) = (q, y)
    apply Prod.ext
    · change D.mkQ (d + z) = q
      rw [map_add, hd0, zero_add, hz]
    · change σ (d + z) = y
      rw [map_add, hdσ, sub_add_cancel]
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun z => rfl⟩
