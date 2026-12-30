import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

theorem Conjectures.LanglandsBridges.DanusContinuedResidueImage : (by
  classical
  exact
    ∀ (k C H R : Type) [Field k] [AddCommGroup C] [Module k C]
      [AddCommGroup H] [Module k H] [AddCommGroup R] [Module k R]
      [FiniteDimensional k C] [FiniteDimensional k H] [FiniteDimensional k R]
      (L : Submodule k R) (p : C →ₗ[k] H × R) (s : H →ₗ[k] C),
      (∀ x, p (s x) = (x,0)) →
      (∀ r ∈ L, ∃ x, (p x).2 = r) →
      Module.finrank k C ≤ Module.finrank k H + Module.finrank k L →
      ∃ e : C ≃ₗ[k] (H × L), ∀ x, p x = ((e x).1, (e x).2.val)) := by
  classical
  intro k C H R _ _ _ _ _ _ _ _ _ _ L p s hsection hlift hdim
  have liftPair (h : H) (r : R) (hr : r ∈ L) : ∃ x, p x = (h, r) := by
    obtain ⟨x, hx⟩ := hlift r hr
    refine ⟨x - s ((p x).1) + s h, ?_⟩
    rw [map_add, map_sub, hsection ((p x).1), hsection h]
    apply Prod.ext
    · change (p x).1 - (p x).1 + h = h
      rw [sub_self, zero_add]
    · change (p x).2 - 0 + 0 = r
      simpa only [sub_zero, add_zero] using hx
  let S : Submodule k (H × R) := (⊤ : Submodule k H).prod L
  have hle : S ≤ LinearMap.range p := by
    rintro ⟨h, r⟩ hz
    change (h, r) ∈ (⊤ : Submodule k H).prod L at hz
    exact LinearMap.mem_range.mpr (liftPair h r (Submodule.mem_prod.mp hz).2)
  have hS : Module.finrank k S = Module.finrank k H + Module.finrank k L := by
    calc
      Module.finrank k S = Module.finrank k (↥(⊤ : Submodule k H) × ↥L) :=
        ((⊤ : Submodule k H).prodEquiv L).finrank_eq
      _ = _ := by rw [Module.finrank_prod, finrank_top]
  have hbound : Module.finrank k C ≤ Module.finrank k S := by
    simpa only [hS] using hdim
  have hrange : S = LinearMap.range p :=
    Submodule.eq_of_le_of_finrank_le hle ((LinearMap.finrank_range_le p).trans hbound)
  have hresidue (x : C) : (p x).2 ∈ L := by
    have hx : p x ∈ S := by
      rw [hrange]
      exact LinearMap.mem_range_self p x
    change p x ∈ (⊤ : Submodule k H).prod L at hx
    exact (Submodule.mem_prod.mp hx).2
  let q : C →ₗ[k] (H × L) :=
    ((LinearMap.fst k H R).comp p).prod
      (LinearMap.codRestrict L ((LinearMap.snd k H R).comp p) hresidue)
  have hsurj : Function.Surjective q := by
    rintro ⟨h, r⟩
    obtain ⟨x, hx⟩ := liftPair h r.val r.property
    refine ⟨x, Prod.ext ?_ (Subtype.ext ?_)⟩
    · change (p x).1 = h
      exact congrArg (fun y : H × R => y.1) hx
    · change (p x).2 = r.val
      exact congrArg (fun y : H × R => y.2) hx
  have hdim' : Module.finrank k C = Module.finrank k (H × L) := by
    rw [Module.finrank_prod, ← hS]
    exact le_antisymm hbound ((Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le p))
  have hinj : Function.Injective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').2 hsurj
  have hbij : Function.Bijective q := ⟨hinj, hsurj⟩
  refine ⟨LinearEquiv.ofBijective q hbij, ?_⟩
  intro x
  exact Prod.ext rfl rfl
