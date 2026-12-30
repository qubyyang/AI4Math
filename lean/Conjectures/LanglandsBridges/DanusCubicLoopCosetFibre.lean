import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.Coset.Defs

theorem Conjectures.LanglandsBridges.DanusCubicLoopCosetFibre : (by
  classical
  exact
    ∀ (G H : Type) [Group G] [Group H] (j : H →* G) (K : Subgroup G)
      (L : Subgroup H) (X : Type) [MulAction G X] (A : Set X) (x : X),
      K.comap j = L → (∀ g ∈ K, ∀ y, g • y ∈ A ↔ y ∈ A) →
      ∃ e : (H ⧸ L) ↪ (G ⧸ K), (∀ h : H, e (QuotientGroup.mk h) = QuotientGroup.mk (j h)) ∧
        e '' {c | ∃ h : H, QuotientGroup.mk h = c ∧ (j h)⁻¹ • x ∈ A} =
          Set.range e ∩ {c | ∃ g : G, QuotientGroup.mk g = c ∧ g⁻¹ • x ∈ A}) := by
  intro G H _ _ j K L X _ A x hL hInvariant
  have sameCoset (a b : H) :
      (QuotientGroup.mk (j a) : G ⧸ K) = QuotientGroup.mk (j b) ↔
        (QuotientGroup.mk a : H ⧸ L) = QuotientGroup.mk b := by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← hL, Subgroup.mem_comap, map_mul, map_inv]
  let f : (H ⧸ L) → (G ⧸ K) :=
    Quotient.lift (fun h : H => (QuotientGroup.mk (j h) : G ⧸ K))
      (fun a b hab => (sameCoset a b).2 (Quotient.sound hab))
  have hf : Function.Injective f := by
    intro c d hcd
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective d
    exact (sameCoset a b).1 hcd
  let e : (H ⧸ L) ↪ (G ⧸ K) := ⟨f, hf⟩
  have he (h : H) : e (QuotientGroup.mk h) = QuotientGroup.mk (j h) := rfl
  refine ⟨e, he, Set.ext fun c => ?_⟩
  constructor
  · rintro ⟨d, ⟨h, rfl, hh⟩, hd⟩
    exact ⟨⟨QuotientGroup.mk h, hd⟩, ⟨j h, (he h).symm.trans hd, hh⟩⟩
  · rintro ⟨⟨d, hd⟩, ⟨g, hg, hAg⟩⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective d
    have hcoset : (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk (j h) :=
      hg.trans (hd.symm.trans (he h))
    let k : G := g⁻¹ * j h
    have hk : k ∈ K := QuotientGroup.eq.mp hcoset
    have hprod : g * k = j h := mul_inv_cancel_left g (j h)
    have htransport : (j h)⁻¹ • x = k⁻¹ • (g⁻¹ • x) := by
      rw [← hprod, mul_inv_rev, mul_smul]
    have hh : (j h)⁻¹ • x ∈ A := by
      rw [htransport]
      exact (hInvariant k⁻¹ (K.inv_mem hk) (g⁻¹ • x)).2 hAg
    exact ⟨QuotientGroup.mk h, ⟨h, rfl, hh⟩, hd⟩
