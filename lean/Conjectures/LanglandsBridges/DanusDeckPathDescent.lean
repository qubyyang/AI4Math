import Mathlib.RepresentationTheory.Invariants

theorem Conjectures.LanglandsBridges.DanusDeckPathDescent : (by
  classical
  exact
    ∀ (G k V W X : Type) [Group G] [Fintype G] [Field k] [CharZero k]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      [AddCommGroup X] [Module k X] (ρ : Representation k G V)
      (σ : Representation k G W) (τ : Representation k G X)
      (d : V →ₗ[k] W) (r : V →ₗ[k] X) (w : W) (x : X),
      (∀ g v, d (ρ g v) = σ g (d v)) → (∀ g v, r (ρ g v) = τ g (r v)) →
      (∀ g, σ g w = w) → (∀ g, τ g x = x) →
      (∃ v, d v = w ∧ r v = x) →
      ∃ v, d v = w ∧ r v = x ∧ (∀ g, ρ g v = v) ∧
        ∀ u, (d u = w ∧ r u = x ∧ (∀ g, ρ g u = u) ↔
          u-v ∈ LinearMap.ker d ⊓ LinearMap.ker r ⊓ ρ.invariants)) := by
  classical
  intro G k V W X _ _ _ _ _ _ _ _ _ _ ρ σ τ d r w x hd hr hw hx hlift
  obtain ⟨a, had, har⟩ := hlift
  haveI : Nonempty G := ⟨1⟩
  have hcard : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let v : V := (Fintype.card G : k)⁻¹ • ρ.norm a
  have havg (Y : Type) [AddCommGroup Y] [Module k Y]
      (f : V →ₗ[k] Y) (y : Y) (hy : ∀ g : G, f (ρ g a) = y) : f v = y := by
    dsimp only [v]
    rw [map_smul, Representation.norm, LinearMap.sum_apply, map_sum]
    simp only [hy, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have hdv : d v = w := havg W d w (fun g => by rw [hd g a, had, hw g])
  have hrv : r v = x := havg X r x (fun g => by rw [hr g a, har, hx g])
  have hfixed : ∀ g : G, ρ g v = v := by
    intro g
    dsimp only [v]
    rw [map_smul, ρ.self_norm_apply]
  refine ⟨v, hdv, hrv, hfixed, ?_⟩
  intro u
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Representation.mem_invariants, map_sub,
    and_assoc]
  constructor
  · rintro ⟨hdu, hru, hu⟩
    exact ⟨by rw [hdu, hdv, sub_self], by rw [hru, hrv, sub_self],
      fun g => by rw [hu g, hfixed g]⟩
  · rintro ⟨hdu, hru, hu⟩
    refine ⟨(sub_eq_zero.mp hdu).trans hdv, (sub_eq_zero.mp hru).trans hrv, ?_⟩
    intro g
    calc
      ρ g u = (ρ g u - ρ g v) + ρ g v := (sub_add_cancel _ _).symm
      _ = (u - v) + v := by rw [hu g, hfixed g]
      _ = u := sub_add_cancel _ _
