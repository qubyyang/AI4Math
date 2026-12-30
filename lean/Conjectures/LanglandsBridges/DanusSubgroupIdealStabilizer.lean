import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.RingTheory.Ideal.Maps

theorem Conjectures.LanglandsBridges.DanusSubgroupIdealStabilizer : (by
  classical
  exact
    ∀ (k A G : Type) [Field k] [CommRing A] [Algebra k A] [Group G]
      (ρ : G →* (A ≃ₐ[k] A)) (K : Subgroup G) (I : Ideal A)
      (W : Submodule k A) (S : Set A) (ε : A →ₐ[k] k),
      Ideal.span S = I → S ⊆ (W : Set A) →
      (∀ g x, x ∈ W → ρ g x ∈ W) →
      (∀ g ∈ K, ∀ x ∈ I, ρ g x ∈ I) →
      (∀ x ∈ I, ε x = 0) →
      (∀ g, (∀ x ∈ I, ε (ρ g x) = 0) → g ∈ K) →
      ∀ g, (g ∈ K ↔ (∀ x, (x ∈ W ∧ x ∈ I) ↔ (ρ g x ∈ W ∧ ρ g x ∈ I)))) := by
  intro k A G _ _ _ _ ρ K I W S ε hspan hSW hW hI hε hdetect g
  constructor
  · intro hg x
    constructor
    · intro hx
      exact ⟨hW g x hx.1, hI g hg x hx.2⟩
    · intro hx
      have hcancel : ρ (g⁻¹) (ρ g x) = x := by
        rw [← AlgEquiv.mul_apply, ← ρ.map_mul, inv_mul_cancel, ρ.map_one, AlgEquiv.one_apply]
      have hxW := hW (g⁻¹) (ρ g x) hx.1
      have hxI := hI (g⁻¹) (K.inv_mem hg) (ρ g x) hx.2
      rw [hcancel] at hxW hxI
      exact ⟨hxW, hxI⟩
  · intro hg
    let f : A →ₐ[k] k := ε.comp (ρ g).toAlgHom
    have hker : I ≤ RingHom.ker f := by
      rw [← hspan]
      apply Ideal.span_le.mpr
      intro x hx
      have hxI : x ∈ I := by
        rw [← hspan]
        exact Ideal.subset_span hx
      apply RingHom.mem_ker.mpr
      change ε (ρ g x) = 0
      exact hε (ρ g x) ((hg x).mp ⟨hSW hx, hxI⟩).2
    apply hdetect g
    intro x hx
    change f x = 0
    exact RingHom.mem_ker.mp (hker hx)
