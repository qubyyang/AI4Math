import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.Choose

theorem Conjectures.LanglandsBridges.TypeAProjectiveCommutant : (by
  classical
  exact
    ∀ (k G V : Type) [Field k] [Infinite k] [Group G] [AddCommGroup V] [Module k V]
      (ρ : Representation k G V),
      let stable := fun U : Submodule k V => ∀ g x, x ∈ U → ρ g x ∈ U
      (∀ U, stable U → ∃ W, stable W ∧ IsCompl U W) →
      (∃ S : Finset (Module.End k V), ∀ A : Module.End k V,
        IsUnit A → (∀ g, Commute A (ρ g)) → ∃ B ∈ S, ∃ t : kˣ, A = t.val • B) →
      ∀ U, stable U → U = ⊥ ∨ U = ⊤) := by
  classical
  intro k G V _ _ _ _ _ ρ
  try dsimp only
  intro hComplement hFinite U hU
  by_cases hUbot : U = ⊥
  · exact Or.inl hUbot
  by_cases hUtop : U = ⊤
  · exact Or.inr hUtop
  exfalso
  obtain ⟨W, hW, hUW⟩ := hComplement U hU
  have hWbot : W ≠ ⊥ := by
    intro h
    apply hUtop
    simpa only [h, sup_bot_eq] using hUW.sup_eq_top
  obtain ⟨u, hu, hu0⟩ := U.ne_bot_iff.mp hUbot
  obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp hWbot
  have extOnSummands {F H : Module.End k V}
      (hFU : ∀ x ∈ U, F x = H x) (hFW : ∀ x ∈ W, F x = H x) : F = H := by
    apply LinearMap.ext
    intro x
    obtain ⟨xU, xW, rfl, _⟩ :=
      Submodule.existsUnique_add_of_isCompl (p := U) (q := W) hUW x
    simp only [map_add, hFU (xU : V) xU.property, hFW (xW : V) xW.property]
  let A (a : kˣ) : Module.End k V :=
    LinearMap.ofIsCompl hUW (a.val • U.subtype) W.subtype
  have hOnU (a : kˣ) (x : V) (hx : x ∈ U) : A a x = a.val • x := by
    exact LinearMap.ofIsCompl_apply_left hUW
      (φ := a.val • U.subtype) (ψ := W.subtype) (⟨x, hx⟩ : U)
  have hOnW (a : kˣ) (x : V) (hx : x ∈ W) : A a x = x := by
    exact LinearMap.ofIsCompl_apply_right hUW
      (φ := a.val • U.subtype) (ψ := W.subtype) (⟨x, hx⟩ : W)
  have hInverse (a : kˣ) : A a * A a⁻¹ = 1 := by
    apply extOnSummands
    · intro x hx
      change A a (A a⁻¹ x) = x
      rw [hOnU a⁻¹ x hx, hOnU a _ (U.smul_mem (a⁻¹).val hx),
        smul_smul, Units.mul_inv, one_smul]
    · intro x hx
      change A a (A a⁻¹ x) = x
      rw [hOnW a⁻¹ x hx, hOnW a x hx]
  have hUnit (a : kˣ) : IsUnit (A a) :=
    ⟨⟨A a, A a⁻¹, hInverse a, by simpa only [inv_inv] using hInverse a⁻¹⟩, rfl⟩
  have hCommute (a : kˣ) (g : G) : Commute (A a) (ρ g) := by
    change A a * ρ g = ρ g * A a
    apply extOnSummands
    · intro x hx
      change A a (ρ g x) = ρ g (A a x)
      rw [hOnU a (ρ g x) (hU g x hx), hOnU a x hx, (ρ g).map_smul]
    · intro x hx
      change A a (ρ g x) = ρ g (A a x)
      rw [hOnW a (ρ g x) (hW g x hx), hOnW a x hx]
  obtain ⟨S, hS⟩ := hFinite
  have hRep (a : kˣ) : ∃ B ∈ S, ∃ t : kˣ, A a = t.val • B :=
    hS (A a) (hUnit a) (hCommute a)
  choose B hB t ht using hRep
  let representative (a : kˣ) : ↥S := ⟨B a, hB a⟩
  have hEval (a : kˣ) : w = (t a).val • B a w :=
    (hOnW a w hw).symm.trans (congrArg (fun F : Module.End k V => F w) (ht a))
  have hInjective : Function.Injective representative := by
    intro a b hab
    have hSame : B a = B b := congrArg (fun C : ↥S => C.val) hab
    have hNonzero : B a w ≠ 0 := by
      intro h
      exact hw0 (by simpa only [h, smul_zero] using hEval a)
    have hScalars : (t a).val = (t b).val := by
      apply smul_left_injective k hNonzero
      change (t a).val • B a w = (t b).val • B a w
      rw [← hEval a, hSame, ← hEval b]
    have hA : A a = A b := by
      calc
        A a = (t a).val • B a := ht a
        _ = (t b).val • B b := by rw [hScalars, hSame]
        _ = A b := (ht b).symm
    apply Units.ext
    apply smul_left_injective k hu0
    calc
      a.val • u = A a u := (hOnU a u hu).symm
      _ = A b u := congrArg (fun F : Module.End k V => F u) hA
      _ = b.val • u := hOnU b u hu
  haveI : Infinite {x : k // x ≠ (0 : k)} :=
    (Set.finite_singleton (0 : k)).infinite_compl.to_subtype
  haveI : Infinite kˣ :=
    Infinite.of_injective (unitsEquivNeZero (G₀ := k)).symm
      (unitsEquivNeZero (G₀ := k)).symm.injective
  exact (Infinite.of_injective representative hInjective).false
