import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs

theorem Conjectures.LanglandsBridges.DanusCubicCentroidCommutation : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (C : V →ₗ[k] V →ₗ[k] V →ₗ[k] k),
      Function.Injective C →
      (∀ x y z, C x y z = C y x z) → (∀ x y z, C x y z = C x z y) →
      let E := {B : Module.End k V | ∀ x y z, C (B x) y z = C (B y) x z}
      (∀ A ∈ E, ∀ B ∈ E, A * B = B * A) ∧
        ∃ S : Subalgebra k (Module.End k V), (S : Set (Module.End k V)) = E) := by
  intro k V _ _ _ C hC hxy hyz
  let E : Set (Module.End k V) :=
    {B | ∀ x y z, C (B x) y z = C (B y) x z}
  change (∀ A ∈ E, ∀ B ∈ E, A * B = B * A) ∧
    ∃ S : Subalgebra k (Module.End k V), (S : Set (Module.End k V)) = E
  have moveSecond {A : Module.End k V} (hA : A ∈ E) (x y z : V) :
      C (A x) y z = C x (A y) z := by
    change ∀ u v w, C (A u) v w = C (A v) u w at hA
    exact (hA x y z).trans (hxy (A y) x z)
  have moveThird {A : Module.End k V} (hA : A ∈ E) (x y z : V) :
      C (A x) y z = C x y (A z) := by
    calc
      C (A x) y z = C (A x) z y := hyz (A x) y z
      _ = C x (A z) y := moveSecond hA x z y
      _ = C x y (A z) := hyz x (A z) y
  have commuteAt {A B : Module.End k V} (hA : A ∈ E) (hB : B ∈ E) (x : V) :
      A (B x) = B (A x) := by
    apply hC
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    calc
      C (A (B x)) y z = C (B x) (A y) z := moveSecond hA (B x) y z
      _ = C x (A y) (B z) := moveThird hB x (A y) z
      _ = C (A x) y (B z) := (moveSecond hA x y (B z)).symm
      _ = C (B (A x)) y z := (moveThird hB (A x) y z).symm
  refine ⟨?_, ?_⟩
  · intro A hA B hB
    apply LinearMap.ext
    intro x
    change A (B x) = B (A x)
    exact commuteAt hA hB x
  · have containsZero : (0 : Module.End k V) ∈ E := by
      change ∀ x y z, C ((0 : Module.End k V) x) y z =
        C ((0 : Module.End k V) y) x z
      intro x y z
      simp only [LinearMap.zero_apply, map_zero]
    have containsOne : (1 : Module.End k V) ∈ E := by
      change ∀ x y z, C x y z = C y x z
      exact hxy
    have closedSum {A B : Module.End k V} (hA : A ∈ E) (hB : B ∈ E) :
        A + B ∈ E := by
      change ∀ x y z, C (A x) y z = C (A y) x z at hA
      change ∀ x y z, C (B x) y z = C (B y) x z at hB
      change ∀ x y z, C (A x + B x) y z = C (A y + B y) x z
      intro x y z
      simp only [map_add, LinearMap.add_apply, hA x y z, hB x y z]
    have closedProduct {A B : Module.End k V} (hA : A ∈ E) (hB : B ∈ E) :
        A * B ∈ E := by
      change ∀ x y z, C (A (B x)) y z = C (A (B y)) x z
      intro x y z
      calc
        C (A (B x)) y z = C (B x) (A y) z := moveSecond hA (B x) y z
        _ = C x (B (A y)) z := moveSecond hB x (A y) z
        _ = C x (A (B y)) z := congrArg (fun v => C x v z) (commuteAt hA hB y).symm
        _ = C (A (B y)) x z := hxy x (A (B y)) z
    have containsScalars (a : k) : algebraMap k (Module.End k V) a ∈ E := by
      change ∀ x y z, C (algebraMap k (Module.End k V) a x) y z =
        C (algebraMap k (Module.End k V) a y) x z
      intro x y z
      simp only [Module.algebraMap_end_apply, LinearMap.map_smul, LinearMap.smul_apply, hxy x y z]
    let M : Submonoid (Module.End k V) :=
      ⟨⟨E, fun {_ _} hA hB => closedProduct hA hB⟩, containsOne⟩
    let T : Subsemiring (Module.End k V) :=
      Subsemiring.mk M (fun {_ _} hA hB => closedSum hA hB) containsZero
    exact ⟨Subalgebra.mk (R := k) T containsScalars, rfl⟩
