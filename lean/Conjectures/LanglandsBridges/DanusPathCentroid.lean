import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.End

theorem Conjectures.LanglandsBridges.DanusPathCentroid : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (C : V → V → V → k) (A B : Module.End k V),
      (∀ x y z, C x y z = C y x z) → (∀ x y z, C x y z = C x z y) →
      (∀ x y, (∀ z w, C x z w = C y z w) → x = y) →
      (∀ x y z, C (A x) y z = C x (A y) z) →
      (∀ x y z, C (B x) y z = C x (B y) z) →
      Commute A B ∧ (∀ x y z, C ((A*B) x) y z = C x ((A*B) y) z)) := by
  intro k V instField instGroup instModule C A B _hswap12 hswap23 hsep hA hB
  have moveToThird (T : Module.End k V)
      (hT : ∀ x y z, C (T x) y z = C x (T y) z) (x y z : V) :
      C (T x) y z = C x y (T z) := by
    calc
      C (T x) y z = C (T x) z y := hswap23 (T x) y z
      _ = C x (T z) y := hT x z y
      _ = C x y (T z) := hswap23 x (T z) y
  have hcomm (x : V) : A (B x) = B (A x) := by
    apply hsep
    intro y z
    calc
      C (A (B x)) y z = C (B x) y (A z) := moveToThird A hA (B x) y z
      _ = C x (B y) (A z) := hB x y (A z)
      _ = C (A x) (B y) z := (moveToThird A hA x (B y) z).symm
      _ = C (B (A x)) y z := (hB (A x) y z).symm
  constructor
  · change A * B = B * A
    apply LinearMap.ext
    intro x
    change A (B x) = B (A x)
    exact hcomm x
  · intro x y z
    change C (A (B x)) y z = C x (A (B y)) z
    calc
      C (A (B x)) y z = C (B x) (A y) z := hA (B x) y z
      _ = C x (B (A y)) z := hB x (A y) z
      _ = C x (A (B y)) z := congrArg (fun v => C x v z) (hcomm y).symm
