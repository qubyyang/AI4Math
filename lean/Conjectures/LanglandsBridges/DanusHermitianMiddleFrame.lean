import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring.Basic

theorem Conjectures.LanglandsBridges.DanusHermitianMiddleFrame : (by
  classical
  exact
    ∀ (E : Type) [Field E] (σ : E ≃+* E) (a : E),
      Function.Involutive σ → a + σ a ≠ 0 →
      let H := fun (x y : E × E) => σ x.1 * y.2 + σ x.2 * y.1
      ∃ e : (E × E) ≃ₗ[E] (E × E),
        e (1,0) = (1,a) ∧ e (0,1) = (1,-σ a) ∧
        ∀ x y, H (e x) (e y) = (a+σ a) * (σ x.1 * y.1 - σ x.2 * y.2)) := by
  intro E inst σ a hσ ha
  let e : (E × E) ≃ₗ[E] (E × E) :=
    { toFun := fun x => (x.1 + x.2, a * x.1 - σ a * x.2)
      invFun := fun x =>
        ((x.2 + σ a * x.1) / (a + σ a), (a * x.1 - x.2) / (a + σ a))
      map_add' := by
        intro x y
        apply Prod.ext
        · change (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2)
          ring1
        · change a * (x.1 + y.1) - σ a * (x.2 + y.2) =
            (a * x.1 - σ a * x.2) + (a * y.1 - σ a * y.2)
          ring1
      map_smul' := by
        intro c x
        apply Prod.ext
        · change c * x.1 + c * x.2 = c * (x.1 + x.2)
          ring1
        · change a * (c * x.1) - σ a * (c * x.2) = c * (a * x.1 - σ a * x.2)
          ring1
      left_inv := by
        intro x
        apply Prod.ext
        · change (a * x.1 - σ a * x.2 + σ a * (x.1 + x.2)) / (a + σ a) = x.1
          apply (div_eq_iff ha).2
          ring1
        · change (a * (x.1 + x.2) - (a * x.1 - σ a * x.2)) / (a + σ a) = x.2
          apply (div_eq_iff ha).2
          ring1
      right_inv := by
        intro x
        apply Prod.ext
        · change (x.2 + σ a * x.1) / (a + σ a) + (a * x.1 - x.2) / (a + σ a) = x.1
          rw [← add_div]
          apply (div_eq_iff ha).2
          ring1
        · change a * ((x.2 + σ a * x.1) / (a + σ a)) -
              σ a * ((a * x.1 - x.2) / (a + σ a)) = x.2
          rw [mul_div_assoc', mul_div_assoc', ← sub_div]
          apply (div_eq_iff ha).2
          ring1 }
  refine ⟨e, ?_, ?_, ?_⟩
  · change (1 + 0, a * 1 - σ a * 0) = (1, a)
    simp
  · change (0 + 1, a * 0 - σ a * 1) = (1, -σ a)
    simp
  · intro x y
    change σ (x.1 + x.2) * (a * y.1 - σ a * y.2) +
        σ (a * x.1 - σ a * x.2) * (y.1 + y.2) =
      (a + σ a) * (σ x.1 * y.1 - σ x.2 * y.2)
    have hσa : σ (σ a) = a := hσ a
    simp only [map_add, map_sub, map_mul, hσa]
    ring1
