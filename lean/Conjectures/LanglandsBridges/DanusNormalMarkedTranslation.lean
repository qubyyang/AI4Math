import Mathlib.Algebra.Ring.Defs
import Mathlib.Logic.Equiv.Defs

theorem Conjectures.LanglandsBridges.DanusNormalMarkedTranslation : (∀ (R I : Type) [CommRing R] (a w b : I → R),
    ∃ e : {d : I → R // ∀ i, b i = a i*d i + a i^2*w i} ≃
      {d : I → R // ∀ i, b i = a i*d i},
    (∀ d i, (e d).val i = d.val i + a i*w i) ∧
    (∀ d i, a i = 0 → (e d).val i = d.val i)) := by
  intro R I _ a w b
  let e : {d : I → R // ∀ i, b i = a i * d i + a i ^ 2 * w i} ≃
      {d : I → R // ∀ i, b i = a i * d i} :=
    { toFun := fun d => ⟨fun i => d.val i + a i * w i, by
        intro i
        calc
          b i = a i * d.val i + a i ^ 2 * w i := d.property i
          _ = a i * (d.val i + a i * w i) := by
            simp only [mul_add, pow_two, mul_assoc]⟩
      invFun := fun d => ⟨fun i => d.val i - a i * w i, by
        intro i
        calc
          b i = a i * d.val i := d.property i
          _ = a i * (d.val i - a i * w i) + a i ^ 2 * w i := by
            simp only [mul_sub, pow_two, mul_assoc, sub_add_cancel]⟩
      left_inv := by
        intro d
        apply Subtype.ext
        funext i
        exact add_sub_cancel_right (d.val i) (a i * w i)
      right_inv := by
        intro d
        apply Subtype.ext
        funext i
        exact sub_add_cancel (d.val i) (a i * w i) }
  refine ⟨e, ?_, ?_⟩
  · intro d i
    rfl
  · intro d i hi
    change d.val i + a i * w i = d.val i
    rw [hi, zero_mul, add_zero]
