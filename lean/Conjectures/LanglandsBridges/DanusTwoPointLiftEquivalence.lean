import Mathlib.Algebra.Module.Basic
import Mathlib.Logic.Equiv.Defs

theorem Conjectures.LanglandsBridges.DanusTwoPointLiftEquivalence : (∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (p : W → V) (r s : k), r ≠ s →
    ∃ e : {z : (V × V) × (W × W) // p z.2.1 = z.1.1 + r • z.1.2 ∧
      p z.2.2 = z.1.1 + s • z.1.2} ≃ W × W, ∀ z, e z = z.val.2) := by
  intro k V W _ _ _ _ _ p r s hrs
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm
  let slope (w : W × W) : V := (s - r)⁻¹ • (p w.2 - p w.1)
  let lift (w : W × W) : {z : (V × V) × (W × W) //
      p z.2.1 = z.1.1 + r • z.1.2 ∧ p z.2.2 = z.1.1 + s • z.1.2} := by
    have hdiff : s • slope w - r • slope w = p w.2 - p w.1 := by
      rw [← sub_smul]
      change (s - r) • ((s - r)⁻¹ • (p w.2 - p w.1)) = p w.2 - p w.1
      rw [smul_smul, mul_inv_cancel₀ hsr, one_smul]
    refine ⟨((p w.1 - r • slope w, slope w), w), ?_⟩
    change p w.1 = (p w.1 - r • slope w) + r • slope w ∧
      p w.2 = (p w.1 - r • slope w) + s • slope w
    constructor
    · exact (sub_add_cancel _ _).symm
    · calc
        p w.2 = (p w.2 - p w.1) + p w.1 := (sub_add_cancel _ _).symm
        _ = (s • slope w - r • slope w) + p w.1 :=
          congrArg (fun x : V => x + p w.1) hdiff.symm
        _ = (p w.1 - r • slope w) + s • slope w := by
          simp only [sub_add_eq_add_sub, add_comm (s • slope w) (p w.1)]
  refine ⟨{ toFun := fun z => z.val.2
            invFun := lift
            left_inv := ?_
            right_inv := fun _ => rfl }, ?_⟩
  · intro z
    have hdiff : (s - r) • z.val.1.2 = p z.val.2.2 - p z.val.2.1 := by
      rw [z.property.2, z.property.1, sub_smul, add_sub_add_left_eq_sub]
    have hslope : slope z.val.2 = z.val.1.2 := by
      change (s - r)⁻¹ • (p z.val.2.2 - p z.val.2.1) = z.val.1.2
      rw [← hdiff, smul_smul, inv_mul_cancel₀ hsr, one_smul]
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · change p z.val.2.1 - r • slope z.val.2 = z.val.1.1
        rw [hslope, z.property.1, add_sub_cancel_right]
      · exact hslope
    · rfl
  · intro z
    rfl
