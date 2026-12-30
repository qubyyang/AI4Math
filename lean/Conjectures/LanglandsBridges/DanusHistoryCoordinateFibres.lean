import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusHistoryCoordinateFibres : (by
  classical
  exact
    ∀ (k I J : Type) [Field k] [Fintype I] [Fintype J] (a b : J → I)
      (e : J → k) (x : I → k),
      let D : (I → k) →ₗ[k] (J → k) :=
        { toFun := fun v j => v (a j) - v (b j)
          map_add' := by intros; ext; simp; abel
          map_smul' := by intros; ext; simp [mul_sub] }
      let R := Relation.EqvGen (fun i l => ∃ j, a j = i ∧ b j = l)
      D x = e →
      ∃ f : {v : I → k // D v = e} ≃ (Quotient (⟨R, ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h, fun h l => Relation.EqvGen.trans _ _ _ h l⟩⟩ : Setoid I) → k),
        ∀ v i, f v (Quotient.mk _ i) = v.val i - x i) := by
  intro k I J hk hI hJ a b e x D R hx
  let S : Setoid I :=
    ⟨R, ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
      fun h l => Relation.EqvGen.trans _ _ _ h l⟩⟩
  have difference_eq (v : {v : I → k // D v = e}) (i l : I) (h : R i l) :
      v.val i - x i = v.val l - x l := by
    induction h with
    | rel i l h =>
      obtain ⟨j, hi, hl⟩ := h
      rw [← hi, ← hl]
      have hj := congrFun (v.property.trans hx.symm) j
      change v.val (a j) - v.val (b j) = x (a j) - x (b j) at hj
      calc
        v.val (a j) - x (a j) =
            (v.val (a j) - v.val (b j)) - (x (a j) - x (b j)) +
              (v.val (b j) - x (b j)) := by abel
        _ = v.val (b j) - x (b j) := by rw [hj, sub_self, zero_add]
    | refl i => rfl
    | symm i l h ih => exact ih.symm
    | trans i l m h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  let toClass : {v : I → k // D v = e} → Quotient S → k := fun v =>
    Quotient.lift (s := S) (fun i => v.val i - x i) (difference_eq v)
  let fromClass : (Quotient S → k) → {v : I → k // D v = e} := fun g =>
    ⟨fun i => g (Quotient.mk S i) + x i, by
      funext j
      have h : Quotient.mk S (a j) = Quotient.mk S (b j) :=
        Quotient.sound (s := S)
          (show R (a j) (b j) from Relation.EqvGen.rel _ _ ⟨j, rfl, rfl⟩)
      change (g (Quotient.mk S (a j)) + x (a j)) -
        (g (Quotient.mk S (b j)) + x (b j)) = e j
      calc
        _ = x (a j) - x (b j) := by
          rw [h]
          abel
        _ = e j := congrFun hx j⟩
  let f : {v : I → k // D v = e} ≃ (Quotient S → k) :=
    { toFun := toClass
      invFun := fromClass
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        change (v.val i - x i) + x i = v.val i
        exact sub_add_cancel _ _
      right_inv := by
        intro g
        funext q
        refine Quotient.inductionOn q ?_
        intro i
        change (g (Quotient.mk S i) + x i) - x i = g (Quotient.mk S i)
        exact add_sub_cancel_right _ _ }
  exact ⟨f, fun v i => rfl⟩
