import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega

open Conjectures.Bsd.HwCoreMega.Flats

theorem Conjectures.Cuts.Refute9de72aa48bbb7e14c3cce89d : ¬ (Conjectures.Bsd.HwCoreMega.Targets.FlatsStampDeployBarrierTarget) := by
  rintro ⟨spec, _, _, barrier⟩
  obtain ⟨N, hN⟩ := barrier.barrier 2 le_rfl (spec.exists_price 2)
  let c : Scale :=
    { k := 2
      p := N + 2
      q := 1
      r := 2
      E := 0
      J := 1
      T := 1
      H := 1
      s := 0
      h := 0
      hk := by decide
      hp := by omega
      hq := le_rfl
      hr := le_rfl
      hJ := le_rfl
      hT := le_rfl
      hH := le_rfl }
  apply hN c (Nat.le_add_right N 2) rfl
  refine ⟨0, le_rfl, by simp [c], Unit, inferInstance, ?_, fun _ => 0, ?_, ?_, Paid.zero⟩
  · rw [pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  · intro x
    have hx : ∀ i : Fin c.k, x (false, i) = x (true, i) :=
      fun _ => Subsingleton.elim _ _
    simp [Near, returnRail, hx, c]
  · intro x
    simp [c]
