import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic

theorem Conjectures.CenterManuscripts.LocalFactorialPeriod : (by
  classical
  exact ∀ (G X Y : Type) [AddCommGroup G] [AddAction G X] (m : ℕ) (box : G → Fin m) (t : X → Y), (∀ g h, box g = box h → ∀ x : X, t (g +ᵥ x) = t (h +ᵥ x)) → ∀ g : G, ∀ x : X, t ((m.factorial • g) +ᵥ x) = t x) := by
  intro G X Y _ _ m box t hbox g x
  let label : Fin (m + 1) → Fin m := fun i => box (i.val • g)
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simp)
  obtain ⟨i, j, hij, hlabel⟩ : ∃ i j : Fin (m + 1), i < j ∧ label i = label j := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  let d := j.val - i.val
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hdm : d ≤ m := le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ j.isLt)
  have hsplit : j.val • g = d • g + i.val • g := by
    rw [← add_nsmul, Nat.sub_add_cancel (show i.val ≤ j.val from Nat.le_of_lt hij)]
  have hperiod (y : X) : t ((d • g) +ᵥ y) = t y := by
    have hcancel : (i.val • g) +ᵥ (-(i.val • g) +ᵥ y) = y := by
      rw [← add_vadd, add_neg_cancel, zero_vadd]
    have h := hbox (j.val • g) (i.val • g) hlabel.symm (-(i.val • g) +ᵥ y)
    rw [hsplit, add_vadd, hcancel] at h
    exact h
  have hmul (k : ℕ) : ∀ y : X, t (((d * k) • g) +ᵥ y) = t y := by
    induction k with
    | zero => intro y; rw [Nat.mul_zero, zero_nsmul, zero_vadd]
    | succ k ih =>
      intro y
      rw [Nat.mul_succ, add_nsmul, add_vadd, ih, hperiod]
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hd hdm
  rw [hk]
  exact hmul k x
