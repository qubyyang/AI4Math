import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega

open Conjectures.Bsd.HwCoreMega.Flats

theorem Conjectures.Bsd.ClosureHwFlatsPressDiag : (Conjectures.Bsd.HwCoreMega.Targets.FlatsFeedbackAndDiagTarget) := by
  classical
  intro _ _ _
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro k _ hflat
    exact (hflat ⟨⟨dist, fun _ _ => dist_nonneg, dist_self, dist_comm, dist_triangle⟩, rfl⟩).elim
  · intro k _
    refine ⟨0, ?_⟩
    intro c _ _ _ _
    let A := Fin (2 ^ c.E)
    refine ⟨c.E, le_rfl, Nat.le_add_right _ _, A, inferInstance,
      by simp [A, Nat.card_eq_fintype_card], returnRail, ?_, ?_, ?_⟩
    · intro x
      unfold Near
      rw [sub_self, abs_zero]
      positivity
    · intro x
      unfold returnRail
      split
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · let V : EView (Point c.k) (Tip c.k → A) :=
        { supp := ∅, rel := fun _ x y => x = y }
      have hp : Paid V returnRail 0 :=
        Paid.here 0 (fun x y h => congrArg returnRail (show x = y from h))
      refine Paid.mono (Paid.pull hp id ?_) ?_
      · simp [EView.le, EView.comap, V]
      · have hr : (1 : ℝ) ≤ c.r := by exact_mod_cast (show 1 ≤ c.r from le_trans (by decide : 1 ≤ 2) c.hr)
        have hk : (1 : ℝ) ≤ c.k := by exact_mod_cast c.hk
        apply sub_nonneg.mpr
        exact (div_le_self (Nat.cast_nonneg c.E) (one_le_pow₀ hr)).trans
          (le_mul_of_one_le_left (Nat.cast_nonneg c.E) (by linarith))
