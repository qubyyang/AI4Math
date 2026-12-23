import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomDerivRightShift : (by classical exact ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {f' : F} {t : ℝ}, HasDerivWithinAt (fun u => f (t + u)) f' (Set.Ici 0) 0 → HasDerivWithinAt f f' (Set.Ici t) t) := by
  intro F _ _ f f' t hf
  have hsub : HasDerivWithinAt (fun x : ℝ => x - t) 1 (Set.Ici t) t :=
    ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hmap : Set.MapsTo (fun x : ℝ => x - t) (Set.Ici t) (Set.Ici 0) :=
    fun _ hx => Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp hx))
  have hf' : HasDerivWithinAt (fun u => f (t + u)) f' (Set.Ici 0) (t - t) := by
    simpa only [sub_self] using hf
  have hcomp := HasDerivWithinAt.scomp (h := fun x : ℝ => x - t) t hf' hsub hmap
  simpa only [Function.comp_def, add_sub_cancel, one_smul] using hcomp
