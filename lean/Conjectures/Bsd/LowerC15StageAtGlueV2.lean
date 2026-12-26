import Conjectures.Bsd.ClosureLowerHorizEndFixV1
import Conjectures.Bsd.ClosureMegaC15Stage

open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.LowerMixFixV1
open Conjectures.Bsd.LowerHorizEndFixV1

theorem Conjectures.Bsd.LowerC15StageAtGlueV2 : (Conjectures.Bsd.LowerHorizEndFixV1.C15StageAtGlue) := by
  have restore : GlueRestoresAt := by
    intro T W a _ _ gs M _ _ _ _ hℂ
    constructor
    intro b Q P D hQ hP hstep hon hinner hle
    exact RestorationCoreFixed.reaches_of_aux_step gs M hℂ hQ hP hstep hon hinner hle
  constructor
  · intro block T W a _ _ gs M _ _ _ hℂ
    letI : RestorationCoreFixed := block
    exact restore gs M hℂ
  intro _ _ _ _ _ block
  constructor
  intro T _ _ _ W _ _ _ Ps _ a gs hgs hr bm M core _ _ _ cfg
  apply IndependenceAt.independent gs hgs hr bm M cfg.pos
  letI : Mix.Laws M := core.toLaws
  letI : Mix.Action M gs := core.toAction
  letI : RestorationCoreFixed := block
  letI : RestoresAt gs M := restore gs M cfg.scalars
  obtain ⟨p, hp⟩ := Ps.exists_mem
  obtain ⟨D, compareAt⟩ := ComparisonThmAt.comparison Ps gs hgs hr bm M cfg
  obtain ⟨E, propagate⟩ := PropagationThmAt.propagates gs hgs M
  intro R₀
  let C : ℝ := max (max R₀ D) (max E (200 * (a : ℝ)))
  obtain ⟨R, hR, c, hc⟩ := ReturnsThmAt.simultaneous gs hgs hr bm M cfg hp C
    (fun i => AxisCopies.copyAt i 1) (fun _ => rfl)
  have hdR : D ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR.le
  have heR : E ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR.le
  have haC : 200 * (a : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have rp : 0 < R := lt_of_le_of_lt (le_trans (show 0 ≤ 200 * (a : ℝ) by positivity) haC) hR
  refine ⟨R, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR.le, ?_⟩
  intro i
  obtain ⟨size, ret⟩ := hc i
  refine ⟨(c i : ℚ), ?_, ?_⟩
  · rw [Rat.cast_intCast]
    exact le_trans (mul_le_mul_of_nonneg_right haC rp.le) size.le
  · have ht := AxisCopies.separated i (n := 3) (m := 4) (by decide)
    have pr := propagate R heR (W.place_weight (some p)) (W.extended (some p))
      (AxisCopies.five i) ret
    exact SupportThmAt.support Ps gs hgs hr bm M cfg rp ht.apart
      (compareAt R hdR p hp (c i) ht) pr
