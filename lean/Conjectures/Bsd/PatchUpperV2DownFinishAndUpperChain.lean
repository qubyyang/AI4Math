import Mathlib
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2
import Conjectures.Bsd.ClosureBridgeUpperMega
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosureExportRcSqVfMega
import Conjectures.Bsd.ClosureExportHwCoreMega
import Conjectures.Bsd.ClosureExportErUpperMegaA
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

open Conjectures.Bsd.PatchUpperFaithfulV2.TrueAir
open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth

theorem Conjectures.Bsd.PatchUpperV2DownFinishAndUpperChain : (Conjectures.Bsd.PatchUpperFaithfulV2.Stitch.DownFinishAndUpperChainV2) := by
  constructor
  · intro place producer coupons choreography ballet budget deliver activate _ _ archives
    intro e
    obtain ⟨z, rfl, effective, air⟩ := archives e
    obtain ⟨F⟩ := activate z effective air
    let base : DomeV2 z.E := ⟨fun _ => 0, 0, 0, True⟩
    let C : CabV2 z :=
      { F with
        calibrated := ∀ (I : Obj.{0}) [Testable I]
          (X : I.El → (z.main.X hiSlotV2).Flag),
          ∃ o : I.El → VFOutputV2 z, ∀ i, VFReadyV2 z (X i) → VFProducedV2 z (X i) (o i)
        Y := fun _ => F.Y base
        dawn := fun {_} => F.dawn (p := base) }
    have lit : C.Lit := by
      refine ⟨?_, coupons C, producer z⟩
      intro s _ p q
      change AlmostLE 2 ((z.main.X s).nd ((F.Y base).Y s) ((F.Y base).Y s)).val
        (std (Assembly.Param.ρ (z.E.r : ℝ) p q))
      have hρ : 0 ≤ std (Assembly.Param.ρ (z.E.r : ℝ) p q) := by
        exact Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun _ =>
          Real.sqrt_nonneg (Assembly.Param.dsq (z.E.r : ℝ) p q))
      rw [(z.main.X s).nd_self]
      unfold AlmostLE Much Grow
      rw [max_eq_right (sub_nonpos.mpr hρ)]
      rintro ⟨n, hn⟩
      simpa only [abs_one, abs_zero, mul_zero, not_le_of_gt zero_lt_one] using hn
    exact deliver z.E (budget C lit (choreography C) ballet)
  · intro place board hw _ psi _ _ _ _ finish pnt provider producer activate existence
    exact finish (provider producer activate existence) (pnt hw) psi
