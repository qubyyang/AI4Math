import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvMxBaseV1

theorem Conjectures.Bsd.ShaAvMxP281GlueMxTheory : (Conjectures.Bsd.ShaAvMxBaseV1.GlueToMxTheory) := by
  unfold GlueToMxTheory
  intro metric nn nnTheory path ri build transfers
  unfold BlockMxTheory
  intro arch
  constructor
  intro X alg std dim F nf hF
  letI : AddCommGroup X.pts := X.add
  have height_zero : X.height 0 = 0 := by
    have hc := MetricKit.exists_laws X
    letI : Nonempty Slack := hc.nonempty
    have hs : ∀ w, ∃ wt, X.MetricLaws w (X.slack.toFun w) wt :=
      Classical.epsilon_spec hc
    have hw (w : World) : X.weight w 0 = 1 := by
      have laws : X.MetricLaws w (X.slack.toFun w) (X.weight w) :=
        Classical.epsilon_spec (hs w)
      exact laws.zero
    have hz : (fun w => Real.log (X.weight w 0)) = (0 : World → ℝ) := by
      funext w
      exact (congrArg Real.log (hw w)).trans Real.log_one
    rw [AV.height, hz, map_zero, neg_zero]
  obtain ⟨S, hS⟩ := (@transfers arch).2.2.2 X F hF
  refine ⟨S, hS.mono ?_⟩
  intro u hu A hAu hK hAvoid sp
  letI := A.num
  letI := A.gal
  have hx : 0 ≤ A.u.X := Nat.cast_nonneg A.u.r
  have hp : 0 ≤ A.u.P := pow_nonneg (Nat.cast_nonneg A.u.big.r : (0 : ℝ) ≤ _) 100
  have idle : ∀ M : Type, ∃ T : SwitchV A.arena M,
      T.z = fun _ _ => A.arena.zero.zero := by
    intro M
    refine ⟨{
      β := fun _ _ => 0
      β_bound := by
        intro i m
        rw [abs_zero]
        exact Int.natCast_nonneg _
      z := fun _ _ => A.arena.zero.zero
      z_off := fun _ _ _ => rfl
      valid := ?_
      light := ?_ }, rfl⟩
    · change A.Valid (fun _ _ => (0 : X.pts))
      refine ⟨fun _ _ => A.full 0 (smul_zero _), ?_, fun _ _ _ _ _ => Or.inl (fun _ _ => rfl)⟩
      intro i σ
      change X.height 0 ≤ pAllowance A.u i
      rw [height_zero]
      cases i with
      | none => exact pow_nonneg hx 22
      | some _ => exact div_nonneg zero_le_one (pow_nonneg hp 100000000)
    · intro s _
      simpa using (pow_nonneg hp Param.A)
  unfold BuildMatrixKitV at build
  exact @build metric A.u
    { sp with K := A.K, nf := A.num, gal := A.gal, arena := A.arena }
    (hu A hAu hAvoid hK) idle
