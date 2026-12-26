import Mathlib
import Conjectures.Bsd.ClosureLowerWavebMixLeavesV1

open Filter
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedC03 (Coh RP)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.LowerHorizEndFixV1 (HasOver HorizontalRealization)

private theorem beamZeroPD : hmatPD 0 ∅ := by
  refine ⟨⟨HMat.Graded.zero, ?_, ?_⟩, ?_⟩
  · intro i j h
    exact (h rfl).elim
  · intro i j h
    exact (h rfl).elim
  · intro x hx hn
    apply False.elim
    apply hn
    apply QMat.ext
    intro i j
    rw [QMat.zero_apply]
    exact not_ne_iff.mp fun h => Finset.notMem_empty i (hx h)

private theorem beamOneSection (E : Curve) (D : ℕ) :
    (1 : (Ec.world E).Fn) ∈ (Ec.dLine E D 0).sects := by
  apply AG.Line.one_mem_iff.mpr
  simp [Ec.dLine, Ec.wLine, Curve.width, Curve.widthTerm, Curve.cross,
    gaussRe, gaussIm]

private theorem beamCost (r : RP) (t : ℝ) :
    0 ≤ kCost r 1 * archLoss r (Real.exp t) := by
  cases r with
  | none =>
    simp only [kCost, archLoss, Nat.cast_one, one_mul]
    exact (Real.exp_pos t).le
  | some p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    simp only [kCost, archLoss, mul_one]
    exact inv_nonneg.mpr (norm_nonneg _)

private theorem beamGauge {E : Curve} (gs : GaugeSpec E) (ho : HasOver gs) :
    ∃ z : GaugeSpec E, LitMult.Good z (0 - 0) 1 (-1) := by
  let z : GaugeSpec E := { gs with size := fun {_} _ _ _ {_} _ => 0 }
  refine ⟨z, ?_⟩
  rw [sub_self]
  refine ⟨beamZeroPD.1.allowed, Eventually.of_forall (beamOneSection E),
    ⟨⊥, Eventually.of_forall fun _ => ho.over_one ⊥⟩, ?_⟩
  refine ⟨1, Nat.one_pos, Eventually.of_forall ?_⟩
  intro D r v R x
  exact beamCost r (-1 * (D : ℝ) ^ 2)

private theorem beamIntegral {E : Curve} {W : Coh}
    [Conjectures.Bsd.MegaC14C15.Coh.Coords W]
    (gs : GaugeSpec E) (ho : HasOver gs) (hr : HorizontalRealization W E) :
    W.Integral 1 ((W.place none).line (-1)) (W.η.ob 1).id := by
  obtain ⟨z, hz⟩ := beamGauge gs ho
  have h := hr.integral_act z (A := 0) (B := 0) (m := 1) (c := -1)
    beamZeroPD beamZeroPD hz
  rw [hr.act_one beamZeroPD, hr.horiz_zero,
    Conjectures.Bsd.SeedC03.Coh.Place.shift, mul_one] at h
  exact h

private theorem beamDegree (W : Coh) (g : W.C.Arr) :
    W.charge g.im + W.charge g.ker = W.d g.src := by
  have h := W.charge.map g (U := g.src.full) le_rfl
  rw [inf_eq_right.mpr g.ker_le_full] at h
  exact h

private theorem beamNonneg (W : Coh) (B : W.C.Ob)
    (lift : W.Integral 1 B (W.η.ob 1).id) (d1 : W.d 1 = 0) :
    0 ≤ W.d B := by
  obtain ⟨f, hf, he⟩ := lift.lift
  have dom (X : W.C.Ob) : W.η.Dom X := Map.Total.all (F := W.η) X
  have full (X : W.C.Ob) : W.η.cut X.full = (W.η.ob X).full :=
    Map.PP.full (F := W.η) X (dom X)
  have mapCut (g : W.C.Arr) {U : W.C.Cut} (hu : U ≤ g.src.full) :
      W.η.cut (g.map U) = (W.η.arr g).map (W.η.cut U) :=
    Map.PP.map (F := W.η) g U (dom _) (dom _) hu
  have hb : W.η.cut ⊥ = ⊥ := Map.PP.bot (F := W.η)
  have mono : f.ker = ⊥ := by
    have hle := f.ker_le_full
    rw [hf.src] at hle
    apply (W.bundle_iff 1).mp lift.left hle
    have h : W.η.cut (f.comap ⊥) = (W.η.arr f).comap (W.η.cut ⊥) :=
      Map.PP.comap (F := W.η) f ⊥ (dom _) (dom _) bot_le
    rw [hb, he] at h
    exact h.trans (Ob.ker_id (W.η.ob 1))
  have generic : W.η.cut f.im = W.η.cut f.tgt.full := by
    have ht : W.η.ob f.tgt = W.η.ob 1 :=
      (W.η.tgt_arr f).symm.trans (congrArg Arr.tgt he)
    unfold Arr.im
    rw [mapCut f le_rfl, full f.src, full f.tgt, hf.src, ht, he]
    exact Ob.im_id (W.η.ob 1)
  let p := f.tgt.proj f.im
  have ps : p.src = f.tgt := Ob.src_proj _ _
  have pk : p.ker = f.im := Ob.ker_proj f.im_le_full
  have pe : p.im = p.tgt.full := Ob.epi_proj _ _
  have tor : W.Tor p.tgt := by
    change (W.η.ob p.tgt).rk = 0
    apply Ob.rk_eq_zero.mpr
    rw [← full p.tgt, ← pe]
    have hk : W.η.cut p.src.full = W.η.cut p.ker := by rw [ps, pk, generic]
    change W.η.cut (p.map p.src.full) = ⊥
    rw [mapCut p le_rfl, hk, ← mapCut p p.ker_le_full, Arr.map_ker]
    exact hb
  have nn : 0 ≤ W.charge p.tgt.full := by
    by_cases h : p.tgt.full = ⊥
    · rw [h, W.charge.zero]
    · exact (W.tor_pos tor h).le
  have df := beamDegree W f
  have dp := beamDegree W p
  rw [mono, W.charge.zero, hf.src, d1, add_zero] at df
  rw [pe, pk, ps, df, hf.tgt, add_zero] at dp
  exact nn.trans_eq dp

theorem Conjectures.Bsd.LowerWavebMixCompareBeamV2 : (Conjectures.Bsd.LowerWaveBMixLeavesV1.CompareBeamV2) := by
  intro T _ _ _ W _ _ _ Ps _ a gs ho hr
  exfalso
  have d1 := (W.place none).d_line 0
  rw [(W.place none).zero, mul_zero] at d1
  have nn := beamNonneg W _ (beamIntegral gs ho hr) d1
  rw [(W.place none).d_line, mul_neg_one] at nn
  exact (not_lt_of_ge nn) (neg_neg_of_pos (W.place none).pos)
