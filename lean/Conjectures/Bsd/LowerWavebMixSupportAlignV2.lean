import Mathlib
import Conjectures.Bsd.ClosureLowerWavebMixLeavesV1

open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

private theorem degree_le_of_integral_id {W : Coh} {A B : W.C.Ob}
    (h : W.Integral A B (W.η.ob A).id) : W.d A ≤ W.d B := by
  have full (X : W.C.Ob) : W.η.cut X.full = (W.η.ob X).full :=
    Map.PP.full X (Map.Total.all X)
  have image (u : W.C.Arr) : W.η.cut u.im = (W.η.arr u).im := by
    have e : W.η.cut (u.map u.src.full) = (W.η.arr u).map (W.η.cut u.src.full) :=
      Map.PP.map u _ (Map.Total.all _) (Map.Total.all _) le_rfl
    rw [full, ← W.η.src_arr] at e
    exact e
  have kernel (u : W.C.Arr) : W.η.cut u.ker = (W.η.arr u).ker := by
    have e : W.η.cut (u.comap ⊥) = (W.η.arr u).comap (W.η.cut ⊥) :=
      Map.PP.comap u _ (Map.Total.all _) (Map.Total.all _) bot_le
    rw [show W.η.cut ⊥ = ⊥ from Map.PP.bot (F := W.η)] at e
    exact e
  obtain ⟨u, hu, eu⟩ := h.lift
  have mono : u.Mono := by
    apply (W.bundle_iff A).mp h.left (U := u.ker)
    · rw [← hu.src]
      exact u.ker_le_full
    · rw [kernel, eu, Ob.ker_id]
  let p := Coker.proj u.tgt u.im u.im_le_full
  have ps : p.src = u.tgt := Coker.proj_src _ _ _
  have pe : p.im = p.tgt.full := Coker.proj_epi _ _ _
  have pk : p.ker = u.im := Coker.proj_ker _ _ _
  have generically_zero : (W.η.arr p).ker = (W.η.arr p).src.full := by
    rw [← kernel, pk, image, eu, Ob.im_id, W.η.src_arr, ps, hu.tgt]
    exact congrArg Ob.full h.on.tgt
  have tor : W.Tor p.tgt := by
    change (W.η.ob p.tgt).rk = 0
    apply Ob.rk_eq_zero.mpr
    rw [← full, ← pe, image, Arr.im, ← generically_zero, Arr.map_ker]
  have nonneg : 0 ≤ W.d p.tgt := by
    by_cases hz : p.tgt.full = ⊥
    · unfold Conjectures.Bsd.SeedC03.Coh.d
      rw [hz, W.charge.zero]
    · exact (W.tor_pos tor hz).le
  have seq : ShortExact u p := ⟨⟨ps.symm, pk.symm⟩, mono, pe⟩
  have eq := W.charge.shortExact seq
  rw [hu.src, hu.tgt] at eq
  change W.d B = W.d A + W.d p.tgt at eq
  rw [eq]
  exact le_add_of_nonneg_right nonneg

private theorem empty_pd : hmatPD 0 ∅ := by
  refine ⟨⟨QMat.Graded.zero, ?_, ?_⟩, ?_⟩
  · intro i j h
    exact (h rfl).elim
  · intro i j h
    exact (h rfl).elim
  · intro x hx hne
    apply False.elim
    apply hne
    exact QMat.ext fun i j => hx.eq_zero (Finset.notMem_empty i) j

private theorem unit_section (E : Curve) (D : ℕ) :
    1 ∈ (Ec.dLine E D 0).sects := by
  apply AG.Line.one_mem_iff.mpr
  have term (i j : ℕ) : E.widthTerm kbI color 0 i j = 0 := by
    simp [Curve.widthTerm, Curve.cross, gaussRe, gaussIm]
  simp [Ec.dLine, Ec.wLine, Curve.width, term]

theorem Conjectures.Bsd.LowerWavebMixSupportAlignV2 : (Conjectures.Bsd.LowerWaveBMixLeavesV1.SupportAlignV2) := by
  unfold Conjectures.Bsd.LowerWaveBMixLeavesV1.SupportAlignV2
  intro T _ _ _ W _ _ _ Ps _ a gs hOver hr
  exfalso
  let z : GaugeSpec T.E := { gs with size := fun {_} _ _ _ {_} _ => 0 }
  have good : LitMult.Good z (0 - 0) 1 (-1) := by
    rw [sub_self]
    refine ⟨empty_pd.1.allowed, Filter.Eventually.of_forall (unit_section T.E),
      ⟨⊥, Filter.Eventually.of_forall (fun _ => hOver.over_one ⊥)⟩, 1, Nat.zero_lt_one, ?_⟩
    apply Filter.Eventually.of_forall
    intro D r v S x
    cases r
    · simp only [z, kCost, archLoss, Nat.cast_one, one_mul]
      exact (Real.exp_pos _).le
    · simp [z, kCost, archLoss]
  have hi := hr.integral_act z empty_pd empty_pd good
  rw [hr.act_one empty_pd, hr.horiz_zero, Conjectures.Bsd.SeedC03.Coh.Place.shift,
    mul_one] at hi
  have hd := degree_le_of_integral_id hi
  have hunit : W.d 1 = 0 := by
    rw [← (W.place none).zero, (W.place none).d_line, mul_zero]
  rw [hunit, (W.place none).d_line, W.place_weight] at hd
  norm_num at hd
