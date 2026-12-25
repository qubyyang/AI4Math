import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Filter Set Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1

private theorem waveLsc (G : QGroup) (u : Wave) : (u.profile G).Lsc := by
  have hc : Continuous (u.density (G := G)) := by
    unfold Wave.density Wave.harmonic
    exact ((Real.continuous_exp.comp (Z.continuous_t.neg.div_const 2)).mul
      (continuous_const.add (continuous_const.mul
        (continuous_inner.comp
          ((continuous_subtype_val.comp Z.continuous_g).prodMk continuous_const))))).div_const _
  have ho : IsOpen (Z.t (G := G) ⁻¹' u.I) := isOpen_Ioo.preimage Z.continuous_t
  intro z b hb
  by_cases hz : z ∈ Z.t ⁻¹' u.I
  · change b < (Z.t ⁻¹' u.I).indicator u.density z at hb
    rw [indicator_of_mem hz] at hb
    filter_upwards [ho.mem_nhds hz, hc.continuousAt.eventually (Ioi_mem_nhds hb)] with x hx h
    change b < (Z.t ⁻¹' u.I).indicator u.density x
    rw [indicator_of_mem hx]
    exact h
  · change b < (Z.t ⁻¹' u.I).indicator u.density z at hb
    rw [indicator_of_notMem hz] at hb
    exact Eventually.of_forall fun x => hb.trans_le ((u.profile G).nonneg x)

private theorem packetLsc (G : QGroup) (p : Packet) : (p.profile G).Lsc := by
  induction p using Multiset.induction_on with
  | empty =>
    change LowerSemicontinuous (fun _ : Z G => (0 : ℝ))
    exact lowerSemicontinuous_const
  | cons u p ih =>
    unfold Packet.profile Packet.fold
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact LowerSemicontinuous.add (waveLsc G u) ih

private theorem constMulLsc {G : QGroup} {P : Profile G} (hp : P.Lsc)
    {r : ℝ} (hr : 0 < r) : LowerSemicontinuous (fun z => r * P z) := by
  intro z b hb
  have h : b / r < P z := (div_lt_iff₀ hr).mpr (by rwa [mul_comm])
  filter_upwards [hp z (b / r) h] with x hx
  exact (div_lt_iff₀ hr).mp hx |>.trans_eq (mul_comm _ _)

private theorem bumpComass {G : QGroup} {P : Profile G} (hp : P.Lsc)
    (h1 : 0 < P 1) : 0 < P.comass := by
  haveI : (kappa G).IsOpenPosMeasure := by
    unfold kappa
    exact (Z.equivProd (G := G)).symm.continuous.isOpenPosMeasure_map
      (Z.equivProd (G := G)).symm.surjective
  apply (integral_pos_iff_support_of_nonneg
    (fun z => mul_nonneg (Z.R_pos z).le (P.nonneg z)) P.integrable_R).mpr
  apply Measure.measure_pos_of_mem_nhds (kappa G) (x := (1 : Z G))
  filter_upwards [hp 1 0 h1] with z hz
  exact (mul_pos z.R_pos hz).ne'

private theorem energyInput : EnergyStatement := by
  intro tr a G B R h c _ _ _ hc hs
  obtain ⟨P, hp, _, h1, A, ha, hfin⟩ := hc.bump (U := univ) univ_mem
  have hm := bumpComass hp h1
  obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hfin)
  have hu : ∀ᶠ w : ℝ in atTop, h w P - ↑(w * P.comass : ℝ) < (M : EReal) :=
    (hc.limit hp ha).eventually (Iio_mem_nhds hM)
  obtain ⟨w, hw, hwP, hwQ, hwM⟩ := (hu.and ((eventually_gt_atTop P.mass).and
    ((eventually_gt_atTop (2 * (P + P).mass)).and
      (eventually_gt_atTop (M / P.comass))))).exists
  have hupper : h w P < ↑(M + w * P.comass : ℝ) := by
    rw [EReal.coe_add]
    exact (EReal.sub_lt_iff (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp hw
  have ht := (hupper.trans (EReal.coe_lt_top _)).ne
  have hb := ((EReal.bot_lt_coe _).trans_le (hs.lower hp hwP)).ne'
  have hreal := EReal.coe_toReal ht hb
  rw [← hreal, EReal.coe_lt_coe_iff] at hupper
  let y : Z G := ⟨-(Real.log 2 + Real.log 2), 1⟩
  have hy : y.R = 1 / 4 := by
    change Real.exp (-(Real.log 2 + Real.log 2)) = 1 / 4
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hd : P.weight (fun _ => Real.exp (-y.t / 2)) continuous_const
      (fun _ => (Real.exp_pos _).le) = P + P := by
    apply Profile.ext
    intro z
    change Real.exp (-y.t / 2) * P z = P z + P z
    have he : -y.t / 2 = Real.log 2 := by dsimp [y]; ring
    rw [he, Real.exp_log (by norm_num : (0 : ℝ) < 2), two_mul]
  have hrt := hs.rt hp hwP y
  rw [hd, hy, ← hreal, ← EReal.coe_mul] at hrt
  have hw' : (P + P).mass < w := by linarith [(P + P).mass_nonneg]
  have hpp : (P + P).Lsc := LowerSemicontinuous.add hp hp
  have hl := hs.lower hpp hw'
  rw [hrt, EReal.coe_le_coe_iff] at hl
  have hmono : P.comass ≤ (P + P).comass :=
    Profile.comass_mono (show P ≤ P + P from fun z => le_add_of_nonneg_right (P.nonneg z))
  have hbound := (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hw'.le)).trans hl
  exfalso
  linarith only [hbound, hupper, (div_lt_iff₀ hm).mp hwM, mul_lt_mul_of_pos_right hwQ hm]

theorem Conjectures.Bsd.WavefC09EnergyTransfer : (Conjectures.Bsd.LowerWaveFV1.C09EnergyTransferTheory) := by
  refine ⟨?_, energyInput⟩
  intro G h k a heq hbound hk
  have hh : ScalingLaw h := by
    constructor
    · intro P hp w hw
      rw [heq w hp]
      exact hk.lower hp hw
    · intro P hp w hw y
      have hl : (P.weight (fun _ => Real.exp (-y.t / 2)) continuous_const
          (fun _ => (Real.exp_pos _).le)).Lsc := constMulLsc hp (Real.exp_pos _)
      rw [heq w hl, heq w hp]
      exact hk.rt hp hw y
    · intro P hp w hw r hr
      have hl : (P.scale r).Lsc := constMulLsc hp (lt_max_of_lt_right hr)
      rw [heq (r * w) hl, heq w hp]
      exact hk.scale hp hw hr
  obtain ⟨C, hC, hpacket⟩ := hbound hh
  refine ⟨C, hC, ?_⟩
  intro p t ht
  have hres := hpacket p ht
  rw [heq (t + p.mass) (packetLsc G p)] at hres
  exact hres
