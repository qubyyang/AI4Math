import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Quaternion RealInnerProductSpace Classical
open Conjectures.Bsd.SeedC07 (QGroup Z kappa)
open Conjectures.Bsd.SeedC08 (Profile)
open Conjectures.Bsd.LowerWaveFV1

namespace Conjectures.Bsd.WavefConstruction

variable {G : QGroup}

private lemma fold_cons {M : Type} [AddCommMonoid M] (f : Wave → M)
    (w : Wave) (p : Packet) :
    Packet.fold f (w ::ₘ p) = f w + Packet.fold f p := by
  simp [Packet.fold]

private lemma profile_cons (G : QGroup) (w : Wave) (p : Packet) :
    Packet.profile G (w ::ₘ p) = w.profile G + p.profile G :=
  fold_cons _ _ _

private lemma density_cont (G : QGroup) (w : Wave) :
    Continuous (w.density (G := G)) := by
  unfold Wave.density Wave.harmonic
  exact ((Real.continuous_exp.comp (Z.continuous_t.neg.div_const 2)).mul
    (continuous_const.add (continuous_const.mul
      (continuous_inner.comp ((continuous_subtype_val.comp Z.continuous_g).prodMk
        continuous_const))))).div_const _

private lemma wave_lsc (G : QGroup) (w : Wave) : (w.profile G).Lsc := by
  intro z b hb
  let U : Set (Z G) := Z.t ⁻¹' w.I
  change b < U.indicator w.density z at hb
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz] at hb
    have ho : IsOpen U := isOpen_Ioo.preimage Z.continuous_t
    filter_upwards [ho.mem_nhds hz, (density_cont G w).lowerSemicontinuous z b hb]
      with y hy hyb
    change b < U.indicator w.density y
    rwa [indicator_of_mem hy]
  · rw [indicator_of_notMem hz] at hb
    exact Eventually.of_forall fun y => hb.trans_le ((w.profile G).nonneg y)

private lemma packet_lsc (G : QGroup) (p : Packet) : (p.profile G).Lsc := by
  induction p using Multiset.induction_on with
  | empty => exact (continuous_const (y := (0 : ℝ))).lowerSemicontinuous
  | cons w p ih =>
    rw [profile_cons]
    exact LowerSemicontinuous.add (wave_lsc G w) ih

private lemma phase_cont (p : Packet) (t : ℝ) :
    Continuous (fun g : G => p.profile G ⟨t, g⟩) := by
  induction p using Multiset.induction_on with
  | empty => exact continuous_const
  | cons w p ih =>
    simp only [profile_cons, Profile.add_apply]
    refine Continuous.add ?_ ih
    by_cases ht : t ∈ w.I
    · have he : (fun g : G => w.profile G ⟨t, g⟩) =
          fun g : G => w.density (⟨t, g⟩ : Z G) := by
        funext g
        exact indicator_of_mem (show (⟨t, g⟩ : Z G) ∈ Z.t ⁻¹' w.I from ht) _
      rw [he]
      exact (density_cont G w).comp
        ((Z.equivProd (G := G)).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
    · have he : (fun g : G => w.profile G ⟨t, g⟩) = fun _ => (0 : ℝ) := by
        funext g
        exact indicator_of_notMem (show (⟨t, g⟩ : Z G) ∉ Z.t ⁻¹' w.I from ht) _
      rw [he]
      exact continuous_const

-- The exponential weight cancels the common decay in a wave.
private def signal (P : Profile G) (c : ℝ) (g : G) (t : ℝ) : ℝ :=
  Real.exp (c * t + t / 2) * P ⟨t, g⟩

private def moment (P : Profile G) (c : ℝ) (g : G) : ℝ :=
  ∫ t, signal P c g t

private lemma signal_wave (w : Wave) (c : ℝ) (g : G) :
    signal (w.profile G) c g =
      w.I.indicator (fun t => Real.exp (c * t) * w.harmonic g / w.L) := by
  funext t
  change Real.exp (c * t + t / 2) *
    (Z.t ⁻¹' w.I).indicator w.density (⟨t, g⟩ : Z G) = _
  by_cases ht : t ∈ w.I
  · rw [indicator_of_mem (show (⟨t, g⟩ : Z G) ∈ Z.t ⁻¹' w.I from ht),
      indicator_of_mem ht]
    change Real.exp (c * t + t / 2) * (Real.exp (-t / 2) * w.harmonic g / w.L) = _
    rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add,
      show c * t + t / 2 + -t / 2 = c * t by ring]
  · rw [indicator_of_notMem (show (⟨t, g⟩ : Z G) ∉ Z.t ⁻¹' w.I from ht),
      indicator_of_notMem ht, mul_zero]

private lemma wave_int (w : Wave) (c : ℝ) (g : G) :
    Integrable (signal (w.profile G) c g) := by
  rw [signal_wave]
  have hc : Continuous (fun t : ℝ => Real.exp (c * t) * w.harmonic g / w.L) := by
    fun_prop
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_Icc (a := w.left) (b := w.right))).mono_set
      Ioo_subset_Icc_self |>.integrable_indicator measurableSet_Ioo

private lemma signal_cons (w : Wave) (p : Packet) (c : ℝ) (g : G) :
    signal (Packet.profile G (w ::ₘ p)) c g =
      fun t => signal (w.profile G) c g t + signal (p.profile G) c g t := by
  funext t
  simp only [signal, profile_cons, Profile.add_apply, mul_add]

private lemma packet_int (p : Packet) (c : ℝ) (g : G) :
    Integrable (signal (p.profile G) c g) := by
  induction p using Multiset.induction_on with
  | empty =>
    change Integrable (fun t : ℝ => Real.exp (c * t + t / 2) * 0)
    simp
  | cons w p ih =>
    rw [signal_cons]
    exact (wave_int w c g).add ih

private lemma moment_cons (w : Wave) (p : Packet) (c : ℝ) (g : G) :
    moment (Packet.profile G (w ::ₘ p)) c g =
      moment (w.profile G) c g + moment (p.profile G) c g := by
  unfold moment
  rw [signal_cons, integral_add (wave_int w c g) (packet_int p c g)]

private lemma moment_wave (w : Wave) (c : ℝ) (g : G) :
    moment (w.profile G) c g =
      (∫ t in w.left..w.right, Real.exp (c * t)) * w.harmonic g / w.L := by
  have hl : w.left ≤ w.right := by linarith [w.len]
  unfold moment
  rw [signal_wave, Wave.I, integral_indicator measurableSet_Ioo, integral_div,
    integral_mul_const, intervalIntegral.integral_of_le hl, integral_Ioc_eq_integral_Ioo]

private lemma moment_congr {p r : Packet}
    (he : (p.profile G).toFun =ᵐ[kappa G] (r.profile G).toFun) (c : ℝ) (g : G) :
    moment (p.profile G) c g = moment (r.profile G) c g := by
  have hp : ∀ᵐ z ∂(volume.prod (QGroup.haar G) : Measure (ℝ × G)),
      p.profile G ⟨z.1, z.2⟩ = r.profile G ⟨z.1, z.2⟩ :=
    ae_of_ae_map (Z.equivProd (G := G)).symm.continuous.measurable.aemeasurable
      (p := fun z => p.profile G z = r.profile G z) he
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with t ht
  have hg : (fun x : G => p.profile G ⟨t, x⟩) =ᵐ[QGroup.haar G]
      (fun x : G => r.profile G ⟨t, x⟩) := ht
  exact congrArg (Real.exp (c * t + t / 2) * ·)
    (congrFun (Measure.eq_of_ae_eq hg (phase_cont p t) (phase_cont r t)) g)

private lemma even_moment (hG : G.Full) (p : Packet) (c : ℝ) (f : Wave → ℝ)
    (hf : ∀ w : Wave, (∫ t in w.left..w.right, Real.exp (c * t)) * w.b / w.L = f w) :
    moment (p.profile G) c 1 + moment (p.profile G) c ⟨-1, hG.neg_one_mem⟩ =
      2 * Packet.fold f p := by
  induction p using Multiset.induction_on with
  | empty => simp [moment, signal, Packet.profile, Packet.fold]
  | cons w p ih =>
    rw [moment_cons, moment_cons, fold_cons, moment_wave, moment_wave, ← hf w]
    simp only [Wave.harmonic, inner_neg_left]
    linear_combination ih

private lemma moment_zero (p : Packet) (g : G) :
    moment (p.profile G) 0 g = p.b + 4 * ⟪(g : ℍ), p.q⟫ := by
  induction p using Multiset.induction_on with
  | empty => simp [moment, signal, Packet.profile, Packet.fold, Packet.b, Packet.q]
  | cons w p ih =>
    have hL : w.L ≠ 0 := by unfold Wave.L; linarith [w.len]
    have hw : moment (w.profile G) 0 g = w.harmonic g := by
      rw [moment_wave]
      simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      change w.L * w.harmonic g / w.L = _
      rw [mul_comm, mul_div_cancel_right₀ _ hL]
    rw [moment_cons, hw, ih]
    unfold Packet.b Packet.q
    rw [fold_cons, fold_cons, inner_add_right]
    unfold Wave.harmonic
    ring

private lemma packet_eq (hG : G.Full) {p r : Packet}
    (he : (p.profile G).toFun =ᵐ[kappa G] (r.profile G).toFun) :
    p.mass = r.mass ∧ p.comass = r.comass ∧ p.q = r.q := by
  have even (c : ℝ) (f : Wave → ℝ)
      (hf : ∀ w : Wave, (∫ t in w.left..w.right, Real.exp (c * t)) * w.b / w.L = f w) :
      Packet.fold f p = Packet.fold f r := by
    have hp := even_moment hG p c f hf
    rw [moment_congr he, moment_congr he, even_moment hG r c f hf] at hp
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hp.symm
  refine ⟨even (-(1 / 2)) Wave.mass ?_, even (1 / 2) Wave.comass ?_, ?_⟩
  · intro w
    rw [intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : -(1 / 2 : ℝ) ≠ 0),
      integral_exp, smul_eq_mul, Wave.mass]
    ring_nf
  · intro w
    rw [intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (1 / 2 : ℝ) ≠ 0),
      integral_exp, smul_eq_mul]
    change _ = 2 * (Real.exp (-(-w.right) / 2) - Real.exp (-(-w.left) / 2)) *
      w.b / (-w.left - -w.right)
    rw [neg_neg, neg_neg, show -w.left - -w.right = w.right - w.left by ring, Wave.L]
    ring_nf
  · have hm (g : G) := moment_congr he 0 g
    simp only [moment_zero] at hm
    have hn := hm ⟨-1, hG.neg_one_mem⟩
    rw [show ((⟨-1, hG.neg_one_mem⟩ : G) : ℍ) = -((1 : G) : ℍ) from rfl,
      inner_neg_left, inner_neg_left] at hn
    have hb : p.b = r.b := by linarith [hm 1]
    have hi (g : G) : ⟪(g : ℍ), p.q - r.q⟫ = 0 := by
      rw [inner_sub_right]
      linarith [hm g]
    obtain ⟨n, _, g, hg⟩ := hG.sum (p.q - r.q)
    have hz : ⟪p.q - r.q, p.q - r.q⟫ = 0 := by
      calc
        _ = ⟪∑ i, (g i : ℍ), p.q - r.q⟫ := by rw [hg]
        _ = 0 := by rw [sum_inner]; exact Finset.sum_eq_zero fun i _ => hi (g i)
    rw [real_inner_self_eq_norm_sq] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

private def price (a : ℕ) (w : ℝ) (P : Profile G) : ℝ :=
  sSup {x : ℝ | ∃ p : Packet, (p.profile G).toFun =ᵐ[kappa G] P.toFun ∧
    x = (w - p.mass) * p.comass + a * ‖p.q‖ ^ 2}

private lemma price_packet (hG : G.Full) (a : ℕ) (w : ℝ) (p : Packet) :
    price a w (p.profile G) = (w - p.mass) * p.comass + a * ‖p.q‖ ^ 2 := by
  unfold price
  refine Eq.trans (congrArg sSup ?_) (csSup_singleton _)
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨hm, hc, hq⟩ := packet_eq hG hr
    simp only [mem_singleton_iff, hm, hc, hq]
  · intro hx
    exact ⟨p, EventuallyEq.rfl, hx⟩

private lemma price_congr (a : ℕ) (w : ℝ) {P Q : Profile G} (hle : P ≤ Q)
    (hm : P.mass = Q.mass) : price a w P = price a w Q := by
  have he : P.toFun =ᵐ[kappa G] Q.toFun :=
    (integral_eq_iff_of_ae_le P.integrable Q.integrable
      (Eventually.of_forall fun z => hle z)).mp hm
  unfold price
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, hp.trans he, hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, hp.trans he.symm, hx⟩

private def layer (a : ℕ) (w : ℝ) (P Q : Profile G) : Measure ℝ :=
  ENNReal.ofReal (Q.mass - P.mass) •
    Measure.dirac ((price a w Q - price a w P) / (Q.mass - P.mass))

private lemma layer_spec (a : ℕ) (w : ℝ) {P Q : Profile G} (hle : P ≤ Q) :
    IsFiniteMeasure (layer a w P Q) ∧
    (layer a w P Q).real univ = Q.mass - P.mass ∧
    Integrable id (layer a w P Q) ∧
    (∫ x, x ∂layer a w P Q) = price a w Q - price a w P := by
  have hd : 0 ≤ Q.mass - P.mass := sub_nonneg.mpr (Profile.mass_mono hle)
  unfold layer
  refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top, ?_, ?_, ?_⟩
  · simp [measureReal_def, ENNReal.toReal_ofReal hd]
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact integrable_dirac (by finiteness)
  · rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hd, smul_eq_mul]
    by_cases hz : Q.mass - P.mass = 0
    · rw [price_congr a w hle (sub_eq_zero.mp hz).symm]
      simp
    · exact mul_div_cancel₀ _ hz

private def vol {ι : Type} [Finite ι] (k : ι → ℝ) : ℝ :=
  letI := Fintype.ofFinite ι
  ∏ i, max (k i) 0

private lemma vol_eq {ι : Type} [ft : Fintype ι] (k : ι → ℝ) :
    vol k = ∏ i, max (k i) 0 := by
  unfold vol
  rw [Subsingleton.elim (Fintype.ofFinite ι) ft]

private lemma vol_nonneg {ι : Type} [Finite ι] (k : ι → ℝ) : 0 ≤ vol k := by
  let _ := Fintype.ofFinite ι
  rw [vol_eq]
  exact Finset.prod_nonneg fun _ _ => le_max_right _ _

private lemma vol_coord {ι : Type} [Finite ι] (k : ι → ℝ) (i : ι) (s : ℝ) :
    vol (k + atOne i s) = vol (verase k i) * max (k i + s) 0 := by
  let _ := Fintype.ofFinite ι
  rw [vol_eq, vol_eq, Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    simp [atOne, j.property, verase]
  · simp [atOne]

private lemma vol_secant {ι : Type} [Finite ι] (k : ι → ℝ) (i : ι)
    {s : ℝ} (hs : 0 ≤ s) :
    vol (k + atOne i s) - vol k ∈ Icc 0 (s * vol (verase k i)) := by
  have hz := vol_coord k i 0
  have he : atOne i (0 : ℝ) = 0 := by funext j; simp [atOne]
  rw [he, add_zero, add_zero] at hz
  rw [vol_coord, hz, ← mul_sub, mul_comm s]
  have h₁ : max (k i) 0 ≤ max (k i + s) 0 :=
    max_le_max (le_add_of_nonneg_right hs) le_rfl
  have h₂ : max (k i + s) 0 ≤ s + max (k i) 0 := by
    apply max_le
    · linarith [le_max_left (k i) 0]
    · exact add_nonneg hs (le_max_right _ _)
  exact ⟨mul_nonneg (vol_nonneg _) (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h₂) (vol_nonneg _)⟩

private lemma vol_convex {ι : Type} [Finite ι] (k : ι → ℝ) (i : ι) :
    ConvexOn ℝ univ (fun s => vol (k + atOne i s)) := by
  simp_rw [vol_coord]
  have hu : Convex ℝ (univ : Set ℝ) := convex_univ
  have ha : ConvexOn ℝ (univ : Set ℝ) (fun s => k i + s) :=
    (convexOn_const (k i) hu).add (convexOn_id hu)
  exact ConvexOn.smul (vol_nonneg (verase k i))
    (ha.sup (convexOn_const (0 : ℝ) hu))

private def sky (G : QGroup) (a : ℕ) : Sky G a where
  vol _ k := vol k
  regular := Profile.Lsc
  price := price a
  layer := layer a
  C := 0

private lemma basic (hG : G.Full) {a : ℕ} (ha : 0 < a) : (sky G a).Basic where
  full' := hG
  pos' := ha
  C_nonneg' := le_rfl
  nonneg _ k := vol_nonneg k
  bound _ k := (vol_eq k).le
  zero k := vol_eq k
  secant _ k i _ hs := vol_secant k i hs
  convex _ k i := vol_convex k i
  reindex := by
    intro ι κ _ _ E _ f k
    let _ := Fintype.ofFinite ι
    let _ := Fintype.ofFinite κ
    change vol (k ∘ f) = vol k
    rw [vol_eq, vol_eq]
    exact Fintype.prod_equiv f _ _ fun _ => rfl
  block := by
    intro ι κ _ _ E F _ _ k l
    let _ := Fintype.ofFinite ι
    let _ := Fintype.ofFinite κ
    change vol (Sum.elim k l) = vol k * vol l
    rw [vol_eq, vol_eq, vol_eq]
    exact Fintype.prod_sum_type (fun i => max (Sum.elim k l i) 0)
  raw_le := by
    intro ι _ E F _ _ hle w
    let _ := Fintype.ofFinite ι
    change vol (w - F.cost) ≤ vol (w - E.cost)
    rw [vol_eq, vol_eq]
    refine Finset.prod_le_prod₀ (fun _ _ => le_max_right _ _) ?_
    intro i _
    change max (w i - F.cost i) 0 ≤ max (w i - E.cost i) 0
    refine max_le_max (sub_le_sub_left ?_ (w i)) le_rfl
    unfold ProfileEdges.cost
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun j _ => Profile.mass_mono (hle j i)
  scale := by
    intro ι _ B k r
    change vol (fun i => Real.exp (r i) * k i) = Real.exp (∑ i, r i) * vol k
    rw [vol_eq, vol_eq, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
  energy_est := by
    intro p t _
    change price a (t + p.mass) (p.profile G) - t * p.comass - a * ‖p.q‖ ^ 2 ∈
      Icc 0 (0 * p.δ ^ 2)
    rw [price_packet hG, add_sub_cancel_right, add_sub_cancel_left, sub_self, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  regular_lsc h := h
  regular_profile p := packet_lsc G p
  layer_law := by
    intro P Q _ _ hle w _
    exact layer_spec a w hle

end Conjectures.Bsd.WavefConstruction

open Conjectures.Bsd.WavefConstruction

theorem Conjectures.Bsd.WavefC09WeaverLink : (Conjectures.Bsd.LowerWaveFV1.WeaverService) := by
  constructor
  intro W _ G hG h a ha hb
  let S := sky G a
  let L : WeaverSpec W G := {
    cloth := fun ι => ι → ℝ
    masked := True
    ready := True
    shaded := True
    normal := True
    width := fun c => c
    secLen := fun c E => S.raw E c
  }
  refine ⟨L, S, ?_, True.intro, basic hG ha⟩
  refine ⟨True.intro, True.intro, True.intro, ?_⟩
  intro ι _ c E _
  rfl
