import Mathlib.Basic.Real.Basic
import Conjectures.LonelyRunner.LargePrimeCommonShiftMeasure.Part4
import Conjectures.LonelyRunner.SameSlopeEnlargedArcMeasure

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace LargePrimeCommonShift

private abbrev threshold : ℕ := 2609286180043468971676

private def timeGood {n : ℕ} (v : Fin n → ℕ) : Set ℝ :=
  {t | t ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, 1 / 20 < runnerDistance ((v i : ℝ) * t)}

private theorem distance_add_int (x : ℝ) (q : ℤ) :
    runnerDistance (x + q) = runnerDistance x := by
  simp only [runnerDistance, Int.fract_add_intCast]

private theorem distance_neg (x : ℝ) : runnerDistance (-x) = runnerDistance x := by
  by_cases h : Int.fract x = 0
  · have hx : x = (⌊x⌋ : ℝ) := by change x - (⌊x⌋ : ℝ) = 0 at h; linarith
    nth_rw 1 [hx]
    rw [← Int.cast_neg, runnerDistance, Int.fract_intCast, runnerDistance, h]
  · rw [runnerDistance, runnerDistance, Int.fract_neg h,
      show 1 - (1 - Int.fract x) = Int.fract x by ring, min_comm]

private theorem distance_continuous : Continuous runnerDistance := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  change |SameSlopeAux.rho x - SameSlopeAux.rho y| ≤ |x - y|
  have h := SameSlopeAux.rho_le_add_abs_sub y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [SameSlopeAux.rho_le_add_abs_sub x y]⟩

private theorem good_measurable {n : ℕ} (v : Fin n → ℕ) :
    MeasurableSet (timeGood v) := by
  have he : timeGood v = Ioo (0 : ℝ) 1 ∩ ⋂ i, {t : ℝ |
    1 / 20 < runnerDistance ((v i : ℝ) * t)} := by ext; simp [timeGood]
  rw [he]
  exact measurableSet_Ioo.inter (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const
      (distance_continuous.comp (continuous_const.mul continuous_id)).measurable)

private theorem bounded_finite {A : Set ℝ} (h : A ⊆ Ioo (0 : ℝ) 1) :
    volume A ≠ ⊤ :=
  measure_ne_top_of_subset h (by simp [Real.volume_Ioo])

private theorem phase_for_grid {p v : ℕ} [NeZero p] (τ : ℝ) (l : ZMod p) :
    runnerDistance ((v : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) =
      runnerDistance ((v : ℝ) * τ / (p : ℝ) +
        ((l * (v : ZMod p)).val : ℝ) / (p : ℝ)) := by
  simpa only [Int.cast_one, one_mul, mul_comm l] using
    shiftedIntegerPhase (v := v) 1 (v : ZMod p) l τ (by simp)

private theorem phase_divisible {p v : ℕ} [NeZero p] (τ : ℝ) (l : ZMod p) (h : p ∣ v) :
    runnerDistance ((v : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) =
      runnerDistance (((v / p : ℕ) : ℝ) * τ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hcast : (v : ℝ) = (p : ℝ) * ((v / p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' h).symm
  rw [phase_for_grid, (ZMod.natCast_eq_zero_iff v p).2 h, mul_zero, ZMod.val_zero,
    Nat.cast_zero, zero_div, add_zero, hcast]
  congr 1
  field_simp

private theorem transfer_count {p n m : ℕ} [NeZero p] (v : Fin n → ℕ)
    (w : Fin m → ℕ) (C : Set ℝ) (hC : MeasurableSet C) (hbox : C ⊆ Ioo 0 1)
    (q : ℝ) (hq : 0 ≤ q)
    (hcount : ∀ τ ∈ C, q ≤ ((Finset.univ.filter (fun l : ZMod p =>
      ∀ i, (1 : ℝ) / 20 < runnerDistance ((w i : ℝ) *
        ((τ + (l.val : ℝ)) / (p : ℝ))))).card : ℝ) / (p : ℝ))
    (hrest : ∀ (τ : ℝ) (_ : τ ∈ C) (l : ZMod p),
      (∀ i, (1 : ℝ) / 20 < runnerDistance ((w i : ℝ) *
        ((τ + (l.val : ℝ)) / (p : ℝ)))) →
      ∀ i, (1 : ℝ) / 20 < runnerDistance ((v i : ℝ) *
        ((τ + (l.val : ℝ)) / (p : ℝ)))) :
    q * volume.real C ≤ volume.real (timeGood v) := by
  classical
  let S (l : ZMod p) : Set ℝ := C ∩ ⋂ i, {τ : ℝ |
    1 / 20 < runnerDistance ((w i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))}
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hS (l : ZMod p) : MeasurableSet (S l) :=
    hC.inter (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (distance_continuous.comp (continuous_const.mul
        ((continuous_id.add continuous_const).div_const _))).measurable)
  have h := gridMeasureTransfer S C (timeGood v) hS (fun _ x hx => hbox hx.1) hC
    (ENNReal.ofReal ((p : ℝ) * q)) ?_ ?_
  · have hr := ENNReal.toReal_mono (bounded_finite (A := timeGood v) (fun _ ht => ht.1)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (mul_nonneg hp.le hq)] at hr
    simpa only [Measure.real, ← mul_assoc, inv_mul_cancel_left₀ hp.ne'] using hr
  · intro τ hτ
    have he : (univ.filter (fun l : ZMod p => τ ∈ S l)) =
        univ.filter (fun l : ZMod p => ∀ i, 1 / 20 < runnerDistance
          ((w i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))) := by
      ext l
      simp [S, hτ]
    have hc : ((univ.filter (fun l : ZMod p => τ ∈ S l)).card : ℝ≥0∞) =
        ((univ.filter (fun l : ZMod p => ∀ i, 1 / 20 < runnerDistance
          ((w i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))))).card : ℝ≥0∞) :=
      congrArg (fun f : Finset (ZMod p) => (f.card : ℝ≥0∞)) he
    convert_to ENNReal.ofReal ((p : ℝ) * q) ≤
      ((univ.filter (fun l : ZMod p => τ ∈ S l)).card : ℝ≥0∞)
    · congr 2
      ext
      simp only [mem_filter]
    rw [hc, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [mul_comm (p : ℝ) q] using (le_div_iff₀ hp).mp (hcount τ hτ))
  · intro l t ht
    have htEq : (((p : ℝ) * t - (l.val : ℝ)) + (l.val : ℝ)) / (p : ℝ) = t := by
      field_simp
      ring
    have hs := hbox ht.1
    have hl : (l.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast ZMod.val_lt l
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply (mul_pos_iff_of_pos_left hp).1
      linarith only [hs.1, Nat.cast_nonneg (α := ℝ) l.val]
    · have ht' : t < (p : ℝ) / (p : ℝ) := (lt_div_iff₀ hp).2 (by linarith only [hs.2, hl])
      simpa only [div_self hp.ne'] using ht'
    · simpa only [htEq] using hrest _ ht.1 l (fun i => Set.mem_iInter.mp ht.2 i)


private def hasCenter {n : ℕ} (a : Fin n → ℤ) (c : Fin n → ℕ) (h τ : ℝ) : Prop :=
  ∃ y : ℝ, ∀ i, 1 / 20 + (c i : ℝ) * h / 2 <
    runnerDistance ((a i : ℝ) * τ + (c i : ℝ) * y)

private def noCenter {n : ℕ} (a : Fin n → ℤ) (c : Fin n → ℕ) (h : ℝ) : Set ℝ :=
  {τ | τ ∈ Ioo (0 : ℝ) 1 ∧ ¬ hasCenter a c h τ}

private theorem noCenter_measurable {n : ℕ} (a : Fin n → ℤ) (c : Fin n → ℕ) (h : ℝ) :
    MeasurableSet (noCenter a c h) := by
  have he : {τ | hasCenter a c h τ} = ⋃ y : ℝ, ⋂ i, {τ : ℝ |
      1 / 20 + (c i : ℝ) * h / 2 <
        runnerDistance ((a i : ℝ) * τ + (c i : ℝ) * y)} := by
    ext; simp [hasCenter]
  have ho : IsOpen {τ | hasCenter a c h τ} := by
    rw [he]
    exact isOpen_iUnion fun y => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (distance_continuous.comp
        ((continuous_const.mul continuous_id).add continuous_const))
  exact measurableSet_Ioo.inter ho.measurableSet.compl

private theorem center_measure {n : ℕ} (hn : 0 < n) (hn11 : n ≤ 11)
    (a : Fin n → ℤ) (c : Fin n → ℕ) (hc : ∀ i, 0 < c i) :
    volume.real (noCenter a c
      (if n = 11 then 1 / (40 * ((∑ i, c i : ℕ) : ℝ))
        else 1 / (20 * ((∑ i, c i : ℕ) : ℝ)))) ≤
      (if n = 11 then 1 / 4 else if n = 10 then 1 / 10 else 0) := by
  have h := (Conjectures.LonelyRunner.SameSlopeEnlargedArcMeasure.2.2 n hn hn11 a c hc).1
  simpa only [noCenter, hasCenter, not_exists, not_forall, not_lt, runnerDistance] using h

private theorem center_safe {n : ℕ} {a : Fin n → ℤ} {c : Fin n → ℕ} {τ y h x : ℝ}
    (hy : ∀ i, 1 / 20 + (c i : ℝ) * h / 2 <
      runnerDistance ((a i : ℝ) * τ + (c i : ℝ) * y))
    (hx : x ∈ Icc (y - h / 2) (y + h / 2)) (i : Fin n) :
    1 / 20 < runnerDistance ((a i : ℝ) * τ + (c i : ℝ) * x) := by
  have hdist : |x - y| ≤ h / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh := SameSlopeAux.rho_le_add_abs_sub
    ((a i : ℝ) * τ + (c i : ℝ) * y) ((a i : ℝ) * τ + (c i : ℝ) * x)
  rw [show (a i : ℝ) * τ + (c i : ℝ) * y - ((a i : ℝ) * τ + (c i : ℝ) * x) =
    (c i : ℝ) * (y - x) by ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_sub_comm y x] at hh
  change runnerDistance ((a i : ℝ) * τ + (c i : ℝ) * y) ≤
    runnerDistance ((a i : ℝ) * τ + (c i : ℝ) * x) + (c i : ℝ) * |x - y| at hh
  linarith only [hy i, hh, mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (c i))]

private theorem unit_lift {p n : ℕ} [NeZero p] (w : Fin n → ℕ) (d : Fin n → ℤ)
    (U : ZMod p) (hrep : ∀ i, (w i : ZMod p) = (d i : ZMod p) * U) :
    ∃ a : Fin n → ℤ, ∀ i τ l,
      runnerDistance ((w i : ℝ) * ((τ + ((l : ZMod p).val : ℝ)) / (p : ℝ))) =
        runnerDistance ((a i : ℝ) * τ + ((d i).natAbs : ℝ) *
          (((l * U).val : ℝ) / (p : ℝ) + (U.val : ℝ) * τ / (p : ℝ))) := by
  have hdvd (i : Fin n) : (p : ℤ) ∣ (w i : ℤ) - d i * (U.val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, hrep i, sub_self]
  choose b hb using hdvd
  let a (i : Fin n) := if d i < 0 then -b i else b i
  refine ⟨a, fun i τ l => ?_⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hw : (w i : ℝ) - (d i : ℝ) * (U.val : ℝ) = (p : ℝ) * (b i : ℝ) := by
    exact_mod_cast hb i
  rw [shiftedIntegerPhase _ _ _ _ (hrep i)]
  have he : (w i : ℝ) * τ / (p : ℝ) + (d i : ℝ) * ((l * U).val : ℝ) / (p : ℝ) =
      (b i : ℝ) * τ + (d i : ℝ) *
        (((l * U).val : ℝ) / (p : ℝ) + (U.val : ℝ) * τ / (p : ℝ)) := by
    field_simp
    linear_combination hw * τ
  rw [he]
  have habs : ((d i).natAbs : ℝ) = |(d i : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs]
  by_cases h : d i < 0
  · dsimp only [a]
    rw [ite_eq_left h, Int.cast_neg, abs_of_neg (by exact_mod_cast h : (d i : ℝ) < 0)]
    rw [show (-(b i : ℝ) * τ + -(d i : ℝ) *
      (((l * U).val : ℝ) / (p : ℝ) + (U.val : ℝ) * τ / (p : ℝ))) =
      -((b i : ℝ) * τ + (d i : ℝ) *
        (((l * U).val : ℝ) / (p : ℝ) + (U.val : ℝ) * τ / (p : ℝ))) by ring, distance_neg]
  · dsimp only [a]
    rw [ite_eq_right h, abs_of_nonneg (by exact_mod_cast le_of_not_gt h : 0 ≤ (d i : ℝ))]

private theorem window_safe {n : ℕ} {a : Fin n → ℤ} {c : Fin n → ℕ} {τ y h x : ℝ}
    (hy : ∀ i, 1 / 20 + (c i : ℝ) * h / 2 <
      runnerDistance ((a i : ℝ) * τ + (c i : ℝ) * y))
    (hx : Int.fract (x - (y - h / 2)) ≤ h) (i : Fin n) :
    1 / 20 < runnerDistance ((a i : ℝ) * τ + (c i : ℝ) * x) := by
  let k : ℤ := ⌊x - (y - h / 2)⌋
  have hbox : x - (k : ℝ) ∈ Icc (y - h / 2) (y + h / 2) := by
    have h0 := Int.fract_nonneg (x - (y - h / 2))
    rw [Int.fract] at h0 hx
    change 0 ≤ x - (y - h / 2) - (k : ℝ) at h0
    change x - (y - h / 2) - (k : ℝ) ≤ h at hx
    exact ⟨by linarith, by linarith⟩
  have he : (a i : ℝ) * τ + (c i : ℝ) * x =
      ((a i : ℝ) * τ + (c i : ℝ) * (x - (k : ℝ))) + (((c i : ℤ) * k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [he, distance_add_int]
  exact center_safe hy hbox i


private theorem grid_window_lower {p : ℕ} [Fact p.Prime] {U : ZMod p}
    (hU : U ≠ 0) (s h : ℝ) (m : ℕ) (hm : m ≤ p) (hwidth : (m : ℝ) ≤ (p : ℝ) * h) :
    m ≤ (univ.filter (fun l : ZMod p =>
      Int.fract (((l * U).val : ℝ) / (p : ℝ) - s) ≤ h)).card := by
  classical
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let k : ℤ := ⌊(p : ℝ) * s⌋
  let e := Equiv.mulRight₀ U hU
  let f (j : ℕ) : ZMod p := e.symm ((k + 1 + (j : ℤ) : ℤ) : ZMod p)
  have hInj : Set.InjOn f (Finset.range m) := by
    intro a ha b hb hab
    have h := e.symm.injective hab
    have heq : (p : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
      have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h
      convert hh using 1
      ring
    have ha' : a < m := mem_range.mp ha
    have hb' : b < m := mem_range.mp hb
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs heq (by
      rw [Int.natAbs_natCast, ← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, abs_lt]
      constructor <;> omega)
    omega
  rw [← card_range m, ← card_image_of_injOn hInj]
  apply Finset.card_le_card
  rintro l hl
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hl
  have he : f j * U = ((k + 1 + (j : ℤ) : ℤ) : ZMod p) := e.apply_symm_apply _
  have hdvd : (p : ℤ) ∣ (k + 1 + (j : ℤ)) - ((f j * U).val : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    push_cast at he
    exact he
  obtain ⟨z, hz⟩ := hdvd
  have hzR : (k : ℝ) + 1 + (j : ℝ) - ((f j * U).val : ℝ) = (p : ℝ) * (z : ℝ) := by
    exact_mod_cast hz
  have hfr : (((f j * U).val : ℝ) / (p : ℝ) - s) =
      ((k : ℝ) + 1 + (j : ℝ)) / (p : ℝ) - s - (z : ℝ) := by
    field_simp
    linarith only [hzR]
  have hjR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast mem_range.mp hj
  have h0 : 0 ≤ ((k : ℝ) + 1 + (j : ℝ)) / (p : ℝ) - s := by
    have hk := Int.lt_floor_add_one ((p : ℝ) * s)
    dsimp [k]
    rw [sub_nonneg, le_div_iff₀ hp]
    linarith only [hk, Nat.cast_nonneg (α := ℝ) j]
  have hh : ((k : ℝ) + 1 + (j : ℝ)) / (p : ℝ) - s ≤ h := by
    have hk := Int.floor_le ((p : ℝ) * s)
    dsimp [k]
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith only [hk, hjR, hwidth]
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [hfr, Int.fract_sub_intCast]
  refine le_trans ?_ hh
  rw [Int.fract]
  have hf : (0 : ℝ) ≤ (⌊((k : ℝ) + 1 + (j : ℝ)) / (p : ℝ) - s⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr h0
  exact sub_le_self _ hf

private theorem single_unit_count {p : ℕ} [Fact p.Prime] (hpT : threshold ≤ p)
    (w : Fin 11 → ℕ) (d : Fin 11 → ℤ) (U : ZMod p) (hU : U ≠ 0)
    (hd : ∀ i, d i ≠ 0) (hrep : ∀ i, (w i : ZMod p) = (d i : ZMod p) * U)
    (hK : 40 * (∑ i, (d i).natAbs) ≤ threshold) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo 0 1 ∧ volume.real E ≤ 1 / 4 ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1 \ E,
        1 / (2 * (threshold : ℝ)) ≤
          ((univ.filter (fun l : ZMod p => ∀ i,
            (1 : ℝ) / 20 < runnerDistance ((w i : ℝ) *
              ((τ + (l.val : ℝ)) / (p : ℝ))))).card : ℝ) / (p : ℝ) := by
  classical
  obtain ⟨a, ha⟩ := unit_lift w d U hrep
  let c (i : Fin 11) := (d i).natAbs
  let K : ℕ := ∑ i, c i
  have hc (i) : 0 < c i := Int.natAbs_pos.mpr (hd i)
  have hKR : 0 < (K : ℝ) := by
    exact_mod_cast (hc 0).trans_le (single_le_sum (fun i _ => Nat.zero_le (c i)) (mem_univ 0))
  let h : ℝ := 1 / (40 * (K : ℝ))
  let E := noCenter a c h
  have hE : volume.real E ≤ 1 / 4 := by
    simpa only [E, h, K, ite_true] using center_measure (by decide : 0 < 11) le_rfl a c hc
  refine ⟨E, noCenter_measurable a c h, fun _ ht => ht.1, hE, ?_⟩
  rintro τ ⟨hτ, hEτ⟩
  have hy : hasCenter a c h τ := by
    by_contra hy
    exact hEτ ⟨hτ, hy⟩
  obtain ⟨y, hy⟩ := hy
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hT : 0 < (threshold : ℝ) := by norm_num [threshold]
  -- A window of length at least 1 / threshold contains this many grid points.
  let m : ℕ := p / threshold
  have hm0 : 0 < m := Nat.div_pos hpT (by decide)
  have hm : m ≤ p := Nat.div_le_self _ _
  have hmul : m * threshold ≤ p := Nat.div_mul_le_self _ _
  have hnext : p < (m + 1) * threshold := (Nat.div_lt_iff_lt_mul (by decide : 0 < threshold)).mp (Nat.lt_succ_self m)
  have hmR : (m : ℝ) * (threshold : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmul
  have hnR : (p : ℝ) < ((m : ℝ) + 1) * (threshold : ℝ) := by exact_mod_cast hnext
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hK' : 40 * (K : ℝ) ≤ (threshold : ℝ) := by exact_mod_cast hK
  have hwidth : (m : ℝ) ≤ (p : ℝ) * h := by
    dsimp only [h]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hK' (Nat.cast_nonneg _)).trans hmR
  let s : ℝ := y - h / 2 - (U.val : ℝ) * τ / (p : ℝ)
  have hcards := grid_window_lower hU s h m hm hwidth
  have hsub : (univ.filter (fun l : ZMod p =>
      Int.fract (((l * U).val : ℝ) / (p : ℝ) - s) ≤ h)) ⊆
      univ.filter (fun l : ZMod p => ∀ i, (1 : ℝ) / 20 < runnerDistance
        ((w i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))) := by
    intro l hl
    have hw := (mem_filter.mp hl).2
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    rw [ha]
    apply window_safe hy _ i
    convert hw using 2
    dsimp [s]
    ring
  have hcount := hcards.trans (Finset.card_le_card hsub)
  have hcountR : (m : ℝ) ≤ ((univ.filter (fun l : ZMod p => ∀ i,
      (1 : ℝ) / 20 < runnerDistance ((w i : ℝ) *
        ((τ + (l.val : ℝ)) / (p : ℝ))))).card : ℝ) := by exact_mod_cast hcount
  refine (div_le_div_iff₀ (by positivity) hp).2 ?_
  have h1 : ((m : ℝ) + 1) * (threshold : ℝ) ≤ (m : ℝ) * (2 * (threshold : ℝ)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hm1 hT.le]
  simpa only [one_mul] using hnR.le.trans
    (h1.trans (mul_le_mul_of_nonneg_right hcountR (by positivity)))


private theorem group_window {p n : ℕ} [NeZero p] (hn : 0 < n) (hn10 : n ≤ 10)
    (w : Fin n → ℕ) (d : Fin n → ℤ) (U : ZMod p) (hd : ∀ i, d i ≠ 0)
    (hrep : ∀ i, (w i : ZMod p) = (d i : ZMod p) * U) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo 0 1 ∧
      volume.real E ≤ (if n = 10 then 1 / 10 else 0) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1 \ E, ∃ s : ℝ, ∀ l : ZMod p,
        Int.fract (((l * U).val : ℝ) / (p : ℝ) - s) ≤
          1 / (20 * ((∑ i, (d i).natAbs : ℕ) : ℝ)) →
        ∀ i, (1 : ℝ) / 20 < runnerDistance
          ((w i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) := by
  obtain ⟨a, ha⟩ := unit_lift w d U hrep
  let c (i : Fin n) := (d i).natAbs
  let h : ℝ := 1 / (20 * ((∑ i, c i : ℕ) : ℝ))
  let E := noCenter a c h
  have hc (i) : 0 < c i := Int.natAbs_pos.mpr (hd i)
  have hn11 : n ≠ 11 := by omega
  have hE : volume.real E ≤ (if n = 10 then 1 / 10 else 0) := by
    simpa only [E, h, ite_eq_right hn11] using center_measure hn (by omega) a c hc
  refine ⟨E, noCenter_measurable a c h, fun _ ht => ht.1, hE, ?_⟩
  rintro τ ⟨hτ, hEτ⟩
  have hy : hasCenter a c h τ := by
    by_contra hy
    exact hEτ ⟨hτ, hy⟩
  obtain ⟨y, hy⟩ := hy
  refine ⟨y - h / 2 - (U.val : ℝ) * τ / (p : ℝ), fun l hl i => ?_⟩
  rw [ha]
  apply window_safe hy _ i
  convert hl using 2
  ring

private theorem group_sum {n : ℕ} (J : Finset (Fin 11)) (e : J ≃ Fin n) (d : Fin 11 → ℤ) :
    (∑ i : Fin n, (d (e.symm i)).natAbs) = ∑ i ∈ J, (d i).natAbs := by
  calc
    _ = ∑ i : J, (d i).natAbs := Equiv.sum_comp e.symm (fun i : J => (d i).natAbs)
    _ = _ := Finset.sum_attach J (fun i => (d i).natAbs)

private theorem group_count_pos (J : Finset (Fin 11)) (hJ : J.Nonempty)
    (d : Fin 11 → ℤ) (hd : ∀ i, d i ≠ 0) : 0 < ∑ i ∈ J, (d i).natAbs := by
  obtain ⟨i, hi⟩ := hJ
  exact (Int.natAbs_pos.mpr (hd i)).trans_le (single_le_sum (f := fun i => (d i).natAbs) (fun _ _ => Nat.zero_le _) hi)

private theorem paired_unit_count {p : ℕ} [Fact p.Prime] (hpT : threshold ≤ p)
    (w : Fin 11 → ℕ) (d : Fin 11 → ℤ) (J : Finset (Fin 11))
    (U₁ U₂ : ZMod p) (hJ : J.Nonempty) (hJ' : ∃ i, i ∉ J) (hU₁ : U₁ ≠ 0) (hU₂ : U₂ ≠ 0)
    (hd : ∀ i, d i ≠ 0)
    (hrep : ∀ i, (w i : ZMod p) = (d i : ZMod p) * (if i ∈ J then U₁ else U₂))
    (hK : ((∑ i ∈ J, (d i).natAbs) *
        (∑ i ∈ univ.filter (fun i => i ∉ J), (d i).natAbs)) ^ 2 ≤
        30 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo 0 1 ∧
      volume.real E ≤ 1 / 4 ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1 \ E,
        1 / (2 * (threshold : ℝ)) ≤
          ((univ.filter (fun l : ZMod p => ∀ i,
            (1 : ℝ) / 20 < runnerDistance ((w i : ℝ) *
              ((τ + (l.val : ℝ)) / (p : ℝ))))).card : ℝ) / (p : ℝ) := by
  classical
  let J' := univ.filter (fun i => i ∉ J)
  have hJC (i : Fin 11) : i ∈ J' ↔ i ∉ J := by simp [J']
  have hJ'ne : J'.Nonempty := by
    obtain ⟨i, hi⟩ := hJ'
    exact ⟨i, (hJC i).2 hi⟩
  let K₁ : ℕ := ∑ i ∈ J, (d i).natAbs
  let K₂ : ℕ := ∑ i ∈ J', (d i).natAbs
  have h₁ : 0 < K₁ := group_count_pos J hJ d hd
  have h₂ : 0 < K₂ := group_count_pos J' hJ'ne d hd
  obtain ⟨hpMax, hprod⟩ := pairedUnitThreshold K₁ K₂ h₁ h₂ hK
  have hpMax' : 60 * max K₁ K₂ < p := hpMax.trans_le hpT
  by_cases hshort : ∀ a b : ℤ, a.natAbs < 60 * K₁ → b.natAbs < 60 * K₂ →
      (a : ZMod p) * U₁ + (b : ZMod p) * U₂ = 0 → a = 0 ∧ b = 0
  swap
  · obtain ⟨U, a, b, hU, ha, hb, haU, hbU, hsum⟩ :=
      mergeUnits hU₁ hU₂ hpMax' hshort
    let d' (i : Fin 11) := d i * if i ∈ J then a else b
    have hd' (i) : d' i ≠ 0 := by
      have hne : (if i ∈ J then a else b) ≠ 0 := by split_ifs <;> assumption
      exact mul_ne_zero (hd i) hne
    have hr' (i) : (w i : ZMod p) = (d' i : ZMod p) * U := by
      rw [hrep i]
      dsimp only [d']
      rw [Int.cast_mul, mul_assoc]
      split_ifs <;> simp only [haU, hbU]
    have hpart (i : Fin 11) : (d' i).natAbs =
        (if i ∈ J then (d i).natAbs * a.natAbs else (d i).natAbs * b.natAbs) := by
      dsimp only [d']
      rw [Int.natAbs_mul]
      split_ifs <;> rfl
    have hsum' : (∑ i, (d' i).natAbs) = a.natAbs * K₁ + b.natAbs * K₂ := by
      simp_rw [hpart]
      rw [Finset.sum_ite]
      have hfilter : (univ : Finset (Fin 11)).filter (· ∈ J) = J := by ext; simp
      rw [hfilter, ← Finset.sum_mul, ← Finset.sum_mul]
      exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
    apply single_unit_count hpT w d' U hU hd' hr'
    rw [hsum']
    exact (Nat.mul_le_mul_left 40 hsum.le).trans hprod
  let n₁ := J.card
  let n₂ := J'.card
  have htotal : n₁ + n₂ = 11 := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 11))) (· ∈ J)
    simpa [n₁, n₂, J'] using h
  have hn₁ : 0 < n₁ := card_pos.mpr hJ
  have hn₂ : 0 < n₂ := card_pos.mpr hJ'ne
  let e₁ : J ≃ Fin n₁ := J.equivFinOfCardEq rfl
  let e₂ : J' ≃ Fin n₂ := J'.equivFinOfCardEq rfl
  obtain ⟨E₁, hm₁, hb₁, hv₁, hw₁⟩ :=
    group_window hn₁ (by omega) (fun i => w (e₁.symm i)) (fun i => d (e₁.symm i)) U₁
      (fun i => hd _) (fun i => by simpa only [ite_eq_left (e₁.symm i).property] using hrep (e₁.symm i))
  obtain ⟨E₂, hm₂, hb₂, hv₂, hw₂⟩ :=
    group_window hn₂ (by omega) (fun i => w (e₂.symm i)) (fun i => d (e₂.symm i)) U₂
      (fun i => hd _) (fun i => by
        simpa only [ite_eq_right ((hJC _).1 (e₂.symm i).property)] using hrep (e₂.symm i))
  refine ⟨E₁ ∪ E₂, hm₁.union hm₂, union_subset hb₁ hb₂, ?_, ?_⟩
  · have hbudget : (if n₁ = 10 then (1 : ℝ) / 10 else 0) +
        (if n₂ = 10 then (1 : ℝ) / 10 else 0) ≤ 1 / 4 := by
      split_ifs <;> norm_num
    exact (measureReal_union_le _ _).trans ((add_le_add hv₁ hv₂).trans hbudget)
  rintro τ ⟨hτ, hE⟩
  obtain ⟨s₁, hs₁⟩ := hw₁ τ ⟨hτ, fun h => hE (Or.inl h)⟩
  obtain ⟨s₂, hs₂⟩ := hw₂ τ ⟨hτ, fun h => hE (Or.inr h)⟩
  rw [group_sum J e₁ d] at hs₁
  rw [group_sum J' e₂ d] at hs₂
  let hits := (univ : Finset (ZMod p)).filter (fun l =>
    Int.fract (((l * U₁).val : ℝ) / (p : ℝ) - s₁) ≤ 1 / (20 * (K₁ : ℝ)) ∧
    Int.fract (((l * U₂).val : ℝ) / (p : ℝ) - s₂) ≤ 1 / (20 * (K₂ : ℝ)))
  have hhit : 1 / (1200 * (K₁ : ℝ) * (K₂ : ℝ)) ≤ (hits.card : ℝ) / (p : ℝ) :=
    windowCount h₁ h₂ U₁ U₂ s₁ s₂ hshort
  have hsub : hits ⊆ univ.filter (fun l : ZMod p => ∀ i,
      (1 : ℝ) / 20 < runnerDistance ((w i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))) := by
    intro l hl
    obtain ⟨h₁l, h₂l⟩ := (mem_filter.mp hl).2
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    by_cases hi : i ∈ J
    · simpa only [Equiv.symm_apply_apply] using hs₁ l h₁l (e₁ ⟨i, hi⟩)
    · simpa only [Equiv.symm_apply_apply] using hs₂ l h₂l (e₂ ⟨i, (hJC i).2 hi⟩)
  have hprodR : 40 * (120 * (K₁ : ℝ) * (K₂ : ℝ)) ≤ (threshold : ℝ) := by exact_mod_cast hprod
  have h₁R : 0 < (K₁ : ℝ) := by exact_mod_cast h₁
  have h₂R : 0 < (K₂ : ℝ) := by exact_mod_cast h₂
  have hT : 0 < (threshold : ℝ) := by norm_num [threshold]
  refine (one_div_le_one_div_of_le (by positivity) ?_).trans
    (hhit.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)))
  · linarith only [hprodR, show 0 ≤ (K₁ : ℝ) * (K₂ : ℝ) by positivity, hT]
  · exact_mod_cast Finset.card_le_card hsub


private theorem common_shift_count {p : ℕ} (hp : p.Prime) (hpT : threshold ≤ p)
    (w : Fin 11 → ℕ) (hw : ∀ i, ¬ p ∣ w i) :
    let : NeZero p := ⟨hp.ne_zero⟩
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo 0 1 ∧
      volume.real E ≤ 1 / 4 ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1 \ E,
        1 / (2 * (threshold : ℝ)) ≤
          ((univ.filter (fun l : ZMod p => ∀ i,
            (1 : ℝ) / 20 < runnerDistance ((w i : ℝ) *
              ((τ + (l.val : ℝ)) / (p : ℝ))))).card : ℝ) / (p : ℝ) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let u (i : Fin 11) : ZMod p := w i
  have hu (i) : u i ≠ 0 := mt (ZMod.natCast_eq_zero_iff (w i) p).mp (hw i)
  rcases Conjectures.LonelyRunner.commonShiftTrichotomy hp hpT u hu with h | ⟨U, d, hU, hd, hK⟩ |
    ⟨J, U₁, U₂, d, hJ, hJ', hU₁, hU₂, hd, hK⟩
  · refine ⟨∅, MeasurableSet.empty, empty_subset _, by norm_num, fun τ _ => ?_⟩
    have hcount := h (fun i => (w i : ℝ) * τ / (p : ℝ))
    have hpR : (threshold : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpT
    have h11 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11)
      (by norm_num [threshold] : 0 < (threshold : ℝ)) hpR
    have hbudget : 1 / (2 * (threshold : ℝ)) ≤ 1 / 4000 - 11 / (p : ℝ) := by
      norm_num [threshold] at h11 ⊢
      linarith only [h11]
    refine hbudget.trans ?_
    let hits := (univ : Finset (ZMod p)).filter (fun l => ∀ i,
      (1 : ℝ) / 20 < runnerDistance ((w i : ℝ) * τ / (p : ℝ) +
        ((l * (w i : ZMod p)).val : ℝ) / (p : ℝ)))
    change 1 / 4000 - 11 / (p : ℝ) ≤ (hits.card : ℝ) / (p : ℝ) at hcount
    have he : hits = univ.filter (fun l : ZMod p => ∀ i,
      (1 : ℝ) / 20 < runnerDistance ((w i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))) := by
      ext l
      simp only [hits, mem_filter, phase_for_grid]
    rw [← he]
    exact hcount
  · exact single_unit_count hpT w d U hU (fun i => (hd i).1) (fun i => (hd i).2)
      (singleUnitThreshold _ hK)
  · exact paired_unit_count hpT w d J U₁ U₂ hJ hJ' hU₁ hU₂
      (fun i => (hd i).1) (fun i => (hd i).2) hK

/-- The trichotomy and modular window counts transfer an eight-runner
safe-time lower bound to the nineteen relative speeds. -/
theorem timeMeasure_of_core
    (hcore : ∀ w : Fin 8 → ℕ, Function.Injective w → (∀ i, 0 < w i) →
      (1 / 4 + 17 / 475 : ℝ) ≤ volume.real (timeGood w))
    (p : ℕ) (hp : p.Prime) (hpT : threshold ≤ p)
    (v : Fin 19 → ℕ) (hv : Function.Injective v) (hv0 : ∀ i, 0 < v i)
    (hdiv : (univ.filter (fun i => p ∣ v i)).card = 8) :
    (17 : ℝ) / (950 * (threshold : ℝ)) ≤ volume.real (timeGood v) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let J := univ.filter (fun i => p ∣ v i)
  let J' := univ.filter (fun i => ¬ p ∣ v i)
  have hJ' : J'.card = 11 := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 19))) (fun i => p ∣ v i)
    simp only [card_univ, Fintype.card_fin, hdiv] at h
    exact Nat.add_left_cancel (show 8 + J'.card = 8 + 11 from h)
  let e : J ≃ Fin 8 := J.equivFinOfCardEq hdiv
  let f : J' ≃ Fin 11 := J'.equivFinOfCardEq hJ'
  let a (i : Fin 8) := v (e.symm i) / p
  let w (i : Fin 11) := v (f.symm i)
  have had (i : Fin 8) : p ∣ v (e.symm i) := (mem_filter.mp (e.symm i).property).2
  have haeq (i : Fin 8) : p * a i = v (e.symm i) := Nat.mul_div_cancel' (had i)
  have ha0 (i : Fin 8) : 0 < a i := by
    by_contra hi
    have hz : a i = 0 := by omega
    have he := haeq i
    rw [hz, mul_zero] at he
    exact (Nat.ne_of_gt (hv0 _)) he.symm
  have hai : Function.Injective a := by
    intro i j hij
    apply e.symm.injective
    apply Subtype.ext
    apply hv
    rw [← haeq i, ← haeq j, hij]
  obtain ⟨E, hEm, hEb, hEv, hEc⟩ :=
    common_shift_count hp hpT w (fun i => (mem_filter.mp (f.symm i).property).2)
  -- Divisible speeds are safe throughout every grid fiber over this set.
  let C := timeGood a \ E
  have hCb : C ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ht.1.1
  have hCm : MeasurableSet C := (good_measurable a).diff hEm
  have hCv : (17 / 475 : ℝ) ≤ volume.real C := by
    have hEq : volume.real C = volume.real (timeGood a) - volume.real (timeGood a ∩ E) := by
      rw [show C = timeGood a \ (timeGood a ∩ E) by ext; simp [C]]
      exact measureReal_sdiff inter_subset_left ((good_measurable a).inter hEm)
        (bounded_finite (fun _ ht => ht.1))
    have hle := measureReal_mono (μ := volume) (inter_subset_right : timeGood a ∩ E ⊆ E)
      (bounded_finite hEb)
    rw [hEq]
    linarith only [hcore a hai ha0, hle, hEv]
  let q : ℝ := 1 / (2 * (threshold : ℝ))
  have hq : 0 ≤ q := by positivity
  have hTransfer := transfer_count v w C hCm hCb q hq
    (fun τ hτ => hEc τ ⟨hCb hτ, hτ.2⟩) ?_
  · calc
      _ = q * (17 / 475) := by dsimp [q]; ring
      _ ≤ q * volume.real C := mul_le_mul_of_nonneg_left hCv hq
      _ ≤ _ := hTransfer
  intro τ hτ l hl i
  by_cases hi : p ∣ v i
  · rw [phase_divisible τ l hi]
    have ha := hτ.1.2 (e ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
    simpa only [a, Equiv.symm_apply_apply] using ha
  · have hw := hl (f ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
    simpa only [w, Equiv.symm_apply_apply] using hw


private theorem core_from_saving
    (hSaving : ∀ T : Finset ℕ, (∀ v ∈ T, 0 < v) → 3 ≤ T.card → T.card ≤ 11 →
      (3 : ℝ) / 190 + ((T.card : ℝ) - 3) * (7 / 500) ≤
        (T.card : ℝ) / 10 - volume.real {t : ℝ | ∃ v ∈ T,
          t ∈ Ioo (0 : ℝ) 1 ∧ runnerDistance ((v : ℝ) * t) ≤ 1 / 20})
    (w : Fin 8 → ℕ) (hw : Function.Injective w) (hw0 : ∀ i, 0 < w i) :
    (1 / 4 + 17 / 475 : ℝ) ≤ volume.real (timeGood w) := by
  classical
  let T := Finset.univ.image w
  have hT : T.card = 8 := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hw, card_univ, Fintype.card_fin]
  have hpos (v : ℕ) (hv : v ∈ T) : 0 < v := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact hw0 i
  have hs := hSaving T hpos (by omega) (by omega)
  let B : Set ℝ := Ioo (0 : ℝ) 1 \ timeGood w
  have hB : B = {t : ℝ | ∃ v ∈ T, t ∈ Ioo (0 : ℝ) 1 ∧
      runnerDistance ((v : ℝ) * t) ≤ 1 / 20} := by
    ext t
    constructor
    · rintro ⟨ht, hb⟩
      have he : ∃ i, runnerDistance ((w i : ℝ) * t) ≤ 1 / 20 := by
        by_contra he
        push Not at he
        exact hb ⟨ht, he⟩
      obtain ⟨i, hi⟩ := he
      exact ⟨w i, mem_image_of_mem w (Finset.mem_univ i), ht, hi⟩
    · rintro ⟨v, hv, ht, hb⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact ⟨ht, fun hx => (not_lt_of_ge hb) (hx.2 i)⟩
  rw [← hB, hT] at hs
  have he : volume.real B = 1 - volume.real (timeGood w) := by
    dsimp only [B]
    have hsub : timeGood w ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ht.1
    rw [measureReal_sdiff hsub (good_measurable w) (bounded_finite Subset.rfl)]
    norm_num [Measure.real, Real.volume_Ioo]
  rw [he] at hs
  norm_num at hs ⊢
  linarith only [hs]


/-- The frozen time-measure clause follows from the forbidden-union
saving for the eight normalized divisible speeds. -/
theorem hMeasure_of_coreSaving
    (hSaving : ∀ T : Finset ℕ, (∀ v ∈ T, 0 < v) → 3 ≤ T.card → T.card ≤ 11 →
      (3 : ℝ) / 190 + ((T.card : ℝ) - 3) * (7 / 500) ≤
        (T.card : ℝ) / 10 - volume.real {t : ℝ | ∃ v ∈ T,
          t ∈ Ioo (0 : ℝ) 1 ∧ runnerDistance ((v : ℝ) * t) ≤ 1 / 20}) :
    ∀ (p : ℕ), p.Prime → 2609286180043468971676 ≤ p →
      ∀ (v : Fin 19 → ℕ), Function.Injective v → (∀ i, 0 < v i) →
      (Finset.univ.filter (fun i => p ∣ v i)).card = 8 →
      (17 : ℝ) / (950 * (2609286180043468971676 : ℝ)) ≤ MeasureTheory.volume.real
        {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i,
          (1 : ℝ) / 20 < min (Int.fract ((v i : ℝ) * t)) (1 - Int.fract ((v i : ℝ) * t))} :=
  timeMeasure_of_core (core_from_saving hSaving)


theorem ofCoreOverlap
    (hCore : ∀ T : Finset ℕ, (∀ v ∈ T, 0 < v) → 3 ≤ T.card → T.card ≤ 11 →
      (3 : ℝ) / 190 + ((T.card : ℝ) - 3) * (7 / 500) ≤
        (T.card : ℝ) / 10 - MeasureTheory.volume.real
          {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧
            min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}) :
  (by
  classical
  exact
    let T : ℕ := 2609286180043468971676
    let Dsq : ℕ := 3 ^ 9 * 39 ^ 16 * 49 ^ 2
    ∀ (p : ℕ) (hprime : p.Prime), T ≤ p →
    letI : NeZero p := ⟨hprime.ne_zero⟩
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let Row := Fin 11 → ℤ
    let short : ℕ → ℕ → Row → Prop := fun H k r =>
      (∀ j, (r j).natAbs ≤ H) ∧ (Finset.univ.filter (fun j => r j ≠ 0)).card ≤ k
    let mix : (Fin 9 → Row) → Prop := fun R =>
      ∀ i, short (if i.val < 8 then 39 else 49) 3 (R i)
    let independent : {n : ℕ} → (Fin n → Row) → Prop := fun R =>
      LinearIndependent (ZMod p) (fun i j => (R i j : ZMod p))
    let zero : Row → (Fin 11 → ZMod p) → Prop := fun r u =>
      (∑ j, (r j : ZMod p) * u j) = 0
    (∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
      (∀ (z : Fin 11 → ℝ),
        let good : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun l : ZMod p =>
          ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
        1 / 4000 - 11 / (p : ℝ) ≤ (good.card : ℝ) / (p : ℝ)) ∨
      (∃ (U : ZMod p) (d : Fin 11 → ℤ), U ≠ 0 ∧
        (∀ i, d i ≠ 0 ∧ u i = (d i : ZMod p) * U) ∧
        (∑ i, (d i).natAbs) ^ 2 ≤ 22 * 378 ^ 2 * Dsq) ∨
      (∃ (J : Finset (Fin 11)) (U₁ U₂ : ZMod p) (d : Fin 11 → ℤ),
        J.Nonempty ∧ (∃ i, i ∉ J) ∧ U₁ ≠ 0 ∧ U₂ ≠ 0 ∧
        (∀ i, d i ≠ 0 ∧ u i = (d i : ZMod p) * (if i ∈ J then U₁ else U₂)) ∧
        ((∑ i ∈ J, (d i).natAbs) *
          (∑ i ∈ Finset.univ.filter (fun i => i ∉ J), (d i).natAbs)) ^ 2 ≤ 30 * Dsq)) ∧
    (∀ (v : Fin 19 → ℕ), Function.Injective v → (∀ i, 0 < v i) →
      (Finset.univ.filter (fun i => p ∣ v i)).card = 8 →
      (17 : ℝ) / (950 * (T : ℝ)) ≤ MeasureTheory.volume.real
        {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, (1 : ℝ) / 20 < ρ ((v i : ℝ) * t)}) ∧
    (∀ (R : Fin 9 → Row) (e : Row) (u : Fin 11 → ZMod p),
      mix R → short 378 2 e → (∀ j, u j ≠ 0) →
      (∀ i, zero (R i) u) → zero e u →
      let A : Fin 10 → Row := Fin.snoc R e
      independent A →
      let d : Row := fun j => (-1 : ℤ)^j.val *
        Matrix.det (fun i k : Fin 10 => A i (j.succAbove k))
      (∀ i, (∑ j, A i j * d j) = 0) ∧
      (∑ j, (d j)^2) = Matrix.det (fun i k : Fin 10 => ∑ j, A i j * A k j) ∧
      (∑ j, ((d j).natAbs)^2) ≤ 2 * 378^2 * Dsq ∧
      (∑ j, (d j).natAbs)^2 ≤ 22 * 378^2 * Dsq ∧
      ∃ U : ZMod p, U ≠ 0 ∧ ∀ j, u j = (d j : ZMod p) * U) ∧
    (∀ (R E : Fin 9 → Row) (J : Finset (Fin 11)) (u : Fin 11 → ZMod p),
      mix R → independent R → independent E → (∀ j, u j ≠ 0) →
      J.Nonempty → (∃ j, j ∉ J) →
      (∀ i, zero (R i) u ∧ zero (E i) u ∧ short 378 2 (E i) ∧
        ((∀ j, j ∉ J → E i j = 0) ∨ (∀ j ∈ J, E i j = 0)) ∧
        ¬ independent (Fin.snoc R (E i))) →
      ∃ (a b : Row) (γ : ℤ)
        (skip : Fin 11 → Fin 11 → (Fin 9 ↪ Fin 11)),
        γ ≠ 0 ∧
        (∀ j, (j ∈ J ↔ a j ≠ 0) ∧ (j ∉ J ↔ b j ≠ 0)) ∧
        (List.ofFn (fun j => (a j).natAbs)).foldl Nat.gcd 0 = 1 ∧
        (List.ofFn (fun j => (b j).natAbs)).foldl Nat.gcd 0 = 1 ∧
        (∀ i, (∑ j, R i j * a j) = 0 ∧ (∑ j, R i j * b j) = 0) ∧
        (∀ i j, i < j →
          StrictMono (skip i j) ∧ (∀ k, skip i j k ≠ i ∧ skip i j k ≠ j) ∧
          (-1 : ℤ)^(i.val+j.val) *
            Matrix.det (fun r k : Fin 9 => R r (skip i j k)) =
            γ * (a i * b j - a j * b i)) ∧
        ((∑ j, (a j).natAbs) * (∑ j, (b j).natAbs))^2 ≤ 30 * Dsq ∧
        ∃ U₁ U₂ : ZMod p, U₁ ≠ 0 ∧ U₂ ≠ 0 ∧
          ∀ j, u j = (a j : ZMod p) * U₁ + (b j : ZMod p) * U₂) ∧
    (∀ (K₁ K₂ : ℕ) (U₁ U₂ : ZMod p) (s₁ s₂ : ℝ),
      0 < K₁ → 0 < K₂ → U₁ ≠ 0 → U₂ ≠ 0 → 60 * max K₁ K₂ < p →
      let noShort : Prop := ∀ a b : ℤ, a.natAbs < 60*K₁ → b.natAbs < 60*K₂ →
        (a : ZMod p)*U₁ + (b : ZMod p)*U₂ = 0 → a = 0 ∧ b = 0
      let hits : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun l : ZMod p =>
        Int.fract (((l*U₁).val : ℝ) / (p : ℝ) - s₁) ≤ 1/(20*(K₁ : ℝ)) ∧
        Int.fract (((l*U₂).val : ℝ) / (p : ℝ) - s₂) ≤ 1/(20*(K₂ : ℝ)))
      (noShort → 1/(1200*(K₁ : ℝ)*(K₂ : ℝ)) ≤ (hits.card : ℝ)/(p : ℝ)) ∧
      (¬ noShort → ∃ (U : ZMod p) (a b : ℤ),
        U ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ U₁ = (a : ZMod p)*U ∧ U₂ = (b : ZMod p)*U ∧
        a.natAbs*K₁ + b.natAbs*K₂ < 120*K₁*K₂))) :=
  ofTimeMeasure (hMeasure_of_coreSaving hCore)

end LargePrimeCommonShift
