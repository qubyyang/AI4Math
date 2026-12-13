import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Set MeasureTheory
open scoped BigOperators

noncomputable section

open Classical

private def radius (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private theorem radius_add_int (x : ℝ) (k : ℤ) : radius (x + k) = radius x := by
  simp [radius]

private theorem radius_neg (x : ℝ) : radius (-x) = radius x := by
  by_cases h : Int.fract x = 0
  · simp [radius, h, Int.fract_neg_eq_zero.mpr h]
  · rw [radius, radius, Int.fract_neg h, sub_sub_cancel, min_comm]

private theorem radius_exists {x d : ℝ} :
    radius x ≤ d ↔ ∃ k : ℤ, |x - k| ≤ d := by
  constructor
  · rw [radius, min_le_iff]
    rintro (h | h)
    · exact ⟨⌊x⌋, by change |Int.fract x| ≤ d; rwa [abs_of_nonneg (Int.fract_nonneg x)]⟩
    · refine ⟨⌊x⌋ + 1, ?_⟩
      push_cast
      rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])]
      change 1 - (x - (⌊x⌋ : ℝ)) ≤ d at h
      linarith
  · rintro ⟨k, hk⟩
    rw [radius, min_le_iff]
    have hk' := abs_le.mp hk
    by_cases h : k ≤ ⌊x⌋
    · left
      have hc : (k : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h
      change x - (⌊x⌋ : ℝ) ≤ d
      linarith
    · right
      have hi : ⌊x⌋ + 1 ≤ k := by omega
      have hc : (⌊x⌋ : ℝ) + 1 ≤ k := by exact_mod_cast hi
      change 1 - (x - (⌊x⌋ : ℝ)) ≤ d
      linarith

private def pulse (p : ℝ → Prop) (x : ℝ) : ℝ :=
  by classical exact if p x then 1 else 0

private theorem pulse_integrable (p : ℝ → Prop)
    (hp : MeasurableSet {x | p x}) (a b : ℝ) :
    IntervalIntegrable (pulse p) volume a b := by
  rw [intervalIntegrable_iff]
  have he : pulse p = {x | p x}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : p x <;> simp [pulse, Set.indicator, hx]
  rw [he]
  exact (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := a) (b := b)).def'.indicator hp

private theorem interval_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume 0 1 := by
  have he : (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x := by
    funext x
    simp only [Finset.sum_apply]
  rw [← he]
  exact IntervalIntegrable.sum s h

private theorem integral_pulse (p : ℝ → Prop)
    (hp : MeasurableSet {x | p x}) (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, pulse p t) = volume.real (Ioo a b ∩ {x | p x}) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  simp only [pulse]
  simp_rw [← show ∀ x, {x | p x}.indicator (1 : ℝ → ℝ) x = (if p x then 1 else 0) by intros; simp [Set.indicator]]
  rw [integral_indicator_one hp, Measure.real, Measure.restrict_apply hp, inter_comm]
  rfl

private theorem integral_integer_speed (f : ℝ → ℝ) (hf : Function.Periodic f 1)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (z : ℤ) (hz : z ≠ 0) :
    (∫ t in (0 : ℝ)..1, f ((z : ℝ) * t)) = ∫ t in (0 : ℝ)..1, f t := by
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [intervalIntegral.integral_comp_mul_left f hz']
  have h := hf.intervalIntegral_add_zsmul_eq z 0 hi
  simp only [zero_add, zsmul_eq_mul, mul_one] at h
  rw [mul_zero, mul_one, h, smul_eq_mul]
  field_simp

private theorem integral_translate (f : ℝ → ℝ) (hf : Function.Periodic f 1)
    (z : ℝ) :
    (∫ t in (0 : ℝ)..1, f (t + z)) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 z,
    hf.intervalIntegral_add_eq z 0, zero_add]

private theorem measurable_radius : Measurable radius :=
  (measurable_fract : Measurable (Int.fract : ℝ → ℝ)).min (measurable_const.sub (measurable_fract : Measurable (Int.fract : ℝ → ℝ)))

private theorem pulse_periodic (p : ℝ → Prop)
    (h : ∀ x, p (x + 1) ↔ p x) : Function.Periodic (pulse p) 1 := by
  intro x
  simp [pulse, h]

private theorem radius_speed_period (a : ℤ) (x : ℝ) :
    radius ((a : ℝ) * (x + 1)) = radius ((a : ℝ) * x) := by
  rw [mul_add, mul_one, radius_add_int]

private theorem integral_bad (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1 / 2)
    (a : ℤ) (ha : a ≠ 0) :
    (∫ t in (0 : ℝ)..1, pulse (fun t => radius ((a : ℝ) * t) ≤ d) t) = 2 * d := by
  let f := pulse (fun t => radius t ≤ d)
  change (∫ t in (0 : ℝ)..1, f ((a : ℝ) * t)) = _
  have hm : MeasurableSet {t | radius t ≤ d} := measurableSet_le measurable_radius measurable_const
  rw [integral_integer_speed f (pulse_periodic _ (fun x => by
    rw [show x + 1 = x + ((1 : ℤ) : ℝ) by norm_num, radius_add_int]))
    (pulse_integrable _ hm) a ha, integral_pulse _ hm 0 1 zero_le_one]
  have hset : Ioo (0 : ℝ) 1 ∩ {t | radius t ≤ d} = Ioc 0 d ∪ Ico (1 - d) 1 := by
    ext t
    constructor
    · rintro ⟨ht, hr⟩
      change min (Int.fract t) (1 - Int.fract t) ≤ d at hr
      rw [Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩, min_le_iff] at hr
      rcases hr with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨by linarith, ht.2⟩
    · rintro (⟨ht, hr⟩ | ⟨ht, hr⟩)
      · have h₁ : t < 1 := by linarith
        refine ⟨⟨ht, h₁⟩, ?_⟩
        change min (Int.fract t) (1 - Int.fract t) ≤ d
        exact (min_le_left ..).trans (by simpa [Int.fract_eq_self.mpr ⟨ht.le, h₁⟩] using hr)
      · have h₀ : 0 < t := by linarith
        refine ⟨⟨h₀, hr⟩, ?_⟩
        change min (Int.fract t) (1 - Int.fract t) ≤ d
        rw [Int.fract_eq_self.mpr ⟨h₀.le, hr⟩]
        exact (min_le_right ..).trans (by linarith)
  rw [hset, measureReal_union (Set.disjoint_left.mpr (by
    intro t ht ht'
    have h₁ := ht.2
    have h₂ := ht'.1
    linarith)) measurableSet_Ico measure_Ioc_lt_top.ne measure_Ico_lt_top.ne,
    Real.volume_real_Ioc_of_le hd, Real.volume_real_Ico_of_le (by linarith)]
  ring

private theorem floor_ratio (D A : ℕ) (hA : 0 < A) (hAD : A ≤ D) :
    (D : ℝ) / (2 * A) ≤ (D / A : ℕ) := by
  have hq : 1 ≤ D / A := (Nat.le_div_iff_mul_le hA).mpr (by simpa using hAD)
  have hd := Nat.mod_add_div D A
  have hr := Nat.mod_lt D hA
  have hh : D ≤ 2 * A * (D / A) := by
    nlinarith [Nat.mul_le_mul_left A hq]
  apply (div_le_iff₀ (by positivity)).2
  rw [mul_comm]
  exact_mod_cast hh

/- Reduce consecutive integers modulo the grid size. A block no longer than
  the grid gives distinct residues even when it wraps around zero. -/
private theorem grid_sum {K D : ℕ} (hD : 0 < D) (hKD : K ≤ D)
    (q : ℤ) (p : ℝ → Prop)
    (hp : ∀ x (m : ℤ), p (x + m) ↔ p x)
    (hgood : ∀ j : Fin K, p (((q + (j : ℕ) : ℤ) : ℝ) / D)) :
    (K : ℝ) ≤ ∑ j : Fin D, pulse p ((j : ℕ) / (D : ℝ)) := by
  let k (j : Fin K) : ℤ := q + (j : ℕ)
  let f (j : Fin K) : Fin D := ⟨(k j % (D : ℤ)).toNat, by
    have hh := Int.emod_lt_of_pos (k j) (show (0 : ℤ) < D by exact_mod_cast hD)
    omega⟩
  have hval (j : Fin K) : ((f j : ℕ) : ℤ) = k j % (D : ℤ) := by
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hD.ne'))
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hh : k i % (D : ℤ) = k j % (D : ℤ) := by rw [← hval, ← hval, hij]
    have hm : (i : ℤ) ≡ (j : ℤ) [ZMOD (D : ℤ)] :=
      Int.ModEq.add_left_cancel' q hh
    change (i : ℤ) % (D : ℤ) = (j : ℤ) % (D : ℤ) at hm
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt.trans_le hKD),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt.trans_le hKD)] at hm
    exact_mod_cast hm
  have hmap (j : Fin K) : pulse p ((f j : ℕ) / (D : ℝ)) = 1 := by
    have he : ((k j : ℤ) : ℝ) / D = (f j : ℕ) / (D : ℝ) + (k j / (D : ℤ) : ℤ) := by
      apply (div_eq_iff (by positivity : (D : ℝ) ≠ 0)).2
      have heq := Int.emod_add_ediv_mul (k j) (D : ℤ)
      rw [← hval j] at heq
      have heq' : ((f j : ℕ) : ℝ) + ((k j / (D : ℤ) : ℤ) : ℝ) * D = (k j : ℝ) := by exact_mod_cast heq
      field_simp
      linarith
    have hh : p ((k j : ℝ) / D) := hgood j
    rw [he, hp] at hh
    simp [pulse, hh]
  let s : Finset (Fin D) := Finset.univ.image f
  calc
    (K : ℝ) = ∑ j : Fin K, pulse p ((f j : ℕ) / (D : ℝ)) := by simp [hmap]
    _ = ∑ j ∈ s, pulse p ((j : ℕ) / (D : ℝ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => by simp [pulse]; split <;> norm_num)

private theorem grid_open {K D : ℕ} (hD : 0 < D) (hKD : K ≤ D)
    (a b : ℝ) (hwide : (K : ℝ) / D < b - a)
    (p : ℝ → Prop) (hp : ∀ x (m : ℤ), p (x + m) ↔ p x)
    (hgood : ∀ x ∈ Ioo a b, p x) :
    (K : ℝ) ≤ ∑ j : Fin D, pulse p ((j : ℕ) / (D : ℝ)) := by
  apply grid_sum hD hKD (⌊(D : ℝ) * a⌋ + 1) p hp
  intro j
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hj : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
  have hw := (div_lt_iff₀ hD').mp hwide
  apply hgood
  push_cast
  constructor
  · apply (lt_div_iff₀ hD').2
    linarith [Int.lt_floor_add_one ((D : ℝ) * a), show (0 : ℝ) ≤ (j : ℕ) by positivity]
  · apply (div_lt_iff₀ hD').2
    linarith [Int.floor_le ((D : ℝ) * a)]

private theorem grid_closed {K D : ℕ} (hD : 0 < D) (hKD : K ≤ D)
    (a b : ℝ) (hwide : (K : ℝ) / D ≤ b - a)
    (p : ℝ → Prop) (hp : ∀ x (m : ℤ), p (x + m) ↔ p x)
    (hgood : ∀ x ∈ Icc a b, p x) :
    (K : ℝ) ≤ ∑ j : Fin D, pulse p ((j : ℕ) / (D : ℝ)) := by
  apply grid_sum hD hKD ⌈(D : ℝ) * a⌉ p hp
  intro j
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hj : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
  have hw := (div_le_iff₀ hD').mp hwide
  apply hgood
  push_cast
  constructor
  · apply (le_div_iff₀ hD').2
    linarith [Int.le_ceil ((D : ℝ) * a), show (0 : ℝ) ≤ (j : ℕ) by positivity]
  · apply (div_le_iff₀ hD').2
    linarith [Int.ceil_lt_add_one ((D : ℝ) * a)]

/- One time shift fixes the multiple of B and advances the other phase by
  one grid step modulo integers. -/
private theorem bezout_shift (B : ℕ) (a : ℤ) (hB : 0 < B) :
    let g := Nat.gcd B a.natAbs
    let D := B / g
    0 < D ∧ D * g = B ∧
      ∃ (s : ℝ) (b : ℤ), (B : ℝ) * s = b ∧
        (a : ℝ) * s = 1 / (D : ℝ) - (Int.gcdA (B : ℤ) a : ℤ) := by
  dsimp
  let g := Nat.gcd B a.natAbs
  let D := B / g
  have hprod : D * g = B := Nat.div_mul_cancel (Nat.gcd_dvd_left B a.natAbs)
  have hD : 0 < D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hprod
    omega
  have hgr : (D : ℝ) * (g : ℝ) = B := by exact_mod_cast hprod
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  let b := Int.gcdB (B : ℤ) a
  let c := Int.gcdA (B : ℤ) a
  have hbez : (g : ℝ) = (B : ℝ) * (c : ℝ) + (a : ℝ) * (b : ℝ) := by
    have hh := Int.gcd_eq_gcd_ab (B : ℤ) a
    change (g : ℤ) = (B : ℤ) * c + a * b at hh
    exact_mod_cast hh
  refine ⟨hD, hprod, (b : ℝ) / B, b, ?_, ?_⟩
  · field_simp
  · change (a : ℝ) * ((b : ℝ) / B) = 1 / (D : ℝ) - (c : ℝ)
    have hgdiv : (g : ℝ) / B = 1 / (D : ℝ) := by
      apply (div_eq_div_iff hB'.ne' hD'.ne').2
      linarith
    rw [← hgdiv]
    field_simp
    linarith

/- Average over the shifts that fix the faster phase. At a bad time for
  that phase, the slower phase has at least D*d bad grid positions. -/
private theorem overlap_nat (a : ℤ) (B : ℕ) (d : ℝ)
    (hB : 0 < B) (ha : |(a : ℝ)| ≤ B) (hd : 0 ≤ d) (hd' : d < 1 / 2) :
    2 * d ^ 2 ≤ ∫ t in (0 : ℝ)..1,
      pulse (fun x => radius ((a : ℝ) * x) ≤ d ∧ radius ((B : ℝ) * x) ≤ d) t := by
  let g := Nat.gcd B a.natAbs
  let D := B / g
  have h := bezout_shift B a hB
  change 0 < D ∧ D * g = B ∧ _ at h
  obtain ⟨hD, hprod, s, z, hbs, has⟩ := h
  let c := Int.gcdA (B : ℤ) a
  change (a : ℝ) * s = 1 / (D : ℝ) - (c : ℝ) at has
  let A (t : ℝ) := radius ((a : ℝ) * t) ≤ d
  let H (t : ℝ) := radius ((B : ℝ) * t) ≤ d
  let J (t : ℝ) := A t ∧ H t
  have hJ : MeasurableSet {x | J x} := by
    change MeasurableSet ({x | A x} ∩ {x | H x})
    apply MeasurableSet.inter <;>
      exact measurableSet_le (measurable_radius.comp (measurable_const.mul measurable_id)) measurable_const
  have hH : MeasurableSet {x | H x} :=
    measurableSet_le (measurable_radius.comp (measurable_const.mul measurable_id)) measurable_const
  have hJP : Function.Periodic (pulse J) 1 :=
    pulse_periodic J (fun t => by
      dsimp [J,A,H]
      rw [radius_speed_period a, ← Int.cast_natCast B, radius_speed_period (B : ℤ)])
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hgr : (D : ℝ) * (g : ℝ) = B := by exact_mod_cast hprod
  have hadvd : (g : ℤ) ∣ a := Int.gcd_dvd_right (B : ℤ) a
  obtain ⟨m, hm⟩ := hadvd
  have hmr : (a : ℝ) = (g : ℝ) * (m : ℝ) := by exact_mod_cast hm
  have hlocal (t : ℝ) :
      (D : ℝ) * d * pulse H t ≤ ∑ j : Fin D, pulse J (t + (j : ℕ) * s) := by
    by_cases ht : H t
    · let p (y : ℝ) := radius ((a : ℝ) * t + y) ≤ d
      have hp (y : ℝ) (k : ℤ) : p (y + k) ↔ p y := by
        dsimp [p]
        rw [← add_assoc, radius_add_int]
      have he (j : Fin D) :
          pulse J (t + (j : ℕ) * s) = pulse p ((j : ℕ) / (D : ℝ)) := by
        have haeq : (a : ℝ) * (t + (j : ℕ) * s) =
            (a : ℝ) * t + (j : ℕ) / (D : ℝ) + (((-(j : ℕ) : ℤ) * c : ℤ) : ℝ) := by
          push_cast
          rw [mul_add, mul_left_comm, has]
          ring
        have hbeq : (B : ℝ) * (t + (j : ℕ) * s) =
            (B : ℝ) * t + (((j : ℕ) * z : ℤ) : ℝ) := by
          push_cast
          rw [mul_add, mul_left_comm, hbs]
        have ht' : radius ((B : ℝ) * t) ≤ d := ht
        simp only [pulse, J,A,H,p,haeq,hbeq,radius_add_int,ht', and_true]
      simp only [he, show pulse H t = 1 by simp [pulse, ht], mul_one]
      change (D : ℝ) * d ≤ ∑ j : Fin D, pulse p ((j : ℕ) / (D : ℝ))
      by_cases hsmall : (D : ℝ) * d ≤ 1
      · apply hsmall.trans
        obtain ⟨k, hk⟩ := radius_exists.mp ht
        have hkey : (a : ℝ) * (k : ℝ) / B = ((m * k : ℤ) : ℝ) / D := by
          push_cast
          apply (div_eq_div_iff hB'.ne' hD'.ne').2
          rw [hmr, ← hgr]
          ring
        have hdist : |(a : ℝ) * t - (a : ℝ) * k / B| ≤ d := by
          have hmul : (a : ℝ) * t - (a : ℝ) * k / B =
              ((a : ℝ) / B) * ((B : ℝ) * t - k) := by field_simp
          rw [hmul, abs_mul, abs_div, abs_of_pos hB']
          exact (mul_le_mul (show |(a : ℝ)| / (B : ℝ) ≤ 1 by
            exact (div_le_one hB').mpr ha) hk (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
        convert grid_sum hD (show 1 ≤ D by omega) (-(m * k)) p hp (fun j => ?_) using 1 <;> norm_num
        simp only [neg_div, p, ← sub_eq_add_neg]
        push_cast at hkey
        rw [← hkey]
        exact radius_exists.mpr ⟨0, by simpa using hdist⟩
      · let K := ⌊2 * (D : ℝ) * d⌋₊
        have hpos : 0 ≤ 2 * (D : ℝ) * d := by positivity
        have hfloor := Nat.floor_le hpos
        have hflo' := Nat.lt_floor_add_one (2 * (D : ℝ) * d)
        have hKD : K ≤ D := by
          have : (K : ℝ) ≤ (D : ℝ) := by
            dsimp [K]
            nlinarith
          exact_mod_cast this
        have hK : (D : ℝ) * d ≤ K := by
          dsimp [K]
          linarith
        apply hK.trans
        refine grid_closed hD hKD (-d - (a : ℝ) * t) (d - (a : ℝ) * t) ?_ p hp ?_
        · apply (div_le_iff₀ hD').2
          dsimp [K]
          nlinarith
        · intro y hy
          apply radius_exists.mpr
          refine ⟨0, ?_⟩
          rw [Int.cast_zero, sub_zero, abs_le]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · simp only [pulse, ite_eq_right ht, mul_zero]
      exact Finset.sum_nonneg fun j _ => by split <;> norm_num
  have hi (j : Fin D) : IntervalIntegrable (fun t => pulse J (t + (j : ℕ) * s)) volume 0 1 := by
    exact pulse_integrable (fun t => J (t + (j : ℕ) * s))
      (hJ.preimage (measurable_id.add_const _)) 0 1
  have hint := intervalIntegral.integral_mono zero_le_one
    ((pulse_integrable _ hH 0 1).const_mul ((D : ℝ) * d))
    (interval_sum Finset.univ _ (fun j _ => hi j)) hlocal
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ => hi j)] at hint
  have hbint : (∫ t in (0 : ℝ)..1, pulse H t) = 2 * d := by
    simpa [H] using integral_bad d hd hd' (B : ℤ) (by exact_mod_cast hB.ne')
  simp_rw [hbint, integral_translate _ hJP, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hint
  exact (mul_le_mul_iff_right₀ hD').mp (by nlinarith only [hint])

private theorem cast_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  have h : ((z.natAbs : ℤ) : ℝ) = |(z : ℝ)| := by rw [Int.natCast_natAbs, Int.cast_abs]
  exact h

private theorem overlap (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1 / 2) :
    2 * d ^ 2 ≤ ∫ t in (0 : ℝ)..1,
      pulse (fun x => radius ((a : ℝ) * x) ≤ d ∧ radius ((b : ℝ) * x) ≤ d) t := by
  have habs (z : ℤ) (t : ℝ) : radius ((z.natAbs : ℝ) * t) = radius ((z : ℝ) * t) := by
    rw [cast_abs]
    rcases abs_choice (z : ℝ) with h | h
    · rw [h]
    · rw [h, neg_mul, radius_neg]
  rcases le_total |(a : ℝ)| |(b : ℝ)| with h | h
  · have hh := overlap_nat a b.natAbs d (Int.natAbs_pos.mpr hb) (by simpa only [cast_abs]) hd hd'
    simpa only [habs] using hh
  · have hh := overlap_nat b a.natAbs d (Int.natAbs_pos.mpr ha) (by simpa only [cast_abs]) hd hd'
    simpa only [habs, and_comm] using hh

/- Only directed distances in (B, L] receive weight. The weight increases
  linearly from zero at B to L-B at L. -/
private def gapWeight (B L : ℝ) (x : ℝ) : ℝ :=
  (Ioc B L).indicator (fun y => y - B) (Int.fract x)

private theorem gapWeight_nonneg (B L x : ℝ) : 0 ≤ gapWeight B L x := by
  by_cases h : Int.fract x ∈ Ioc B L
  · rw [gapWeight, indicator_of_mem h]
    exact sub_nonneg.mpr h.1.le
  · rw [gapWeight, indicator_of_notMem h]

private theorem gapWeight_periodic (B L : ℝ) : Function.Periodic (gapWeight B L) 1 := by
  intro x
  simp [gapWeight, Int.fract_add_one]

private theorem gapWeight_integrable {B L : ℝ} (hB : 0 ≤ B) (a b : ℝ) :
    IntervalIntegrable (gapWeight B L) volume a b := by
  rw [intervalIntegrable_iff]
  have hm : Measurable (gapWeight B L) :=
    ((measurable_id.sub_const B).indicator measurableSet_Ioc).comp measurable_fract
  apply (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := a) (b := b)).def'.mono'
    hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (gapWeight_nonneg ..)]
  by_cases h : Int.fract x ∈ Ioc B L
  · rw [gapWeight, indicator_of_mem h]
    linarith [Int.fract_lt_one x]
  · rw [gapWeight, indicator_of_notMem h]
    norm_num

private theorem gapWeight_integral {B L : ℝ} (hB : 0 ≤ B) (hBL : B ≤ L) (hL : L < 1)
    (a : ℤ) (ha : a ≠ 0) :
    (∫ t in (0 : ℝ)..1, gapWeight B L ((a : ℝ) * t)) = (L - B)^2 / 2 := by
  rw [integral_integer_speed _ (gapWeight_periodic B L) (gapWeight_integrable hB) a ha,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have he : (∫ t in Ioo (0 : ℝ) 1, gapWeight B L t) =
      ∫ t in Ioo (0 : ℝ) 1, (Ioc B L).indicator (fun y => y - B) t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    rw [gapWeight, Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]
  rw [he, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc B L ⊆ Ioo (0 : ℝ) 1 from
      fun _ hx => ⟨hB.trans_lt hx.1, hx.2.trans_lt hL⟩),
    ← intervalIntegral.integral_of_le hBL]
  have hi : IntervalIntegrable (fun x : ℝ => x) volume B L := continuous_id.intervalIntegrable B L
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
  ring

private theorem fract_diff (x y : ℝ) :
    Int.fract (y - x) = Int.fract (Int.fract y - Int.fract x) := by
  conv_lhs =>
    rw [show y - x = (Int.fract y - Int.fract x) + ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) by
      push_cast
      simp only [Int.fract]
      ring]
  rw [Int.fract_add_intCast]

private theorem radius_fract_add (x y : ℝ) :
    radius (x + y) = radius (Int.fract x + y) := by
  rw [show x + y = Int.fract x + y + (⌊x⌋ : ℝ) by simp only [Int.fract]; ring, radius_add_int]

private theorem radius_middle {x d : ℝ} (hd : 0 ≤ d) (h₁ : d < x) (h₂ : x < 1 - d) :
    d < radius x := by
  rw [radius, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, lt_min_iff]
  exact ⟨h₁, by linarith⟩

private theorem weight_of_gap {x y B L g : ℝ}
    (hgL : g ≤ L)
    (h : Int.fract (y - x) = g) : g - B ≤ gapWeight B L (y - x) := by
  rw [gapWeight, h]
  by_cases hgB : B < g
  · rw [indicator_of_mem (show g ∈ Ioc B L from ⟨hgB, hgL⟩)]
  · rw [indicator_of_notMem (show g ∉ Ioc B L from fun h' => hgB h'.1)]
    linarith

/- Sort the fractional parts. A long gap gives an open interval of safe
  shifts. Otherwise the cyclic gaps sum to one and charge distinct rows
  of the ordered-pair sum. -/
private theorem circular_gap {m : ℕ} {d B L : ℝ} (hd : 0 ≤ d) (hL : L < 1)
    (x : Fin (m + 1) → ℝ) :
    (∃ a b, L - 2 * d < b - a ∧ ∀ y ∈ Ioo a b, ∀ i, d < radius (x i + y)) ∨
      1 - (m + 1 : ℝ) * B ≤ ∑ i, ∑ j, gapWeight B L (x j - x i) := by
  let σ := Tuple.sort (fun i => Int.fract (x i))
  let q (i : Fin (m + 1)) := Int.fract (x (σ i))
  have hq : Monotone q := Tuple.monotone_sort (fun i => Int.fract (x i))
  let g (i : Fin m) := q i.succ - q i.castSucc
  let wrap := q 0 + 1 - q (Fin.last m)
  have hg (i : Fin m) : 0 ≤ g i := sub_nonneg.mpr (hq (Fin.castSucc_le_succ i))
  have hw : 0 ≤ wrap := by
    dsimp [wrap, q]
    linarith [Int.fract_nonneg (x (σ 0)), Int.fract_lt_one (x (σ (Fin.last m)))]
  by_cases hgap : ∃ i, L < g i
  · left
    obtain ⟨i, hi⟩ := hgap
    refine ⟨-q i.succ + d, -q i.castSucc - d, by dsimp [g] at hi; linarith, ?_⟩
    intro y hy j
    let k := σ.symm j
    have hk : σ k = j := σ.apply_symm_apply j
    rw [← hk, radius_fract_add]
    change d < radius (q k + y)
    by_cases hki : k ≤ i.castSucc
    · have hle := hq hki
      have hgt : -1 + d < q k + y := by
        have h₁ : 0 ≤ q k := Int.fract_nonneg _
        have h₂ : q i.succ < 1 := Int.fract_lt_one _
        linarith [hy.1]
      have hlt : q k + y < -d := by linarith [hy.2]
      rw [← radius_add_int (q k + y) 1]
      push_cast
      exact radius_middle hd (by linarith) (by linarith)
    · have hrs : i.succ ≤ k := by
        have hki' : (i.castSucc : ℕ) < (k : ℕ) := lt_of_not_ge hki
        show (i.succ : ℕ) ≤ (k : ℕ)
        simpa using hki'
      have hle := hq hrs
      have h₁ : q k < 1 := Int.fract_lt_one _
      have h₂ : 0 ≤ q i.castSucc := Int.fract_nonneg _
      exact radius_middle hd (by linarith [hy.1]) (by linarith [hy.2])
  by_cases hwrap : L < wrap
  · left
    refine ⟨-q 0 - 1 + d, -q (Fin.last m) - d, by dsimp [wrap] at hwrap; linarith, ?_⟩
    intro y hy j
    let k := σ.symm j
    have hk : σ k = j := σ.apply_symm_apply j
    rw [← hk, radius_fract_add]
    change d < radius (q k + y)
    have h₀ := hq (show (0 : Fin (m + 1)) ≤ k by exact Fin.zero_le _)
    have h₁ := hq (show k ≤ Fin.last m by exact Fin.le_last _)
    rw [← radius_add_int (q k + y) 1]
    push_cast
    exact radius_middle hd (by linarith [hy.1]) (by linarith [hy.2])
  right
  have hsum : (∑ i, g i) + wrap = 1 := by
    have h₁ := Fin.sum_univ_succ q
    have h₂ := Fin.sum_univ_castSucc q
    simp only [g, wrap, Finset.sum_sub_distrib]
    linarith
  have hgi (i : Fin m) : Int.fract (x (σ i.succ) - x (σ i.castSucc)) = g i := by
    have hgl : g i ≤ L := le_of_not_gt (fun h => hgap ⟨i,h⟩)
    rw [fract_diff]
    exact Int.fract_eq_self.mpr ⟨hg i, hgl.trans_lt hL⟩
  have hgw : Int.fract (x (σ 0) - x (σ (Fin.last m))) = wrap := by
    have hwL : wrap < 1 := (le_of_not_gt hwrap).trans_lt hL
    rw [fract_diff, ← Int.fract_add_intCast _ 1]
    push_cast
    rw [show q 0 - q (Fin.last m) + 1 = wrap by dsimp [wrap]; ring]
    exact Int.fract_eq_self.mpr ⟨hw, hwL⟩
  have hrow (i j : Fin (m + 1)) :
      gapWeight B L (x (σ j) - x (σ i)) ≤ ∑ k, gapWeight B L (x k - x (σ i)) :=
    Finset.single_le_sum (fun k _ => gapWeight_nonneg ..) (Finset.mem_univ (σ j))
  rw [← Equiv.sum_comp σ (fun i => ∑ j, gapWeight B L (x j - x i)), Fin.sum_univ_castSucc]
  have ha : (∑ i : Fin m, (g i - B)) ≤
      ∑ i : Fin m, ∑ j, gapWeight B L (x j - x (σ i.castSucc)) :=
    Finset.sum_le_sum fun i _ =>
      (weight_of_gap (le_of_not_gt (fun h => hgap ⟨i,h⟩)) (hgi i)).trans
        (hrow i.castSucc i.succ)
  have hb := (weight_of_gap (le_of_not_gt hwrap) hgw).trans (hrow (Fin.last m) 0)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at ha ⊢
  linarith

private theorem bad_measurable (d : ℝ) (a : ℤ) :
    MeasurableSet {t | radius ((a : ℝ) * t) ≤ d} :=
  measurableSet_le (measurable_radius.comp (measurable_const.mul measurable_id)) measurable_const

private theorem pulse_nonneg (p : ℝ → Prop) (t : ℝ) : 0 ≤ pulse p t := by
  by_cases h : p t <;> simp [pulse, h]

/- Charge the first forbidden set in full, then count only the part of
  each other forbidden set outside the first. -/
private theorem integral_sum_pulse_core {c : ℕ} (i : Fin c) (w : Fin c → ℤ)
    (hw : ∀ j, w j ≠ 0) (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1 / 2) :
    ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 ∧
      (∀ t, 0 ≤ f t) ∧ (∀ t, (∃ j, radius ((w j : ℝ) * t) ≤ d) → 1 ≤ f t) ∧
      (∫ t in (0 : ℝ)..1, f t) ≤ (c : ℝ) * (2 * d) - ((c : ℝ) - 1) * (2 * d^2) := by
  let P (j : Fin c) (t : ℝ) := radius ((w j : ℝ) * t) ≤ d
  let F (j : Fin c) (t : ℝ) := pulse (fun x => P j x ∧ ¬ P i x) t
  let S := Finset.univ.erase i
  have hF (j : Fin c) : IntervalIntegrable (F j) volume 0 1 :=
    pulse_integrable _ ((bad_measurable d (w j)).inter (bad_measurable d (w i)).compl) 0 1
  have hP (j : Fin c) : IntervalIntegrable (pulse (P j)) volume 0 1 :=
    pulse_integrable _ (bad_measurable d (w j)) 0 1
  have hsumint : IntervalIntegrable (fun t => ∑ j ∈ S, F j t) volume 0 1 :=
    interval_sum S _ (fun j _ => hF j)
  refine ⟨fun t => pulse (P i) t + ∑ j ∈ S, F j t, (hP i).add hsumint, ?_, ?_, ?_⟩
  · intro t
    exact add_nonneg (pulse_nonneg ..) (Finset.sum_nonneg fun j _ => pulse_nonneg ..)
  · rintro t ⟨j, hj⟩
    by_cases hi : P i t
    · simp only [pulse, ite_eq_left hi]
      have hn : 0 ≤ ∑ k ∈ S, F k t := Finset.sum_nonneg fun k _ => pulse_nonneg ..
      linarith
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      have hm : j ∈ S := by simp [S, hji]
      have hs : F j t ≤ ∑ j ∈ S, F j t :=
        Finset.single_le_sum (fun j _ => pulse_nonneg ..) hm
      have hj' : P j t := hj
      have hf : F j t = 1 := by simp [F, pulse, hj', hi]
      rw [hf] at hs
      simpa [pulse, hi] using hs
  · have hb (j : Fin c) :
        (∫ t in (0 : ℝ)..1, F j t) ≤ 2 * d - 2 * d^2 := by
      let J (t : ℝ) := P j t ∧ P i t
      have hiJ : IntervalIntegrable (pulse J) volume 0 1 :=
        pulse_integrable _ ((bad_measurable d (w j)).inter (bad_measurable d (w i))) 0 1
      have hsplit : F j = fun t => pulse (P j) t - pulse J t := by
        funext t
        by_cases h₁ : P j t <;> by_cases h₂ : P i t <;> simp [F, J, pulse, h₁, h₂]
      rw [hsplit, intervalIntegral.integral_sub (hP j) hiJ, integral_bad d hd hd' (w j) (hw j)]
      exact sub_le_sub_left (overlap _ _ (hw j) (hw i) d hd hd') _
    rw [intervalIntegral.integral_add (hP i) hsumint, integral_bad d hd hd' (w i) (hw i),
      intervalIntegral.integral_finsetSum (fun j _ => hF j)]
    have hs := Finset.sum_le_sum (s := S) (fun j _ => hb j)
    have hc : (S.card : ℝ) = (c : ℝ) - 1 := by
      have hh : S.card + 1 = c := by
        simpa only [S, Finset.card_univ, Fintype.card_fin] using Finset.card_erase_add_one (Finset.mem_univ i)
      have hh' : (S.card : ℝ) + 1 = (c : ℝ) := by exact_mod_cast hh
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, hc] at hs
    linarith

private theorem integral_gap_pairs {e : ℕ} (z : Fin e → ℤ) {B L : ℝ}
    (hB : 0 ≤ B) (hBL : B ≤ L) (hL : L < 1) :
    let f := fun t : ℝ => ∑ i, ∑ j, gapWeight B L (((z j - z i : ℤ) : ℝ) * t)
    IntervalIntegrable f volume 0 1 ∧ (∀ t, 0 ≤ f t) ∧
      (∫ t in (0 : ℝ)..1, f t) ≤ (e : ℝ) * ((e : ℝ) - 1) * ((L - B)^2 / 2) := by
  dsimp
  let k (i j : Fin e) := fun t : ℝ => gapWeight B L (((z j - z i : ℤ) : ℝ) * t)
  have hi (i j : Fin e) : IntervalIntegrable (k i j) volume 0 1 := by
    by_cases hh : (((z j - z i : ℤ) : ℝ)) = 0
    · simp only [k, hh, zero_mul]
      exact intervalIntegrable_const
    · have hj := (gapWeight_integrable (L := L) hB 0 (((z j - z i : ℤ) : ℝ))).comp_mul_left
          (c := ((z j - z i : ℤ) : ℝ))
      simpa only [k, zero_div, div_self hh] using hj
  have hrow (i : Fin e) : IntervalIntegrable (fun t => ∑ j, k i j t) volume 0 1 :=
    interval_sum Finset.univ _ (fun j _ => hi i j)
  refine ⟨interval_sum Finset.univ _ (fun i _ => hrow i), ?_, ?_⟩
  · exact fun t => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gapWeight_nonneg ..
  · change (∫ t in (0 : ℝ)..1, ∑ i, ∑ j, k i j t) ≤ _
    rw [intervalIntegral.integral_finsetSum (fun i _ => hrow i)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hi _ j)]
    have hrowBound (i : Fin e) :
        (∑ j, ∫ t in (0 : ℝ)..1, k i j t) ≤ ((e : ℝ) - 1) * ((L-B)^2 / 2) := by
      have hk₀ : gapWeight B L 0 = 0 := by
        rw [gapWeight, Int.fract_zero, indicator_of_notMem]
        exact fun h => (not_lt_of_ge hB) h.1
      have hdiag : (∫ t in (0 : ℝ)..1, k i i t) = 0 := by simp [k, hk₀]
      rw [← Finset.sum_erase_add _ (fun j => ∫ t in (0 : ℝ)..1, k i j t)
        (Finset.mem_univ i), hdiag, add_zero]
      have hs : (∑ j ∈ Finset.univ.erase i, ∫ t in (0 : ℝ)..1, k i j t) ≤
          ∑ _j ∈ Finset.univ.erase i, (L - B)^2 / 2 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hz : z j - z i = 0
        · simp only [k, hz, Int.cast_zero, zero_mul, hk₀, intervalIntegral.integral_zero]
          positivity
        · exact (gapWeight_integral hB hBL hL _ hz).le
      have hc : ((Finset.univ.erase i).card : ℝ) = (e : ℝ) - 1 := by
        have hh : (Finset.univ.erase i).card + 1 = e := by
          simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_erase_add_one (Finset.mem_univ i)
        have hh' : ((Finset.univ.erase i).card : ℝ) + 1 = (e : ℝ) := by exact_mod_cast hh
        linarith
      simpa only [Finset.sum_const, nsmul_eq_mul, hc] using hs
    refine (Finset.sum_le_sum fun i _ => hrowBound i).trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring

private theorem numeric_budget (N : ℕ) (hN : 7 ≤ N) :
    let n : ℝ := N
    let e := N / 2 + 1
    let c := N - 1 - e
    let d := 1 / n
    let L := 2 * d + d^2
    let B := 2 / (e : ℝ) - L
    let H := 1 - (e : ℝ) * B
    let η := if N % 2 = 0 then 2 * (n - 6) / (n^2 * (n+2))
      else (5*n+1) / (n^2 * (n+1))
    0 < c ∧ 0 ≤ d ∧ d < 1 / 2 ∧ 0 ≤ B ∧ B ≤ L ∧ L < 1 ∧
      0 < H ∧ H = (e : ℝ) * (L - B) / 2 ∧ 0 ≤ η ∧
      η ≤ 1 - ((c : ℝ) * (2*d) - ((c : ℝ)-1) * (2*d^2)) - ((e : ℝ)-1) * (L-B) := by
  intro n e c d L B H η
  have hn : (7 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hN
  have hn₀ : 0 < n := by linarith
  have he₀ : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by dsimp [e]; omega)
  have hc : 0 < c := by dsimp [c, e]; omega
  have hd : 0 < d := div_pos one_pos hn₀
  have hnD : n * d = 1 := by dsimp [d]; field_simp
  have hd₇ : d ≤ 1/7 := by
    dsimp [d]
    exact one_div_le_one_div_of_le (by norm_num) hn
  have he_low : n + 1 ≤ 2 * (e : ℝ) := by
    dsimp only [n]
    exact_mod_cast (show N + 1 ≤ 2*e by dsimp [e]; omega)
  have he_high : 2 * (e : ℝ) ≤ n + 2 := by
    dsimp only [n]
    exact_mod_cast (show 2*e ≤ N+2 by dsimp [e]; omega)
  have hcte : (c : ℝ) + e = n - 1 := by
    have hh : c + e + 1 = N := by dsimp [c, e]; omega
    have hh' : (c : ℝ) + e + 1 = n := by dsimp only [n]; exact_mod_cast hh
    linarith
  have heL₁ : 1 < (e : ℝ) * L := by
    have hh := mul_le_mul_of_nonneg_right he_low hd.le
    have hp : 0 < (e : ℝ) * d^2 := by positivity
    dsimp only [L]
    nlinarith
  have heL₂ : (e : ℝ) * L ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right he_high (show 0 ≤ L by dsimp [L]; positivity)
    have hnd₂ : n * d^2 = d := by linear_combination d * hnD
    dsimp only [L] at *
    nlinarith [sq_nonneg d, sq_nonneg (d - 1/7)]
  have heB : (e : ℝ) * B = 2 - (e : ℝ) * L := by dsimp [B]; field_simp
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right (by linarith) he₀
  have hBL : B ≤ L := (mul_le_mul_iff_right₀ he₀).mp (by linarith)
  have hH : 0 < H := by dsimp [H]; linarith
  have hHe : H = (e : ℝ) * (L - B) / 2 := by dsimp [H]; linarith
  have hL : L < 1 := by dsimp [L]; nlinarith
  refine ⟨hc, hd.le, by linarith, hB, hBL, hL, hH, hHe, ?_, ?_⟩
  · dsimp [η]
    split
    · exact div_nonneg (by linarith) (by positivity)
    · positivity
  · by_cases h : N % 2 = 0
    · have heq : 2 * (e : ℝ) = n+2 := by
        dsimp only [n]
        exact_mod_cast (show 2*e = N+2 by dsimp [e]; omega)
      have ee : (e : ℝ) = (n+2)/2 := by linarith
      have ec : (c : ℝ) = (n-4)/2 := by linarith
      simp only [η, h, ite_true, B, L, d, ee, ec]
      apply le_of_eq
      field_simp
      ring
    · have heq : 2 * (e : ℝ) = n+1 := by
        dsimp only [n]
        exact_mod_cast (show 2*e = N+1 by dsimp [e]; omega)
      have ee : (e : ℝ) = (n+1)/2 := by linarith
      have ec : (c : ℝ) = (n-3)/2 := by linarith
      have hv : 1 - ((c : ℝ) * (2*d) - ((c : ℝ)-1) * (2*d^2)) - ((e : ℝ)-1) * (L-B) =
          (n^2+n-4)/(n^2*(n+1)) := by
        simp only [B,L,d,ee,ec]
        field_simp
        ring
      rw [hv]
      simp only [η, h, ite_false]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ n-5 by linarith) (show 0 ≤ n+1 by linarith)]

/- The integral of every translated indicator over a full period equals
  the measure of the same good set in the open unit interval. -/
private theorem averaged_bound {D : ℕ} (hD : 0 < D) (s h K η b₁ b₂ : ℝ)
    (hh : 0 < h) (hK : 0 ≤ K) (P : ℝ → Prop) (hP : MeasurableSet {x | P x})
    (hperiod : Function.Periodic (pulse P) 1) (F W : ℝ → ℝ)
    (hF : IntervalIntegrable F volume 0 1) (hW : IntervalIntegrable W volume 0 1)
    (hFint : (∫ t in (0 : ℝ)..1, F t) ≤ b₁)
    (hWint : (∫ t in (0 : ℝ)..1, W t) ≤ h * b₂)
    (hη : η ≤ 1 - b₁ - b₂)
    (hlocal : ∀ t, K * (1 - F t - h⁻¹ * W t) ≤
      ∑ j : Fin D, pulse P (t + (j : ℕ) * s)) :
    K * η / (D : ℝ) ≤ volume.real (Ioo (0 : ℝ) 1 ∩ {x | P x}) := by
  have hi (j : Fin D) : IntervalIntegrable (fun t => pulse P (t + (j : ℕ) * s)) volume 0 1 :=
    pulse_integrable (fun t => P (t + (j : ℕ) * s)) (hP.preimage (measurable_id.add_const _)) 0 1
  have hlin : IntervalIntegrable (fun t => K * (1 - F t - h⁻¹ * W t)) volume 0 1 :=
    (((intervalIntegrable_const (c := (1 : ℝ))).sub hF).sub (hW.const_mul h⁻¹)).const_mul K
  have hr : IntervalIntegrable (fun t => ∑ j : Fin D, pulse P (t + (j : ℕ) * s)) volume 0 1 :=
    interval_sum Finset.univ _ (fun j _ => hi j)
  have hiq := intervalIntegral.integral_mono zero_le_one hlin hr hlocal
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((intervalIntegrable_const (c := (1 : ℝ))).sub hF) (hW.const_mul h⁻¹),
    intervalIntegral.integral_sub intervalIntegrable_const hF, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ => hi j)] at hiq
  simp only [sub_zero, smul_eq_mul, one_mul] at hiq
  simp_rw [integral_translate (pulse P) hperiod, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hiq
  rw [integral_pulse P hP 0 1 zero_le_one] at hiq
  have hW' : h⁻¹ * (∫ t in (0 : ℝ)..1, W t) ≤ b₂ := by
    have hq := mul_le_mul_of_nonneg_left hWint (inv_nonneg.mpr hh.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at hq
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  apply (div_le_iff₀ hD').2
  rw [mul_comm _ (D : ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_left _ hK) hiq
  linarith

private theorem signed_choice {e M : ℕ} (v : Fin e → ℤ) (u : ℤ)
    (hv : ∀ i, (M : ℤ) ∣ (v i - u) ∨ (M : ℤ) ∣ (v i + u)) :
    ∃ z : Fin e → ℤ, ∃ k : Fin e → ℤ,
      (∀ i, z i = u + (M : ℤ) * k i) ∧
      (∀ i t, radius ((z i : ℝ) * t) = radius ((v i : ℝ) * t)) := by
  let z (i : Fin e) := if (M : ℤ) ∣ v i - u then v i else -v i
  have hz (i : Fin e) : ∃ k : ℤ, z i = u + (M : ℤ) * k := by
    by_cases h : (M : ℤ) ∣ v i - u
    · have hzi : z i = v i := by simp [z, h]
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by rw [hzi]; omega⟩
    · obtain ⟨k, hk⟩ := (hv i).resolve_left h
      refine ⟨-k, ?_⟩
      simp only [z, ite_eq_right h, mul_neg]
      omega
  choose k hk using hz
  refine ⟨z,k,hk,?_⟩
  intro i t
  by_cases h : (M : ℤ) ∣ v i - u
  · simp [z,h]
  · simp only [z, ite_eq_right h, Int.cast_neg, neg_mul, radius_neg]

private theorem phase_shift {M D : ℕ} (u k b : ℤ) (s t : ℝ)
    (hb : (M : ℝ) * s = b) (hu : (u : ℝ) * s = 1 / (D : ℝ) - (Int.gcdA (M : ℤ) u : ℤ))
    (j : Fin D) :
    radius (((u + (M : ℤ) * k : ℤ) : ℝ) * (t + (j : ℕ) * s)) =
      radius (((u + (M : ℤ) * k : ℤ) : ℝ) * t + (j : ℕ) / (D : ℝ)) := by
  let c := Int.gcdA (M : ℤ) u
  change (u : ℝ) * s = 1 / (D : ℝ) - (c : ℝ) at hu
  have hx : (((u + (M : ℤ) * k : ℤ) : ℝ) * (t + (j : ℕ) * s)) =
      (((u + (M : ℤ) * k : ℤ) : ℝ) * t + (j : ℕ) / (D : ℝ)) +
        (((j : ℕ) * (b*k-c) : ℤ) : ℝ) := by
    push_cast
    linear_combination ((j : ℕ) : ℝ) * hu + ((j : ℕ) : ℝ) * (k : ℝ) * hb
  rw [hx, radius_add_int]

private theorem core_shift {M D : ℕ} (k b : ℤ) (s t : ℝ)
    (hb : (M : ℝ) * s = b) (j : Fin D) :
    radius ((((M : ℤ) * k : ℤ) : ℝ) * (t + (j : ℕ) * s)) =
      radius ((((M : ℤ) * k : ℤ) : ℝ) * t) := by
  have h : ((((M : ℤ) * k : ℤ) : ℝ) * (t + (j : ℕ) * s)) =
      ((((M : ℤ) * k : ℤ) : ℝ) * t) + (((j : ℕ) * b*k : ℤ) : ℝ) := by
    push_cast
    linear_combination ((j : ℕ) : ℝ) * (k : ℝ) * hb
  rw [h, radius_add_int]

private theorem local_certificate {c m M D K : ℕ} (u b : ℤ) (s d B L H : ℝ)
    (hD : 0 < D) (hKD : K ≤ D) (hg : (K : ℝ) / D ≤ L - 2 * d)
    (hd : 0 ≤ d) (hL : L < 1) (hH : 0 < H) (heH : H = 1 - (m + 1 : ℝ) * B)
    (hb : (M : ℝ) * s = b) (hu : (u : ℝ) * s = 1 / (D : ℝ) - (Int.gcdA (M : ℤ) u : ℤ))
    (w : Fin c → ℤ) (z k : Fin (m + 1) → ℤ)
    (hz : ∀ i, z i = u + (M : ℤ) * k i)
    (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hbad : ∀ t, (∃ j, radius ((((M : ℤ) * w j : ℤ) : ℝ) * t) ≤ d) → 1 ≤ F t)
    (t : ℝ) :
    let W := ∑ i, ∑ j, gapWeight B L (((z j - z i : ℤ) : ℝ) * t)
    let P (x : ℝ) := (∀ j, d < radius ((((M : ℤ) * w j : ℤ) : ℝ) * x)) ∧
      (∀ i, d < radius ((z i : ℝ) * x))
    (K : ℝ) * (1 - F t - H⁻¹ * W) ≤ ∑ j : Fin D, pulse P (t + (j : ℕ) * s) := by
  intro W P
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gapWeight_nonneg ..
  have hR : 0 ≤ ∑ j : Fin D, pulse P (t + (j : ℕ) * s) :=
    Finset.sum_nonneg fun j _ => pulse_nonneg ..
  by_cases hcore : ∀ j, d < radius ((((M : ℤ) * w j : ℤ) : ℝ) * t)
  · let x (i : Fin (m + 1)) := (z i : ℝ) * t
    rcases circular_gap hd (B := B) hL x with ⟨a,b',hgap,hgood⟩ | hW'
    · let Q (y : ℝ) := ∀ i, d < radius (x i + y)
      have hQ (y : ℝ) (r : ℤ) : Q (y + r) ↔ Q y := by
        dsimp [Q]
        simp only [← add_assoc, radius_add_int]
      have hcount := grid_open hD hKD a b' (hg.trans_lt hgap) Q hQ hgood
      have he (j : Fin D) : P (t + (j : ℕ) * s) ↔ Q ((j : ℕ) / (D : ℝ)) := by
        have hcore' : ∀ i, d < radius ((((M : ℤ) * w i : ℤ) : ℝ) * (t + (j : ℕ) * s)) :=
          fun i => by rw [core_shift _ _ _ _ hb]; exact hcore i
        have hphase : (∀ i, d < radius ((z i : ℝ) * (t + (j : ℕ) * s))) ↔
            Q ((j : ℕ) / (D : ℝ)) := by
          apply forall_congr'
          intro i
          have hx := phase_shift u (k i) b s t hb hu j
          rw [← hz i] at hx
          change _ ↔ d < radius ((z i : ℝ) * t + (j : ℕ) / (D : ℝ))
          rw [hx]
        exact ⟨fun h => hphase.mp h.2, fun h => ⟨hcore', hphase.mpr h⟩⟩
      have hp (j : Fin D) : pulse P (t + (j : ℕ) * s) = pulse Q ((j : ℕ) / (D : ℝ)) := by
        by_cases hj : Q ((j : ℕ) / (D : ℝ))
        · simp [pulse, hj, (he j).mpr hj]
        · have hh : ¬P (t + (j : ℕ) * s) := fun hp => hj ((he j).mp hp)
          simp [pulse, hj, hh]
      simp_rw [hp]
      apply le_trans _ hcount
      have hnn := mul_nonneg (inv_nonneg.mpr hH.le) hW
      exact mul_le_of_le_one_right (by positivity) (by linarith [hF t])
    · have hW'' : H ≤ W := by
        rw [heH]
        simpa only [W, x, Int.cast_sub, sub_mul] using hW'
      have hWH : 1 ≤ H⁻¹ * W := by
        have h' := mul_le_mul_of_nonneg_left hW'' (inv_nonneg.mpr hH.le)
        rwa [inv_mul_cancel₀ hH.ne'] at h'
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hF t])).trans hR
  · push Not at hcore
    have hFt := hbad t hcore
    have hn := mul_nonneg (inv_nonneg.mpr hH.le) hW
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hR
theorem Conjectures.LonelyRunner.EqualResidueSafeMeasure : (by
  classical
  exact ∀ (N M : ℕ) (u : ℤ), 7 ≤ N → 2 ≤ M →
    let e := N / 2 + 1
    let c := N - 1 - e
    let D := M / Nat.gcd M u.natAbs
    N ^ 2 ≤ D →
    ∀ (w : Fin c → ℤ) (v : Fin e → ℤ),
    (∀ j, w j ≠ 0) → (∀ i, v i ≠ 0) →
    (∀ i, (M : ℤ) ∣ (v i - u) ∨ (M : ℤ) ∣ (v i + u)) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let n : ℝ := N
    let η : ℝ := if N % 2 = 0 then 2 * (n - 6) / (n ^ 2 * (n + 2))
      else (5 * n + 1) / (n ^ 2 * (n + 1))
    let G : Set ℝ := {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ j, 1 / n < ρ ((M : ℝ) * (w j : ℝ) * t)) ∧
      (∀ i, 1 / n < ρ ((v i : ℝ) * t))}
    η / (2 * n ^ 2) ≤ ((D / N ^ 2 : ℕ) : ℝ) * η / (D : ℝ) ∧
      ((D / N ^ 2 : ℕ) : ℝ) * η / (D : ℝ) ≤ MeasureTheory.volume.real G) := by
  intro N M u hN hM e c D hDN w v hw _hv huv ρ n η G
  let d : ℝ := 1 / n
  let L := 2 * d + d^2
  let B := 2 / (e : ℝ) - L
  let H := 1 - (e : ℝ) * B
  let K := D / N^2
  have hnum := numeric_budget N hN
  change 0 < c ∧ 0 ≤ d ∧ d < 1/2 ∧ 0 ≤ B ∧ B ≤ L ∧ L < 1 ∧ 0 < H ∧
    H = (e : ℝ) * (L-B) / 2 ∧ 0 ≤ η ∧ _ at hnum
  obtain ⟨hc, hd, hd', hB, hBL, hL, hH, hHe, hη₀, hη⟩ := hnum
  have hN₀ : 0 < N := by omega
  have hN₂ : 0 < N^2 := pow_pos hN₀ 2
  have hD : 0 < D := hN₂.trans_le hDN
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast hN₀
  constructor
  · have hq := floor_ratio D (N^2) hN₂ hDN
    change (D : ℝ) / (2 * ((N^2 : ℕ) : ℝ)) ≤ (K : ℝ) at hq
    push_cast at hq
    change (D : ℝ) / (2 * n^2) ≤ (K : ℝ) at hq
    have hr := mul_le_mul_of_nonneg_right hq hη₀
    apply (le_div_iff₀ hD').2
    convert hr using 1
    ring
  have hKD : K ≤ D := Nat.div_le_self _ _
  have hwide : (K : ℝ) / D ≤ L - 2*d := by
    have hk : K * N^2 ≤ D := Nat.div_mul_le_self _ _
    have hk' : (K : ℝ) * n^2 ≤ D := by dsimp only [n]; exact_mod_cast hk
    have hn' : 0 < n^2 := by positivity
    have hi : (K : ℝ) / D ≤ 1 / n^2 := (div_le_div_iff₀ hD' hn').2 (by simpa using hk')
    convert hi using 1
    dsimp [L, d]
    ring
  obtain ⟨z,k,hz,hzv⟩ := signed_choice v u huv
  have hbez := bezout_shift M u (by omega)
  change 0 < D ∧ _ ∧ ∃ (s : ℝ) (b : ℤ), (M : ℝ) * s = b ∧
    (u : ℝ) * s = 1 / (D : ℝ) - (Int.gcdA (M : ℤ) u : ℤ) at hbez
  obtain ⟨_, _, s,b,hbs,hus⟩ := hbez
  let a (j : Fin c) : ℤ := (M : ℤ) * w j
  have ha (j : Fin c) : a j ≠ 0 := mul_ne_zero (by exact_mod_cast (show M ≠ 0 by omega)) (hw j)
  obtain ⟨F,hF,hF₀,hFbad,hFint⟩ := integral_sum_pulse_core ⟨0,hc⟩ a ha d hd hd'
  let W (t : ℝ) := ∑ i, ∑ j, gapWeight B L (((z j - z i : ℤ) : ℝ) * t)
  have hpair := integral_gap_pairs z hB hBL hL
  change IntervalIntegrable W volume 0 1 ∧ _ ∧
    (∫ t in (0 : ℝ)..1, W t) ≤ (e : ℝ) * ((e : ℝ) - 1) * ((L-B)^2 / 2) at hpair
  obtain ⟨hW,_,hWint⟩ := hpair
  have hWint' : (∫ t in (0 : ℝ)..1, W t) ≤ H * (((e : ℝ) - 1) * (L-B)) := by
    convert hWint using 1
    rw [hHe]
    ring
  let P (t : ℝ) := (∀ j, d < radius ((a j : ℝ) * t)) ∧ (∀ i, d < radius ((z i : ℝ) * t))
  have hPm : MeasurableSet {t | P t} := by
    change MeasurableSet ({t | ∀ j, d < radius ((a j : ℝ)*t)} ∩
      {t | ∀ i, d < radius ((z i : ℝ)*t)})
    apply MeasurableSet.inter
    · have ht : {t | ∀ j, d < radius ((a j : ℝ)*t)} =
          ⋂ j, {t | radius ((a j : ℝ)*t) ≤ d}ᶜ := by
        ext t; simp [not_le]
      rw [ht]
      exact MeasurableSet.iInter fun j => (bad_measurable d (a j)).compl
    · have ht : {t | ∀ i, d < radius ((z i : ℝ)*t)} =
          ⋂ i, {t | radius ((z i : ℝ)*t) ≤ d}ᶜ := by
        ext t; simp [not_le]
      rw [ht]
      exact MeasurableSet.iInter fun i => (bad_measurable d (z i)).compl
  have hPp : Function.Periodic (pulse P) 1 :=
    pulse_periodic P (fun t => by simp only [P, radius_speed_period])
  have hlocal (t : ℝ) :
      (K : ℝ) * (1 - F t - H⁻¹ * W t) ≤ ∑ j : Fin D, pulse P (t + (j : ℕ) * s) :=
    local_certificate u b s d B L H hD hKD hwide hd hL hH (by simp [H,e])
      hbs hus w z k hz F hF₀ hFbad t
  have hvol := averaged_bound hD s H (K : ℝ) η _ _ hH (by positivity) P hPm hPp
    F W hF hW hFint hWint' hη hlocal
  have hG : G = Ioo (0 : ℝ) 1 ∩ {t | P t} := by
    ext t
    simp only [G, P, a, d, mem_inter_iff, mem_ofPred_eq, Int.cast_mul, Int.cast_natCast, hzv]
    rfl
  rw [hG]
  exact hvol
