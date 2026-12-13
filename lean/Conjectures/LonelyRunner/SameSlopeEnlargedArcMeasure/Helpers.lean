import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SameSlopeAux

lemma directed_integral_eq (w₁ w₂ cap : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hcap : 0 < cap) :
    let x₁ := min w₁ cap
    let x₂ := min w₂ cap
    2 * (∫ o in (0 : ℝ)..min w₁ w₂, max 0 ((x₁ + x₂) / 2 - o)) = x₁ * x₂ := by
  intro x₁ x₂
  have hlin : ∀ (a c : ℝ), 0 ≤ a →
      ∫ o in (0 : ℝ)..a, (c - o) = c * a - a ^ 2 / 2 := by
    intro a c _
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun o : ℝ => c * o - o ^ 2 / 2) (c - x) x := by
      intro x _
      have h1 : HasDerivAt (fun o : ℝ => c * o) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have h2 : HasDerivAt (fun o : ℝ => o ^ 2 / 2) x x := by
        have hp := (hasDerivAt_pow 2 x).div_const 2
        simpa using hp
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable 0 a)]
    ring
  have hsym : ∀ (u v : ℝ), 0 < u → 0 < v → u ≤ v →
      2 * (∫ o in (0 : ℝ)..u, max 0 ((min u cap + min v cap) / 2 - o)) =
        min u cap * min v cap := by
    intro u v hu hv huv
    by_cases huc : u ≤ cap
    · have hxu : min u cap = u := min_eq_left huc
      have hxv_ge : u ≤ min v cap := le_min huv huc
      have hcongr : ∫ o in (0 : ℝ)..u, max 0 ((min u cap + min v cap) / 2 - o) =
          ∫ o in (0 : ℝ)..u, ((min u cap + min v cap) / 2 - o) := by
        refine intervalIntegral.integral_congr ?_
        intro o ho
        rw [Set.uIcc_of_le hu.le] at ho
        have hnn : 0 ≤ (min u cap + min v cap) / 2 - o := by linarith [ho.2, hxu, hxv_ge]
        exact max_eq_right hnn
      rw [hcongr, hlin u _ hu.le, hxu]
      ring
    · have hcu : cap < u := lt_of_not_ge huc
      have hxu : min u cap = cap := min_eq_right hcu.le
      have hxv : min v cap = cap := min_eq_right (hcu.le.trans huv)
      rw [hxu, hxv]
      have havg : (cap + cap) / 2 = cap := by ring
      rw [havg]
      have hint1 : IntervalIntegrable (fun o : ℝ => max 0 (cap - o)) MeasureTheory.volume 0 cap :=
        (continuous_const.max (continuous_const.sub continuous_id)).intervalIntegrable 0 cap
      have hint2 : IntervalIntegrable (fun o : ℝ => max 0 (cap - o)) MeasureTheory.volume cap u :=
        (continuous_const.max (continuous_const.sub continuous_id)).intervalIntegrable cap u
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1 : ∫ o in (0 : ℝ)..cap, max 0 (cap - o) = ∫ o in (0 : ℝ)..cap, (cap - o) := by
        refine intervalIntegral.integral_congr ?_
        intro o ho
        rw [Set.uIcc_of_le hcap.le] at ho
        exact max_eq_right (by linarith [ho.2])
      have h2 : ∫ o in cap..u, max 0 (cap - o) = 0 := by
        have hzero : ∫ o in cap..u, max 0 (cap - o) = ∫ _o in cap..u, (0 : ℝ) := by
          refine intervalIntegral.integral_congr ?_
          intro o ho
          rw [Set.uIcc_of_le hcu.le] at ho
          exact max_eq_left (by linarith [ho.1])
        rw [hzero, intervalIntegral.integral_zero]
      rw [h1, h2, add_zero, hlin cap cap hcap.le]
      ring
  rcases le_total w₁ w₂ with hle | hle
  · rw [min_eq_left hle]
    exact hsym w₁ w₂ hw₁ hw₂ hle
  · rw [min_eq_right hle]
    have hcomm : (x₁ + x₂) / 2 = (min w₂ cap + min w₁ cap) / 2 := by
      dsimp only [x₁, x₂]; ring
    rw [hcomm, mul_comm x₁ x₂]
    exact hsym w₂ w₁ hw₂ hw₁ hle

lemma minimal_cover_cap_ineq (m : ℕ) (next : Equiv.Perm (Fin m))
    (w o : Fin m → ℝ) (cap : ℝ) (ho_sum : (∑ i, o i) = (∑ i, w i) - 1) :
    let x : Fin m → ℝ := fun i => min (w i) cap
    1 + (∑ i, (x i - w i)) ≤ ∑ i, max 0 ((x i + x (next i)) / 2 - o i) := by
  intro x
  have hperm : ∑ i : Fin m, x (next i) = ∑ i : Fin m, x i :=
    Equiv.sum_comp next x
  have hstep : ∑ i : Fin m, ((x i + x (next i)) / 2 - o i) ≤
      ∑ i : Fin m, max 0 ((x i + x (next i)) / 2 - o i) :=
    Finset.sum_le_sum (fun i _ => le_max_right 0 _)
  have hsum : ∑ i : Fin m, ((x i + x (next i)) / 2 - o i) = 1 + ∑ i : Fin m, (x i - w i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have havg : ∑ i : Fin m, (x i + x (next i)) / 2 = ∑ i : Fin m, x i := by
      calc ∑ i : Fin m, (x i + x (next i)) / 2
          = (∑ i : Fin m, (x i + x (next i))) / 2 := (Finset.sum_div _ _ _).symm
        _ = ((∑ i : Fin m, x i) + (∑ i : Fin m, x (next i))) / 2 := by rw [Finset.sum_add_distrib]
        _ = ((∑ i : Fin m, x i) + (∑ i : Fin m, x i)) / 2 := by rw [hperm]
        _ = ∑ i : Fin m, x i := by ring
    rw [havg, ho_sum]
    ring
  linarith

noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

lemma rho_periodic (x : ℝ) : rho (x + 1) = rho x := by
  simp only [rho, Int.fract_add_one]

lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + k) = rho x := by
  simp only [rho, Int.fract_add_intCast]

lemma rho_nonneg (x : ℝ) : 0 ≤ rho x :=
  le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

lemma rho_le_abs_sub_int (x : ℝ) (m : ℤ) : rho x ≤ |x - (m : ℝ)| := by
  rcases le_or_gt m ⌊x⌋ with hle | hgt
  · have hm : (m : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hle
    have h1 : Int.fract x ≤ x - (m : ℝ) := by
      rw [Int.fract]
      linarith
    exact (min_le_left _ _).trans (h1.trans (le_abs_self _))
  · have hm : (⌊x⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    have h1 : 1 - Int.fract x ≤ (m : ℝ) - x := by
      rw [Int.fract]
      linarith
    have h2 : (m : ℝ) - x ≤ |x - (m : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact (min_le_right _ _).trans (h1.trans h2)

lemma exists_int_rho_eq (x : ℝ) : ∃ m : ℤ, rho x = |x - (m : ℝ)| := by
  rcases le_total (Int.fract x) (1 - Int.fract x) with hle | hle
  · refine ⟨⌊x⌋, ?_⟩
    rw [rho, min_eq_left hle, ← Int.fract, abs_of_nonneg (Int.fract_nonneg x)]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [rho, min_eq_right hle, Int.fract, Int.cast_add, Int.cast_one]
    have hlt : x - ((⌊x⌋ : ℝ) + 1) ≤ 0 := by linarith [Int.fract_lt_one x, Int.fract_add_floor x]
    rw [abs_of_nonpos hlt]
    ring

lemma rho_le_add_abs_sub (x y : ℝ) : rho x ≤ rho y + |x - y| := by
  obtain ⟨m, hm⟩ := exists_int_rho_eq y
  calc rho x ≤ |x - (m : ℝ)| := rho_le_abs_sub_int x m
    _ = |(x - y) + (y - (m : ℝ))| := by ring_nf
    _ ≤ |x - y| + |y - (m : ℝ)| := abs_add_le _ _
    _ = rho y + |x - y| := by rw [← hm, add_comm]

lemma noGap_subset_cover (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℤ) (c : Fin n → ℕ)
    (hc : ∀ i, 0 < c i) (h : ℝ) :
    {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ ∃ (y d : ℝ), h < d ∧ ∀ x ∈ Set.Ioo y (y + d), ∀ i,
        1 / 20 < rho ((a i : ℝ) * τ + (c i : ℝ) * x)} ⊆
    {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ y : ℝ, ∃ i, rho ((a i : ℝ) * τ + (c i : ℝ) * y) ≤
        1 / 20 + (c i : ℝ) * h / 2} := by
  intro τ ⟨hτ, hno⟩
  refine ⟨hτ, ?_⟩
  intro y₀
  by_contra hall
  have hgt : ∀ i : Fin n, 1 / 20 + (c i : ℝ) * h / 2 < rho ((a i : ℝ) * τ + (c i : ℝ) * y₀) := by
    intro i
    by_contra hle
    exact hall ⟨i, not_lt.mp hle⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let gap : Fin n → ℝ := fun i =>
    (rho ((a i : ℝ) * τ + (c i : ℝ) * y₀) - 1 / 20) / (c i : ℝ) - h / 2
  set δ : ℝ := (Finset.univ.image gap).min' (hne.image gap)
  have hδ_pos : 0 < δ := by
    have hmem := Finset.min'_mem (Finset.univ.image gap) (hne.image gap)
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    dsimp only [δ]
    rw [← hi]
    dsimp only [gap]
    have hci : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (hc i)
    have h1 := hgt i
    have h2 : h / 2 < (rho ((a i : ℝ) * τ + (c i : ℝ) * y₀) - 1 / 20) / (c i : ℝ) := by
      rw [lt_div_iff₀ hci]
      linarith
    linarith
  have hδ_le : ∀ i : Fin n, δ ≤ gap i := fun i =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  apply hno
  refine ⟨y₀ - (h / 2 + δ / 2), h + δ, by linarith, ?_⟩
  intro x hx i
  have hci : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (hc i)
  have hx_dist : |x - y₀| < h / 2 + δ := by
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hlip := rho_le_add_abs_sub ((a i : ℝ) * τ + (c i : ℝ) * y₀) ((a i : ℝ) * τ + (c i : ℝ) * x)
  have hdiff : |((a i : ℝ) * τ + (c i : ℝ) * y₀) - ((a i : ℝ) * τ + (c i : ℝ) * x)| =
      (c i : ℝ) * |x - y₀| := by
    have : ((a i : ℝ) * τ + (c i : ℝ) * y₀) - ((a i : ℝ) * τ + (c i : ℝ) * x) =
        -(c i : ℝ) * (x - y₀) := by ring
    rw [this, abs_mul, abs_neg, abs_of_pos hci]
  rw [hdiff] at hlip
  have hbound : (c i : ℝ) * (h / 2 + δ) ≤ rho ((a i : ℝ) * τ + (c i : ℝ) * y₀) - 1 / 20 := by
    have hle := hδ_le i
    dsimp only [gap] at hle
    have hmul := mul_le_mul_of_nonneg_left
      (show h / 2 + δ ≤ (rho ((a i : ℝ) * τ + (c i : ℝ) * y₀) - 1 / 20) / (c i : ℝ) by linarith)
      hci.le
    rwa [mul_div_cancel₀ _ hci.ne'] at hmul
  have hstrict : (c i : ℝ) * |x - y₀| < (c i : ℝ) * (h / 2 + δ) :=
    mul_lt_mul_of_pos_left hx_dist hci
  linarith

lemma ae_mem_Ioo_of_uIoc {u v : ℝ} (huv : u ≤ v) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict (Set.uIoc u v)), y ∈ Set.Ioo u v := by
  rw [Set.uIoc_of_le huv]
  have h1 : Set.Ioc u v \ Set.Ioo u v ⊆ {v} := fun y hy =>
    le_antisymm hy.1.2 (not_lt.mp (fun h => hy.2 ⟨hy.1.1, h⟩))
  have hzero : MeasureTheory.volume (Set.Ioc u v \ Set.Ioo u v) = 0 :=
    MeasureTheory.measure_mono_null h1 Real.volume_singleton
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.mono (MeasureTheory.compl_mem_ae_iff.mpr hzero) fun y hy hyioc => by
      by_contra hnot
      exact hy ⟨hyioc, hnot⟩)

lemma integral_cos_two_pi_mul (k : ℕ) (hk : 0 < k) (a b : ℝ) :
    ∫ y in a..b, Real.cos (2 * Real.pi * (k : ℝ) * y) =
      (Real.sin (2 * Real.pi * (k : ℝ) * b) - Real.sin (2 * Real.pi * (k : ℝ) * a)) /
        (2 * Real.pi * (k : ℝ)) := by
  have hc : 2 * Real.pi * (k : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * y) / (2 * Real.pi * (k : ℝ)))
        (Real.cos (2 * Real.pi * (k : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * (k : ℝ) * y) (2 * Real.pi * (k : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
    have h2 : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * y))
        (Real.cos (2 * Real.pi * (k : ℝ) * x) * (2 * Real.pi * (k : ℝ))) x :=
      (Real.hasDerivAt_sin _).comp x h1
    have h3 := h2.div_const (2 * Real.pi * (k : ℝ))
    simpa [mul_div_cancel_right₀ _ hc] using h3
  have hint : IntervalIntegrable (fun y : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * y))
      MeasureTheory.volume a b :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

lemma sum_cos_two_pi_div_eq_zero {c k : ℕ} (hc : 0 < c) (hndvd : ¬ c ∣ k) :
    ∑ j ∈ Finset.range c, Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (c : ℝ)) = 0 := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hsin_ne : Real.sin (Real.pi * (k : ℝ) / (c : ℝ)) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    rcases h0 with ⟨m, hm⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hrat : (k : ℝ) / (c : ℝ) = (m : ℝ) := by
      have h1 : Real.pi * ((k : ℝ) / (c : ℝ)) = Real.pi * (m : ℝ) := by
        rw [← mul_div_assoc, ← hm, mul_comm]
      exact mul_left_cancel₀ hpi h1
    have hmul : (k : ℝ) = (c : ℝ) * (m : ℝ) := by
      rw [div_eq_iff hcR.ne'] at hrat
      linarith
    have hm_nn : 0 ≤ m := by
      have : (0 : ℝ) ≤ (m : ℝ) := by
        rw [← hrat]
        positivity
      exact_mod_cast this
    have hZ : (k : ℤ) = (c : ℤ) * m := by exact_mod_cast hmul
    apply hndvd
    refine ⟨m.toNat, ?_⟩
    have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nn
    rw [← hcast] at hZ
    exact_mod_cast hZ
  have htel :
      2 * Real.sin (Real.pi * (k : ℝ) / (c : ℝ)) *
          (∑ j ∈ Finset.range c, Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (c : ℝ))) = 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : ℕ,
        2 * Real.sin (Real.pi * (k : ℝ) / (c : ℝ)) *
            Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (c : ℝ)) =
          Real.sin (Real.pi * (k : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) - 1) / (c : ℝ)) -
          Real.sin (Real.pi * (k : ℝ) * (2 * (j : ℝ) - 1) / (c : ℝ)) := by
      intro j
      set α := Real.pi * (k : ℝ) / (c : ℝ)
      set β := 2 * Real.pi * (k : ℝ) * (j : ℝ) / (c : ℝ)
      have h1 : Real.pi * (k : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) - 1) / (c : ℝ) = β + α := by
        dsimp only [α, β]; push_cast; ring
      have h2 : Real.pi * (k : ℝ) * (2 * (j : ℝ) - 1) / (c : ℝ) = β - α := by
        dsimp only [α, β]; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun j => Real.sin (Real.pi * (k : ℝ) * (2 * (j : ℝ) - 1) / (c : ℝ)))]
    have hlast : Real.pi * (k : ℝ) * (2 * (c : ℝ) - 1) / (c : ℝ) =
        -(Real.pi * (k : ℝ) / (c : ℝ)) + (k : ℝ) * (2 * Real.pi) := by
      field_simp [hcR.ne']
      ring
    have hfirst : Real.pi * (k : ℝ) * (2 * ((0 : ℕ) : ℝ) - 1) / (c : ℝ) =
        -(Real.pi * (k : ℝ) / (c : ℝ)) := by
      push_cast; ring
    rw [hlast, hfirst, Real.sin_add_nat_mul_two_pi, sub_self]
  have h2ne : 2 * Real.sin (Real.pi * (k : ℝ) / (c : ℝ)) ≠ 0 :=
    mul_ne_zero (by norm_num) hsin_ne
  exact (mul_eq_zero.mp htel).resolve_left h2ne

lemma indicator_arc_integrable_and_eq_sum {c : ℕ} {δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    IntervalIntegrable (fun y => if rho ((c : ℝ) * y) ≤ δ then g y else 0)
      MeasureTheory.volume 0 1 ∧
    ∫ y in (0 : ℝ)..1, (if rho ((c : ℝ) * y) ≤ δ then g y else 0) =
      ∑ j ∈ Finset.range c,
        ∫ y in ((j : ℝ) - δ) / (c : ℝ)..((j : ℝ) + δ) / (c : ℝ), g y := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  let f : ℝ → ℝ := fun y => if rho ((c : ℝ) * y) ≤ δ then g y else 0
  have hf_per : Function.Periodic f 1 := by
    intro y
    dsimp only [f]
    have hmul : (c : ℝ) * (y + 1) = (c : ℝ) * y + ((c : ℤ) : ℝ) := by push_cast; ring
    rw [hmul, rho_add_int, hg_per y]
  have hsplit : ∀ m : ℕ, m ≤ c →
      IntervalIntegrable f MeasureTheory.volume (-δ / (c : ℝ)) (((m : ℝ) - δ) / (c : ℝ)) ∧
      ∫ y in (-δ / (c : ℝ))..((m : ℝ) - δ) / (c : ℝ), f y =
        ∑ j ∈ Finset.range m,
          ∫ y in ((j : ℝ) - δ) / (c : ℝ)..((j : ℝ) + δ) / (c : ℝ), g y := by
    intro m hm
    induction m with
    | zero =>
      simp [neg_div]
    | succ k ih =>
      obtain ⟨ih_int, ih_eq⟩ := ih (by omega)
      have ha_eq : ((k : ℝ) - δ) / (c : ℝ) ≤ ((k : ℝ) + δ) / (c : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hcR.le
      have hb_eq : ((k : ℝ) + δ) / (c : ℝ) ≤ (((k + 1 : ℕ) : ℝ) - δ) / (c : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hcR.le
        push_cast; linarith
      have hpiece1 : ∀ y ∈ Set.Ioo (((k : ℝ) - δ) / (c : ℝ)) (((k : ℝ) + δ) / (c : ℝ)),
          f y = g y := by
        intro y hy
        dsimp only [f]
        have hcy1 : (k : ℝ) - δ < (c : ℝ) * y := by
          have := (div_lt_iff₀ hcR).mp hy.1; linarith
        have hcy2 : (c : ℝ) * y < (k : ℝ) + δ := by
          have := (lt_div_iff₀ hcR).mp hy.2; linarith
        have hrho : rho ((c : ℝ) * y) ≤ δ := by
          have h1 := rho_le_abs_sub_int ((c : ℝ) * y) (k : ℤ)
          have h2 : |(c : ℝ) * y - ((k : ℤ) : ℝ)| ≤ δ := by
            push_cast; rw [abs_le]; constructor <;> linarith
          exact h1.trans h2
        simp only [hrho, ↓reduceIte]
      have hpiece2 : ∀ y ∈ Set.Ioo (((k : ℝ) + δ) / (c : ℝ)) ((((k + 1 : ℕ) : ℝ) - δ) / (c : ℝ)),
          f y = 0 := by
        intro y hy
        dsimp only [f]
        have hcy1 : (k : ℝ) + δ < (c : ℝ) * y := by
          have := (div_lt_iff₀ hcR).mp hy.1; linarith
        have hcy2 : (c : ℝ) * y < (k : ℝ) + 1 - δ := by
          have := (lt_div_iff₀ hcR).mp hy.2; push_cast at this; linarith
        have hnot : ¬ rho ((c : ℝ) * y) ≤ δ := by
          intro hle
          obtain ⟨m, hm⟩ := exists_int_rho_eq ((c : ℝ) * y)
          rw [hm] at hle
          have h1 : (m : ℝ) - δ ≤ (c : ℝ) * y ∧ (c : ℝ) * y ≤ (m : ℝ) + δ := by
            rw [abs_le] at hle; constructor <;> linarith
          rcases le_or_gt m (k : ℤ) with hmk | hmk
          · have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
            linarith
          · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmk
            linarith
        simp only [hnot, ↓reduceIte]
      have hae1 : f =ᵐ[MeasureTheory.volume.restrict (Set.uIoc (((k : ℝ) - δ) / (c : ℝ)) (((k : ℝ) + δ) / (c : ℝ)))] g := by
        filter_upwards [ae_mem_Ioo_of_uIoc ha_eq] with y hy
        exact hpiece1 y hy
      have hae2 : f =ᵐ[MeasureTheory.volume.restrict (Set.uIoc (((k : ℝ) + δ) / (c : ℝ)) ((((k + 1 : ℕ) : ℝ) - δ) / (c : ℝ)))] (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_mem_Ioo_of_uIoc hb_eq] with y hy
        exact hpiece2 y hy
      have hint1 : IntervalIntegrable f MeasureTheory.volume
          (((k : ℝ) - δ) / (c : ℝ)) (((k : ℝ) + δ) / (c : ℝ)) :=
        (hg_cont.intervalIntegrable _ _).congr_ae hae1.symm
      have hint2 : IntervalIntegrable f MeasureTheory.volume
          (((k : ℝ) + δ) / (c : ℝ)) ((((k + 1 : ℕ) : ℝ) - δ) / (c : ℝ)) :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae2.symm
      have heq1 : ∫ y in (((k : ℝ) - δ) / (c : ℝ))..(((k : ℝ) + δ) / (c : ℝ)), f y =
          ∫ y in (((k : ℝ) - δ) / (c : ℝ))..(((k : ℝ) + δ) / (c : ℝ)), g y :=
        intervalIntegral.integral_congr_ae_restrict hae1
      have heq2 : ∫ y in (((k : ℝ) + δ) / (c : ℝ))..((((k + 1 : ℕ) : ℝ) - δ) / (c : ℝ)), f y = 0 := by
        rw [intervalIntegral.integral_congr_ae_restrict hae2, intervalIntegral.integral_zero]
      constructor
      · exact (ih_int.trans hint1).trans hint2
      · rw [Finset.sum_range_succ, ← ih_eq, ← heq1]
        calc ∫ y in (-δ / (c : ℝ))..(((k + 1 : ℕ) : ℝ) - δ) / (c : ℝ), f y
            = (∫ y in (-δ / (c : ℝ))..(((k : ℝ) + δ) / (c : ℝ)), f y) +
                ∫ y in (((k : ℝ) + δ) / (c : ℝ))..((((k + 1 : ℕ) : ℝ) - δ) / (c : ℝ)), f y :=
              (intervalIntegral.integral_add_adjacent_intervals (ih_int.trans hint1) hint2).symm
          _ = (∫ y in (-δ / (c : ℝ))..(((k : ℝ) - δ) / (c : ℝ)), f y) +
                ∫ y in (((k : ℝ) - δ) / (c : ℝ))..(((k : ℝ) + δ) / (c : ℝ)), f y := by
              rw [heq2, add_zero,
                ← intervalIntegral.integral_add_adjacent_intervals ih_int hint1]
  obtain ⟨hint_shift, heq_shift⟩ := hsplit c le_rfl
  have htop : ((c : ℝ) - δ) / (c : ℝ) = -δ / (c : ℝ) + 1 := by
    field_simp [hcR.ne']
    ring
  rw [htop] at hint_shift heq_shift
  have hshift_eq : ∫ y in (0 : ℝ)..1, f y = ∫ y in (-δ / (c : ℝ))..(-δ / (c : ℝ) + 1), f y := by
    have h1 := hf_per.intervalIntegral_add_eq (-δ / (c : ℝ)) 0
    simpa using h1.symm
  have hint01 : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    have h1 : IntervalIntegrable f MeasureTheory.volume (-δ / (c : ℝ) + 1) (-δ / (c : ℝ) + 2) := by
      have h2 := hint_shift.comp_add_right (-1)
      have hfun : (fun x => f (x + -1)) = f := funext (fun x => by
        have := hf_per (x - 1)
        simpa [sub_eq_add_neg] using this.symm)
      have hsub1 : -δ / (c : ℝ) - -1 = -δ / (c : ℝ) + 1 := by ring
      have hsub2 : -δ / (c : ℝ) + 1 - -1 = -δ / (c : ℝ) + 2 := by ring
      rwa [hfun, hsub1, hsub2] at h2
    have h2 := hint_shift.trans h1
    have hlo : -δ / (c : ℝ) ≤ 0 := by
      have : 0 ≤ δ / (c : ℝ) := div_nonneg hδ0.le hcR.le
      linarith [neg_div (c : ℝ) δ]
    have hhi : (1 : ℝ) ≤ -δ / (c : ℝ) + 2 := by
      have : δ / (c : ℝ) ≤ 1 := by
        rw [div_le_one hcR]
        have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        linarith
      linarith [neg_div (c : ℝ) δ]
    exact h2.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hlo, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hhi⟩)))
  exact ⟨hint01, hshift_eq.trans heq_shift⟩

lemma indicator_arc_integral_const {c : ℕ} {δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ∫ y in (0 : ℝ)..1, (if rho ((c : ℝ) * y) ≤ δ then (1 : ℝ) else 0) = 2 * δ := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  rw [(indicator_arc_integrable_and_eq_sum hc hδ0 hδ1 continuous_const (fun _ => rfl)).2]
  have hterm : ∀ j : ℕ,
      ∫ _y in ((j : ℝ) - δ) / (c : ℝ)..((j : ℝ) + δ) / (c : ℝ), (1 : ℝ) = 2 * δ / (c : ℝ) := by
    intro j
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hcR.ne']

lemma indicator_arc_integral_cos_eq_zero {c k : ℕ} {δ : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hndvd : ¬ c ∣ k) :
    ∫ y in (0 : ℝ)..1, (if rho ((c : ℝ) * y) ≤ δ then Real.cos (2 * Real.pi * (k : ℝ) * y) else 0) = 0 := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hper : Function.Periodic (fun y : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * y)) 1 := by
    intro y
    dsimp only
    have : 2 * Real.pi * (k : ℝ) * (y + 1) = 2 * Real.pi * (k : ℝ) * y + (k : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  have hcont : Continuous (fun y : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * y)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [(indicator_arc_integrable_and_eq_sum hc hδ0 hδ1 hcont hper).2]
  have hterm : ∀ j : ℕ,
      ∫ y in ((j : ℝ) - δ) / (c : ℝ)..((j : ℝ) + δ) / (c : ℝ),
          Real.cos (2 * Real.pi * (k : ℝ) * y) =
        (Real.sin (2 * Real.pi * (k : ℝ) * δ / (c : ℝ)) / (Real.pi * (k : ℝ))) *
          Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (c : ℝ)) := by
    intro j
    rw [integral_cos_two_pi_mul k hk]
    set u := 2 * Real.pi * (k : ℝ) * (j : ℝ) / (c : ℝ)
    set v := 2 * Real.pi * (k : ℝ) * δ / (c : ℝ)
    have h1 : 2 * Real.pi * (k : ℝ) * (((j : ℝ) + δ) / (c : ℝ)) = u + v := by
      dsimp only [u, v]; ring
    have h2 : 2 * Real.pi * (k : ℝ) * (((j : ℝ) - δ) / (c : ℝ)) = u - v := by
      dsimp only [u, v]; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    have hpk : Real.pi * (k : ℝ) ≠ 0 := by positivity
    field_simp [hpk]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_cos_two_pi_div_eq_zero hc hndvd, mul_zero]

lemma one_sub_cos_le_of_rho_le {c : ℕ} {δ y : ℝ} (hδ0 : 0 ≤ δ) (h : rho ((c : ℝ) * y) ≤ δ) :
    1 - Real.cos (2 * Real.pi * (c : ℝ) * y) ≤ 2 * (Real.pi * δ) ^ 2 := by
  have _ := hδ0
  obtain ⟨m, hm⟩ := exists_int_rho_eq ((c : ℝ) * y)
  have habs : |(c : ℝ) * y - (m : ℝ)| ≤ δ := hm ▸ h
  set θ : ℝ := 2 * Real.pi * ((c : ℝ) * y - (m : ℝ))
  have hcos : Real.cos (2 * Real.pi * (c : ℝ) * y) = Real.cos θ := by
    have : 2 * Real.pi * (c : ℝ) * y = θ + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [θ]; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [hcos]
  have htrig : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h2
    linarith
  rw [htrig]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hθ2 : |θ / 2| ≤ Real.pi * δ := by
    have h1 : θ / 2 = Real.pi * ((c : ℝ) * y - (m : ℝ)) := by dsimp only [θ]; ring
    rw [h1, abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left habs Real.pi_pos.le
  have hsq_le : Real.sin (θ / 2) ^ 2 ≤ (Real.pi * δ) ^ 2 := by
    have h1 : |Real.sin (θ / 2)| ≤ Real.pi * δ := hsin.trans hθ2
    nlinarith [sq_abs (Real.sin (θ / 2)), abs_nonneg (Real.sin (θ / 2)),
      mul_nonneg Real.pi_pos.le hδ0]
  linarith

lemma integral_cos_two_pi_zero_one (k : ℕ) (hk : 0 < k) :
    ∫ y in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * y) = 0 := by
  rw [integral_cos_two_pi_mul k hk 0 1, mul_one, mul_zero, Real.sin_zero, sub_zero]
  have h1 : 2 * Real.pi * (k : ℝ) = 0 + (k : ℝ) * (2 * Real.pi) := by ring
  rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_zero, zero_div]

lemma exists_uncovered_of_weighted_sum_lt {n : ℕ} (S : Finset (Fin n))
    (c : Fin n → ℕ) (hc : ∀ i, 0 < c i) (δ : Fin n → ℝ)
    (hδ0 : ∀ i, 0 < δ i) (hδ1 : ∀ i, δ i < 1 / 2)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_per : Function.Periodic g 1)
    (hg_nn : ∀ y, 0 ≤ g y) (hg_int : ∫ y in (0 : ℝ)..1, g y = 1)
    (hsum_lt : ∑ i ∈ S, ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) < 1) :
    ∃ y : ℝ, ∀ i ∈ S, δ i < rho ((c i : ℝ) * y) := by
  by_contra hcov
  have hall : ∀ y : ℝ, ∃ i ∈ S, rho ((c i : ℝ) * y) ≤ δ i := by
    intro y
    by_contra hno
    apply hcov
    exact ⟨y, fun i hi => not_le.mp (fun hle => hno ⟨i, hi, hle⟩)⟩
  have hpt : ∀ y : ℝ, g y ≤ ∑ i ∈ S, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) := by
    intro y
    obtain ⟨i, hiS, hi⟩ := hall y
    have hnn : ∀ j ∈ S, 0 ≤ (if rho ((c j : ℝ) * y) ≤ δ j then g y else 0) := by
      intro j _
      split_ifs
      · exact hg_nn y
      · exact le_rfl
    have hle := Finset.single_le_sum hnn hiS
    simpa [hi] using hle
  have hint_i : ∀ i ∈ S,
      IntervalIntegrable (fun y => if rho ((c i : ℝ) * y) ≤ δ i then g y else 0)
        MeasureTheory.volume 0 1 :=
    fun i _ => (indicator_arc_integrable_and_eq_sum (hc i) (hδ0 i) (hδ1 i) hg_cont hg_per).1
  have hint_sum : IntervalIntegrable
      (fun y => ∑ i ∈ S, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0))
      MeasureTheory.volume 0 1 := by
    have h := IntervalIntegrable.sum S hint_i
    have hfun : (∑ i ∈ S, fun y => if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) =
        (fun y => ∑ i ∈ S, if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) := by
      funext y; simp [Finset.sum_apply]
    rwa [hfun] at h
  have hmono : ∫ y in (0 : ℝ)..1, g y ≤
      ∫ y in (0 : ℝ)..1, (∑ i ∈ S, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0)) :=
    intervalIntegral.integral_mono_on (by norm_num) (hg_cont.intervalIntegrable 0 1) hint_sum
      (fun y _ => hpt y)
  rw [hg_int, intervalIntegral.integral_finsetSum hint_i] at hmono
  linarith

lemma same_slope_not_cover {n : ℕ} (hn1 : 1 ≤ n) (hn11 : n ≤ 11)
    (c : Fin n → ℕ) (hc : ∀ i, 0 < c i) (S : Finset (Fin n)) :
    let K : ℕ := ∑ i, c i
    let h : ℝ := if n = 11 then 1 / (40 * (K : ℝ)) else 1 / (20 * (K : ℝ))
    ∃ y : ℝ, ∀ i ∈ S, 1 / 20 + (c i : ℝ) * h / 2 < rho ((c i : ℝ) * y) := by
  intro K h
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have h1 : 0 < K := by
      have h0 : 0 < c ⟨0, by omega⟩ := hc ⟨0, by omega⟩
      have hle : c ⟨0, by omega⟩ ≤ K :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    exact Nat.cast_pos.mpr h1
  have hh_pos : 0 < h := by
    dsimp only [h]; split_ifs <;> positivity
  have hKh_le : (K : ℝ) * h ≤ if n = 11 then 1 / 40 else 1 / 20 := by
    dsimp only [h]
    split_ifs <;> field_simp [hK_pos.ne'] <;> norm_num
  set δ : Fin n → ℝ := fun i => 1 / 20 + (c i : ℝ) * h / 2
  have hδ0 : ∀ i, 0 < δ i := fun i => by
    dsimp only [δ]
    have : 0 ≤ (c i : ℝ) * h / 2 := by positivity
    linarith
  have hδ1 : ∀ i, δ i < 1 / 2 := fun i => by
    dsimp only [δ]
    have hci_le : (c i : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h1 : (c i : ℝ) * h ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_right hci_le hh_pos.le
    have h2 : (K : ℝ) * h ≤ 1 / 20 := by
      have := hKh_le
      split_ifs at this <;> linarith
    linarith
  have hS_sum : ∀ T : Finset (Fin n), ∑ i ∈ T, 2 * δ i ≤ (T.card : ℝ) / 10 + (K : ℝ) * h := by
    intro T
    have hrew : ∑ i ∈ T, 2 * δ i = (T.card : ℝ) / 10 + (∑ i ∈ T, (c i : ℝ)) * h := by
      calc ∑ i ∈ T, 2 * δ i = ∑ i ∈ T, ((1 / 10 : ℝ) + (c i : ℝ) * h) :=
            Finset.sum_congr rfl (fun i _ => by dsimp only [δ]; ring)
        _ = (∑ _i ∈ T, (1 / 10 : ℝ)) + ∑ i ∈ T, (c i : ℝ) * h := Finset.sum_add_distrib
        _ = (T.card : ℝ) / 10 + (∑ i ∈ T, (c i : ℝ)) * h := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
            ring
    rw [hrew]
    have hle : ∑ i ∈ T, (c i : ℝ) ≤ (K : ℝ) := by
      have hnat : ∑ i ∈ T, c i ≤ K :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      exact_mod_cast hnat
    have := mul_le_mul_of_nonneg_right hle hh_pos.le
    linarith
  have hcard_le10 : ∀ T : Finset (Fin n), T.card ≤ 10 →
      ∃ y : ℝ, ∀ i ∈ T, δ i < rho ((c i : ℝ) * y) := by
    intro T hT10
    by_cases hT9 : T.card ≤ 9
    · refine exists_uncovered_of_weighted_sum_lt T c hc δ hδ0 hδ1 (fun _ => 1)
        continuous_const (fun _ => rfl) (fun _ => zero_le_one) (by simp) ?_
      have hsum : ∑ i ∈ T, ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then (1 : ℝ) else 0) =
          ∑ i ∈ T, 2 * δ i :=
        Finset.sum_congr rfl (fun i _ => indicator_arc_integral_const (hc i) (hδ0 i) (hδ1 i))
      rw [hsum]
      have h1 := hS_sum T
      have h2 : (T.card : ℝ) ≤ 9 := by exact_mod_cast hT9
      have h3 : (K : ℝ) * h ≤ 1 / 20 := by
        have := hKh_le; split_ifs at this <;> linarith
      linarith
    · have hT_eq10 : T.card = 10 := by omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₁, hi₁T, hi₁_min⟩ := Finset.exists_min_image T c hTne
      have hci1_le : 10 * c i₁ ≤ K := by
        have h1 : ∑ _i ∈ T, c i₁ ≤ ∑ i ∈ T, c i := Finset.sum_le_sum (fun i hi => hi₁_min i hi)
        have h2 : ∑ i ∈ T, c i ≤ K := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        simp only [Finset.sum_const, hT_eq10, smul_eq_mul] at h1
        omega
      have hδi1_le : δ i₁ ≤ 21 / 400 := by
        dsimp only [δ]
        have h1 : (c i₁ : ℝ) ≤ (K : ℝ) / 10 := by
          have : 10 * (c i₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hci1_le
          linarith
        have h2 : (K : ℝ) * h ≤ 1 / 20 := by
          have := hKh_le; split_ifs at this <;> linarith
        have h3 : (c i₁ : ℝ) * h ≤ ((K : ℝ) / 10) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
        linarith
      let g : ℝ → ℝ := fun y => 1 - Real.cos (2 * Real.pi * (c i₁ : ℝ) * y)
      have hg_cont : Continuous g :=
        continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      have hg_per : Function.Periodic g 1 := fun y => by
        dsimp only [g]
        have : 2 * Real.pi * (c i₁ : ℝ) * (y + 1) =
            2 * Real.pi * (c i₁ : ℝ) * y + (c i₁ : ℝ) * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_nat_mul_two_pi]
      have hg_nn : ∀ y, 0 ≤ g y := fun y => by
        dsimp only [g]; linarith [Real.cos_le_one (2 * Real.pi * (c i₁ : ℝ) * y)]
      have hg_int : ∫ y in (0 : ℝ)..1, g y = 1 := by
        dsimp only [g]
        have hcos_int : IntervalIntegrable (fun y : ℝ => Real.cos (2 * Real.pi * (c i₁ : ℝ) * y))
            MeasureTheory.volume 0 1 :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_sub intervalIntegrable_const hcos_int,
          intervalIntegral.integral_const, smul_eq_mul, integral_cos_two_pi_zero_one (c i₁) (hc i₁)]
        norm_num
      refine exists_uncovered_of_weighted_sum_lt T c hc δ hδ0 hδ1 g hg_cont hg_per hg_nn hg_int ?_
      have hterm_le : ∀ i ∈ T,
          ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) ≤
            if i = i₁ then 2 * δ i₁ * (2 * (Real.pi * δ i₁) ^ 2) else 2 * δ i := by
        intro i hiT
        have hint_i := (indicator_arc_integrable_and_eq_sum (hc i) (hδ0 i) (hδ1 i) hg_cont hg_per).1
        by_cases hci : c i = c i₁
        · have hpt_le : ∀ y : ℝ,
              (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) ≤
              (if rho ((c i : ℝ) * y) ≤ δ i then 2 * (Real.pi * δ i) ^ 2 else 0) := by
            intro y
            split_ifs with hle
            · dsimp only [g]
              rw [← hci]
              exact one_sub_cos_le_of_rho_le (hδ0 i).le hle
            · exact le_rfl
          have hint_rhs : IntervalIntegrable
              (fun y : ℝ => if rho ((c i : ℝ) * y) ≤ δ i then 2 * (Real.pi * δ i) ^ 2 else 0)
              MeasureTheory.volume 0 1 :=
            (indicator_arc_integrable_and_eq_sum (hc i) (hδ0 i) (hδ1 i)
              continuous_const (fun _ => rfl)).1
          have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_i hint_rhs (fun y _ => hpt_le y)
          have hrhs : ∫ y in (0 : ℝ)..1,
              (if rho ((c i : ℝ) * y) ≤ δ i then 2 * (Real.pi * δ i) ^ 2 else 0) =
              2 * δ i * (2 * (Real.pi * δ i) ^ 2) := by
            have hfun : (fun y : ℝ => if rho ((c i : ℝ) * y) ≤ δ i then 2 * (Real.pi * δ i) ^ 2 else 0) =
                (fun y : ℝ => (2 * (Real.pi * δ i) ^ 2) * (if rho ((c i : ℝ) * y) ≤ δ i then (1 : ℝ) else 0)) := by
              funext y; split_ifs <;> ring
            rw [hfun, intervalIntegral.integral_const_mul,
              indicator_arc_integral_const (hc i) (hδ0 i) (hδ1 i)]
            ring
          rw [hrhs] at hmono
          split_ifs with hieq
          · subst hieq; exact hmono
          · have hδ_eq : δ i = δ i₁ := by dsimp only [δ]; rw [hci]
            have hpi : Real.pi < 3.15 := Real.pi_lt_d2
            have hpi0 : 0 < Real.pi := Real.pi_pos
            have hsq : 2 * (Real.pi * δ i) ^ 2 ≤ 1 := by
              rw [hδ_eq]
              have h0 : 0 < Real.pi * δ i₁ := mul_pos hpi0 (hδ0 i₁)
              have h1 : Real.pi * δ i₁ ≤ 3.15 * (21 / 400) := by nlinarith only [hpi, hpi0, hδi1_le, hδ0 i₁]
              nlinarith only [h0, h1]
            have hle1 : 2 * δ i * (2 * (Real.pi * δ i) ^ 2) ≤ 2 * δ i := by
              nlinarith [hδ0 i]
            exact hmono.trans hle1
        · have hgt : c i₁ < c i := lt_of_le_of_ne (hi₁_min i hiT) (Ne.symm hci)
          have hndvd : ¬ c i ∣ c i₁ := fun hdvd =>
            not_le.mpr hgt (Nat.le_of_dvd (hc i₁) hdvd)
          have hne : i ≠ i₁ := fun heq => hci (congrArg c heq)
          simp only [hne, ↓reduceIte]
          have hfun : (fun y : ℝ => if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) =
              (fun y : ℝ => (if rho ((c i : ℝ) * y) ≤ δ i then (1 : ℝ) else 0) -
                (if rho ((c i : ℝ) * y) ≤ δ i then Real.cos (2 * Real.pi * (c i₁ : ℝ) * y) else 0)) := by
            funext y; dsimp only [g]; split_ifs <;> ring
          have hint1 : IntervalIntegrable
              (fun y : ℝ => if rho ((c i : ℝ) * y) ≤ δ i then (1 : ℝ) else 0)
              MeasureTheory.volume 0 1 :=
            (indicator_arc_integrable_and_eq_sum (hc i) (hδ0 i) (hδ1 i)
              continuous_const (fun _ => rfl)).1
          have hint2 : IntervalIntegrable
              (fun y : ℝ => if rho ((c i : ℝ) * y) ≤ δ i then Real.cos (2 * Real.pi * (c i₁ : ℝ) * y) else 0)
              MeasureTheory.volume 0 1 :=
            (indicator_arc_integrable_and_eq_sum (hc i) (hδ0 i) (hδ1 i)
              (Real.continuous_cos.comp (continuous_const.mul continuous_id))
              (fun y => by
                dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
                have : 2 * Real.pi * (c i₁ : ℝ) * (y + 1) =
                    2 * Real.pi * (c i₁ : ℝ) * y + (c i₁ : ℝ) * (2 * Real.pi) := by ring
                rw [this, Real.cos_add_nat_mul_two_pi])).1
          rw [hfun, intervalIntegral.integral_sub hint1 hint2,
            indicator_arc_integral_const (hc i) (hδ0 i) (hδ1 i),
            indicator_arc_integral_cos_eq_zero (hc i) (hc i₁) (hδ0 i) (hδ1 i) hndvd, sub_zero]
      have hsum_le :
          ∑ i ∈ T, ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) ≤
            (∑ i ∈ T, 2 * δ i) - 2 * δ i₁ + 2 * δ i₁ * (2 * (Real.pi * δ i₁) ^ 2) := by
        calc ∑ i ∈ T, ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0)
            ≤ ∑ i ∈ T, (if i = i₁ then 2 * δ i₁ * (2 * (Real.pi * δ i₁) ^ 2) else 2 * δ i) :=
              Finset.sum_le_sum hterm_le
          _ = 2 * δ i₁ * (2 * (Real.pi * δ i₁) ^ 2) + ∑ i ∈ T.erase i₁, 2 * δ i := by
              rw [← Finset.add_sum_erase _ _ hi₁T]
              simp only [↓reduceIte]
              congr 1
              refine Finset.sum_congr rfl (fun i hi => by
                have hne : i ≠ i₁ := (Finset.mem_erase.mp hi).1
                simp only [hne, ↓reduceIte])
          _ = (∑ i ∈ T, 2 * δ i) - 2 * δ i₁ + 2 * δ i₁ * (2 * (Real.pi * δ i₁) ^ 2) := by
              rw [← Finset.add_sum_erase _ _ hi₁T]; ring
      have h1 := hS_sum T
      rw [hT_eq10] at h1
      have hKh : (K : ℝ) * h ≤ 1 / 20 := by
        have := hKh_le; split_ifs at this <;> linarith
      have hδi1_ge : 1 / 20 ≤ δ i₁ := by
        dsimp only [δ]
        have : 0 ≤ (c i₁ : ℝ) * h / 2 := by positivity
        linarith
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi0 : 0 < Real.pi := Real.pi_pos
      have hsmall : 2 * δ i₁ * (2 * (Real.pi * δ i₁) ^ 2) < 1 / 100 := by
        have h0 : 0 < Real.pi * δ i₁ := mul_pos hpi0 (hδ0 i₁)
        have h1' : Real.pi * δ i₁ < 3.15 * (21 / 400) := by nlinarith only [hpi, hpi0, hδi1_le, hδ0 i₁]
        have h2' : (Real.pi * δ i₁) ^ 2 < (3.15 * (21 / 400)) ^ 2 := by nlinarith only [h0, h1']
        nlinarith only [hδi1_le, hδ0 i₁, h2']
      push_cast at h1
      linarith
  by_cases hS10 : S.card ≤ 10
  · exact hcard_le10 S hS10
  · have hS11 : S.card = 11 := by
      have : S.card ≤ n := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
      omega
    have hn_eq11 : n = 11 := by
      have : S.card ≤ n := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
      omega
    have hKh_eq : (K : ℝ) * h = 1 / 40 := by
      simp only [h, hn_eq11, ↓reduceIte]
      field_simp [hK_pos.ne']
    by_cases hdup : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ c i = c j
    · rcases hdup with ⟨i, hiS, j, hjS, hij, hcij⟩
      have hcard_er : (S.erase j).card ≤ 10 := by
        rw [Finset.card_erase_of_mem hjS, hS11]
      obtain ⟨y, hy⟩ := hcard_le10 (S.erase j) hcard_er
      refine ⟨y, ?_⟩
      intro k hkS
      by_cases hkj : k = j
      · subst hkj
        have hi_er : i ∈ S.erase k := Finset.mem_erase.mpr ⟨hij, hiS⟩
        have h1 := hy i hi_er
        dsimp only [δ] at h1 ⊢
        rwa [hcij] at h1
      · exact hy k (Finset.mem_erase.mpr ⟨hkj, hkS⟩)
    · have hc_inj : ∀ i ∈ S, ∀ j ∈ S, c i = c j → i = j := by
        intro i hi j hj hceq
        by_contra hne
        exact hdup ⟨i, hi, j, hj, hne, hceq⟩
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₁, hi₁S, hi₁_min⟩ := Finset.exists_min_image S c hSne
      have hS1ne : (S.erase i₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi₁S, hS11]
        omega
      obtain ⟨i₂, hi₂S1, hi₂_min⟩ := Finset.exists_min_image (S.erase i₁) c hS1ne
      have hi₂S : i₂ ∈ S := (Finset.mem_erase.mp hi₂S1).2
      have hi₂_ne1 : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂S1).1
      have hc1_lt_c2 : c i₁ < c i₂ :=
        lt_of_le_of_ne (hi₁_min i₂ hi₂S) (fun h => hi₂_ne1 (hc_inj i₂ hi₂S i₁ hi₁S h.symm))
      have hc1_le : 11 * c i₁ ≤ K := by
        have h1 : ∑ _i ∈ S, c i₁ ≤ ∑ i ∈ S, c i := Finset.sum_le_sum (fun i hi => hi₁_min i hi)
        have h2 : ∑ i ∈ S, c i ≤ K := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        simp only [Finset.sum_const, hS11, smul_eq_mul] at h1
        omega
      have hc2_le : 10 * c i₂ ≤ K := by
        have h1 : ∑ _i ∈ S.erase i₁, c i₂ ≤ ∑ i ∈ S.erase i₁, c i :=
          Finset.sum_le_sum (fun i hi => hi₂_min i hi)
        have h2 : ∑ i ∈ S.erase i₁, c i ≤ K :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        rw [Finset.sum_const, Finset.card_erase_of_mem hi₁S, hS11, smul_eq_mul] at h1
        omega
      have hδ1_le : δ i₁ ≤ 45 / 880 := by
        dsimp only [δ]
        have h1 : 11 * (c i₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hc1_le
        have h2 : (c i₁ : ℝ) * h ≤ ((K : ℝ) / 11) * h :=
          mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
        linarith
      have hδ2_le : δ i₂ ≤ 41 / 800 := by
        dsimp only [δ]
        have h1 : 10 * (c i₂ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hc2_le
        have h2 : (c i₂ : ℝ) * h ≤ ((K : ℝ) / 10) * h :=
          mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
        linarith
      let g : ℝ → ℝ := fun y =>
        (1 - Real.cos (2 * Real.pi * (c i₁ : ℝ) * y)) *
        (1 - Real.cos (2 * Real.pi * (c i₂ : ℝ) * y))
      have hg_expand : ∀ y : ℝ, g y =
          1 - Real.cos (2 * Real.pi * (c i₁ : ℝ) * y)
            - Real.cos (2 * Real.pi * (c i₂ : ℝ) * y)
            + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((c i₂ - c i₁ : ℕ) : ℝ) * y)
            + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((c i₂ + c i₁ : ℕ) : ℝ) * y) := by
        intro y
        dsimp only [g]
        have hsub : ((c i₂ - c i₁ : ℕ) : ℝ) = (c i₂ : ℝ) - (c i₁ : ℝ) :=
          Nat.cast_sub hc1_lt_c2.le
        have hadd : ((c i₂ + c i₁ : ℕ) : ℝ) = (c i₂ : ℝ) + (c i₁ : ℝ) := Nat.cast_add _ _
        rw [hsub, hadd]
        set α := 2 * Real.pi * (c i₂ : ℝ) * y
        set β := 2 * Real.pi * (c i₁ : ℝ) * y
        have h1 : 2 * Real.pi * ((c i₂ : ℝ) - (c i₁ : ℝ)) * y = α - β := by dsimp only [α, β]; ring
        have h2 : 2 * Real.pi * ((c i₂ : ℝ) + (c i₁ : ℝ)) * y = α + β := by dsimp only [α, β]; ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]
        ring
      have hg_cont : Continuous g :=
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      have hg_per : Function.Periodic g 1 := fun y => by
        dsimp only [g]
        have h1 : 2 * Real.pi * (c i₁ : ℝ) * (y + 1) =
            2 * Real.pi * (c i₁ : ℝ) * y + (c i₁ : ℝ) * (2 * Real.pi) := by ring
        have h2 : 2 * Real.pi * (c i₂ : ℝ) * (y + 1) =
            2 * Real.pi * (c i₂ : ℝ) * y + (c i₂ : ℝ) * (2 * Real.pi) := by ring
        rw [h1, h2, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
      have hg_nn : ∀ y, 0 ≤ g y := fun y =>
        mul_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * (c i₁ : ℝ) * y)])
          (by linarith [Real.cos_le_one (2 * Real.pi * (c i₂ : ℝ) * y)])
      have hg_int : ∫ y in (0 : ℝ)..1, g y = 1 := by
        have hfun : g = fun y : ℝ =>
            ((1 - Real.cos (2 * Real.pi * (c i₁ : ℝ) * y))
              - Real.cos (2 * Real.pi * (c i₂ : ℝ) * y))
              + ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((c i₂ - c i₁ : ℕ) : ℝ) * y)
              + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((c i₂ + c i₁ : ℕ) : ℝ) * y)) := by
          funext y; rw [hg_expand y]; ring
        rw [hfun]
        have hci : ∀ k : ℕ, IntervalIntegrable
            (fun y : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * y)) MeasureTheory.volume 0 1 := fun k =>
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add
            ((intervalIntegrable_const.sub (hci (c i₁))).sub (hci (c i₂)))
            (((hci (c i₂ - c i₁)).const_mul _).add ((hci (c i₂ + c i₁)).const_mul _)),
          intervalIntegral.integral_sub (intervalIntegrable_const.sub (hci (c i₁))) (hci (c i₂)),
          intervalIntegral.integral_sub intervalIntegrable_const (hci (c i₁)),
          intervalIntegral.integral_add ((hci (c i₂ - c i₁)).const_mul _) ((hci (c i₂ + c i₁)).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul,
          integral_cos_two_pi_zero_one (c i₁) (hc i₁),
          integral_cos_two_pi_zero_one (c i₂) (hc i₂),
          integral_cos_two_pi_zero_one (c i₂ - c i₁) (by omega),
          integral_cos_two_pi_zero_one (c i₂ + c i₁) (by omega)]
        norm_num
      refine exists_uncovered_of_weighted_sum_lt S c hc δ hδ0 hδ1 g hg_cont hg_per hg_nn hg_int ?_
      have hterm1 : ∫ y in (0 : ℝ)..1, (if rho ((c i₁ : ℝ) * y) ≤ δ i₁ then g y else 0) ≤
          2 * δ i₁ * (4 * (Real.pi * δ i₁) ^ 2) := by
        have hpt : ∀ y : ℝ, (if rho ((c i₁ : ℝ) * y) ≤ δ i₁ then g y else 0) ≤
            (if rho ((c i₁ : ℝ) * y) ≤ δ i₁ then 4 * (Real.pi * δ i₁) ^ 2 else 0) := by
          intro y
          split_ifs with hle
          · dsimp only [g]
            have h1 := one_sub_cos_le_of_rho_le (hδ0 i₁).le hle
            have h2 : 0 ≤ 1 - Real.cos (2 * Real.pi * (c i₁ : ℝ) * y) := by
              linarith [Real.cos_le_one (2 * Real.pi * (c i₁ : ℝ) * y)]
            have h3 : 1 - Real.cos (2 * Real.pi * (c i₂ : ℝ) * y) ≤ 2 := by
              linarith [Real.neg_one_le_cos (2 * Real.pi * (c i₂ : ℝ) * y)]
            nlinarith
          · exact le_rfl
        have hint_l := (indicator_arc_integrable_and_eq_sum (hc i₁) (hδ0 i₁) (hδ1 i₁) hg_cont hg_per).1
        have hint_r : IntervalIntegrable
            (fun y : ℝ => if rho ((c i₁ : ℝ) * y) ≤ δ i₁ then 4 * (Real.pi * δ i₁) ^ 2 else 0)
            MeasureTheory.volume 0 1 :=
          (indicator_arc_integrable_and_eq_sum (hc i₁) (hδ0 i₁) (hδ1 i₁)
            continuous_const (fun _ => rfl)).1
        have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_l hint_r (fun y _ => hpt y)
        have hrhs : ∫ y in (0 : ℝ)..1,
            (if rho ((c i₁ : ℝ) * y) ≤ δ i₁ then 4 * (Real.pi * δ i₁) ^ 2 else 0) =
            2 * δ i₁ * (4 * (Real.pi * δ i₁) ^ 2) := by
          have hfun : (fun y : ℝ => if rho ((c i₁ : ℝ) * y) ≤ δ i₁ then 4 * (Real.pi * δ i₁) ^ 2 else 0) =
              (fun y : ℝ => (4 * (Real.pi * δ i₁) ^ 2) * (if rho ((c i₁ : ℝ) * y) ≤ δ i₁ then (1 : ℝ) else 0)) := by
            funext y; split_ifs <;> ring
          rw [hfun, intervalIntegral.integral_const_mul,
            indicator_arc_integral_const (hc i₁) (hδ0 i₁) (hδ1 i₁)]
          ring
        linarith
      have hterm2 : ∫ y in (0 : ℝ)..1, (if rho ((c i₂ : ℝ) * y) ≤ δ i₂ then g y else 0) ≤
          2 * δ i₂ * (4 * (Real.pi * δ i₂) ^ 2) := by
        have hpt : ∀ y : ℝ, (if rho ((c i₂ : ℝ) * y) ≤ δ i₂ then g y else 0) ≤
            (if rho ((c i₂ : ℝ) * y) ≤ δ i₂ then 4 * (Real.pi * δ i₂) ^ 2 else 0) := by
          intro y
          split_ifs with hle
          · dsimp only [g]
            have h1 := one_sub_cos_le_of_rho_le (hδ0 i₂).le hle
            have h2 : 0 ≤ 1 - Real.cos (2 * Real.pi * (c i₂ : ℝ) * y) := by
              linarith [Real.cos_le_one (2 * Real.pi * (c i₂ : ℝ) * y)]
            have h3 : 1 - Real.cos (2 * Real.pi * (c i₁ : ℝ) * y) ≤ 2 := by
              linarith [Real.neg_one_le_cos (2 * Real.pi * (c i₁ : ℝ) * y)]
            nlinarith
          · exact le_rfl
        have hint_l := (indicator_arc_integrable_and_eq_sum (hc i₂) (hδ0 i₂) (hδ1 i₂) hg_cont hg_per).1
        have hint_r : IntervalIntegrable
            (fun y : ℝ => if rho ((c i₂ : ℝ) * y) ≤ δ i₂ then 4 * (Real.pi * δ i₂) ^ 2 else 0)
            MeasureTheory.volume 0 1 :=
          (indicator_arc_integrable_and_eq_sum (hc i₂) (hδ0 i₂) (hδ1 i₂)
            continuous_const (fun _ => rfl)).1
        have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_l hint_r (fun y _ => hpt y)
        have hrhs : ∫ y in (0 : ℝ)..1,
            (if rho ((c i₂ : ℝ) * y) ≤ δ i₂ then 4 * (Real.pi * δ i₂) ^ 2 else 0) =
            2 * δ i₂ * (4 * (Real.pi * δ i₂) ^ 2) := by
          have hfun : (fun y : ℝ => if rho ((c i₂ : ℝ) * y) ≤ δ i₂ then 4 * (Real.pi * δ i₂) ^ 2 else 0) =
              (fun y : ℝ => (4 * (Real.pi * δ i₂) ^ 2) * (if rho ((c i₂ : ℝ) * y) ≤ δ i₂ then (1 : ℝ) else 0)) := by
            funext y; split_ifs <;> ring
          rw [hfun, intervalIntegral.integral_const_mul,
            indicator_arc_integral_const (hc i₂) (hδ0 i₂) (hδ1 i₂)]
          ring
        linarith
      have hterm_other : ∀ i ∈ (S.erase i₁).erase i₂,
          ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) ≤
            if c i = c i₂ + c i₁ then 2 * δ i + δ i else 2 * δ i := by
        intro i hi
        have hi_ne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hiS1 : i ∈ S.erase i₁ := (Finset.mem_erase.mp hi).2
        have hi_ne1 : i ≠ i₁ := (Finset.mem_erase.mp hiS1).1
        have hiS : i ∈ S := (Finset.mem_erase.mp hiS1).2
        have hc2_lt : c i₂ < c i :=
          lt_of_le_of_ne (hi₂_min i hiS1) (fun h => hi_ne2 (hc_inj i hiS i₂ hi₂S h.symm))
        have hndvd1 : ¬ c i ∣ c i₁ := fun hdvd =>
          not_le.mpr (lt_trans hc1_lt_c2 hc2_lt) (Nat.le_of_dvd (hc i₁) hdvd)
        have hndvd2 : ¬ c i ∣ c i₂ := fun hdvd =>
          not_le.mpr hc2_lt (Nat.le_of_dvd (hc i₂) hdvd)
        have hndvd_sub : ¬ c i ∣ (c i₂ - c i₁) := fun hdvd =>
          not_le.mpr (by omega : c i₂ - c i₁ < c i) (Nat.le_of_dvd (by omega) hdvd)
        have hint_cos : ∀ k : ℕ, IntervalIntegrable
            (fun y : ℝ => if rho ((c i : ℝ) * y) ≤ δ i then Real.cos (2 * Real.pi * (k : ℝ) * y) else 0)
            MeasureTheory.volume 0 1 := fun k =>
          (indicator_arc_integrable_and_eq_sum (hc i) (hδ0 i) (hδ1 i)
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))
            (fun y => by
              dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
              have : 2 * Real.pi * (k : ℝ) * (y + 1) =
                  2 * Real.pi * (k : ℝ) * y + (k : ℝ) * (2 * Real.pi) := by ring
              rw [this, Real.cos_add_nat_mul_two_pi])).1
        have hint1 : IntervalIntegrable
            (fun y : ℝ => if rho ((c i : ℝ) * y) ≤ δ i then (1 : ℝ) else 0)
            MeasureTheory.volume 0 1 :=
          (indicator_arc_integrable_and_eq_sum (hc i) (hδ0 i) (hδ1 i)
            continuous_const (fun _ => rfl)).1
        have hsplit_g :
            ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) =
              2 * δ i + (1 / 2 : ℝ) *
                ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then
                  Real.cos (2 * Real.pi * ((c i₂ + c i₁ : ℕ) : ℝ) * y) else 0) := by
          have hfun : (fun y : ℝ => if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) =
              (fun y : ℝ =>
                (((if rho ((c i : ℝ) * y) ≤ δ i then (1 : ℝ) else 0) -
                  (if rho ((c i : ℝ) * y) ≤ δ i then Real.cos (2 * Real.pi * (c i₁ : ℝ) * y) else 0)) -
                  (if rho ((c i : ℝ) * y) ≤ δ i then Real.cos (2 * Real.pi * (c i₂ : ℝ) * y) else 0)) +
                ((1 / 2 : ℝ) * (if rho ((c i : ℝ) * y) ≤ δ i then
                    Real.cos (2 * Real.pi * ((c i₂ - c i₁ : ℕ) : ℝ) * y) else 0) +
                  (1 / 2 : ℝ) * (if rho ((c i : ℝ) * y) ≤ δ i then
                    Real.cos (2 * Real.pi * ((c i₂ + c i₁ : ℕ) : ℝ) * y) else 0))) := by
            funext y; rw [hg_expand y]; split_ifs <;> ring
          rw [hfun,
            intervalIntegral.integral_add
              ((hint1.sub (hint_cos (c i₁))).sub (hint_cos (c i₂)))
              (((hint_cos (c i₂ - c i₁)).const_mul _).add ((hint_cos (c i₂ + c i₁)).const_mul _)),
            intervalIntegral.integral_sub (hint1.sub (hint_cos (c i₁))) (hint_cos (c i₂)),
            intervalIntegral.integral_sub hint1 (hint_cos (c i₁)),
            intervalIntegral.integral_add ((hint_cos (c i₂ - c i₁)).const_mul _) ((hint_cos (c i₂ + c i₁)).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            indicator_arc_integral_const (hc i) (hδ0 i) (hδ1 i),
            indicator_arc_integral_cos_eq_zero (hc i) (hc i₁) (hδ0 i) (hδ1 i) hndvd1,
            indicator_arc_integral_cos_eq_zero (hc i) (hc i₂) (hδ0 i) (hδ1 i) hndvd2,
            indicator_arc_integral_cos_eq_zero (hc i) (by omega) (hδ0 i) (hδ1 i) hndvd_sub]
          ring
        rw [hsplit_g]
        split_ifs with hsum_eq
        · have hpt : ∀ y : ℝ,
              (if rho ((c i : ℝ) * y) ≤ δ i then Real.cos (2 * Real.pi * ((c i₂ + c i₁ : ℕ) : ℝ) * y) else 0) ≤
              (if rho ((c i : ℝ) * y) ≤ δ i then (1 : ℝ) else 0) := by
            intro y
            split_ifs
            · exact Real.cos_le_one _
            · exact le_rfl
          have hmono := intervalIntegral.integral_mono_on (by norm_num)
            (hint_cos (c i₂ + c i₁)) hint1 (fun y _ => hpt y)
          rw [indicator_arc_integral_const (hc i) (hδ0 i) (hδ1 i)] at hmono
          linarith
        · have hndvd_add : ¬ c i ∣ (c i₂ + c i₁) := by
            rintro ⟨m, hm⟩
            rcases m with _ | _ | m
            · omega
            · omega
            · have : 2 * c i ≤ c i₂ + c i₁ := by nlinarith
              omega
          rw [indicator_arc_integral_cos_eq_zero (hc i) (by omega) (hδ0 i) (hδ1 i) hndvd_add]
          linarith
      set R := (S.erase i₁).erase i₂
      have hR_extra :
          ∑ i ∈ R, (if c i = c i₂ + c i₁ then δ i else (0 : ℝ)) ≤ 21 / 400 := by
        by_cases hex : ∃ i₃ ∈ R, c i₃ = c i₂ + c i₁
        · rcases hex with ⟨i₃, hi₃R, hci₃⟩
          have hsingle :
              ∑ i ∈ R, (if c i = c i₂ + c i₁ then δ i else (0 : ℝ)) = δ i₃ := by
            rw [← Finset.add_sum_erase _ _ hi₃R]
            have h0 : ∑ i ∈ R.erase i₃, (if c i = c i₂ + c i₁ then δ i else (0 : ℝ)) = 0 := by
              refine Finset.sum_eq_zero (fun i hi => ?_)
              have hne : i ≠ i₃ := (Finset.mem_erase.mp hi).1
              have hiR : i ∈ R := (Finset.mem_erase.mp hi).2
              have hiS : i ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hiR).2).2
              have hi₃S : i₃ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃R).2).2
              have hcne : c i ≠ c i₂ + c i₁ := fun heq => hne (hc_inj i hiS i₃ hi₃S (heq.trans hci₃.symm))
              simp only [hcne, ↓reduceIte]
            rw [h0, add_zero]
            simp only [hci₃, ↓reduceIte]
          rw [hsingle]
          dsimp only [δ]
          have hci3_le : 5 * c i₃ ≤ K := by omega
          have h1 : (c i₃ : ℝ) ≤ (K : ℝ) / 5 := by
            have : 5 * (c i₃ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hci3_le
            linarith
          have h2 : (c i₃ : ℝ) * h ≤ ((K : ℝ) / 5) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
          linarith
        · have h0 : ∑ i ∈ R, (if c i = c i₂ + c i₁ then δ i else (0 : ℝ)) = 0 := by
            refine Finset.sum_eq_zero (fun i hi => ?_)
            have hcne : c i ≠ c i₂ + c i₁ := fun h => hex ⟨i, hi, h⟩
            simp only [hcne, ↓reduceIte]
          rw [h0]
          norm_num
      have hsplit_S :
          ∑ i ∈ S, ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) =
            (∫ y in (0 : ℝ)..1, (if rho ((c i₁ : ℝ) * y) ≤ δ i₁ then g y else 0)) +
            (∫ y in (0 : ℝ)..1, (if rho ((c i₂ : ℝ) * y) ≤ δ i₂ then g y else 0)) +
            ∑ i ∈ R, ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) := by
        rw [← Finset.add_sum_erase _ _ hi₁S, ← Finset.add_sum_erase _ _ hi₂S1]
        ring
      have hR_sum_le :
          ∑ i ∈ R, ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0) ≤
            (∑ i ∈ R, 2 * δ i) + ∑ i ∈ R, (if c i = c i₂ + c i₁ then δ i else (0 : ℝ)) := by
        calc ∑ i ∈ R, ∫ y in (0 : ℝ)..1, (if rho ((c i : ℝ) * y) ≤ δ i then g y else 0)
            ≤ ∑ i ∈ R, (if c i = c i₂ + c i₁ then 2 * δ i + δ i else 2 * δ i) :=
              Finset.sum_le_sum hterm_other
          _ = ∑ i ∈ R, (2 * δ i + (if c i = c i₂ + c i₁ then δ i else (0 : ℝ))) :=
              Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)
          _ = (∑ i ∈ R, 2 * δ i) + ∑ i ∈ R, (if c i = c i₂ + c i₁ then δ i else (0 : ℝ)) :=
              Finset.sum_add_distrib
      have hsum_R : ∑ i ∈ R, 2 * δ i = (∑ i ∈ S, 2 * δ i) - 2 * δ i₁ - 2 * δ i₂ := by
        have h1 := Finset.add_sum_erase S (fun i => 2 * δ i) hi₁S
        have h2 := Finset.add_sum_erase (S.erase i₁) (fun i => 2 * δ i) hi₂S1
        linarith
      have hS_tot : ∑ i ∈ S, 2 * δ i ≤ 9 / 8 := by
        have h1 := hS_sum S
        rw [hS11, hKh_eq] at h1
        push_cast at h1
        linarith
      have hδ1_ge : 1 / 20 ≤ δ i₁ := by
        dsimp only [δ]
        have : 0 ≤ (c i₁ : ℝ) * h / 2 := by positivity
        linarith
      have hδ2_ge : 1 / 20 ≤ δ i₂ := by
        dsimp only [δ]
        have : 0 ≤ (c i₂ : ℝ) * h / 2 := by positivity
        linarith
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi0 : 0 < Real.pi := Real.pi_pos
      have hs1 : 2 * δ i₁ * (4 * (Real.pi * δ i₁) ^ 2) < 11 / 1000 := by
        have h0 : 0 < Real.pi * δ i₁ := mul_pos hpi0 (hδ0 i₁)
        have h1 : Real.pi * δ i₁ < 3.15 * (45 / 880) := by nlinarith only [hpi, hpi0, hδ1_le, hδ0 i₁]
        have h2 : (Real.pi * δ i₁) ^ 2 < (3.15 * (45 / 880)) ^ 2 := by nlinarith only [h0, h1]
        nlinarith only [hδ1_le, hδ0 i₁, h2]
      have hs2 : 2 * δ i₂ * (4 * (Real.pi * δ i₂) ^ 2) < 11 / 1000 := by
        have h0 : 0 < Real.pi * δ i₂ := mul_pos hpi0 (hδ0 i₂)
        have h1 : Real.pi * δ i₂ < 3.15 * (41 / 800) := by nlinarith only [hpi, hpi0, hδ2_le, hδ0 i₂]
        have h2 : (Real.pi * δ i₂) ^ 2 < (3.15 * (41 / 800)) ^ 2 := by nlinarith only [h0, h1]
        nlinarith only [hδ2_le, hδ0 i₂, h2]
      linarith only [hsplit_S, hterm1, hterm2, hR_sum_le, hR_extra, hsum_R, hS_tot, hδ1_ge, hδ2_ge, hs1, hs2]


/-! ### Section 4: Interval merging and periodic slope orbits -/

def inArc (l r y : ℝ) : Prop :=
  ∃ m : ℤ, l + (m : ℝ) ≤ y ∧ y ≤ r + (m : ℝ)

lemma inArc_shift (l r y t : ℝ) :
    inArc (l + t) (r + t) (y + t) ↔ inArc l r y := by
  constructor <;> rintro ⟨m, h1, h2⟩ <;> exact ⟨m, by linarith, by linarith⟩

lemma inArc_add_int (l r y : ℝ) (k : ℤ) :
    inArc (l + (k : ℝ)) (r + (k : ℝ)) y ↔ inArc l r y := by
  constructor
  · rintro ⟨m, h1, h2⟩
    exact ⟨k + m, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨m - k, by push_cast; linarith, by push_cast; linarith⟩

lemma inArc_fract (l w y : ℝ) :
    inArc (Int.fract l) (Int.fract l + w) y ↔ inArc l (l + w) y := by
  have h1 : Int.fract l + (⌊l⌋ : ℝ) = l := by rw [Int.fract]; ring
  have h2 : (Int.fract l + w) + (⌊l⌋ : ℝ) = l + w := by linarith
  have h := (inArc_add_int (Int.fract l) (Int.fract l + w) y ⌊l⌋).symm
  rwa [h1, h2] at h

noncomputable def insertByFst (p : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [p]
  | q :: rest =>
      open Classical in
      if p.1 ≤ q.1 then p :: q :: rest else q :: insertByFst p rest

noncomputable def sortByFst : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: rest => insertByFst p (sortByFst rest)

lemma mem_insertByFst (p : ℝ × ℝ) (L : List (ℝ × ℝ)) (x : ℝ × ℝ) :
    x ∈ insertByFst p L ↔ x = p ∨ x ∈ L := by
  induction L with
  | nil => simp [insertByFst]
  | cons q rest ih =>
    unfold insertByFst
    split_ifs
    · simp
    · simp [ih, or_left_comm]

lemma mem_sortByFst (L : List (ℝ × ℝ)) (x : ℝ × ℝ) :
    x ∈ sortByFst L ↔ x ∈ L := by
  induction L with
  | nil => simp [sortByFst]
  | cons p rest ih => simp [sortByFst, mem_insertByFst, ih]

lemma pairwise_insertByFst (p : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hL : List.Pairwise (fun a b : ℝ × ℝ => a.1 ≤ b.1) L) :
    List.Pairwise (fun a b : ℝ × ℝ => a.1 ≤ b.1) (insertByFst p L) := by
  induction L with
  | nil => simp [insertByFst]
  | cons q rest ih =>
    unfold insertByFst
    rw [List.pairwise_cons] at hL
    split_ifs with hpq
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hL⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hpq
      · exact hpq.trans (hL.1 x hxr)
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih hL.2⟩
      rw [mem_insertByFst] at hx
      rcases hx with rfl | hxr
      · exact le_of_not_ge hpq
      · exact hL.1 x hxr

lemma pairwise_sortByFst (L : List (ℝ × ℝ)) :
    List.Pairwise (fun a b : ℝ × ℝ => a.1 ≤ b.1) (sortByFst L) := by
  induction L with
  | nil => simp [sortByFst]
  | cons p rest ih => exact pairwise_insertByFst p (sortByFst rest) ih

lemma sum_map_insertByFst (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    ((insertByFst p L).map f).sum = f p + (L.map f).sum := by
  induction L with
  | nil => simp [insertByFst]
  | cons q rest ih =>
    unfold insertByFst
    split_ifs
    · simp
    · simp [ih]; ring

lemma sum_map_sortByFst (f : ℝ × ℝ → ℝ) (L : List (ℝ × ℝ)) :
    ((sortByFst L).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp [sortByFst]
  | cons p rest ih => simp [sortByFst, sum_map_insertByFst, ih]

noncomputable def mergeStep (cur : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [cur]
  | q :: rest =>
      open Classical in
      if q.1 ≤ cur.2 then mergeStep (cur.1, max cur.2 q.2) rest
      else cur :: mergeStep q rest

lemma mergeStep_props (y₀ y₁ : ℝ) (cur : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (hcur : y₀ < cur.1 ∧ cur.1 < cur.2 ∧ cur.2 < y₁)
    (hrest : ∀ p ∈ rest, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₁)
    (hle : ∀ p ∈ rest, cur.1 ≤ p.1)
    (hpw : List.Pairwise (fun a b : ℝ × ℝ => a.1 ≤ b.1) rest) :
    (∀ p ∈ mergeStep cur rest, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₁) ∧
    (∀ p ∈ mergeStep cur rest, cur.1 ≤ p.1) ∧
    List.Pairwise (fun a b : ℝ × ℝ => a.2 < b.1) (mergeStep cur rest) ∧
    (∀ y : ℝ, (∃ p ∈ mergeStep cur rest, y ∈ Set.Icc p.1 p.2) ↔
      (y ∈ Set.Icc cur.1 cur.2 ∨ ∃ p ∈ rest, y ∈ Set.Icc p.1 p.2)) ∧
    ((mergeStep cur rest).map (fun p => p.2 - p.1)).sum ≤
      (cur.2 - cur.1) + (rest.map (fun p => p.2 - p.1)).sum := by
  induction rest generalizing cur with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp [mergeStep] at hp; rwa [hp]
    · intro p hp; simp [mergeStep] at hp; rw [hp]
    · simp [mergeStep]
    · intro y; simp [mergeStep]
    · simp [mergeStep]
  | cons q rest ih =>
    rw [List.pairwise_cons] at hpw
    have hq : y₀ < q.1 ∧ q.1 < q.2 ∧ q.2 < y₁ := hrest q (List.mem_cons_self ..)
    have hrest' : ∀ p ∈ rest, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₁ :=
      fun p hp => hrest p (List.mem_cons_of_mem q hp)
    have hcur_q : cur.1 ≤ q.1 := hle q (List.mem_cons_self ..)
    unfold mergeStep
    split_ifs with htouch
    · have hcur' : y₀ < cur.1 ∧ cur.1 < max cur.2 q.2 ∧ max cur.2 q.2 < y₁ :=
        ⟨hcur.1, lt_of_lt_of_le hcur.2.1 (le_max_left _ _), max_lt hcur.2.2 hq.2.2⟩
      have hle' : ∀ p ∈ rest, cur.1 ≤ p.1 := fun p hp => hle p (List.mem_cons_of_mem q hp)
      rcases ih (cur.1, max cur.2 q.2) hcur' hrest' hle' hpw.2 with ⟨hb, hmin, hsep, hunion, hsum⟩
      refine ⟨hb, hmin, hsep, ?_, ?_⟩
      · intro y
        rw [hunion y]
        constructor
        · rintro (h | ⟨p, hp, hy⟩)
          · rcases le_or_gt y cur.2 with h1 | h1
            · exact Or.inl ⟨h.1, h1⟩
            · refine Or.inr ⟨q, List.mem_cons_self .., ?_, ?_⟩
              · linarith
              · rcases le_total cur.2 q.2 with hm | hm
                · rw [max_eq_right hm] at h; exact h.2
                · rw [max_eq_left hm] at h; exact False.elim (not_lt.mpr h.2 h1)
          · exact Or.inr ⟨p, List.mem_cons_of_mem q hp, hy⟩
        · rintro (h | ⟨p, hp, hy⟩)
          · exact Or.inl ⟨h.1, h.2.trans (le_max_left _ _)⟩
          · rcases List.mem_cons.mp hp with rfl | hpr
            · exact Or.inl ⟨hcur_q.trans hy.1, hy.2.trans (le_max_right _ _)⟩
            · exact Or.inr ⟨p, hpr, hy⟩
      · simp only [List.map_cons, List.sum_cons]
        have hmax_le : max cur.2 q.2 - cur.1 ≤ (cur.2 - cur.1) + (q.2 - q.1) := by
          rcases le_total cur.2 q.2 with hm | hm
          · rw [max_eq_right hm]; linarith
          · rw [max_eq_left hm]; linarith
        linarith
    · have hlt : cur.2 < q.1 := lt_of_not_ge htouch
      rcases ih q hq hrest' hpw.1 hpw.2 with ⟨hb, hmin, hsep, hunion, hsum⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact hcur
        · exact hb p hpr
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact le_rfl
        · exact hcur_q.trans (hmin p hpr)
      · rw [List.pairwise_cons]
        refine ⟨fun p hp => lt_of_lt_of_le hlt (hmin p hp), hsep⟩
      · intro y
        simp only [List.mem_cons, exists_eq_or_imp, hunion y]
      · simp only [List.map_cons, List.sum_cons]
        linarith

noncomputable def mergeIntervals (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  match sortByFst L with
  | [] => []
  | cur :: rest => mergeStep cur rest

lemma mergeIntervals_props (y₀ y₁ : ℝ) (L : List (ℝ × ℝ))
    (hL : ∀ p ∈ L, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₁) :
    (∀ p ∈ mergeIntervals L, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₁) ∧
    List.Pairwise (fun a b : ℝ × ℝ => a.2 < b.1) (mergeIntervals L) ∧
    (∀ y : ℝ, (∃ p ∈ mergeIntervals L, y ∈ Set.Icc p.1 p.2) ↔
      (∃ p ∈ L, y ∈ Set.Icc p.1 p.2)) ∧
    ((mergeIntervals L).map (fun p => p.2 - p.1)).sum ≤
      (L.map (fun p => p.2 - p.1)).sum := by
  unfold mergeIntervals
  have hmem : ∀ p, p ∈ sortByFst L ↔ p ∈ L := mem_sortByFst L
  have hpw := pairwise_sortByFst L
  have hsum_eq := sum_map_sortByFst (fun p : ℝ × ℝ => p.2 - p.1) L
  cases hs : sortByFst L with
  | nil =>
    refine ⟨by simp, by simp, fun y => ?_, by rw [← hsum_eq, hs]⟩
    simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_exists, not_and]
    intro p hp
    have : p ∈ ([] : List (ℝ × ℝ)) := by rw [← hs, hmem]; exact hp
    exact False.elim (List.not_mem_nil this)
  | cons cur rest =>
    rw [hs] at hpw hsum_eq
    rw [List.pairwise_cons] at hpw
    have hcur : y₀ < cur.1 ∧ cur.1 < cur.2 ∧ cur.2 < y₁ :=
      hL cur ((hmem cur).mp (by rw [hs]; exact List.mem_cons_self ..))
    have hrest : ∀ p ∈ rest, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₁ :=
      fun p hp => hL p ((hmem p).mp (by rw [hs]; exact List.mem_cons_of_mem cur hp))
    rcases mergeStep_props y₀ y₁ cur rest hcur hrest hpw.1 hpw.2 with ⟨hb, _, hsep, hunion, hsum⟩
    refine ⟨hb, hsep, fun y => ?_, ?_⟩
    · rw [hunion y]
      constructor
      · rintro (hy | ⟨p, hp, hy⟩)
        · exact ⟨cur, (hmem cur).mp (by rw [hs]; exact List.mem_cons_self ..), hy⟩
        · exact ⟨p, (hmem p).mp (by rw [hs]; exact List.mem_cons_of_mem cur hp), hy⟩
      · rintro ⟨p, hp, hy⟩
        have hps : p ∈ cur :: rest := by rw [← hs, hmem]; exact hp
        rcases List.mem_cons.mp hps with rfl | hpr
        · exact Or.inl hy
        · exact Or.inr ⟨p, hpr, hy⟩
    · rw [← hsum_eq]; simpa only [List.map_cons, List.sum_cons] using hsum

lemma slope_den_dvd {a : ℤ} {c : ℕ} (hc : 0 < c) {s : ℚ}
    (hs : -(a : ℚ) / (c : ℚ) = s) :
    s.den ∣ c ∧ (a : ℝ) = -(c : ℝ) * (s : ℝ) := by
  have hc_ne_q : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hc_ne_r : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hq : -(a : ℚ) = (c : ℚ) * s := by
    rw [← hs]; field_simp [hc_ne_q]
  have hr : (a : ℝ) = -(c : ℝ) * (s : ℝ) := by
    have hq' : (a : ℚ) = -(c : ℚ) * s := by linarith
    exact_mod_cast hq'
  have hden_ne : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.pos.ne'
  have hz : -(a : ℤ) * (s.den : ℤ) = (c : ℤ) * s.num := by
    have h1 : (-(a : ℚ)) * (s.den : ℚ) = (c : ℚ) * (s.num : ℚ) := by
      rw [hq, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast h1
  have hdvd_z : (s.den : ℤ) ∣ (c : ℤ) * s.num := ⟨-(a : ℤ), by linarith⟩
  have hdvd_nat : s.den ∣ c * s.num.natAbs := by
    have h1 : ((s.den : ℤ).natAbs) ∣ ((c : ℤ) * s.num).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_mul] using h1
  have hcop : Nat.Coprime s.den s.num.natAbs := s.reduced.symm
  exact ⟨hcop.dvd_of_dvd_mul_right hdvd_nat, hr⟩

lemma slope_class_orbits {n : ℕ} (hn1 : 1 ≤ n) (hn11 : n ≤ 11)
    (a : Fin n → ℤ) (c : Fin n → ℕ) (hc : ∀ i, 0 < c i)
    (s : ℚ) (S : Finset (Fin n)) (hS : ∀ i ∈ S, -(a i : ℚ) / (c i : ℚ) = s) :
    let K : ℕ := ∑ i, c i
    let h : ℝ := if n = 11 then 1 / (40 * (K : ℝ)) else 1 / (20 * (K : ℝ))
    let δ : Fin n → ℝ := fun i => 1 / 20 + (c i : ℝ) * h / 2
    ∃ (y₀ : ℝ) (M : List (ℝ × ℝ)),
      (∀ p ∈ M, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₀ + 1 / (s.den : ℝ)) ∧
      List.Pairwise (fun a b : ℝ × ℝ => a.2 < b.1) M ∧
      (s.den : ℝ) * (M.map (fun p => p.2 - p.1)).sum ≤ ∑ i ∈ S, 2 * δ i ∧
      (∀ y : ℝ, (∃ i ∈ S, rho ((c i : ℝ) * y) ≤ δ i) ↔
        ∃ p ∈ M, ∃ k : Fin s.den,
          inArc (p.1 + (k : ℝ) / (s.den : ℝ)) (p.2 + (k : ℝ) / (s.den : ℝ)) y) := by
  intro K h δ
  have hq_pos : 0 < s.den := s.pos
  have hqr_pos : (0 : ℝ) < (s.den : ℝ) := by exact_mod_cast hq_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have h1 : 0 < K := by
      have hi0 : Fin n := ⟨0, by omega⟩
      exact lt_of_lt_of_le (hc hi0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ hi0))
    exact_mod_cast h1
  have hh_pos : 0 < h := by
    dsimp only [h]; split_ifs <;> positivity
  have hδ0 : ∀ i, 0 < δ i := fun i => by dsimp only [δ]; positivity
  have hδ1 : ∀ i, δ i < 1 / 2 := fun i => by
    dsimp only [δ]
    have hle : (c i : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hKh : (K : ℝ) * h ≤ 1 / 20 := by
      dsimp only [h]
      split_ifs
      · have : (K : ℝ) * (1 / (40 * (K : ℝ))) = 1 / 40 := by field_simp [hK_pos.ne']
        linarith
      · have : (K : ℝ) * (1 / (20 * (K : ℝ))) = 1 / 20 := by field_simp [hK_pos.ne']
        linarith
    have hch : (c i : ℝ) * h ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_right hle hh_pos.le
    linarith
  obtain ⟨y₀, hy₀⟩ := same_slope_not_cover hn1 hn11 c hc S
  -- Build raw intervals in (y₀, y₀ + 1 / s.den) for each i ∈ S
  let rawFor (i : Fin n) : List (ℝ × ℝ) :=
    (List.range (c i / s.den)).map (fun (j : ℕ) =>
      let k : ℤ := ⌊(c i : ℝ) * y₀⌋ + 1 + (j : ℤ)
      (((k : ℝ) - δ i) / (c i : ℝ), ((k : ℝ) + δ i) / (c i : ℝ)))
  let rawAll : List (ℝ × ℝ) := S.toList.flatMap rawFor
  have hraw_bounds : ∀ p ∈ rawAll, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₀ + 1 / (s.den : ℝ) := by
    intro p hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨i, hiL, hp⟩
    have hiS : i ∈ S := Finset.mem_toList.mp hiL
    have hdvd : s.den ∣ c i := (slope_den_dvd (hc i) (hS i hiS)).1
    have hcm : (c i : ℝ) = (s.den : ℝ) * ((c i / s.den : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hcr_pos : (0 : ℝ) < (c i : ℝ) := by exact_mod_cast hc i
    rw [List.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hyi : δ i < rho ((c i : ℝ) * y₀) := hy₀ i hiS
    have hfr1 : δ i < Int.fract ((c i : ℝ) * y₀) := lt_of_lt_of_le hyi (min_le_left _ _)
    have hfr2 : δ i < 1 - Int.fract ((c i : ℝ) * y₀) := lt_of_lt_of_le hyi (min_le_right _ _)
    rw [Int.fract] at hfr1 hfr2
    have hj_ge : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj_le : (j : ℝ) + 1 ≤ ((c i / s.den : ℕ) : ℝ) := by exact_mod_cast hj
    refine ⟨?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hcr_pos]
      push_cast
      linarith
    · rw [div_lt_div_iff_of_pos_right hcr_pos]
      linarith [hδ0 i]
    · rw [div_lt_iff₀ hcr_pos]
      have hmul : (y₀ + 1 / (s.den : ℝ)) * (c i : ℝ) =
          (c i : ℝ) * y₀ + ((c i / s.den : ℕ) : ℝ) := by
        rw [add_mul, mul_comm y₀ (c i : ℝ), hcm]
        field_simp [hqr_pos.ne']
      rw [hmul]
      push_cast
      linarith
  have hraw_sum : (s.den : ℝ) * (rawAll.map (fun p => p.2 - p.1)).sum = ∑ i ∈ S, 2 * δ i := by
    have hfor : ∀ i ∈ S, (s.den : ℝ) * ((rawFor i).map (fun p => p.2 - p.1)).sum = 2 * δ i := by
      intro i hiS
      have hdvd : s.den ∣ c i := (slope_den_dvd (hc i) (hS i hiS)).1
      have hcm : (c i : ℝ) = (s.den : ℝ) * ((c i / s.den : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hcr_pos : (0 : ℝ) < (c i : ℝ) := by exact_mod_cast hc i
      have hmap : (rawFor i).map (fun p => p.2 - p.1) =
          List.replicate (c i / s.den) (2 * δ i / (c i : ℝ)) := by
        dsimp only [rawFor]
        rw [List.map_map]
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_map, List.getElem_replicate, Function.comp_apply]
          ring
      rw [hmap, List.sum_replicate, nsmul_eq_mul]
      rw [← mul_assoc, ← hcm]
      field_simp [hcr_pos.ne']
    have hflat_aux : ∀ L : List (Fin n),
        ((L.flatMap rawFor).map (fun p => p.2 - p.1)).sum =
        (L.map (fun i => ((rawFor i).map (fun p => p.2 - p.1)).sum)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    have hmul_sum : ∀ (r : ℝ) (L : List ℝ), r * L.sum = (L.map (r * ·)).sum := by
      intro r L
      induction L with
      | nil => simp
      | cons hd tl ih => simp [mul_add, ih]
    have hflat := hflat_aux S.toList
    rw [hflat, hmul_sum, List.map_map]
    have hsum_list : (S.toList.map (fun i => (s.den : ℝ) * ((rawFor i).map (fun p => p.2 - p.1)).sum)).sum =
        (S.toList.map (fun i => 2 * δ i)).sum := by
      congr 1
      exact List.map_congr_left (fun i hi => hfor i (Finset.mem_toList.mp hi))
    change (S.toList.map (fun i => (s.den : ℝ) * ((rawFor i).map (fun p => p.2 - p.1)).sum)).sum = _
    rw [hsum_list]
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList S]
    rfl
  let M := mergeIntervals rawAll
  rcases mergeIntervals_props y₀ (y₀ + 1 / (s.den : ℝ)) rawAll hraw_bounds with
    ⟨hM_b, hM_sep, hM_union, hM_sum⟩
  refine ⟨y₀, M, hM_b, hM_sep, ?_, ?_⟩
  · calc (s.den : ℝ) * (M.map (fun p => p.2 - p.1)).sum
        ≤ (s.den : ℝ) * (rawAll.map (fun p => p.2 - p.1)).sum :=
          mul_le_mul_of_nonneg_left hM_sum hqr_pos.le
      _ = ∑ i ∈ S, 2 * δ i := hraw_sum
  · intro y
    -- Shift y into [y₀, y₀ + 1 / s.den) by an integer multiple of 1 / s.den
    set q : ℕ := s.den
    set N : ℤ := ⌊(q : ℝ) * (y - y₀)⌋
    set y' : ℝ := y - (N : ℝ) / (q : ℝ)
    have hy'_ge : y₀ ≤ y' := by
      have h1 : (N : ℝ) ≤ (q : ℝ) * (y - y₀) := Int.floor_le _
      have h2 : (N : ℝ) / (q : ℝ) ≤ y - y₀ := (div_le_iff₀ hqr_pos).mpr (by linarith)
      dsimp only [y']; linarith
    have hy'_lt : y' < y₀ + 1 / (q : ℝ) := by
      have h1 : (q : ℝ) * (y - y₀) < (N : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : y - y₀ < ((N : ℝ) + 1) / (q : ℝ) := (lt_div_iff₀ hqr_pos).mpr (by linarith)
      dsimp only [y']; rw [add_div] at h2; linarith
    have hrho_eq : ∀ i ∈ S, rho ((c i : ℝ) * y) = rho ((c i : ℝ) * y') := by
      intro i hiS
      have hdvd : q ∣ c i := (slope_den_dvd (hc i) (hS i hiS)).1
      have hcm : (c i : ℝ) = (q : ℝ) * ((c i / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hdiff : (c i : ℝ) * y = (c i : ℝ) * y' + ((N * ((c i / q : ℕ) : ℤ) : ℤ) : ℝ) := by
        dsimp only [y']
        have hcast : ((N * ((c i / q : ℕ) : ℤ) : ℤ) : ℝ) = (N : ℝ) * ((c i / q : ℕ) : ℝ) := by
          simp only [Int.cast_mul, Int.cast_natCast]
        rw [hcast, mul_sub, hcm]
        field_simp [hqr_pos.ne']
        ring
      rw [hdiff, rho_add_int]
    have hraw_iff : (∃ i ∈ S, rho ((c i : ℝ) * y') ≤ δ i) ↔
        ∃ p ∈ rawAll, y' ∈ Set.Icc p.1 p.2 := by
      constructor
      · rintro ⟨i, hiS, hri⟩
        have hcr_pos : (0 : ℝ) < (c i : ℝ) := by exact_mod_cast hc i
        have hdvd : q ∣ c i := (slope_den_dvd (hc i) (hS i hiS)).1
        have hcm : (c i : ℝ) = (q : ℝ) * ((c i / q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        obtain ⟨k, hk⟩ := exists_int_rho_eq ((c i : ℝ) * y')
        rw [hk, abs_le] at hri
        have hyi : δ i < rho ((c i : ℝ) * y₀) := hy₀ i hiS
        have hfr1 : δ i < Int.fract ((c i : ℝ) * y₀) := lt_of_lt_of_le hyi (min_le_left _ _)
        have hfr2 : δ i < 1 - Int.fract ((c i : ℝ) * y₀) := lt_of_lt_of_le hyi (min_le_right _ _)
        rw [Int.fract] at hfr1 hfr2
        have hk_lo : ⌊(c i : ℝ) * y₀⌋ + 1 ≤ k := by
          have h1 : (⌊(c i : ℝ) * y₀⌋ : ℝ) < (k : ℝ) := by
            have : (c i : ℝ) * y₀ ≤ (c i : ℝ) * y' := mul_le_mul_of_nonneg_left hy'_ge hcr_pos.le
            linarith
          have h2 : ⌊(c i : ℝ) * y₀⌋ < k := by exact_mod_cast h1
          omega
        have hk_hi : k ≤ ⌊(c i : ℝ) * y₀⌋ + ((c i / q : ℕ) : ℤ) := by
          have h1 : (k : ℝ) < (⌊(c i : ℝ) * y₀⌋ : ℝ) + ((c i / q : ℕ) : ℝ) + 1 := by
            have hlt : (c i : ℝ) * y' < (c i : ℝ) * (y₀ + 1 / (q : ℝ)) :=
              mul_lt_mul_of_pos_left hy'_lt hcr_pos
            have hmul : (c i : ℝ) * (y₀ + 1 / (q : ℝ)) =
                (c i : ℝ) * y₀ + ((c i / q : ℕ) : ℝ) := by
              rw [mul_add, hcm]; field_simp [hqr_pos.ne']
            linarith
          have h1' : (k : ℝ) < ((⌊(c i : ℝ) * y₀⌋ + ((c i / q : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
            simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith
          have h2 : k < ⌊(c i : ℝ) * y₀⌋ + ((c i / q : ℕ) : ℤ) + 1 := by exact_mod_cast h1'
          omega
        set j : ℕ := (k - (⌊(c i : ℝ) * y₀⌋ + 1)).toNat
        have hj_lt : j < c i / q := by omega
        have hkj : ⌊(c i : ℝ) * y₀⌋ + 1 + (j : ℤ) = k := by omega
        refine ⟨(((k : ℝ) - δ i) / (c i : ℝ), ((k : ℝ) + δ i) / (c i : ℝ)), ?_, ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨i, Finset.mem_toList.mpr hiS, ?_⟩
          rw [List.mem_map]
          refine ⟨j, List.mem_range.mpr hj_lt, ?_⟩
          simp only [hkj]
        · rw [div_le_iff₀ hcr_pos]; linarith
        · rw [le_div_iff₀ hcr_pos]; linarith
      · rintro ⟨p, hp, hy1, hy2⟩
        rw [List.mem_flatMap] at hp
        rcases hp with ⟨i, hiL, hp⟩
        have hiS : i ∈ S := Finset.mem_toList.mp hiL
        have hcr_pos : (0 : ℝ) < (c i : ℝ) := by exact_mod_cast hc i
        rw [List.mem_map] at hp
        rcases hp with ⟨j, _, rfl⟩
        refine ⟨i, hiS, ?_⟩
        set k : ℤ := ⌊(c i : ℝ) * y₀⌋ + 1 + (j : ℤ)
        have h1 : (k : ℝ) - δ i ≤ (c i : ℝ) * y' := by
          have := (div_le_iff₀ hcr_pos).mp hy1; linarith
        have h2 : (c i : ℝ) * y' ≤ (k : ℝ) + δ i := by
          have := (le_div_iff₀ hcr_pos).mp hy2; linarith
        have habs : |(c i : ℝ) * y' - (k : ℝ)| ≤ δ i := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (rho_le_abs_sub_int _ k).trans habs
    constructor
    · rintro ⟨i, hiS, hri⟩
      rw [hrho_eq i hiS] at hri
      obtain ⟨p, hpM, hyp⟩ := (hM_union y').mpr (hraw_iff.mp ⟨i, hiS, hri⟩)
      -- Write N = m * q + k with k ∈ Fin q
      set kNat : ℕ := (N % (q : ℤ)).toNat
      have hmod_nn : 0 ≤ N % (q : ℤ) := Int.emod_nonneg N (by exact_mod_cast hq_pos.ne')
      have hmod_lt : N % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos N (by exact_mod_cast hq_pos)
      have hk_lt : kNat < q := by omega
      have hN_eq : N = (q : ℤ) * (N / (q : ℤ)) + (kNat : ℤ) := by
        have hdiv := Int.mul_ediv_add_emod N (q : ℤ)
        have hk_z : (kNat : ℤ) = N % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
        omega
      refine ⟨p, hpM, ⟨kNat, hk_lt⟩, N / (q : ℤ), ?_, ?_⟩
      · have hy_eq : y = y' + (kNat : ℝ) / (q : ℝ) + ((N / (q : ℤ) : ℤ) : ℝ) := by
          have hNr : (N : ℝ) = (q : ℝ) * ((N / (q : ℤ) : ℤ) : ℝ) + (kNat : ℝ) := by exact_mod_cast hN_eq
          dsimp only [y']
          rw [hNr, add_div]
          field_simp [hqr_pos.ne']
          ring
        linarith [hyp.1]
      · have hy_eq : y = y' + (kNat : ℝ) / (q : ℝ) + ((N / (q : ℤ) : ℤ) : ℝ) := by
          have hNr : (N : ℝ) = (q : ℝ) * ((N / (q : ℤ) : ℤ) : ℝ) + (kNat : ℝ) := by exact_mod_cast hN_eq
          dsimp only [y']
          rw [hNr, add_div]
          field_simp [hqr_pos.ne']
          ring
        linarith [hyp.2]
    · rintro ⟨p, hpM, k, m, hm1, hm2⟩
      have hp_b := hM_b p hpM
      -- Show N = m * q + k.val so y' ∈ [p.1, p.2]
      have hN_eq : N = m * (q : ℤ) + (k.val : ℤ) := by
        have hlo : (m * (q : ℤ) + (k.val : ℤ) : ℝ) < (q : ℝ) * (y - y₀) := by
          have h1 : (p.1 - y₀) + (k.val : ℝ) / (q : ℝ) + (m : ℝ) ≤ y - y₀ := by linarith
          have h2 : (q : ℝ) * ((p.1 - y₀) + (k.val : ℝ) / (q : ℝ) + (m : ℝ)) ≤ (q : ℝ) * (y - y₀) :=
            mul_le_mul_of_nonneg_left h1 hqr_pos.le
          have h3 : (q : ℝ) * (p.1 - y₀) > 0 := mul_pos hqr_pos (by linarith [hp_b.1])
          have h4 : (q : ℝ) * ((k.val : ℝ) / (q : ℝ)) = (k.val : ℝ) := by field_simp [hqr_pos.ne']
          push_cast; nlinarith
        have hhi : (q : ℝ) * (y - y₀) < (m * (q : ℤ) + (k.val : ℤ) : ℝ) + 1 := by
          have h1 : y - y₀ ≤ (p.2 - y₀) + (k.val : ℝ) / (q : ℝ) + (m : ℝ) := by linarith
          have h2 : (q : ℝ) * (y - y₀) ≤ (q : ℝ) * ((p.2 - y₀) + (k.val : ℝ) / (q : ℝ) + (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hqr_pos.le
          have h3 : (q : ℝ) * (p.2 - y₀) < 1 := by
            have : p.2 - y₀ < 1 / (q : ℝ) := by linarith [hp_b.2.2]
            have := mul_lt_mul_of_pos_left this hqr_pos
            field_simp [hqr_pos.ne'] at this
            linarith
          have h4 : (q : ℝ) * ((k.val : ℝ) / (q : ℝ)) = (k.val : ℝ) := by field_simp [hqr_pos.ne']
          push_cast; nlinarith
        have hlo' : ((m * (q : ℤ) + (k.val : ℤ) : ℤ) : ℝ) ≤ (q : ℝ) * (y - y₀) := by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hlo ⊢; linarith
        have hhi' : (q : ℝ) * (y - y₀) < ((m * (q : ℤ) + (k.val : ℤ) : ℤ) : ℝ) + 1 := by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hhi ⊢; linarith
        exact Int.floor_eq_iff.mpr ⟨hlo', hhi'⟩
      have hy'_eq : y' = y - (k.val : ℝ) / (q : ℝ) - (m : ℝ) := by
        dsimp only [y']
        rw [hN_eq]
        push_cast
        field_simp [hqr_pos.ne']
        ring
      have hyp : y' ∈ Set.Icc p.1 p.2 := ⟨by linarith, by linarith⟩
      obtain ⟨i, hiS, hri⟩ := hraw_iff.mpr ((hM_union y').mp ⟨p, hpM, hyp⟩)
      exact ⟨i, hiS, by rwa [hrho_eq i hiS]⟩


/-! ### Section 5: Minimal circle cover and Part 2 application -/

noncomputable def phi (w₁ w₂ cap u : ℝ) : ℝ :=
  if Int.fract u ≤ min w₁ w₂ then
    max 0 ((min w₁ cap + min w₂ cap) / 2 - Int.fract u)
  else 0

lemma phi_nonneg (w₁ w₂ cap u : ℝ) : 0 ≤ phi w₁ w₂ cap u := by
  unfold phi
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma phi_periodic (w₁ w₂ cap : ℝ) : Function.Periodic (phi w₁ w₂ cap) 1 := by
  intro u
  unfold phi
  rw [Int.fract_add_one]

lemma inArc_mono_of_subset {l₁ r₁ l₂ r₂ : ℝ} (hl : l₂ ≤ l₁) (hr : r₁ ≤ r₂) :
    ∀ y, inArc l₁ r₁ y → inArc l₂ r₂ y := by
  rintro y ⟨m, h1, h2⟩
  exact ⟨m, by linarith, by linarith⟩

lemma inArc_mono_of_shift_subset {l₁ r₁ l₂ r₂ : ℝ} (k : ℤ)
    (hl : l₂ ≤ l₁ + (k : ℝ)) (hr : r₁ + (k : ℝ) ≤ r₂) :
    ∀ y, inArc l₁ r₁ y → inArc l₂ r₂ y := by
  intro y hy
  rw [← inArc_add_int l₁ r₁ y k] at hy
  exact inArc_mono_of_subset hl hr y hy


end SameSlopeAux
