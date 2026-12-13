import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset Filter

private theorem smoothHarmonicBound {n : ℕ} {u : ℝ} (hu : 1 ≤ u) (hn : n ≤ ⌊u⌋₊) :
    (∑ i ∈ Icc 1 n, (i : ℝ)⁻¹) ≤ 1 + Real.log u := by
  calc
    _ ≤ ∑ i ∈ Icc 1 ⌊u⌋₊, (i : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn) (fun _ _ _ ↦ by positivity)
    _ = (harmonic ⌊u⌋₊ : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_floor_le_one_add_log u hu

private theorem smoothRowCount (h Q : ℕ) :
    (∑ q ∈ Icc 1 Q, if q ≤ h then (1 : ℝ) else 0) = (min Q h : ℕ) := by
  classical
  have hf : (Icc 1 Q).filter (fun q ↦ q ≤ h) = Icc 1 (min Q h) := by
    ext q
    simp [le_min_iff, and_assoc]
  rw [← sum_filter, hf]
  simp

private theorem smoothRectangleBound {X : ℝ} {N : ℕ} {P : Finset ℕ}
    (hX : 1 < X) (hN : (N : ℝ) ≤ X)
    (hP : ∀ p ∈ P, p.Prime ∧ X < (p : ℝ)^2) (D Q : ℕ) :
    (∑ p ∈ P, ∑ d ∈ Icc 1 D, ∑ q ∈ Icc 1 Q,
      if q ≤ N / (p * d) then (1 : ℝ) else 0) ≤
      (2 * Real.log 4 * X / Real.log X) *
        (∑ d ∈ Icc 1 D, (d : ℝ)⁻¹) * (∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹) := by
  classical
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hcount (d q : ℕ) (hd : 0 < d) (hq : 0 < q) :
      (∑ p ∈ P, if q ≤ N / (p * d) then (1 : ℝ) else 0) ≤
        (2 * Real.log 4 * X / Real.log X) * (d : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
    let T := X / ((d : ℝ) * (q : ℝ))
    let S := P.filter (fun p ↦ q ≤ N / (p * d))
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hsubset : S ⊆ Nat.primesLE ⌊T⌋₊ := by
      intro p hp
      have hp' := mem_filter.mp hp
      have hpP := hP p hp'.1
      have hmul := (Nat.le_div_iff_mul_le (Nat.mul_pos hpP.1.pos hd)).mp hp'.2
      have hmul' : (q : ℝ) * ((p : ℝ) * (d : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hmul
      refine Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hT).mpr ?_, hpP.1⟩
      apply (le_div_iff₀ (by positivity : 0 < (d : ℝ) * (q : ℝ))).mpr
      calc
        (p : ℝ) * ((d : ℝ) * (q : ℝ)) = (q : ℝ) * ((p : ℝ) * (d : ℝ)) := by ring
        _ ≤ N := hmul'
        _ ≤ X := hN
    have htheta : (S.card : ℝ) * (Real.log X / 2) ≤ Real.log 4 * T := by
      calc
        _ = ∑ p ∈ S, Real.log X / 2 := by simp
        _ ≤ ∑ p ∈ S, Real.log p := by
          apply sum_le_sum
          intro p hp
          have hpP := hP p (mem_filter.mp hp).1
          have hv := Real.log_le_log (zero_lt_one.trans hX) hpP.2.le
          rw [Real.log_pow] at hv
          norm_num at hv
          linarith only [hv]
        _ ≤ ∑ p ∈ Nat.primesLE ⌊T⌋₊, Real.log p :=
          sum_le_sum_of_subset_of_nonneg hsubset (fun p hp _ ↦
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
        _ = Chebyshev.theta T := (Chebyshev.theta_eq_sum_primesLE T).symm
        _ ≤ _ := Chebyshev.theta_le_log4_mul_x hT
    rw [← sum_filter]
    change (∑ p ∈ S, (1 : ℝ)) ≤ _
    simp only [sum_const, nsmul_eq_mul, mul_one]
    calc
      _ ≤ Real.log 4 * T / (Real.log X / 2) := (le_div_iff₀ (by positivity)).mpr htheta
      _ = _ := by
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        dsimp [T]
        field_simp [hdR, hqR, hlog.ne']
  rw [sum_comm (s := P)]
  simp_rw [sum_comm (s := P)]
  calc
    _ ≤ ∑ d ∈ Icc 1 D, ∑ q ∈ Icc 1 Q,
          (2 * Real.log 4 * X / Real.log X) * (d : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro q hq
      exact hcount d q (mem_Icc.mp hd).1 (mem_Icc.mp hq).1
    _ = _ := by
      simp_rw [← mul_sum, ← sum_mul]
      congr 1
      rw [mul_sum]

theorem Conjectures.Erdos.SmoothTriplesSmallRowMass : (by
  classical
  exact
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let P := fun X : ℝ => (Finset.Icc 2 (N X)).filter
      (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
    let R := fun X : ℝ => Real.log (Real.log X)
    let ds := fun (X : ℝ) (p : ℕ) => Finset.Icc 1 (min ⌊Real.log X⌋₊ (N X / p))
    let H := fun (X : ℝ) (p d : ℕ) => N X / (p*d)
    let Y := fun X : ℝ => X ^ (1 / Real.sqrt (R X) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      (∑ p ∈ P X, ∑ d ∈ ds X p,
        if d = 1 ∨ (H X p d : ℝ) ≤ Y X then (H X p d : ℝ) else 0)
        ≤ C * X * Real.sqrt (R X)) := by
  classical
  dsimp only
  refine ⟨12 * Real.log 4, by positivity, ?_⟩
  have hlarge : ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log (Real.log X) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  filter_upwards [hlarge, eventually_gt_atTop (1 : ℝ)] with X hR hX
  let L := Real.log X
  let R := Real.log L
  let s := Real.sqrt R
  let Y := X ^ (1 / s : ℝ)
  let N := ⌊X⌋₊ - 1
  let P := (Icc 2 N).filter (fun p : ℕ ↦ p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
  let H := fun p d : ℕ ↦ N / (p * d)
  let K := 2 * Real.log 4 * X / L
  change 1 ≤ R at hR
  change (∑ p ∈ P, ∑ d ∈ Icc 1 (min ⌊L⌋₊ (N / p)),
    if d = 1 ∨ (H p d : ℝ) ≤ Y then (H p d : ℝ) else 0) ≤ 12 * Real.log 4 * X * s
  have hL : 0 < L := Real.log_pos hX
  have hs : 1 ≤ s := by
    simpa [s] using Real.sqrt_le_sqrt hR
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsq : s ^ 2 = R := Real.sq_sqrt (zero_le_one.trans hR)
  have hsL : s ≤ L := by
    have h₁ := Real.log_le_sub_one_of_pos hL
    have h₂ : 0 ≤ s * (s - 1) := mul_nonneg hs0.le (sub_nonneg.mpr hs)
    change R ≤ L - 1 at h₁
    nlinarith only [h₁, h₂, hsq]
  have hL1 : 1 ≤ L := hs.trans hsL
  have hY : 1 ≤ Y := by
    dsimp [Y]
    rw [← Real.rpow_zero X]
    exact Real.rpow_le_rpow_of_exponent_le hX.le (by positivity)
  have hlogY : Real.log Y = L / s := by
    rw [show Y = X ^ (1 / s : ℝ) from rfl, Real.log_rpow (zero_lt_one.trans hX)]
    change 1 / s * L = L / s
    ring
  have hNfloor : N ≤ ⌊X⌋₊ := Nat.sub_le _ _
  have hN : (N : ℝ) ≤ X :=
    (Nat.cast_le.mpr hNfloor).trans (Nat.floor_le (zero_lt_one.trans hX).le)
  have hP : ∀ p ∈ P, p.Prime ∧ X < (p : ℝ)^2 := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact ⟨h.1, by exact_mod_cast h.2⟩
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let U := ∑ p ∈ P, ∑ d ∈ Icc 1 1, ∑ q ∈ Icc 1 N,
    if q ≤ H p d then (1 : ℝ) else 0
  let V := ∑ p ∈ P, ∑ d ∈ Icc 1 ⌊L⌋₊, ∑ q ∈ Icc 1 ⌊Y⌋₊,
    if q ≤ H p d then (1 : ℝ) else 0
  have hUV : (∑ p ∈ P, ∑ d ∈ Icc 1 (min ⌊L⌋₊ (N / p)),
      if d = 1 ∨ (H p d : ℝ) ≤ Y then (H p d : ℝ) else 0) ≤ U + V := by
    dsimp only [U, V]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    simp_rw [smoothRowCount]
    have hunit : (∑ d ∈ Icc 1 (min ⌊L⌋₊ (N / p)),
        if d = 1 then (H p d : ℝ) else 0) ≤ ∑ d ∈ Icc 1 1, (H p d : ℝ) := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
      intro d hd
      simp [(mem_filter.mp hd).2]
    have hshort : (∑ d ∈ Icc 1 (min ⌊L⌋₊ (N / p)),
        if (H p d : ℝ) ≤ Y then (H p d : ℝ) else 0) ≤
        ∑ d ∈ Icc 1 ⌊L⌋₊, ((min ⌊Y⌋₊ (H p d) : ℕ) : ℝ) := by
      let f := fun d ↦ ((min ⌊Y⌋₊ (H p d) : ℕ) : ℝ)
      refine (sum_le_sum (g := f) ?_).trans ?_
      · intro d _
        dsimp only [f]
        split_ifs with hd
        · have hh := (Nat.le_floor_iff (zero_le_one.trans hY)).mpr hd
          rw [min_eq_right hh]
        · positivity
      · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (min_le_left _ _))
          (fun _ _ _ ↦ by dsimp [f]; positivity)
    calc
      _ ≤ ∑ d ∈ Icc 1 (min ⌊L⌋₊ (N / p)),
          ((if d = 1 then (H p d : ℝ) else 0) +
           if (H p d : ℝ) ≤ Y then (H p d : ℝ) else 0) := by
        apply sum_le_sum
        intro d _
        by_cases hd : d = 1
        · subst d
          by_cases hh : (H p 1 : ℝ) ≤ Y <;> simp [hh]
        · by_cases hh : (H p d : ℝ) ≤ Y <;> simp [hd, hh]
      _ ≤ _ := by
        have hmin (d : ℕ) : min N (H p d) = H p d :=
          min_eq_right (Nat.div_le_self N (p * d))
        rw [sum_add_distrib]
        simpa only [hmin] using add_le_add hunit hshort
  have hU : U ≤ 4 * Real.log 4 * X * s := by
    have hb := smoothRectangleBound hX hN hP 1 N
    have hh := smoothHarmonicBound hX.le hNfloor
    calc
      U ≤ K * (∑ q ∈ Icc 1 N, (q : ℝ)⁻¹) := by
        simpa [U, H, K] using hb
      _ ≤ K * (2 * L) := mul_le_mul_of_nonneg_left (hh.trans (by change 1 + L ≤ 2 * L; linarith)) hK
      _ = 4 * Real.log 4 * X := by
        dsimp [K]
        field_simp
        norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs
  have hV : V ≤ 8 * Real.log 4 * X * s := by
    have hd : (∑ d ∈ Icc 1 ⌊L⌋₊, (d : ℝ)⁻¹) ≤ 2 * R :=
      (smoothHarmonicBound hL1 le_rfl).trans (by change 1 + R ≤ 2 * R; linarith)
    have hone : 1 ≤ L / s := (le_div_iff₀ hs0).mpr (by simpa using hsL)
    have hq : (∑ q ∈ Icc 1 ⌊Y⌋₊, (q : ℝ)⁻¹) ≤ 2 * (L / s) :=
      (smoothHarmonicBound hY le_rfl).trans (by rw [hlogY]; linarith)
    calc
      V ≤ K * (∑ d ∈ Icc 1 ⌊L⌋₊, (d : ℝ)⁻¹) * (∑ q ∈ Icc 1 ⌊Y⌋₊, (q : ℝ)⁻¹) :=
        smoothRectangleBound hX hN hP _ _
      _ ≤ K * (2 * R) * (2 * (L / s)) := by gcongr
      _ = _ := by
        rw [← hsq]
        dsimp [K]
        field_simp
        ring
  exact hUV.trans ((add_le_add hU hV).trans_eq (by ring))
