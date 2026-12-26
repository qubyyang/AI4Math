import Mathlib

open Finset
open scoped BigOperators ComplexConjugate

private noncomputable def driftPhase (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private theorem drift_phase_add (x y : ℝ) :
    driftPhase (x + y) = driftPhase x * driftPhase y := by
  simp only [driftPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem drift_phase_pow (x : ℝ) (n : ℕ) :
    driftPhase x ^ n = driftPhase ((n : ℝ) * x) := by
  unfold driftPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem drift_phase_norm (x : ℝ) : ‖driftPhase x‖ = 1 := by
  have he : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
  rw [driftPhase, he, Complex.norm_exp_I_mul_ofReal]

private theorem drift_phase_int (k : ℤ) : driftPhase (k : ℝ) = 1 := by
  unfold driftPhase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem drift_phase_grid (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    driftPhase ((k : ℝ) / n) = 1 ↔ n ∣ k := by
  unfold driftPhase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / n : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / n by
    push_cast
    rw [mul_div_assoc]]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn

private theorem drift_phase_dist (x y : ℝ) :
    ‖driftPhase x - driftPhase y‖ ≤ 8 * |x - y| := by
  have he : driftPhase x = driftPhase (x - y) * driftPhase y := by
    rw [← drift_phase_add, sub_add_cancel]
  rw [he, ← sub_one_mul, Complex.norm_mul, drift_phase_norm, mul_one]
  have hz : driftPhase (x - y) =
      Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold driftPhase
    congr 1
    push_cast
    ring
  rw [hz]
  calc
    _ ≤ ‖2 * Real.pi * (x - y)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = (2 * Real.pi) * |x - y| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

private theorem drift_pow_dist {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (t : ℕ) :
    ‖a ^ t - b ^ t‖ ≤ (t : ℝ) * ‖a - b‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : a ^ (t + 1) - b ^ (t + 1) =
        (a ^ t - b ^ t) * a + b ^ t * (a - b) := by
      rw [pow_succ, pow_succ]
      ring
    rw [he]
    calc
      _ ≤ ‖(a ^ t - b ^ t) * a‖ + ‖b ^ t * (a - b)‖ := norm_add_le _ _
      _ ≤ _ := by
        simp only [Complex.norm_mul, norm_pow, ha, hb, mul_one, one_pow, one_mul,
          Nat.cast_succ, add_mul]
        linarith

private theorem drift_approx (x : ℝ) (K : ℕ) :
    ∃ n : ℕ, K < n ∧ ∃ p : ℤ, |(n : ℝ) * x - p| ≤ 1 / n := by
  let m : ℕ := (K + 1) ^ 3
  obtain ⟨p, q, hq, hqm, herr⟩ :=
    Real.exists_int_int_abs_mul_sub_le x (n := m) (by dsimp [m]; positivity)
  lift q to ℕ using hq.le
  have hq0 : 0 < q := by exact_mod_cast hq
  have hqm' : q ≤ m := by exact_mod_cast hqm
  push_cast at herr
  by_cases hK : K < q
  · refine ⟨q, hK, p, herr.trans ?_⟩
    have hle : (q : ℝ) ≤ m := by exact_mod_cast hqm'
    exact one_div_le_one_div_of_le (by exact_mod_cast hq0) (by linarith)
  · let d : ℕ := K + 1
    have hd : (0 : ℝ) < d := by dsimp [d]; positivity
    have hqd : (q : ℝ) ≤ d := by
      exact_mod_cast (show q ≤ d by dsimp [d]; omega)
    have hdq : 0 < d * q := Nat.mul_pos (by dsimp [d]; omega) hq0
    refine ⟨d * q, ?_, (d : ℤ) * p, ?_⟩
    · calc
        K < d := by dsimp [d]; omega
        _ ≤ d * q := le_trans (by simp) (Nat.mul_le_mul_left d hq0)
    · have hm : (m : ℝ) = (d : ℝ) ^ 3 := by
        dsimp [m, d]
        push_cast
        rfl
      have hprod : (d : ℝ) * ((d : ℝ) * q) ≤ (m : ℝ) + 1 := by
        rw [hm]
        nlinarith [mul_le_mul_of_nonneg_left hqd (sq_nonneg (d : ℝ))]
      have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
      push_cast
      rw [show (d : ℝ) * (q : ℝ) * x - (d : ℝ) * p =
        (d : ℝ) * ((q : ℝ) * x - p) by ring, abs_mul, abs_of_pos hd]
      calc
        _ ≤ (d : ℝ) * (1 / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left herr hd.le
        _ ≤ 1 / ((d : ℝ) * q) := by
          rw [mul_one_div, div_le_div_iff₀ hden (mul_pos hd hqR), one_mul]
          exact hprod

private theorem drift_round_grid {n : ℕ} (hn : 8 ≤ n) :
    ∃ y : ℕ → ℕ, Set.InjOn y (↑(range n) : Set ℕ) ∧
      (∀ j < n, n ^ 2 ≤ y j ∧ y j < 2 * n ^ 2 ∧ y j % 2 = 1) ∧
      ∀ j < n, |Real.log (y j : ℝ) / Real.log 2 -
        (Real.log ((n : ℝ) ^ 2) / Real.log 2 + (j : ℝ) / n)| ≤ 6 / (n : ℝ) ^ 2 := by
  let l : ℝ := Real.log 2
  have hl : (1 / 2 : ℝ) ≤ l := by dsimp [l]; linarith [Real.log_two_gt_d9]
  have hl0 : 0 < l := by linarith
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let X (j : ℕ) := (n : ℝ) ^ 2 * Real.exp (l * j / n)
  let y (j : ℕ) : ℕ := 2 * ⌊X j / 2⌋₊ + 3
  have hX (j : ℕ) : (n : ℝ) ^ 2 ≤ X j := by
    have h := Real.one_le_exp (x := l * (j : ℝ) / n) (by positivity)
    exact (mul_one ((n : ℝ) ^ 2)).symm.le.trans
      (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hX0 (j : ℕ) : 0 < X j := (pow_pos hn0 2).trans_le (hX j)
  have hy (j : ℕ) : X j < (y j : ℝ) ∧ (y j : ℝ) ≤ X j + 3 := by
    have h₁ := Nat.lt_floor_add_one (X j / 2)
    have h₂ := Nat.floor_le (div_nonneg (hX0 j).le (by norm_num : (0 : ℝ) ≤ 2))
    dsimp [y]
    push_cast
    constructor <;> linarith
  have hgap {i j : ℕ} (hij : i < j) : X i + 3 < X j := by
    have hd : (1 / 2 : ℝ) / n ≤ l * ((j : ℝ) - i) / n := by
      apply div_le_div_of_nonneg_right _ hn0.le
      have hdiff : (1 : ℝ) ≤ (j : ℝ) - i := by
        have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
        linarith
      exact hl.trans (by simpa using mul_le_mul_of_nonneg_left hdiff hl0.le)
    have hmul : (n : ℝ) / 2 ≤ X i * (l * ((j : ℝ) - i) / n) := by
      calc
        _ = (n : ℝ) ^ 2 * ((1 / 2 : ℝ) / n) := by field_simp [hn0.ne']
        _ ≤ _ := mul_le_mul (hX i) hd (by positivity) (hX0 i).le
    have hxj : X j = X i * Real.exp (l * ((j : ℝ) - i) / n) := by
      dsimp [X]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hmain := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (l * ((j : ℝ) - i) / n)) (hX0 i).le
    rw [← hxj] at hmain
    linarith [show X i * (l * ((j : ℝ) - i) / n + 1) =
      X i * (l * ((j : ℝ) - i) / n) + X i by ring]
  have hmono : StrictMono y := by
    intro i j hij
    have hh := (hy i).2.trans_lt ((hgap hij).trans (hy j).1)
    exact_mod_cast hh
  have hXn : X n = 2 * (n : ℝ) ^ 2 := by
    dsimp [X]
    rw [mul_div_cancel_right₀ _ hn0.ne']
    dsimp [l]
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  refine ⟨y, hmono.injective.injOn, ?_, ?_⟩
  · intro j hj
    constructor
    · exact_mod_cast (hX j).trans (hy j).1.le
    constructor
    · have htop := (hy j).2.trans_lt (hgap hj)
      rw [hXn] at htop
      exact_mod_cast htop
    · dsimp [y]
      omega
  · intro j _
    have hy0 : (0 : ℝ) < y j := (hX0 j).trans (hy j).1
    have hxlog : Real.log (X j) / l =
        Real.log ((n : ℝ) ^ 2) / l + (j : ℝ) / n := by
      dsimp [X]
      rw [Real.log_mul (pow_ne_zero _ hn0.ne') (Real.exp_ne_zero _), Real.log_exp]
      field_simp [hl0.ne', hn0.ne']
    change |Real.log (y j : ℝ) / l -
      (Real.log ((n : ℝ) ^ 2) / l + (j : ℝ) / n)| ≤ _
    rw [← hxlog, ← sub_div, abs_of_nonneg
      (div_nonneg (sub_nonneg.mpr (Real.log_le_log (hX0 j) (hy j).1.le)) hl0.le)]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 (hX0 j))
    rw [Real.log_div hy0.ne' (hX0 j).ne'] at hlog
    have hdelta : (y j : ℝ) / X j - 1 ≤ 3 / (n : ℝ) ^ 2 := by
      calc
        _ = ((y j : ℝ) - X j) / X j := by
          rw [sub_div, div_self (hX0 j).ne']
        _ ≤ 3 / X j := div_le_div_of_nonneg_right (by linarith [(hy j).2]) (hX0 j).le
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos hn0 2) (hX j)
    apply (div_le_iff₀ hl0).2
    calc
      _ ≤ 3 / (n : ℝ) ^ 2 := hlog.trans hdelta
      _ ≤ 6 / (n : ℝ) ^ 2 * l := by
        rw [div_mul_eq_mul_div₀]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

private theorem drift_geom {z : ℂ} {n : ℕ} (h : z ^ n = 1) (h' : z ≠ 1) :
    (∑ t ∈ range n, z ^ t) = 0 := by
  have hz := geom_sum_mul z n
  rw [h, sub_self] at hz
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h')

private theorem drift_grid_distinct {n : ℕ} (hn : 0 < n) :
    Set.InjOn (fun i : ℕ => driftPhase ((i : ℝ) / n)) (↑(range n) : Set ℕ) := by
  intro i hi j hj hij
  have hlt (a b : ℕ) (hab : a < b) (hb : b ∈ range n)
      (he : driftPhase ((a : ℝ) / n) = driftPhase ((b : ℝ) / n)) : False := by
    have hd : driftPhase ((↑(b - a) : ℝ) / n) = 1 := by
      have hp : driftPhase ((b : ℝ) / n) =
          driftPhase ((↑(b - a) : ℝ) / n) * driftPhase ((a : ℝ) / n) := by
        rw [← drift_phase_add, Nat.cast_sub hab.le, ← add_div, sub_add_cancel]
      have he' : (1 : ℂ) * driftPhase ((a : ℝ) / n) =
          driftPhase ((↑(b - a) : ℝ) / n) * driftPhase ((a : ℝ) / n) := by
        rw [one_mul, ← hp]
        exact he
      exact (mul_right_cancel₀ (Complex.exp_ne_zero _) he').symm
    have hdvd := (drift_phase_grid (b - a) hn.ne').mp hd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hdvd
    have := mem_range.mp hb
    omega
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hlt i j h hj hij)
  · exact h
  · exact False.elim (hlt j i h hi hij.symm)

private theorem drift_orthogonal {n : ℕ} (w a : ℕ → ℂ)
    (hwN : ∀ i ∈ range n, w i ^ n = 1)
    (hw : ∀ i ∈ range n, ‖w i‖ = 1)
    (hinj : Set.InjOn w (↑(range n) : Set ℕ))
    (ha : ∀ i ∈ range n, ‖a i‖ = 1) :
    (∑ t ∈ range n, ‖∑ i ∈ range n, a i * w i ^ t‖ ^ 2) = (n : ℝ) ^ 2 := by
  classical
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.ofReal_pow, Complex.mul_conj']
  have hwconj (i : ℕ) (hi : i ∈ range n) : w i * conj (w i) = 1 := by
    rw [Complex.mul_conj', hw i hi]
    norm_num
  have hk (i : ℕ) (hi : i ∈ range n) (j : ℕ) (hj : j ∈ range n) :
      (∑ t ∈ range n, (w i * conj (w j)) ^ t) = if i = j then (n : ℂ) else 0 := by
    split_ifs with hij
    · subst j
      simp [hwconj i hi]
    · apply drift_geom
      · rw [mul_pow, ← map_pow, hwN i hi, hwN j hj, map_one, mul_one]
      · intro he
        apply hij (hinj hi hj _)
        calc
          w i = (w i * conj (w j)) * w j := by
            rw [mul_assoc, mul_comm (conj (w j)) (w j), hwconj j hj, mul_one]
          _ = w j := by rw [he, one_mul]
  apply Complex.ofReal_injective
  calc
    _ = ∑ t ∈ range n, ∑ i ∈ range n, ∑ j ∈ range n,
        (a i * conj (a j)) * (w i * conj (w j)) ^ t := by
      simp only [Complex.ofReal_sum, hnorm, map_sum]
      apply sum_congr rfl
      intro t _
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [map_mul, map_pow, mul_pow]
      ring
    _ = ∑ i ∈ range n, ∑ j ∈ range n,
        (a i * conj (a j)) * (∑ t ∈ range n, (w i * conj (w j)) ^ t) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = ∑ _i ∈ range n, (n : ℂ) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_eq_single i]
      · rw [hk i hi i hi, ite_eq_left rfl, Complex.mul_conj', ha i hi]
        norm_num
      · intro j hj hji
        rw [hk i hi j hj, ite_eq_right (Ne.symm hji), mul_zero]
      · exact fun h => (h hi).elim
    _ = _ := by simp [pow_two, nsmul_eq_mul]

private theorem drift_sum_error {n t : ℕ} {u w a : ℕ → ℂ} {δ : ℝ}
    (hu : ∀ i ∈ range n, ‖u i‖ = 1) (hw : ∀ i ∈ range n, ‖w i‖ = 1)
    (ha : ∀ i ∈ range n, ‖a i‖ = 1) (he : ∀ i ∈ range n, ‖u i - w i‖ ≤ δ) :
    ‖(∑ i ∈ range n, a i * u i ^ t) - (∑ i ∈ range n, a i * w i ^ t)‖ ≤
      (n : ℝ) * ((t : ℝ) * δ) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range n, ‖a i * u i ^ t - a i * w i ^ t‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range n, (t : ℝ) * δ := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub, Complex.norm_mul, ha i hi, one_mul]
      exact (drift_pow_dist (hu i hi) (hw i hi) t).trans
        (mul_le_mul_of_nonneg_left (he i hi) (Nat.cast_nonneg _))
    _ = _ := by simp [nsmul_eq_mul]

private theorem drift_block {n : ℕ} (hn : 0 < n) (u w : ℕ → ℂ)
    (hu : ∀ i ∈ range n, ‖u i‖ = 1) (hw : ∀ i ∈ range n, ‖w i‖ = 1)
    (hwN : ∀ i ∈ range n, w i ^ n = 1)
    (hinj : Set.InjOn w (↑(range n) : Set ℕ))
    (he : ∀ i ∈ range n, ‖u i - w i‖ ≤ 48 / (n : ℝ) ^ 2) (m : ℕ) :
    (∑ t ∈ range n, ‖∑ i ∈ range n, u i ^ (m + t)‖ ^ 2) ≤ 4610 * (n : ℝ) ^ 2 := by
  let a (i : ℕ) := u i ^ m
  let G (t : ℕ) := ∑ i ∈ range n, a i * w i ^ t
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha (i : ℕ) (hi : i ∈ range n) : ‖a i‖ = 1 := by
    simp [a, norm_pow, hu i hi]
  have hs := drift_orthogonal w a hwN hw hinj ha
  change (∑ t ∈ range n, ‖G t‖ ^ 2) = _ at hs
  have hpt (t : ℕ) (ht : t ∈ range n) :
      ‖∑ i ∈ range n, u i ^ (m + t)‖ ^ 2 ≤ 2 * ‖G t‖ ^ 2 + 4608 := by
    have ht' : (t : ℝ) ≤ n := by exact_mod_cast (mem_range.mp ht).le
    have hb : (n : ℝ) * ((t : ℝ) * (48 / (n : ℝ) ^ 2)) ≤ 48 := by
      calc
        _ ≤ (n : ℝ) * ((n : ℝ) * (48 / (n : ℝ) ^ 2)) := by gcongr
        _ = 48 := by field_simp [hn0.ne']
    have herr := (drift_sum_error (t := t) hu hw ha he).trans hb
    simp only [a, ← pow_add] at herr
    let F := ∑ i ∈ range n, u i ^ (m + t)
    change ‖F - G t‖ ≤ 48 at herr
    have htriangle : ‖F‖ ≤ ‖G t‖ + 48 := by
      have hh := norm_add_le (F - G t) (G t)
      rw [sub_add_cancel] at hh
      linarith
    change ‖F‖ ^ 2 ≤ _
    have hsq := pow_le_pow_left₀ (norm_nonneg F) htriangle 2
    nlinarith [sq_nonneg (‖G t‖ - 48)]
  calc
    _ ≤ ∑ t ∈ range n, (2 * ‖G t‖ ^ 2 + 4608) := sum_le_sum hpt
    _ = 2 * (n : ℝ) ^ 2 + 4608 * n := by
      simp only [sum_add_distrib, ← mul_sum, hs, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn1)]

theorem Conjectures.Collatz.DriftGrid : (by
  classical
  exact (let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let D : ℕ → ℝ := fun h => ‖1 - (U 3) ^ h‖; let R : ℕ → Finset ℕ := fun H => (Finset.Icc 1 (2 * H)).filter (fun h => (H : ℝ) * D h ^ 100 ≤ 1); let P : Finset ℕ → ℕ → ℂ := fun S h => ∑ y ∈ S, U y ^ h; ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ N : ℕ, L < N ∧ ∃ S : Finset ℕ, S.card = N ∧ (∀ y ∈ S, N ^ 2 ≤ y ∧ y < 2 * N ^ 2 ∧ y % 2 = 1) ∧ (∀ H : ℕ, 1 ≤ H → (∑ h ∈ Finset.Icc 1 (2 * H), (D h) ^ 2 * ‖P S h‖ ^ 2) ≤ C * (H : ℝ) ^ (5 / 3 : ℝ)) ∧ N ∈ R N ∧ (N : ℝ) / 2 ≤ ‖P S N‖)) := by
  classical
  let f (y : ℕ) : ℝ := Real.log (y : ℝ) / Real.log 2
  let D (h : ℕ) : ℝ := ‖1 - driftPhase (f 3) ^ h‖
  refine ⟨(100000 : ℝ), by norm_num, ?_⟩
  intro L
  obtain ⟨N, hN, p, hp⟩ := drift_approx (f 3) (max L 4096)
  have hNB : 4096 < N := (le_max_right L 4096).trans_lt hN
  have hn : 0 < N := by omega
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hn
  have hnB : (4096 : ℝ) ≤ N := by exact_mod_cast (show 4096 ≤ N by omega)
  obtain ⟨y, hyinj, hy, hylog⟩ := drift_round_grid (n := N) (by omega)
  let b := Real.log ((N : ℝ) ^ 2) / Real.log 2
  let u (i : ℕ) := driftPhase (f (y i) - b)
  let w (i : ℕ) := driftPhase ((i : ℝ) / N)
  let F (h : ℕ) := ∑ i ∈ range N, u i ^ h
  let S := (range N).image y
  have hu (i : ℕ) (_ : i ∈ range N) : ‖u i‖ = 1 := drift_phase_norm _
  have hw (i : ℕ) (_ : i ∈ range N) : ‖w i‖ = 1 := drift_phase_norm _
  have hinj : Set.InjOn w (↑(range N) : Set ℕ) := drift_grid_distinct hn
  have hwN (i : ℕ) (_ : i ∈ range N) : w i ^ N = 1 := by
    change driftPhase ((i : ℝ) / N) ^ N = 1
    rw [drift_phase_pow, mul_comm (N : ℝ), div_mul_cancel₀ _ hn0.ne']
    simpa only [Nat.cast_one, div_one] using
      (drift_phase_grid (n := 1) i (by decide)).mpr (one_dvd i)
  have he (i : ℕ) (hi : i ∈ range N) : ‖u i - w i‖ ≤ 48 / (N : ℝ) ^ 2 := by
    have hlog := hylog i (mem_range.mp hi)
    change |f (y i) - (b + (i : ℝ) / N)| ≤ 6 / (N : ℝ) ^ 2 at hlog
    have h := drift_phase_dist (f (y i) - b) ((i : ℝ) / N)
    rw [sub_sub] at h
    calc
      ‖u i - w i‖ ≤ 8 * |f (y i) - (b + (i : ℝ) / N)| := h
      _ ≤ 8 * (6 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ = 48 / (N : ℝ) ^ 2 := by ring
  have hP (h : ℕ) : ‖∑ j ∈ S, driftPhase (f j) ^ h‖ = ‖F h‖ := by
    have hf (i : ℕ) : driftPhase (f (y i)) = driftPhase b * u i := by
      dsimp [u]
      rw [← drift_phase_add]
      congr 1
      ring
    dsimp [S, F]
    rw [sum_image hyinj]
    simp_rw [hf, mul_pow, ← mul_sum]
    rw [Complex.norm_mul, norm_pow, drift_phase_norm, one_pow, one_mul]
  have hD0 (h : ℕ) : 0 ≤ D h := norm_nonneg _
  have hD2 (h : ℕ) : D h ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖driftPhase (f 3) ^ h‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, drift_phase_norm, one_add_one_eq_two]
  have hDN : D N ≤ 8 / (N : ℝ) := by
    have h := drift_phase_dist ((N : ℝ) * f 3) (p : ℝ)
    rw [drift_phase_int, ← drift_phase_pow, norm_sub_rev] at h
    calc
      D N ≤ 8 * |(N : ℝ) * f 3 - (p : ℝ)| := h
      _ ≤ 8 * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = 8 / (N : ℝ) := by ring
  have hDNmul (k : ℕ) : D (N * k) ≤ (k : ℝ) * (8 / (N : ℝ)) := by
    have h := drift_pow_dist (a := driftPhase (f 3) ^ N) (b := (1 : ℂ))
      (by simp [norm_pow, drift_phase_norm]) (by simp) k
    simp only [one_pow, ← pow_mul] at h
    calc
      D (N * k) = ‖driftPhase (f 3) ^ (N * k) - 1‖ := norm_sub_rev _ _
      _ ≤ (k : ℝ) * D N := by
        simpa only [D, norm_sub_rev (1 : ℂ) (driftPhase (f 3) ^ N)] using h
      _ ≤ _ := mul_le_mul_of_nonneg_left hDN (Nat.cast_nonneg _)
  have hFN (h : ℕ) : ‖F h‖ ≤ (N : ℝ) := by
    exact (norm_sum_le _ _).trans_eq (by
      simp [norm_pow, u, drift_phase_norm])
  have herr (h : ℕ) : ‖F h - (∑ i ∈ range N, w i ^ h)‖ ≤ 48 * h / (N : ℝ) := by
    have h := drift_sum_error (t := h) (a := fun _ => 1) hu hw (by simp) he
    simp only [one_mul] at h
    exact h.trans_eq (by field_simp [hn0.ne'] <;> ring)
  have hG (h : ℕ) : (∑ i ∈ range N, w i ^ h) =
      if N ∣ h then (N : ℂ) else 0 := by
    let z := driftPhase ((h : ℝ) / N)
    have hz (i : ℕ) : w i ^ h = z ^ i := by
      dsimp [w, z]
      rw [drift_phase_pow, drift_phase_pow]
      congr 1
      ring
    simp_rw [hz]
    have hz1 : z = 1 ↔ N ∣ h := drift_phase_grid h hn.ne'
    split_ifs with hh
    · simp [hz1.mpr hh]
    · apply drift_geom _ (fun hh' => hh (hz1.mp hh'))
      dsimp [z]
      rw [drift_phase_pow, mul_comm (N : ℝ), div_mul_cancel₀ _ hn0.ne']
      simpa only [Nat.cast_one, div_one] using
        (drift_phase_grid (n := 1) h (by decide)).mpr (one_dvd h)
  have hpoint (h : ℕ) : D h * ‖F h‖ ≤ 96 * h / (N : ℝ) := by
    by_cases hh : N ∣ h
    · obtain ⟨k, rfl⟩ := hh
      calc
        _ ≤ ((k : ℝ) * (8 / (N : ℝ))) * (N : ℝ) :=
          mul_le_mul (hDNmul k) (hFN _) (norm_nonneg _) (by positivity)
        _ = (k : ℝ) * 8 := by rw [mul_assoc, div_mul_cancel₀ _ hn0.ne']
        _ ≤ 96 * (k : ℝ) := by
          calc
            (k : ℝ) * 8 = 8 * (k : ℝ) := mul_comm _ _
            _ ≤ 96 * (k : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k)
        _ = _ := by
          push_cast
          field_simp [hn0.ne'] <;> ring
    · have hf := herr h
      rw [hG, ite_eq_right hh, sub_zero] at hf
      calc
        _ ≤ 2 * (48 * h / (N : ℝ)) :=
          mul_le_mul (hD2 h) hf (norm_nonneg _) (by norm_num)
        _ = _ := by ring
  have hblocks (k : ℕ) :
      (∑ h ∈ range (k * N), ‖F h‖ ^ 2) ≤ (k : ℝ) * (4610 * (N : ℝ) ^ 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, Nat.cast_succ]
      exact (add_le_add ih (drift_block hn u w hu hw hwN hinj he (k * N))).trans_eq
        (by ring)
  refine ⟨N, (le_max_left L 4096).trans_lt hN, S, ?_, ?_, ?_, ?_, ?_⟩
  · exact (card_image_of_injOn hyinj).trans (card_range N)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact hy i (mem_range.mp hi)
  · intro H hH
    change (∑ h ∈ Icc 1 (2 * H), D h ^ 2 * ‖∑ j ∈ S, driftPhase (f j) ^ h‖ ^ 2)
      ≤ (100000 : ℝ) * (H : ℝ) ^ (5 / 3 : ℝ)
    simp_rw [hP]
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hH0 : (0 : ℝ) < H := by linarith
    let T := (H : ℝ) ^ (2 / 3 : ℝ)
    let V := (H : ℝ) ^ (5 / 3 : ℝ)
    have hT0 : 0 < T := Real.rpow_pos_of_pos hH0 _
    have hV0 : 0 < V := Real.rpow_pos_of_pos hH0 _
    have hTV : (H : ℝ) * T = V := by
      dsimp [T, V]
      calc
        _ = (H : ℝ) ^ (1 : ℝ) * (H : ℝ) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hH0]; congr 1; norm_num
    change (∑ h ∈ Icc 1 (2 * H), D h ^ 2 * ‖F h‖ ^ 2) ≤ 100000 * V
    have hT2V : T ^ 2 * V = (H : ℝ) ^ 3 := by
      dsimp [T, V]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH0.le, ← Real.rpow_add hH0,
        ← Real.rpow_natCast _ 3]
      congr 1
      norm_num
    by_cases hsmall : T ≤ (N : ℝ)
    · have hpt (h : ℕ) (hh : h ∈ Icc 1 (2 * H)) :
          D h ^ 2 * ‖F h‖ ^ 2 ≤ (192 * H / (N : ℝ)) ^ 2 := by
        have hc : (h : ℝ) ≤ 2 * H := by exact_mod_cast (mem_Icc.mp hh).2
        rw [← mul_pow]
        apply pow_le_pow_left₀ (mul_nonneg (hD0 h) (norm_nonneg _))
        exact (hpoint h).trans (by
          apply div_le_div_of_nonneg_right _ hn0.le
          linarith)
      calc
        _ ≤ ∑ _h ∈ Icc 1 (2 * H), (192 * H / (N : ℝ)) ^ 2 := sum_le_sum hpt
        _ = 73728 * ((H : ℝ) ^ 3 / (N : ℝ) ^ 2) := by
          have hcard : (Icc 1 (2 * H)).card = 2 * H := by
            rw [Nat.card_Icc] <;> omega
          simp only [sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          ring
        _ ≤ 100000 * V := by
          have hHV : (H : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ V := by
            apply (div_le_iff₀ (pow_pos hn0 2)).2
            rw [← hT2V, mul_comm V]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0.le hsmall 2) hV0.le
          linarith only [hHV, hV0]
    · have hnT : (N : ℝ) ≤ T := le_of_not_ge hsmall
      have hnH : (N : ℝ) ≤ H := hnT.trans (by
        dsimp [T]
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (2 / 3 : ℝ) ≤ 1)))
      let k := 2 * H / N + 1
      have hcover : Icc 1 (2 * H) ⊆ range (k * N) := by
        intro h hh
        have hh' := (mem_Icc.mp hh).2
        have hd := Nat.div_add_mod (2 * H) N
        have hm := Nat.mod_lt (2 * H) hn
        apply mem_range.mpr
        dsimp [k]
        rw [Nat.add_mul, one_mul, mul_comm (2 * H / N) N]
        omega
      have hk : (k : ℝ) * (N : ℝ) ≤ 3 * H := by
        have hd : ((2 * H / N : ℕ) : ℝ) * (N : ℝ) ≤ 2 * H := by
          exact_mod_cast Nat.div_mul_le_self (2 * H) N
        dsimp [k]
        push_cast
        linarith
      calc
        _ ≤ ∑ h ∈ Icc 1 (2 * H), 4 * ‖F h‖ ^ 2 := by
          apply sum_le_sum
          intro h _
          exact mul_le_mul_of_nonneg_right
            ((pow_le_pow_left₀ (hD0 h) (hD2 h) 2).trans_eq (by norm_num)) (sq_nonneg _)
        _ ≤ ∑ h ∈ range (k * N), 4 * ‖F h‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hcover (by intros; positivity)
        _ ≤ 4 * ((k : ℝ) * (4610 * (N : ℝ) ^ 2)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hblocks k) (by norm_num)
        _ = 18440 * (((k : ℝ) * (N : ℝ)) * (N : ℝ)) := by ring
        _ ≤ 18440 * ((3 * (H : ℝ)) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hn0.le) (by norm_num)
        _ = 55320 * ((H : ℝ) * (N : ℝ)) := by ring
        _ ≤ 55320 * V := by
          rw [← hTV]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnT hH0.le) (by norm_num)
        _ ≤ 100000 * V := mul_le_mul_of_nonneg_right (by norm_num) hV0.le
  · change N ∈ (Icc 1 (2 * N)).filter (fun h => (N : ℝ) * D h ^ 100 ≤ 1)
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr (by omega), ?_⟩
    have hd1 : D N ≤ 1 := hDN.trans ((div_le_iff₀ hn0).2 (by linarith))
    have hd98 : D N ^ 98 ≤ 1 := by
      simpa using pow_le_pow_left₀ (hD0 N) hd1 98
    have hd100 : D N ^ 100 ≤ D N ^ 2 := by
      rw [show (100 : ℕ) = 2 + 98 by decide, pow_add]
      exact (mul_le_mul_of_nonneg_left hd98 (sq_nonneg _)).trans_eq (mul_one _)
    calc
      _ ≤ (N : ℝ) * D N ^ 2 := mul_le_mul_of_nonneg_left hd100 hn0.le
      _ ≤ (N : ℝ) * (8 / (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hD0 N) hDN 2) hn0.le
      _ = 64 / (N : ℝ) := by field_simp [hn0.ne'] <;> ring
      _ ≤ 1 := (div_le_iff₀ hn0).2 (by linarith)
  · change (N : ℝ) / 2 ≤ ‖∑ j ∈ S, driftPhase (f j) ^ N‖
    rw [hP]
    have hh := herr N
    rw [hG, ite_eq_left (dvd_refl N), mul_div_cancel_right₀ _ hn0.ne'] at hh
    have ht := norm_sub_le (F N) (F N - (N : ℂ))
    rw [sub_sub_cancel, Complex.norm_natCast] at ht
    linarith only [ht, hh, hnB]
