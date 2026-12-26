import Mathlib

open Finset Filter Real
open scoped Topology ArithmeticFunction.Moebius

namespace LiLiuFloorProof

private lemma harmonic_step_real (n : ℕ) :
    (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one, one_div]

private noncomputable def corr (c : ℝ) (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - log n - 1 / (2 * (n : ℝ) + c)

private lemma corr_limit (c : ℝ) :
    Tendsto (corr c) atTop (𝓝 eulerMascheroniConstant) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) + c) atTop atTop :=
    tendsto_atTop_add_const_right _ c
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hi : Tendsto (fun n : ℕ => (2 * (n : ℝ) + c)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht
  change Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n - 1 / (2 * (n : ℝ) + c))
    atTop (𝓝 eulerMascheroniConstant)
  simpa only [one_div, sub_zero] using tendsto_harmonic_sub_log.sub hi

private lemma corr_step (n : ℕ) (hn : 0 < n) :
    corr 0 n ≤ corr 0 (n + 1) ∧ corr 1 (n + 1) ≤ corr 1 n := by
  have hx : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu := self_le_sinh_iff.mpr
    (log_nonneg (show 1 ≤ ((n : ℝ) + 1) / n from
      (one_le_div hx).mpr (by linarith)))
  rw [sinh_log (by positivity), log_div (by positivity) hx.ne'] at hu
  have he : (((n : ℝ) + 1) / n - (((n : ℝ) + 1) / n)⁻¹) / 2 =
      1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) := by
    field_simp <;> ring
  rw [he] at hu
  have hl := le_log_one_add_of_nonneg (show 0 ≤ 1 / (n : ℝ) by positivity)
  rw [show 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / n by field_simp <;> ring,
    log_div (by positivity) hx.ne'] at hl
  have haux : 1 / ((n : ℝ) + 1) + 1 / (2 * (n : ℝ) + 1) -
      1 / (2 * ((n : ℝ) + 1) + 1) ≤ 2 * (1 / (n : ℝ)) / (1 / (n : ℝ) + 2) := by
    rw [show 2 * (1 / (n : ℝ)) / (1 / (n : ℝ) + 2) = 2 / (2 * (n : ℝ) + 1) by
      field_simp <;> ring]
    field_simp
    nlinarith
  have hhalf : 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1))) := by
    field_simp <;> ring
  simp only [corr, harmonic_step_real, Nat.cast_add, Nat.cast_one, add_zero]
  constructor
  · linarith only [hu, hhalf]
  · linarith only [hl, haux]

private lemma corr_bounds (n : ℕ) (hn : 0 < n) :
    corr 0 n ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ corr 1 n := by
  have h : ∀ m : ℕ, n ≤ m → corr 0 n ≤ corr 0 m ∧ corr 1 m ≤ corr 1 n := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ m hm ih =>
      obtain ⟨hu, hl⟩ := corr_step m (hn.trans_le hm)
      exact ⟨ih.1.trans hu, hl.trans ih.2⟩
  constructor
  · apply ge_of_tendsto (corr_limit 0)
    filter_upwards [eventually_ge_atTop n] with m hm using (h m hm).1
  · apply le_of_tendsto (corr_limit 1)
    filter_upwards [eventually_ge_atTop n] with m hm using (h m hm).2

private noncomputable def err (t : ℝ) (k : ℕ) : ℝ :=
  t * ((harmonic k : ℝ) - log t) - eulerMascheroniConstant * k

private lemma err_bounds (t : ℝ) (k : ℕ) (hk : 0 < k)
    (hkt : (k : ℝ) ≤ t) (htk : t ≤ (k : ℝ) + 1) :
    -(1 / 10 : ℝ) ≤ err t k ∧ err t k ≤ 1 / 2 := by
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hp : 0 < (k : ℝ) := by linarith
  have ht := hp.trans_le hkt
  have hu := (corr_bounds k hk).1
  simp only [corr, add_zero] at hu
  have hu' : (k : ℝ) * ((harmonic k : ℝ) - log k - eulerMascheroniConstant) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mp
      (show (harmonic k : ℝ) - log k - eulerMascheroniConstant ≤ 1 / (2 * (k : ℝ))
        by linarith only [hu])
    linarith only [h]
  have hl := (corr_bounds (k + 1) (by omega)).2
  simp only [corr, harmonic_step_real, Nat.cast_add, Nat.cast_one] at hl
  have hfrac : 2 / 5 / ((k : ℝ) + 1) ≤ 1 / (2 * ((k : ℝ) + 1) + 1) := by
    field_simp
    linarith
  have hl' : -(3 / 5 : ℝ) / ((k : ℝ) + 1) ≤
      (harmonic k : ℝ) - log ((k : ℝ) + 1) - eulerMascheroniConstant := by
    have he : -(3 / 5 : ℝ) / ((k : ℝ) + 1) =
        2 / 5 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1) := by ring
    rw [he]
    linarith only [hl, hfrac]
  unfold err
  constructor
  · have hlog := log_le_sub_one_of_pos (show 0 < t / ((k : ℝ) + 1) by positivity)
    rw [log_div ht.ne' (by positivity)] at hlog
    have hloss : -(3 / 5 : ℝ) ≤ t * (-(3 / 5 : ℝ) / ((k : ℝ) + 1)) := by
      field_simp
      linarith
    have hratio : t * (t / ((k : ℝ) + 1) - 1) ≤ (t - ((k : ℝ) + 1)) / 2 := by
      field_simp
      nlinarith only [mul_nonneg (show 0 ≤ 2 * t - ((k : ℝ) + 1) by linarith)
        (sub_nonneg.mpr htk)]
    linarith only [mul_le_mul_of_nonneg_left hl' ht.le, hloss, hratio,
      mul_le_mul_of_nonneg_left hlog ht.le,
      mul_le_mul_of_nonneg_right one_half_lt_eulerMascheroniConstant.le (sub_nonneg.mpr hkt)]
  · have hlog := log_le_sub_one_of_pos (show 0 < (k : ℝ) / t by positivity)
    rw [log_div hp.ne' ht.ne'] at hlog
    have h : t * (log k - log t) ≤ (k : ℝ) - t := by
      refine (mul_le_mul_of_nonneg_left hlog ht.le).trans_eq ?_
      rw [mul_sub, mul_div_cancel₀ _ ht.ne', mul_one]
    linarith only [hu', h, mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k)
      (sub_nonneg.mpr hkt)]

private lemma multiples (a b d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc a b, if d ∣ n then f n else 0) =
      ∑ j ∈ Ioc (a / d) (b / d), f (j * d) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => j * d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hl,
      (Nat.le_div_iff_mul_le hd).mp hu⟩, dvd_mul_left _ _⟩
  · intro i _ j _ hij
    exact mul_right_cancel₀ hd.ne' hij
  · intro n hn
    obtain ⟨hn, hdn⟩ := mem_filter.mp hn
    refine ⟨n / d, ?_, Nat.div_mul_cancel hdn⟩
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, Nat.div_mul_cancel hdn]
    exact mem_Ioc.mp hn

private lemma inversion (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 N, (μ d : ℝ) * ∑ j ∈ Ioc 0 (N / d), f (j * d)) = f 1 := by
  calc
    _ = ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, if d ∣ n then (μ d : ℝ) * f n else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [multiples 0 N d (mem_Ioc.mp hd).1 (fun n => (μ d : ℝ) * f n), Nat.zero_div,
        mul_sum]
    _ = ∑ n ∈ Ioc 0 N, if n = 1 then f n else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
      have he : (Ioc 0 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        rw [mem_filter, mem_Ioc]
        exact ⟨fun h => Nat.mem_divisors.mpr ⟨h.2, hn0.ne'⟩,
          fun h => ⟨⟨Nat.pos_of_mem_divisors h, (Nat.divisor_le h).trans hnN⟩,
            Nat.dvd_of_mem_divisors h⟩⟩
      have hm : (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
        have hz := ArithmeticFunction.coe_zeta_mul_apply
          (f := (μ : ArithmeticFunction ℝ)) (x := n)
        rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply] at hz
        exact hz.symm
      rw [← sum_filter, he, ← sum_mul, hm, ite_mul, one_mul, zero_mul]
    _ = f 1 := by rw [sum_ite_eq', if_pos (mem_Ioc.mpr ⟨by decide, hN⟩)]

private noncomputable def core (y : ℝ) (N d : ℕ) : ℝ :=
  (μ d : ℝ) * (y / d * (harmonic (N / d) : ℝ) - eulerMascheroniConstant * (N / d : ℕ))

private lemma core_sum (y : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Ioc 0 N, core y N d) = y - eulerMascheroniConstant := by
  have h := inversion N hN (fun n => y / n - eulerMascheroniConstant)
  simp only [Nat.cast_one, div_one] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun d _ => ?_
  have hi : Ioc 0 (N / d) = Icc 1 (N / d) := by
    ext j
    simp only [mem_Ioc, mem_Icc]
    omega
  have hs : y / d * (harmonic (N / d) : ℝ) =
      ∑ j ∈ Ioc 0 (N / d), y / ((j * d : ℕ) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum, hi]
    refine sum_congr rfl fun j _ => ?_
    rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  unfold core
  rw [hs, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul,
    mul_comm ((N / d : ℕ) : ℝ) eulerMascheroniConstant]

private lemma ramp (y : ℝ) (hy : 5 ≤ y) :
    y / 2 + 1 / 2 ≤ ∑ d ∈ Ioc 0 ⌊y⌋₊, (μ d : ℝ) * (y / d * log (y / d)) := by
  let N := ⌊y⌋₊
  have hy0 : 0 ≤ y := by linarith
  have hN : 5 ≤ N := (Nat.le_floor_iff hy0).mpr (by simpa using hy)
  let S : Finset ℕ := {2, 3, 5}
  have hs : S ⊆ Ioc 0 N := by
    intro d hd
    simp only [S, mem_insert, mem_singleton] at hd
    rw [mem_Ioc]
    omega
  let A (d : ℕ) := (μ d : ℝ) * (y / d * log (y / d))
  let B (d : ℕ) := 1 / 2 - (core y N d - A d)
  have hb (d : ℕ) (hd : d ∈ Ioc 0 N) : 0 ≤ B d ∧ (d ∈ S → 2 / 5 ≤ B d) := by
    obtain ⟨hd0, hdN⟩ := mem_Ioc.mp hd
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd0
    have ht : 1 ≤ y / d := (one_le_div hp).mpr ((Nat.le_floor_iff hy0).mp hdN)
    have hf : ⌊y / (d : ℝ)⌋₊ = N / d := Nat.floor_div_natCast y d
    have hk : 0 < N / d := by
      rw [← hf]
      exact Nat.floor_pos.mpr ht
    have hl := Nat.floor_le (show 0 ≤ y / d by positivity)
    have hu := Nat.lt_floor_add_one (y / d)
    rw [hf] at hl hu
    obtain ⟨h1, h2⟩ := err_bounds (y / d) (N / d) hk hl hu.le
    have he : B d = 1 / 2 - (μ d : ℝ) * err (y / d) (N / d) := by
      unfold B core A err
      ring
    rw [he]
    constructor
    · rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;>
        rw [h] <;> norm_num <;> linarith only [h1, h2]
    · intro h
      have prime : d.Prime := by
        simp only [S, mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl <;> decide
      rw [ArithmeticFunction.moebius_apply_prime prime]
      norm_num
      linarith only [h1]
  have hsum : 6 / 5 ≤ ∑ d ∈ Ioc 0 N, B d := by
    calc
      (6 / 5 : ℝ) = ∑ _d ∈ S, (2 / 5 : ℝ) := by norm_num [S]
      _ ≤ ∑ d ∈ S, B d := sum_le_sum fun d hd => (hb d (hs hd)).2 hd
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun d hd _ => (hb d hd).1
  change y / 2 + 1 / 2 ≤ ∑ d ∈ Ioc 0 N, A d
  unfold B at hsum
  rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul,
    sum_sub_distrib, core_sum y N (by omega)] at hsum
  have hn : (N : ℝ) ≤ y := Nat.floor_le hy0
  linarith only [hsum, hn, eulerMascheroniConstant_lt_two_thirds]

private lemma quotient_bounds (n d : ℕ) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
  rw [← Nat.floor_div_eq_div (K := ℝ) n d]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

private lemma window_term (a X d : ℕ) (y : ℝ) (hd : 0 < d) (hdy : (d : ℝ) ≤ y) :
    2 * (X : ℝ) * ((μ d : ℝ) * (y / d * log (y / d))) - y * y ≤
      y * ∑ n ∈ Ioc a (a + 2 * X), if d ∣ n then (μ d : ℝ) * log (y / d) else 0 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hd0 : 0 < (d : ℝ) := by linarith
  have hy := hd0.trans_le hdy
  have ht := (one_le_div hd0).mpr hdy
  let w := (μ d : ℝ) * log (y / d)
  have hw : |w| ≤ y := by
    have hm : |(μ d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    unfold w
    rw [abs_mul, abs_of_nonneg (log_nonneg ht)]
    calc
      _ ≤ 1 * log (y / d) := mul_le_mul_of_nonneg_right hm (log_nonneg ht)
      _ ≤ y := by
        have hdiv : y / d ≤ y := (div_le_iff₀ hd0).mpr (by nlinarith)
        linarith [log_le_sub_one_of_pos (show 0 < y / d by positivity)]
  let b := a + 2 * X
  let C : ℝ := ((b / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ)
  have hc : |2 * (X : ℝ) / d - C| ≤ 1 := by
    obtain ⟨ha1, ha2⟩ := quotient_bounds a d
    obtain ⟨hb1, hb2⟩ := quotient_bounds b d
    have he : (b : ℝ) / d = (a : ℝ) / d + 2 * (X : ℝ) / d := by
      simp only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div]
    rw [he] at hb1 hb2
    unfold C
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hwc : (2 * (X : ℝ) / d - C) * w ≤ y := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hc hw (abs_nonneg _) zero_le_one).trans (one_mul y).le
  have hcount : (∑ n ∈ Ioc a b, if d ∣ n then w else 0) = C * w := by
    have hab : a ≤ b := Nat.le_add_right _ _
    unfold C
    rw [multiples a b d hd (fun _ => w), sum_const, Nat.card_Ioc, nsmul_eq_mul,
      Nat.cast_sub (Nat.div_le_div_right hab)]
  change 2 * (X : ℝ) * ((μ d : ℝ) * (y / d * log (y / d))) - y * y ≤
    y * ∑ n ∈ Ioc a b, if d ∣ n then w else 0
  rw [hcount]
  calc
    _ = y * ((2 * (X : ℝ) / d - C) * w - y) + y * (C * w) := by
      unfold w
      ring
    _ ≤ _ := add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hy.le (sub_nonpos.mpr hwc))

end LiLiuFloorProof

open LiLiuFloorProof

theorem Conjectures.Legendre.LiLiuRampFloor : (by
  classical
  exact ∀ X : ℕ, 128 ≤ X →
    let W : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) *
      (Real.log X / 3 - Real.log d)
    let H := fun n : ℕ => ∑ d ∈ n.divisors.filter (fun d => d ^ 3 ≤ X), W d
    (1 : ℝ) * X ≤ ∑ n ∈ Finset.Ioo (X ^ 2) ((X + 1) ^ 2), H (n)) := by
  classical
  intro X hX W H
  have hx : 128 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx0 : 0 < (X : ℝ) := by linarith
  let y := exp (log (X : ℝ) / 3)
  have hy : 0 < y := exp_pos _
  have hy3 : y ^ 3 = (X : ℝ) := by
    unfold y
    rw [← exp_nat_mul, show ((3 : ℕ) : ℝ) * (log (X : ℝ) / 3) = log (X : ℝ) by
      norm_num <;> ring, exp_log hx0]
  have hy5 : 5 ≤ y := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 5) hy.le
      (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hy3]
    linarith
  let D := Ioc 0 ⌊y⌋₊
  let J := Ioc (X ^ 2) (X ^ 2 + 2 * X)
  have hJ : Ioo (X ^ 2) ((X + 1) ^ 2) = J := by
    ext n
    simp only [J, mem_Ioo, mem_Ioc]
    rw [show (X + 1) ^ 2 = X ^ 2 + 2 * X + 1 by ring]
    omega
  have hcut (d : ℕ) : d ≤ ⌊y⌋₊ ↔ d ^ 3 ≤ X := by
    rw [Nat.le_floor_iff hy.le, ← pow_le_pow_iff_left₀ (Nat.cast_nonneg d) hy.le
      (by decide : (3 : ℕ) ≠ 0), hy3]
    norm_cast
  let F (d n : ℕ) : ℝ := if d ∣ n then (μ d : ℝ) * log (y / d) else 0
  have hswap : (∑ n ∈ J, H n) = ∑ d ∈ D, ∑ n ∈ J, F d n := by
    rw [sum_comm (s := D) (t := J)]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1).ne'
    have he : n.divisors.filter (fun d => d ^ 3 ≤ X) = D.filter (fun d => d ∣ n) := by
      ext d
      simp only [D, mem_filter, mem_Ioc, hcut]
      exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1, h.2⟩, Nat.dvd_of_mem_divisors h.1⟩,
        fun h => ⟨Nat.mem_divisors.mpr ⟨h.2, hn0⟩, h.1.2⟩⟩
    unfold H F
    rw [he, ← sum_filter]
    refine sum_congr rfl fun d hd => ?_
    have hd0 := (mem_Ioc.mp (mem_filter.mp hd).1).1
    rw [log_div hy.ne' (show (d : ℝ) ≠ 0 by positivity)]
    simp only [W, y, log_exp]
  let A (d : ℕ) := (μ d : ℝ) * (y / d * log (y / d))
  have hwin : (∑ d ∈ D, (2 * (X : ℝ) * A d - y * y)) ≤
      ∑ d ∈ D, y * ∑ n ∈ J, F d n := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd0, hdN⟩ := mem_Ioc.mp hd
    exact window_term (X ^ 2) X d y hd0 ((Nat.le_floor_iff hy.le).mp hdN)
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_sum] at hwin
  have hsize : (D.card : ℝ) ≤ y := by
    rw [show D.card = ⌊y⌋₊ by simp [D]]
    exact Nat.floor_le hy.le
  have hmain : y / 2 + 1 / 2 ≤ ∑ d ∈ D, A d := ramp y hy5
  rw [one_mul, hJ, hswap]
  apply (mul_le_mul_iff_right₀ hy).mp
  refine le_trans ?_ hwin
  linarith only [mul_le_mul_of_nonneg_left hmain hx0.le,
    mul_le_mul_of_nonneg_right hsize (mul_self_nonneg y), hy3]
