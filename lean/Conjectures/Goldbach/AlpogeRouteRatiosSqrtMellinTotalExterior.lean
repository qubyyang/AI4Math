import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinActualTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
import Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget

open Finset

namespace SqrtTotalConductor

theorem inv_sq_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), ((q : ℝ) ^ 2)⁻¹) ≤ 2 := by
  let f (q : ℕ) : ℝ := (q : ℝ)⁻¹
  let D := N.divisors.filter fun q => 3 ≤ q
  have hsub : D ⊆ Ico 1 (N + 1) := by
    intro q hq
    obtain ⟨hqN, h3⟩ := mem_filter.mp hq
    exact mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hqN))⟩
  have hpoint (q : ℕ) (hq : q ∈ Ico 1 (N + 1)) :
      ((q : ℝ) ^ 2)⁻¹ ≤ 2 * (f q - f (q + 1)) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Ico.mp hq).1
    dsimp [f]
    push_cast
    field_simp
    linarith
  calc
    _ ≤ ∑ q ∈ Ico 1 (N + 1), ((q : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ ∑ q ∈ Ico 1 (N + 1), 2 * (f q - f (q + 1)) := sum_le_sum hpoint
    _ = 2 * (f 1 - f (N + 1)) := by
      rw [← mul_sum, sum_Ico_eq_sub _ (show 1 ≤ N + 1 by omega)]
      simp only [sum_range_sub', sub_sub_sub_cancel_left]
    _ ≤ 2 := by
      have : 0 ≤ f (N + 1) := by dsimp [f]; positivity
      simp only [f, Nat.cast_one, inv_one] at *
      linarith

theorem normalized_weight (N : ℕ) (hN : 4096 ≤ N) (η : ℝ) (hη : η ≤ 1 / 16)
    (hbudget : ((N : ℝ) / (N.totient : ℝ)) *
        (∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ)) ≤
      64 * (N : ℝ) ^ (1 / 16 : ℝ)) :
    (N : ℝ) ^ (2 * η) / (N.totient : ℝ) ≤ 1 := by
  have hx : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have ht : 0 < (N.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
  have hsum : (1 : ℝ) ≤ ∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have hmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    calc
      _ = ((N : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [div_self hx.ne', Real.one_rpow]
      _ ≤ _ := single_le_sum (fun d _ => Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg d) hx.le) _) hmem
  have hratio : (N : ℝ) / (N.totient : ℝ) ≤ 64 * (N : ℝ) ^ (1 / 16 : ℝ) := by
    exact (le_mul_of_one_le_right (div_nonneg hx.le ht.le) hsum).trans hbudget
  have hx4096 : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : (64 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    norm_num only [show (64 : ℝ) ^ 2 = 4096 by norm_num]
    exact hx4096
  have hcomp : (64 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * η - 1 / 16 : ℝ) :=
    hs.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith))
  have hratio' : (N : ℝ) / (N.totient : ℝ) ≤ (N : ℝ) ^ (1 - 2 * η : ℝ) := by
    apply hratio.trans
    calc
      _ ≤ (N : ℝ) ^ (1 - 2 * η - 1 / 16 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_right hcomp (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  apply (div_le_one ht).mpr
  have hh := (div_le_iff₀ ht).mp hratio'
  have hpower : (N : ℝ) ^ (2 * η) * (N : ℝ) ^ (1 - 2 * η : ℝ) = N := by
    rw [← Real.rpow_add hx, show 2 * η + (1 - 2 * η) = 1 by ring, Real.rpow_one]
  apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hx (1 - 2 * η))).mp
  rw [hpower]
  exact hh.trans_eq (mul_comm _ _)

end SqrtTotalConductor

namespace SqrtTotalConductor

theorem total (N : ℕ) (hN : 4096 ≤ N) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 16) (F : ℕ → ℝ)
    (hbudget : ((N : ℝ) / (N.totient : ℝ)) *
        (∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ)) ≤
      64 * (N : ℝ) ^ (1 / 16 : ℝ))
    (hF : ∀ q ≥ 3, F q ≤ (2 : ℝ) ^ (-94 : ℝ) / ((q : ℝ) ^ 2 * η ^ 2)) :
    (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), F q) ≤ (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := by
  let D := N.divisors.filter fun q => 3 ≤ q
  let C := (2 : ℝ) ^ (-94 : ℝ) / η ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : (∑ q ∈ D, F q) ≤ C * 2 := by
    calc
      _ ≤ ∑ q ∈ D, C * ((q : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro q hq
        have hq3 := (mem_filter.mp hq).2
        have hh := hF q hq3
        simpa only [C, div_eq_mul_inv, mul_inv_rev, mul_assoc] using hh
      _ = C * ∑ q ∈ D, ((q : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_sq_sum N (by omega)) hC
  have hw := normalized_weight N hN η hη' hbudget
  calc
    _ ≤ ((N : ℝ) ^ (2 * η) / (N.totient : ℝ)) * (C * 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ C * 2 := mul_le_of_le_one_left (by positivity) hw
    _ = (2 : ℝ) ^ (-93 : ℝ) / η ^ 2 := by
      dsimp only [C]
      rw [div_mul_eq_mul_div, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (sq_nonneg _)

end SqrtTotalConductor

namespace SqrtTotalActualScalar

noncomputable def tailA (k a b x : ℝ) : ℝ :=
  a / k + (5*a+b)*(x/k+1/k^2) +
    (4*a+5*b)*(x^2/k+2*x/k^2+2/k^3) +
    4*b*(x^3/k+3*x^2/k^2+6*x/k^3+6/k^4)

private theorem tailA_le {a b U x : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hU : 0 ≤ U) (hx : 0 ≤ x)
    (haU : a ≤ 11*U) (hbU : b ≤ U) :
    tailA (5/4) a b x ≤ 256*(x+1)^3*U := by
  have h0 : a/(5/4 : ℝ) ≤ 11*U := (div_le_self ha (by norm_num)).trans haU
  have h1 : x/(5/4 : ℝ)+1/(5/4 : ℝ)^2 ≤ x+1 := by
    norm_num
    linarith
  have h2 : x^2/(5/4 : ℝ)+2*x/(5/4 : ℝ)^2+2/(5/4 : ℝ)^3 ≤ x^2+2*x+2 := by
    norm_num
    nlinarith [sq_nonneg x]
  have h3 : x^3/(5/4 : ℝ)+3*x^2/(5/4 : ℝ)^2+6*x/(5/4 : ℝ)^3+6/(5/4 : ℝ)^4 ≤
      x^3+3*x^2+6*x+6 := by
    norm_num
    nlinarith [sq_nonneg x, pow_nonneg hx 3]
  have hc1 : 5*a+b ≤ 56*U := by linarith
  have hc2 : 4*a+5*b ≤ 49*U := by linarith
  have hc3 : 4*b ≤ 4*U := by linarith
  calc
    tailA (5/4) a b x ≤
        11*U+56*U*(x+1)+49*U*(x^2+2*x+2)+4*U*(x^3+3*x^2+6*x+6) := by
      unfold tailA
      exact add_le_add (add_le_add (add_le_add h0
        (mul_le_mul hc1 h1 (by positivity) (by positivity)))
        (mul_le_mul hc2 h2 (by positivity) (by positivity)))
        (mul_le_mul hc3 h3 (by positivity) (by positivity))
    _ = (11+56*(x+1)+49*(x^2+2*x+2)+4*(x^3+3*x^2+6*x+6))*U := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hU
      nlinarith [sq_nonneg x, pow_nonneg hx 3]

theorem bound (q η : ℝ) (hq : 3 ≤ q) (hη : 0 < η) (hη' : η ≤ 1/16) :
    let L := Real.log (2*q)
    let m := 3/(2*η)-1
    let a := 2+5*(3/2-η)+m*(4+L/2)
    let b := m/4
    let k : ℝ := 5/4
    8*Real.exp 20*(20:ℝ)^(-2-2*η)*q*Real.exp (-k*(90*L))*
      tailA k a b 0*tailA k a b (90*L) ≤ 1 / ((2:ℝ)^100 * q^2 * η^2) := by
  intro L m a b k
  let R := 2*q
  have hqp : 0 < q := by linarith
  have hRp : 0 < R := by dsimp [R]; positivity
  have hqR : q ≤ R := by dsimp [R]; linarith
  have hR4 : 4 ≤ R := by dsimp [R]; linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hRp).2 (Real.exp_one_lt_three.le.trans (by
    dsimp [R]
    linarith))
  have hL0 : 0 ≤ L := by linarith
  have hLR : L ≤ R := Real.log_le_self hRp.le
  have hmη : m * η = 3/2-η := by
    dsimp [m]
    field_simp [hη.ne']
  have hm : 0 ≤ m := by
    apply nonneg_of_mul_nonneg_left _ hη
    rw [hmη]
    linarith
  have ha : 0 ≤ a := by
    dsimp only [a]
    have : 0 ≤ (3:ℝ)/2-η := by linarith
    positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have haU : a ≤ 11*(R/η) := by
    have h1 : (2+5*(3/2-η))*η ≤ 10*(1/16 : ℝ) :=
      mul_le_mul (by linarith) hη' hη.le (by norm_num)
    have h2 : (3/2-η)*(4+L/2) ≤ (3/2 : ℝ)*(4+L/2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hη]
    calc
      a*η = (2+5*(3/2-η))*η + (3/2-η)*(4+L/2) := by
        dsimp only [a]
        rw [add_mul, mul_right_comm m, hmη]
      _ ≤ _ := by linarith
  have hbU : b ≤ R/η := by
    rw [le_div_iff₀ hη]
    dsimp only [b]
    rw [div_mul_eq_mul_div, hmη]
    linarith
  have hA0 : tailA k a b 0 ≤ (2:ℝ)^8 * (R/η) := by
    have h := tailA_le ha hb (div_nonneg hRp.le hη.le) (by norm_num : 0 ≤ (0:ℝ)) haU hbU
    norm_num at h ⊢
    exact h
  have hAT : tailA k a b (90*L) ≤ (2:ℝ)^29 * R^3 * (R/η) := by
    have hT0 : 0 ≤ 90*L := by positivity
    have h := tailA_le ha hb (div_nonneg hRp.le hη.le) hT0 haU hbU
    refine h.trans ?_
    have hT : 90*L+1 ≤ 128*R := by linarith
    have hp := pow_le_pow_left₀ (show 0 ≤ 90*L+1 by positivity) hT 3
    calc
      256*(90*L+1)^3*(R/η) ≤ 256*(128*R)^3*(R/η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
      _ = _ := by ring
  have hAT0 : 0 ≤ tailA k a b (90*L) := by
    unfold tailA
    dsimp only [k]
    positivity
  have hA00 : 0 ≤ tailA k a b 0 := by
    unfold tailA
    dsimp only [k]
    positivity
  have hExp : Real.exp 20 ≤ (2:ℝ)^32 := by
    rw [show (20:ℝ) = (20:ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 20).trans (by norm_num)
  have hTwenty : (20:ℝ)^(-2-2*η) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hDecay : Real.exp (-k*(90*L)) ≤ 1/R^112 := by
    calc
      _ ≤ Real.exp (Real.log R * (-(112:ℝ))) := by
        apply Real.exp_le_exp.mpr
        change -(5/4 : ℝ)*(90*L) ≤ L*(-112)
        linarith
      _ = _ := by
        rw [← Real.rpow_def_of_pos hRp, Real.rpow_neg hRp.le, one_div, ← Real.rpow_natCast R 112]
        norm_num
  calc
    _ ≤ 8*(2:ℝ)^32*1*R*(1/R^112)*((2:ℝ)^8*(R/η))*((2:ℝ)^29*R^3*(R/η)) := by
      gcongr
    _ = (2:ℝ)^72 / (R^106*η^2) := by
      have hp : R^112 = R^106*R^6 := by rw [← pow_add]
      rw [hp]
      field_simp [hRp.ne', hη.ne']
      ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hBig : (2:ℝ)^172 ≤ R^104 :=
        (by norm_num : (2:ℝ)^172 ≤ (4:ℝ)^104).trans
          (pow_le_pow_left₀ (by norm_num) hR4 104)
      have hq2 := pow_le_pow_left₀ hqp.le hqR 2
      have h := mul_le_mul_of_nonneg_right (mul_le_mul hBig hq2 (by positivity) (by positivity))
        (sq_nonneg η)
      calc
        _ = (2:ℝ)^172*q^2*η^2 := by ring
        _ ≤ R^104*R^2*η^2 := h
        _ = _ := by rw [← pow_add, one_mul]

end SqrtTotalActualScalar

namespace SqrtTotalReflectedScalar

noncomputable def A (x : ℝ) : ℝ :=
  (1+x)^2/(5/4)+2*(1+x)/(5/4)^2+2/(5/4)^3

private theorem A_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A x := by
  unfold A
  positivity

private theorem A_le {x : ℝ} (hx : 0 ≤ x) : A x ≤ 4 * (1+x)^2 := by
  unfold A
  norm_num
  nlinarith only [hx, sq_nonneg x]

theorem conductor_power {q η : ℝ} (hq : 3 ≤ q) (hη : 0 < η) (hη' : η ≤ 1/16) :
    (q / Real.pi) ^ (-2 * η) ≤ 2 := by
  have hbase : (1/2 : ℝ) ≤ q / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  calc
    _ ≤ (1/2 : ℝ) ^ (-2*η) := Real.rpow_le_rpow_of_nonpos (by norm_num) hbase (by linarith)
    _ = (2 : ℝ) ^ (2*η) := by
      rw [show -2*η = -(2*η) by ring, Real.rpow_neg_eq_inv_rpow]
      norm_num
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := Real.rpow_one _

private theorem decay_bound {q : ℝ} (hq : 3 ≤ q) :
    Real.exp (-(5/4 : ℝ) * (90 * Real.log (2*q))) ≤ 1 / (2*q)^(112 : ℕ) := by
  have hq0 : 0 < 2*q := by linarith
  have hlog0 : 0 ≤ Real.log (2*q) := Real.log_nonneg (by linarith)
  calc
    _ ≤ Real.exp (Real.log (2*q) * (-(112 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (2*q) ^ (-(112 : ℝ)) := (Real.rpow_def_of_pos hq0 _).symm
    _ = _ := by
      rw [Real.rpow_neg hq0.le]
      norm_num [Real.rpow_natCast, one_div]

private theorem power_comparison {q η : ℝ} (hq : 3 ≤ q) (hη : 0 < η) :
    (2 : ℝ)^(83 : ℕ) * q^7 / (2*q)^112 / η^2 ≤
      (2 : ℝ)^(-95 : ℝ) / (q^2 * η^2) := by
  have h2q : (2 : ℝ) ≤ q := by linarith
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hpow : (2 : ℝ)^(66 : ℕ) ≤ q^103 :=
    (pow_le_pow_left₀ (by norm_num) h2q 66).trans
      (pow_le_pow_right₀ hq1 (by norm_num))
  have hh := mul_le_mul_of_nonneg_right hpow
    (show 0 ≤ (2 : ℝ)^112 * q^9 * η^2 by positivity)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h95 : (2 : ℝ)^(95 : ℝ) = (2 : ℝ)^(95 : ℕ) := by
    exact Real.rpow_natCast 2 95
  rw [h95, ← one_div ((2 : ℝ)^(95 : ℕ)), div_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_pow]
  calc
    _ = (2 : ℝ)^(66 : ℕ) * ((2 : ℝ)^112 * q^9 * η^2) := by ring
    _ ≤ q^103 * ((2 : ℝ)^112 * q^9 * η^2) := hh
    _ = _ := by ring

theorem bound {q η m B : ℝ} (hq : 3 ≤ q) (hη : 0 < η) (hη' : η ≤ 1/16)
    (hm0 : 0 ≤ m) (hm : m ≤ q) (hB0 : 0 ≤ B) (hB : B ≤ 20*q^4) :
    let T := 90 * Real.log (2*q)
    128 * Real.pi * Real.exp 24 * (20 : ℝ)^(-2-2*η) *
      (q/Real.pi)^(-2*η) * m * B * (1+1/(2*η))*(1/(2*η)+8/7) *
      Real.exp (-(5/4 : ℝ)*T) * A 0 * A T ≤
      (2 : ℝ)^(-95 : ℝ)/(q^2*η^2) := by
  dsimp only
  let T := 90 * Real.log (2*q)
  have hq0 : 0 < q := by linarith
  have hT0 : 0 ≤ T := by
    unfold T
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hT : 1 + T ≤ 256*q := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 2*q by positivity)
    unfold T
    linarith
  have hAT : A T ≤ 4*(256*q)^2 := (A_le hT0).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 2) (by norm_num))
  have hA0 : A 0 ≤ 4 := by simpa using (A_le (x := 0) le_rfl)
  have hApos := A_nonneg hT0
  have hA0pos := A_nonneg (x := 0) le_rfl
  have h24 : Real.exp 24 ≤ (4 : ℝ)^(24 : ℕ) := by
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
    have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he 24
    rwa [← Real.exp_nat_mul, mul_one] at hp
  have h20 : (20 : ℝ)^(-2-2*η) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20)
        (show -2 - 2*η ≤ 0 by linarith)
  have hqp := conductor_power hq hη hη'
  have hd₁ : 1+1/(2*η) ≤ 1/η := by
    have hh : 1+1/(2*η) = (η+1/2)/η := by field_simp
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have hd₂ : 1/(2*η)+8/7 ≤ 1/η := by
    have hh : 1/(2*η)+8/7 = (1/2+(8/7)*η)/η := by field_simp
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have hdec := decay_bound hq
  have hB' : B ≤ 32*q^4 := hB.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  change 128 * Real.pi * Real.exp 24 * (20 : ℝ)^(-2-2*η) *
    (q/Real.pi)^(-2*η) * m * B * (1+1/(2*η))*(1/(2*η)+8/7) *
    Real.exp (-(5/4 : ℝ)*T) * A 0 * A T ≤ (2 : ℝ)^(-95 : ℝ)/(q^2*η^2)
  calc
    _ ≤ 128 * 4 * (4 : ℝ)^(24 : ℕ) * 1 * 2 * q * (32*q^4) *
        (1/η) * (1/η) * (1/(2*q)^112) * 4 * (4*(256*q)^2) := by
      gcongr
      exact Real.pi_lt_four.le
    _ = (2 : ℝ)^(83 : ℕ) * q^7 / (2*q)^112 / η^2 := by ring
    _ ≤ _ := power_comparison hq hη

end SqrtTotalReflectedScalar

open MeasureTheory
open scoped Classical

namespace SqrtTotalCombine

theorem parity_count_le (q : ℕ) [NeZero q] :
    let num := fun e : ℕ => (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    num 0 + num 1 ≤ q := by
  dsimp only
  let P (e : ℕ) : Finset (DirichletCharacter ℂ q) := Finset.univ.filter (fun χ =>
    χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ e)
  change (P 0).card + (P 1).card ≤ q
  have hd : Disjoint (P 0) (P 1) := by
    rw [Finset.disjoint_left]
    intro χ h₀ h₁
    have he := (Finset.mem_filter.mp h₀).2.2
    have ho := (Finset.mem_filter.mp h₁).2.2
    rw [pow_zero] at he
    rw [pow_one] at ho
    exact (by norm_num : (1 : ℂ) ≠ -1) (he.symm.trans ho)
  rw [← Finset.card_union_of_disjoint hd]
  have h : (P 0 ∪ P 1).card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
  exact h.trans (Nat.totient_le q)

theorem norm_parity_coefficients_le (q : ℕ) [NeZero q] :
    let num := fun e : ℕ => (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    ‖(num 0 : ℂ)‖ + ‖-(num 1 : ℂ)‖ ≤ (q : ℝ) := by
  dsimp only
  simp only [norm_neg, Complex.norm_natCast]
  exact_mod_cast parity_count_le q

theorem reflected_eq (W x₀ y₀ x₁ y₁ K : ℂ) (n₀ n₁ : ℕ) :
    W * ((n₀ : ℂ) * x₀ * y₀ - (n₁ : ℂ) * x₁ * y₁) * K =
      W * ((n₀ : ℂ) * x₀ * y₀ + (-(n₁ : ℂ)) * x₁ * y₁) * K := by ring

/-- Integrate the two norms over the same exterior and use their separate bounds. -/
theorem exterior_le {α : Type*} [MeasureSpace α] {f g : α → ℂ} {E : Set α}
    (hf : Integrable f) (hg : Integrable g) {q η : ℝ}
    (hq : 0 < q) (hη : 0 < η)
    (hfE : (∫ p in E, ‖f p‖) ≤ 1 / ((2 : ℝ)^100 * q^2 * η^2))
    (hgE : (∫ p in E, ‖g p‖) ≤ (2 : ℝ)^(-95 : ℝ) / (q^2 * η^2)) :
    (∫ p in E, ‖f p‖ + ‖g p‖) ≤ (2 : ℝ)^(-94 : ℝ) / (q^2 * η^2) := by
  rw [integral_add hf.norm.integrableOn hg.norm.integrableOn]
  refine (add_le_add hfE hgE).trans ?_
  have hpow (n : ℕ) : (2 : ℝ)^(-(n : ℝ)) = 1 / (2 : ℝ)^n := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hpow95 : (2 : ℝ)^(-95 : ℝ) = 1 / (2 : ℝ)^95 := by
    calc
      _ = (2 : ℝ)^(-((95 : ℕ) : ℝ)) := congrArg (fun y : ℝ => (2 : ℝ)^y) (by norm_num)
      _ = _ := hpow 95
  have hpow94 : (2 : ℝ)^(-94 : ℝ) = 1 / (2 : ℝ)^94 := by
    calc
      _ = (2 : ℝ)^(-((94 : ℕ) : ℝ)) := congrArg (fun y : ℝ => (2 : ℝ)^y) (by norm_num)
      _ = _ := hpow 94
  rw [hpow95, hpow94]
  have hd : 0 < q^2 * η^2 := by positivity
  calc
    _ = (1/(2:ℝ)^100 + 1/(2:ℝ)^95) / (q^2 * η^2) := by
      field_simp [hq.ne', hη.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hd.le

private theorem euler_factor_bound {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {p : ℕ} (hp : p.Prime) :
    0 ≤ (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2 ∧
    (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2 ≤ (p : ℝ)^4 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hhalf : (1/2 : ℝ) ≤ 1 - 1/(p:ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2]
  have hden : 0 < (1-1/(p:ℝ))^2 := sq_pos_of_pos (by linarith)
  have hm := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith : -1+δ ≤ 0)
  have hn := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith : -1-δ ≤ 0)
  have hnum : (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ)) ≤ 4 := by
    have h := mul_le_mul (show 1+(p:ℝ)^(-1+δ)≤2 by linarith)
      (show 1+(p:ℝ)^(-1-δ)≤2 by linarith) (by positivity) (by norm_num : (0:ℝ)≤2)
    norm_num at h
    exact h
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hhalf 2
  have hpow : (16 : ℝ) ≤ (p : ℝ)^4 := by
    simpa only [show (2:ℝ)^4=16 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 4
  refine ⟨by positivity, (div_le_iff₀ hden).mpr ?_⟩
  calc
    _ ≤ 4 := hnum
    _ ≤ 16 * (1-1/(p:ℝ))^2 := by linarith
    _ ≤ _ := by
      rw [mul_comm ((p:ℝ)^4) ((1-1/(p:ℝ))^2), mul_comm (16:ℝ) ((1-1/(p:ℝ))^2)]
      exact mul_le_mul_of_nonneg_left hpow hden.le

theorem euler_bound (q : ℕ) (hq : 0 < q) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    let B := 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    0 ≤ B ∧ B ≤ 20 * (q : ℝ)^4 := by
  dsimp only
  have he (p : ℕ) (hp : p ∈ q.primeFactors) := euler_factor_bound hδ hδ' (Nat.prime_of_mem_primeFactors hp)
  constructor
  · exact mul_nonneg (by norm_num) (Finset.prod_nonneg (fun p hp => (he p hp).1))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Finset.prod_le_prod₀ (fun p hp => (he p hp).1) (fun p hp => (he p hp).2)).trans ?_
    rw [Finset.prod_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

end SqrtTotalCombine

/- The exterior integral uses the verified actual and reflected square-root
   tail estimates at commits 3f4d88d43 and 1d1e3da4a, respectively. The actual
   tail uses the Alpöge–Claude GRH formalization. -/
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinTotalExterior : (by
  classical
  exact
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let K := fun (q : ℕ) (s t : ℂ) =>
      ζq q (2-s-t) * ζq q (s+t) * Aq q (1-t) (1-s) s t /
        (∏ p ∈ q.primeFactors, (1-1/(p : ℂ)))^2
    let B := fun (q : ℕ) (δ : ℝ) => 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let X := fun (q e : ℕ) (s : ℂ) => ((q : ℂ)/(Real.pi : ℂ))^(1/2-s) *
      Complex.Gamma ((1-s+(e : ℂ))/2) / Complex.Gamma ((s+(e : ℂ))/2)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    let num := fun (q : ℕ) [NeZero q] (e : ℕ) =>
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ)^e)).card
    let exterior := fun (q : ℕ) [NeZero q] (η : ℝ) =>
      let T := 90*Real.log (2*(q : ℝ))
      ∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|},
        let s := point η p.1
        let t := point η p.2
        ‖W s t * S q s t‖ +
        ‖W s t * ((num q 0 : ℂ)*X q 0 s*X q 0 t -
          (num q 1 : ℂ)*X q 1 s*X q 1 t) * K q s t‖
    ∀ η : ℝ, 0 < η → η ≤ 1/16 → ∀ N : ℕ, 4000000000000000000 ≤ N →
      let D := N.divisors.filter (fun q => 3 ≤ q)
      (N : ℝ)^(2*η) / (N.totient : ℝ) *
        (∑ q ∈ D, if hq : q = 0 then 0 else
          @exterior q ⟨hq⟩ η) ≤ (2 : ℝ)^(-90 : ℝ)/η^2) := by
  classical
  intro ζq Aq K B sinc w W X point S num exterior η hη hη₁ N hN D
  let F (q : ℕ) := if hq : q = 0 then 0 else @exterior q ⟨hq⟩ η
  have hF (q : ℕ) (hq : 3 ≤ q) :
      F q ≤ (2 : ℝ) ^ (-94 : ℝ) / ((q : ℝ) ^ 2 * η ^ 2) := by
    have hne : q ≠ 0 := by omega
    let : NeZero q := ⟨hne⟩
    simp only [F, dite_eq_right hne]
    have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < q := by linarith
    let T := 90 * Real.log (2 * (q : ℝ))
    have hT : 0 ≤ T := by
      dsimp [T]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    let c₀ : ℂ := (num q 0 : ℕ)
    let c₁ : ℂ := -((num q 1 : ℕ) : ℂ)
    let fa (p : ℝ × ℝ) := W (point η p.1) (point η p.2) * S q (point η p.1) (point η p.2)
    let fr (p : ℝ × ℝ) :=
      let s := point η p.1
      let t := point η p.2
      W s t * (c₀ * X q 0 s * X q 0 t + c₁ * X q 1 s * X q 1 t) * K q s t
    have hactual := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinActualTail η hη hη₁ q hq
    have hreflected := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
      q hq η T hη hη₁ hT c₀ c₁
    have hA0 : MeasureTheory.Integrable fa := hactual.1
    have hR0 : MeasureTheory.Integrable fr := hreflected.1
    let U : Set (ℝ × ℝ) := {p | T < |p.1| ∨ T < |p.2|}
    have hAb : (∫ p in U, ‖fa p‖) ≤ 1 / ((2 : ℝ) ^ 100 * (q : ℝ) ^ 2 * η ^ 2) :=
      (hactual.2 T hT).trans (SqrtTotalActualScalar.bound (q : ℝ) η hqR hη hη₁)
    have hn : ‖c₀‖ + ‖c₁‖ ≤ (q : ℝ) := SqrtTotalCombine.norm_parity_coefficients_le q
    have hB : 0 ≤ B q (2 * η) ∧ B q (2 * η) ≤ 20 * (q : ℝ) ^ 4 :=
      SqrtTotalCombine.euler_bound q (by omega) (by positivity) (by linarith)
    have hRb : (∫ p in U, ‖fr p‖) ≤ (2 : ℝ) ^ (-95 : ℝ) / ((q : ℝ) ^ 2 * η ^ 2) :=
      hreflected.2.trans (SqrtTotalReflectedScalar.bound hqR hη hη₁ (by positivity) hn hB.1 hB.2)
    have hsum := SqrtTotalCombine.exterior_le hA0 hR0 hq0 hη hAb hRb
    change (∫ p in U, ‖fa p‖ +
      ‖W (point η p.1) (point η p.2) *
        ((num q 0 : ℂ) * X q 0 (point η p.1) * X q 0 (point η p.2) -
          (num q 1 : ℂ) * X q 1 (point η p.1) * X q 1 (point η p.2)) *
        K q (point η p.1) (point η p.2)‖) ≤ _
    simp_rw [SqrtTotalCombine.reflected_eq]
    exact hsum
  exact SqrtTotalConductor.total N (by omega) hη hη₁ F
    (Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget N (by omega) (1 / 2) le_rfl) hF
