import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach

private noncomputable def rampMass (m : ℕ) (L : ℝ) : ℝ :=
  ∑ q ∈ m.primeFactorsList.toFinset, (m.primeFactorsList.count q : ℝ) *
    max 0 (min 1 ((1 + (1 - (m.minFac : ℝ) * q^2 / m) * L) / 2))

private theorem rampMass_bounds (m : ℕ) (L : ℝ) :
    0 ≤ rampMass m L ∧ rampMass m L ≤ m.primeFactorsList.length := by
  have hc : (∑ q ∈ m.primeFactorsList.toFinset, m.primeFactorsList.count q) =
      m.primeFactorsList.length := by
    simpa using Finset.sum_filter_count_eq_countP (fun _ : ℕ => True) m.primeFactorsList
  unfold rampMass
  constructor
  · exact Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  · rw [← hc, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro q _
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (max_le zero_le_one (min_le_left _ _))

private theorem ramp_value {x m L : ℝ} (hm : 0 < m)
    (h : m ≤ |m - x| * L) :
    max 0 (min 1 ((1 + (1 - x / m) * L) / 2)) = if x ≤ m then 1 else 0 := by
  have he : (1 - x / m) * L = (m - x) * L / m := by
    rw [sub_mul, div_mul_eq_mul_div, sub_mul, sub_div, mul_div_cancel_left₀ _ hm.ne',
      one_mul]
  rw [he]
  split
  · next hx =>
      rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h
      have ht : 1 ≤ (m - x) * L / m := (le_div_iff₀ hm).mpr (by simpa using h)
      rw [min_eq_left (by linarith only [ht]), max_eq_right zero_le_one]
  · next hx =>
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx)), neg_mul] at h
      have ht : (m - x) * L / m ≤ -1 := (div_le_iff₀ hm).mpr (by linarith only [h])
      exact max_eq_left ((min_le_right _ _).trans (by linarith only [ht]))

private theorem rampMass_exact (m : ℕ) (L : ℝ) (hm : 1 < m)
    (h : ∀ q ∈ m.primeFactors, (m : ℝ) ≤ |(m : ℝ) - (m.minFac : ℝ) * q^2| * L) :
    rampMass m L =
      ((m.primeFactorsList.countP fun q => decide (m.minFac * q^2 ≤ m) : ℕ) : ℝ) := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc := Finset.sum_filter_count_eq_countP
    (fun q : ℕ => m.minFac * q^2 ≤ m) m.primeFactorsList
  unfold rampMass
  rw [← hc, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro q hq
  rw [ramp_value hp (h q hq)]
  have hi : (m.minFac : ℝ) * (q : ℝ)^2 ≤ m ↔ m.minFac * q^2 ≤ m := by
    norm_cast
  simp only [hi, mul_ite, mul_one, mul_zero]

private theorem ramp_single (m : ℕ) (hm : 1 < m) (h1 : m.primeFactorsList.length = 1)
    (L : ℝ) (hL : 1 ≤ L) :
    ∀ q ∈ m.primeFactors, (m : ℝ) ≤ |(m : ℝ) - (m.minFac : ℝ) * q^2| * L := by
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp h1
  have he := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  rw [hr, List.prod_singleton] at he
  intro q hq
  have hqm : q = m := by
    simpa only [← Nat.toFinset_factors, List.mem_toFinset, hr, List.mem_singleton, he] using hq
  subst q
  have ht : 2 * m ≤ m.minFac * m^2 := by
    calc
      2 * m ≤ m * m := Nat.mul_le_mul_right m hm
      _ = 1 * m^2 := by rw [one_mul, sq]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.minFac_pos m)
  have ht' : 2 * (m : ℝ) ≤ (m.minFac : ℝ) * (m : ℝ)^2 := by exact_mod_cast ht
  apply le_trans _ (le_mul_of_one_le_right (abs_nonneg _) hL)
  exact le_trans (by linarith only [ht']) (neg_le_abs _)

private theorem ramp_length (m n : ℕ) (hm : 1 < m) (hmn : m ≤ n)
    (hr : n < m.minFac^5) : m.primeFactorsList.length < 5 := by
  have hp := List.pow_length_le_prod m.primeFactorsList m.minFac fun q hq =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
      (Nat.dvd_of_mem_primeFactorsList hq)
  rw [Nat.prod_primeFactorsList (by omega)] at hp
  by_contra! h
  exact (not_le_of_gt hr) ((Nat.pow_le_pow_right (Nat.minFac_pos m) h).trans (hp.trans hmn))

end Conjectures.Goldbach

open Conjectures.Goldbach

theorem Conjectures.Goldbach.AtgRampStability : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let P (n : ℕ) := (R n).filter Nat.Prime
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let ad (m : ℕ) := m.primeFactorsList.countP fun q => decide (m.minFac*q^2 ≤ m)
  let wt (m : ℕ) : ℝ := (2 - (ad m:ℝ))*(1-lam m)
  let A (n : ℕ) := ∑ p ∈ P n, wt (n-p)
  let T (n : ℕ) := (P n).filter fun p => om (n-p) = 3
  let near (n m : ℕ) : Prop := ∃ q ∈ m.primeFactors,
    |(m:ℝ) - (m.minFac:ℝ)*q^2| * l n ^ 2 ≤ m
  let nearCount (n : ℕ) := (@Finset.filter ℕ (fun p => near n (n-p)) (fun _ => Classical.propDecidable _) (T n)).card
  let smooth (n m : ℕ) : ℝ :=
    (2 - ∑ q ∈ m.primeFactorsList.toFinset, (m.primeFactorsList.count q:ℝ) *
      max 0 (min 1 ((1 + (1 - (m.minFac:ℝ)*q^2/m) * l n ^ 2)/2))) * (1-lam m)
  let approx (n : ℕ) := ∑ p ∈ P n, smooth n (n-p)
  let Q02 : Prop := ∃ C : ℝ, 0 < C ∧ Ev fun n => (nearCount n:ℝ)*l n ≤ C*U n
  exact Q02 → ∃ C : ℝ, 0 < C ∧ Ev fun n => |approx n - A n| * l n ≤ C * U n) := by
  classical
  intro Ev W R P l U om lam ad wt A T near nearCount smooth approx Q02 hQ
  obtain ⟨C, hC, n₀, hn₀, hbound⟩ := hQ
  refine ⟨6*C, by positivity, n₀, hn₀, ?_⟩
  intro n hn hev
  have hl : 1 ≤ l n := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    exact (Real.le_log_iff_exp_le (by linarith only [hn3] : (0 : ℝ) < n)).mpr
      (Real.exp_one_lt_three.le.trans hn3)
  let B := @Finset.filter ℕ (fun p => near n (n-p))
    (fun _ => Classical.propDecidable _) (T n)
  have memB (p : ℕ) : p ∈ B ↔ p ∈ T n ∧ near n (n-p) :=
    @Finset.mem_filter ℕ (fun p => near n (n-p))
      (fun _ => Classical.propDecidable _) (T n) p
  let d (p : ℕ) := smooth n (n-p) - wt (n-p)
  have hsub : B ⊆ P n := fun p hp => (Finset.mem_filter.mp ((memB p).mp hp).1).1
  have hoff : ∀ p ∈ P n, p ∉ B → d p = 0 := by
    intro p hp hpB
    obtain ⟨hm, hr⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hlen : om (n-p) < 5 := ramp_length (n-p) n hm (Nat.sub_le _ _) hr
    change (2 - rampMass (n-p) (l n ^ 2)) * (1 - lam (n-p)) -
      (2 - (ad (n-p) : ℝ)) * (1 - lam (n-p)) = 0
    by_cases he : om (n-p) = 0 ∨ om (n-p) = 2 ∨ om (n-p) = 4
    · rcases he with h | h | h <;> norm_num [lam, h]
    have heq : rampMass (n-p) (l n ^ 2) = (ad (n-p) : ℝ) := by
      apply rampMass_exact _ _ hm
      rcases (show om (n-p) = 1 ∨ om (n-p) = 3 by omega) with h1 | h3
      · exact ramp_single _ hm h1 _ (one_le_pow₀ hl)
      · intro q hq
        apply le_of_not_ge
        intro hnear
        exact hpB ((memB p).mpr ⟨Finset.mem_filter.mpr ⟨hp, h3⟩, q, hq, hnear⟩)
    rw [heq, sub_self]
  have hon : ∀ p ∈ B, |d p| ≤ 6 := by
    intro p hp
    have h3 : om (n-p) = 3 := (Finset.mem_filter.mp ((memB p).mp hp).1).2
    have ha : ad (n-p) ≤ om (n-p) := List.countP_le_length
    have ha' : (ad (n-p) : ℝ) ≤ 3 := by exact_mod_cast ha.trans h3.le
    have hs : 0 ≤ rampMass (n-p) (l n ^ 2) ∧
        rampMass (n-p) (l n ^ 2) ≤ (om (n-p) : ℝ) := rampMass_bounds _ _
    rw [h3, Nat.cast_ofNat] at hs
    have hlam : lam (n-p) = -1 := by norm_num [lam, h3]
    change |(2 - rampMass (n-p) (l n ^ 2)) * (1 - lam (n-p)) -
      (2 - (ad (n-p) : ℝ)) * (1 - lam (n-p))| ≤ 6
    rw [hlam, abs_le]
    constructor <;> linarith only [hs.1, hs.2, ha', Nat.cast_nonneg (α := ℝ) (ad (n-p))]
  have hdiff : |approx n - A n| ≤ 6 * (nearCount n : ℝ) := by
    unfold approx A
    rw [← Finset.sum_sub_distrib]
    change |∑ p ∈ P n, d p| ≤ 6 * (B.card : ℝ)
    rw [← Finset.sum_subset hsub hoff]
    calc
      _ ≤ ∑ p ∈ B, |d p| := Finset.abs_sum_le_sum_abs d B
      _ ≤ ∑ _p ∈ B, (6 : ℝ) := Finset.sum_le_sum hon
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc
    _ ≤ 6 * (nearCount n : ℝ) * l n :=
      mul_le_mul_of_nonneg_right hdiff (zero_le_one.trans hl)
    _ = 6 * ((nearCount n : ℝ) * l n) := mul_assoc _ _ _
    _ ≤ 6 * (C * U n) := mul_le_mul_of_nonneg_left (hbound n hn hev) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm
