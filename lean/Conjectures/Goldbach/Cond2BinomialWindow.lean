import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Cond2BinomialWindow : (∀ k : ℕ, 1 ≤ k →
  let b := fun m : ℕ => (m.choose k : ℝ) ^ 2 / (m : ℝ) ^ (3*k)
  ∃ m : ℕ, k ≤ m ∧ m < 2*k ∧ StrictMonoOn b (Set.Icc k m) ∧
    StrictAntiOn b (Set.Ici m)) := by
  classical
  intro k hk b
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  let p : ℝ := 3 * (k : ℝ) / 2
  let x (n : ℕ) : ℝ := (n : ℝ) / ((n + 1 : ℕ) : ℝ)
  let y (n : ℕ) : ℝ := ((n + 1 - k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hp : 1 ≤ p := by unfold p; linarith
  have hx (n : ℕ) : 0 ≤ x n := by unfold x; positivity
  have hsquare (n : ℕ) : (x n ^ p) ^ 2 = x n ^ (3*k) := by
    rw [← Real.rpow_mul_natCast (hx n), show p * ((2 : ℕ) : ℝ) = ((3*k : ℕ) : ℝ) by
      unfold p
      push_cast
      ring, Real.rpow_natCast]
  have step (n : ℕ) (hn : k ≤ n) :
      (b n < b (n+1) ↔ y n < x n ^ p) ∧
      (b (n+1) < b n ↔ x n ^ p < y n) := by
    have hn0 : 0 < n := by omega
    have hc0 := Nat.choose_pos hn
    have hy : 0 < y n := by
      have : 0 < n + 1 - k := by omega
      unfold y
      positivity
    have hb : 0 < b n := by unfold b; positivity
    have hc : (((n+1).choose k : ℕ) : ℝ) * ((n+1-k : ℕ) : ℝ) =
        (n.choose k : ℝ) * ((n+1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_mul_succ_eq n k).symm
    have hratio : b (n+1) * y n ^ 2 = b n * (x n ^ p) ^ 2 := by
      rw [hsquare]
      unfold b x y
      rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, ← mul_pow, hc, mul_pow,
        mul_div_mul_right _ _ (by positivity),
        mul_comm ((n : ℝ) ^ (3*k)) (((n+1 : ℕ) : ℝ) ^ (3*k)),
        mul_div_mul_right _ _ (by positivity)]
    have hx' := Real.rpow_nonneg (hx n) p
    constructor
    · rw [← mul_lt_mul_iff_left₀ (pow_pos hy 2), hratio, mul_lt_mul_iff_right₀ hb,
        sq_lt_sq₀ hy.le hx']
    · rw [← mul_lt_mul_iff_left₀ (pow_pos hy 2), hratio, mul_lt_mul_iff_right₀ hb,
        sq_lt_sq₀ hx' hy.le]
  -- Equality would force n+1 to divide a power of n.
  have noTie (n : ℕ) (hn : k ≤ n) : x n ^ p ≠ y n := by
    intro he
    have h := hsquare n
    rw [he] at h
    unfold x y at h
    rw [div_pow, div_pow, div_eq_div_iff (by positivity) (by positivity)] at h
    have hnat : (n+1-k)^2 * (n+1)^(3*k) = n^(3*k) * (n+1)^2 := by
      exact_mod_cast h
    have hd : (n+1)^3 ∣ n^(3*k) * (n+1)^2 := by
      rw [← hnat]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    obtain ⟨d, hd⟩ := hd
    have hd' : n+1 ∣ n^(3*k) := by
      refine ⟨d, Nat.eq_of_mul_eq_mul_right (show 0 < (n+1)^2 by positivity) ?_⟩
      rw [hd]
      ring
    have hcop : Nat.Coprime n (n+1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
    have hone := (Nat.Coprime.pow_left (3*k) hcop).gcd_eq_one
    rw [Nat.gcd_eq_right hd'] at hone
    omega
  -- The point at n is a convex combination of the point at m and (1,1).
  have persist (m n : ℕ) (hm : k ≤ m) (hmn : m ≤ n)
      (h : x m ^ p < y m) : x n ^ p < y n := by
    let a : ℝ := ((m+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)
    have ha : 0 < a := by unfold a; positivity
    have ha1 : a ≤ 1 := by
      unfold a
      apply (div_le_one (by positivity)).2
      exact_mod_cast Nat.add_le_add_right hmn 1
    have hcx := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (hx m))
      (Set.mem_Ici.mpr (show (0 : ℝ) ≤ 1 by norm_num)) ha.le
      (sub_nonneg.mpr ha1) (by ring)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hcx
    have ex : a * x m + (1-a) = x n := by
      unfold a x
      push_cast
      field_simp <;> ring
    have ey : a * y m + (1-a) = y n := by
      unfold a y
      rw [Nat.cast_sub (show k ≤ m+1 by omega), Nat.cast_sub (show k ≤ n+1 by omega)]
      push_cast
      field_simp <;> ring
    rw [ex] at hcx
    rw [← ey]
    exact hcx.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left h ha) _)
  have bound : x (2*k-1) ^ p < y (2*k-1) := by
    have hs : 2*k-1+1 = 2*k := by omega
    have ex : x (2*k-1) = -(1 / (2 * (k : ℝ))) + 1 := by
      unfold x
      rw [hs, Nat.cast_sub (show 1 ≤ 2*k by omega)]
      push_cast
      field_simp <;> ring
    have ey : y (2*k-1) = 1/2 := by
      unfold y
      rw [hs, show 2*k-k = k by omega]
      push_cast
      field_simp <;> ring
    have hbase : x (2*k-1) ≤ Real.exp (-(1 / (2 * (k : ℝ)))) := by
      rw [ex]
      exact Real.add_one_le_exp _
    have he : 2 < Real.exp (3/4) := by
      linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3/4 by norm_num)]
    refine (Real.rpow_le_rpow (hx _) hbase (by linarith : 0 ≤ p)).trans_lt ?_
    rw [← Real.exp_mul, show -(1 / (2 * (k : ℝ))) * p = -(3/4 : ℝ) by
      unfold p
      field_simp <;> ring, Real.exp_neg, ey, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  have hex : ∃ n : ℕ, k ≤ n ∧ x n ^ p < y n := ⟨2*k-1, by omega, bound⟩
  let m := Nat.find hex
  have hm : k ≤ m ∧ x m ^ p < y m := Nat.find_spec hex
  have hm' : m ≤ 2*k-1 := Nat.find_min' hex ⟨by omega, bound⟩
  refine ⟨m, hm.1, by omega, strictMonoOn_of_lt_succ Set.ordConnected_Icc ?_,
    strictAntiOn_of_succ_lt Set.ordConnected_Ici ?_⟩
  · intro n _ hn hn'
    have hnm : n < m := hn'.2
    apply (step n hn.1).1.mpr
    exact lt_of_le_of_ne (le_of_not_gt fun h => Nat.find_min hex hnm ⟨hn.1, h⟩)
      (noTie n hn.1).symm
  · intro n _ hn _
    exact (step n (hm.1.trans hn)).2.mpr (persist m n hm.1 hn hm.2)
