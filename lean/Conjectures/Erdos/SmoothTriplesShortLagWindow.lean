import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

theorem Conjectures.Erdos.SmoothTriplesShortLagWindow : (by
  classical
  exact
    ∀ (H K : ℕ) (b : ℕ → ℝ), 0 < H → 0 < K →
    let A := fun h : ℕ => ∑ q ∈ Finset.Icc 1 (H-h), b q * b (q+h)
    (K : ℝ)^2 * (∑ q ∈ Finset.Icc 1 H, b q)^2 ≤
      ((H : ℝ) + K - 1) * ((K : ℝ) * A 0 +
        2 * ∑ h ∈ Finset.Ico 1 K, ((K : ℝ) - h) * A h)) := by
  classical
  intro H K b hH hK
  dsimp only
  let S := Finset.Icc 1 H
  let T := Finset.Icc 1 (H + K - 1)
  let w (t q : ℕ) : ℝ := if q ≤ t ∧ t < q + K then b q else 0
  let W (t : ℕ) : ℝ := ∑ q ∈ S, w t q
  let F (q r : ℕ) : ℝ := ∑ t ∈ T, w t q * w t r
  let A (h : ℕ) : ℝ := ∑ q ∈ Finset.Icc 1 (H-h), b q * b (q+h)
  change (K : ℝ)^2 * (∑ q ∈ S, b q)^2 ≤
    ((H : ℝ) + K - 1) * ((K : ℝ) * A 0 +
      2 * ∑ h ∈ Finset.Ico 1 K, ((K : ℝ) - h) * A h)

  -- Count the window endpoints in any half-open interval inside the support.
  have hCount (a c : ℕ) (ha : 1 ≤ a) (hc : c ≤ H + K) (v : ℝ) :
      (∑ t ∈ T, if a ≤ t ∧ t < c then v else 0) = ((c-a : ℕ) : ℝ) * v := by
    rw [← Finset.sum_filter]
    have hfilter : T.filter (fun t => a ≤ t ∧ t < c) = Finset.Ico a c := by
      ext t
      simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hfilter, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

  have hTotal : (∑ t ∈ T, W t) = (K : ℝ) * ∑ q ∈ S, b q := by
    unfold W
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_Icc.mp hq
    simpa only [w, Nat.add_sub_cancel_left] using
      hCount q (q + K) hq'.1 (by omega) (b q)

  -- If q ≤ r, both row entries occur exactly for endpoints in [r, q+K).
  have hOverlap (q r : ℕ) (hq : q ∈ S) (hr : r ∈ S) (hqr : q ≤ r) :
      F q r = ((q + K - r : ℕ) : ℝ) * (b q * b r) := by
    have hq' := Finset.mem_Icc.mp hq
    have hr' := Finset.mem_Icc.mp hr
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
      (hCount r (q + K) hr'.1 (by omega) (b q * b r))
    by_cases ht : r ≤ t ∧ t < q + K
    · have h₁ : q ≤ t ∧ t < q + K := by omega
      have h₂ : r ≤ t ∧ t < r + K := by omega
      simp [w, ht, h₁, h₂]
    · simp only [w, ite_eq_right ht]
      by_cases h₁ : q ≤ t ∧ t < q + K
      · have h₂ : ¬ (r ≤ t ∧ t < r + K) := by omega
        rw [ite_eq_left h₁, ite_eq_right h₂, mul_zero]
      · rw [ite_eq_right h₁, zero_mul]

  let D (q r : ℕ) : ℝ := if q = r then (K : ℝ) * (b q * b r) else 0
  let U (q r : ℕ) : ℝ :=
    if q < r ∧ r < q + K then ((K : ℝ) - (r-q : ℕ)) * (b q * b r) else 0
  have hUpper (q r : ℕ) (hq : q ∈ S) (hr : r ∈ S) (hlt : q < r) :
      F q r = U q r := by
    rw [hOverlap q r hq hr hlt.le]
    by_cases hshort : r < q + K
    · have hsub : q + K - r = K - (r-q) := by omega
      unfold U
      rw [ite_eq_left ⟨hlt, hshort⟩, hsub, Nat.cast_sub (by omega : r-q ≤ K)]
    · have hzero : q + K - r = 0 := by omega
      simp [U, hshort, hzero]
  have hSymm (q r : ℕ) : F q r = F r q := by
    exact Finset.sum_congr rfl fun t _ => mul_comm (w t q) (w t r)
  have hSplit (q r : ℕ) (hq : q ∈ S) (hr : r ∈ S) :
      F q r = D q r + U q r + U r q := by
    rcases lt_trichotomy q r with hlt | heq | hgt
    · rw [hUpper q r hq hr hlt]
      simp [D, U, hlt.ne, not_lt_of_ge hlt.le]
    · subst r
      rw [hOverlap q q hq hq le_rfl]
      simp [D, U]
    · rw [hSymm, hUpper r q hr hq hgt]
      simp [D, U, hgt.ne.symm, not_lt_of_ge hgt.le]

  have hDiag : (∑ q ∈ S, ∑ r ∈ S, D q r) = (K : ℝ) * A 0 := by
    simp only [D, Finset.sum_ite_eq, Finset.mul_sum, A, Nat.sub_zero, Nat.add_zero]
    exact Finset.sum_congr rfl fun q hq => ite_eq_left hq

  -- Reindex the strictly upper triangle by the positive lag r-q.
  have hReindex (q : ℕ) :
      (∑ r ∈ S, U q r) =
        ∑ h ∈ (Finset.Ico 1 K).filter (fun h => q + h ≤ H),
          ((K : ℝ) - h) * (b q * b (q+h)) := by
    unfold U
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun r _ => r-q) (fun h _ => q+h) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hr ⊢
      omega
    · intro h hh
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hh ⊢
      omega
    · intro r hr
      simp only [Finset.mem_filter] at hr
      omega
    · intro h _
      omega
    · intro r hr
      simp only [Finset.mem_filter] at hr
      have heq : q + (r-q) = r := by omega
      rw [heq]

  have hOff : (∑ q ∈ S, ∑ r ∈ S, U q r) =
      ∑ h ∈ Finset.Ico 1 K, ((K : ℝ) - h) * A h := by
    simp_rw [hReindex]
    rw [Finset.sum_comm' (t' := Finset.Ico 1 K) (s' := fun h => Finset.Icc 1 (H-h))]
    · simp only [A, Finset.mul_sum]
    · intro q h
      simp only [S, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
      omega

  have hEnergy : (∑ t ∈ T, W t ^ 2) =
      (K : ℝ) * A 0 + 2 * ∑ h ∈ Finset.Ico 1 K, ((K : ℝ) - h) * A h := by
    calc
      (∑ t ∈ T, W t ^ 2) = ∑ t ∈ T, ∑ q ∈ S, ∑ r ∈ S, w t q * w t r := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold W
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => Finset.mul_sum ..
      _ = ∑ q ∈ S, ∑ r ∈ S, F q r := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ q ∈ S, ∑ r ∈ S, (D q r + U q r + U r q) := by
        exact Finset.sum_congr rfl fun q hq =>
          Finset.sum_congr rfl fun r hr => hSplit q r hq hr
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun q r => U r q), hDiag, hOff]
        rw [two_mul, add_assoc]

  have hCard : (T.card : ℝ) = (H : ℝ) + K - 1 := by
    have hnat : T.card = H + K - 1 := by simp [T]
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ H + K), Nat.cast_add, Nat.cast_one]
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) W
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCauchy
  rw [hTotal, mul_pow, hCard, hEnergy] at hCauchy
  exact hCauchy
