import Mathlib

theorem Conjectures.Goldbach.RoughS0HalfEnergyZeroConvolutionAdversaryCore : (by
  classical
  exact
    (∀ (N : ℕ) (rough isEven : ℕ → Prop) (cPlus : ℝ) (Lam : ℕ → ℝ),
      let nu : ℕ → ℝ := fun n =>
        if n < N then (if rough n ∧ isEven n then cPlus else 0)
        else if n = N then 0
        else if rough (2 * N - n) then (if ¬ isEven (2 * N - n) then 2 * Lam n else 0)
        else Lam n;
      (0 ≤ cPlus → (∀ n, 0 ≤ Lam n) → ∀ n, 0 ≤ nu n) ∧
      (1 ≤ N → ∑ n ∈ Finset.Ico 1 (2 * N), nu n * nu (2 * N - n) = 0) ∧
      (∀ n : ℕ, N < n →
        nu n - Lam n = -(if rough (2 * N - n) then Lam n * (if isEven (2 * N - n) then (1 : ℝ) else -1) else 0) ∧
        (0 ≤ Lam n → |(nu n) ^ 2 - (Lam n) ^ 2| ≤ 3 * (Lam n) ^ 2 * (if rough (2 * N - n) then (1 : ℝ) else 0)))) ∧
    (∀ (Q Q1 : ℝ) (q1 q2 : ℕ) (a1 a2 : ℤ),
      1 ≤ Q → 2 * Q < Q1 → 1 ≤ q1 → 1 ≤ q2 → (q1 : ℝ) ≤ Q → (q2 : ℝ) ≤ Q →
      (a1 : ℝ) / (q1 : ℝ) ≠ (a2 : ℝ) / (q2 : ℝ) →
      1 / ((q1 : ℝ) * Q1) + 1 / ((q2 : ℝ) * Q1) < |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)|)) := by
  classical
  constructor
  · intro N rough isEven cPlus Lam nu
    have hsmall (n : ℕ) (hn : n < N) :
        nu n = (if rough n ∧ isEven n then cPlus else 0) := by
      simp only [nu, if_pos hn]
    have hcenter : nu N = 0 := by simp [nu]
    have hlarge (n : ℕ) (hn : N < n) :
        nu n = (if rough (2 * N - n) then
          (if ¬ isEven (2 * N - n) then 2 * Lam n else 0) else Lam n) := by
      have hnot : ¬ n < N := by omega
      have hne : n ≠ N := by omega
      simp only [nu, if_neg hnot, if_neg hne]
    refine ⟨?_, ?_, ?_⟩
    · intro hc hLam n
      have hn := hLam n
      simp only [nu]
      split_ifs <;> first | exact hc | exact hn | positivity
    · intro _
      have hlow (k : ℕ) (hk : k < N) : nu k * nu (2 * N - k) = 0 := by
        have href : N < 2 * N - k := by omega
        have hback : 2 * N - (2 * N - k) = k := by omega
        rw [hsmall k hk, hlarge _ href, hback]
        by_cases hr : rough k <;> by_cases he : isEven k <;> simp [hr, he]
      apply Finset.sum_eq_zero
      intro n hn
      by_cases hlt : n < N
      · exact hlow n hlt
      by_cases heq : n = N
      · rw [heq, hcenter, zero_mul]
      have htop : n < 2 * N := (Finset.mem_Ico.mp hn).2
      have href : 2 * N - n < N := by omega
      have hback : 2 * N - (2 * N - n) = n := by omega
      have hz := hlow _ href
      rw [hback] at hz
      rw [mul_comm]
      exact hz
    · intro n hn
      rw [hlarge n hn]
      constructor
      · by_cases hr : rough (2 * N - n) <;>
          by_cases he : isEven (2 * N - n) <;> simp [hr, he] <;> ring
      · intro _
        apply abs_le.mpr
        constructor <;>
          by_cases hr : rough (2 * N - n) <;>
          by_cases he : isEven (2 * N - n) <;>
          simp [hr, he] <;> nlinarith [sq_nonneg (Lam n)]
  · intro Q Q1 q1 q2 a1 a2 hQ hQ1 hq1 hq2 hq1Q hq2Q hne
    have hq1pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast (show 0 < q1 by omega)
    have hq2pos : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast (show 0 < q2 by omega)
    have hQ1pos : 0 < Q1 := by linarith
    have hp : (0 : ℝ) < (q1 : ℝ) * (q2 : ℝ) := mul_pos hq1pos hq2pos
    let d : ℤ := a1 * (q2 : ℤ) - a2 * (q1 : ℤ)
    have hcast : (d : ℝ) =
        (a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ) := by simp [d]
    have hcross : (a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ) =
        (d : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
      rw [hcast]
      field_simp [ne_of_gt hq1pos, ne_of_gt hq2pos] <;> ring
    have hd : d ≠ 0 := by
      intro hz
      apply hne
      apply sub_eq_zero.mp
      rw [hcross, hz]
      simp
    have hdabs : (1 : ℝ) ≤ |(d : ℝ)| := by
      exact_mod_cast Int.one_le_abs hd
    have hsum : 1 / ((q1 : ℝ) * Q1) + 1 / ((q2 : ℝ) * Q1) =
        (((q1 : ℝ) + (q2 : ℝ)) / Q1) / ((q1 : ℝ) * (q2 : ℝ)) := by
      field_simp [ne_of_gt hq1pos, ne_of_gt hq2pos, ne_of_gt hQ1pos] <;> ring
    have hratio : ((q1 : ℝ) + (q2 : ℝ)) / Q1 < 1 :=
      (div_lt_one hQ1pos).2 (by linarith)
    rw [hsum, hcross, abs_div, abs_of_pos hp]
    exact (div_lt_div_iff_of_pos_right hp).2 (lt_of_lt_of_le hratio hdabs)
