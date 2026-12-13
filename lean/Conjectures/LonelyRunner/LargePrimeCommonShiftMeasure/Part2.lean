import Conjectures.LonelyRunner.LargePrimeCommonShiftMeasure.Part1

namespace ClosedArcTrigSandwichAux

open scoped BigOperators
open Complex Real Finset

lemma outside_arc_bounds (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K < n) {x : ℝ}
    (hxlo : (K : ℝ) / (n : ℝ) < x) (hxhi : x < 1) :
    0 ≤ trigPoly n (v0 n K) x ∧ trigPoly n (v0 n K) x ≤ trigPoly n (q0 n K) x := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_j : ∀ j : ℕ, j ≤ K →
      0 < Real.sin (Real.pi * (x - (j : ℝ) / (n : ℝ))) := by
    intro j hj
    have hjR : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj
    have hpos : 0 < x - (j : ℝ) / (n : ℝ) := by
      have : (j : ℝ) / (n : ℝ) ≤ (K : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hjR (le_of_lt hn_pos)
      linarith
    have hlt1 : x - (j : ℝ) / (n : ℝ) < 1 := by
      have : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
      linarith
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hpos) (by nlinarith)
  have hsin0 : Real.sin (Real.pi * x) ≠ 0 := by
    have := hsin_j 0 (Nat.zero_le K)
    simp only [Nat.cast_zero, zero_div, sub_zero] at this
    exact ne_of_gt this
  have hsinL : Real.sin (Real.pi * (x - (K : ℝ) / (n : ℝ))) ≠ 0 :=
    ne_of_gt (hsin_j K le_rfl)
  have hfejer_j : ∀ j : ℕ, j ≤ K →
      fejerKernel n (x - (j : ℝ) / (n : ℝ)) =
        (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 /
          (((n : ℝ) ^ 2) * (Real.sin (Real.pi * (x - (j : ℝ) / (n : ℝ)))) ^ 2) := by
    intro j hj
    rw [fejerKernel_eq_sin_ratio n hn1 _ (ne_of_gt (hsin_j j hj))]
    have hshift :
        (Real.sin (Real.pi * (n : ℝ) * (x - (j : ℝ) / (n : ℝ)))) ^ 2 =
          (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 := by
      have harg : Real.pi * (n : ℝ) * (x - (j : ℝ) / (n : ℝ)) =
          Real.pi * (n : ℝ) * x - (j : ℝ) * Real.pi := by
        field_simp [ne_of_gt hn_pos]
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    rw [hshift]
  have hv_eq := trigPoly_v0_eq_fejer_plus_cot n K hK1 hKn x hsin0 hsinL
  have hq_eq := trigPoly_q0_eq n K x
  let f : ℕ → ℝ := fun j => 1 / (Real.sin (Real.pi * (x - (j : ℝ) / (n : ℝ)))) ^ 2
  let g : ℕ → ℝ := fun j =>
    Real.cos (Real.pi * (x - (j : ℝ) / (n : ℝ))) /
      Real.sin (Real.pi * (x - (j : ℝ) / (n : ℝ)))
  have hfac_nonneg : 0 ≤ (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 / (n : ℝ) := by positivity
  have hfejer0 : fejerKernel n x =
      ((Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 / (n : ℝ)) * ((1 / (n : ℝ)) * f 0) := by
    have := hfejer_j 0 (Nat.zero_le K)
    simp only [Nat.cast_zero, zero_div, sub_zero] at this
    rw [this]; simp only [f, Nat.cast_zero, zero_div, sub_zero]; ring
  have hfejerK : fejerKernel n (x - (K : ℝ) / (n : ℝ)) =
      ((Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 / (n : ℝ)) * ((1 / (n : ℝ)) * f K) := by
    rw [hfejer_j K le_rfl]; simp only [f]; ring
  have hfejer_int :
      ∑ j ∈ Finset.Icc 1 (K - 1), fejerKernel n (x - (j : ℝ) / (n : ℝ)) =
        ((Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 / (n : ℝ)) *
          ((1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 (K - 1), f j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [hfejer_j j (by omega)]
    simp only [f]; ring
  constructor
  · -- Lower bound: 0 ≤ V(x), using trapezoid bound on each subinterval
    have htrap_sum :
        (g K - g 0) / Real.pi ≤
          (1 / (n : ℝ)) * ((1 / 2) * f 0 + (∑ j ∈ Finset.Icc 1 (K - 1), f j) + (1 / 2) * f K) := by
      have htelesc : g K - g 0 = ∑ j ∈ Finset.range K, (g (j + 1) - g j) := by
        simpa using (Finset.sum_range_sub g K).symm
      have hterm_le : ∀ j ∈ Finset.range K,
          (g (j + 1) - g j) / Real.pi ≤ (1 / (2 * (n : ℝ))) * (f (j + 1) + f j) := by
        intro j hj
        rw [Finset.mem_range] at hj
        set α := Real.pi * (x - ((j + 1 : ℕ) : ℝ) / (n : ℝ))
        set β := Real.pi * (x - (j : ℝ) / (n : ℝ))
        have hα_pos : 0 < α := by
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj
          have : ((j + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (K : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right hj1 (le_of_lt hn_pos)
          exact mul_pos hpi (by linarith)
        have hαβ : α < β := by
          have hstep : ((j : ℝ) / (n : ℝ)) < ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
            apply div_lt_div_of_pos_right _ hn_pos
            push_cast; linarith
          exact mul_lt_mul_of_pos_left (by linarith) hpi
        have hβ_lt : β < Real.pi := by
          have : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
          nlinarith
        have htr := trapezoid_inv_sin_sq hα_pos hαβ hβ_lt
        have hdiff : β - α = Real.pi / (n : ℝ) := by
          simp only [α, β]; push_cast; field_simp [ne_of_gt hn_pos]; ring
        rw [hdiff] at htr
        have hdiv := div_le_div_of_nonneg_right htr (le_of_lt hpi)
        calc (g (j + 1) - g j) / Real.pi
            = (Real.cos α / Real.sin α - Real.cos β / Real.sin β) / Real.pi := rfl
          _ ≤ (Real.pi / (n : ℝ) / 2 * (1 / Real.sin α ^ 2 + 1 / Real.sin β ^ 2)) / Real.pi := hdiv
          _ = (1 / (2 * (n : ℝ))) * (f (j + 1) + f j) := by
              simp only [f, α, β]; field_simp [Real.pi_ne_zero, ne_of_gt hn_pos]
      have hsum_le :
          (∑ j ∈ Finset.range K, (g (j + 1) - g j)) / Real.pi ≤
            ∑ j ∈ Finset.range K, (1 / (2 * (n : ℝ))) * (f (j + 1) + f j) := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum hterm_le
      have htrap_ident :
          ∑ j ∈ Finset.range K, (1 / (2 * (n : ℝ))) * (f (j + 1) + f j) =
            (1 / (n : ℝ)) * ((1 / 2) * f 0 + (∑ j ∈ Finset.Icc 1 (K - 1), f j) + (1 / 2) * f K) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have hs1 : ∑ j ∈ Finset.range K, f j = f 0 + ∑ j ∈ Finset.Icc 1 (K - 1), f j := by
          have hsp : Finset.range K = insert 0 (Finset.Icc 1 (K - 1)) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          have h0n : (0 : ℕ) ∉ Finset.Icc 1 (K - 1) := by simp
          rw [hsp, Finset.sum_insert h0n]
        have hs2 : ∑ j ∈ Finset.range K, f (j + 1) =
            (∑ j ∈ Finset.Icc 1 (K - 1), f j) + f K := by
          have hsh : ∑ j ∈ Finset.range K, f (j + 1) = ∑ j ∈ Finset.Icc 1 K, f j := by
            refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
            · intro j1 _ j2 _ h; omega
            · intro j hj; rw [Finset.mem_Icc] at hj
              exact ⟨j - 1, by rw [Finset.mem_range]; omega, by omega⟩
            · intro j _; rfl
          rw [hsh]
          have hsp : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hKn' : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert hKn', add_comm]
        rw [hs1, hs2]
        ring
      rw [htelesc]
      linarith [hsum_le, htrap_ident]
    rw [hv_eq, hfejer0, hfejerK, hfejer_int]
    have hV_rewrite :
        (1 / 2) * ((Real.sin (Real.pi * (n : ℝ) * x) ^ 2 / (n : ℝ)) * (1 / (n : ℝ) * f 0)) +
          (Real.sin (Real.pi * (n : ℝ) * x) ^ 2 / (n : ℝ)) *
            (1 / (n : ℝ) * ∑ j ∈ Finset.Icc 1 (K - 1), f j) +
          (1 / 2) * ((Real.sin (Real.pi * (n : ℝ) * x) ^ 2 / (n : ℝ)) * (1 / (n : ℝ) * f K)) +
          (Real.sin (Real.pi * (n : ℝ) * x) ^ 2 / (Real.pi * (n : ℝ))) *
            (Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
              Real.cos (Real.pi * (x - (K : ℝ) / (n : ℝ))) /
                Real.sin (Real.pi * (x - (K : ℝ) / (n : ℝ)))) =
          (Real.sin (Real.pi * (n : ℝ) * x) ^ 2 / (n : ℝ)) *
            ((1 / (n : ℝ)) * ((1 / 2) * f 0 + (∑ j ∈ Finset.Icc 1 (K - 1), f j) + (1 / 2) * f K) -
              (g K - g 0) / Real.pi) := by
      simp only [g, Nat.cast_zero, zero_div, sub_zero]
      ring
    rw [hV_rewrite]
    exact mul_nonneg hfac_nonneg (by linarith)
  · -- Upper bound: V(x) ≤ Q(x), using midpoint bound on interior grid points
    have hmid_sum :
        (1 / (n : ℝ)) * (∑ j ∈ Finset.Icc 1 (K - 1), f j) ≤ (g K - g 0) / Real.pi := by
      by_cases hK2 : K = 1
      · subst hK2
        have hIcc : Finset.Icc 1 (1 - 1) = ∅ := rfl
        rw [hIcc, Finset.sum_empty, mul_zero]
        have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
        have hanti := cot_antitone_on_Icc
          (α := Real.pi * (x - (1 : ℝ) / (n : ℝ))) (β := Real.pi * x)
          (mul_pos hpi (by rw [Nat.cast_one] at hxlo; linarith))
          (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpi))
          (by nlinarith)
        have hg01 : g 0 ≤ g 1 := by
          simpa [g] using hanti
        exact div_nonneg (by linarith) (le_of_lt hpi)
      · have hK_ge2 : 2 ≤ K := by omega
        let h_mid : ℕ → ℝ := fun j =>
          Real.cos (Real.pi * (x - ((j : ℝ) + 1 / 2) / (n : ℝ))) /
            Real.sin (Real.pi * (x - ((j : ℝ) + 1 / 2) / (n : ℝ)))
        have hterm_le : ∀ j ∈ Finset.Icc 1 (K - 1),
            (1 / (n : ℝ)) * f j ≤ (h_mid j - h_mid (j - 1)) / Real.pi := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          set m := Real.pi * (x - (j : ℝ) / (n : ℝ))
          set δ₀ := Real.pi / (2 * (n : ℝ))
          have hδ₀ : 0 ≤ δ₀ := by positivity
          have hlo : 0 < m - δ₀ := by
            have hjR : (j : ℝ) + 1 / 2 ≤ (K : ℝ) := by
              have hle : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hj.2
              have hsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
                simpa using Nat.cast_sub hK1 (R := ℝ)
              linarith
            have hdiv_le : ((j : ℝ) + 1 / 2) / (n : ℝ) ≤ (K : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right hjR (le_of_lt hn_pos)
            have hmd : m - δ₀ = Real.pi * (x - ((j : ℝ) + 1 / 2) / (n : ℝ)) := by
              simp only [m, δ₀]; field_simp [ne_of_gt hn_pos]; ring
            rw [hmd]
            exact mul_pos hpi (by linarith)
          have hhi : m + δ₀ < Real.pi := by
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
            have hpos : 0 < ((j : ℝ) - 1 / 2) / (n : ℝ) :=
              div_pos (by linarith) hn_pos
            have hmd : m + δ₀ = Real.pi * (x - ((j : ℝ) - 1 / 2) / (n : ℝ)) := by
              simp only [m, δ₀]; field_simp [ne_of_gt hn_pos]; ring
            rw [hmd]
            nlinarith
          have hmid_ineq := midpoint_inv_sin_sq hδ₀ hlo hhi
          have hdiv := div_le_div_of_nonneg_right hmid_ineq (le_of_lt hpi)
          have hmd1 : m - δ₀ = Real.pi * (x - ((j : ℝ) + 1 / 2) / (n : ℝ)) := by
            simp only [m, δ₀]; field_simp [ne_of_gt hn_pos]; ring
          have hmd2 : m + δ₀ = Real.pi * (x - (((j - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) := by
            have hjcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
              simpa using Nat.cast_sub hj.1 (R := ℝ)
            rw [hjcast]
            simp only [m, δ₀]; field_simp [ne_of_gt hn_pos]; ring
          rw [hmd1, hmd2] at hdiv
          calc (1 / (n : ℝ)) * f j
              = (2 * δ₀ / (Real.sin m) ^ 2) / Real.pi := by
                simp only [f, m, δ₀]; field_simp [Real.pi_ne_zero, ne_of_gt hn_pos]
            _ ≤ (h_mid j - h_mid (j - 1)) / Real.pi := hdiv
        have hsum_le :
            (1 / (n : ℝ)) * (∑ j ∈ Finset.Icc 1 (K - 1), f j) ≤
              (∑ j ∈ Finset.Icc 1 (K - 1), (h_mid j - h_mid (j - 1))) / Real.pi := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_le_sum hterm_le
        have htelesc :
            ∑ j ∈ Finset.Icc 1 (K - 1), (h_mid j - h_mid (j - 1)) = h_mid (K - 1) - h_mid 0 := by
          have hbij :
              ∑ j ∈ Finset.Icc 1 (K - 1), (h_mid j - h_mid (j - 1)) =
                ∑ j ∈ Finset.range (K - 1), (h_mid (j + 1) - h_mid j) := by
            refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
            · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Icc] at hj1 hj2; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨j + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
            · intro j hj; rw [Finset.mem_Icc] at hj
              have : j - 1 + 1 = j := by omega
              rw [this]
          rw [hbij, Finset.sum_range_sub]
        have hleft_end : h_mid (K - 1) ≤ g K := by
          have hKcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
            simpa using Nat.cast_sub hK1 (R := ℝ)
          have harg1 : 0 < Real.pi * (x - (K : ℝ) / (n : ℝ)) := mul_pos hpi (by linarith)
          have harg_le : Real.pi * (x - (K : ℝ) / (n : ℝ)) ≤
              Real.pi * (x - (((K - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) := by
            rw [hKcast]
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hpi)
            have : ((K : ℝ) - 1 + 1 / 2) / (n : ℝ) ≤ (K : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
            linarith
          have harg2 : Real.pi * (x - (((K - 1 : ℕ) : ℝ) + 1 / 2) / (n : ℝ)) < Real.pi := by
            rw [hKcast]
            have hK2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
            have : 0 < ((K : ℝ) - 1 + 1 / 2) / (n : ℝ) := div_pos (by linarith) hn_pos
            nlinarith
          exact cot_antitone_on_Icc harg1 harg_le harg2
        have hright_end : g 0 ≤ h_mid 0 := by
          have harg1 : 0 < Real.pi * (x - ((0 : ℕ) + 1 / 2) / (n : ℝ)) := by
            have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
            have : ((0 : ℝ) + 1 / 2) / (n : ℝ) ≤ (K : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
            exact mul_pos hpi (by simp; linarith)
          have harg_le : Real.pi * (x - ((0 : ℕ) + 1 / 2) / (n : ℝ)) ≤ Real.pi * (x - (0 : ℕ) / (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hpi)
            have : (0 : ℝ) < (1 / 2) / (n : ℝ) := by positivity
            simp; linarith
          have harg2 : Real.pi * (x - (0 : ℕ) / (n : ℝ)) < Real.pi := by
            simp; nlinarith
          exact cot_antitone_on_Icc harg1 harg_le harg2
        have hcomp : (h_mid (K - 1) - h_mid 0) / Real.pi ≤ (g K - g 0) / Real.pi :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hpi)
        rw [htelesc] at hsum_le
        linarith [hsum_le, hcomp]
    rw [hv_eq, hq_eq, hfejer_int]
    have hdiff_rewrite :
        (1 / 2) * fejerKernel n x +
          (Real.sin (Real.pi * (n : ℝ) * x) ^ 2 / (n : ℝ)) *
            (1 / (n : ℝ) * ∑ j ∈ Finset.Icc 1 (K - 1), f j) +
          (1 / 2) * fejerKernel n (x - (K : ℝ) / (n : ℝ)) +
          (Real.sin (Real.pi * (n : ℝ) * x) ^ 2 / (Real.pi * (n : ℝ))) *
            (Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
              Real.cos (Real.pi * (x - (K : ℝ) / (n : ℝ))) /
                Real.sin (Real.pi * (x - (K : ℝ) / (n : ℝ)))) -
          (1 / 2) * (fejerKernel n x + fejerKernel n (x - (K : ℝ) / (n : ℝ))) =
        (Real.sin (Real.pi * (n : ℝ) * x) ^ 2 / (n : ℝ)) *
          ((1 / (n : ℝ)) * (∑ j ∈ Finset.Icc 1 (K - 1), f j) - (g K - g 0) / Real.pi) := by
      simp only [g, Nat.cast_zero, zero_div, sub_zero]
      ring
    have hnonpos :
        (Real.sin (Real.pi * (n : ℝ) * x) ^ 2 / (n : ℝ)) *
          ((1 / (n : ℝ)) * (∑ j ∈ Finset.Icc 1 (K - 1), f j) - (g K - g 0) / Real.pi) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac_nonneg (by linarith)
    linarith

lemma inside_arc_bounds (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K < n) {x : ℝ}
    (hxlo : 0 < x) (hxhi : x < (K : ℝ) / (n : ℝ)) :
    0 ≤ trigPoly n (v0 n K) x ∧ trigPoly n (v0 n K) x ≤ 1 ∧
      |1 - trigPoly n (v0 n K) x| ≤ trigPoly n (q0 n K) x := by
  have hK'1 : 1 ≤ n - K := by omega
  have hK'n : n - K < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set y : ℝ := x - (K : ℝ) / (n : ℝ) + 1
  have hylo : ((n - K : ℕ) : ℝ) / (n : ℝ) < y := by
    rw [Nat.cast_sub (le_of_lt hKn)]
    have : ((n : ℝ) - (K : ℝ)) / (n : ℝ) = 1 - (K : ℝ) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    rw [this]; linarith
  have hyhi : y < 1 := by linarith
  have hout := outside_arc_bounds n (n - K) hK'1 hK'n hylo hyhi
  have hVy : trigPoly n (v0 n (n - K)) y = 1 - trigPoly n (v0 n K) x := by
    have hp := trigPoly_periodic n (v0 n (n - K)) (x - (K : ℝ) / (n : ℝ)) 1
    simp only [Int.cast_one] at hp
    have hc := trigPoly_v0_comp n K hK1 hKn x
    linarith
  have hQy : trigPoly n (q0 n (n - K)) y = trigPoly n (q0 n K) x := by
    have hp := trigPoly_periodic n (q0 n (n - K)) (x - (K : ℝ) / (n : ℝ)) 1
    simp only [Int.cast_one] at hp
    rw [show y = x - (K : ℝ) / (n : ℝ) + 1 from rfl, hp, trigPoly_q0_comp n K (le_of_lt hKn) x]
  have hQle := trigPoly_q0_le_half n K hK1 hKn x
  rw [hVy, hQy] at hout
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_of_nonneg hout.1]
  exact hout.2

lemma pointwise_bounds_zero (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K < n) (x : ℝ) :
    let L : ℝ := (K : ℝ) / (n : ℝ)
    let I : ℝ → ℝ := fun t => if Int.fract t ≤ L then 1 else 0
    0 ≤ trigPoly n (v0 n K) x ∧ trigPoly n (v0 n K) x ≤ 1 ∧
      |I x - trigPoly n (v0 n K) x| ≤ trigPoly n (q0 n K) x := by
  intro L I
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
  set y : ℝ := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  have hx_eq : x = y + ((⌊x⌋ : ℤ) : ℝ) := by
    simp only [y, Int.fract]; ring
  have hVx : trigPoly n (v0 n K) x = trigPoly n (v0 n K) y := by
    conv_lhs => rw [hx_eq]
    exact trigPoly_periodic n (v0 n K) y ⌊x⌋
  have hQx : trigPoly n (q0 n K) x = trigPoly n (q0 n K) y := by
    conv_lhs => rw [hx_eq]
    exact trigPoly_periodic n (q0 n K) y ⌊x⌋
  rw [hVx, hQx]
  by_cases hyL : y ≤ L
  · have hIx : I x = 1 := ite_eq_left hyL
    rw [hIx]
    by_cases hy_pos : 0 < y
    · by_cases hy_lt : y < L
      · exact inside_arc_bounds n K hK1 hKn hy_pos hy_lt
      · have hy_eq : y = L := le_antisymm hyL (not_lt.mp hy_lt)
        rw [hy_eq]
        let seq : ℕ → ℝ := fun m => L - L / ((m : ℝ) + 2)
        have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds L) := by
          have h1 : Filter.Tendsto (fun m : ℕ => L / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa [seq] using tendsto_const_nhds.sub h1
        have hseq_in : ∀ m : ℕ, 0 < seq m ∧ seq m < L := by
          intro m
          have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          have hdiv_pos : 0 < L / ((m : ℝ) + 2) := div_pos hL_pos (by linarith)
          have hdiv_lt : L / ((m : ℝ) + 2) < L := by
            rw [div_lt_iff₀ (by linarith)]; nlinarith
          exact ⟨by simp [seq]; linarith, by simp [seq]; linarith⟩
        have hV_lim : Filter.Tendsto (fun m => trigPoly n (v0 n K) (seq m))
            Filter.atTop (nhds (trigPoly n (v0 n K) L)) :=
          (trigPoly_continuous n (v0 n K)).continuousAt.tendsto.comp hseq_lim
        have hQ_lim : Filter.Tendsto (fun m => trigPoly n (q0 n K) (seq m))
            Filter.atTop (nhds (trigPoly n (q0 n K) L)) :=
          (trigPoly_continuous n (q0 n K)).continuousAt.tendsto.comp hseq_lim
        have h_all : ∀ m : ℕ,
            0 ≤ trigPoly n (v0 n K) (seq m) ∧ trigPoly n (v0 n K) (seq m) ≤ 1 ∧
              |1 - trigPoly n (v0 n K) (seq m)| ≤ trigPoly n (q0 n K) (seq m) :=
          fun m => inside_arc_bounds n K hK1 hKn (hseq_in m).1 (hseq_in m).2
        refine ⟨ge_of_tendsto hV_lim (Filter.Eventually.of_forall fun m => (h_all m).1),
          le_of_tendsto hV_lim (Filter.Eventually.of_forall fun m => (h_all m).2.1),
          le_of_tendsto_of_tendsto
            ((continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hV_lim)
            hQ_lim (Filter.Eventually.of_forall fun m => (h_all m).2.2)⟩
    · have hy_eq : y = 0 := le_antisymm (not_lt.mp hy_pos) hy0
      rw [hy_eq]
      let seq : ℕ → ℝ := fun m => L / ((m : ℝ) + 2)
      have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hseq_in : ∀ m : ℕ, 0 < seq m ∧ seq m < L := by
        intro m
        have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        exact ⟨div_pos hL_pos (by linarith), (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩
      have hV_lim : Filter.Tendsto (fun m => trigPoly n (v0 n K) (seq m))
          Filter.atTop (nhds (trigPoly n (v0 n K) 0)) :=
        (trigPoly_continuous n (v0 n K)).continuousAt.tendsto.comp hseq_lim
      have hQ_lim : Filter.Tendsto (fun m => trigPoly n (q0 n K) (seq m))
          Filter.atTop (nhds (trigPoly n (q0 n K) 0)) :=
        (trigPoly_continuous n (q0 n K)).continuousAt.tendsto.comp hseq_lim
      have h_all : ∀ m : ℕ,
          0 ≤ trigPoly n (v0 n K) (seq m) ∧ trigPoly n (v0 n K) (seq m) ≤ 1 ∧
            |1 - trigPoly n (v0 n K) (seq m)| ≤ trigPoly n (q0 n K) (seq m) :=
        fun m => inside_arc_bounds n K hK1 hKn (hseq_in m).1 (hseq_in m).2
      refine ⟨ge_of_tendsto hV_lim (Filter.Eventually.of_forall fun m => (h_all m).1),
        le_of_tendsto hV_lim (Filter.Eventually.of_forall fun m => (h_all m).2.1),
        le_of_tendsto_of_tendsto
          ((continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hV_lim)
          hQ_lim (Filter.Eventually.of_forall fun m => (h_all m).2.2)⟩
  · have hIx : I x = 0 := ite_eq_right hyL
    rw [hIx]
    have hout := outside_arc_bounds n K hK1 hKn (not_le.mp hyL) hy1
    have hQle := trigPoly_q0_le_half n K hK1 hKn y
    refine ⟨hout.1, by linarith, ?_⟩
    rw [zero_sub, abs_neg, abs_of_nonneg hout.1]
    exact hout.2

end ClosedArcTrigSandwichAux

theorem Conjectures.LonelyRunner.ClosedArcTrigonometricSandwich : (by
  classical
  exact
    (∀ (n K : ℕ), 1 ≤ K → K < n → ∀ (a : ℝ),
      let L : ℝ := (K : ℝ) / (n : ℝ)
      let I : ℝ → ℝ := fun x => if Int.fract (x - a) ≤ L then 1 else 0
      let P : (ℤ → ℂ) → ℝ → ℝ := fun c x =>
        (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
          c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))).re
      ∃ (v q : ℤ → ℂ),
        v 0 = (K : ℂ) / (n : ℂ) ∧ q 0 = 1 / (n : ℂ) ∧
        (∀ k : ℤ, v (-k) = star (v k) ∧ q (-k) = star (q k)) ∧
        (∀ k : ℤ, n ≤ k.natAbs → v k = 0 ∧ q k = 0) ∧
        (∀ k : ℤ, k ≠ 0 →
          ‖v k‖ ≤ |Real.sin (Real.pi * (k : ℝ) * L)| /
            (Real.pi * (k.natAbs : ℝ)) ∧ ‖q k‖ ≤ 1 / (n : ℝ)) ∧
        (∀ x : ℝ, 0 ≤ P v x ∧ P v x ≤ 1 ∧ |I x - P v x| ≤ P q x)) ∧
    (∀ (m : ℕ) (i : Fin m) (J : Finset (Fin m)) (I V Q : Fin m → ℝ),
      i ∉ J →
      (∀ j, (I j = 0 ∨ I j = 1) ∧ 0 ≤ V j ∧ V j ≤ 1 ∧ |I j - V j| ≤ Q j) →
      (∑ j ∈ J, (V i * V j - Q i * V j - Q j * V i)) -
        (∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), V i * V j * V k) ≤
        (if I i = 1 ∧ (∃ j ∈ J, I j = 1) then 1 else 0))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro n K hK1 hKn a
    have hn1 : 1 ≤ n := by omega
    dsimp only
    let shift : ℤ → ℂ := fun k =>
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ)))
    refine ⟨fun k => ClosedArcTrigSandwichAux.v0 n K k * shift k,
      fun k => ClosedArcTrigSandwichAux.q0 n K k * shift k, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [shift, ClosedArcTrigSandwichAux.v0_zero]
    · simp [shift, ClosedArcTrigSandwichAux.q0_zero n K hn1]
    · intro k
      have hshift_neg : shift (-k) = star (shift k) := by
        simp only [shift, Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_intCast, Int.cast_neg]
        ring
      dsimp only
      constructor
      · rw [ClosedArcTrigSandwichAux.v0_neg, hshift_neg, star_mul']
      · rw [ClosedArcTrigSandwichAux.q0_neg, hshift_neg, star_mul']
    · intro k hk
      dsimp only
      rw [ClosedArcTrigSandwichAux.v0_eq_zero_of_le n K k hk hn1,
        ClosedArcTrigSandwichAux.q0_eq_zero_of_le n K k hk]
      simp
    · intro k hk
      have hshift_norm : ‖shift k‖ = 1 := by
        have : -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ)) =
            ((-(2 * Real.pi * (k : ℝ) * a) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        simp only [shift, this, Complex.norm_exp_ofReal_mul_I]
      dsimp only
      constructor
      · rw [norm_mul, hshift_norm, mul_one]
        exact ClosedArcTrigSandwichAux.norm_v0_le n K k hk
      · rw [norm_mul, hshift_norm, mul_one]
        exact ClosedArcTrigSandwichAux.norm_q0_le n K hn1 k
    · intro x
      have hshift_poly : ∀ c : ℤ → ℂ,
          (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
              c k * shift k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))).re =
            ClosedArcTrigSandwichAux.trigPoly n c (x - a) := by
        intro c
        unfold ClosedArcTrigSandwichAux.trigPoly
        apply congrArg Complex.re
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc]
        apply congrArg (c k * ·)
        simp only [shift, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp only
      rw [hshift_poly, hshift_poly]
      exact ClosedArcTrigSandwichAux.pointwise_bounds_zero n K hK1 hKn (x - a)
  · intro m i J I V Q hi h
    exact ClosedArcTrigSandwichAux.part2_bound m i J I V Q hi h

/-!
We use the short relation space to choose coordinates in its quotient.
Independent coordinates have no nontrivial resonance supported on at
most three of them in the frequency box. This makes the two- and
three-factor averages in the closed-arc bound exact.

The coordinate strategy is from the task brief (lXiaoSel1). The grid
estimate and the conversion to characters adapt qubyyang's argument in
Conjectures.LonelyRunner.TwoSupportRelationComponents (b3ecfb09e).
-/

open Finset Module Submodule
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace RankThree

abbrev I := Fin 11
variable {p : ℕ} [Fact p.Prime] [NeZero p]
abbrev V (p : ℕ) := I → ZMod p


def R (u : V p) (H : ℕ) (h : I → ℤ) : Prop :=
  (∀ j, (h j).natAbs ≤ H) ∧
  (univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
  (∑ j, (h j : ZMod p) * u j) = 0

def row (p : ℕ) (h : I → ℤ) : V p := fun i => (h i : ZMod p)

def short (u : V p) (H s : ℕ) : Prop := ∃ h : Fin s → I → ℤ,
  LinearIndependent (ZMod p) (fun i => row p (h i)) ∧ ∀ i, R u H (h i)

def rows (u : V p) (H : ℕ) : Set (V p) :=
  {v | ∃ h, row p h = v ∧ R u H h}

def S (u : V p) (H : ℕ) := span (ZMod p) (rows u H)

def axis (u : V p) (H : ℕ) (i : I) : V p ⧸ S u H :=
  (S u H).mkQ ((Pi.basisFun (ZMod p) I) i)

theorem short_of_dim {u : V p} {H s : ℕ} (hs : s ≤ finrank (ZMod p) (S u H)) :
    short u H s := by
  classical
  obtain ⟨b, hb, he, hl⟩ := exists_linearIndependent (ZMod p) (rows u H)
  let : Fintype b := Fintype.ofFinite b
  have hcard : s ≤ Fintype.card b := by
    rw [← finrank_span_eq_card hl, Subtype.range_coe, he]
    exact hs
  let e : Fin s ↪ b := (Fin.castLEEmb hcard).trans (Fintype.equivFin b).symm.toEmbedding
  choose h hh hr using fun i : Fin s => show ∃ h, row p h = (e i).val ∧ R u H h from
    hb (e i).property
  refine ⟨h, ?_, hr⟩
  simp_rw [hh]
  exact hl.comp e e.injective

omit [NeZero p] in
theorem axis_span (u : V p) (H : ℕ) :
    span (ZMod p) (Set.range (axis u H)) = ⊤ := by
  rw [show axis u H = (S u H).mkQ ∘ (Pi.basisFun (ZMod p) I) from rfl,
    Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    LinearMap.range_eq_top.mpr (S u H).mkQ_surjective]

omit [NeZero p] in
theorem axis_ne (u : V p) (hu : ∀ i, u i ≠ 0) (H : ℕ) (i : I) : axis u H i ≠ 0 := by
  intro h
  have he : (Pi.basisFun (ZMod p) I) i ∈ S u H := by
    rw [← (S u H).ker_mkQ, LinearMap.mem_ker]
    exact h
  let φ : V p →ₗ[ZMod p] ZMod p := ∑ i : I, (u i) • LinearMap.proj i
  have hφ (v : V p) : φ v = ∑ j, v j * u j := by
    simp [φ, LinearMap.sum_apply, mul_comm]
  have hs : S u H ≤ LinearMap.ker φ := by
    apply span_le.mpr
    rintro v ⟨h, rfl, -, -, hv⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    exact hv
  have hz := LinearMap.mem_ker.mp (hs he)
  rw [hφ, Pi.basisFun_apply] at hz
  exact hu i (by simpa [Pi.single_apply] using hz)


section
variable {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Module.Finite F W]
  {v : I → W}

omit [Module.Finite F W] in
lemma dimOn {A : Finset I} (ha : LinearIndepOn F v ↑A) :
    finrank F (span F (v '' (A : Set I))) = A.card := by
  rw [← Set.range_domRestrict]
  exact (finrank_span_eq_card ha).trans (Fintype.card_coe A)

omit [Module.Finite F W] in
lemma chooseAxis {r : ℕ} (htop : span F (Set.range v) = ⊤)
    (hd : r ≤ finrank F W) :
    ∃ A : Finset I, A.card = r ∧ LinearIndepOn F v ↑A := by
  classical
  obtain ⟨b, -, -, hs, hb⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn F v ∅ by simp) (Set.empty_subset (Set.univ : Set I))
  have he : span F (v '' b) = ⊤ := by
    rw [Set.image_univ] at hs
    exact top_unique (htop ▸ (span_le.mpr hs : span F (Set.range v) ≤ span F (v '' b)))
  have hi : LinearIndepOn F v ↑b.toFinset := by simpa
  have hc := dimOn hi
  rw [Set.coe_toFinset, he, finrank_top] at hc
  obtain ⟨A, ha, hr⟩ := exists_subset_card_eq (hd.trans_eq hc)
  exact ⟨A, hr, hi.mono (coe_subset.mpr ha)⟩

lemma chooseBefore {r : ℕ} {A : Finset I} (ha : LinearIndepOn F v ↑A) (hr : r+1 ≤ A.card)
    (i : I) (hi : v i ≠ 0) :
    ∃ J : Finset I, J ⊆ A ∧ i ∉ J ∧ J.card = r ∧ LinearIndepOn F v ↑(insert i J) := by
  classical
  obtain ⟨b,hb,hbi,hs,hl⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn F v {i} from (linearIndepOn_singleton_iff F).mpr hi)
    (show ({i} : Set I) ⊆ insert i (A : Set I) by simp)
  have hm : span F (v '' (A : Set I)) ≤ span F (v '' b) :=
    span_le.mpr ((Set.image_mono (Set.subset_insert i _)).trans hs)
  have ht := finrank_mono hm
  have hli : LinearIndepOn F v ↑b.toFinset := by simpa
  rw [dimOn ha, ← Set.coe_toFinset b, dimOn hli] at ht
  obtain ⟨J, hj, hc⟩ := exists_subset_card_eq
    (show r ≤ (b.toFinset.erase i).card by rw [card_erase_of_mem (Set.mem_toFinset.mpr (hbi (by simp)))]; omega)
  refine ⟨J, ?_, fun h => notMem_erase _ _ (hj h), hc, hl.mono ?_⟩
  · intro j h
    have h' := mem_erase.mp (hj h)
    exact (Set.mem_insert_iff.mp (hb (Set.mem_toFinset.mp h'.2))).resolve_left h'.1
  · intro j h
    rcases mem_insert.mp h with rfl|h
    · exact hbi (by simp)
    exact Set.mem_toFinset.mp (mem_erase.mp (hj h)).2
end


omit [NeZero p] in
lemma mixed (u : V p) (h₈ : short u 39 8) (h₉ : short u 49 9) :
    ∃ h : Fin 9 → I → ℤ, LinearIndependent (ZMod p) (fun i => row p (h i)) ∧
      ∀ i, R u (if i.val < 8 then 39 else 49) (h i) := by
  obtain ⟨a, ha, ha'⟩ := h₈
  obtain ⟨b, hb, hb'⟩ := h₉
  have h : ∃ i, row p (b i) ∉ span (ZMod p) (Set.range fun j => row p (a j)) := by
    by_contra! hc
    have hle : span (ZMod p) (Set.range fun j => row p (b j)) ≤
        span (ZMod p) (Set.range fun j => row p (a j)) := span_le.mpr (Set.range_subset_iff.mpr hc)
    have hbad := finrank_mono hle
    rw [finrank_span_eq_card ha, finrank_span_eq_card hb, Fintype.card_fin, Fintype.card_fin] at hbad
    omega
  obtain ⟨j,hj⟩ := h
  refine ⟨Fin.snoc a (b j), ?_, ?_⟩
  · convert ha.finSnoc hj using 1
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last]
      exact hb' j
    · simpa [k.isLt] using ha' k

lemma anchors {u : V p} {H r s : ℕ} (hrs : r+s=12) (hn : ¬ short u H s) :
    ∃ A : Finset I, A.card = r ∧ LinearIndepOn (ZMod p) (axis u H) ↑A := by
  apply chooseAxis (axis_span u H)
  have h := (S u H).finrank_quotient_add_finrank
  have h' : ¬ s ≤ finrank (ZMod p) (S u H) := fun he => hn (short_of_dim he)
  rw [show finrank (ZMod p) (V p) = 11 by simp [V,I]] at h
  omega


omit [NeZero p] in
lemma zeroRow {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A)
    {h : I → ℤ} (rh : R u H h) (hh : ∀ i, i ∉ A → h i = 0) (hp : H < p) :
    ∀ i, h i = 0 := by
  have hz : ∑ i ∈ A, (h i : ZMod p) • axis u H i = 0 := by
    have hmem : row p h ∈ S u H := subset_span (show row p h ∈ rows u H from ⟨h,rfl,rh⟩)
    have he : (∑ i ∈ A, (h i : ZMod p) • (Pi.basisFun (ZMod p) I) i) = row p h := by
      ext j
      by_cases hj : j ∈ A
      · simp [Pi.basisFun_apply, Pi.single_apply, hj, row]
      · simp [Pi.basisFun_apply, Pi.single_apply, hj, row, hh j hj]
    rw [← (S u H).ker_mkQ, LinearMap.mem_ker, ← he, map_sum] at hmem
    simp only [map_smul] at hmem
    exact hmem
  intro i
  by_cases hi : i ∈ A
  · have hv := (linearIndepOn_iff'.mp ha) A (fun j => (h j : ZMod p)) (by rfl) hz i hi
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (h i) p).mp hv
    have dvd : p ∣ (h i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    by_contra hn
    exact (not_le.mpr (lt_of_le_of_lt (rh.1 i) hp)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) dvd)
  · exact hh i hi

omit [NeZero p] in
lemma clean3 {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j k : I} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ℤ) (ha' : a.natAbs ≤ H) (hb' : b.natAbs ≤ H) (hc' : c.natAbs ≤ H)
    (hs : (a : ZMod p)*u i + (b : ZMod p)*u j + (c : ZMod p)*u k = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let h : I → ℤ := fun l => if l=i then a else if l=j then b else if l=k then c else 0
  have h0 := fun (l : I) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) =>
    show h l = 0 by simp [h,hli,hlj,hlk]
  have hr : R u H h := by
    refine ⟨fun l => ?_, ?_, ?_⟩
    · dsimp [h]; split_ifs <;> simp [*]
    · apply le_trans (b := ({i,j,k} : Finset I).card)
      · apply card_le_card
        intro l hl
        have hne := (mem_filter.mp hl).2
        simp only [mem_insert,mem_singleton]
        by_contra! hn
        exact hne (h0 l hn.1 hn.2.1 hn.2.2)
      · simp [hij,hik,hjk]
    · rw [← sum_subset (subset_univ ({i,j,k} : Finset I)) (by
        intro l _ hn
        simp at hn
        rw [h0 l hn.1 hn.2.1 hn.2.2]; simp)]
      simp [h,hij,hik,hjk,hij.symm,hik.symm,hjk.symm,← add_assoc,hs]
  have hz := zeroRow ha hr (fun l hl => h0 l (by rintro rfl; contradiction)
    (by rintro rfl; contradiction) (by rintro rfl; contradiction)) hp
  exact ⟨by simpa [h] using hz i, by simpa [h,hij.symm] using hz j,
    by simpa [h,hik.symm,hjk.symm] using hz k⟩


omit [NeZero p] in
lemma clean2 {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (a b : ℤ) (ha' : a.natAbs ≤ H) (hb' : b.natAbs ≤ H)
    (hs : (a : ZMod p)*u i + (b : ZMod p)*u j = 0) :
    a = 0 ∧ b = 0 := by
  let h : I → ℤ := fun l => if l=i then a else if l=j then b else 0
  have h0 := fun (l : I) (hli : l ≠ i) (hlj : l ≠ j) =>
    show h l = 0 by simp [h,hli,hlj]
  have hr : R u H h := by
    refine ⟨fun l => ?_, ?_, ?_⟩
    · dsimp [h]; split_ifs <;> simp [*]
    · apply le_trans (b := ({i,j} : Finset I).card)
      · apply card_le_card
        intro l hl
        have hne := (mem_filter.mp hl).2
        simp only [mem_insert,mem_singleton]
        by_contra! hn
        exact hne (h0 l hn.1 hn.2)
      · simp [hij]
    · rw [← sum_subset (subset_univ ({i,j} : Finset I)) (by
        intro l _ hn
        simp at hn
        rw [h0 l hn.1 hn.2]; simp)]
      simp [h,hij,hij.symm,hs]
  have hz := zeroRow ha hr (fun l hl => h0 l (by rintro rfl; contradiction)
    (by rintro rfl; contradiction)) hp
  exact ⟨by simpa [h] using hz i, by simpa [h,hij.symm] using hz j⟩

lemma boxBound {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p) (hc : 3 ≤ A.card) :
    (H+1)^3 ≤ p := by
  obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hB
  have hi := hBA (show i ∈ ({i,j,k} : Finset I) by simp)
  have hj := hBA (show j ∈ ({i,j,k} : Finset I) by simp)
  have hk := hBA (show k ∈ ({i,j,k} : Finset I) by simp)
  let f : Fin (H+1) × Fin (H+1) × Fin (H+1) → ZMod p :=
    fun v => (v.1.val : ZMod p) * u i + (v.2.1.val : ZMod p) * u j + (v.2.2.val : ZMod p) * u k
  have hf : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨d,e,g⟩ h
    dsimp only [f] at h
    obtain ⟨h₁,h₂,h₃⟩ := clean3 ha hp hi hj hk hij hik hjk ((a.val : ℤ) - d.val)
      ((b.val : ℤ) - e.val) ((c.val : ℤ) - g.val) (by omega) (by omega) (by omega)
      (by push_cast; rw [sub_mul,sub_mul,sub_mul,sub_add_sub_comm,sub_add_sub_comm,h,sub_self])
    exact Prod.ext (Fin.ext (by simp only; omega)) (Prod.ext (Fin.ext (by simp only; omega))
      (Fin.ext (by simp only; omega)))
  have h := Fintype.card_le_of_injective _ hf
  simpa [ZMod.card, pow_succ, mul_assoc] using h


/- The one-dimensional count and character conversion here are adapted from
   qubyyang's TwoSupportRelationComponents (b3ecfb09e, Apache-2.0).
   We use the degree H sandwich instead of the fixed degree 189. -/
theorem gridBound (a : ℝ) (d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun j : Fin d =>
      Int.fract (a + (j.val : ℝ) / (d : ℝ)) ≤ (1 : ℝ) / 20 ∨
      (19 : ℝ) / 20 ≤ Int.fract (a + (j.val : ℝ) / (d : ℝ)))).card ≤ d / 10 + 1 := by
  let lo : ℝ := (d : ℝ) * (-1 / 20) - (d : ℝ) * a
  let hi : ℝ := (d : ℝ) * (1 / 20) - (d : ℝ) * a
  let f : ℤ → Fin d := fun z => ⟨z.natMod d, Int.natMod_lt hd.ne'⟩
  refine le_trans (Finset.card_le_card_of_surjOn (s := Finset.Icc ⌈lo⌉ ⌊hi⌋) f ?_) ?_
  · intro j hj
    let x := a + (j.val : ℝ) / (d : ℝ)
    have hx : Int.fract x ≤ 1 / 20 ∨ 19 / 20 ≤ Int.fract x :=
      (Finset.mem_filter.mp hj).2
    obtain ⟨t, ht₁, ht₂⟩ : ∃ t : ℤ, -1 / 20 ≤ x - (t : ℝ) ∧ x - (t : ℝ) ≤ 1 / 20 := by
      rcases hx with h | h
      · refine ⟨⌊x⌋, ?_, h⟩
        exact le_trans (by norm_num : (-1 : ℝ) / 20 ≤ 0) (Int.fract_nonneg x)
      · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
        · push_cast
          linarith only [h, Int.fract_add_floor x]
        · push_cast
          linarith only [Int.fract_lt_one x, Int.fract_add_floor x]
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    let z : ℤ := (j.val : ℤ) - (d : ℤ) * t
    have hz : (z : ℝ) = (d : ℝ) * (x - (t : ℝ)) - (d : ℝ) * a := by
      dsimp only [z, x]
      push_cast
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hdR.ne']
      ring
    refine ⟨z, ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₁ hdR.le) _
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₂ hdR.le) _
    · apply Fin.ext
      change z.natMod d = j.val
      have hjd : (j.val : ℤ) < (d : ℤ) := by exact_mod_cast j.isLt
      dsimp only [z, Int.natMod]
      rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hjd,
        Int.toNat_natCast]
  · rw [Int.card_Icc]
    have hgap : 10 * (⌊hi⌋ - ⌈lo⌉) ≤ (d : ℤ) := by
      have hreal : (10 : ℝ) * ((⌊hi⌋ : ℝ) - (⌈lo⌉ : ℝ)) ≤ (d : ℝ) := by
        have hlen : 10 * (hi - lo) = (d : ℝ) := by
          dsimp only [hi, lo]
          ring
        linarith only [Int.floor_le hi, Int.le_ceil lo, hlen]
      exact_mod_cast hreal
    omega
def arcBad (x : ℝ) : Prop :=
  Int.fract x ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ Int.fract x

def badInd (x : ℝ) : ℝ := if arcBad x then 1 else 0

theorem badInd_binary (x : ℝ) : badInd x = 0 ∨ badInd x = 1 := by
  by_cases hx : arcBad x <;> simp [badInd, hx]

theorem sum_bad {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 0 < p)
    (a : ℝ) (v : ZMod p) (hv : v ≠ 0) :
    (∑ l : ZMod p, badInd (a + ((l * v).val : ℝ) / (p : ℝ))) ≤ (p : ℝ) / 10 + 1 := by
  let e : ZMod p ≃ Fin p := (Equiv.mulRight₀ v hv).trans
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun j => (j.val : ZMod p)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt) }
  have hs := e.sum_comp (fun j => badInd (a + (j.val : ℝ) / (p : ℝ)))
  change (∑ l : ZMod p, badInd (a + ((l * v).val : ℝ) / (p : ℝ))) = _ at hs
  rw [hs]
  unfold badInd
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hb := gridBound a p hp
  have hR : (((Finset.univ.filter (fun j : Fin p =>
      arcBad (a + (j.val : ℝ) / (p : ℝ)))).card : ℕ) : ℝ) ≤ ((p / 10 + 1 : ℕ) : ℝ) := by
    unfold arcBad
    exact_mod_cast hb
  refine hR.trans ?_
  push_cast
  apply add_le_add_left
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
  exact_mod_cast Nat.div_mul_le_self p 10

def ePhase (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

theorem mode_eq_phase {p : ℕ} [NeZero p] (w l : ZMod p) (k : ℤ) :
    ZMod.stdAddChar ((k : ZMod p) * w * l) =
      ePhase ((k : ℝ) * (((l*w).val : ℝ)/(p : ℝ))) := by
  have hm : ((k : ZMod p) * w * l) = ((k * ((l*w).val : ℤ) : ℤ) : ZMod p) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ac_rfl
  rw [hm, ZMod.stdAddChar_coe, ePhase]
  congr 1
  push_cast
  ring



def band (H : ℕ) := Finset.Icc (-(H:ℤ)) (H:ℤ)

def poly (H : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℝ :=
  (∑ k ∈ band H, c k * ePhase ((k : ℝ)*x)).re

lemma polyReal {H : ℕ} {c : ℤ → ℂ} (hc : ∀ k, c (-k) = star (c k)) (x : ℝ) :
    (poly H c x : ℂ) = ∑ k ∈ band H, c k * ePhase ((k : ℝ)*x) := by
  let f : ℤ → ℂ := fun k => c k * ePhase ((k : ℝ)*x)
  have hsymm : conj (∑ k ∈ band H, f k) = ∑ k ∈ band H, f k := by
    rw [map_sum]
    refine sum_bij' (fun k _ => -k) (fun k _ => -k) ?_ ?_ ?_ ?_ ?_
    · simp [band]; omega
    · simp [band]; omega
    · simp
    · simp
    · intro k _
      simp only [f, hc, ePhase, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.star_def, map_ofNat]
      push_cast
      congr 2; ring
  have him := congrArg Complex.im hsymm
  simp only [Complex.conj_im] at him
  change (((∑ k ∈ band H, f k).re : ℝ) : ℂ) = ∑ k ∈ band H, f k
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im]; linarith

def Wave (H : ℕ) (v : ZMod p) (f : ZMod p → ℝ) (m : ℝ) : Prop :=
  ∃ c : ℤ → ℂ, c 0 = (m : ℂ) ∧ ∀ l, (f l : ℂ) =
    ∑ k ∈ band H, c k * ZMod.stdAddChar ((k : ZMod p)*v*l)

lemma wave_poly {H : ℕ} {c : ℤ → ℂ} (hc : ∀ k, c (-k) = star (c k))
    {m : ℝ} (hm : c 0 = (m : ℂ)) (v : ZMod p) (z : ℝ) :
    Wave H v (fun l => poly H c (z + ((l*v).val : ℝ)/(p : ℝ))) m := by
  refine ⟨fun k => c k * ePhase ((k : ℝ)*z), by simp [ePhase,hm], fun l => ?_⟩
  rw [polyReal hc]
  refine sum_congr rfl fun k _ => ?_
  rw [mode_eq_phase, mul_assoc]
  unfold ePhase
  rw [← Complex.exp_add]
  push_cast
  congr 2; ring

lemma char_total (t : ZMod p) :
    ∑ l : ZMod p, ZMod.stdAddChar (t * l) = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card p]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)


lemma freq_cancel {α : Type} (T : Finset α) (a₀ : α) (h₀ : a₀ ∈ T)
    (t : α → ZMod p) (c : α → ℂ) (hz : t a₀ = 0)
    (ht : ∀ a ∈ T, t a = 0 → a = a₀) :
    (∑ l : ZMod p, ∑ a ∈ T, c a * ZMod.stdAddChar (t a * l)) = c a₀ * p := by
  rw [sum_comm, sum_eq_single_of_mem a₀ h₀]
  · rw [← mul_sum, char_total, ite_eq_left hz]
  · intro a ha hne
    rw [← mul_sum, char_total, ite_eq_right (mt (ht a ha) hne), mul_zero]

lemma inBand {H : ℕ} {a : ℤ} (ha : a ∈ band H) : a.natAbs ≤ H := by
  have := mem_Icc.mp ha
  omega

lemma pairAvg {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    {f g : ZMod p → ℝ} {m n : ℝ}
    (hf : Wave H (u i) f m) (hg : Wave H (u j) g n) :
    ∑ l, f l * g l = m * n * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  let t := fun a : ℤ × ℤ => (a.1 : ZMod p)*u i + (a.2 : ZMod p)*u j
  let w := fun a : ℤ × ℤ => c a.1 * d a.2
  have h := freq_cancel (band H ×ˢ band H) (0,0) (by simp [band]) t w (by simp [t]) (by
    rintro ⟨a,b⟩ hab he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨rfl,rfl⟩ := clean2 ha hp hi hj hij a b (inBand h₁) (inBand h₂) he
    rfl)
  apply Complex.ofReal_injective
  push_cast
  rw [← hc, ← hd, show c 0 * d 0 = w (0,0) from rfl, ← h]
  refine sum_congr rfl fun l _ => ?_
  rw [hf,hg,sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [w,t,add_mul, AddChar.map_add_eq_mul]
  ac_rfl


lemma tripleAvg {u : V p} {H : ℕ} {A : Finset I}
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hp : H < p)
    {i j k : I} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {f g h : ZMod p → ℝ} {m n r : ℝ}
    (hf : Wave H (u i) f m) (hg : Wave H (u j) g n) (hh : Wave H (u k) h r) :
    ∑ l, f l * g l * h l = m * n * r * p := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨d,hd,hg⟩ := hg
  obtain ⟨e,he,hh⟩ := hh
  let t := fun a : ℤ × ℤ × ℤ =>
    (a.1 : ZMod p)*u i + (a.2.1 : ZMod p)*u j + (a.2.2 : ZMod p)*u k
  let w := fun a : ℤ × ℤ × ℤ => c a.1 * d a.2.1 * e a.2.2
  have ht := freq_cancel (band H ×ˢ band H ×ˢ band H) (0,0,0) (by simp [band]) t w
    (by simp [t]) (by
    rintro ⟨a,b,c'⟩ hab hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hab
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
    obtain ⟨rfl,rfl,rfl⟩ := clean3 ha hp hi hj hk hij hik hjk a b c'
      (inBand h₁) (inBand h₂) (inBand h₃) hz
    rfl)
  apply Complex.ofReal_injective
  push_cast
  rw [← hc, ← hd, ← he, show c 0 * d 0 * e 0 = w (0,0,0) from rfl, ← ht]
  refine sum_congr rfl fun l _ => ?_
  rw [hf,hg,hh,mul_assoc,sum_product,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product,sum_mul,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun c' _ => ?_
  simp only [w,t,add_mul, AddChar.map_add_eq_mul]
  ac_rfl


def X (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ :=
  z i + ((l*u i).val : ℝ)/(p : ℝ)

def B (u : V p) (z : I → ℝ) (i : I) (l : ZMod p) : ℝ := badInd (X u z i l)

lemma arcI (x : ℝ) :
    badInd x = if Int.fract (x - (-1/20)) ≤ 1/10 then 1 else 0 := by
  have h : Int.fract (x - (-1/20)) = Int.fract (Int.fract x + 1/20) := by
    rw [neg_div, sub_neg_eq_add, Int.fract_fract_add]
  rw [h]
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  by_cases hx : 19/20 ≤ Int.fract x
  · have he : Int.fract (Int.fract x + 1/20) = Int.fract x + 1/20 - 1 := by
      rw [Int.fract, show ⌊Int.fract x + 1/20⌋ = 1 by
        apply Int.floor_eq_iff.mpr; push_cast; constructor <;> linarith, Int.cast_one]
    simp only [badInd, arcBad, he, hx, or_true, ↓reduceIte, show Int.fract x + 1/20 - 1 ≤ 1/10 by linarith]
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    have he : Int.fract x + 1/20 ≤ 1/10 ↔ Int.fract x ≤ 1/20 := by constructor <;> intro <;> linarith
    simp only [badInd,arcBad,hx,he,or_false]

lemma sandwich (u : V p) (z : I → ℝ) (H K : ℕ) (hk : 1 ≤ K) (he : 10*K = H+1) :
    ∃ v q : I → ZMod p → ℝ,
      (∀ i, Wave H (u i) (v i) (1/10)) ∧
      (∀ i, Wave H (u i) (q i) (1/((H:ℝ)+1))) ∧
      ∀ l i, (B u z i l = 0 ∨ B u z i l = 1) ∧
        0 ≤ v i l ∧ v i l ≤ 1 ∧ |B u z i l - v i l| ≤ q i l := by
  obtain ⟨a,b,ha,hb,hc,-,-,h⟩ :=
    Conjectures.LonelyRunner.ClosedArcTrigonometricSandwich.1 (H+1) K hk (by omega) (-1/20)
  have hn : (K : ℝ) / ((H+1:ℕ) : ℝ) = 1/10 := by
    rw [← he]; push_cast
    have : (0:ℝ) < K := by exact_mod_cast hk
    field_simp
  refine ⟨fun i l => poly H a (X u z i l), fun i l => poly H b (X u z i l),
    fun i => wave_poly (fun k => (hc k).1) ?_ (u i) (z i),
    fun i => wave_poly (fun k => (hc k).2) ?_ (u i) (z i), fun l i => ?_⟩
  · rw [ha, ← hn]; push_cast; rfl
  · rw [hb]; push_cast; rfl
  · refine ⟨badInd_binary _, ?_⟩
    have hs := h (X u z i l)
    dsimp only [B,poly,band,ePhase]
    rw [arcI]
    rw [hn, show 1 - ((H+1:ℕ) : ℤ) = -(H:ℤ) by omega,
      show ((H+1:ℕ) : ℤ) - 1 = (H:ℤ) by omega] at hs
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using hs

lemma countPairs (J : Finset I) :
    ∑ j ∈ J, (J.filter (fun k => j < k)).card = J.card.choose 2 := by
  induction J using Finset.induction_on_min with
  | empty => simp
  | insert i J hi ih =>
    have hn : i ∉ J := fun h => lt_irrefl _ (hi i h)
    rw [sum_insert hn, card_insert_of_notMem hn, Nat.choose_succ_succ' J.card 1, Nat.choose_one_right]
    congr 1
    · rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem hi]
    · rw [← ih]
      exact sum_congr rfl (fun j hj => by simp [filter_insert,not_lt.mpr (hi j hj).le])


def overlap (u : V p) (z : I → ℝ) (i : I) (J : Finset I) (l : ZMod p) : ℝ :=
  if B u z i l = 1 ∧ ∃ j ∈ J, B u z j l = 1 then 1 else 0

def rate (H n : ℕ) : ℝ :=
  (n:ℝ) * (1/10 * (1/10) - 1/((H:ℝ)+1)*(1/10) - 1/((H:ℝ)+1)*(1/10))
   - (n.choose 2 : ℝ) * (1/10 * (1/10) * (1/10))

lemma contribution {u : V p} {z : I → ℝ} {H K : ℕ}
    (hk : 1 ≤ K) (he : 10*K = H+1) (hp : H < p)
    (i : I) (J : Finset I) (hi : i ∉ J)
    (ha : LinearIndepOn (ZMod p) (axis u H) ↑(insert i J)) :
    rate H J.card * p ≤ ∑ l, overlap u z i J l := by
  obtain ⟨v,q,hv,hq,h⟩ := sandwich u z H K hk he
  have him : i ∈ insert i J := mem_insert_self ..
  have hjm : ∀ j ∈ J, j ∈ insert i J := fun j hj => mem_insert_of_mem hj
  have hd : ∀ j ∈ J, i ≠ j := fun j hj he => hi (he.symm ▸ hj)
  have hl (l : ZMod p) := Conjectures.LonelyRunner.ClosedArcTrigonometricSandwich.2
    11 i J (fun j => B u z j l) (fun j => v j l) (fun j => q j l) hi (h l)
  refine le_trans ?_ (sum_le_sum (s := univ) (fun l _ => hl l))
  rw [sum_sub_distrib, sum_comm, sum_comm (s := univ) (t := J)]
  have hpairs : (∑ j ∈ J, ∑ l,
      (v i l * v j l - q i l * v j l - q j l * v i l)) =
      J.card * (1/10 * (1/10) - 1/((H:ℝ)+1)*(1/10) - 1/((H:ℝ)+1)*(1/10)) * (p:ℝ) := by
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun j hj => ?_)
    rw [sum_sub_distrib, sum_sub_distrib,
      pairAvg ha hp him (hjm j hj) (hd j hj) (hv i) (hv j),
      pairAvg ha hp him (hjm j hj) (hd j hj) (hq i) (hv j),
      pairAvg ha hp (hjm j hj) him (hd j hj).symm (hq j) (hv i)]
    ring

  have htrip : (∑ j ∈ J, ∑ l, ∑ k ∈ J.filter (fun k => j < k),
        v i l * v j l * v k l) =
      (J.card.choose 2 : ℝ) * (1/10 * (1/10) * (1/10)) * (p:ℝ) := by
    rw [← countPairs, Nat.cast_sum, sum_mul, sum_mul]
    refine sum_congr rfl (fun j hj => ?_)
    rw [sum_comm,mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun k hkk => ?_)
    obtain ⟨hk', hjk⟩ := mem_filter.mp hkk
    exact tripleAvg ha hp him (hjm j hj) (hjm k hk') (hd j hj) (hd k hk') hjk.ne
      (hv i) (hv j) (hv k)
  rw [hpairs, htrip, rate, sub_mul]


def cover (u : V p) (z : I → ℝ) (A : Finset I) (l : ZMod p) : ℝ :=
  if ∃ i ∈ A, B u z i l = 1 then 1 else 0

def saved (u : V p) (z : I → ℝ) (A : Finset I) : ℝ :=
  (∑ i ∈ A, ∑ l, B u z i l) - ∑ l, cover u z A l

lemma saved_insert {u : V p} {z : I → ℝ} {J A : Finset I}
    {i : I} (hi : i ∉ A) (hj : J ⊆ A) :
    (∑ l, overlap u z i J l) + saved u z A ≤ saved u z (insert i A) := by
  have h (l : ZMod p) :
      overlap u z i J l + cover u z (insert i A) l ≤ B u z i l + cover u z A l := by
    unfold overlap cover
    have he : (∃ j ∈ insert i A, B u z j l = 1) ↔
        B u z i l = 1 ∨ (∃ j ∈ A, B u z j l = 1) := by simp
    have hm : (∃ j ∈ J, B u z j l = 1) → ∃ j ∈ A, B u z j l = 1 := by
      rintro ⟨j,hj',hj''⟩
      exact ⟨j,hj hj',hj''⟩
    simp only [he]
    rcases (show B u z i l = 0 ∨ B u z i l = 1 from badInd_binary _) with h|h
    · simp [h]
    · by_cases hc : ∃ j ∈ J, B u z j l = 1
      · simp [h,hc,hm hc]
      · simp [h,hc]; split <;> norm_num
  have hs := sum_le_sum (s := univ) (fun l _ => h l)
  rw [sum_add_distrib,sum_add_distrib] at hs
  unfold saved
  rw [sum_insert hi]
  linarith only [hs]

def total (H n : ℕ) := ∑ k ∈ range n, rate H k

lemma initial {u : V p} {z : I → ℝ} {H K : ℕ} (hk : 1 ≤ K) (he : 10*K = H+1)
    (hp : H < p) (A : Finset I) (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) :
    total H A.card * p ≤ saved u z A := by
  induction A using Finset.induction_on with
  | empty => simp [total,saved,cover]
  | @insert i J hi ih =>
    have h := ih (ha.mono (by simp))
    have h' := contribution (z := z) hk he hp i J hi ha
    rw [card_insert_of_notMem hi, total, sum_range_succ, add_mul, add_comm]
    exact (add_le_add h' h).trans (saved_insert hi (Subset.refl J))


lemma fullSavings {u : V p} {z : I → ℝ} (hu : ∀ i, u i ≠ 0)
    {H K r : ℕ} (hk : 1 ≤ K) (he : 10*K = H+1) (hp : H < p)
    (A : Finset I) (ha : LinearIndepOn (ZMod p) (axis u H) ↑A) (hc : A.card = r+1) :
    total H (r+1) * p + (11-((r:ℝ)+1)) * (rate H r * p) ≤ saved u z univ := by
  have step (T : Finset I) (ht : Disjoint T A) :
      total H (r+1)*p + (T.card:ℝ)*(rate H r*p) ≤ saved u z (T ∪ A) := by
    induction T using Finset.induction_on with
    | empty => simpa [hc] using initial (z := z) hk he hp A ha
    | @insert i T hi ih =>
      rw [disjoint_insert_left] at ht
      obtain ⟨J,hj,hij,hc',hl⟩ := chooseBefore ha hc.ge i (axis_ne u hu H i)
      have h₀ : i ∉ T ∪ A := by simp [hi, ht.1]
      have h₁ := contribution (z := z) hk he hp i J hij hl
      rw [hc'] at h₁
      have h₂ := saved_insert (z := z) (u := u) h₀ (show J ⊆ T ∪ A from hj.trans subset_union_right)
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, insert_union]
      linarith only [h₁,h₂,ih ht.2]
  have h := step (univ \ A) sdiff_disjoint
  rw [sdiff_union_of_subset (subset_univ A),card_sdiff_of_subset (subset_univ A),hc] at h
  have hn : r+1 ≤ 11 := by simpa [I, hc] using card_le_univ A
  rw [card_univ, show Fintype.card I = 11 from rfl, Nat.cast_sub hn] at h
  push_cast at h
  exact h


def good (u : V p) (z : I → ℝ) : Finset (ZMod p) :=
  univ.filter (fun l => ∀ i, (1:ℝ)/20 < min (Int.fract (X u z i l)) (1 - Int.fract (X u z i l)))

lemma countGood {u : V p} {z : I → ℝ} (hu : ∀ i, u i ≠ 0) :
    saved u z univ ≤ (p:ℝ)/10 + (good u z).card + 11 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hs : (∑ i, ∑ l, B u z i l) ≤ ∑ _ : I, ((p:ℝ)/10 + 1) :=
    sum_le_sum (fun i _ => sum_bad hp (z i) (u i) (hu i))
  rw [sum_const, card_univ, show Fintype.card I = 11 from rfl, nsmul_eq_mul] at hs
  have hcov (l : ZMod p) : cover u z univ l + (if l ∈ good u z then (1:ℝ) else 0) = 1 := by
    have he : l ∈ good u z ↔ ¬ ∃ i ∈ univ, B u z i l = 1 := by
      simp only [good,mem_filter,mem_univ,true_and,lt_min_iff,not_exists]
      apply forall_congr'
      intro i
      unfold B badInd arcBad
      split_ifs with h
      · simp only [not_true_eq_false, iff_false]
        rintro ⟨h₁,h₂⟩
        rcases h with h|h <;> linarith
      · push Not at h
        simp only [zero_ne_one, not_false_eq_true, iff_true]
        constructor <;> linarith
    simp only [he,cover]
    by_cases hm : ∃ i ∈ univ, B u z i l = 1 <;>
      simp only [hm,not_true_eq_false,not_false_eq_true,↓reduceIte,add_zero,zero_add]
  have hcs := sum_congr (show (univ : Finset (ZMod p)) = univ from rfl) (fun l _ => hcov l)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ, ZMod.card, nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at hcs
  unfold saved
  push_cast at hs
  linarith only [hs,hcs]


lemma density {u : V p} {z : I → ℝ} (hu : ∀ i, u i ≠ 0)
    {H K r s : ℕ} (hk : 1 ≤ K) (he : 10*K = H+1) (hp : H < p)
    (hr : 2 ≤ r) (hrs : r+1+s = 12)
    (c : ℝ) (hc : total H (r+1) + (11-((r:ℝ)+1)) * rate H r = c + 1/10)
    (hn : ¬ short u H s) :
    (H+1)^3 ≤ p ∧ c - 11 / (p:ℝ) ≤ ((good u z).card:ℝ) / (p:ℝ) := by
  obtain ⟨A,hc',ha⟩ := anchors hrs hn
  refine ⟨boxBound ha hp (by omega), ?_⟩
  have hs := (fullSavings (z := z) hu hk he hp A ha hc').trans (countGood hu)
  have hpos : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  rw [le_div_iff₀ hpos,sub_mul,div_mul_cancel₀ _ hpos.ne']
  linarith only [hs, congrArg (fun t => t * (p:ℝ)) hc]

omit [Fact p.Prime] [NeZero p] in
lemma positiveGood {n : ℕ} {c : ℝ} (h : n = 0)
    (hp : 40^3 ≤ p) (hc : 1/200 ≤ c)
    (hbound : c - 11/(p:ℝ) ≤ (n:ℝ)/(p:ℝ)) : False := by
  have hp' : (64000:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  rw [h,Nat.cast_zero,zero_div] at hbound
  have he := (div_lt_iff₀ (show (0:ℝ) < p by linarith)).mpr
    (show (11:ℝ) < 1/200 * p by linarith)
  linarith


end RankThree
end

open RankThree

theorem Conjectures.LonelyRunner.ThreeSupportRelationRanks : (by
  classical
  exact ∀ (p : ℕ), p.Prime → ∀ (hp : 400 < p),
    letI : NeZero p := ⟨by omega⟩
    ∀ (u : Fin 11 → ZMod p) (z : Fin 11 → ℝ), (∀ i, u i ≠ 0) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let good : Finset (ZMod p) := Finset.univ.filter (fun l =>
      ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
    let relation : ℕ → (Fin 11 → ℤ) → Prop := fun H h =>
      (∀ j, (h j).natAbs ≤ H) ∧
      (Finset.univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
      (∑ j, (h j : ZMod p) * u j) = 0
    let short : ℕ → ℕ → Prop := fun H s =>
      ∃ h : Fin s → Fin 11 → ℤ,
        LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
        ∀ i, relation H (h i)
    let g : ℝ := (good.card : ℝ) / (p : ℝ)
    (good.card = 0 →
      ∃ h : Fin 9 → Fin 11 → ℤ,
        LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
        ∀ i, relation (if i.val < 8 then 39 else 49) (h i)) ∧
    (¬ short 39 8 → 40 ^ 3 ≤ p ∧ 1 / 100 - 11 / (p : ℝ) ≤ g) ∧
    (¬ short 49 9 → 50 ^ 3 ≤ p ∧ 1 / 200 - 11 / (p : ℝ) ≤ g)) := by
  classical
  intro p hp hp'
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨by omega⟩
  intro u z hu
  have h₁ := density (z := z) (H := 39) (K := 4) (r := 3) (s := 8) hu
    (by decide) (by decide) (by omega) (by decide) (by decide) (1/100)
    (by norm_num [total, rate, sum_range_succ, Nat.choose])
  have h₂ := density (z := z) (H := 49) (K := 5) (r := 2) (s := 9) hu
    (by decide) (by decide) (by omega) (by decide) (by decide) (1/200)
    (by norm_num [total, rate, sum_range_succ, Nat.choose])
  refine ⟨?_,h₁,h₂⟩
  intro hz
  change (good u z).card = 0 at hz
  apply mixed u
  · by_contra h
    exact positiveGood hz (h₁ h).1 (by norm_num : (1:ℝ)/200 ≤ 1/100) (h₁ h).2
  · by_contra h
    exact positiveGood hz (le_trans (by decide : 40^3 ≤ (49+1:ℕ)^3) (h₂ h).1) le_rfl (h₂ h).2

open Finset
open scoped BigOperators ComplexConjugate

namespace Conjectures.LonelyRunner

/-! ## The relation graph and its short relations -/

def supportEdge {p : ℕ} (u : Fin 11 → ZMod p) (i j : Fin 11) : Prop :=
  i ≠ j ∧ ∃ (a b : ℤ), a ≠ 0 ∧ b ≠ 0 ∧ a.natAbs ≤ 378 ∧
    b.natAbs ≤ 378 ∧ (a : ZMod p) * u i + (b : ZMod p) * u j = 0

theorem supportEdge_symm {p : ℕ} (u : Fin 11 → ZMod p) :
    ∀ ⦃i j⦄, supportEdge u i j → supportEdge u j i := by
  rintro i j ⟨hne, a, b, ha, hb, hA, hB, he⟩
  exact ⟨hne.symm, b, a, hb, ha, hB, hA, by rwa [add_comm]⟩

theorem small_cast {p : ℕ} {a : ℤ} (ha : a.natAbs < p)
    (hz : (a : ZMod p) = 0) : a = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz
  have hd' : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  by_contra hn
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd')) ha

theorem frequency_box {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    (u : Fin 11 → ZMod p) (hu : ∀ i, u i ≠ 0) {i j : Fin 11}
    (hij : i ≠ j) (hc : ¬ supportEdge u i j) : 379 ^ 2 ≤ p := by
  let f : Fin 379 × Fin 379 → ZMod p := fun x =>
    (x.1.val : ZMod p) * u i + (x.2.val : ZMod p) * u j
  have hf : Function.Injective f := by
    intro x y he
    let a : ℤ := (x.1.val : ℤ) - y.1.val
    let b : ℤ := (x.2.val : ℤ) - y.2.val
    have ha : a.natAbs ≤ 378 := by
      have := x.1.isLt
      have := y.1.isLt
      omega
    have hb : b.natAbs ≤ 378 := by
      have := x.2.isLt
      have := y.2.isLt
      omega
    have hab : (a : ZMod p) * u i + (b : ZMod p) * u j = 0 := by
      simp only [a, b, Int.cast_sub, Int.cast_natCast, sub_mul]
      have h := sub_eq_zero.mpr he
      change (_ * u i + _ * u j) - (_ * u i + _ * u j) = 0 at h
      simpa only [sub_eq_add_neg, neg_add_rev, add_assoc, add_left_comm, add_comm] using h
    have haz : a = 0 := by
      by_contra hn
      by_cases hbz : b = 0
      · apply hn
        apply small_cast (p := p) (ha.trans_lt (by omega))
        exact (mul_eq_zero.mp (by simpa [hbz] using hab)).resolve_right (hu i)
      · exact hc ⟨hij, a, b, hn, hbz, ha, hb, hab⟩
    have hbz : b = 0 := by
      apply small_cast (p := p) (hb.trans_lt (by omega))
      exact (mul_eq_zero.mp (by simpa [haz] using hab)).resolve_right (hu j)
    apply Prod.ext <;> apply Fin.ext
    · omega
    · omega
  simpa [pow_two, ZMod.card p] using Fintype.card_le_of_injective f hf

theorem support_reach_symm {p : ℕ} {u : Fin 11 → ZMod p} {i j : Fin 11}
    (h : Relation.ReflTransGen (supportEdge u) i j) :
    Relation.ReflTransGen (supportEdge u) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (supportEdge_symm u he)).trans ih

theorem three_components {p : ℕ} (u : Fin 11 → ZMod p)
    (h : ¬ ∃ i j : Fin 11, ∀ k : Fin 11,
      Relation.ReflTransGen (supportEdge u) i k ∨
        Relation.ReflTransGen (supportEdge u) j k) :
    ∃ a b c : Fin 11,
      ¬ Relation.ReflTransGen (supportEdge u) a b ∧
      ¬ Relation.ReflTransGen (supportEdge u) a c ∧
      ¬ Relation.ReflTransGen (supportEdge u) b c := by
  classical
  let a : Fin 11 := 0
  have hnot (j : Fin 11) : ∃ k,
      ¬ Relation.ReflTransGen (supportEdge u) a k ∧
      ¬ Relation.ReflTransGen (supportEdge u) j k := by
    by_contra hn
    apply h
    refine ⟨a, j, fun k => ?_⟩
    by_cases hk : Relation.ReflTransGen (supportEdge u) a k
    · exact Or.inl hk
    · exact Or.inr (by by_contra hj; exact hn ⟨k, hk, hj⟩)
  obtain ⟨b, hab, _⟩ := hnot a
  obtain ⟨c, hac, hbc⟩ := hnot b
  exact ⟨a, b, c, hab, hac, hbc⟩

theorem cross_anchors {p : ℕ} {u : Fin 11 → ZMod p} {a b c : Fin 11}
    (hab : ¬ Relation.ReflTransGen (supportEdge u) a b)
    (hac : ¬ Relation.ReflTransGen (supportEdge u) a c)
    (hbc : ¬ Relation.ReflTransGen (supportEdge u) b c) (i : Fin 11) :
    ∃ j ∈ ({a, b, c} : Finset (Fin 11)), ∃ k ∈ ({a, b, c} : Finset (Fin 11)),
      ¬ Relation.ReflTransGen (supportEdge u) i j ∧
      ¬ Relation.ReflTransGen (supportEdge u) i k ∧
      ¬ Relation.ReflTransGen (supportEdge u) j k := by
  classical
  by_cases hia : Relation.ReflTransGen (supportEdge u) i a
  · exact ⟨b, by simp, c, by simp, fun hib => hab ((support_reach_symm hia).trans hib),
      fun hic => hac ((support_reach_symm hia).trans hic), hbc⟩
  · by_cases hib : Relation.ReflTransGen (supportEdge u) i b
    · exact ⟨a, by simp, c, by simp, hia,
        fun hic => hbc ((support_reach_symm hib).trans hic), hac⟩
    · exact ⟨a, by simp, b, by simp, hia, hib, hab⟩

theorem cross_cancel {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j : Fin 11}
    (hij : i ≠ j) (hcross : ¬ supportEdge u i j) {a b : ℤ}
    (ha : a.natAbs ≤ 378) (hb : b.natAbs ≤ 378)
    (h : (a : ZMod p) * u i + (b : ZMod p) * u j = 0) :
    a = 0 ∧ b = 0 := by
  by_cases haz : a = 0
  · refine ⟨haz, small_cast (p := p) (hb.trans_lt (by omega)) ?_⟩
    exact (mul_eq_zero.mp (by simpa [haz] using h)).resolve_right (hu j)
  · by_cases hbz : b = 0
    · have ha0 : (a : ZMod p) = 0 :=
        (mul_eq_zero.mp (by simpa [hbz] using h)).resolve_right (hu i)
      exact False.elim (haz (small_cast (p := p) (ha.trans_lt (by omega)) ha0))
    · exact False.elim (hcross ⟨hij, a, b, haz, hbz, ha, hb, h⟩)

theorem cross_reach_cancel {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j : Fin 11}
    (hij : ¬ Relation.ReflTransGen (supportEdge u) i j) {a b : ℤ}
    (ha : a.natAbs ≤ 378) (hb : b.natAbs ≤ 378)
    (h : (a : ZMod p) * u i + (b : ZMod p) * u j = 0) :
    a = 0 ∧ b = 0 := by
  refine cross_cancel hp hu (i := i) (j := j) (fun he => hij (he ▸ Relation.ReflTransGen.refl))
    (fun he => hij (Relation.ReflTransGen.single he)) ha hb h

/-! ## The discrete Fourier averages across components -/

abbrev Frequency := {k : ℤ // k ∈ Finset.Icc (-189 : ℤ) 189}

theorem freq_abs (a : Frequency) : a.val.natAbs ≤ 189 := by
  have ha := Finset.mem_Icc.mp a.property
  omega

theorem freq_sub_abs (a b : Frequency) : (a.val - b.val).natAbs ≤ 378 := by
  have ha := Finset.mem_Icc.mp a.property
  have hb := Finset.mem_Icc.mp b.property
  omega

abbrev Resonance {p : ℕ} (v w y : ZMod p) :=
  {k : Frequency × Frequency × Frequency //
    (k.1.val : ZMod p) * v + (k.2.1.val : ZMod p) * w +
      (k.2.2.val : ZMod p) * y = 0}

theorem resonance_projections {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j k : Fin 11}
    (hij : ¬ Relation.ReflTransGen (supportEdge u) i j)
    (hik : ¬ Relation.ReflTransGen (supportEdge u) i k)
    (hjk : ¬ Relation.ReflTransGen (supportEdge u) j k) :
    Function.Injective (fun a : Resonance (u i) (u j) (u k) => a.val.1) ∧
    Function.Injective (fun a : Resonance (u i) (u j) (u k) => a.val.2.1) ∧
    Function.Injective (fun a : Resonance (u i) (u j) (u k) => a.val.2.2) := by
  have step (a b : Resonance (u i) (u j) (u k)) :
      ((a.val.1.val - b.val.1.val : ℤ) : ZMod p) * u i +
      ((a.val.2.1.val - b.val.2.1.val : ℤ) : ZMod p) * u j +
      ((a.val.2.2.val - b.val.2.2.val : ℤ) : ZMod p) * u k = 0 := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, sub_mul, sub_mul, sub_mul]
    linear_combination a.property - b.property
  constructor
  · intro a b he
    have hs := step a b
    change a.val.1 = b.val.1 at he
    rw [he, sub_self, Int.cast_zero, zero_mul, zero_add] at hs
    obtain ⟨hx, hy⟩ := cross_reach_cancel hp hu hjk
      (freq_sub_abs a.val.2.1 b.val.2.1) (freq_sub_abs a.val.2.2 b.val.2.2) hs
    exact Subtype.ext (Prod.ext he (Prod.ext (Subtype.ext (sub_eq_zero.mp hx))
      (Subtype.ext (sub_eq_zero.mp hy))))
  constructor
  · intro a b he
    have hs := step a b
    change a.val.2.1 = b.val.2.1 at he
    rw [he, sub_self, Int.cast_zero, zero_mul, add_zero] at hs
    obtain ⟨hx, hy⟩ := cross_reach_cancel hp hu hik
      (freq_sub_abs a.val.1 b.val.1) (freq_sub_abs a.val.2.2 b.val.2.2) hs
    exact Subtype.ext (Prod.ext (Subtype.ext (sub_eq_zero.mp hx))
      (Prod.ext he (Subtype.ext (sub_eq_zero.mp hy))))
  · intro a b he
    have hs := step a b
    change a.val.2.2 = b.val.2.2 at he
    rw [he, sub_self, Int.cast_zero, zero_mul, add_zero] at hs
    obtain ⟨hx, hy⟩ := cross_reach_cancel hp hu hij
      (freq_sub_abs a.val.1 b.val.1) (freq_sub_abs a.val.2.1 b.val.2.1) hs
    exact Subtype.ext (Prod.ext (Subtype.ext (sub_eq_zero.mp hx))
      (Prod.ext (Subtype.ext (sub_eq_zero.mp hy)) he))

noncomputable section

def mode {p : ℕ} [NeZero p] (v l : ZMod p) (a : Frequency) : ℂ :=
  ZMod.stdAddChar ((a.val : ZMod p) * v * l)

def series {p : ℕ} [NeZero p] (v : ZMod p) (c : Frequency → ℂ) (l : ZMod p) : ℂ :=
  ∑ a, c a * mode v l a

def meanC {p : ℕ} [NeZero p] (f : ZMod p → ℂ) : ℂ :=
  (∑ l, f l) / (p : ℂ)

theorem char_sum {p : ℕ} [NeZero p] (t : ZMod p) :
    ∑ l : ZMod p, ZMod.stdAddChar (t * l) = if t = 0 then (p : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h, ZMod.card p]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

theorem mean_chars {p : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (t : A → ZMod p) (c : A → ℂ) :
    meanC (fun l => ∑ a, c a * ZMod.stdAddChar (t a * l)) =
      ∑ a, if t a = 0 then c a else 0 := by
  classical
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold meanC
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, char_sum]
  split_ifs <;> simp [hp]

theorem pair_mean {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j : Fin 11}
    (hij : ¬ Relation.ReflTransGen (supportEdge u) i j) (c d : Frequency → ℂ) :
    let z : Frequency := ⟨0, by decide⟩
    meanC (fun l => series (u i) c l * series (u j) d l) = c z * d z := by
  classical
  let z : Frequency := ⟨0, by decide⟩
  change _ = c z * d z
  let t (a : Frequency × Frequency) : ZMod p := (a.1.val : ZMod p) * u i +
    (a.2.val : ZMod p) * u j
  let e (a : Frequency × Frequency) : ℂ := c a.1 * d a.2
  have heq (l : ZMod p) : series (u i) c l * series (u j) d l =
      ∑ a : Frequency × Frequency, e a * ZMod.stdAddChar (t a * l) := by
    rw [series, series, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [e, t, mode, add_mul, AddChar.map_add_eq_mul]
    ac_rfl
  simp only [heq, mean_chars]
  have hz : t (z, z) = 0 := by simp [t, z]
  rw [Finset.sum_eq_single (z, z)]
  · simp [hz, e]
  · intro a _ ha
    apply ite_eq_right
    intro ht
    obtain ⟨h₁, h₂⟩ := cross_reach_cancel hp hu hij
      ((freq_abs a.1).trans (by decide)) ((freq_abs a.2).trans (by decide)) ht
    exact ha (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
  · simp

theorem triple_mean {p : ℕ} [NeZero p] (v w y : ZMod p)
    (c d e : Frequency → ℂ) :
    meanC (fun l => series v c l * series w d l * series y e l) =
      ∑ a : Resonance v w y, c a.val.1 * d a.val.2.1 * e a.val.2.2 := by
  classical
  let t (a : Frequency × Frequency × Frequency) : ZMod p :=
    (a.1.val : ZMod p) * v + (a.2.1.val : ZMod p) * w + (a.2.2.val : ZMod p) * y
  let f (a : Frequency × Frequency × Frequency) : ℂ := c a.1 * d a.2.1 * e a.2.2
  have heq (l : ZMod p) : series v c l * series w d l * series y e l =
      ∑ a : Frequency × Frequency × Frequency, f a * ZMod.stdAddChar (t a * l) := by
    rw [mul_assoc, series, series, series, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [f, t, mode, add_mul, AddChar.map_add_eq_mul]
    ac_rfl
  simp only [heq, mean_chars]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (fun a => t a = 0))
    (p := fun a => t a = 0) (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f

theorem sum_comp_le {A B : Type*} [Fintype A] [Fintype B]
    (g : A → B) (hg : Function.Injective g) (f : B → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ a, f (g a)) ≤ ∑ b, f b := by
  classical
  rw [← Finset.sum_image (hg.injOn)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hf b

theorem cube_amgm {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ (x^3 + y^3 + z^3) / 3 := by
  have h : 0 ≤ (x + y + z) * ((x-y)^2 + (x-z)^2 + (y-z)^2) := by positivity
  nlinarith only [h]

theorem triple_bound {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j k : Fin 11}
    (hij : ¬ Relation.ReflTransGen (supportEdge u) i j)
    (hik : ¬ Relation.ReflTransGen (supportEdge u) i k)
    (hjk : ¬ Relation.ReflTransGen (supportEdge u) j k)
    (c d e : Frequency → ℂ) (T : ℝ)
    (hc : (∑ a, ‖c a‖ ^ 3) ≤ T) (hd : (∑ a, ‖d a‖ ^ 3) ≤ T)
    (he : (∑ a, ‖e a‖ ^ 3) ≤ T) :
    (meanC (fun l => series (u i) c l * series (u j) d l * series (u k) e l)).re ≤ T := by
  classical
  rw [triple_mean]
  let R := Resonance (u i) (u j) (u k)
  obtain ⟨hi, hj, hk⟩ := resonance_projections hp hu hij hik hjk
  have h₁ := (sum_comp_le (fun a : R => a.val.1) hi (fun a => ‖c a‖ ^ 3)
    (fun a => by positivity)).trans hc
  have h₂ := (sum_comp_le (fun a : R => a.val.2.1) hj (fun a => ‖d a‖ ^ 3)
    (fun a => by positivity)).trans hd
  have h₃ := (sum_comp_le (fun a : R => a.val.2.2) hk (fun a => ‖e a‖ ^ 3)
    (fun a => by positivity)).trans he
  rw [Complex.re_sum]
  calc
    _ ≤ ∑ a : R, (‖c a.val.1‖ ^ 3 + ‖d a.val.2.1‖ ^ 3 + ‖e a.val.2.2‖ ^ 3) / 3 := by
      apply Finset.sum_le_sum
      intro a _
      apply (Complex.re_le_norm _).trans
      rw [norm_mul, norm_mul]
      exact cube_amgm (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ T := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith only [h₁, h₂, h₃]

end

/-! ## Independence from shortest paths to the two roots -/

def boundedWalk {α : Type*} (r : α → α → Prop) (S : Finset α) :
    ℕ → α → Prop
  | 0, v => v ∈ S
  | n + 1, v => ∃ w, boundedWalk r S n w ∧ r w v

theorem walk_of_reachable {α : Type*} {r : α → α → Prop} {S : Finset α}
    {s v : α} (hs : s ∈ S) (h : Relation.ReflTransGen r s v) :
    ∃ n, boundedWalk r S n v := by
  induction h with
  | refl => exact ⟨0, hs⟩
  | tail _ he ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hn, he⟩

theorem support_cover {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    (u : Fin 11 → ZMod p)
    (htwo : ∃ i j : Fin 11, ∀ k : Fin 11,
      Relation.ReflTransGen (supportEdge u) i k ∨
      Relation.ReflTransGen (supportEdge u) j k) :
    ∃ h : Fin 9 → Fin 11 → ℤ,
      LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
      ∀ i, (∀ j, (h i j).natAbs ≤ 378) ∧
        (Finset.univ.filter (fun j => h i j ≠ 0)).card = 2 ∧
        (∑ j, (h i j : ZMod p) * u j) = 0 := by
  classical
  obtain ⟨s, t, hst⟩ := htwo
  let S : Finset (Fin 11) := {s, t}
  have hS : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  let T : Finset (Fin 11) := Finset.univ \ S
  have hT : 9 ≤ T.card := by
    rw [show T = Finset.univ \ S from rfl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hex (v : Fin 11) : ∃ n, boundedWalk (supportEdge u) S n v := by
    rcases hst v with hv | hv
    · exact walk_of_reachable (by simp [S]) hv
    · exact walk_of_reachable (by simp [S]) hv
  let d (v : Fin 11) : ℕ := Nat.find (hex v)
  have hparent (v : T) : ∃ w, d w < d v ∧ supportEdge u v w := by
    have hv := Nat.find_spec (hex v.val)
    cases h : d v.val with
    | zero =>
      have hz : boundedWalk (supportEdge u) S 0 v.val := h ▸ hv
      exact False.elim ((Finset.mem_sdiff.mp v.property).2 hz)
    | succ n =>
      have hn : boundedWalk (supportEdge u) S (n+1) v.val := h ▸ hv
      obtain ⟨w, hw, he⟩ := hn
      refine ⟨w, ?_, supportEdge_symm u he⟩
      exact Nat.lt_succ_of_le (Nat.find_min' (hex w) hw)
  choose parent hlt he using hparent
  have hne (v : T) : v.val ≠ parent v := (he v).1
  choose a b ha hb hA hB hab using fun v : T => (he v).2
  let row (v : T) (j : Fin 11) : ℤ :=
    if j = v.val then a v else if j = parent v then b v else 0
  have hrow (v : T) : (∀ j, (row v j).natAbs ≤ 378) ∧
      (Finset.univ.filter (fun j => row v j ≠ 0)).card = 2 ∧
      (∑ j, (row v j : ZMod p) * u j) = 0 := by
    refine ⟨fun j => ?_, ?_, ?_⟩
    · by_cases hj : j = v.val
      · simp [row, hj, hA]
      · by_cases hk : j = parent v
        · simpa only [row, ite_eq_right hj, ite_eq_left hk] using hB v
        · simp [row, hj, hk]
    · have hh : Finset.univ.filter (fun j => row v j ≠ 0) =
          {v.val, parent v} := by
        ext j
        by_cases hj : j = v.val
        · simp [row, hj, ha]
        · by_cases hk : j = parent v
          · simp [row, hk, (hne v).symm, hb]
          · simp [row, hj, hk]
      rw [hh, Finset.card_insert_of_notMem (by simpa using hne v)]
      simp
    · have hr (j : Fin 11) : (row v j : ZMod p) * u j =
          (if j = v.val then (a v : ZMod p) * u v.val else 0) +
          (if j = parent v then (b v : ZMod p) * u (parent v) else 0) := by
        by_cases hj : j = v.val
        · subst j
          simp [row, hne]
        · by_cases hk : j = parent v
          · subst j
            simp [row, (hne v).symm]
          · simp [row, hj, hk]
      simp only [hr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hab v
  have hli : LinearIndependent (ZMod p) (fun v : T => fun j => (row v j : ZMod p)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v
    by_contra hv
    let W := Finset.univ.filter (fun w : T => c w ≠ 0)
    have hw : W.Nonempty := ⟨v, by simp [W, hv]⟩
    obtain ⟨w, hwW, hmax⟩ := Finset.exists_max_image W (fun w => d w.val) hw
    have hwc : c w ≠ 0 := (Finset.mem_filter.mp hwW).2
    have hcoord := congrFun hc w.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single w] at hcoord
    · apply hwc
      apply (mul_eq_zero.mp hcoord).resolve_right
      simp only [row, ite_eq_left rfl]
      exact fun hz => ha w (small_cast ((hA w).trans_lt (by omega)) hz)
    · intro k _ hkw
      by_cases hk : c k = 0
      · simp [hk]
      · have hkw' : w.val ≠ k.val := fun h => hkw (Subtype.ext h.symm)
        have hwp : w.val ≠ parent k := by
          intro hh
          have hm := hmax k (by simp [W, hk])
          have hlt' := hlt k
          rw [← hh] at hlt'
          omega
        simp [row, hkw', hwp]
    · simp
  let e : Fin 9 ↪ T := (Fin.castLEEmb (by simpa using hT)).trans
    (Fintype.equivFin T).symm.toEmbedding
  exact ⟨fun i => row (e i), hli.comp e e.injective, fun i => hrow (e i)⟩


end Conjectures.LonelyRunner
