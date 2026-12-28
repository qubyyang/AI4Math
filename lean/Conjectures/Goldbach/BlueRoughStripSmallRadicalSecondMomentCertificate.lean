import Mathlib

theorem Conjectures.Goldbach.BlueRoughStripSmallRadicalSecondMomentCertificate : (∀ (N p s j : ℕ), Nat.Prime p → N < 3 * p → 3 * p < 2 * N → 1 < N - p → N < (N - p).minFac ^ 5 → Nat.Prime s → 2 ^ j ≤ s → s ≤ 2 ^ (j + 1) - 1 → N < s ^ 6 → s ^ 5 ≤ N → Nat.Prime p ∧ p < N ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5 ∧ p ∈ ((Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)) ∧ ((Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)).Nonempty ∧ 1 ≤ ((Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)).card ∧ Nat.Prime s ∧ 2 ^ j ≤ s ∧ s ≤ 2 ^ (j + 1) - 1 ∧ s ^ 5 ≤ N ∧ N < s ^ 6 ∧ s ∈ ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)) ∧ ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)).Nonempty ∧ 1 ≤ ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)).card ∧ s < (N - p).minFac ∧ (N - p).minFac ≠ s ∧ p ∉ ((Finset.range N).filter (fun r => r.Prime ∧ N < 3 * r ∧ 3 * r < 2 * N ∧ 1 < N - r ∧ (N - r).minFac = s ∧ Squarefree (N - r))) ∧ |(ArithmeticFunction.moebius (N - p) : ℝ)| ≤ 1 ∧ (0 : ℝ) ≤ (∑ r ∈ ((Finset.range N).filter (fun r => r.Prime ∧ N < 3 * r ∧ 3 * r < 2 * N ∧ 1 < N - r ∧ (N - r).minFac = s ∧ Squarefree (N - r))), (ArithmeticFunction.moebius (N - r) : ℝ)) ^ 2 ∧ (0 : ℝ) ≤ ((((Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)).card : ℝ) ^ 2 / (36 * ((Nat.log 2 N : ℝ) + 1) ^ 2 * (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)).card : ℝ))) ∧ 0 < (36 * ((Nat.log 2 N : ℝ) + 1) ^ 2 * (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)).card : ℝ))) := by
  intro N p s j hp hN3p h3p2N h1Np hNmin hs hs_lo hs_hi hNs6 hs5N
  have hpN : p < N := by omega
  have hp_mem : p ∈ (Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hp, hN3p, h3p2N, h1Np, hNmin⟩
  have hC_ne : ((Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)).Nonempty :=
    ⟨p, hp_mem⟩
  have hC_card : 1 ≤ ((Finset.range N).filter (fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)).card :=
    hC_ne.card_pos
  have hs_mem : s ∈ (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_lo, hs_hi⟩, hs, hNs6, hs5N⟩
  have hS_ne : ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)).Nonempty :=
    ⟨s, hs_mem⟩
  have hS_card : 1 ≤ ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)).card :=
    hS_ne.card_pos
  have hS_pos : (0 : ℝ) < (((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun s => s.Prime ∧ N < s ^ 6 ∧ s ^ 5 ≤ N)).card : ℝ) := by
    exact_mod_cast hS_card
  have hs_lt_min : s < (N - p).minFac := by
    by_contra h
    push_neg at h
    have hpow : (N - p).minFac ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left h 5
    omega
  have hmin_ne_s : (N - p).minFac ≠ s := ne_of_gt hs_lt_min
  have hp_not_mem : p ∉ (Finset.range N).filter (fun r => r.Prime ∧ N < 3 * r ∧ 3 * r < 2 * N ∧ 1 < N - r ∧ (N - r).minFac = s ∧ Squarefree (N - r)) := by
    intro h
    exact hmin_ne_s (Finset.mem_filter.mp h).2.2.2.2.2.1
  refine ⟨hp, hpN, hN3p, h3p2N, h1Np, hNmin, hp_mem, hC_ne, hC_card, hs, hs_lo, hs_hi, hs5N, hNs6, hs_mem, hS_ne, hS_card, hs_lt_min, hmin_ne_s, hp_not_mem, ?_, sq_nonneg _, by positivity, by positivity⟩
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := N - p)
