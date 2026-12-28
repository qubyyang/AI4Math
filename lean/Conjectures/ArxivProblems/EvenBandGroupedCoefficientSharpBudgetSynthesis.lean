import Mathlib

theorem Conjectures.ArxivProblems.EvenBandGroupedCoefficientSharpBudgetSynthesis : (∀ B : ℕ, ∀ E L D : Finset ℕ, ∀ m g : ℕ → ℕ, (∀ ℓ ∈ L, 0 < m ℓ) → (∀ ℓ ∈ L, g ℓ ∈ D) → (∑ d ∈ D, ∑ ℓ ∈ L.filter (fun ℓ => g ℓ = d), (1 : ℚ) / (Nat.lcm 5 (m ℓ) : ℚ)) ≤ 202 / 10000 → 10000 * (L.card + 1) ≤ 277 * B → 48 * B < 1000 * E.card → (∑ ℓ ∈ L, (1 : ℚ) / (Nat.lcm 5 (m ℓ) : ℚ)) = (∑ d ∈ D, ∑ ℓ ∈ L.filter (fun ℓ => g ℓ = d), (1 : ℚ) / (Nat.lcm 5 (m ℓ) : ℚ)) ∧ (∑ ℓ ∈ L, (B / Nat.lcm 5 (m ℓ) + 1)) < E.card ∧ (∑ ℓ ∈ L, (B / Nat.lcm 5 (m ℓ) + 1)) + 1 < E.card) := by
  intro B E L D m g _hm hg hcoeff hL hE
  have h_eq :
      (∑ ℓ ∈ L, (1 : ℚ) / (Nat.lcm 5 (m ℓ) : ℚ)) =
        ∑ d ∈ D, ∑ ℓ ∈ L.filter (fun ℓ => g ℓ = d), (1 : ℚ) / (Nat.lcm 5 (m ℓ) : ℚ) :=
    (Finset.sum_fiberwise_of_maps_to hg _).symm
  have hsum_le : (∑ ℓ ∈ L, (1 : ℚ) / (Nat.lcm 5 (m ℓ) : ℚ)) ≤ 202 / 10000 :=
    h_eq.symm ▸ hcoeff
  have hL_q : (10000 : ℚ) * ((L.card : ℚ) + 1) ≤ 277 * (B : ℚ) := by
    exact_mod_cast hL
  have hE_q : (48 : ℚ) * (B : ℚ) < 1000 * (E.card : ℚ) := by
    exact_mod_cast hE
  have hB_nn : (0 : ℚ) ≤ (B : ℚ) := Nat.cast_nonneg B
  have hdiv :
      (∑ ℓ ∈ L, ((B / Nat.lcm 5 (m ℓ) : ℕ) : ℚ)) ≤
        (B : ℚ) * (∑ ℓ ∈ L, (1 : ℚ) / (Nat.lcm 5 (m ℓ) : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    calc
      ((B / Nat.lcm 5 (m ℓ) : ℕ) : ℚ)
          ≤ (B : ℚ) / (Nat.lcm 5 (m ℓ) : ℚ) := Nat.cast_div_le
      _ = (B : ℚ) * ((1 : ℚ) / (Nat.lcm 5 (m ℓ) : ℚ)) := by ring
  have h3_q : ((∑ ℓ ∈ L, (B / Nat.lcm 5 (m ℓ) + 1) + 1 : ℕ) : ℚ) < (E.card : ℚ) := by
    push_cast [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hsum_le hB_nn]
  have h3 : (∑ ℓ ∈ L, (B / Nat.lcm 5 (m ℓ) + 1)) + 1 < E.card := by
    exact_mod_cast h3_q
  exact ⟨h_eq, Nat.lt_of_succ_lt h3, h3⟩
