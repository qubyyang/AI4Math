import Mathlib

theorem Conjectures.Goldbach.ExploreHuxleySubdivisionLargeValuesTelescoping : (letI := Classical.propDecidable;
∀ (T T₀ R₀ : ℝ) (S : Finset ℝ),
  0 < T → 0 < T₀ → 0 ≤ R₀ →
  (∀ t ∈ S, 0 ≤ t ∧ t ≤ T) →
  (∀ j ∈ Finset.Icc 0 (Nat.floor (T / T₀)),
    ((S.filter (fun t : ℝ => (j : ℝ) * T₀ ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * T₀)).card : ℝ) ≤ R₀) →
  (S.card : ℝ) ≤ (T / T₀ + 1) * R₀) := by
  intro T T₀ R₀ S hT hT₀ hR₀ hS hloc
  let J : Finset ℕ := Finset.Icc 0 (Nat.floor (T / T₀))
  let B : ℕ → Finset ℝ := fun j =>
    @Finset.filter ℝ (fun t : ℝ => (j : ℝ) * T₀ ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * T₀)
      (fun _ => Classical.propDecidable _) S
  have hsub : S ⊆ J.biUnion B := by
    intro t ht
    obtain ⟨ht0, htT⟩ := hS t ht
    let j : ℕ := Nat.floor (t / T₀)
    have hdiv_nn : 0 ≤ t / T₀ := div_nonneg ht0 hT₀.le
    have hdiv_le : t / T₀ ≤ T / T₀ := div_le_div_of_nonneg_right htT hT₀.le
    have hjJ : j ∈ J := Finset.mem_Icc.mpr ⟨Nat.zero_le j, Nat.floor_mono hdiv_le⟩
    have hlo : (j : ℝ) * T₀ ≤ t := by
      have h1 : (j : ℝ) ≤ t / T₀ := Nat.floor_le hdiv_nn
      exact (le_div_iff₀ hT₀).mp h1
    have hhi : t ≤ ((j + 1 : ℕ) : ℝ) * T₀ := by
      have h1 : t / T₀ < (j : ℝ) + 1 := Nat.lt_floor_add_one (t / T₀)
      have h2 : t / T₀ ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; exact h1.le
      exact (div_le_iff₀ hT₀).mp h2
    exact Finset.mem_biUnion.mpr ⟨j, hjJ,
      (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨ht, hlo, hhi⟩⟩
  have hcard_nat : S.card ≤ ∑ j ∈ J, (B j).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard : (S.card : ℝ) ≤ ∑ j ∈ J, ((B j).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hcard_nat
  have hsum : (∑ j ∈ J, ((B j).card : ℝ)) ≤ (J.card : ℝ) * R₀ := by
    calc
      (∑ j ∈ J, ((B j).card : ℝ)) ≤ ∑ _j ∈ J, R₀ :=
        Finset.sum_le_sum fun j hj => hloc j hj
      _ = (J.card : ℝ) * R₀ := by simp
  have hJcard : (J.card : ℝ) ≤ T / T₀ + 1 := by
    have hJ : J.card = Nat.floor (T / T₀) + 1 := by simp [J]
    rw [hJ, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg hT.le hT₀.le)]
  exact (hcard.trans hsum).trans (mul_le_mul_of_nonneg_right hJcard hR₀)
