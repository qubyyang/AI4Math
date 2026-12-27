import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelEntropyRateMarkovApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ [Fintype α] [Fintype β] {π : α → ℝ} {P : α → β → ℝ}, (∀ i, 0 ≤ π i) → (∀ i j, 0 ≤ P i j) → (∀ i, (∑ j, P i j) = 1) → 0 ≤ ∑ i, π i * ∑ j, Real.negMulLog (P i j) ∧ ∀ i, 0 ≤ ∑ j, Real.negMulLog (P i j)) ∧ (∀ [Fintype β] [Nonempty β] {p : β → ℝ}, (∀ j, 0 < p j) → (∑ j, p j) = 1 → (∑ j, Real.negMulLog (p j)) ≤ Real.log (Fintype.card β : ℝ)) ∧ (∀ [Fintype α] [Fintype β] [Nonempty β] {π : α → ℝ} {P : α → β → ℝ}, (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 → (∀ i j, 0 < P i j) → (∀ i, (∑ j, P i j) = 1) → (∑ i, π i * ∑ j, Real.negMulLog (P i j)) ≤ Real.log (Fintype.card β : ℝ)) ∧ (∀ [Fintype α] [Fintype β] {π : α → ℝ} {P : α → β → ℝ}, (∀ i j, P i j = 0 ∨ P i j = 1) → (∑ i, π i * ∑ j, Real.negMulLog (P i j)) = 0) ∧ (∀ [Fintype α] {π : α → ℝ} {P : α → α → ℝ}, (∑ i, π i) = 1 → (∀ i j, P i j = π j) → (∑ i, π i * ∑ j, Real.negMulLog (P i j)) = ∑ j, Real.negMulLog (π j)) ∧ (∀ [Fintype α] [Fintype β] {π : α → ℝ} {P : α → β → ℝ}, (∀ i, 0 < π i) → (∀ i j, 0 < P i j) → (∀ i, (∑ j, P i j) = 1) → (∑ i, ∑ j, Real.negMulLog (π i * P i j)) = (∑ i, Real.negMulLog (π i)) + ∑ i, π i * ∑ j, Real.negMulLog (P i j)))) := by
  classical
  intro R _ _ α β _ _
  have entropy_bound [Fintype β] [Nonempty β] (p : β → ℝ)
      (hp : ∀ j, 0 < p j) (hsum : (∑ j, p j) = 1) :
      (∑ j, Real.negMulLog (p j)) ≤ Real.log (Fintype.card β : ℝ) := by
    let n : ℝ := Fintype.card β
    let q : ℝ := 1 / n
    change (∑ j, Real.negMulLog (p j)) ≤ Real.log n
    have hn : 0 < n := by
      change (0 : ℝ) < (Fintype.card β : ℝ)
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card β)
    have hq : 0 < q := div_pos one_pos hn
    have hlog : Real.log q = -Real.log n := by
      change Real.log (1 / n) = -Real.log n
      rw [Real.log_div one_ne_zero hn.ne', Real.log_one, zero_sub]
    have hqsum : (∑ _j : β, q) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * (1 / n) = 1
      rw [one_div, mul_inv_cancel₀ hn.ne']
    have hpoint (j : β) :
        Real.negMulLog (p j) ≤ p j * Real.log n + (q - p j) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hq (hp j))
      rw [Real.log_div hq.ne' (hp j).ne', hlog] at h
      have hm := mul_le_mul_of_nonneg_left h (hp j).le
      have he : p j * (q / p j - 1) = q - p j := by
        field_simp [(hp j).ne'] <;> ring
      rw [he] at hm
      unfold Real.negMulLog
      linarith only [hm]
    calc
      (∑ j, Real.negMulLog (p j)) ≤ ∑ j, (p j * Real.log n + (q - p j)) :=
        Finset.sum_le_sum (fun j _ => hpoint j)
      _ = Real.log n := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
          hsum, hqsum, one_mul, sub_self, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ π P hπ hP hsum
    have hrow (i : α) : 0 ≤ ∑ j, Real.negMulLog (P i j) := by
      apply Finset.sum_nonneg
      intro j _
      apply Real.negMulLog_nonneg (hP i j)
      calc
        P i j ≤ ∑ k, P i k :=
          Finset.single_le_sum (fun k _ => hP i k) (Finset.mem_univ j)
        _ = 1 := hsum i
    exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hπ i) (hrow i)), hrow⟩
  · intro _ _ p hp hsum
    exact entropy_bound p hp hsum
  · intro _ _ _ π P hπ hπsum hP hsum
    calc
      (∑ i, π i * ∑ j, Real.negMulLog (P i j)) ≤
          ∑ i, π i * Real.log (Fintype.card β : ℝ) :=
        Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (entropy_bound (P i) (hP i) (hsum i)) (hπ i))
      _ = Real.log (Fintype.card β : ℝ) := by
        rw [← Finset.sum_mul, hπsum, one_mul]
  · intro _ _ π P hP
    have hz (i : α) (j : β) : Real.negMulLog (P i j) = 0 := by
      rcases hP i j with h | h <;> simp [h]
    simp [hz]
  · intro _ π P hπ hP
    simp only [hP]
    rw [← Finset.sum_mul, hπ, one_mul]
  · intro _ _ π P _ _ hsum
    have hrow (i : α) :
        (∑ j, Real.negMulLog (π i * P i j)) =
          Real.negMulLog (π i) + π i * ∑ j, Real.negMulLog (P i j) := by
      simp only [Real.negMulLog_mul, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum i, one_mul]
    simp only [hrow, Finset.sum_add_distrib]
