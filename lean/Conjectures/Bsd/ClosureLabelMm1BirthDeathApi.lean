import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelMm1BirthDeathApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {ρ : ℝ}, ρ ≠ 1 → ∀ N k0 : ℕ, (∑ k ∈ Finset.range N, (1 - ρ) * ρ ^ k) = 1 - ρ ^ N ∧ (∑ j ∈ Finset.range N, (1 - ρ) * ρ ^ (k0 + j)) = ρ ^ k0 * (1 - ρ ^ N)) ∧ (∀ {ρ : ℝ} (N : ℕ), (1 - ρ) * (∑ k ∈ Finset.range N, (k : ℝ) * ρ ^ k) = (∑ k ∈ Finset.range N, ρ ^ k) - 1 - ((N : ℝ) - 1) * ρ ^ N) ∧ (∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ∀ N : ℕ, (∑ k ∈ Finset.range N, (k : ℝ) * ((1 - ρ) * ρ ^ k)) ≤ ρ / (1 - ρ) ∧ 0 ≤ ∑ k ∈ Finset.range N, (k : ℝ) * ((1 - ρ) * ρ ^ k)) ∧ (∀ {lam μ : ℝ}, 0 < μ → ∀ k : ℕ, lam * ((1 - lam / μ) * (lam / μ) ^ k) = μ * ((1 - lam / μ) * (lam / μ) ^ (k + 1)) ∧ (1 - lam / μ) = (μ - lam) / μ) ∧ (∀ {lam μ : ℝ}, 0 < lam → lam < μ → (lam / μ) / (1 - lam / μ) = lam / (μ - lam) ∧ ((lam / μ) / (1 - lam / μ)) / lam = 1 / (μ - lam) ∧ 0 ≤ lam / μ ∧ lam / μ < 1))) := by
  intro R _ _ α β _ _
  have hnorm (ρ : ℝ) (N : ℕ) :
      (∑ k ∈ Finset.range N, (1 - ρ) * ρ ^ k) = 1 - ρ ^ N := by
    rw [← Finset.mul_sum, mul_comm, geom_sum_mul_neg]
  have hweighted (ρ : ℝ) (N : ℕ) :
      (1 - ρ) * (∑ k ∈ Finset.range N, (k : ℝ) * ρ ^ k) =
        (∑ k ∈ Finset.range N, ρ ^ k) - 1 - ((N : ℝ) - 1) * ρ ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ, Nat.cast_succ, pow_succ]
      linear_combination ih
  have hdiff (lam μ : ℝ) (hμ : μ ≠ 0) :
      1 - lam / μ = (μ - lam) / μ := by
    field_simp [hμ] <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ρ _ N k0
    refine ⟨hnorm ρ N, ?_⟩
    rw [← hnorm ρ N, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  · intro ρ N
    exact hweighted ρ N
  · intro ρ hρ hlt N
    have hd : 0 < 1 - ρ := sub_pos.mpr hlt
    constructor
    · cases N with
      | zero =>
        simpa only [Finset.range_zero, Finset.sum_empty] using div_nonneg hρ hd.le
      | succ n =>
        have hgeom : (∑ k ∈ Finset.range (n + 1), ρ ^ k) ≤ 1 / (1 - ρ) := by
          apply (le_div_iff₀ hd).2
          rw [geom_sum_mul_neg]
          exact sub_le_self _ (pow_nonneg hρ _)
        have htail : 0 ≤ (((n + 1 : ℕ) : ℝ) - 1) * ρ ^ (n + 1) := by
          apply mul_nonneg _ (pow_nonneg hρ _)
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          exact Nat.cast_nonneg n
        calc
          (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((1 - ρ) * ρ ^ k)) =
              (1 - ρ) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k _
                ring
          _ = (∑ k ∈ Finset.range (n + 1), ρ ^ k) - 1 -
                (((n + 1 : ℕ) : ℝ) - 1) * ρ ^ (n + 1) := hweighted ρ (n + 1)
          _ ≤ 1 / (1 - ρ) - 1 := by linarith only [hgeom, htail]
          _ = ρ / (1 - ρ) := by field_simp [hd.ne'] <;> ring
    · exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hd.le (pow_nonneg hρ k))
  · intro lam μ hμ k
    have hcancel : μ * (lam / μ) = lam := by field_simp [hμ.ne']
    refine ⟨?_, hdiff lam μ hμ.ne'⟩
    rw [pow_succ]
    calc
      lam * ((1 - lam / μ) * (lam / μ) ^ k) =
          (μ * (lam / μ)) * ((1 - lam / μ) * (lam / μ) ^ k) := by rw [hcancel]
      _ = μ * ((1 - lam / μ) * ((lam / μ) ^ k * (lam / μ))) := by ring
  · intro lam μ hlam hlt
    have hμ : 0 < μ := hlam.trans hlt
    have hgap : 0 < μ - lam := sub_pos.mpr hlt
    have hratio : (lam / μ) / (1 - lam / μ) = lam / (μ - lam) := by
      rw [hdiff lam μ hμ.ne']
      field_simp [hμ.ne', hgap.ne'] <;> ring
    refine ⟨hratio, ?_, div_nonneg hlam.le hμ.le, (div_lt_one hμ).2 hlt⟩
    rw [hratio]
    field_simp [hgap.ne', hlam.ne'] <;> ring
