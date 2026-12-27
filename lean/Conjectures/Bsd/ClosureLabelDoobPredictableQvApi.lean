import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped BigOperators

theorem Conjectures.Bsd.ClosureLabelDoobPredictableQvApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ [Fintype α] [Fintype β] [DecidableEq β] {p : α → ℝ} {X comp : ℕ → α → ℝ} {T : ℕ → α → β}, (∀ t b, ∑ ω ∈ Finset.univ.filter (fun ω => T t ω = b), p ω * (X (t + 1) ω - X t ω - comp t ω) = 0) → ∀ (t : ℕ) (k : β → ℝ), (∑ ω, p ω * (X (t + 1) ω - X t ω - comp t ω) * k (T t ω)) = 0 ∧ (∑ ω, p ω * (X (t + 1) ω - X t ω)) = ∑ ω, p ω * comp t ω) ∧ (∀ [Fintype α] [Fintype β] [DecidableEq β] {p : α → ℝ} {X comp comp' : ℕ → α → ℝ} {T : ℕ → α → β}, (∀ ω, 0 < p ω) → (∀ t ω ω', T t ω = T t ω' → comp t ω = comp t ω') → (∀ t ω ω', T t ω = T t ω' → comp' t ω = comp' t ω') → (∀ t b, ∑ ω ∈ Finset.univ.filter (fun ω => T t ω = b), p ω * (X (t + 1) ω - X t ω - comp t ω) = 0) → (∀ t b, ∑ ω ∈ Finset.univ.filter (fun ω => T t ω = b), p ω * (X (t + 1) ω - X t ω - comp' t ω) = 0) → ∀ (t : ℕ) (ω₀ : α), comp t ω₀ = comp' t ω₀) ∧ (∀ [Fintype α] {p : α → ℝ} {M v : ℕ → α → ℝ}, (∀ ω, 0 ≤ p ω) → (∀ t, (∑ ω, p ω * (M (t + 1) ω - M t ω) * M t ω) = 0) → (∀ t, (∑ ω, p ω * ((M (t + 1) ω - M t ω) ^ 2 - v t ω)) = 0) → ∀ n : ℕ, (∑ ω, p ω * (M n ω) ^ 2) = (∑ ω, p ω * (M 0 ω) ^ 2) + ∑ t ∈ Finset.range n, ∑ ω, p ω * v t ω ∧ ∀ t, 0 ≤ ∑ ω, p ω * v t ω) ∧ (∀ [Fintype α] {p : α → ℝ} {d : ℕ → α → ℝ}, (∀ i j, i ≠ j → (∑ ω, p ω * (d i ω * d j ω)) = 0) → ∀ n : ℕ, (∑ ω, p ω * (∑ i ∈ Finset.range n, d i ω) ^ 2) = ∑ i ∈ Finset.range n, ∑ ω, p ω * (d i ω) ^ 2) ∧ (∀ [Fintype α] {p : α → ℝ} {d : ℕ → α → ℝ}, (∀ ω, 0 ≤ p ω) → (∀ i j, i ≠ j → (∑ ω, p ω * (d i ω * d j ω)) = 0) → ∀ {C : ℝ}, (∀ N, (∑ i ∈ Finset.range N, ∑ ω, p ω * (d i ω) ^ 2) ≤ C) → ∀ n k : ℕ, (∑ ω, p ω * (∑ i ∈ Finset.range k, d (n + i) ω) ^ 2) = ∑ i ∈ Finset.range k, ∑ ω, p ω * (d (n + i) ω) ^ 2 ∧ (∑ i ∈ Finset.range k, ∑ ω, p ω * (d (n + i) ω) ^ 2) ≤ C - ∑ i ∈ Finset.range n, ∑ ω, p ω * (d i ω) ^ 2 ∧ (∑ i ∈ Finset.range n, ∑ ω, p ω * (d i ω) ^ 2) ≤ C))) := by
  intro R _ _ α β _ _
  have orthogonal :
      ∀ [Fintype α] {p : α → ℝ} {d : ℕ → α → ℝ},
        (∀ i j, i ≠ j → (∑ ω, p ω * (d i ω * d j ω)) = 0) →
        ∀ n : ℕ, (∑ ω, p ω * (∑ i ∈ Finset.range n, d i ω) ^ 2) =
          ∑ i ∈ Finset.range n, ∑ ω, p ω * (d i ω) ^ 2 := by
    intro _ p d hd n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcross :
          (∑ ω, p ω * ((∑ i ∈ Finset.range n, d i ω) * d n ω)) = 0 := by
        calc
          _ = ∑ ω, ∑ i ∈ Finset.range n, p ω * (d i ω * d n ω) := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [Finset.sum_mul, Finset.mul_sum]
          _ = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero (fun i hi => ?_)
            exact hd i n (ne_of_lt (Finset.mem_range.mp hi))
      simp only [Finset.sum_range_succ]
      calc
        _ = (∑ ω, p ω * (∑ i ∈ Finset.range n, d i ω) ^ 2) +
            2 * (∑ ω, p ω * ((∑ i ∈ Finset.range n, d i ω) * d n ω)) +
            (∑ ω, p ω * (d n ω) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro ω _
          ring
        _ = _ := by rw [ih, hcross, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, orthogonal, ?_⟩
  · intro _ _ _ p X comp T h t k
    let r : α → ℝ := fun ω => p ω * (X (t + 1) ω - X t ω - comp t ω)
    have hw (f : β → ℝ) : (∑ ω, r ω * f (T t ω)) = 0 := by
      rw [← Finset.sum_fiberwise Finset.univ (T t) (fun ω => r ω * f (T t ω))]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      calc
        _ = ∑ ω ∈ Finset.univ.filter (fun ω => T t ω = b), r ω * f b := by
          apply Finset.sum_congr rfl
          intro ω hω
          rw [(Finset.mem_filter.mp hω).2]
        _ = 0 := by
          rw [← Finset.sum_mul]
          change (∑ ω ∈ Finset.univ.filter (fun ω => T t ω = b),
            p ω * (X (t + 1) ω - X t ω - comp t ω)) * f b = 0
          rw [h t b, zero_mul]
    refine ⟨hw k, ?_⟩
    simpa only [r, mul_one, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      using hw (fun _ => 1)
  · intro _ _ _ p X comp comp' T hp hc hc' h h' t ω₀
    let s : Finset α := Finset.univ.filter (fun ω => T t ω = T t ω₀)
    have hmem : ω₀ ∈ s := by simp [s]
    have hpos : 0 < ∑ ω ∈ s, p ω :=
      Finset.sum_pos (fun ω _ => hp ω) ⟨ω₀, hmem⟩
    have hz : (∑ ω ∈ s, p ω) * (comp t ω₀ - comp' t ω₀) = 0 := by
      rw [Finset.sum_mul]
      calc
        _ = ∑ ω ∈ s, (p ω * (X (t + 1) ω - X t ω - comp' t ω) -
            p ω * (X (t + 1) ω - X t ω - comp t ω)) := by
          apply Finset.sum_congr rfl
          intro ω hω
          have he : T t ω = T t ω₀ := (Finset.mem_filter.mp hω).2
          rw [hc t ω ω₀ he, hc' t ω ω₀ he]
          ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr ((h' t (T t ω₀)).trans (h t (T t ω₀)).symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hpos))
  · intro _ p M v hp hcross hvar n
    have hv (t : ℕ) :
        (∑ ω, p ω * (M (t + 1) ω - M t ω) ^ 2) = ∑ ω, p ω * v t ω := by
      simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hvar t
    have hstep (t : ℕ) :
        (∑ ω, p ω * (M (t + 1) ω) ^ 2) =
          (∑ ω, p ω * (M t ω) ^ 2) + ∑ ω, p ω * v t ω := by
      calc
        _ = (∑ ω, p ω * (M t ω) ^ 2) +
            2 * (∑ ω, p ω * (M (t + 1) ω - M t ω) * M t ω) +
            (∑ ω, p ω * (M (t + 1) ω - M t ω) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro ω _
          ring
        _ = _ := by rw [hcross t, hv t, mul_zero, add_zero]
    constructor
    · induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        exact hstep n
    · intro t
      rw [← hv t]
      exact Finset.sum_nonneg (fun ω _ => mul_nonneg (hp ω) (sq_nonneg _))
  · intro _ p d _ hd C hbound n k
    refine ⟨orthogonal (p := p) (d := fun i ω => d (n + i) ω) ?_ k, ?_, hbound n⟩
    · intro i j hij
      exact hd (n + i) (n + j) (fun he => hij (Nat.add_left_cancel he))
    · have hb := hbound (n + k)
      rw [Finset.sum_range_add (fun i => ∑ ω, p ω * (d i ω) ^ 2) n k] at hb
      linarith
