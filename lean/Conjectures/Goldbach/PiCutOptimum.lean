import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring.Basic

theorem Conjectures.Goldbach.PiCutOptimum : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A : ℕ → ℕ → ℝ),
    let T := ∑ d ∈ S, ∑ e ∈ S, A d e
    let cut := fun U : Finset ℕ => ∑ d ∈ S, ∑ e ∈ S, if (d ∈ U ↔ e ∈ U) then 0 else A d e
    let E := fun s : ℕ → ℝ => ∑ d ∈ S, ∑ e ∈ S, A d e * s d * s e
    ∃ U ∈ S.powerset, (∀ V ∈ S.powerset, cut V ≤ cut U) ∧
    (∃ s : ℕ → ℝ, (∀ d ∈ S, |s d| = 1) ∧ E s = T - 2 * cut U) ∧
    ∀ s : ℕ → ℝ, (∀ d ∈ S, |s d| = 1) → T - 2 * cut U ≤ E s) := by
  classical
  intro S A T cut E
  let sign (V : Finset ℕ) (d : ℕ) : ℝ := if d ∈ V then 1 else -1
  have energy_sign (V : Finset ℕ) : E (sign V) = T - 2 * cut V := by
    dsimp only [E, T, cut]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hd : d ∈ V <;> by_cases he : e ∈ V <;>
      simp [sign, hd, he] <;> ring1
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image S.powerset cut (Finset.powerset_nonempty S)
  refine ⟨U, hU, hmax, ⟨sign U, ?_, energy_sign U⟩, ?_⟩
  · intro d _
    by_cases hd : d ∈ U <;> simp [sign, hd]
  · intro s hs
    let V := S.filter (fun d => s d = 1)
    have hV : V ∈ S.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset (fun d => s d = 1) S)
    have hsign (d : ℕ) (hd : d ∈ S) : s d = sign V d := by
      have hvalues : s d = 1 ∨ s d = -1 :=
        (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp (hs d hd)
      by_cases h : s d = 1
      · have hdV : d ∈ V := Finset.mem_filter.mpr ⟨hd, h⟩
        simpa only [sign, if_pos hdV] using h
      · have hdV : d ∉ V := fun hm => h (Finset.mem_filter.mp hm).2
        simpa only [sign, if_neg hdV] using hvalues.resolve_left h
    have hE : E s = E (sign V) := by
      dsimp only [E]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [hsign d hd, hsign e he]
    rw [hE, energy_sign V]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hmax V hV) zero_le_two) T
