import Mathlib

theorem Conjectures.CenterManuscripts.ChenDyadicRestriction : (by
  classical
  exact let I : ℝ → Finset ℕ := fun N : ℝ => (Finset.range (⌊2*N⌋₊+1)).filter (fun n : ℕ => N < (n:ℝ)); ∀ F : ℕ → ℝ → ℝ → (ℕ → ℂ) → ℝ, (∀ (q : ℕ) (K N : ℝ) (a b : ℕ → ℂ), (∀ n ∈ I N, a n = b n) → F q K N a = F q K N b) → ∀ ε C : ℝ, 0 < ε → (∀ q : ℕ, 0 < q → ∀ K N : ℝ, 1/2 ≤ K → 1/2 ≤ N → ∀ a : ℕ → ℂ, (∀ n, a n ≠ 0 → N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) → F q K N a ≤ C*((K^2+N^(1+ε)/q)*∑ n ∈ I N, ‖a n‖^2)) → ∀ q : ℕ, 0 < q → ∀ K N : ℝ, 1/2 ≤ K → 1/2 ≤ N → ∀ a : ℕ → ℂ, F q K N a ≤ C*((K^2+N^(1+ε)/q)*∑ n ∈ I N, ‖a n‖^2)) := by
  classical
  intro I F hF ε C _hε bound q hq K N hK hN a
  let b : ℕ → ℂ := fun n => if n ∈ I N then a n else 0
  have agree : ∀ n ∈ I N, b n = a n := by
    intro n hn
    exact if_pos hn
  have support : ∀ n, b n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N := by
    intro n hne
    have hn : n ∈ I N := by
      by_contra hout
      exact hne (if_neg hout)
    unfold I at hn
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hn
    have hle : n ≤ ⌊2*N⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    exact ⟨hl, (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith : 0 ≤ 2*N))⟩
  have hsum : (∑ n ∈ I N, ‖b n‖^2) = ∑ n ∈ I N, ‖a n‖^2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [agree n hn]
  have result := bound q hq K N hK hN b support
  rw [hF q K N b a agree, hsum] at result
  exact result
