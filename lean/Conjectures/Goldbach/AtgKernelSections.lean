import Mathlib

theorem Conjectures.Goldbach.AtgKernelSections : (by
  classical
  let l (n : ℕ) := Real.log n
  let Mat (k : ℕ) := Fin k → Fin k → ℝ
  let bounded {k} (M : Mat k) (b : ℝ) := ∀ x : Fin k → ℝ,
    ∑ i, (∑ j, M i j * x j)^2 ≤ b^2 * ∑ j, (x j)^2
  let cap (n : ℕ) (s h : ℝ) :=
    let η := h^2 * l n ^ 3 / (n*s)
    s / (2*h*Real.sqrt (1-η))
  let Scond (n : ℕ) (s h : ℝ) := 40003 ≤ n ∧ 0 < s ∧ 0 < h ∧
    4*h^2*l n^3 ≤ n*s
  exact ∀ (n : ℕ) (s h : ℝ) (K : ℕ → ℕ → ℝ) (ε : ℕ → ℝ), Scond n s h → Filter.Tendsto ε Filter.atTop (nhds 0) → (∀ k : ℕ, bounded (k:=k) (fun i j => K i.val j.val) (cap n s h + ε k)) → ∀ x : ℕ →₀ ℝ, Summable (fun i => (∑ j ∈ x.support, K i j * x j)^2) ∧ (∑' i, (∑ j ∈ x.support, K i j * x j)^2) ≤ cap n s h ^ 2 * ∑ j ∈ x.support, (x j)^2) := by
  classical
  try dsimp only
  intro n s h K ε _ hε hK x
  let C := s / (2*h*Real.sqrt (1 - h^2 * (Real.log n)^3 / (n*s)))
  let E := ∑ j ∈ x.support, (x j)^2
  let f := fun i : ℕ => (∑ j ∈ x.support, K i j * x j)^2
  have hf : 0 ≤ f := fun i => sq_nonneg _
  have hlim : Filter.Tendsto (fun k => (C + ε k)^2 * E) Filter.atTop
      (nhds (C^2 * E)) := by
    simpa only [add_zero] using ((hε.const_add C).pow 2).mul_const E
  have hsum : ∀ u : Finset ℕ, ∑ i ∈ u, f i ≤ C^2 * E := by
    intro u
    apply ge_of_tendsto hlim
    filter_upwards [Filter.tendsto_finset_range.eventually
      (Filter.eventually_finset_atTop_subset (u ∪ x.support))] with k hk
    have hu : u ⊆ Finset.range k := Finset.Subset.trans Finset.subset_union_left hk
    have hx : x.support ⊆ Finset.range k := Finset.Subset.trans Finset.subset_union_right hk
    have hrow (i : ℕ) : (∑ j ∈ x.support, K i j * x j) =
        ∑ j : Fin k, K i j.val * x j.val := by
      rw [← Finset.sum_range (fun j => K i j * x j)]
      exact Finset.sum_subset hx fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, mul_zero]
    have hE : E = ∑ j : Fin k, (x j.val)^2 := by
      rw [← Finset.sum_range (fun j => (x j)^2)]
      exact Finset.sum_subset hx fun j _ hj => by
        simp [Finsupp.notMem_support_iff.mp hj]
    calc
      ∑ i ∈ u, f i ≤ ∑ i ∈ Finset.range k, f i :=
        Finset.sum_mono_set_of_nonneg hf hu
      _ = ∑ i : Fin k, (∑ j : Fin k, K i.val j.val * x j.val)^2 := by
        rw [Finset.sum_range]
        simp only [f, hrow]
      _ ≤ (C + ε k)^2 * E := by
        rw [hE]
        exact hK k (fun j => x j.val)
  exact ⟨summable_of_sum_le hf hsum, Real.tsum_le_of_sum_le hf hsum⟩
