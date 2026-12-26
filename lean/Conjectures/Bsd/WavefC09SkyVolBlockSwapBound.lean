import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolBlockSwapBound : (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G} {F' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges κ G}, E'.Lsc → F'.Lsc → (∀ (k : ι → ℝ) (l : κ → ℝ), S.vol (E'.block F') (Sum.elim k l) = S.vol (F'.block E') (Sum.elim l k)) ∧ (∀ (k : ι → ℝ) (l : κ → ℝ), S.vol (E'.block F') (Sum.elim k l) ≤ (∏ i, max (k i) 0) * ∏ i, max (l i) 0) ∧ (∀ k : ι → ℝ, (∃ i : ι, k i ≤ 0) → S.vol E' k ≤ 0) ∧ (∀ (k : ι → ℝ) (l : κ → ℝ), ((∃ i : ι, k i ≤ 0) ∨ (∃ i : κ, l i ≤ 0)) → S.vol (E'.block F') (Sum.elim k l) ≤ 0)) := by
  intro G a S hLaws ι κ _ _ E' F' hE hF
  have hB : S.Basic := hLaws.toBasic
  have hzero : ∀ {μ : Type} [Fintype μ] {M : Conjectures.Bsd.LowerWaveFV1.ProfileEdges μ G},
      M.Lsc → ∀ x : μ → ℝ, (∃ i : μ, x i ≤ 0) → S.vol M x ≤ 0 := by
    intro μ _ M hM x ⟨i, hi⟩
    exact (hB.bound hM x).trans_eq (Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k l
    rw [hB.block hE hF k l, hB.block hF hE l k, mul_comm]
  · intro k l
    rw [hB.block hE hF k l]
    exact mul_le_mul (hB.bound hE k) (hB.bound hF l) (hB.nonneg F' l)
      ((hB.nonneg E' k).trans (hB.bound hE k))
  · intro k hk
    exact hzero hE k hk
  · intro k l hkl
    rw [hB.block hE hF k l]
    rcases hkl with hk | hl
    · exact mul_nonpos_of_nonpos_of_nonneg (hzero hE k hk) (hB.nonneg F' l)
    · exact mul_nonpos_of_nonneg_of_nonpos (hB.nonneg E' k) (hzero hF l hl)
