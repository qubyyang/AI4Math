import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

theorem Conjectures.Bsd.ClosureEctowerStandardDoubledOfZeroDiagonal : (∀ {ι κ : Type} {g : Prop} {c : ι → Conjectures.Bsd.SeedEcTower.Color} {d : κ → Conjectures.Bsd.SeedEcTower.Color} {A B : Conjectures.Bsd.SeedEcTower.HMat ι} (h : A.Standard g c) (hz : ∀ i, A i i = 0), A.Doubled g c) := by
  intro ι κ g c d A B h hz
  refine ⟨⟨?_, ?_⟩⟩
  · intro i j hij
    change (2 : ℝ)⁻¹ • A i j ≠ 0 at hij
    apply h.integral.color
    intro he
    exact hij (by rw [he, smul_zero])
  · intro i j
    change (2 : ℝ)⁻¹ • A i j ∈ Conjectures.Bsd.SeedEcTower.Color.intCoeff g (c i)
    by_cases he : i = j
    · subst j
      rw [hz i, smul_zero]
      exact zero_mem _
    · exact h.offdiag he
