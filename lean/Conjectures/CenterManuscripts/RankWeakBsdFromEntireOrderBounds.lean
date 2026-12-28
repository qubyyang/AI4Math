import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakBsdFromEntireOrderBounds : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ analyticOrderAt L 1 ≤ (Module.finrank ℤ E.toAffine.Point : ℕ∞)) → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (Module.finrank ℤ E.toAffine.Point : ℕ∞) ≤ analyticOrderAt L 1) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point))) := by
  intro hle hge E hE
  obtain ⟨L₁, hL₁_diff, hL₁_eq, hL₁_le⟩ := hle E
  obtain ⟨L₂, hL₂_diff, hL₂_eq, hL₂_ge⟩ := hge E
  have hL₁_ana : AnalyticOnNhd ℂ L₁ Set.univ := hL₁_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hL₂_ana : AnalyticOnNhd ℂ L₂ Set.univ := hL₂_diff.differentiableOn.analyticOnNhd isOpen_univ
  have h_open : IsOpen {s : ℂ | 3 / 2 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h_mem : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by norm_num
  have h_ev : L₁ =ᶠ[nhds (2 : ℂ)] L₂ :=
    Filter.eventually_of_mem (h_open.mem_nhds h_mem) fun s hs => by
      rw [hL₁_eq s hs, hL₂_eq s hs]
  have h_eq : L₁ = L₂ := funext fun z =>
    hL₁_ana.eqOn_of_preconnected_of_eventuallyEq hL₂_ana isPreconnected_univ (Set.mem_univ 2) h_ev (Set.mem_univ z)
  have h_ord : analyticOrderAt L₁ 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) :=
    le_antisymm hL₁_le (h_eq ▸ hL₂_ge)
  refine ⟨L₁, ⟨fun z => (hL₁_ana z (Set.mem_univ z)).meromorphicAt, hL₁_eq⟩, ?_⟩
  rw [(hL₁_ana 1 (Set.mem_univ 1)).meromorphicOrderAt_eq, h_ord]
  simp
