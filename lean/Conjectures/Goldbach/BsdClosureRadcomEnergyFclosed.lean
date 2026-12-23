import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomEnergyFclosed : (by classical exact ∀ {X : Type*} [TopologicalSpace X] (size : X → ℝ) (Adm : X → Prop) (fd : X → ℝ) (s : ℝ) (gapCost : X → ENNReal), Continuous size → (∀ x, Adm x → s - (fd x - size x * size x / 2) ≥ 0) → (∀ x, Adm x ↔ gapCost x ≠ ⊤) → (∀ x, Adm x → gapCost x = ENNReal.ofReal (s - (fd x - size x * size x / 2))) → LowerSemicontinuous gapCost → IsClosed {p : X × ℝ | Adm p.1 ∧ p.2 ≤ fd p.1}) := by
  classical
  intro X _ size Adm fd s gapCost hsize hnn hadm hgap hlsc
  let c : X × ℝ → ℝ := fun p => s - p.2 + size p.1 * size p.1 / 2
  have hc_cont : Continuous c := by
    have hs : Continuous (fun p : X × ℝ => size p.1) := hsize.comp continuous_fst
    exact (continuous_const.sub continuous_snd).add ((hs.mul hs).div_const 2)
  have hset : {p : X × ℝ | Adm p.1 ∧ p.2 ≤ fd p.1} =
      {p : X × ℝ | 0 ≤ c p} ∩ {p : X × ℝ | gapCost p.1 ≤ ENNReal.ofReal (c p)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hle⟩
      have h0 := hnn p.1 ha
      refine ⟨?_, ?_⟩
      · dsimp [c]
        linarith
      · rw [hgap p.1 ha]
        apply ENNReal.ofReal_le_ofReal
        dsimp [c]
        linarith
    · rintro ⟨hc0, hle⟩
      have ha : Adm p.1 := by
        rw [hadm]
        intro htop
        rw [htop, top_le_iff] at hle
        exact ENNReal.ofReal_ne_top hle
      refine ⟨ha, ?_⟩
      rw [hgap p.1 ha] at hle
      have hreal : s - (fd p.1 - size p.1 * size p.1 / 2) ≤ c p :=
        (ENNReal.ofReal_le_ofReal_iff hc0).mp hle
      dsimp [c] at hreal
      linarith
  rw [hset]
  refine (isClosed_le continuous_const hc_cont).inter ?_
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p₀ hp₀
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp₀
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hp₀
  refine ⟨{p : X × ℝ | r < gapCost p.1} ∩ {p : X × ℝ | ENNReal.ofReal (c p) < r}, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact lt_trans hp.2 hp.1
  · exact ((hlsc.comp continuous_fst).isOpen_preimage r).inter
      (isOpen_lt (ENNReal.continuous_ofReal.comp hc_cont) continuous_const)
  · exact ⟨hr₂, hr₁⟩
