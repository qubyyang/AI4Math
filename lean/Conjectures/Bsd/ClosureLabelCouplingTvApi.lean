import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open MeasureTheory Conjectures.Bsd.RadcomMegaC07C08

theorem Conjectures.Bsd.ClosureLabelCouplingTvApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [MeasurableSpace α] [MeasurableSpace β], (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((J.fst.law Set.univ)⁻¹ • J.fst.law) s = ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ Set.univ) ∧ ((J.snd.law Set.univ)⁻¹ • J.snd.law) t = ((J.law Set.univ)⁻¹ • J.law) (Set.univ ×ˢ t) ∧ ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ t) ≤ ((J.fst.law Set.univ)⁻¹ • J.fst.law) s ∧ ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ t) ≤ ((J.snd.law Set.univ)⁻¹ • J.snd.law) t) ∧ (∀ [Nontrivial R] (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((J.fst.law Set.univ)⁻¹ • J.fst.law) s + ((J.snd.law Set.univ)⁻¹ • J.snd.law) t ≤ ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ t) + 1 ∧ ((J.law Set.univ)⁻¹ • J.law) ((s ×ˢ Set.univ) ∪ (Set.univ ×ˢ t)) ≤ 1) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {s : Set α}, MeasurableSet s → ((J.fst.law Set.univ)⁻¹ • J.fst.law) s ≤ ((J.snd.law Set.univ)⁻¹ • J.snd.law) s + ((J.law Set.univ)⁻¹ • J.law) {p : α × α | p.1 ∈ s ∧ p.2 ∉ s} ∧ ((J.snd.law Set.univ)⁻¹ • J.snd.law) s ≤ ((J.fst.law Set.univ)⁻¹ • J.fst.law) s + ((J.law Set.univ)⁻¹ • J.law) {p : α × α | p.1 ∉ s ∧ p.2 ∈ s}) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {s : Set α}, MeasurableSet s → ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)} = ((J.law Set.univ)⁻¹ • J.law) {p : α × α | p.1 ∈ s ∧ p.2 ∉ s} + ((J.law Set.univ)⁻¹ • J.law) {p : α × α | p.1 ∉ s ∧ p.2 ∈ s} ∧ ((J.law Set.univ)⁻¹ • J.law) {p : α × α | p.1 ∈ s ∧ p.2 ∉ s} ≤ ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)} ∧ ((J.law Set.univ)⁻¹ • J.law) {p : α × α | p.1 ∉ s ∧ p.2 ∈ s} ≤ ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)}) ∧ (∀ [Nontrivial R] (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {s : Set α}, MeasurableSet s → |(((J.fst.law Set.univ)⁻¹ • J.fst.law) s).toReal - (((J.snd.law Set.univ)⁻¹ • J.snd.law) s).toReal| ≤ (((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)}).toReal ∧ |(((J.fst.law Set.univ)⁻¹ • J.fst.law) s).toReal - (((J.snd.law Set.univ)⁻¹ • J.snd.law) s).toReal| ≤ 1 ∧ (((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)}).toReal ≤ 1) ∧ (∀ [Nontrivial R] (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ), (⨆ s : {s : Set α // MeasurableSet s}, |(((J.fst.law Set.univ)⁻¹ • J.fst.law) s.1).toReal - (((J.snd.law Set.univ)⁻¹ • J.snd.law) s.1).toReal|) ≤ 1 ∧ (∀ {s : Set α}, MeasurableSet s → |(((J.fst.law Set.univ)⁻¹ • J.fst.law) s).toReal - (((J.snd.law Set.univ)⁻¹ • J.snd.law) s).toReal| ≤ (⨆ s : {s : Set α // MeasurableSet s}, |(((J.fst.law Set.univ)⁻¹ • J.fst.law) s.1).toReal - (((J.snd.law Set.univ)⁻¹ • J.snd.law) s.1).toReal|)) ∧ (∀ (ε : ℝ), (∀ {s : Set α}, MeasurableSet s → (((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)}).toReal ≤ ε) → (⨆ s : {s : Set α // MeasurableSet s}, |(((J.fst.law Set.univ)⁻¹ • J.fst.law) s.1).toReal - (((J.snd.law Set.univ)⁻¹ • J.snd.law) s.1).toReal|) ≤ ε)) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {s : Set α}, MeasurableSet s → (((J.map Prod.swap).fst.law Set.univ)⁻¹ • (J.map Prod.swap).fst.law) s = ((J.snd.law Set.univ)⁻¹ • J.snd.law) s ∧ (((J.map Prod.swap).snd.law Set.univ)⁻¹ • (J.map Prod.swap).snd.law) s = ((J.fst.law Set.univ)⁻¹ • J.fst.law) s ∧ (((J.map Prod.swap).law Set.univ)⁻¹ • (J.map Prod.swap).law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)} = ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)} ∧ (((J.map Prod.swap).law Set.univ)⁻¹ • (J.map Prod.swap).law) {p : α × α | p.1 ∈ s ∧ p.2 ∉ s} = ((J.law Set.univ)⁻¹ • J.law) {p : α × α | p.1 ∉ s ∧ p.2 ∈ s}) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {φ : α → β}, Measurable φ → ∀ {t : Set β}, MeasurableSet t → ((((J.map (Prod.map φ φ)).fst).law Set.univ)⁻¹ • ((J.map (Prod.map φ φ)).fst).law) t = (((J.fst.map φ).law Set.univ)⁻¹ • (J.fst.map φ).law) t ∧ ((((J.map (Prod.map φ φ)).snd).law Set.univ)⁻¹ • ((J.map (Prod.map φ φ)).snd).law) t = (((J.snd.map φ).law Set.univ)⁻¹ • (J.snd.map φ).law) t ∧ (((J.map (Prod.map φ φ)).law Set.univ)⁻¹ • (J.map (Prod.map φ φ)).law) {p : β × β | (p.1 ∈ t) ≠ (p.2 ∈ t)} = ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ (φ ⁻¹' t)) ≠ (p.2 ∈ (φ ⁻¹' t))}) ∧ (∀ [Nontrivial R] (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {s : Set α}, MeasurableSet s → (((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)} = 0 → ((J.fst.law Set.univ)⁻¹ • J.fst.law) s = ((J.snd.law Set.univ)⁻¹ • J.snd.law) s ∧ ((J.law Set.univ)⁻¹ • J.law) {p : α × α | p.1 ∈ s ∧ p.2 ∉ s} = 0 ∧ ((J.law Set.univ)⁻¹ • J.law) {p : α × α | p.1 ∉ s ∧ p.2 ∈ s} = 0) ∧ (((J.fst.law Set.univ)⁻¹ • J.fst.law) s = 1 → ((J.snd.law Set.univ)⁻¹ • J.snd.law) s = 0 → ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)} = 1)) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ (s ∪ t)) ≠ (p.2 ∈ (s ∪ t))} ≤ ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)} + ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ t) ≠ (p.2 ∈ t)} ∧ ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ (s ∩ t)) ≠ (p.2 ∈ (s ∩ t))} ≤ ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ s) ≠ (p.2 ∈ s)} + ((J.law Set.univ)⁻¹ • J.law) {p : α × α | (p.1 ∈ t) ≠ (p.2 ∈ t)}) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {s t : Set α}, MeasurableSet s → MeasurableSet t → ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ t) + ((J.law Set.univ)⁻¹ • J.law) (sᶜ ×ˢ tᶜ) + ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ tᶜ) + ((J.law Set.univ)⁻¹ • J.law) (sᶜ ×ˢ t) = ((J.law Set.univ)⁻¹ • J.law) Set.univ ∧ ((J.fst.law Set.univ)⁻¹ • J.fst.law) s = ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ t) + ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ tᶜ) ∧ ((J.snd.law Set.univ)⁻¹ • J.snd.law) t = ((J.law Set.univ)⁻¹ • J.law) (s ×ˢ t) + ((J.law Set.univ)⁻¹ • J.law) (sᶜ ×ˢ t)) ∧ (∀ (J : Conjectures.Bsd.RadcomMegaC07C08.Label R (α × α) ) {g : α → ℝ}, Measurable g → MeasureTheory.Integrable (fun p => g p.1) ((J.law Set.univ)⁻¹ • J.law) → MeasureTheory.Integrable (fun p => g p.2) ((J.law Set.univ)⁻¹ • J.law) → (MeasureTheory.integral ((J.fst.law Set.univ)⁻¹ • J.fst.law) g) = (MeasureTheory.integral ((J.law Set.univ)⁻¹ • J.law) (fun p => g p.1)) ∧ (MeasureTheory.integral ((J.snd.law Set.univ)⁻¹ • J.snd.law) g) = (MeasureTheory.integral ((J.law Set.univ)⁻¹ • J.law) (fun p => g p.2)) ∧ (MeasureTheory.integral ((J.law Set.univ)⁻¹ • J.law) (fun p => g p.1 - g p.2)) = (MeasureTheory.integral ((J.fst.law Set.univ)⁻¹ • J.fst.law) g) - (MeasureTheory.integral ((J.snd.law Set.univ)⁻¹ • J.snd.law) g)))) := by
  classical
  intro R _ _ α β _ _
  let prob {γ : Type} [MeasurableSpace γ] (L : Label R γ) : Measure γ :=
    (L.law Set.univ)⁻¹ • L.law
  let mismatch {γ : Type} (s : Set γ) : Set (γ × γ) :=
    {p | (p.1 ∈ s) ≠ (p.2 ∈ s)}
  let gap (J : Label R (α × α)) (s : Set α) : ℝ :=
    |(prob J.fst s).toReal - (prob J.snd s).toReal|
  have mass {γ : Type} [MeasurableSpace γ] (L : Label R γ) :
      L.law Set.univ = ENNReal.ofReal (rr (1 : R)) := by
    rw [L.law_apply MeasurableSet.univ, L.event_univ]
  have upper {γ : Type} [MeasurableSpace γ] (L : Label R γ) (s : Set γ) :
      prob L s ≤ 1 := by
    apply (measure_mono (Set.subset_univ s)).trans
    change ((L.law Set.univ)⁻¹ • L.law) Set.univ ≤ 1
    rw [smul_apply, smul_eq_mul, mass L]
    by_cases h : ENNReal.ofReal (rr (1 : R)) = 0
    · simp [h]
    · exact (ENNReal.inv_mul_cancel h ENNReal.ofReal_ne_top).le
  have finite {γ : Type} [MeasurableSpace γ] (L : Label R γ) (s : Set γ) :
      prob L s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (upper L s)
  have law_map {γ δ : Type} [MeasurableSpace γ] [MeasurableSpace δ]
      (L : Label R γ) {f : γ → δ} (hf : Measurable f) :
      (L.map f).law = Measure.map f L.law := by
    simp only [Label.map, dite_eq_left hf, Label.mapMeasurable, Label.ofEvent]
  have prob_map {γ δ : Type} [MeasurableSpace γ] [MeasurableSpace δ]
      (L : Label R γ) {f : γ → δ} (hf : Measurable f) :
      prob (L.map f) = Measure.map f (prob L) := by
    unfold prob
    rw [Measure.map_smul _ (hf.aemeasurable : AEMeasurable f L.law),
      mass (L.map f), mass L, law_map L hf]
  have prob_map_apply {γ δ : Type} [MeasurableSpace γ] [MeasurableSpace δ]
      (L : Label R γ) {f : γ → δ} (hf : Measurable f) {s : Set δ} (hs : MeasurableSet s) :
      prob (L.map f) s = prob L (f ⁻¹' s) := by
    rw [prob_map L hf, Measure.map_apply hf hs]
  have prob_map_comp {γ δ η : Type} [MeasurableSpace γ] [MeasurableSpace δ]
      [MeasurableSpace η] (L : Label R γ) {f : γ → δ} {g : δ → η}
      (hf : Measurable f) (hg : Measurable g) :
      prob ((L.map f).map g) = Measure.map (g ∘ f) (prob L) := by
    rw [prob_map (L.map f) hg, prob_map L hf, Measure.map_map hg hf]
  have fst_apply (J : Label R (α × α)) {s : Set α} (hs : MeasurableSet s) :
      prob J.fst s = prob J (s ×ˢ Set.univ) := by
    have h : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set α) := by
      ext p
      simp [Set.mem_prod]
    exact (prob_map_apply J measurable_fst hs).trans (congrArg (prob J) h)
  have snd_apply (J : Label R (α × α)) {t : Set α} (ht : MeasurableSet t) :
      prob J.snd t = prob J (Set.univ ×ˢ t) := by
    have h : Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t := by
      ext p
      simp [Set.mem_prod]
    exact (prob_map_apply J measurable_snd ht).trans (congrArg (prob J) h)
  have row (J : Label R (α × α)) {s t : Set α} (hs : MeasurableSet s)
      (ht : MeasurableSet t) :
      prob J.fst s = prob J (s ×ˢ t) + prob J (s ×ˢ tᶜ) := by
    have h : s ×ˢ (Set.univ : Set α) = (s ×ˢ t) ∪ (s ×ˢ tᶜ) := by
      ext p
      by_cases hp : p.2 ∈ t <;> simp [Set.mem_prod, hp]
    have hd : Disjoint (s ×ˢ t) (s ×ˢ tᶜ) :=
      Set.disjoint_left.mpr fun _ hp hq => (Set.mem_prod.mp hq).2 (Set.mem_prod.mp hp).2
    rw [fst_apply J hs, h, measure_union hd (hs.prod ht.compl)]
  have col (J : Label R (α × α)) {s t : Set α} (hs : MeasurableSet s)
      (ht : MeasurableSet t) :
      prob J.snd t = prob J (s ×ˢ t) + prob J (sᶜ ×ˢ t) := by
    have h : (Set.univ : Set α) ×ˢ t = (s ×ˢ t) ∪ (sᶜ ×ˢ t) := by
      ext p
      by_cases hp : p.1 ∈ s <;> simp [Set.mem_prod, hp]
    have hd : Disjoint (s ×ˢ t) (sᶜ ×ˢ t) :=
      Set.disjoint_left.mpr fun _ hp hq => (Set.mem_prod.mp hq).1 (Set.mem_prod.mp hp).1
    rw [snd_apply J ht, h, measure_union hd (hs.compl.prod ht)]
  have mismatch_eq {γ : Type} (s : Set γ) :
      mismatch s = (s ×ˢ sᶜ) ∪ (sᶜ ×ˢ s) := by
    ext p
    by_cases h₁ : p.1 ∈ s <;> by_cases h₂ : p.2 ∈ s <;>
      simp [mismatch, Set.mem_prod, h₁, h₂]
  have mismatch_meas {γ : Type} [MeasurableSpace γ] {s : Set γ} (hs : MeasurableSet s) :
      MeasurableSet (mismatch s) := by
    rw [mismatch_eq]
    exact (hs.prod hs.compl).union (hs.compl.prod hs)
  have parts (J : Label R (α × α)) {s : Set α} (hs : MeasurableSet s) :
      prob J (mismatch s) = prob J (s ×ˢ sᶜ) + prob J (sᶜ ×ˢ s) ∧
      prob J (s ×ˢ sᶜ) ≤ prob J (mismatch s) ∧
      prob J (sᶜ ×ˢ s) ≤ prob J (mismatch s) := by
    have hd : Disjoint (s ×ˢ sᶜ) (sᶜ ×ˢ s) :=
      Set.disjoint_left.mpr fun _ hp hq => (Set.mem_prod.mp hq).1 (Set.mem_prod.mp hp).1
    rw [mismatch_eq]
    exact ⟨measure_union hd (hs.compl.prod hs), measure_mono Set.subset_union_left,
      measure_mono Set.subset_union_right⟩
  have direction (J : Label R (α × α)) {s : Set α} (hs : MeasurableSet s) :
      prob J.fst s ≤ prob J.snd s + prob J (s ×ˢ sᶜ) ∧
      prob J.snd s ≤ prob J.fst s + prob J (sᶜ ×ˢ s) := by
    rw [row J hs hs, col J hs hs]
    constructor
    · calc
        prob J (s ×ˢ s) + prob J (s ×ˢ sᶜ) ≤
            prob J (s ×ˢ s) + prob J (s ×ˢ sᶜ) + prob J (sᶜ ×ˢ s) :=
          le_add_of_nonneg_right zero_le
        _ = prob J (s ×ˢ s) + prob J (sᶜ ×ˢ s) + prob J (s ×ˢ sᶜ) := by ac_rfl
    · calc
        prob J (s ×ˢ s) + prob J (sᶜ ×ˢ s) ≤
            prob J (s ×ˢ s) + prob J (sᶜ ×ˢ s) + prob J (s ×ˢ sᶜ) :=
          le_add_of_nonneg_right zero_le
        _ = prob J (s ×ˢ s) + prob J (s ×ˢ sᶜ) + prob J (sᶜ ×ˢ s) := by ac_rfl
  have real_bounds (J : Label R (α × α)) {s : Set α} (hs : MeasurableSet s) :
      gap J s ≤ (prob J (mismatch s)).toReal ∧ gap J s ≤ 1 ∧
      (prob J (mismatch s)).toReal ≤ 1 := by
    have h₁ := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨finite J.snd s, finite J (s ×ˢ sᶜ)⟩) (direction J hs).1
    have h₂ := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨finite J.fst s, finite J (sᶜ ×ˢ s)⟩) (direction J hs).2
    rw [ENNReal.toReal_add (finite J.snd s) (finite J (s ×ˢ sᶜ))] at h₁
    rw [ENNReal.toReal_add (finite J.fst s) (finite J (sᶜ ×ˢ s))] at h₂
    have h₃ := ENNReal.toReal_mono (finite J (mismatch s)) (parts J hs).2.1
    have h₄ := ENNReal.toReal_mono (finite J (mismatch s)) (parts J hs).2.2
    have hgap : gap J s ≤ (prob J (mismatch s)).toReal := by
      change |(prob J.fst s).toReal - (prob J.snd s).toReal| ≤ (prob J (mismatch s)).toReal
      exact abs_le.mpr ⟨by linarith only [h₂, h₄], by linarith only [h₁, h₃]⟩
    have hone : (prob J (mismatch s)).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (upper J (mismatch s))
    exact ⟨hgap, hgap.trans hone, hone⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J s t hs ht
    have hfst := fst_apply J hs
    have hsnd := snd_apply J ht
    refine ⟨hfst, hsnd, ?_, ?_⟩
    · exact (measure_mono (μ := prob J) (Set.prod_mono_right (Set.subset_univ t))).trans_eq hfst.symm
    · exact (measure_mono (μ := prob J) (Set.prod_mono_left (Set.subset_univ s))).trans_eq hsnd.symm
  · intro _ J s t hs ht
    have hinter : (s ×ˢ (Set.univ : Set α)) ∩ ((Set.univ : Set α) ×ˢ t) = s ×ˢ t := by
      ext p
      simp [Set.mem_prod]
    have h := measure_union_add_inter (μ := prob J) (s ×ˢ (Set.univ : Set α))
      (MeasurableSet.univ.prod ht)
    rw [hinter] at h
    have hu := upper J ((s ×ˢ (Set.univ : Set α)) ∪ ((Set.univ : Set α) ×ˢ t))
    refine ⟨?_, hu⟩
    calc
      prob J.fst s + prob J.snd t =
          prob J ((s ×ˢ Set.univ) ∪ (Set.univ ×ˢ t)) + prob J (s ×ˢ t) :=
        ((congrArg₂ (· + ·) (fst_apply J hs) (snd_apply J ht)).trans h.symm)
      _ ≤ 1 + prob J (s ×ˢ t) := add_le_add hu le_rfl
      _ = prob J (s ×ˢ t) + 1 := add_comm _ _
  · intro J s hs
    exact direction J hs
  · intro J s hs
    exact parts J hs
  · intro _ J s hs
    exact real_bounds J hs
  · intro _ J
    let F : {s : Set α // MeasurableSet s} → ℝ := fun s => gap J s.1
    letI : Nonempty {s : Set α // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    have hF (s : {s : Set α // MeasurableSet s}) : F s ≤ 1 :=
      (real_bounds J s.2).2.1
    have hb : BddAbove (Set.range F) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact hF s
    refine ⟨ciSup_le hF, ?_, ?_⟩
    · intro s hs
      exact le_ciSup hb ⟨s, hs⟩
    · intro ε hε
      change (⨆ s, F s) ≤ ε
      exact ciSup_le fun s => (real_bounds J s.2).1.trans (hε s.2)
  · intro J s hs
    have hfst : prob (J.map Prod.swap).fst = prob J.snd :=
      (prob_map_comp J measurable_swap measurable_fst).trans
        (prob_map J measurable_snd).symm
    have hsnd : prob (J.map Prod.swap).snd = prob J.fst :=
      (prob_map_comp J measurable_swap measurable_snd).trans
        (prob_map J measurable_fst).symm
    have hpre : Prod.swap ⁻¹' mismatch s = mismatch s := by
      ext p
      change ((p.2 ∈ s) ≠ (p.1 ∈ s)) ↔ ((p.1 ∈ s) ≠ (p.2 ∈ s))
      exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
    have hside : Prod.swap ⁻¹' (s ×ˢ sᶜ) = sᶜ ×ˢ s := by
      ext p
      change (p.2 ∈ s ∧ p.1 ∉ s) ↔ (p.1 ∉ s ∧ p.2 ∈ s)
      exact and_comm
    exact ⟨congrArg (fun μ : Measure α => μ s) hfst,
      congrArg (fun μ : Measure α => μ s) hsnd,
      (prob_map_apply J measurable_swap (mismatch_meas hs)).trans (congrArg (prob J) hpre),
      (prob_map_apply J measurable_swap (hs.prod hs.compl)).trans (congrArg (prob J) hside)⟩
  · intro J φ hφ t ht
    have hm : Measurable (Prod.map φ φ) := hφ.prodMap hφ
    have hfst : prob (J.map (Prod.map φ φ)).fst = prob (J.fst.map φ) :=
      (prob_map_comp J hm measurable_fst).trans (prob_map_comp J measurable_fst hφ).symm
    have hsnd : prob (J.map (Prod.map φ φ)).snd = prob (J.snd.map φ) :=
      (prob_map_comp J hm measurable_snd).trans (prob_map_comp J measurable_snd hφ).symm
    exact ⟨congrArg (fun μ : Measure β => μ t) hfst,
      congrArg (fun μ : Measure β => μ t) hsnd, prob_map_apply J hm (mismatch_meas ht)⟩
  · intro _ J s hs
    change (prob J (mismatch s) = 0 →
      prob J.fst s = prob J.snd s ∧ prob J (s ×ˢ sᶜ) = 0 ∧ prob J (sᶜ ×ˢ s) = 0) ∧
      (prob J.fst s = 1 → prob J.snd s = 0 → prob J (mismatch s) = 1)
    obtain ⟨h₁, h₂⟩ := direction J hs
    obtain ⟨_, h₃, h₄⟩ := parts J hs
    constructor
    · intro h
      rw [h] at h₃ h₄
      have hz₁ := le_antisymm h₃ zero_le
      have hz₂ := le_antisymm h₄ zero_le
      rw [hz₁, add_zero] at h₁
      rw [hz₂, add_zero] at h₂
      exact ⟨le_antisymm h₁ h₂, hz₁, hz₂⟩
    · intro hfst hsnd
      rw [hfst, hsnd, zero_add] at h₁
      exact le_antisymm (upper J _) (h₁.trans h₃)
  · intro J s t _ _
    have hcombine (op : Prop → Prop → Prop) :
        {p : α × α | op (p.1 ∈ s) (p.1 ∈ t) ≠ op (p.2 ∈ s) (p.2 ∈ t)} ⊆
          mismatch s ∪ mismatch t := by
      intro p hp
      change op (p.1 ∈ s) (p.1 ∈ t) ≠ op (p.2 ∈ s) (p.2 ∈ t) at hp
      change ((p.1 ∈ s) ≠ (p.2 ∈ s)) ∨ ((p.1 ∈ t) ≠ (p.2 ∈ t))
      by_cases h₁ : (p.1 ∈ s) = (p.2 ∈ s)
      · by_cases h₂ : (p.1 ∈ t) = (p.2 ∈ t)
        · exact False.elim (hp (congrArg₂ op h₁ h₂))
        · exact Or.inr h₂
      · exact Or.inl h₁
    exact ⟨(measure_mono (μ := prob J) (hcombine Or)).trans (measure_union_le _ _),
      (measure_mono (μ := prob J) (hcombine And)).trans (measure_union_le _ _)⟩
  · intro J s t hs ht
    refine ⟨?_, row J hs ht, col J hs ht⟩
    calc
      prob J (s ×ˢ t) + prob J (sᶜ ×ˢ tᶜ) + prob J (s ×ˢ tᶜ) + prob J (sᶜ ×ˢ t) =
          (prob J (s ×ˢ t) + prob J (s ×ˢ tᶜ)) +
            (prob J (sᶜ ×ˢ t) + prob J (sᶜ ×ˢ tᶜ)) := by ac_rfl
      _ = prob J.fst s + prob J.fst sᶜ := by rw [← row J hs ht, ← row J hs.compl ht]
      _ = prob J.fst Set.univ := measure_add_measure_compl hs
      _ = prob J Set.univ := by
        simpa only [Set.univ_prod_univ] using fst_apply J MeasurableSet.univ
  · intro J g hg hg₁ hg₂
    have hfst : integral (prob J.fst) g = integral (prob J) (fun p => g p.1) := by
      change integral (prob (J.map Prod.fst)) g = _
      rw [prob_map J measurable_fst]
      exact integral_map_of_stronglyMeasurable measurable_fst hg.stronglyMeasurable
    have hsnd : integral (prob J.snd) g = integral (prob J) (fun p => g p.2) := by
      change integral (prob (J.map Prod.snd)) g = _
      rw [prob_map J measurable_snd]
      exact integral_map_of_stronglyMeasurable measurable_snd hg.stronglyMeasurable
    refine ⟨hfst, hsnd, ?_⟩
    change integral (prob J) (fun p => g p.1 - g p.2) =
      integral (prob J.fst) g - integral (prob J.snd) g
    rw [hfst, hsnd]
    exact integral_sub hg₁ hg₂
