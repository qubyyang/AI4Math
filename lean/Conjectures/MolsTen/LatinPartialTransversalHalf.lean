import Mathlib.Data.Fintype.Card

theorem Conjectures.MolsTen.LatinPartialTransversalHalf : (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R : Finset ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → 2 * R.card ≤ Fintype.card ι → ∃ f : ι → ι, (∀ r₁ ∈ R, ∀ r₂ ∈ R, f r₁ = f r₂ → r₁ = r₂) ∧ (∀ r₁ ∈ R, ∀ r₂ ∈ R, X r₁ (f r₁) = X r₂ (f r₂) → r₁ = r₂)) := by
  intro ι _ _ X R hrow _ hsize
  induction R using Finset.induction_on with
  | empty =>
    exact ⟨id, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hsize
    obtain ⟨f, hf, hx⟩ := ih (by omega)
    let cols := s.image (fun r => X a (f r))
    let syms := s.image (fun r => X r (f r))
    have hcols : cols.card ≤ s.card := Finset.card_image_le
    have hsyms : syms.card ≤ s.card := Finset.card_image_le
    have hlt : (cols ∪ syms).card < (Finset.univ.image (X a)).card := by
      rw [Finset.card_image_of_injective _ (show Function.Injective (X a) from
        fun _ _ h => hrow a _ _ h), Finset.card_univ]
      have := Finset.card_union_le cols syms
      omega
    obtain ⟨y, hy, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    let g := fun r : ι => if r = a then c else f r
    have ga : g a = c := by simp [g]
    have gs (r : ι) (hr : r ∈ s) : g r = f r := by
      have hne : r ≠ a := fun e => ha (e ▸ hr)
      simp [g, hne]
    have extend (u : ι → ι)
        (hinj : ∀ r ∈ s, ∀ t ∈ s, u r = u t → r = t)
        (hne : ∀ r ∈ s, u r ≠ u a) :
        ∀ r ∈ insert a s, ∀ t ∈ insert a s, u r = u t → r = t := by
      intro r hr t ht he
      rcases Finset.mem_insert.mp hr with hra | hrs
      · rcases Finset.mem_insert.mp ht with hta | hts
        · exact hra.trans hta.symm
        · exact (hne t hts (he.symm.trans (congrArg u hra))).elim
      · rcases Finset.mem_insert.mp ht with hta | hts
        · exact (hne r hrs (he.trans (congrArg u hta))).elim
        · exact hinj r hrs t hts he
    refine ⟨g, extend g ?_ ?_, extend (fun r => X r (g r)) ?_ ?_⟩
    · intro r hr t ht
      rw [gs r hr, gs t ht]
      exact hf r hr t ht
    · intro r hr
      rw [gs r hr, ga]
      intro he
      exact fresh (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨r, hr, congrArg (X a) he⟩)))
    · intro r hr t ht
      change X r (g r) = X t (g t) → r = t
      rw [gs r hr, gs t ht]
      exact hx r hr t ht
    · intro r hr
      change X r (g r) ≠ X a (g a)
      rw [gs r hr, ga]
      intro he
      exact fresh (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨r, hr, he⟩)))
