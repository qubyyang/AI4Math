import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.PairResidualCertificate : (∀ (α : Type) [DecidableEq α] (P : Finset (Finset α)) (x y : α), x ≠ y → (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∀ D ∈ (P.filter fun B => x ∈ B ∧ y ∈ B).image (fun B => (B.erase x).erase y), D.card = 3 ∧ x ∉ D ∧ y ∉ D) ∧ (∀ D ∈ (P.filter fun B => x ∈ B ∧ y ∈ B).image (fun B => (B.erase x).erase y), ∀ E ∈ (P.filter fun B => x ∈ B ∧ y ∈ B).image (fun B => (B.erase x).erase y), D ≠ E → (D ∩ E).card ≤ 1) ∧ ((P.filter fun B => x ∈ B ∧ y ∈ B).image (fun B => (B.erase x).erase y)).card = (P.filter fun B => x ∈ B ∧ y ∈ B).card ∧ (∀ Q : Finset α, Q.card = 2 → x ∉ Q → y ∉ Q → (((P.filter fun B => x ∈ B ∧ y ∈ B).image (fun B => (B.erase x).erase y)).filter fun D => Q ⊆ D).card ≤ 1)) := by
  intro α _ P x y hxy hcard hinter
  have h_card : ∀ D ∈ (P.filter fun B => x ∈ B ∧ y ∈ B).image (fun B => (B.erase x).erase y),
      D.card = 3 ∧ x ∉ D ∧ y ∉ D := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨B, hB, rfl⟩
    rcases Finset.mem_filter.mp hB with ⟨hBP, hxB, hyB⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyB⟩),
        Finset.card_erase_of_mem hxB, hcard B hBP]
    · simp [hxy]
    · simp
  have h_inter : ∀ D ∈ (P.filter fun B => x ∈ B ∧ y ∈ B).image (fun B => (B.erase x).erase y),
      ∀ E ∈ (P.filter fun B => x ∈ B ∧ y ∈ B).image (fun B => (B.erase x).erase y),
      D ≠ E → (D ∩ E).card ≤ 1 := by
    intro D hD E hE hDE
    rcases Finset.mem_image.mp hD with ⟨B, hB, rfl⟩
    rcases Finset.mem_image.mp hE with ⟨C, hC, rfl⟩
    rcases Finset.mem_filter.mp hB with ⟨hBP, hxB, hyB⟩
    rcases Finset.mem_filter.mp hC with ⟨hCP, hxC, hyC⟩
    have hBC : B ≠ C := fun h => hDE (by subst h; rfl)
    have heq : ((B.erase x).erase y) ∩ ((C.erase x).erase y) = ((B ∩ C).erase x).erase y := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_inter.mpr ⟨hyB, hyC⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hxB, hxC⟩)]
    have := hinter B hBP C hCP hBC
    omega
  refine ⟨h_card, h_inter, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro B hB C hC hBC
    rcases Finset.mem_filter.mp hB with ⟨_, hxB, hyB⟩
    rcases Finset.mem_filter.mp hC with ⟨_, hxC, hyC⟩
    ext z
    by_cases hzx : z = x
    · subst hzx; exact ⟨fun _ => hxC, fun _ => hxB⟩
    · by_cases hzy : z = y
      · subst hzy; exact ⟨fun _ => hyC, fun _ => hyB⟩
      · have hz := congrArg (z ∈ ·) hBC
        simpa [Finset.mem_erase, hzx, hzy] using hz
  · intro Q hQ _ _
    refine Finset.card_le_one.mpr ?_
    intro D hD E hE
    rcases Finset.mem_filter.mp hD with ⟨hDmem, hQD⟩
    rcases Finset.mem_filter.mp hE with ⟨hEmem, hQE⟩
    by_contra hDE
    have hsub : Q ⊆ D ∩ E := Finset.subset_inter hQD hQE
    have hle1 : Q.card ≤ (D ∩ E).card := Finset.card_le_card hsub
    have hle2 : (D ∩ E).card ≤ 1 := h_inter D hDmem E hEmem hDE
    omega
