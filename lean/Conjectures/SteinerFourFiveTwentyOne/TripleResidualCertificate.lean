import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.TripleResidualCertificate : (∀ (α : Type) [DecidableEq α] (P : Finset (Finset α)) (x y z : α), x ≠ y → x ≠ z → y ≠ z → (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∀ D ∈ (P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B).image (fun B => ((B.erase x).erase y).erase z), D.card = 2 ∧ x ∉ D ∧ y ∉ D ∧ z ∉ D) ∧ (∀ D ∈ (P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B).image (fun B => ((B.erase x).erase y).erase z), ∀ E ∈ (P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B).image (fun B => ((B.erase x).erase y).erase z), D ≠ E → (D ∩ E).card = 0) ∧ ((P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B).image (fun B => ((B.erase x).erase y).erase z)).card = (P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B).card ∧ (∀ Q : Finset α, Q.card = 1 → x ∉ Q → y ∉ Q → z ∉ Q → (((P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B).image (fun B => ((B.erase x).erase y).erase z)).filter fun D => Q ⊆ D).card ≤ 1)) := by
  intro α _ P x y z hxy hxz hyz hcard hinter
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨B, hB, rfl⟩
    rcases Finset.mem_filter.mp hB with ⟨hBP, hxB, hyB, hzB⟩
    have hy1 : y ∈ B.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyB⟩
    have hz1 : z ∈ (B.erase x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, hzB⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hz1, Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem hxB, hcard B hBP]
    · simp
    · simp
    · simp
  · intro D hD E hE hDE
    rcases Finset.mem_image.mp hD with ⟨B, hB, rfl⟩
    rcases Finset.mem_image.mp hE with ⟨C, hC, rfl⟩
    rcases Finset.mem_filter.mp hB with ⟨hBP, hxB, hyB, hzB⟩
    rcases Finset.mem_filter.mp hC with ⟨hCP, hxC, hyC, hzC⟩
    have hBC : B ≠ C := by
      intro h
      apply hDE
      simp [h]
    have hle : (B ∩ C).card ≤ 3 := hinter B hBP C hCP hBC
    have hEq : (((B.erase x).erase y).erase z) ∩ (((C.erase x).erase y).erase z) = (((B ∩ C).erase x).erase y).erase z := by
      ext a
      simp [Finset.mem_inter, Finset.mem_erase]
      tauto
    rw [hEq]
    have hxBC : x ∈ B ∩ C := Finset.mem_inter.mpr ⟨hxB, hxC⟩
    have hyBC : y ∈ (B ∩ C).erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_inter.mpr ⟨hyB, hyC⟩⟩
    have hzBC : z ∈ ((B ∩ C).erase x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_inter.mpr ⟨hzB, hzC⟩⟩⟩
    rw [Finset.card_erase_of_mem hzBC, Finset.card_erase_of_mem hyBC, Finset.card_erase_of_mem hxBC]
    omega
  · apply Finset.card_image_of_injOn
    intro B hB C hC hEq
    rcases Finset.mem_filter.mp hB with ⟨_, hxB, hyB, hzB⟩
    rcases Finset.mem_filter.mp hC with ⟨_, hxC, hyC, hzC⟩
    ext a
    by_cases hax : a = x
    · subst hax; simp [hxB, hxC]
    · by_cases hay : a = y
      · subst hay; simp [hyB, hyC]
      · by_cases haz : a = z
        · subst haz; simp [hzB, hzC]
        · have := Finset.ext_iff.mp hEq a
          simp [Finset.mem_erase, hax, hay, haz] at this
          exact this
  · intro Q hQ _ _ _
    apply Finset.card_le_one.mpr
    intro D hD E hE
    rcases Finset.mem_filter.mp hD with ⟨hDR, hQD⟩
    rcases Finset.mem_filter.mp hE with ⟨hER, hQE⟩
    by_contra hDE
    have hzero : (D ∩ E).card = 0 := by
      rcases Finset.mem_image.mp hDR with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hER with ⟨C, hC, rfl⟩
      rcases Finset.mem_filter.mp hB with ⟨hBP, hxB, hyB, hzB⟩
      rcases Finset.mem_filter.mp hC with ⟨hCP, hxC, hyC, hzC⟩
      have hBC : B ≠ C := by
        intro h
        apply hDE
        simp [h]
      have hle : (B ∩ C).card ≤ 3 := hinter B hBP C hCP hBC
      have hEq : (((B.erase x).erase y).erase z) ∩ (((C.erase x).erase y).erase z) = (((B ∩ C).erase x).erase y).erase z := by
        ext a
        simp [Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [hEq]
      have hxBC : x ∈ B ∩ C := Finset.mem_inter.mpr ⟨hxB, hxC⟩
      have hyBC : y ∈ (B ∩ C).erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_inter.mpr ⟨hyB, hyC⟩⟩
      have hzBC : z ∈ ((B ∩ C).erase x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_inter.mpr ⟨hzB, hzC⟩⟩⟩
      rw [Finset.card_erase_of_mem hzBC, Finset.card_erase_of_mem hyBC, Finset.card_erase_of_mem hxBC]
      omega
    have hsub : Q ⊆ D ∩ E := Finset.subset_inter hQD hQE
    have hcard_le : Q.card ≤ (D ∩ E).card := Finset.card_le_card hsub
    omega
