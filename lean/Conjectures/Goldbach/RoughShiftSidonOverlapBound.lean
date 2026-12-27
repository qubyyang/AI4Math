import Mathlib

theorem Conjectures.Goldbach.RoughShiftSidonOverlapBound : (∀ A B : Finset ℕ,
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a < b → c < d → b - a = d - c → a = c ∧ b = d) →
      (∑ a ∈ A, ∑ b ∈ A.erase a,
        ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card) ≤
        B.card * B.card) := by
  intro A B hA
  have huniq : ∀ uv ∈ B ×ˢ B,
      ∀ a ∈ A, ∀ b ∈ A.erase a, ∀ c ∈ A, ∀ d ∈ A.erase c,
        uv.1 + a = uv.2 + b → uv.1 + c = uv.2 + d → a = c ∧ b = d := by
    intro uv _ a ha b hb c hc d hd h1 h2
    have hbA : b ∈ A := Finset.mem_of_mem_erase hb
    have hdA : d ∈ A := Finset.mem_of_mem_erase hd
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have hcd : c ≠ d := (Finset.ne_of_mem_erase hd).symm
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hlt' : c < d := by omega
      have hdiff : b - a = d - c := by omega
      exact hA a ha b hbA c hc d hdA hlt hlt' hdiff
    · have hgt' : d < c := by omega
      have hdiff : a - b = c - d := by omega
      exact (hA b hbA a ha d hdA c hc hgt hgt' hdiff).symm
  have hle1 : ∀ uv ∈ B ×ˢ B,
      (∑ a ∈ A, ∑ b ∈ A.erase a, if uv.1 + a = uv.2 + b then 1 else 0) ≤ 1 := by
    intro uv huv
    by_cases h : ∃ a ∈ A, ∃ b ∈ A.erase a, uv.1 + a = uv.2 + b
    · rcases h with ⟨a₀, ha₀, b₀, hb₀, h₀⟩
      have hsum :
          (∑ a ∈ A, ∑ b ∈ A.erase a, if uv.1 + a = uv.2 + b then 1 else 0) =
          ∑ a ∈ A, if a = a₀ then 1 else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        by_cases ha_eq : a = a₀
        · subst ha_eq
          simp only [↓reduceIte]
          have : ∀ b ∈ A.erase a, (if uv.1 + a = uv.2 + b then 1 else 0) = if b = b₀ then 1 else 0 := by
            intro b hb
            by_cases hb_eq : b = b₀
            · subst hb_eq; simp [h₀]
            · simp only [hb_eq, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
              intro h'
              exact hb_eq (huniq uv huv a ha b hb a ha b₀ hb₀ h' h₀).2
          rw [Finset.sum_congr rfl this]
          simp [hb₀]
        · simp only [ha_eq, ↓reduceIte]
          refine Finset.sum_eq_zero fun b hb => ?_
          simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          intro h'
          exact ha_eq (huniq uv huv a ha b hb a₀ ha₀ b₀ hb₀ h' h₀).1
      rw [hsum]
      simp [ha₀]
    · push_neg at h
      have hzero : (∑ a ∈ A, ∑ b ∈ A.erase a, if uv.1 + a = uv.2 + b then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        refine Finset.sum_eq_zero fun b hb => ?_
        simp [h a ha b hb]
      omega
  calc
    (∑ a ∈ A, ∑ b ∈ A.erase a,
        ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card)
      = ∑ a ∈ A, ∑ b ∈ A.erase a, ∑ uv ∈ B ×ˢ B,
          if uv.1 + a = uv.2 + b then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.card_filter _ _
    _ = ∑ a ∈ A, ∑ uv ∈ B ×ˢ B, ∑ b ∈ A.erase a,
          if uv.1 + a = uv.2 + b then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ uv ∈ B ×ˢ B, ∑ a ∈ A, ∑ b ∈ A.erase a,
          if uv.1 + a = uv.2 + b then 1 else 0 := by
        exact Finset.sum_comm
    _ ≤ ∑ _uv ∈ B ×ˢ B, 1 := Finset.sum_le_sum hle1
    _ = (B ×ˢ B).card := by simp
    _ = B.card * B.card := Finset.card_product B B
