import Mathlib.GroupTheory.OrderOfElement

theorem Conjectures.LanglandsBridges.DanusParabolicLatticeLift : (by
  classical
  exact
    ∀ (M D I : Type) [AddCommGroup M] [AddCommGroup D]
      (π : M →+ D) (α : I → M →+ ℤ) (β : I → D →+ ℤ),
      (π.range).index ≠ 0 →
      (∀ i, (α i = 0) ∨ α i = (β i).comp π) →
      (∀ i, β i ≠ 0 → α i ≠ 0) →
      ∀ x : D, (∃ i, β i x < 0) →
        ∃ (n : ℕ) (y : M), 0 < n ∧ π y = n • x ∧
          (∃ i, α i y < 0) ∧
          ∀ i, α i ≠ 0 → (α i y < 0 ↔ β i x < 0) ∧ (α i y = 0 ↔ β i x = 0)) := by
  intro M D I _ _ π α β hindex hcomp hnonzero x hx
  let n := π.range.index
  have hn : 0 < n := Nat.pos_of_ne_zero hindex
  have hnInt : 0 < (n : ℤ) := Int.natCast_pos.mpr hn
  obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.mp (AddSubgroup.nsmul_index_mem π.range x)
  have hscale (i : I) (hi : α i ≠ 0) : α i y = (n : ℤ) * β i x := by
    have heq := (hcomp i).resolve_left hi
    rw [heq, AddMonoidHom.comp_apply, hy, map_nsmul, Int.nsmul_eq_mul]
  have hsigns (i : I) (hi : α i ≠ 0) :
      (α i y < 0 ↔ β i x < 0) ∧ (α i y = 0 ↔ β i x = 0) := by
    rw [hscale i hi]
    exact ⟨⟨fun h => neg_of_mul_neg_right h hnInt.le, mul_neg_of_pos_of_neg hnInt⟩,
      mul_eq_zero_iff_left (ne_of_gt hnInt)⟩
  obtain ⟨i, hi⟩ := hx
  have hβ : β i ≠ 0 := by
    intro hzero
    rw [hzero, AddMonoidHom.zero_apply] at hi
    exact (lt_irrefl (0 : ℤ)) hi
  exact ⟨n, y, hn, hy, ⟨i, (hsigns i (hnonzero i hβ)).1.mpr hi⟩, hsigns⟩
