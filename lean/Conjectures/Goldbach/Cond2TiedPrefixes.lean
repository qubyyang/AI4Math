import Mathlib

theorem Conjectures.Goldbach.Cond2TiedPrefixes : (∀ (I : Type) (s : Finset I) (x : I → ℝ) (y : ℕ → ℝ),
  (∀ i ∈ s, 0 < x i) → (∀ j, 0 ≤ y j) → Antitone y →
  (∀ u ⊆ s, (∀ i ∈ u, ∀ j ∈ s, x j = x i → j ∈ u) →
    ∏ i ∈ u, x i ≤ ∏ j ∈ Finset.range u.card, y j) →
  ∀ v ⊆ s, ∏ i ∈ v, x i ≤ ∏ j ∈ Finset.range v.card, y j) := by
  classical
  intro I s x y hx hy hanti hbound v hv
  have hs := hbound s (Finset.Subset.refl s) (fun _ _ _ hj _ => hj)
  by_cases hcard : s.card ≤ v.card
  · rw [Finset.eq_of_subset_of_card_le hv hcard]
    exact hs
  let c := y v.card
  have hc : 0 < c := by
    refine lt_of_le_of_ne (hy v.card) ?_
    intro he
    have hz : (∏ j ∈ Finset.range s.card, y j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_not_ge hcard)) he.symm
    exact (lt_of_lt_of_le (Finset.prod_pos hx) hs).ne hz.symm
  have compare (α : Type) (f : α → ℝ) (a b : Finset α)
      (hn : ∀ i ∈ a, 0 ≤ f i) (hout : ∀ i ∈ a, i ∉ b → f i ≤ c)
      (hin : ∀ i ∈ b, c ≤ f i) :
      (∏ i ∈ a, f i) / c ^ a.card ≤ (∏ i ∈ b, f i) / c ^ b.card := by
    have hp : (∏ i ∈ a, f i / c) ≤ ∏ i ∈ b, f i / c := by
      calc
        _ ≤ ∏ i ∈ a ∩ b, f i / c := by
          refine Finset.prod_le_prod_of_subset_of_le_one₀ Finset.inter_subset_left
            (fun i hi => div_nonneg (hn i hi) hc.le) ?_
          intro i hi h
          exact (div_le_one₀ hc).mpr (hout i hi (fun hb => h (Finset.mem_inter.mpr ⟨hi, hb⟩)))
        _ ≤ ∏ i ∈ b, f i / c := by
          refine Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
            (fun i hi => div_nonneg (hn i (Finset.mem_inter.mp hi).1) hc.le) ?_
          exact fun i hi _ => (one_le_div₀ hc).mpr (hin i hi)
    simpa only [Finset.prod_div_distrib, Finset.prod_const] using hp
  let u := s.filter (fun i => c ≤ x i)
  have hu := hbound u (Finset.filter_subset _ _) (by
    intro i hi j hj hji
    exact Finset.mem_filter.mpr ⟨hj, hji.symm ▸ (Finset.mem_filter.mp hi).2⟩)
  apply (div_le_div_iff_of_pos_right (pow_pos hc v.card)).mp
  calc
    _ ≤ (∏ i ∈ u, x i) / c ^ u.card := by
      refine compare I x v u (fun i hi => (hx i (hv hi)).le) ?_
        (fun i hi => (Finset.mem_filter.mp hi).2)
      intro i hi h
      exact le_of_not_ge (fun hge => h (Finset.mem_filter.mpr ⟨hv hi, hge⟩))
    _ ≤ (∏ j ∈ Finset.range u.card, y j) / c ^ u.card :=
      (div_le_div_iff_of_pos_right (pow_pos hc u.card)).mpr hu
    _ ≤ (∏ j ∈ Finset.range v.card, y j) / c ^ v.card := by
      simpa only [Finset.card_range] using
        compare ℕ y (Finset.range u.card) (Finset.range v.card) (fun j _ => hy j)
          (fun j _ hj => hanti (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))))
          (fun j hj => hanti (Finset.mem_range.mp hj).le)
