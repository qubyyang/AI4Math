import Mathlib

open Finset

theorem Conjectures.Erdos.Hgt2TwoClassPacking : (∀ (V : Type) [DecidableEq V] (A B : Finset V) (k l : ℕ) (c : ℕ → ℕ → ℝ),
  Disjoint A B → k ≤ A.card → l ≤ B.card → 1 ≤ k+l →
  (∀ i j, 0 ≤ c i j) →
  let H := (A ∪ B).powerset.filter (fun E => (E ∩ A).card = k ∧ (E ∩ B).card = l)
  let ok := fun z : Finset V → ℝ =>
    (∀ E ∈ H, 0 ≤ z E) ∧ (∀ T ⊆ A ∪ B, T.Nonempty →
      (∑ E ∈ H with T ⊆ E, z E) ≤ c (T ∩ A).card (T ∩ B).card)
  ∃ (i j : ℕ) (t : ℝ), i ≤ k ∧ j ≤ l ∧ 1 ≤ i+j ∧ ok (fun _ => t) ∧
    (H.card:ℝ) * t * Nat.choose k i * Nat.choose l j =
      c i j * Nat.choose A.card i * Nat.choose B.card j ∧
    ∀ z, ok z → (∑ E ∈ H, z E) ≤ H.card * t) := by
  intro V inst A B k l c hAB hk hl hkl hc H ok
  let F (S : Finset V) (a b : ℕ) :=
    S.powerset.filter (fun X => (X ∩ A).card = a ∧ (X ∩ B).card = b)
  have splitSet (X : Finset V) (hX : X ⊆ A ∪ B) : X ∩ A ∪ X ∩ B = X := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hX]
  have joinSet (X Y : Finset V) (hx : X ⊆ A) (hy : Y ⊆ B) :
      (X ∪ Y) ∩ A = X ∧ (X ∪ Y) ∩ B = Y := by
    have hxb := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hx hAB)
    have hya := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hy hAB.symm)
    simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx,
      Finset.inter_eq_left.mpr hy, hxb, hya, union_empty, empty_union, and_self]
  have count (S T : Finset V) (a b : ℕ) (hs : S ⊆ A ∪ B) (ht : T ⊆ S)
      (ha : (T ∩ A).card ≤ a) (hb : (T ∩ B).card ≤ b) :
      ((F S a b).filter (T ⊆ ·)).card =
        Nat.choose ((S ∩ A).card - (T ∩ A).card) (a - (T ∩ A).card) *
        Nat.choose ((S ∩ B).card - (T ∩ B).card) (b - (T ∩ B).card) := by
    rw [← card_filter_powersetCard_subset (T ∩ A) (S ∩ A) a
          (inter_subset_inter_right ht) ha,
        ← card_filter_powersetCard_subset (T ∩ B) (S ∩ B) b
          (inter_subset_inter_right ht) hb, ← card_product]
    refine card_bij' (fun X _ => (X ∩ A, X ∩ B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro X hX
      simp only [F, mem_filter, mem_powerset, mem_product, mem_powersetCard] at hX ⊢
      rcases hX with ⟨⟨hxs, hxa, hxb⟩, htx⟩
      exact ⟨⟨⟨inter_subset_inter_right hxs, hxa⟩, inter_subset_inter_right htx⟩,
        ⟨⟨inter_subset_inter_right hxs, hxb⟩, inter_subset_inter_right htx⟩⟩
    · rintro ⟨X, Y⟩ hp
      simp only [F, mem_filter, mem_powerset, mem_product, mem_powersetCard] at hp ⊢
      rcases hp with ⟨⟨⟨hx, hxa⟩, htx⟩, ⟨⟨hy, hyb⟩, hty⟩⟩
      obtain ⟨ex, ey⟩ := joinSet X Y (hx.trans inter_subset_right) (hy.trans inter_subset_right)
      refine ⟨⟨union_subset (hx.trans inter_subset_left) (hy.trans inter_subset_left),
        by rw [ex, hxa], by rw [ey, hyb]⟩, ?_⟩
      exact (splitSet T (ht.trans hs)) ▸ union_subset_union htx hty
    · intro X hX
      exact splitSet X ((mem_powerset.mp (mem_filter.mp (mem_filter.mp hX).1).1).trans hs)
    · rintro ⟨X, Y⟩ hp
      simp only [mem_product, mem_filter, mem_powersetCard] at hp
      obtain ⟨ex, ey⟩ := joinSet X Y (hp.1.1.1.trans inter_subset_right)
        (hp.2.1.1.trans inter_subset_right)
      exact Prod.ext ex ey
  have total (S : Finset V) (a b : ℕ) (hs : S ⊆ A ∪ B) :
      (F S a b).card = Nat.choose (S ∩ A).card a * Nat.choose (S ∩ B).card b := by
    simpa using count S ∅ a b hs (empty_subset _) (by simp) (by simp)
  let degree (a b : ℕ) : ℝ :=
    ↑(Nat.choose (A.card - a) (k - a) * Nat.choose (B.card - b) (l - b))
  have degreePos (a b : ℕ) (ha : a ≤ k) (hb : b ≤ l) : 0 < degree a b := by
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos (Nat.sub_le_sub_right hk a))
      (Nat.choose_pos (Nat.sub_le_sub_right hl b)))
  have load (T : Finset V) (ht : T ⊆ A ∪ B) (ha : (T ∩ A).card ≤ k)
      (hb : (T ∩ B).card ≤ l) (u : ℝ) :
      (∑ _E ∈ H with T ⊆ _E, u) = degree (T ∩ A).card (T ∩ B).card * u := by
    have h := count (A ∪ B) T k l (by exact fun _ h => h) ht ha hb
    rw [union_inter_cancel_left, union_inter_cancel_right] at h
    change (∑ _E ∈ F (A ∪ B) k l with T ⊆ _E, u) = _
    rw [sum_const, nsmul_eq_mul, h]
  let types := ((range (k + 1)) ×ˢ (range (l + 1))).filter
    (fun p => 1 ≤ p.1 + p.2)
  have memTypes (a b : ℕ) : (a, b) ∈ types ↔ a ≤ k ∧ b ≤ l ∧ 1 ≤ a + b := by
    simp only [types, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc]
  let ratio (p : ℕ × ℕ) := c p.1 p.2 / degree p.1 p.2
  obtain ⟨⟨i, j⟩, hij, hmin⟩ := exists_min_image types ratio
    ⟨(k, l), (memTypes k l).mpr ⟨le_rfl, le_rfl, hkl⟩⟩
  obtain ⟨hi, hj, hne⟩ := (memTypes i j).mp hij
  let t := ratio (i, j)
  have hd := degreePos i j hi hj
  have tight : degree i j * t = c i j := mul_div_cancel₀ _ hd.ne'
  have feasible : ok (fun _ => t) := by
    refine ⟨fun _ _ => div_nonneg (hc i j) hd.le, ?_⟩
    intro T ht hT
    by_cases h : (H.filter (T ⊆ ·)).Nonempty
    · obtain ⟨E, he⟩ := h
      obtain ⟨heH, hte⟩ := mem_filter.mp he
      obtain ⟨hea, heb⟩ := (mem_filter.mp heH).2
      have ha : (T ∩ A).card ≤ k :=
        (card_le_card (inter_subset_inter_right (u := A) hte)).trans_eq hea
      have hb : (T ∩ B).card ≤ l :=
        (card_le_card (inter_subset_inter_right (u := B) hte)).trans_eq heb
      have hp : 1 ≤ (T ∩ A).card + (T ∩ B).card := by
        have hcard := card_le_card (show T ⊆ T ∩ A ∪ T ∩ B from
          (splitSet T ht).symm.subset)
        exact (card_pos.mpr hT).trans_le (hcard.trans (card_union_le _ _))
      rw [load T ht ha hb t, mul_comm]
      exact (le_div_iff₀ (degreePos _ _ ha hb)).mp
        (hmin (_, _) ((memTypes _ _).mpr ⟨ha, hb, hp⟩))
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact hc _ _
  let tests := F (A ∪ B) i j
  have testInfo (T : Finset V) (ht : T ∈ tests) :
      T ⊆ A ∪ B ∧ (T ∩ A).card = i ∧ (T ∩ B).card = j := by
    exact ⟨mem_powerset.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  have incidences (z : Finset V → ℝ) :
      (∑ E ∈ H, z E) * Nat.choose k i * Nat.choose l j =
        ∑ T ∈ tests, ∑ E ∈ H with T ⊆ E, z E := by
    calc
      _ = ∑ E ∈ H, ∑ _T ∈ tests with _T ⊆ E, z E := by
        rw [sum_mul, sum_mul]
        refine sum_congr rfl ?_
        intro E he
        obtain ⟨heU, hea, heb⟩ := mem_filter.mp he
        have hs := mem_powerset.mp heU
        have eq : tests.filter (· ⊆ E) = F E i j := by
          ext T
          simp only [tests, F, mem_filter, mem_powerset]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hs, h.2⟩, h.1⟩⟩
        rw [sum_const, nsmul_eq_mul, eq, total E i j hs, hea, heb, Nat.cast_mul]
        ac_rfl
      _ = _ := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
  have testsCard : tests.card = Nat.choose A.card i * Nat.choose B.card j := by
    simpa only [union_inter_cancel_left, union_inter_cancel_right] using
      total (A ∪ B) i j (fun _ h => h)
  have eqCap : (∑ _T ∈ tests, c i j) =
      c i j * Nat.choose A.card i * Nat.choose B.card j := by
    rw [sum_const, nsmul_eq_mul, testsCard, Nat.cast_mul]
    ac_rfl
  have equality : (H.card : ℝ) * t * Nat.choose k i * Nat.choose l j =
      c i j * Nat.choose A.card i * Nat.choose B.card j := by
    have hu := incidences (fun _ => t)
    rw [sum_const, nsmul_eq_mul] at hu
    rw [hu, ← eqCap]
    refine sum_congr rfl ?_
    intro T ht
    obtain ⟨hs, ha, hb⟩ := testInfo T ht
    rw [load T hs (ha.trans_le hi) (hb.trans_le hj) t, ha, hb, tight]
  refine ⟨i, j, t, hi, hj, hne, feasible, equality, ?_⟩
  intro z hz
  have pi : (0 : ℝ) < Nat.choose k i := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have pj : (0 : ℝ) < Nat.choose l j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  apply le_of_mul_le_mul_right _ pi
  apply le_of_mul_le_mul_right _ pj
  rw [equality, incidences, ← eqCap]
  refine sum_le_sum ?_
  intro T ht
  obtain ⟨hs, ha, hb⟩ := testInfo T ht
  have hn : T.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty] at ha hb
    simp at ha hb
    omega
  simpa only [ha, hb] using hz.2 T hs hn
