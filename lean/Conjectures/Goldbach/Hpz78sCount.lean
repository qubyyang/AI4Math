import Mathlib

open scoped BigOperators

private theorem hpz78sFiberCount (U X T : Finset ℕ) (f : ℕ → ℕ)
    (hX : X ⊆ U) (hT : T ⊆ U) : (by
  classical
  exact
    (U.powerset.filter fun Y =>
      (Y ⊆ U ∧ ∀ i, (X.filter fun x => f x = i).card =
        (Y.filter fun x => f x = i).card) ∧ T ⊆ Y).card =
    ∏ i ∈ U.image f, if (T.filter fun x => f x = i).card ≤
      (X.filter fun x => f x = i).card then
        Nat.choose ((U.filter fun x => f x = i).card - (T.filter fun x => f x = i).card)
          ((X.filter fun x => f x = i).card - (T.filter fun x => f x = i).card) else 0) := by
  classical
  let fiber (Y : Finset ℕ) (i : ℕ) := Y.filter fun x => f x = i
  let I := U.image f
  let S := U.powerset.filter fun Y =>
    (Y ⊆ U ∧ ∀ i, (fiber X i).card = (fiber Y i).card) ∧ T ⊆ Y
  let F (i : ℕ) := ((fiber U i).powersetCard (fiber X i).card).filter (fiber T i ⊆ ·)
  let split (Y : Finset ℕ) : ∀ i ∈ I, Finset ℕ := fun i _ => fiber Y i
  let assemble (g : ∀ i ∈ I, Finset ℕ) := I.attach.biUnion fun i => g i.val i.property
  have hmem (g : ∀ i ∈ I, Finset ℕ) (x : ℕ) :
      x ∈ assemble g ↔ ∃ (i : ℕ) (hi : i ∈ I), x ∈ g i hi := by
    change x ∈ (I.attach.biUnion _) ↔ _
    constructor
    · intro hx
      obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hx
      exact ⟨i.val, i.property, h⟩
    · rintro ⟨i, hi, hx⟩
      exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hx⟩
  have hsel (g : ∀ i ∈ I, Finset ℕ) (hg : g ∈ I.pi F) (i : ℕ) (hi : i ∈ I) :
      (g i hi ⊆ fiber U i ∧ (g i hi).card = (fiber X i).card) ∧
        fiber T i ⊆ g i hi := by
    have h := Finset.mem_filter.mp (Finset.mem_pi.mp hg i hi)
    exact ⟨Finset.mem_powersetCard.mp h.1, h.2⟩
  have hassemble (g : ∀ i ∈ I, Finset ℕ) (hg : g ∈ I.pi F) (i : ℕ) (hi : i ∈ I) :
      fiber (assemble g) i = g i hi := by
    ext x
    change x ∈ (assemble g).filter (fun x => f x = i) ↔ _
    constructor
    · intro hx
      obtain ⟨hxg, hfi⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, hj, hxj⟩ := (hmem g x).mp hxg
      have hfj := (Finset.mem_filter.mp ((hsel g hg j hj).1.1 hxj)).2
      have hji : j = i := hfj.symm.trans hfi
      exact hji ▸ hxj
    · intro hx
      exact Finset.mem_filter.mpr
        ⟨(hmem g x).mpr ⟨i, hi, hx⟩, (Finset.mem_filter.mp ((hsel g hg i hi).1.1 hx)).2⟩
  have hempty (Y : Finset ℕ) (hY : Y ⊆ U) (i : ℕ) (hi : i ∉ I) : fiber Y i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxY, hfx⟩ := Finset.mem_filter.mp hx
    exact hi (Finset.mem_image.mpr ⟨x, hY hxY, hfx⟩)
  have hcard : S.card = (I.pi F).card := by
    refine Finset.card_nbij' split assemble ?_ ?_ ?_ ?_
    · intro Y hY
      obtain ⟨_, ⟨hYU, hEq⟩, hTY⟩ := Finset.mem_filter.mp hY
      exact Finset.mem_pi.mpr fun i _ => Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset_filter _ hYU, (hEq i).symm⟩,
          Finset.filter_subset_filter _ hTY⟩
    · intro g hg
      have hU : assemble g ⊆ U := by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := (hmem g x).mp hx
        exact (Finset.mem_filter.mp ((hsel g hg i hi).1.1 hxi)).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU, ⟨hU, ?_⟩, ?_⟩
      · intro i
        by_cases hi : i ∈ I
        · rw [hassemble g hg i hi]
          exact (hsel g hg i hi).1.2.symm
        · rw [hempty X hX i hi, hempty _ hU i hi]
      · intro x hx
        have hi : f x ∈ I := Finset.mem_image.mpr ⟨x, hT hx, rfl⟩
        exact (hmem g x).mpr ⟨f x, hi, (hsel g hg (f x) hi).2 (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
    · intro Y hY
      have hYU := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
      change assemble (split Y) = Y
      ext x
      rw [hmem]
      constructor
      · rintro ⟨i, _, hx⟩
        exact (Finset.mem_filter.mp hx).1
      · intro hx
        exact ⟨f x, Finset.mem_image.mpr ⟨x, hYU hx, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    · intro g hg
      change split (assemble g) = g
      funext i hi
      exact hassemble g hg i hi
  change S.card = ∏ i ∈ I, if (fiber T i).card ≤ (fiber X i).card then
    Nat.choose ((fiber U i).card - (fiber T i).card) ((fiber X i).card - (fiber T i).card) else 0
  rw [hcard, Finset.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : (fiber T i).card ≤ (fiber X i).card
  · rw [ite_eq_left hi]
    exact Finset.card_filter_powersetCard_subset _ _ _ (Finset.filter_subset_filter _ hT) hi
  · rw [ite_eq_right hi]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Y hY
    obtain ⟨hYX, hTY⟩ := Finset.mem_filter.mp hY
    exact hi ((Finset.card_le_card hTY).trans_eq (Finset.mem_powersetCard.mp hYX).2)

private theorem hpz78sKernel (S : Finset ℕ) (k : ℕ) :
    (∑ T ∈ S.powerset.filter (fun T => k ≤ T.card),
      (-1 : ℤ) ^ (T.card - k) * ((Nat.choose T.card k : ℕ) : ℤ)) =
      if S.card = k then 1 else 0 := by
  classical
  by_cases hkn : k ≤ S.card
  · let n := S.card
    let term (j : ℕ) : ℤ := (-1 : ℤ) ^ (j - k) * (Nat.choose j k : ℤ)
    let base (j : ℕ) : ℤ := (-1 : ℤ) ^ j * (Nat.choose (n - k) j : ℤ)
    have hgroup :
        (∑ T ∈ S.powerset.filter (fun T => k ≤ T.card), term T.card) =
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j => k ≤ j),
          (Nat.choose n j : ℤ) * term j := by
      rw [Finset.sum_filter, Finset.sum_filter]
      calc
        (∑ T ∈ S.powerset, if k ≤ T.card then term T.card else 0) =
            ∑ j ∈ Finset.range (n + 1), (Nat.choose n j) •
              (if k ≤ j then term j else 0) :=
          Finset.sum_powerset_apply_card (fun j => if k ≤ j then term j else 0)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : k ≤ j
          · rw [ite_eq_left h, ite_eq_left h, nsmul_eq_mul]
          · rw [ite_eq_right h, ite_eq_right h, nsmul_zero]
    have hshift :
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j => k ≤ j),
          (Nat.choose n j : ℤ) * term j) =
        ∑ j ∈ Finset.range (n - k + 1), (Nat.choose n k : ℤ) * base j := by
      refine Finset.sum_nbij' (fun j => j - k) (fun j => j + k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        apply Finset.mem_range.mpr
        change k ≤ n at hkn
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_filter, Finset.mem_range]
        change k ≤ n at hkn
        omega
      · intro j hj
        exact Nat.sub_add_cancel (Finset.mem_filter.mp hj).2
      · intro j _
        exact Nat.add_sub_cancel _ _
      · intro j hj
        have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
        have hchoose :
            (Nat.choose n j : ℤ) * (Nat.choose j k : ℤ) =
              (Nat.choose n k : ℤ) * (Nat.choose (n - k) (j - k) : ℤ) := by
          exact_mod_cast (Nat.choose_mul (n := n) hkj)
        dsimp only [term, base]
        rw [← mul_left_comm, hchoose, mul_left_comm]
    change (∑ T ∈ S.powerset.filter (fun T => k ≤ T.card), term T.card) = _
    rw [hgroup, hshift, ← Finset.mul_sum]
    change (Nat.choose n k : ℤ) *
      (∑ j ∈ Finset.range (n - k + 1), (-1 : ℤ) ^ j * (Nat.choose (n - k) j : ℤ)) = _
    rw [Int.alternating_sum_range_choose]
    by_cases hnk : S.card = k
    · change n = k at hnk
      simp [show S.card = k from hnk, hnk]
    · have hne : n - k ≠ 0 := by
        change k ≤ n at hkn
        change n ≠ k at hnk
        omega
      simp [hnk, hne]
  · have hempty : S.powerset.filter (fun T => k ≤ T.card) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro T hT
      obtain ⟨hTS, hkT⟩ := Finset.mem_filter.mp hT
      exact hkn (hkT.trans (Finset.card_le_card (Finset.mem_powerset.mp hTS)))
    have hne : S.card ≠ k := fun h => hkn (h ▸ le_rfl)
    simp [hempty, hne]

private theorem hpz78sSwap
    (U : Finset ℕ) (P : Finset (Finset ℕ × Finset ℕ))
    (k : ℕ) (w : Finset ℕ → ℤ) (hP : ∀ p ∈ P, p.1 ∩ p.2 ⊆ U) :
    (∑ T ∈ U.powerset.filter (fun T => k ≤ T.card),
      w T * ((P.filter (fun p => T ⊆ p.1 ∩ p.2)).card : ℤ)) =
      ∑ p ∈ P, ∑ T ∈ (p.1 ∩ p.2).powerset.filter (fun T => k ≤ T.card), w T := by
  classical
  calc
    _ = ∑ T ∈ U.powerset.filter (fun T => k ≤ T.card),
        ∑ p ∈ P, if T ⊆ p.1 ∩ p.2 then w T else 0 := by
          apply Finset.sum_congr rfl
          intro T _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ p ∈ P, ∑ T ∈ U.powerset.filter (fun T => k ≤ T.card),
        if T ⊆ p.1 ∩ p.2 then w T else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hP p hp), h.2⟩, h.1⟩⟩

theorem Conjectures.Goldbach.Hpz78sCount : (by
  classical
  exact
    ∀ (U A B : Finset ℕ) (l r : ℕ → ℕ), A ⊆ U → B ⊆ U →
      let c := fun (f : ℕ → ℕ) (X : Finset ℕ) (i : ℕ) => (X.filter fun x => f x = i).card
      let ok := fun (f : ℕ → ℕ) (X Y : Finset ℕ) => Y ⊆ U ∧ ∀ i, c f X i = c f Y i
      let W := fun (f : ℕ → ℕ) (X T : Finset ℕ) =>
        ∏ i ∈ U.image f, if c f T i ≤ c f X i then
          Nat.choose (c f U i - c f T i) (c f X i - c f T i) else 0
      ∀ k : ℕ,
        let H := (U.powerset ×ˢ U.powerset).filter fun p =>
          ok l A p.1 ∧ ok r B p.2 ∧ (p.1 ∩ p.2).card = k
        (H.card : ℤ) = ∑ T ∈ U.powerset.filter (fun T => k ≤ T.card),
          (-1:ℤ)^(T.card-k) * Nat.choose T.card k * W l A T * W r B T) := by
  classical
  intro U A B l r hA hB c ok W k H
  let P := (U.powerset ×ˢ U.powerset).filter fun p => ok l A p.1 ∧ ok r B p.2
  let weight (T : Finset ℕ) : ℤ :=
    (-1 : ℤ) ^ (T.card - k) * (Nat.choose T.card k : ℤ)
  have hP : ∀ p ∈ P, p.1 ∩ p.2 ⊆ U := by
    intro p hp
    exact Finset.inter_subset_left.trans (Finset.mem_filter.mp hp).2.1.1
  have hH : H = P.filter (fun p => (p.1 ∩ p.2).card = k) := by
    simp only [H, P, Finset.filter_filter, and_assoc]
  have hcount (T : Finset ℕ) (hT : T ⊆ U) :
      (P.filter fun p => T ⊆ p.1 ∩ p.2).card = W l A T * W r B T := by
    have hproduct :
        (P.filter fun p => T ⊆ p.1 ∩ p.2) =
          (U.powerset.filter fun Y => ok l A Y ∧ T ⊆ Y) ×ˢ
            (U.powerset.filter fun Y => ok r B Y ∧ T ⊆ Y) := by
      rw [← Finset.filter_product]
      ext p
      simp only [P, Finset.mem_filter, Finset.subset_inter_iff]
      tauto
    rw [hproduct, Finset.card_product]
    have hleft :
        (U.powerset.filter fun Y => ok l A Y ∧ T ⊆ Y).card = W l A T :=
      hpz78sFiberCount U A T l hA hT
    have hright :
        (U.powerset.filter fun Y => ok r B Y ∧ T ⊆ Y).card = W r B T :=
      hpz78sFiberCount U B T r hB hT
    rw [hleft, hright]
  calc
    (H.card : ℤ) = ∑ p ∈ P, if (p.1 ∩ p.2).card = k then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter, ← hH]
      simp
    _ = ∑ p ∈ P, ∑ T ∈ (p.1 ∩ p.2).powerset.filter (fun T => k ≤ T.card), weight T := by
      apply Finset.sum_congr rfl
      intro p _
      exact (hpz78sKernel (p.1 ∩ p.2) k).symm
    _ = ∑ T ∈ U.powerset.filter (fun T => k ≤ T.card),
        weight T * ((P.filter fun p => T ⊆ p.1 ∩ p.2).card : ℤ) :=
      (hpz78sSwap U P k weight hP).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [hcount T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
      simp only [weight, Nat.cast_mul, mul_assoc]
