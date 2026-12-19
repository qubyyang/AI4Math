import Mathlib

private theorem hpzJumpWeights {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℕ)
    (d : ℕ) (hw : ∀ a ∈ P, 0 < w a) :
    ((∀ A ⊆ P, (∑ a ∈ A, w a) < (∑ a ∈ P, w a) →
      ∃ T ⊆ P, (∑ a ∈ A, w a) < (∑ a ∈ T, w a) ∧
        (∑ a ∈ T, w a) ≤ (∑ a ∈ A, w a) + d) ↔
      ∀ a ∈ P, w a ≤ d + ∑ b ∈ P.filter (fun b => w b < w a), w b) := by
  constructor
  · intro h a ha
    let A := P.filter (fun b => w b < w a)
    have hA : A ⊆ P := Finset.filter_subset _ _
    have hna : a ∉ A := by simp [A]
    have hlt : (∑ b ∈ A, w b) < (∑ b ∈ P, w b) :=
      Finset.sum_lt_sum_of_subset hA ha hna (hw a ha) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨T, hT, hAT, hbound⟩ := h A hA hlt
    have hnot : ¬ T ⊆ A := fun hsub => (not_le_of_gt hAT) (Finset.sum_le_sum_of_subset hsub)
    obtain ⟨b, hb, hbA⟩ := Finset.not_subset.mp hnot
    have hab : w a ≤ w b := by
      apply Nat.le_of_not_gt
      intro hlt'
      exact hbA (Finset.mem_filter.mpr ⟨hT hb, hlt'⟩)
    have hbsum : w b ≤ ∑ x ∈ T, w x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
    change w a ≤ d + (∑ x ∈ A, w x)
    omega
  · intro h
    have step : ∀ S : Finset α,
        (∀ a ∈ S, w a ≤ d + ∑ b ∈ S.filter (fun b => w b < w a), w b) →
        ∀ k : ℕ, k < (∑ a ∈ S, w a) →
          ∃ T ⊆ S, k < (∑ a ∈ T, w a) ∧ (∑ a ∈ T, w a) ≤ k + d := by
      intro S
      induction S using Finset.induction_on_max_value w with
      | empty => simp
      | insert a S ha hmax ih =>
        intro hS k hk
        have hf (b : α) (hb : w b ≤ w a) :
            (insert a S).filter (fun x => w x < w b) = S.filter (fun x => w x < w b) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxb⟩
            · exact False.elim ((not_lt_of_ge hb) hxb)
            · exact ⟨hx, hxb⟩
          · exact fun ⟨hx, hxb⟩ => ⟨Or.inr hx, hxb⟩
        have hsmall (b : α) (hb : b ∈ S) :
            w b ≤ d + ∑ x ∈ S.filter (fun x => w x < w b), w x := by
          simpa only [hf b (hmax b hb)] using hS b (Finset.mem_insert_of_mem hb)
        have hab : w a ≤ d + ∑ x ∈ S, w x := by
          have hbound := hS a (Finset.mem_insert_self a S)
          rw [hf a le_rfl] at hbound
          have hsum : (∑ x ∈ S.filter (fun x => w x < w a), w x) ≤ ∑ x ∈ S, w x :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          omega
        by_cases hkS : k < (∑ x ∈ S, w x)
        · obtain ⟨T, hT, hlt, hle⟩ := ih hsmall k hkS
          exact ⟨T, hT.trans (Finset.subset_insert a S), hlt, hle⟩
        by_cases hka : k < w a
        · refine ⟨{a}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a S), ?_, ?_⟩
          · simpa only [Finset.sum_singleton] using hka
          · rw [Finset.sum_singleton]
            omega
        rw [Finset.sum_insert ha] at hk
        obtain ⟨T, hT, hlt, hle⟩ := ih hsmall (k - w a) (by omega)
        have hna : a ∉ T := fun hmem => ha (hT hmem)
        refine ⟨insert a T, ?_, ?_⟩
        · exact Finset.insert_subset_insert a hT
        · rw [Finset.sum_insert hna]
          omega
    exact fun A _ hA => step P h (∑ a ∈ A, w a) hA

private theorem hpzJumpBlocks {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α → Prop) (B : α → Finset α)
    (hB : ∀ i j, j ∈ B i ↔ ∀ A, F A → (i ∈ A ↔ j ∈ A))
    (d : ℕ)
    (hRealize : ∀ X : Finset α,
      (∀ i j, j ∈ B i → (i ∈ X ↔ j ∈ X)) → ∃ A, F A ∧ A.card = X.card) :
    let P := Finset.univ.image B
    ((∀ A, F A → A.card < Fintype.card α →
      ∃ T, F T ∧ A.card < T.card ∧ T.card ≤ A.card + d) ↔
      ∀ C ∈ P, C.card ≤ d + ∑ D ∈ P.filter (fun D => D.card < C.card), D.card) := by
  classical
  intro P
  have hself (i : α) : i ∈ B i := (hB i i).2 (fun _ _ => Iff.rfl)
  have hsame {i j : α} (hij : j ∈ B i) : B i = B j := by
    ext k
    rw [hB, hB]
    have h := (hB i j).1 hij
    exact ⟨fun hk A hA => (h A hA).symm.trans (hk A hA),
      fun hk A hA => (h A hA).trans (hk A hA)⟩
  have hdisj : (↑P : Set (Finset α)).PairwiseDisjoint id := by
    intro C hC D hD hCD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show C ∈ P from hC)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show D ∈ P from hD)
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    exact hCD ((hsame hki).trans (hsame hkj).symm)
  have hcard (Q : Finset (Finset α)) (hQ : Q ⊆ P) :
      (Q.biUnion id).card = ∑ C ∈ Q, C.card :=
    Finset.card_biUnion (fun _ hC _ hD hCD => hdisj (hQ hC) (hQ hD) hCD)
  have hwhole : P.biUnion id = Finset.univ := by
    ext i
    refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
    exact Finset.mem_biUnion.mpr
      ⟨B i, Finset.mem_image_of_mem B (Finset.mem_univ i), hself i⟩
  have htotal : (∑ C ∈ P, C.card) = Fintype.card α := by
    rw [← hcard P (fun _ h => h), hwhole, Finset.card_univ]
  have hpos (C : Finset α) (hC : C ∈ P) : 0 < C.card := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.card_pos.mpr ⟨i, hself i⟩
  have toSum (A : Finset α) (hA : F A) :
      ∃ Q ⊆ P, (∑ C ∈ Q, C.card) = A.card := by
    let Q := A.image B
    have hQ : Q ⊆ P := Finset.image_subset_image (Finset.subset_univ A)
    refine ⟨Q, hQ, ?_⟩
    rw [← hcard Q hQ]
    congr 1
    ext j
    constructor
    · intro hj
      obtain ⟨C, hC, hjC⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp (show C ∈ Q from hC)
      exact ((hB i j).1 hjC A hA).mp hiA
    · intro hj
      exact Finset.mem_biUnion.mpr ⟨B j, Finset.mem_image_of_mem B hj, hself j⟩
  have fromSum (Q : Finset (Finset α)) (hQ : Q ⊆ P) :
      ∃ A, F A ∧ A.card = ∑ C ∈ Q, C.card := by
    rw [← hcard Q hQ]
    refine hRealize (Q.biUnion id) ?_
    intro i j hij
    simp only [Finset.mem_biUnion, id]
    have hall {i j : α} (hij : j ∈ B i) :
        (∃ C ∈ Q, i ∈ C) → ∃ C ∈ Q, j ∈ C := by
      rintro ⟨C, hCQ, hiC⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hQ hCQ)
      exact ⟨B k, hCQ, (hsame hiC).symm ▸ hij⟩
    have hji : i ∈ B j := (hsame hij) ▸ hself i
    exact ⟨hall hij, hall hji⟩
  have hweights := hpzJumpWeights P (fun C : Finset α => C.card) d hpos
  constructor
  · intro h
    apply hweights.mp
    intro Q hQ hlt
    obtain ⟨A, hA, hAe⟩ := fromSum Q hQ
    have hAn : A.card < Fintype.card α := by
      rw [hAe, ← htotal]
      exact hlt
    obtain ⟨T, hT, hAT, hTd⟩ := h A hA hAn
    obtain ⟨R, hR, hRe⟩ := toSum T hT
    exact ⟨R, hR, by simpa only [hRe, ← hAe] using hAT,
      by simpa only [hRe, ← hAe] using hTd⟩
  · intro h A hA hAn
    obtain ⟨Q, hQ, hQe⟩ := toSum A hA
    have hlt : (∑ C ∈ Q, C.card) < ∑ C ∈ P, C.card := by
      rwa [hQe, htotal]
    obtain ⟨R, hR, hQR, hRd⟩ := hweights.mpr h Q hQ hlt
    obtain ⟨T, hT, hTe⟩ := fromSum R hR
    exact ⟨T, hT, by simpa only [hTe, ← hQe] using hQR,
      by simpa only [hTe, ← hQe] using hRd⟩

private theorem hpzClosedCard {α : Type*} [DecidableEq α] (R : α → α → Prop)
    (hTrans : ∀ {i j k}, R i j → R j k → R i k)
    (U : Finset α) (hClosed : ∀ ⦃i j⦄, i ∈ U → R i j → j ∈ U)
    (hAnti : ∀ ⦃i j⦄, i ∈ U → R i j → R j i → i = j) :
    ∀ k ≤ U.card, ∃ Z ⊆ U, Z.card = k ∧ ∀ ⦃i j⦄, i ∈ Z → R i j → j ∈ Z := by
  let _ : LE α := ⟨R⟩
  let _ : IsTrans α (· ≤ ·) := ⟨fun _ _ _ => hTrans⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, Finset.empty_subset _, Finset.card_empty, ?_⟩
    simp
  | succ k ih =>
    intro hk
    obtain ⟨Z, hZU, hZk, hZ⟩ := ih (by omega)
    have hne : (U \ Z).Nonempty := by
      by_contra he
      have hus : U ⊆ Z := by
        intro i hi
        by_contra hn
        exact he ⟨i, Finset.mem_sdiff.2 ⟨hi, hn⟩⟩
      have hc := Finset.card_le_card hus
      omega
    obtain ⟨i, hi, him⟩ := Finset.exists_maximal hne
    have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
    have hiZ : i ∉ Z := (Finset.mem_sdiff.mp hi).2
    refine ⟨insert i Z, Finset.insert_subset hiU hZU, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hiZ, hZk]
    · intro a b ha hab
      rcases Finset.mem_insert.1 ha with (rfl | ha)
      · by_cases hb : b ∈ Z
        · exact Finset.mem_insert_of_mem hb
        · have hbU : b ∈ U := hClosed hiU hab
          have hbi : R b a := him (Finset.mem_sdiff.2 ⟨hbU, hb⟩) hab
          exact Finset.mem_insert.2 (Or.inl (hAnti hiU hab hbi).symm)
      · exact Finset.mem_insert_of_mem (hZ ha hab)

private theorem hpzBalanceRealize (n : ℕ) (E : Fin n → Finset (Fin n))
    (hOut : ∀ i, (E i).card ≤ 2)
    (hIn : ∀ j, (Finset.univ.filter fun i => j ∈ E i).card ≤ 2)
    (hHall : ∀ A : Finset (Fin n), A.card ≤ (A.biUnion E).card) (X : Finset (Fin n))
    (hX : ∀ i j : Fin n, (∀ A : Finset (Fin n),
      (A.biUnion E).card ≤ A.card → (i ∈ A ↔ j ∈ A)) → (i ∈ X ↔ j ∈ X)) :
    ∃ A : Finset (Fin n), (A.biUnion E).card ≤ A.card ∧ A.card = X.card := by
  classical
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' E).1 hHall
  have hsurj := Finite.injective_iff_surjective.1 hf
  let R : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ f j ∈ E i
  let Q := Relation.ReflTransGen R
  have hRright {i j k} (hij : R i j) (hik : R i k) : j = k := by
    have hc : ((E i).erase (f i)).card ≤ 1 := by
      rw [Finset.card_erase_of_mem (hmem i)]
      have hi := hOut i
      omega
    apply hf
    exact Finset.card_le_one_iff.1 hc
      (Finset.mem_erase.2 ⟨fun he => hij.1 (hf he).symm, hij.2⟩)
      (Finset.mem_erase.2 ⟨fun he => hik.1 (hf he).symm, hik.2⟩)
  have hRleft {i j k} (hik : R i k) (hjk : R j k) : i = j := by
    let M := Finset.univ.filter fun a => f k ∈ E a
    have hm : k ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem k⟩
    have hc : (M.erase k).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hm]
      have hi : M.card ≤ 2 := hIn (f k)
      omega
    exact Finset.card_le_one_iff.1 hc
      (Finset.mem_erase.2 ⟨hik.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hik.2⟩⟩)
      (Finset.mem_erase.2 ⟨hjk.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjk.2⟩⟩)
  have hF (A : Finset (Fin n)) :
      (A.biUnion E).card ≤ A.card ↔ (∀ ⦃i j⦄, i ∈ A → R i j → j ∈ A) := by
    have hsub : A.image f ⊆ A.biUnion E := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_biUnion.2 ⟨i, hi, hmem i⟩
    have hc := Finset.card_image_of_injective A hf
    constructor
    · intro h i j hi hij
      have heq : A.image f = A.biUnion E := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hfj : f j ∈ A.image f := by
        rw [heq]
        exact Finset.mem_biUnion.2 ⟨i, hi, hij.2⟩
      obtain ⟨k, hk, he⟩ := Finset.mem_image.1 hfj
      simpa only [hf he] using hk
    · intro h
      rw [← hc]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨i, hi, hiy⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨j, rfl⟩ := hsurj y
      by_cases he : i = j
      · subst j
        exact Finset.mem_image_of_mem f hi
      · exact Finset.mem_image_of_mem f (h hi ⟨he, hiy⟩)
  have hPathClosed (A : Finset (Fin n))
      (h : ∀ ⦃i j⦄, i ∈ A → R i j → j ∈ A) {i j} (hi : i ∈ A) (hij : Q i j) : j ∈ A := by
    induction hij with
    | refl => exact hi
    | tail _ hab ih => exact h ih hab
  let C : Fin n → Prop := fun i => ∃ j, i ≠ j ∧ Q i j ∧ Q j i
  have hOutCycle {i j} (hi : C i) (hij : R i j) : Q j i := by
    obtain ⟨k, hik, hpath, hback⟩ := hi
    rcases hpath.cases_head with (he | ⟨l, hil, hlk⟩)
    · exact (hik he).elim
    · have he := hRright hij hil
      exact he ▸ hlk.trans hback
  have hInCycle {i j} (hj : C j) (hij : R i j) : Q j i := by
    obtain ⟨k, hjk, hpath, hback⟩ := hj
    rcases hback.cases_tail with (he | ⟨l, hkl, hlj⟩)
    · exact (hjk he).elim
    · have he := hRleft hij hlj
      exact he ▸ hpath.trans hkl
  let U := Finset.univ.filter fun i => ¬ C i
  let Y := X.filter C
  have hU : ∀ ⦃i j⦄, i ∈ U → R i j → j ∈ U := by
    intro i j hi hij
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, fun hj => ?_⟩
    exact (Finset.mem_filter.1 hi).2 ⟨j, hij.1,
      Relation.ReflTransGen.single hij, hInCycle hj hij⟩
  have hY : ∀ ⦃i j⦄, i ∈ Y → R i j → j ∈ Y := by
    intro i j hi hij
    obtain ⟨hiX, hiC⟩ := Finset.mem_filter.1 hi
    have hjback := hOutCycle hiC hij
    have hEquiv : ∀ A : Finset (Fin n), (A.biUnion E).card ≤ A.card →
        (i ∈ A ↔ j ∈ A) := by
      intro A ha
      exact ⟨fun hiA => (hF A).1 ha hiA hij, fun hj => hPathClosed A ((hF A).1 ha) hj hjback⟩
    have hjX := (hX i j hEquiv).1 hiX
    exact Finset.mem_filter.2 ⟨hjX, ⟨i, hij.1.symm, hjback, Relation.ReflTransGen.single hij⟩⟩
  have hAnti {i j} (hi : i ∈ U) (hij : Q i j) (hji : Q j i) : i = j := by
    by_contra he
    exact (Finset.mem_filter.1 hi).2 ⟨j, he, hij, hji⟩
  have hNum : (X.filter fun i => ¬ C i).card ≤ U.card :=
    Finset.card_le_card (fun _ hi => Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
  obtain ⟨Z, hZU, hZCard, hZ⟩ :=
    hpzClosedCard Q (fun h₁ h₂ => h₁.trans h₂) U
      (fun {_ _} hi hij => hPathClosed U hU hi hij)
      (fun {_ _} hi hij hji => hAnti hi hij hji) _ hNum
  refine ⟨Y ∪ Z, (hF _).2 ?_, ?_⟩
  · intro i j hi hij
    rcases Finset.mem_union.1 hi with (hi | hi)
    · exact Finset.mem_union_left _ (hY hi hij)
    · exact Finset.mem_union_right _ (hZ hi (Relation.ReflTransGen.single hij))
  · have hdis : Disjoint Y Z := Finset.disjoint_left.2 fun i hi hj =>
      (Finset.mem_filter.1 (hZU hj)).2 (Finset.mem_filter.1 hi).2
    rw [Finset.card_union_of_disjoint hdis, hZCard]
    exact Finset.card_filter_add_card_filter_not C

private theorem hpzSurplusUp {n : ℕ} (E : Fin n → Finset (Fin n))
    (hleft : ∀ i, (E i).card ≤ 2)
    (hright : ∀ j, (Finset.univ.filter fun i => j ∈ E i).card ≤ 2)
    {A S : Finset (Fin n)} (hAS : A ⊂ S)
    (hA : (A.biUnion E).card ≤ A.card) (hS : (S.biUnion E).card < S.card) :
    ∃ i ∈ S, i ∉ A ∧ ((insert i A).biUnion E).card ≤ (insert i A).card := by
  classical
  let X := S \ A
  let Y := S.biUnion E \ A.biUnion E
  have hsub := Finset.biUnion_subset_biUnion_of_subset_left E hAS.subset
  have hxcard : X.card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hAS.subset
  have hycard : Y.card + (A.biUnion E).card = (S.biUnion E).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  by_contra h
  push Not at h
  obtain ⟨a, haS, haA⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hAS)
  have heq : (A.biUnion E).card = A.card := by
    have hbad := h a haS haA
    rw [Finset.card_insert_of_notMem haA, Finset.biUnion_insert] at hbad
    have hcount := Finset.card_sdiff_add_card (E a) (A.biUnion E)
    have hle : (E a \ A.biUnion E).card ≤ 2 :=
      le_trans (Finset.card_le_card fun _ hj => (Finset.mem_sdiff.mp hj).1) (hleft a)
    omega
  have hcnt : X.card * 2 ≤ Y.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun i j => j ∈ E i)
    · intro i hi
      obtain ⟨hiS, hiA⟩ := Finset.mem_sdiff.mp hi
      have hrow : Y.bipartiteAbove (fun i j => j ∈ E i) i = E i \ A.biUnion E := by
        ext j
        simp only [Finset.mem_bipartiteAbove, Finset.mem_sdiff, Y]
        exact ⟨fun hj => ⟨hj.2, hj.1.2⟩, fun hj =>
          ⟨⟨Finset.mem_biUnion.mpr ⟨i, hiS, hj.1⟩, hj.2⟩, hj.1⟩⟩
      have hbad := h i hiS hiA
      rw [Finset.card_insert_of_notMem hiA, Finset.biUnion_insert] at hbad
      have hcount := Finset.card_sdiff_add_card (E i) (A.biUnion E)
      rw [hrow]
      omega
    · intro j _
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) (hright j)
      simp only [Finset.mem_bipartiteBelow] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩
  omega

private theorem hpzSurplusDown {n : ℕ} (E : Fin n → Finset (Fin n))
    (hleft : ∀ i, (E i).card ≤ 2)
    {S T : Finset (Fin n)} (hST : S ⊂ T)
    (hS : (S.biUnion E).card < S.card) (hT : (T.biUnion E).card ≤ T.card) :
    ∃ i ∈ T, i ∉ S ∧ ((T.erase i).biUnion E).card ≤ (T.erase i).card := by
  classical
  let X := T \ S
  let Y := T.biUnion E \ S.biUnion E
  have hxcard : X.card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hST.subset
  have hycard : Y.card + (S.biUnion E).card = (T.biUnion E).card :=
    Finset.card_sdiff_add_card_eq_card
      (Finset.biUnion_subset_biUnion_of_subset_left E hST.subset)
  by_contra h
  push Not at h
  have hbad (i) (hi : i ∈ X) : ((T.erase i).biUnion E).card = T.card := by
    obtain ⟨hiT, hiS⟩ := Finset.mem_sdiff.mp hi
    have hb := h i hiT hiS
    have hc : ((T.erase i).biUnion E).card ≤ (T.biUnion E).card :=
      Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left E (Finset.erase_subset _ _))
    rw [Finset.card_erase_of_mem hiT] at hb
    omega
  obtain ⟨i, hi⟩ := Finset.sdiff_nonempty_of_card_lt_card (Finset.card_lt_card hST)
  have heq : (T.biUnion E).card = T.card := by
    have hc := Finset.card_le_card
      (Finset.biUnion_subset_biUnion_of_subset_left E (Finset.erase_subset i T))
    have hb := hbad i hi
    omega
  have hcnt : Y.card * 2 ≤ X.card * 2 := by
    apply Finset.card_mul_le_card_mul' (fun i j => j ∈ E i)
    · intro j hj
      obtain ⟨hjT, hjS⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨a, haT, hja⟩ := Finset.mem_biUnion.mp hjT
      have haX : a ∈ X := Finset.mem_sdiff.mpr
        ⟨haT, fun haS => hjS (Finset.mem_biUnion.mpr ⟨a, haS, hja⟩)⟩
      have hN : (T.erase a).biUnion E = T.biUnion E :=
        Finset.eq_of_subset_of_card_le
          (Finset.biUnion_subset_biUnion_of_subset_left E (Finset.erase_subset a T))
          (by rw [hbad a haX, heq])
      rw [← hN] at hjT
      obtain ⟨b, hb, hjb⟩ := Finset.mem_biUnion.mp hjT
      obtain ⟨hba, hbT⟩ := Finset.mem_erase.mp hb
      have hbX : b ∈ X := Finset.mem_sdiff.mpr
        ⟨hbT, fun hbS => hjS (Finset.mem_biUnion.mpr ⟨b, hbS, hjb⟩)⟩
      refine Finset.one_lt_card.mpr ⟨b, ?_, a, ?_, hba⟩
      · simpa only [Finset.mem_bipartiteBelow] using And.intro hbX hjb
      · simpa only [Finset.mem_bipartiteBelow] using And.intro haX hja
    · intro i _
      refine le_trans (Finset.card_le_card fun j hj => ?_) (hleft i)
      simp only [Finset.mem_bipartiteAbove] at hj
      exact hj.2
  omega

private theorem hpzSurplusSizesUp {n : ℕ} (E : Fin n → Finset (Fin n))
    (hleft : ∀ i, (E i).card ≤ 2)
    (hright : ∀ j, (Finset.univ.filter fun i => j ∈ E i).card ≤ 2)
    {A S : Finset (Fin n)} (hAS : A ⊆ S)
    (hA : (A.biUnion E).card ≤ A.card) (hS : (S.biUnion E).card < S.card)
    {k : ℕ} (hAk : A.card ≤ k) (hkS : k ≤ S.card) :
    ∃ T : Finset (Fin n), (T.biUnion E).card ≤ T.card ∧ T.card = k := by
  by_cases hEq : A.card = k
  · exact ⟨A, hA, hEq⟩
  · have hne : A ≠ S := fun h => hEq (by rw [h] at hAk ⊢; omega)
    obtain ⟨i, hiS, hiA, hFi⟩ :=
      hpzSurplusUp E hleft hright (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hne⟩) hA hS
    have hcard := Finset.card_insert_of_notMem hiA
    exact hpzSurplusSizesUp E hleft hright (Finset.insert_subset hiS hAS) hFi hS
      (by rw [hcard]; omega) hkS
termination_by k - A.card
decreasing_by omega

private theorem hpzSurplusSizesDown {n : ℕ} (E : Fin n → Finset (Fin n))
    (hleft : ∀ i, (E i).card ≤ 2)
    {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hS : (S.biUnion E).card < S.card) (hT : (T.biUnion E).card ≤ T.card)
    {k : ℕ} (hSk : S.card ≤ k) (hkT : k ≤ T.card) :
    ∃ U : Finset (Fin n), (U.biUnion E).card ≤ U.card ∧ U.card = k := by
  by_cases hEq : T.card = k
  · exact ⟨T, hT, hEq⟩
  · have hne : S ≠ T := fun h => hEq (by rw [h] at hSk; omega)
    obtain ⟨i, hiT, hiS, hFi⟩ :=
      hpzSurplusDown E hleft (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne⟩) hS hT
    have hcard := Finset.card_erase_of_mem hiT
    exact hpzSurplusSizesDown E hleft
      (fun j hj => Finset.mem_erase.mpr ⟨fun h : j = i => hiS (h ▸ hj), hST hj⟩)
      hS hFi hSk (by rw [hcard]; omega)
termination_by T.card - k
decreasing_by omega

private theorem hpzSurplusSizes {n : ℕ} (E : Fin n → Finset (Fin n))
    (hleft : ∀ i, (E i).card ≤ 2)
    (hright : ∀ j, (Finset.univ.filter fun i => j ∈ E i).card ≤ 2)
    {S : Finset (Fin n)} (hS : (S.biUnion E).card < S.card) :
    ∀ k ≤ n, ∃ T : Finset (Fin n), (T.biUnion E).card ≤ T.card ∧ T.card = k := by
  intro k hk
  by_cases hSk : k ≤ S.card
  · exact hpzSurplusSizesUp E hleft hright (Finset.empty_subset S) (by simp) hS
      (by simp) hSk
  · exact hpzSurplusSizesDown E hleft (Finset.subset_univ S) hS
      (Finset.card_le_card (Finset.subset_univ _)) (by omega) (by simpa using hk)

theorem Conjectures.Goldbach.Hpz81aJump : (by
  classical
  exact
    ∀ (n : ℕ) (E : Fin n → Finset (Fin n)),
      (∀ i, (E i).card ≤ 2) →
      (∀ j, (Finset.univ.filter fun i => j ∈ E i).card ≤ 2) →
      let F := fun A : Finset (Fin n) => (A.biUnion E).card ≤ A.card
      let B := fun i : Fin n => Finset.univ.filter fun j =>
        ∀ A : Finset (Fin n), F A → (i ∈ A ↔ j ∈ A)
      let P := Finset.univ.image B
      ∀ d : ℕ, 0 < d →
        ((∀ A : Finset (Fin n), F A → A.card < n →
          ∃ T : Finset (Fin n), F T ∧ A.card < T.card ∧ T.card ≤ A.card + d) ↔
         ∀ C ∈ P, C.card ≤ d + ∑ D ∈ P.filter (fun D => D.card < C.card), D.card)) := by
  classical
  intro n E hOut hIn F B P d _hd
  have hB (i j : Fin n) : j ∈ B i ↔ ∀ A, F A → (i ∈ A ↔ j ∈ A) := by
    change j ∈ Finset.univ.filter _ ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hRealize (X : Finset (Fin n)) (hX : ∀ i j, j ∈ B i → (i ∈ X ↔ j ∈ X)) :
      ∃ A, F A ∧ A.card = X.card := by
    by_cases hex : ∃ S : Finset (Fin n), (S.biUnion E).card < S.card
    · obtain ⟨S, hS⟩ := hex
      have hXn : X.card ≤ n := by
        simpa only [Fintype.card_fin] using X.card_le_univ
      exact hpzSurplusSizes E hOut hIn hS X.card hXn
    · have hHall (A : Finset (Fin n)) : A.card ≤ (A.biUnion E).card :=
        Nat.le_of_not_gt (fun h => hex ⟨A, h⟩)
      exact hpzBalanceRealize n E hOut hIn hHall X (fun i j hij => hX i j ((hB i j).2 hij))
  simpa only [Fintype.card_fin] using hpzJumpBlocks F B hB d hRealize
