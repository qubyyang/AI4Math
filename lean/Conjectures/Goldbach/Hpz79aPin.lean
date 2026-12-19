import Mathlib

private theorem hpz79Necessary {n r c : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (a : Fin r → ℕ) (b : Fin c → ℕ) {W A B : Finset (Fin n)} {t : ℤ}
    (hA : ∀ i, (A.filter fun e => f e = i).card = a i)
    (hB : ∀ j, (B.filter fun e => g e = j).card = b j)
    (hW : W ⊆ A ∩ B) (ht : ((A ∩ B).card : ℤ) ≤ t) :
    (∀ i, (W.filter fun e => f e = i).card ≤ a i) ∧
    (∀ j, (W.filter fun e => g e = j).card ≤ b j) ∧
    ∀ (I : Finset (Fin r)) (J : Finset (Fin c)),
      ((∑ i ∈ I, a i : ℕ) : ℤ) + (↑(∑ j ∈ J, b j : ℕ) : ℤ) -
        ((Finset.univ.filter fun e : Fin n => f e ∈ I ∨ g e ∈ J).card : ℤ) +
        ((W.filter fun e => ¬ (f e ∈ I ∧ g e ∈ J)).card : ℤ) ≤ t := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [← hA i]
    exact Finset.card_le_card (Finset.filter_subset_filter _ fun e he =>
      (Finset.mem_inter.mp (hW he)).1)
  · intro j
    rw [← hB j]
    exact Finset.card_le_card (Finset.filter_subset_filter _ fun e he =>
      (Finset.mem_inter.mp (hW he)).2)
  · intro I J
    let P := A.filter fun e => f e ∈ I
    let Q := B.filter fun e => g e ∈ J
    let U := Finset.univ.filter fun e => f e ∈ I ∨ g e ∈ J
    let Z := W.filter fun e => ¬ (f e ∈ I ∧ g e ∈ J)
    have hP : (∑ i ∈ I, a i) = P.card := by
      simpa only [hA] using Finset.sum_card_fiberwise_eq_card_filter A I f
    have hQ : (∑ j ∈ J, b j) = Q.card := by
      simpa only [hB] using Finset.sum_card_fiberwise_eq_card_filter B J g
    have hU : P ∪ Q ⊆ U := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp he with he | he
      · exact Or.inl (Finset.mem_filter.mp he).2
      · exact Or.inr (Finset.mem_filter.mp he).2
    have hZ : Disjoint (P ∩ Q) Z := by
      refine Finset.disjoint_left.mpr ?_
      intro e he hz
      obtain ⟨hp, hq⟩ := Finset.mem_inter.mp he
      exact (Finset.mem_filter.mp hz).2 ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2⟩
    have hUnion : (P ∩ Q) ∪ Z ⊆ A ∩ B := by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨hp, hq⟩ := Finset.mem_inter.mp he
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
      · exact hW (Finset.mem_filter.mp he).1
    have hCardU := Finset.card_le_card hU
    have hCardUnion := Finset.card_le_card hUnion
    rw [Finset.card_union_of_disjoint hZ] at hCardUnion
    have hCardPQ := Finset.card_union_add_card_inter P Q
    change ((∑ i ∈ I, a i : ℕ) : ℤ) + (↑(∑ j ∈ J, b j : ℕ) : ℤ) -
      (U.card : ℤ) + (Z.card : ℤ) ≤ t
    rw [hP, hQ]
    omega

private theorem hpz79Extend {E Q : Type*} [DecidableEq E] [DecidableEq Q] [Fintype Q]
    (S U : Finset E) (f : E → Q) (a : Q → ℕ)
    (hUS : U ⊆ S) (hU : ∀ i, (U.filter fun e => f e = i).card ≤ a i)
    (hS : ∀ i, a i ≤ (S.filter fun e => f e = i).card) :
    ∃ A : Finset E, U ⊆ A ∧ A ⊆ S ∧ ∀ i, (A.filter fun e => f e = i).card = a i := by
  have hext : ∀ i, ∃ V : Finset E, (U.filter fun e => f e = i) ⊆ V ∧
      V ⊆ (S.filter fun e => f e = i) ∧ V.card = a i := by
    intro i
    exact Finset.exists_subsuperset_card_eq (Finset.filter_subset_filter _ hUS) (hU i) (hS i)
  choose V hUV hVS hV using hext
  refine ⟨Finset.univ.biUnion V, ?_, ?_, ?_⟩
  · intro e he
    exact Finset.mem_biUnion.mpr ⟨f e, Finset.mem_univ _, hUV _ (Finset.mem_filter.mpr ⟨he, rfl⟩)⟩
  · intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp (hVS i hi)).1
  · intro i
    have heq : ((Finset.univ.biUnion V).filter fun e => f e = i) = V i := by
      ext e
      constructor
      · intro he
        obtain ⟨he, hei⟩ := Finset.mem_filter.mp he
        obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
        have hf := (Finset.mem_filter.mp (hVS j hej)).2
        exact (hf.symm.trans hei) ▸ hej
      · intro he
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩, (Finset.mem_filter.mp (hVS i he)).2⟩
    rw [heq, hV]

private theorem hpz79aHall {U E : Type*} [Finite U] [DecidableEq E]
    (N : U → Finset E) (k : ℕ)
    (h : ∀ X : Finset U, X.card ≤ (X.biUnion N).card + k) :
    ∃ m : U → E ⊕ Fin k, Function.Injective m ∧ ∀ u e, m u = .inl e → e ∈ N u := by
  classical
  let M := fun u : U => (N u).disjSum (Finset.univ : Finset (Fin k))
  have hall : ∀ X : Finset U, X.card ≤ (X.biUnion M).card := by
    intro X
    by_cases hX : X.Nonempty
    · have heq : X.biUnion M = (X.biUnion N).disjSum (Finset.univ : Finset (Fin k)) := by
        ext (e | d)
        · simp [M]
        · simpa [M] using (show ∃ a, a ∈ X from hX)
      rw [heq, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
      exact h X
    · simp [Finset.not_nonempty_iff_eq_empty.mp hX]
  obtain ⟨m, hm, hM⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  refine ⟨m, hm, ?_⟩
  intro u e he
  simpa [M, he] using hM u

open scoped BigOperators

private theorem hpz79TokenCount {Q : Type*} [DecidableEq Q] (a : Q → ℕ)
    (T : Finset (Σ i, Fin (a i))) :
    T.card ≤ ∑ i ∈ T.image Sigma.fst, a i := by
  classical
  calc
    T.card ≤ ((T.image Sigma.fst).sigma (fun i => (Finset.univ : Finset (Fin (a i))))).card := by
      apply Finset.card_le_card
      intro u hu
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_univ _⟩
    _ = _ := by rw [Finset.card_sigma]; simp

private theorem hpz79Matched {E Q : Type*} [DecidableEq E] [DecidableEq Q] [Fintype Q]
    (S : Finset E) (f : E → Q) (a : Q → ℕ) (k : ℕ)
    (m : (Σ i, Fin (a i)) → E ⊕ Fin k)
    (hm : ∀ u e, m u = .inl e → e ∈ S.filter (fun e => f e = u.1)) :
    let M := (Finset.univ.image m).toLeft
    M ⊆ S ∧ ∀ i, (M.filter fun e => f e = i).card ≤ a i := by
  classical
  dsimp
  constructor
  · intro e he
    simp only [Finset.mem_toLeft, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨u, hu⟩ := he
    exact (Finset.mem_filter.mp (hm u e hu)).1
  · intro i
    let T := Finset.univ.image (fun j : Fin (a i) => m ⟨i, j⟩)
    have hs : ((Finset.univ.image m).toLeft.filter (fun e => f e = i)) ⊆ T.toLeft := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_toLeft, Finset.mem_image,
        Finset.mem_univ, true_and, T] at he ⊢
      obtain ⟨⟨q, j⟩, hqj⟩ := he.1
      have hq : f e = q := (Finset.mem_filter.mp (hm ⟨q, j⟩ e hqj)).2
      have hqi : q = i := hq.symm.trans he.2
      cases hqi
      exact ⟨j, hqj⟩
    calc
      _ ≤ T.toLeft.card := Finset.card_le_card hs
      _ ≤ T.card := Finset.card_toLeft_le
      _ ≤ a i := by
        simpa [T] using (Finset.card_image_le
          (s := (Finset.univ : Finset (Fin (a i)))) (f := fun j => m ⟨i, j⟩))

private theorem hpzUnpinned {E X Y : Type*} [DecidableEq E] [DecidableEq X]
    [DecidableEq Y] [Fintype X] [Fintype Y]
    (S : Finset E) (f : E → X) (g : E → Y) (a : X → ℕ) (b : Y → ℕ) (k : ℕ)
    (ha : ∀ i, a i ≤ (S.filter fun e => f e = i).card)
    (hb : ∀ j, b j ≤ (S.filter fun e => g e = j).card)
    (hcut : ∀ (I : Finset X) (J : Finset Y),
      (∑ i ∈ I, a i) + (∑ j ∈ J, b j) ≤ (S.filter (fun e => f e ∈ I ∨ g e ∈ J)).card + k) :
    ∃ A B : Finset E, A ⊆ S ∧ B ⊆ S ∧
      (∀ i, (A.filter fun e => f e = i).card = a i) ∧
      (∀ j, (B.filter fun e => g e = j).card = b j) ∧ (A ∩ B).card ≤ k := by
  classical
  let U := (Σ i, Fin (a i)) ⊕ (Σ j, Fin (b j))
  let N : U → Finset E := Sum.elim
    (fun u => S.filter fun e => f e = u.1)
    (fun v => S.filter fun e => g e = v.1)
  have hHall (T : Finset U) : T.card ≤ (T.biUnion N).card + k := by
    let I := T.toLeft.image Sigma.fst
    let J := T.toRight.image Sigma.fst
    have hL := hpz79TokenCount a T.toLeft
    have hR := hpz79TokenCount b T.toRight
    have hT := Finset.card_toLeft_add_card_toRight (u := T)
    have hN : S.filter (fun e => f e ∈ I ∨ g e ∈ J) ⊆ T.biUnion N := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, heI | heJ⟩
      · obtain ⟨u, hu, hfu⟩ := Finset.mem_image.mp heI
        exact Finset.mem_biUnion.mpr
          ⟨.inl u, Finset.mem_toLeft.mp hu, Finset.mem_filter.mpr ⟨heS, hfu.symm⟩⟩
      · obtain ⟨v, hv, hgv⟩ := Finset.mem_image.mp heJ
        exact Finset.mem_biUnion.mpr
          ⟨.inr v, Finset.mem_toRight.mp hv, Finset.mem_filter.mpr ⟨heS, hgv.symm⟩⟩
    have hNcard := Finset.card_le_card hN
    have h := hcut I J
    change T.toLeft.card ≤ ∑ i ∈ I, a i at hL
    change T.toRight.card ≤ ∑ j ∈ J, b j at hR
    omega
  obtain ⟨m, hinj, hm⟩ := hpz79aHall N k hHall
  let L := (Finset.univ.image (fun u => m (.inl u))).toLeft
  let R := (Finset.univ.image (fun v => m (.inr v))).toLeft
  have hL := hpz79Matched S f a k (fun u => m (.inl u)) (fun u e he => hm (.inl u) e he)
  have hR := hpz79Matched S g b k (fun v => m (.inr v)) (fun v e he => hm (.inr v) e he)
  obtain ⟨A, hLA, hAS, hA⟩ := hpz79Extend S L f a hL.1 hL.2 ha
  obtain ⟨B, hRB, hBS, hB⟩ := hpz79Extend S R g b hR.1 hR.2 hb
  refine ⟨A, B, hAS, hBS, hA, hB, ?_⟩
  let C := Finset.univ.image m
  have hC : C.toLeft ⊆ A ∪ B := by
    intro e he
    have he' := he
    simp only [C, Finset.mem_toLeft, Finset.mem_image, Finset.mem_univ, true_and] at he'
    obtain ⟨u | v, huv⟩ := he'
    · exact Finset.mem_union_left B (hLA (Finset.mem_toLeft.mpr
        (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, huv⟩)))
    · exact Finset.mem_union_right A (hRB (Finset.mem_toLeft.mpr
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, huv⟩)))
  have hCa : C.card = (∑ i, a i) + (∑ j, b j) := by
    dsimp [C]
    rw [Finset.card_image_of_injective _ hinj]
    simp [U, Fintype.card_sum]
  have hAcard : A.card = ∑ i, a i := by
    simpa [hA] using (Finset.sum_card_fiberwise_eq_card_filter A Finset.univ f).symm
  have hBcard : B.card = ∑ j, b j := by
    simpa [hB] using (Finset.sum_card_fiberwise_eq_card_filter B Finset.univ g).symm
  have hreal := Finset.card_le_card hC
  have hdummy : C.toRight.card ≤ k := by
    simpa using (Finset.card_le_univ C.toRight)
  have hparts := Finset.card_toLeft_add_card_toRight (u := C)
  have hunion := Finset.card_union_add_card_inter A B
  omega

private theorem hpz79SplitCard {E : Type*} [DecidableEq E] [Fintype E]
    (W : Finset E) (p : E → Prop) [DecidablePred p] :
    (((Finset.univ : Finset E) \ W).filter p).card + (W.filter p).card =
      ((Finset.univ : Finset E).filter p).card := by
  have heq : ((Finset.univ : Finset E) \ W).filter p =
      (Finset.univ.filter p) \ (W.filter p) := by
    ext e
    simp
    tauto
  rw [heq]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

private theorem hpz79Pinned {E X Y : Type*} [DecidableEq E] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype X] [Fintype Y]
    (f : E → X) (g : E → Y) (a : X → ℕ) (b : Y → ℕ) (W : Finset E) (t : ℤ)
    (ha : ∀ i, a i ≤ (Finset.univ.filter fun e => f e = i).card)
    (hb : ∀ j, b j ≤ (Finset.univ.filter fun e => g e = j).card)
    (hWa : ∀ i, (W.filter fun e => f e = i).card ≤ a i)
    (hWb : ∀ j, (W.filter fun e => g e = j).card ≤ b j)
    (hcut : ∀ (I : Finset X) (J : Finset Y),
      ((∑ i ∈ I, a i : ℕ) : ℤ) + ((∑ j ∈ J, b j : ℕ) : ℤ) -
        ((Finset.univ.filter fun e => f e ∈ I ∨ g e ∈ J).card : ℤ) +
        ((W.filter fun e => ¬ (f e ∈ I ∧ g e ∈ J)).card : ℤ) ≤ t) :
    ∃ A B : Finset E, (∀ i, (A.filter fun e => f e = i).card = a i) ∧
      (∀ j, (B.filter fun e => g e = j).card = b j) ∧
      W ⊆ A ∩ B ∧ ((A ∩ B).card : ℤ) ≤ t := by
  let S : Finset E := Finset.univ \ W
  let a' : X → ℕ := fun i => a i - (W.filter fun e => f e = i).card
  let b' : Y → ℕ := fun j => b j - (W.filter fun e => g e = j).card
  let k := (t - (W.card : ℤ)).toNat
  have ht : (W.card : ℤ) ≤ t := by simpa using hcut ∅ ∅
  have hk : (k : ℤ) = t - W.card := Int.toNat_of_nonneg (by omega)
  have haeq (i : X) : a' i + (W.filter fun e => f e = i).card = a i :=
    Nat.sub_add_cancel (hWa i)
  have hbeq (j : Y) : b' j + (W.filter fun e => g e = j).card = b j :=
    Nat.sub_add_cancel (hWb j)
  have ha' (i : X) : a' i ≤ (S.filter fun e => f e = i).card := by
    have hs : (S.filter fun e => f e = i).card + (W.filter fun e => f e = i).card =
        (Finset.univ.filter fun e => f e = i).card := hpz79SplitCard W _
    have := ha i
    have := haeq i
    omega
  have hb' (j : Y) : b' j ≤ (S.filter fun e => g e = j).card := by
    have hs : (S.filter fun e => g e = j).card + (W.filter fun e => g e = j).card =
        (Finset.univ.filter fun e => g e = j).card := hpz79SplitCard W _
    have := hb j
    have := hbeq j
    omega
  have hcut' (I : Finset X) (J : Finset Y) :
      (∑ i ∈ I, a' i) + (∑ j ∈ J, b' j) ≤
        (S.filter fun e => f e ∈ I ∨ g e ∈ J).card + k := by
    have hsa : (∑ i ∈ I, a' i) + (W.filter fun e => f e ∈ I).card = ∑ i ∈ I, a i := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter W I f, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => haeq i)
    have hsb : (∑ j ∈ J, b' j) + (W.filter fun e => g e ∈ J).card = ∑ j ∈ J, b j := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter W J g, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => hbeq j)
    have hs : (S.filter fun e => f e ∈ I ∨ g e ∈ J).card +
        (W.filter fun e => f e ∈ I ∨ g e ∈ J).card =
        (Finset.univ.filter fun e => f e ∈ I ∨ g e ∈ J).card := hpz79SplitCard W _
    have hi : (W.filter fun e => f e ∈ I ∨ g e ∈ J).card +
        (W.filter fun e => f e ∈ I ∧ g e ∈ J).card =
        (W.filter fun e => f e ∈ I).card + (W.filter fun e => g e ∈ J).card := by
      rw [Finset.filter_or, Finset.filter_and, Finset.card_union_add_card_inter]
    have hw := Finset.card_filter_add_card_filter_not (s := W) (fun e => f e ∈ I ∧ g e ∈ J)
    have hc := hcut I J
    omega
  obtain ⟨A, B, hAS, hBS, hA, hB, hAB⟩ := hpzUnpinned S f g a' b' k ha' hb' hcut'
  have hd (T : Finset E) (hTS : T ⊆ S) : Disjoint T W := by
    refine Finset.disjoint_left.mpr (fun e he heW => ?_)
    exact (Finset.mem_sdiff.mp (hTS he)).2 heW
  refine ⟨A ∪ W, B ∪ W, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hd A hAS)), hA]
    exact haeq i
  · intro j
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hd B hBS)), hB]
    exact hbeq j
  · intro e he
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ he, Finset.mem_union_right _ he⟩
  · have heq : (A ∪ W) ∩ (B ∪ W) = (A ∩ B) ∪ W := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    rw [heq, Finset.card_union_of_disjoint (hd _ (fun e he => hAS (Finset.mem_inter.mp he).1))]
    omega

theorem Conjectures.Goldbach.Hpz79aPin : (by
  classical
  exact
    ∀ (n r c : ℕ) (f : Fin n → Fin r) (g : Fin n → Fin c)
      (a : Fin r → ℕ) (b : Fin c → ℕ),
      let L := fun A : Finset (Fin n) => ∀ i, (A.filter fun e => f e = i).card = a i
      let R := fun B : Finset (Fin n) => ∀ j, (B.filter fun e => g e = j).card = b j
      (∃ A, L A) → (∃ B, R B) →
      let D := fun (I : Finset (Fin r)) (J : Finset (Fin c)) =>
        ((∑ i ∈ I, a i : ℕ) : ℤ) + (↑(∑ j ∈ J, b j : ℕ) : ℤ) -
          ((Finset.univ.filter fun e : Fin n => f e ∈ I ∨ g e ∈ J).card : ℤ)
      (∀ (W : Finset (Fin n)) (t : ℤ),
        (∃ A B, L A ∧ R B ∧ W ⊆ A ∩ B ∧ ((A ∩ B).card : ℤ) ≤ t) ↔
        (∀ i, (W.filter fun e => f e = i).card ≤ a i) ∧
        (∀ j, (W.filter fun e => g e = j).card ≤ b j) ∧
        ∀ I J, D I J + ((W.filter fun e => ¬ (f e ∈ I ∧ g e ∈ J)).card : ℤ) ≤ t)) := by
  classical
  intro n r c f g a b
  dsimp only
  intro hL hR W t
  constructor
  · rintro ⟨A, B, hA, hB, hW, ht⟩
    exact hpz79Necessary f g a b hA hB hW ht
  · rintro ⟨hWa, hWb, hcut⟩
    obtain ⟨A, hA⟩ := hL
    obtain ⟨B, hB⟩ := hR
    have ha (i : Fin r) : a i ≤ (Finset.univ.filter fun e => f e = i).card := by
      rw [← hA i]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hb (j : Fin c) : b j ≤ (Finset.univ.filter fun e => g e = j).card := by
      rw [← hB j]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    exact hpz79Pinned f g a b W t ha hb hWa hWb hcut
