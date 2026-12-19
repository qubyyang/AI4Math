import Mathlib

private theorem hpz_card_two_unique {α : Type*} {s : Finset α} {a b c : α}
    (hs : s.card ≤ 2) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  exact (Nat.not_lt_of_ge hs)
    (Finset.two_lt_card_iff.mpr ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩)

private theorem hpz_matching {n : ℕ} (E : Fin n → Finset (Fin n))
    (hleft : ∀ i, (E i).card ≤ 2)
    (hright : ∀ j, (Finset.univ.filter fun i => j ∈ E i).card ≤ 2)
    (hall : ∀ A : Finset (Fin n), A.card ≤ (A.biUnion E).card) :
    ∃ r : Fin n → Fin n → Prop,
      (∀ {i j k}, r i j → r i k → j = k) ∧
      (∀ {i j k}, r i k → r j k → i = j) ∧
      (∀ A : Finset (Fin n), (A.biUnion E).card ≤ A.card ↔
        (∀ ⦃i j⦄, i ∈ A → r i j → j ∈ A)) := by
  classical
  obtain ⟨f, hf, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' E).mp hall
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
  let r := fun i j => i ≠ j ∧ f j ∈ E i
  refine ⟨r, ?_, ?_, ?_⟩
  · intro i j k hij hik
    exact hf (hpz_card_two_unique (hleft i) (hfmem i) hij.2 hik.2
      (fun he => hij.1 (hf he)) (fun he => hik.1 (hf he)))
  · intro i j k hik hjk
    have hmem (x : Fin n) (hx : f k ∈ E x) :
        x ∈ Finset.univ.filter (fun y => f k ∈ E y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    exact hpz_card_two_unique (hright (f k)) (hmem k (hfmem k)) (hmem i hik.2)
      (hmem j hjk.2) (Ne.symm hik.1) (Ne.symm hjk.1)
  · intro A
    have hcard : (A.image f).card = A.card := Finset.card_image_of_injective A hf
    have hsub : A.image f ⊆ A.biUnion E := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨i, hi, hfmem i⟩
    constructor
    · intro h i j hi hij
      have heq := Finset.eq_of_subset_of_card_le hsub (h.trans_eq hcard.symm)
      have hj : f j ∈ A.biUnion E := Finset.mem_biUnion.mpr ⟨i, hi, hij.2⟩
      rw [← heq] at hj
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hj
      simpa only [hf he] using hx
    · intro h
      rw [← hcard]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨i, hi, hiy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨j, rfl⟩ := hsurj y
      have hj : j ∈ A := by
        by_cases he : i = j
        · simpa only [he] using hi
        · exact h hi ⟨he, hiy⟩
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩

private def hpzClosed {α : Type*} (r : α → α → Prop) (A : Finset α) : Prop :=
  ∀ ⦃i j⦄, i ∈ A → r i j → j ∈ A

private def hpzTogether {α : Type*} (r : α → α → Prop) (i j : α) : Prop :=
  ∀ A : Finset α, hpzClosed r A → (i ∈ A ↔ j ∈ A)

private theorem hpz_reaches_iff {α : Type*} [Fintype α] (r : α → α → Prop)
    {i j : α} :
    Relation.ReflTransGen r i j ↔
      (∀ A : Finset α, hpzClosed r A → i ∈ A → j ∈ A) := by
  classical
  constructor
  · intro hij A hA hi
    induction hij with
    | refl => exact hi
    | tail _ hxy ih => exact hA ih hxy
  · intro h
    let A : Finset α := Finset.univ.filter fun x => Relation.ReflTransGen r i x
    have hmem (x : α) : x ∈ A ↔ Relation.ReflTransGen r i x := by simp [A]
    have hA : hpzClosed r A := by
      intro x y hx hxy
      exact (hmem y).mpr (((hmem x).mp hx).tail hxy)
    exact (hmem j).mp (h A hA ((hmem i).mpr .refl))

private theorem hpz_together_iff {α : Type*} [Fintype α] (r : α → α → Prop)
    {i j : α} : hpzTogether r i j ↔
      Relation.ReflTransGen r i j ∧ Relation.ReflTransGen r j i := by
  constructor
  · intro h
    exact ⟨(hpz_reaches_iff r).mpr (fun A hA => (h A hA).mp),
      (hpz_reaches_iff r).mpr (fun A hA => (h A hA).mpr)⟩
  · rintro ⟨hij, hji⟩ A hA
    exact ⟨(hpz_reaches_iff r).mp hij A hA, (hpz_reaches_iff r).mp hji A hA⟩

private theorem hpz_isolated {α : Type*} [Fintype α] (r : α → α → Prop)
    (hout : ∀ {i j k}, r i j → r i k → j = k)
    (hin : ∀ {i j k}, r i k → r j k → i = j)
    {i j : α} (hne : i ≠ j) (hij : hpzTogether r i j)
    {x y : α} (hxy : r x y) : hpzTogether r i x ↔ hpzTogether r i y := by
  classical
  have hother (v : α) : ∃ z, v ≠ z ∧ hpzTogether r i z := by
    by_cases hvi : v = i
    · exact ⟨j, hvi ▸ hne, hij⟩
    · exact ⟨i, hvi, fun _ _ => Iff.rfl⟩
  rw [hpz_together_iff, hpz_together_iff]
  constructor
  · rintro ⟨hix, hxi⟩
    obtain ⟨z, hvz, hiz⟩ := hother x
    have ⟨hiz, hzi⟩ := (hpz_together_iff r).mp hiz
    rcases (hxi.trans hiz).cases_head with heq | ⟨a, hxa, haz⟩
    · exact (hvz heq).elim
    · have hay := hout hxa hxy
      subst a
      exact ⟨hix.tail hxy, haz.trans hzi⟩
  · rintro ⟨hiy, hyi⟩
    obtain ⟨z, hvz, hiz⟩ := hother y
    have ⟨hiz, hzi⟩ := (hpz_together_iff r).mp hiz
    rcases (hzi.trans hiy).cases_tail with heq | ⟨a, hza, hay⟩
    · exact (hvz heq).elim
    · have hax := hin hay hxy
      subst a
      exact ⟨hiz.trans hza, Relation.ReflTransGen.head hxy hyi⟩

private theorem hpz_block_eq {α : Type*} [DecidableEq α]
    {F : Finset α → Prop} {B : α → Finset α}
    (hB : ∀ i j, j ∈ B i ↔ (∀ A, F A → (i ∈ A ↔ j ∈ A)))
    {i j v : α} (hi : v ∈ B i) (hj : v ∈ B j) : B i = B j := by
  have hij : ∀ A, F A → (i ∈ A ↔ j ∈ A) := fun A hA =>
    ((hB i v).mp hi A hA).trans (((hB j v).mp hj A hA).symm)
  ext x
  constructor
  · intro hx
    exact (hB j x).mpr fun A hA =>
      (hij A hA).symm.trans ((hB i x).mp hx A hA)
  · intro hx
    exact (hB i x).mpr fun A hA =>
      (hij A hA).trans ((hB j x).mp hx A hA)

private theorem hpz_block_card_union {α : Type*} [Fintype α] [DecidableEq α]
    {F : Finset α → Prop} {B : α → Finset α}
    (hB : ∀ i j, j ∈ B i ↔ (∀ A, F A → (i ∈ A ↔ j ∈ A)))
    {Q : Finset (Finset α)} (hQ : Q ⊆ Finset.univ.image B) :
    (Q.biUnion id).card = ∑ C ∈ Q, C.card := by
  apply Finset.card_biUnion
  intro C hC D hD hCD
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hQ hC)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hQ hD)
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact hCD (hpz_block_eq hB hi hj)

private theorem hpz_forward {α : Type*} [Fintype α] [DecidableEq α]
    {F : Finset α → Prop} {B : α → Finset α}
    (hB : ∀ i j, j ∈ B i ↔ (∀ A, F A → (i ∈ A ↔ j ∈ A)))
    {A : Finset α} (hA : F A) :
    ∃ Q ⊆ Finset.univ.image B, (∑ C ∈ Q, C.card) = A.card := by
  let Q := A.image B
  have hQ : Q ⊆ Finset.univ.image B :=
    Finset.image_subset_image (Finset.subset_univ _)
  refine ⟨Q, hQ, (hpz_block_card_union hB hQ).symm.trans ?_⟩
  congr 1
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨C, hC, hv⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
    exact ((hB i v).mp hv A hA).mp hi
  · intro hv
    exact ⟨B v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
      (hB v v).mpr fun _ _ => Iff.rfl⟩

private theorem hpz_interval {α : Type*} [DecidableEq α]
    (r : α → α → Prop) (L U : Finset α)
    (hL : hpzClosed r L) (hU : hpzClosed r U) (hLU : L ⊆ U)
    (hsep : ∀ ⦃i j⦄, i ∈ U → i ∉ L → j ∈ U → j ∉ L → i ≠ j →
      ¬ hpzTogether r i j)
    (k : ℕ) (hLk : L.card ≤ k) (hkU : k ≤ U.card) :
    ∃ A : Finset α, hpzClosed r A ∧ A.card = k := by
  generalize hd : U.card - L.card = d
  induction d using Nat.strongRecOn generalizing L U with
  | ind d ih =>
    by_cases hl : L.card = k
    · exact ⟨L, hL, hl⟩
    by_cases hu : U.card = k
    · exact ⟨U, hU, hu⟩
    have hdiff : 1 < (U \ L).card := by
      rw [Finset.card_sdiff_of_subset hLU]
      omega
    obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp hdiff
    have hnt := hsep (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
      (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2 hij
    obtain ⟨S, hS, hne⟩ :
        ∃ S : Finset α, hpzClosed r S ∧ ¬ (i ∈ S ↔ j ∈ S) := by
      by_contra hn
      apply hnt
      intro S hS
      by_contra hne
      exact hn ⟨S, hS, hne⟩
    obtain ⟨a, b, ha, hb, haS, hbS⟩ :
        ∃ a b, a ∈ U \ L ∧ b ∈ U \ L ∧ a ∈ S ∧ b ∉ S := by
      by_cases hiS : i ∈ S
      · exact ⟨i, j, hi, hj, hiS, fun hjS => hne ⟨fun _ => hjS, fun _ => hiS⟩⟩
      · refine ⟨j, i, hj, hi, ?_, hiS⟩
        by_contra hjS
        exact hne ⟨fun h => (hiS h).elim, fun h => (hjS h).elim⟩
    let M := L ∪ (U ∩ S)
    have hM : hpzClosed r M := by
      intro x y hx hxy
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (hL hx hxy)
      · obtain ⟨hxU, hxS⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hU hxU hxy, hS hxS hxy⟩)
    have hLM : L ⊆ M := Finset.subset_union_left
    have hMU : M ⊆ U := Finset.union_subset hLU Finset.inter_subset_left
    have hltLM : L.card < M.card := by
      apply Finset.card_lt_card
      exact (Finset.ssubset_iff_of_subset hLM).mpr
        ⟨a, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1, haS⟩),
          (Finset.mem_sdiff.mp ha).2⟩
    have hltMU : M.card < U.card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset hMU).mpr ⟨b, (Finset.mem_sdiff.mp hb).1, ?_⟩
      intro hbM
      rcases Finset.mem_union.mp hbM with hbL | hbUS
      · exact (Finset.mem_sdiff.mp hb).2 hbL
      · exact hbS (Finset.mem_inter.mp hbUS).2
    by_cases hkM : k ≤ M.card
    · exact ih (M.card - L.card) (by omega) L M hL hM hLM
        (fun _ _ hi hni hj hnj hij => hsep (hMU hi) hni (hMU hj) hnj hij) hLk hkM rfl
    · exact ih (U.card - M.card) (by omega) M U hM hU hMU
        (fun _ _ hi hni hj hnj hij => hsep hi (fun h => hni (hLM h)) hj (fun h => hnj (hLM h)) hij)
        (by omega) hkU rfl

private theorem hpz_backward {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop)
    (hout : ∀ {i j k}, r i j → r i k → j = k)
    (hin : ∀ {i j k}, r i k → r j k → i = j)
    {B : α → Finset α} (hB : ∀ i j, j ∈ B i ↔ hpzTogether r i j)
    {Q : Finset (Finset α)} (hQ : Q ⊆ Finset.univ.image B) :
    ∃ A : Finset α, hpzClosed r A ∧ A.card = ∑ C ∈ Q, C.card := by
  have hrefl (i : α) : i ∈ B i := (hB i i).mpr fun _ _ => Iff.rfl
  have hpeer {x : α} (hx : 1 < (B x).card) : ∃ j, x ≠ j ∧ hpzTogether r x j := by
    obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp hx
    by_cases hxi : x = i
    · exact ⟨j, hxi.trans_ne hij, (hB x j).mp hj⟩
    · exact ⟨i, hxi, (hB x i).mp hi⟩
  have heqOut {x y : α} (hxy : r x y) (hx : 1 < (B x).card) : B x = B y := by
    obtain ⟨j, hne, hj⟩ := hpeer hx
    have h := (hpz_isolated r hout hin hne hj hxy).mp ((hB x x).mp (hrefl x))
    exact hpz_block_eq (F := hpzClosed r) hB ((hB x y).mpr h) (hrefl y)
  have heqIn {x y : α} (hxy : r x y) (hy : 1 < (B y).card) : B x = B y := by
    obtain ⟨j, hne, hj⟩ := hpeer hy
    have h := (hpz_isolated r hout hin hne hj hxy).mpr ((hB y y).mp (hrefl y))
    exact hpz_block_eq (F := hpzClosed r) hB (hrefl x) ((hB y x).mpr h)
  let A := Q.biUnion id
  have hmem (x : α) : x ∈ A ↔ B x ∈ Q := by
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hQ hC)
      have he := hpz_block_eq (F := hpzClosed r) hB hxC (hrefl x)
      exact he ▸ hC
    · intro hx
      exact Finset.mem_biUnion.mpr ⟨B x, hx, hrefl x⟩
  let L := A.filter fun x => 1 < (B x).card
  let U := Finset.univ.filter fun x => 1 < (B x).card → x ∈ A
  have hLA : L ⊆ A := Finset.filter_subset _ _
  have hAU : A ⊆ U := fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => hx⟩
  have hL : hpzClosed r L := by
    intro x y hx hxy
    obtain ⟨hxA, hxB⟩ := Finset.mem_filter.mp hx
    have he := heqOut hxy hxB
    exact Finset.mem_filter.mpr ⟨(hmem y).mpr (he ▸ (hmem x).mp hxA), he ▸ hxB⟩
  have hU : hpzClosed r U := by
    intro x y hx hxy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hy => ?_⟩
    have he := heqIn hxy hy
    have hxA := (Finset.mem_filter.mp hx).2 (he.symm ▸ hy)
    exact (hmem y).mpr (he ▸ (hmem x).mp hxA)
  have hsmall {x : α} (hxU : x ∈ U) (hxL : x ∉ L) : (B x).card ≤ 1 := by
    apply Nat.le_of_not_gt
    intro hxB
    exact hxL (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxU).2 hxB, hxB⟩)
  have hsep {i j : α} (hiU : i ∈ U) (hiL : i ∉ L) (_hjU : j ∈ U) (_hjL : j ∉ L)
      (hij : i ≠ j) (ht : hpzTogether r i j) : False :=
    (Nat.not_lt_of_ge (hsmall hiU hiL))
      (Finset.one_lt_card_iff.mpr ⟨i, j, hrefl i, (hB i j).mpr ht, hij⟩)
  have hcard : A.card = ∑ C ∈ Q, C.card := hpz_block_card_union (F := hpzClosed r) hB hQ
  rw [← hcard]
  exact hpz_interval r L U hL hU (hLA.trans hAU)
    (fun _ _ hi hni hj hnj hij => hsep hi hni hj hnj hij) A.card
    (Finset.card_le_card hLA) (Finset.card_le_card hAU)

theorem Conjectures.Goldbach.Hpz81aBlocks : (by
  classical
  exact
    ∀ (n : ℕ) (E : Fin n → Finset (Fin n)),
      (∀ i, (E i).card ≤ 2) →
      (∀ j, (Finset.univ.filter fun i => j ∈ E i).card ≤ 2) →
      let F := fun A : Finset (Fin n) => (A.biUnion E).card ≤ A.card
      (∀ A : Finset (Fin n), A.card ≤ (A.biUnion E).card) →
      let B := fun i : Fin n => Finset.univ.filter fun j =>
        ∀ A : Finset (Fin n), F A → (i ∈ A ↔ j ∈ A)
      let P := Finset.univ.image B
      ∀ k : ℕ, ( (∃ A : Finset (Fin n), F A ∧ A.card = k) ↔
        ∃ Q ⊆ P, (∑ C ∈ Q, C.card) = k )) := by
  classical
  intro n E hleft hright F hall B P k
  obtain ⟨r, hout, hin, hclosed⟩ := hpz_matching E hleft hright hall
  have hB : ∀ i j, j ∈ B i ↔ hpzTogether r i j := by
    intro i j
    change (j ∈ Finset.univ.filter _) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpzTogether]
    constructor
    · intro h A hA
      exact h A ((hclosed A).mpr hA)
    · intro h A hA
      exact h A ((hclosed A).mp hA)
  constructor
  · rintro ⟨A, hA, hk⟩
    obtain ⟨Q, hQ, hcard⟩ := hpz_forward (F := hpzClosed r) hB ((hclosed A).mp hA)
    exact ⟨Q, hQ, hcard.trans hk⟩
  · rintro ⟨Q, hQ, hk⟩
    obtain ⟨A, hA, hcard⟩ := hpz_backward r hout hin hB hQ
    exact ⟨A, (hclosed A).mpr hA, hcard.trans hk⟩
