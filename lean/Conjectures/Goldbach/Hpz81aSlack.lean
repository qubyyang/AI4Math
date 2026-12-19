import Mathlib

private theorem hpz81a_double_count {α β : Type*} [Fintype α] [DecidableEq β]
    (E : α → Finset β) (A : Finset α) (B : Finset β)
    (hcols : ∀ b, (Finset.univ.filter fun a => b ∈ E a).card ≤ 2)
    (hrow : ∀ a ∈ A, (E a).card = 2)
    (hsub : ∀ a ∈ A, E a ⊆ B) : A.card ≤ B.card := by
  have h : A.card * 2 ≤ B.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun a b => b ∈ E a)
    · intro a ha
      have he : B.bipartiteAbove (fun a b => b ∈ E a) a = E a := by
        ext b
        rw [Finset.mem_bipartiteAbove]
        exact ⟨And.right, fun hb => ⟨hsub a ha hb, hb⟩⟩
      rw [he, hrow a ha]
    · intro b _
      refine le_trans (Finset.card_le_card ?_) (hcols b)
      intro a ha
      rw [Finset.mem_bipartiteBelow] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.2⟩
  omega

private theorem hpz81a_erase {n : ℕ} (E : Fin n → Finset (Fin n))
    (hrows : ∀ i, (E i).card ≤ 2) {A S : Finset (Fin n)} (hAS : A ⊆ S)
    (hlt : A.card < S.card) (hA : (A.biUnion E).card < A.card)
    (hS : (S.biUnion E).card ≤ S.card) :
    ∃ a ∈ S, a ∉ A ∧ ((S.erase a).biUnion E).card ≤ (S.erase a).card := by
  classical
  by_cases hstrict : (S.biUnion E).card < S.card
  · have hpos : 0 < (S \ A).card := by
      rw [Finset.card_sdiff_of_subset hAS]
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    obtain ⟨haS, haA⟩ := Finset.mem_sdiff.mp ha
    refine ⟨a, haS, haA, ?_⟩
    have hm := Finset.card_mono
      (Finset.biUnion_subset_biUnion_of_subset_left E (Finset.erase_subset a S))
    rw [Finset.card_erase_of_mem haS]
    omega
  · let R := S \ A
    let T := S.biUnion E \ A.biUnion E
    let r := fun i j : Fin n => j ∈ E i
    have hcount : R.card < T.card := by
      dsimp [R, T]
      rw [Finset.card_sdiff_of_subset hAS, Finset.card_sdiff_of_subset
        (Finset.biUnion_subset_biUnion_of_subset_left E hAS)]
      omega
    have hupper : ∀ a ∈ R, (T.bipartiteAbove r a).card ≤ 2 := by
      intro a _
      refine (Finset.card_mono ?_).trans (hrows a)
      intro j hj
      change j ∈ T.filter (r a) at hj
      exact (Finset.mem_filter.mp hj).2
    have hsmall : ∃ j ∈ T, (R.bipartiteBelow r j).card ≤ 1 := by
      by_contra hnone
      have hlower : ∀ j ∈ T, 2 ≤ (R.bipartiteBelow r j).card := by
        intro j hj
        by_contra hj'
        exact hnone ⟨j, hj, by omega⟩
      have hbad := Finset.card_mul_le_card_mul' r hlower hupper
      omega
    obtain ⟨j, hj, hdeg⟩ := hsmall
    obtain ⟨hjS, hjA⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨a, haS, haj⟩ := Finset.mem_biUnion.mp hjS
    have haA : a ∉ A := fun ha => hjA (Finset.mem_biUnion.mpr ⟨a, ha, haj⟩)
    have hjlost : j ∉ (S.erase a).biUnion E := by
      intro hj'
      obtain ⟨b, hb, hbj⟩ := Finset.mem_biUnion.mp hj'
      obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
      have hbA : b ∉ A := fun h => hjA (Finset.mem_biUnion.mpr ⟨b, h, hbj⟩)
      have haR : a ∈ R.bipartiteBelow r j := by
        change a ∈ R.filter (fun i => r i j)
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haS, haA⟩, haj⟩
      have hbR : b ∈ R.bipartiteBelow r j := by
        change b ∈ R.filter (fun i => r i j)
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbS, hbA⟩, hbj⟩
      exact hba (Finset.card_le_one.mp hdeg b hbR a haR)
    refine ⟨a, haS, haA, ?_⟩
    have hsub : (S.erase a).biUnion E ⊂ S.biUnion E := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.biUnion_subset_biUnion_of_subset_left E (Finset.erase_subset a S), ?_⟩
      intro heq
      exact hjlost (heq.symm ▸ hjS)
    have hm := Finset.card_lt_card hsub
    rw [Finset.card_erase_of_mem haS]
    omega

private theorem hpz_order {n : ℕ} (s : ℕ → Finset (Fin n))
    (hzero : s 0 = ∅)
    (hstep : ∀ k, k < n → ∃ i, i ∉ s k ∧ s (k + 1) = insert i (s k)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ,
      (Finset.univ.filter fun i => (σ i).val < k) = s (min k n) := by
  classical
  let f : Fin n → Fin n := fun j => Classical.choose (hstep j.val j.isLt)
  have hf (j : Fin n) : f j ∉ s j.val ∧ s (j.val + 1) = insert (f j) (s j.val) :=
    Classical.choose_spec (hstep j.val j.isLt)
  have hm (k : ℕ) (hk : k ≤ n) (i : Fin n) :
      i ∈ s k ↔ ∃ j : Fin n, j.val < k ∧ f j = i := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      have hkn : k < n := by omega
      let j : Fin n := ⟨k, hkn⟩
      have hval : j.val = k := rfl
      have hs : s (k + 1) = insert (f j) (s k) := (hf j).2
      rw [hs, Finset.mem_insert, ih hkn.le]
      constructor
      · rintro (h | ⟨l, hl, he⟩)
        · exact ⟨j, by omega, h.symm⟩
        · exact ⟨l, by omega, he⟩
      · rintro ⟨l, hl, he⟩
        by_cases h : l.val < k
        · exact Or.inr ⟨l, h, he⟩
        · have hlj : l = j := Fin.ext (by omega)
          exact Or.inl (hlj ▸ he).symm
  have hne (a b : Fin n) (hab : a.val < b.val) : f a ≠ f b := by
    intro h
    exact (hf b).1 ((hm b.val b.isLt.le (f b)).mpr ⟨a, hab, h⟩)
  have hinj : Function.Injective f := by
    intro a b h
    rcases lt_trichotomy a.val b.val with hab | hab | hab
    · exact False.elim (hne a b hab h)
    · exact Fin.ext hab
    · exact False.elim (hne b a hab h.symm)
  let e : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨e.symm, fun k => Finset.ext fun i => ?_⟩
  rw [Finset.mem_filter, hm (min k n) (min_le_right k n) i]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hi
    have hbound := (e.symm i).isLt
    exact ⟨e.symm i, by omega, e.apply_symm_apply i⟩
  · rintro ⟨j, hj, he⟩
    change e j = i at he
    rw [← he, e.symm_apply_apply]
    omega

private theorem hpz81a_insert {n : ℕ} (E : Fin n → Finset (Fin n))
    (hrows : ∀ i, (E i).card ≤ 2)
    (hcols : ∀ j, (Finset.univ.filter fun i => j ∈ E i).card ≤ 2)
    {A S : Finset (Fin n)} (hSA : S ⊆ A) (hlt : S.card < A.card)
    (hA : (A.biUnion E).card < A.card) (hS : (S.biUnion E).card ≤ S.card) :
    ∃ a ∈ A, a ∉ S ∧ ((insert a S).biUnion E).card ≤ (insert a S).card := by
  classical
  let D := A \ S
  let T := S.biUnion E
  have hD : D.card + S.card = A.card := Finset.card_sdiff_add_card_eq_card hSA
  have hchosen : ∃ a ∈ D, (E a \ T).card + T.card ≤ S.card + 1 := by
    by_cases hstrict : T.card < S.card
    · have hpos : 0 < D.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have hle := (Finset.card_le_card (Finset.sdiff_subset : E a \ T ⊆ E a)).trans (hrows a)
      exact ⟨a, ha, by omega⟩
    · let B := A.biUnion E \ T
      have hTA : T ⊆ A.biUnion E := Finset.biUnion_subset_biUnion_of_subset_left E hSA
      have hB : B.card + T.card = (A.biUnion E).card :=
        Finset.card_sdiff_add_card_eq_card hTA
      by_contra hn
      have htwo (a : Fin n) (ha : a ∈ D) : (E a \ T).card = 2 := by
        have hle := (Finset.card_le_card (Finset.sdiff_subset : E a \ T ⊆ E a)).trans (hrows a)
        have hgt := Nat.lt_of_not_ge (fun hh => hn ⟨a, ha, hh⟩)
        change T.card ≤ S.card at hS
        omega
      have hsub (a : Fin n) (ha : a ∈ D) : E a \ T ⊆ B := by
        intro b hb
        obtain ⟨hab, hbt⟩ := Finset.mem_sdiff.mp hb
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨a, (Finset.mem_sdiff.mp ha).1, hab⟩, hbt⟩
      have hcols' (b : Fin n) : (Finset.univ.filter fun a => b ∈ E a \ T).card ≤ 2 := by
        refine (Finset.card_le_card ?_).trans (hcols b)
        intro a ha
        obtain ⟨_, hab⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_sdiff.mp hab).1⟩
      have hle := hpz81a_double_count (fun a => E a \ T) D B hcols' htwo hsub
      change T.card ≤ S.card at hS
      omega
  obtain ⟨a, ha, hgood⟩ := hchosen
  obtain ⟨haA, haS⟩ := Finset.mem_sdiff.mp ha
  refine ⟨a, haA, haS, ?_⟩
  rw [Finset.biUnion_insert, Finset.card_insert_of_notMem haS]
  exact (Finset.card_sdiff_add_card (E a) T).symm.le.trans hgood

private theorem hpz81a_chain {X : Type*} (P : ℕ → X → Prop) (R : X → X → Prop)
    (x : X) (m : ℕ) (hx : P 0 x)
    (hnext : ∀ k < m, ∀ y, P k y → ∃ z, P (k + 1) z ∧ R y z) :
    ∃ s : ℕ → X, s 0 = x ∧ (∀ k ≤ m, P k (s k)) ∧ (∀ k < m, R (s k) (s (k + 1))) := by
  induction m with
  | zero =>
    refine ⟨fun _ => x, rfl, ?_, ?_⟩
    · intro k hk
      obtain rfl : k = 0 := by omega
      exact hx
    · intro k hk
      omega
  | succ m ih =>
    obtain ⟨s, hs0, hsP, hsR⟩ :=
      ih (fun k hk => hnext k (by omega))
    obtain ⟨z, hzP, hzR⟩ := hnext m (by omega) (s m) (hsP m le_rfl)
    let t := fun k => if k = m + 1 then z else s k
    refine ⟨t, by simpa [t] using hs0, ?_, ?_⟩
    · intro k hk
      by_cases he : k = m + 1
      · subst k
        simpa [t] using hzP
      · simpa [t, he] using hsP k (by omega)
    · intro k hk
      by_cases he : k = m
      · subst k
        simpa [t] using hzR
      · have h₁ : k ≠ m + 1 := by omega
        have h₂ : k + 1 ≠ m + 1 := by omega
        simpa only [t, ite_eq_right h₁, ite_eq_right h₂] using hsR k (by omega)

theorem Conjectures.Goldbach.Hpz81aSlack : (by
  classical
  exact
    ∀ (n : ℕ) (E : Fin n → Finset (Fin n)),
      (∀ i, (E i).card ≤ 2) →
      (∀ j, (Finset.univ.filter fun i => j ∈ E i).card ≤ 2) →
      let F := fun A : Finset (Fin n) => (A.biUnion E).card ≤ A.card
      (∃ A : Finset (Fin n), (A.biUnion E).card < A.card) →
      ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ,
        F (Finset.univ.filter fun i => (σ i).val < k)) := by
  classical
  intro n E hrows hcols
  dsimp only
  rintro ⟨A, hA⟩
  let good := fun S : Finset (Fin n) => (S.biUnion E).card ≤ S.card
  let ins := fun S T : Finset (Fin n) => ∃ a, a ∉ S ∧ T = insert a S
  let del := fun S T : Finset (Fin n) => ∃ a ∈ S, T = S.erase a
  have hAn : A.card ≤ n := by simpa using Finset.card_le_univ A
  obtain ⟨left, hl0, hlP, hlR⟩ :=
    hpz81a_chain (fun k S => S.card = k ∧ S ⊆ A ∧ good S) ins ∅ A.card
      (by simp [good]) (by
        rintro k hk S ⟨hcard, hSA, hS⟩
        obtain ⟨a, haA, haS, hgood⟩ :=
          hpz81a_insert E hrows hcols hSA (by omega) hA hS
        exact ⟨insert a S, ⟨by rw [Finset.card_insert_of_notMem haS, hcard],
          Finset.insert_subset haA hSA, hgood⟩, ⟨a, haS, rfl⟩⟩)
  obtain ⟨right, _, hrP, hrR⟩ :=
    hpz81a_chain (fun k S => S.card = n - k ∧ A ⊆ S ∧ good S) del
      Finset.univ (n - A.card) (by
        refine ⟨by simp, Finset.subset_univ _, ?_⟩
        simpa [good] using Finset.card_le_univ (Finset.univ.biUnion E)) (by
        rintro k hk S ⟨hcard, hAS, hS⟩
        obtain ⟨a, haS, haA, hgood⟩ := hpz81a_erase E hrows hAS (by omega) hA hS
        have hstay : A ⊆ S.erase a := by
          intro b hb
          exact Finset.mem_erase.mpr ⟨fun he => haA (he ▸ hb), hAS hb⟩
        refine ⟨S.erase a, ⟨?_, hstay, hgood⟩, ⟨a, haS, rfl⟩⟩
        rw [Finset.card_erase_of_mem haS]
        omega)
  have hlA : left A.card = A :=
    Finset.eq_of_subset_of_card_le (hlP _ le_rfl).2.1 (hlP _ le_rfl).1.ge
  have hrA : right (n - A.card) = A := by
    have h := hrP (n - A.card) le_rfl
    exact (Finset.eq_of_subset_of_card_le h.2.1 (by have := h.1; omega)).symm
  let s := fun k => if k ≤ A.card then left k else right (n - k)
  have hsRight (k : ℕ) (hk : A.card ≤ k) : s k = right (n - k) := by
    by_cases he : k = A.card
    · subst k
      simp [s, hlA, hrA]
    · have hnle : ¬ k ≤ A.card := by omega
      simp [s, hnle]
  have hs0 : s 0 = ∅ := by simpa [s] using hl0
  have hsGood (k : ℕ) (hk : k ≤ n) : good (s k) := by
    by_cases he : k ≤ A.card
    · rw [show s k = left k by simp [s, he]]
      exact (hlP k he).2.2
    · rw [hsRight k (by omega)]
      exact (hrP (n - k) (by omega)).2.2
  have hsStep (k : ℕ) (hk : k < n) : ins (s k) (s (k + 1)) := by
    by_cases he : k < A.card
    · simpa only [s, ite_eq_left he.le, ite_eq_left (show k + 1 ≤ A.card by omega)] using hlR k he
    · rw [hsRight k (by omega), hsRight (k + 1) (by omega)]
      obtain ⟨a, ha, hEq⟩ := hrR (n - (k + 1)) (by omega)
      rw [show n - (k + 1) + 1 = n - k by omega] at hEq
      refine ⟨a, ?_, ?_⟩
      · rw [hEq]
        simp
      · rw [hEq, Finset.insert_erase ha]
  obtain ⟨σ, hσ⟩ := hpz_order s hs0 hsStep
  refine ⟨σ, fun k => ?_⟩
  change good (Finset.univ.filter fun i => (σ i).val < k)
  rw [hσ k]
  exact hsGood _ (min_le_right k n)
