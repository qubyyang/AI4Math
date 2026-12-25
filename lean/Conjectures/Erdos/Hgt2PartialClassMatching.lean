import Mathlib

open Finset

theorem Conjectures.Erdos.Hgt2PartialClassMatching : (∀ (V I : Type) [DecidableEq V] [DecidableEq I] (W : Finset V)
  (c : V → I) (k d : ℕ),
  (∃ M : Fin d → Finset V,
    (∀ t, M t ⊆ W ∧ (M t).card = k ∧ ((M t).image c).card = k) ∧
    (∀ s t, s ≠ t → Disjoint (M s) (M t))) ↔
  k*d ≤ ∑ i ∈ W.image c, min d (W.filter (fun v => c v = i)).card) := by
  intro V I _ _ W c k d
  let n (U : Finset V) (i : I) := (U.filter (fun v => c v = i)).card
  have one (U : Finset V) (hu : Set.InjOn c (U : Set V)) (i : I) : n U i ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxU, hxi⟩ := mem_filter.mp hx
    obtain ⟨hyU, hyi⟩ := mem_filter.mp hy
    exact hu hxU hyU (hxi.trans hyi.symm)
  change _ ↔ k * d ≤ ∑ i ∈ W.image c, min d (n W i)
  constructor
  · rintro ⟨M, hM, hd⟩
    let U := univ.biUnion M
    have hU : U ⊆ W := by
      intro v hv
      obtain ⟨t, _, ht⟩ := mem_biUnion.mp hv
      exact (hM t).1 ht
    have hp : (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint M :=
      fun s _ t _ hst => hd s t hst
    have hm : Set.MapsTo c (U : Set V) (↑(W.image c) : Set I) :=
      fun _ hv => mem_image_of_mem c (hU hv)
    calc
      k * d = U.card := by
        unfold U
        rw [card_biUnion hp]
        simp [fun t => (hM t).2.1, Nat.mul_comm]
      _ = ∑ i ∈ W.image c, n U i := card_eq_sum_card_fiberwise hm
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        refine le_min ?_ (card_le_card (filter_subset_filter _ hU))
        unfold n U
        rw [filter_biUnion]
        refine card_biUnion_le.trans ?_
        calc
          _ ≤ ∑ _t : Fin d, (1 : ℕ) := by
            apply sum_le_sum
            intro t _
            exact one (M t) (card_image_iff.mp ((hM t).2.2.trans (hM t).2.1.symm)) i
          _ = d := by simp
  · induction d generalizing W with
    | zero =>
      intro _
      exact ⟨fun _ => ∅, fun t => Fin.elim0 t, fun s => Fin.elim0 s⟩
    | succ d ih =>
      intro h
      have hk : k ≤ (W.image c).card := by
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos d)
        calc
          k * (d + 1) ≤ ∑ i ∈ W.image c, min (d + 1) (n W i) := h
          _ ≤ ∑ _i ∈ W.image c, (d + 1) := sum_le_sum fun _ _ => min_le_left _ _
          _ = (W.image c).card * (d + 1) := by simp
      let H := (W.image c).filter (fun i => d + 1 ≤ n W i)
      have hHW : H ⊆ W.image c := filter_subset _ _
      have pick : ∃ T : Finset I, T ⊆ W.image c ∧ T.card = k ∧ (T ⊆ H ∨ H ⊆ T) := by
        rcases le_total k H.card with hle | hle
        · obtain ⟨T, ht, he⟩ := exists_subset_card_eq hle
          exact ⟨T, ht.trans hHW, he, Or.inl ht⟩
        · obtain ⟨T, ht, hw, he⟩ := exists_subsuperset_card_eq hHW hle hk
          exact ⟨T, hw, he, Or.inr ht⟩
      obtain ⟨T, hT, hTk, hpriority⟩ := pick
      have hs : Set.SurjOn c (W : Set V) (T : Set I) := by
        intro i hi
        obtain ⟨v, hv, he⟩ := mem_image.mp (hT hi)
        exact ⟨v, hv, he⟩
      obtain ⟨A, hsub, hinj, him⟩ :=
        exists_subset_injOn_image_eq_of_surjOn (W : Set V) T hs
      have ha : A ⊆ W := fun _ hv => hsub hv
      have hak : A.card = k := (card_image_iff.mpr hinj).symm.trans (by rw [him, hTk])
      have splitCount (i : I) : n (W \ A) i + n A i = n W i := by
        have he : (W \ A).filter (fun v => c v = i) =
            W.filter (fun v => c v = i) \ A.filter (fun v => c v = i) := by
          ext v
          simp only [mem_filter, mem_sdiff]
          tauto
        unfold n
        rw [he]
        exact card_sdiff_add_card_eq_card (filter_subset_filter _ ha)
      have remaining : k * d ≤ ∑ i ∈ W.image c, min d (n (W \ A) i) := by
        rcases hpriority with ht | ht
        · calc
            k * d = ∑ _i ∈ T, d := by simp [hTk]
            _ ≤ ∑ i ∈ T, min d (n (W \ A) i) := by
              apply sum_le_sum
              intro i hi
              have hbig : d + 1 ≤ n W i := (mem_filter.mp (ht hi)).2
              have h1 := one A hinj i
              have he := splitCount i
              omega
            _ ≤ _ := sum_le_sum_of_subset hT
        · have hmap : Set.MapsTo c (A : Set V) (↑(W.image c) : Set I) :=
            fun _ hv => mem_image_of_mem c (ha hv)
          have hsum : (∑ i ∈ W.image c, n A i) = k :=
            (card_eq_sum_card_fiberwise hmap).symm.trans hak
          apply Nat.le_of_add_le_add_right (b := k)
          calc
            k * d + k = k * (d + 1) := (Nat.mul_succ k d).symm
            _ ≤ ∑ i ∈ W.image c, min (d + 1) (n W i) := h
            _ ≤ ∑ i ∈ W.image c, (min d (n (W \ A) i) + n A i) := by
              apply sum_le_sum
              intro i hi
              have he := splitCount i
              by_cases hb : d + 1 ≤ n W i
              · have hiT := ht (mem_filter.mpr ⟨hi, hb⟩)
                rw [← him] at hiT
                obtain ⟨v, hv, hvi⟩ := mem_image.mp hiT
                have hp : 0 < n A i := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hvi⟩⟩
                omega
              · omega
            _ = _ := by rw [sum_add_distrib, hsum]
      have himsub : (W \ A).image c ⊆ W.image c := image_subset_image sdiff_subset
      have hrest : k * d ≤ ∑ i ∈ (W \ A).image c, min d (n (W \ A) i) := by
        refine remaining.trans_eq (sum_subset himsub ?_).symm
        intro i _ hi
        have hz : n (W \ A) i = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro v hv
          exact hi (mem_image.mpr ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
        simp [hz]
      obtain ⟨M, hM, hd⟩ := ih (W \ A) hrest
      have hdis (t : Fin d) : Disjoint A (M t) :=
        disjoint_sdiff.mono_right (hM t).1
      refine ⟨Fin.cons (α := fun _ : Fin (d + 1) => Finset V) A M, ?_, ?_⟩
      · intro t
        cases t using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using
            (show A ⊆ W ∧ A.card = k ∧ (A.image c).card = k from
              ⟨ha, hak, by rw [him, hTk]⟩)
        | succ t =>
          rw [Fin.cons_succ]
          exact ⟨(hM t).1.trans sdiff_subset, (hM t).2⟩
      · intro s t
        cases s using Fin.cases <;> cases t using Fin.cases
        · exact fun hne => (hne rfl).elim
        · intro _
          rw [Fin.cons_zero, Fin.cons_succ]
          exact hdis _
        · intro _
          rw [Fin.cons_succ, Fin.cons_zero]
          exact (hdis _).symm
        · intro hne
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hd _ _ (fun he => hne (congrArg Fin.succ he))
