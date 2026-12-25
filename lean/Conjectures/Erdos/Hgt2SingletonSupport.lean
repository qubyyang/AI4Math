import Mathlib

open Finset

theorem Conjectures.Erdos.Hgt2SingletonSupport : (∀ (V I : Type) [DecidableEq V] [DecidableEq I] (W : Finset V)
  (c : V → I) (A L : Finset I) (m : ℕ), L ⊆ A →
  let count := fun (X : Finset V) (i : I) => (X.filter fun v => c v = i).card
  let rows := (W.powersetCard m).filter (fun X => X.image c = A ∧
    A.filter (fun i => count X i = 1) = L)
  (rows.card : ℤ) =
    ∑ M ∈ (A \ L).powerset, (-1 : ℤ)^M.card *
      ∑ R ∈ M.powerset,
        if (L ∪ R).card ≤ m then
          (∏ i ∈ L ∪ R, (count W i : ℤ)) *
            Nat.choose (W.filter (fun v => c v ∈ A \ (L ∪ M))).card (m - (L ∪ R).card)
        else 0) := by
  intro V I _ _ W c A L m hL count rows
  let pool := fun (S B : Finset I) (n : ℕ) =>
    (W.powersetCard n).filter fun X =>
      X.image c ⊆ S ∪ B ∧ ∀ i ∈ S, count X i = 1
  have step (S B : Finset I) (n : ℕ) (i : I) (hi : i ∉ S) (hb : i ∉ B) :
      (pool (insert i S) B (n + 1)).card =
        (W.filter fun v => c v = i).card * (pool S B n).card := by
    have exclude (Y : Finset V) (hy : Y ∈ pool S B n) (v : V) (hv : c v = i) :
        v ∉ Y := by
      intro h
      have hmem := (mem_filter.mp hy).2.1 (mem_image_of_mem c h)
      rw [hv] at hmem
      exact (mem_union.mp hmem).elim hi hb
    rw [← card_product]
    symm
    refine card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
    · rintro ⟨v, Y⟩ hp
      obtain ⟨hv, hy⟩ := mem_product.mp hp
      obtain ⟨hw, hc⟩ := mem_filter.mp hv
      have hn := exclude Y hy v hc
      have hempty : (Y.filter fun w => c w = i) = ∅ :=
        filter_eq_empty_iff.mpr fun w hw' he => exclude Y hy w he hw'
      obtain ⟨hyW, hsize⟩ := mem_powersetCard.mp (mem_filter.mp hy).1
      obtain ⟨hsub, hone⟩ := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hw hyW, ?_⟩, ?_, ?_⟩
      · exact (card_insert_of_notMem hn).trans (congrArg (· + 1) hsize)
      · rw [image_insert, hc]
        refine insert_subset (mem_union.mpr (.inl (mem_insert_self _ _))) ?_
        intro j hj
        exact mem_union.mpr ((mem_union.mp (hsub hj)).imp_left mem_insert_of_mem)
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simp [count, filter_insert, hc, hempty]
        · have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
          simpa only [count, filter_insert, hc, ite_eq_right hne] using hone j hj
    · rintro ⟨v, Y⟩ hp ⟨w, Z⟩ hq he
      obtain ⟨hv, hy⟩ := mem_product.mp hp
      obtain ⟨hw, hz⟩ := mem_product.mp hq
      have hvi := (mem_filter.mp hv).2
      change insert v Y = insert w Z at he
      have hm : v ∈ insert w Z := he ▸ mem_insert_self v Y
      have hvw := (mem_insert.mp hm).resolve_right (exclude Z hz v hvi)
      subst w
      have he' := congrArg (fun T : Finset V => T.erase v) he
      simp only [erase_insert (exclude Y hy v hvi), erase_insert (exclude Z hz v hvi)] at he'
      exact Prod.ext rfl he'
    · intro X hx
      obtain ⟨hcard, hsub, hone⟩ := mem_filter.mp hx
      obtain ⟨hxW, hsize⟩ := mem_powersetCard.mp hcard
      obtain ⟨v, hv⟩ := card_eq_one.mp (hone i (mem_insert_self _ _))
      obtain ⟨hvX, hc⟩ := mem_filter.mp (hv.symm ▸ mem_singleton_self v :
        v ∈ X.filter fun w => c w = i)
      refine ⟨(v, X.erase v), mem_product.mpr ⟨mem_filter.mpr ⟨hxW hvX, hc⟩, ?_⟩,
        insert_erase hvX⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hxW, ?_⟩, ?_, ?_⟩
      · rw [card_erase_of_mem hvX, hsize, Nat.add_sub_cancel]
      · apply image_subset_iff.mpr
        intro w hw
        obtain ⟨hne, hwX⟩ := mem_erase.mp hw
        rcases mem_union.mp (hsub (mem_image_of_mem c hwX)) with h | h
        · rcases mem_insert.mp h with he | hs
          · have ht : w ∈ X.filter (fun u => c u = i) := mem_filter.mpr ⟨hwX, he⟩
            rw [hv] at ht
            exact False.elim (hne (mem_singleton.mp ht))
          · exact mem_union.mpr (.inl hs)
        · exact mem_union.mpr (.inr h)
      · intro j hj
        have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
        have hnot : v ∉ X.filter (fun w => c w = j) := by
          simp [hc, hne]
        change ((X.erase v).filter fun w => c w = j).card = 1
        rw [filter_erase, erase_eq_of_notMem hnot]
        exact hone j (mem_insert_of_mem hj)
  have pool_card (B S : Finset I) (n : ℕ) (hd : Disjoint S B) :
      ((pool S B n).card : ℤ) =
        if S.card ≤ n then
          (∏ i ∈ S, (count W i : ℤ)) *
            Nat.choose (W.filter (fun v => c v ∈ B)).card (n - S.card)
        else 0 := by
    induction S using Finset.induction_on generalizing n with
    | empty =>
      have he : pool ∅ B n = (W.filter fun v => c v ∈ B).powersetCard n := by
        ext X
        simp only [pool, mem_filter, mem_powersetCard, empty_union, image_subset_iff,
          notMem_empty, false_implies, implies_true, and_true]
        constructor
        · rintro ⟨⟨hw, hn⟩, hb⟩
          exact ⟨fun v hv => mem_filter.mpr ⟨hw hv, hb v hv⟩, hn⟩
        · rintro ⟨h, hn⟩
          exact ⟨⟨fun v hv => (mem_filter.mp (h hv)).1, hn⟩,
            fun v hv => (mem_filter.mp (h hv)).2⟩
      simp [he, card_powersetCard]
    | @insert i S hi ih =>
      obtain ⟨hb, hd'⟩ := disjoint_insert_left.mp hd
      cases n with
      | zero =>
        simp [pool, powersetCard_zero, count, card_insert_of_notMem hi]
      | succ n =>
        rw [step S B n i hi hb, Nat.cast_mul, ih n hd', prod_insert hi,
          card_insert_of_notMem hi]
        by_cases hn : S.card ≤ n <;>
          simp [Nat.succ_sub_succ_eq_sub, hn, count, mul_assoc]
  let U := (W.powersetCard m).filter fun X =>
    X.image c ⊆ A ∧ ∀ i ∈ L, count X i = 1
  let bad := fun X : Finset V =>
    (A \ L).filter fun i => i ∉ X.image c ∨ count X i = 1
  have present (X : Finset V) (i : I) (h : count X i = 1) : i ∈ X.image c :=
    (fiber_card_ne_zero_iff_mem_image X c i).mp (show count X i ≠ 0 by omega)
  have hrows : rows = U.filter (fun X => bad X = ∅) := by
    ext X
    simp only [rows, U, mem_filter]
    constructor
    · rintro ⟨hx, ha, hl⟩
      refine ⟨⟨hx, ha.subset, ?_⟩, filter_eq_empty_iff.mpr ?_⟩
      · intro i hi
        rw [← hl] at hi
        exact (mem_filter.mp hi).2
      · intro i hi h
        obtain ⟨hia, hil⟩ := mem_sdiff.mp hi
        rcases h with h | h
        · exact h (ha.symm ▸ hia)
        · exact hil (hl ▸ mem_filter.mpr ⟨hia, h⟩)
    · rintro ⟨⟨hx, ha, hl⟩, he⟩
      have good (i : I) (hi : i ∈ A) (hn : i ∉ L) :
          ¬(i ∉ X.image c ∨ count X i = 1) :=
        filter_eq_empty_iff.mp he (mem_sdiff.mpr ⟨hi, hn⟩)
      refine ⟨hx, Subset.antisymm ha ?_, ?_⟩
      · intro i hi
        by_cases hil : i ∈ L
        · exact present X i (hl i hil)
        · exact not_not.mp fun hn => good i hi hil (.inl hn)
      · ext i
        rw [mem_filter]
        exact ⟨fun h => not_not.mp fun hn => good i h.1 hn (.inr h.2),
          fun h => ⟨hL h, hl i h⟩⟩
  let restricted := fun M : Finset I => U.filter fun X => M ⊆ bad X
  have alternating : (rows.card : ℤ) =
      ∑ M ∈ (A \ L).powerset, (-1 : ℤ)^M.card * ((restricted M).card : ℤ) := by
    rw [hrows]
    simp only [restricted, natCast_card_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun X _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    have he : (A \ L).powerset.filter (fun M => M ⊆ bad X) = (bad X).powerset := by
      ext M
      simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun h => ⟨h.trans (filter_subset _ _), h⟩⟩
    rw [he]
    have hp := Finset.sum_pow_mul_eq_add_pow (-1 : ℤ) 1 (bad X)
    simp only [one_pow, mul_one, neg_add_cancel] at hp
    rw [hp]
    by_cases h : bad X = ∅
    · simp [h]
    · rw [ite_eq_right h, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]
  rw [alternating]
  refine sum_congr rfl fun M hm => congrArg ((-1 : ℤ)^M.card * ·) ?_
  have hM := mem_powerset.mp hm
  let g := fun X : Finset V => M ∩ X.image c
  have partition : (restricted M).card =
      ∑ R ∈ M.powerset, ((restricted M).filter fun X => g X = R).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    have he : (restricted M).filter (fun X => g X ∈ M.powerset) = restricted M :=
      filter_eq_self.mpr fun X _ => mem_powerset.mpr (inter_subset_left)
    rw [he]
  rw [partition, Nat.cast_sum]
  refine sum_congr rfl fun R hr => ?_
  have hR := mem_powerset.mp hr
  have hd : Disjoint (L ∪ R) (A \ (L ∪ M)) := by
    refine disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 ?_
    exact mem_union.mpr ((mem_union.mp hi).imp_right fun h => hR h)
  have hf : (restricted M).filter (fun X => g X = R) =
      pool (L ∪ R) (A \ (L ∪ M)) m := by
    ext X
    simp only [restricted, U, pool, mem_filter]
    constructor
    · rintro ⟨⟨⟨hx, ha, hl⟩, hb⟩, hg⟩
      refine ⟨hx, ?_, ?_⟩
      · intro i hi
        by_cases hil : i ∈ L
        · exact mem_union.mpr (.inl (mem_union.mpr (.inl hil)))
        by_cases him : i ∈ M
        · have hir : i ∈ R := hg ▸ (show i ∈ g X from mem_inter.mpr ⟨him, hi⟩)
          exact mem_union.mpr (.inl (mem_union.mpr (.inr hir)))
        · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨ha hi,
            fun h => (mem_union.mp h).elim hil him⟩))
      · intro i hi
        rcases mem_union.mp hi with hil | hir
        · exact hl i hil
        · rw [← hg] at hir
          obtain ⟨him, hix⟩ := mem_inter.mp hir
          exact (mem_filter.mp (hb him)).2.resolve_left (not_not.mpr hix)
    · rintro ⟨hx, ha, hone⟩
      have inR (i : I) (him : i ∈ M) (hix : i ∈ X.image c) : i ∈ R := by
        rcases mem_union.mp (ha hix) with h | h
        · exact (mem_union.mp h).resolve_left (mem_sdiff.mp (hM him)).2
        · exact False.elim ((mem_sdiff.mp h).2 (mem_union.mpr (.inr him)))
      refine ⟨⟨⟨hx, ?_, fun i hi => hone i (mem_union.mpr (.inl hi))⟩, ?_⟩, ?_⟩
      · intro i hi
        rcases mem_union.mp (ha hi) with h | h
        · rcases mem_union.mp h with h | h
          · exact hL h
          · exact (mem_sdiff.mp (hM (hR h))).1
        · exact (mem_sdiff.mp h).1
      · intro i hi
        refine mem_filter.mpr ⟨hM hi, ?_⟩
        by_cases hix : i ∈ X.image c
        · exact .inr (hone i (mem_union.mpr (.inr (inR i hi hix))))
        · exact .inl hix
      · ext i
        change i ∈ M ∩ X.image c ↔ i ∈ R
        rw [mem_inter]
        exact ⟨fun h => inR i h.1 h.2,
          fun h => ⟨hR h, present X i (hone i (mem_union.mpr (.inr h)))⟩⟩
  rw [hf]
  exact pool_card _ _ _ hd
