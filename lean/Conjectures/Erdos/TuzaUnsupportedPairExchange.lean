import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace TuzaUnsupportedPair

variable {V : Type} [DecidableEq V]

private def Tr [Fintype V] (D : Finset (Finset V)) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)

private def Pack [Fintype V] (D P : Finset (Finset V)) : Prop :=
  P ⊆ Tr D ∧ (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)

private def Cover [Fintype V] (D B : Finset (Finset V)) : Prop :=
  B ⊆ D ∧ ∀ t ∈ Tr D, ∃ e ∈ B, e ⊆ t

private def Blocks [Fintype V] (D L : Finset (Finset V)) : Prop :=
  (∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D) ∧
  (∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1) ∧
  (∀ t ∈ Tr D, ∃ K ∈ L, t ⊆ K)

private def Edge (D : Finset (Finset V)) (a b : V) : Prop := {a,b} ∈ D

private theorem edge_comm (D : Finset (Finset V)) (a b : V) : Edge D a b ↔ Edge D b a := by
  simp only [Edge, pair_comm]

omit [DecidableEq V] in
private theorem pc {e K : Finset V} (h : e ⊆ K) (hc : e.card = 2) :
    e ∈ K.powersetCard 2 := mem_powersetCard.mpr ⟨h,hc⟩

private theorem pairCard {a b : V} (h : a ≠ b) : ({a,b} : Finset V).card = 2 := by
  simp [h]

private theorem pairSub {a b : V} {t : Finset V} :
    ({a,b} : Finset V) ⊆ t ↔ a ∈ t ∧ b ∈ t := by rw [insert_subset_iff, singleton_subset_iff]

private theorem tr [Fintype V] {D : Finset (Finset V)} {t : Finset V} :
    t ∈ Tr D ↔ t.card = 3 ∧ t.powersetCard 2 ⊆ D := by
  simp [Tr, mem_powersetCard]

private theorem triangle [Fintype V] {D : Finset (Finset V)} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ab : Edge D a b) (ac : Edge D a c) (bc : Edge D b c) :
    ({a,b,c} : Finset V) ∈ Tr D := by
  refine tr.mpr ⟨card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩, ?_⟩
  intro e he
  obtain ⟨u,z,huz,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  have hu := (pairSub.mp (mem_powersetCard.mp he).1).1
  have hz := (pairSub.mp (mem_powersetCard.mp he).1).2
  simp only [mem_insert, mem_singleton] at hu hz
  rcases hu with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    first | contradiction | exact ab | exact ac | exact bc |
      exact (edge_comm D _ _).mp ab | exact (edge_comm D _ _).mp ac |
      exact (edge_comm D _ _).mp bc

private theorem page [Fintype V] {D : Finset (Finset V)} {a b : V}
    (hab : a ≠ b) {t : Finset V} (ht : t ∈ Tr D) (hs : ({a,b} : Finset V) ⊆ t) :
    ∃ w, w ≠ a ∧ w ≠ b ∧ t = {a,b,w} ∧ Edge D a w ∧ Edge D b w := by
  obtain ⟨w,hwt,hwe⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < t.card by rw [pairCard hab,(tr.mp ht).1]; decide)
  have hw : w ≠ a ∧ w ≠ b := by simpa using hwe
  have hsub : ({a,b,w} : Finset V) ⊆ t := by
    exact insert_subset (pairSub.mp hs).1 (pairSub.mpr ⟨(pairSub.mp hs).2,hwt⟩)
  have ht' := (eq_of_subset_of_card_le hsub (by
    rw [(tr.mp ht).1, card_eq_three.mpr ⟨a,b,w,hab,hw.1.symm,hw.2.symm,rfl⟩])).symm
  refine ⟨w,hw.1,hw.2,ht',?_,?_⟩
  · exact (tr.mp ht).2 (pc (pairSub.mpr ⟨(pairSub.mp hs).1,hwt⟩) (pairCard hw.1.symm))
  · exact (tr.mp ht).2 (pc (pairSub.mpr ⟨(pairSub.mp hs).2,hwt⟩) (pairCard hw.2.symm))

private theorem small {s t : Finset V}
    (h : ∀ e : Finset V, e.card = 2 → e ⊆ s → e ⊆ t → False) : (s ∩ t).card ≤ 1 := by
  refine card_le_one_iff.mpr (fun {a b} ha hb => ?_)
  by_contra hn
  exact h {a,b} (pairCard hn) (pairSub.mpr ⟨(mem_inter.mp ha).1,(mem_inter.mp hb).1⟩)
    (pairSub.mpr ⟨(mem_inter.mp ha).2,(mem_inter.mp hb).2⟩)

private theorem sameBlock {K W e : Finset V} (he : e.card = 2)
    (hK : e ⊆ K) (hW : e ⊆ W) (h : K ≠ W → (K ∩ W).card ≤ 1) : K = W := by
  by_contra hn
  have hc := (card_le_card (subset_inter hK hW)).trans (h hn)
  omega

private theorem partitionCover {K e : Finset V} (hK : K.card = 4 ∨ K.card = 5)
    (he : e ⊆ K) (he2 : e.card = 2) :
    ∃ B : Finset (Finset V), B ⊆ K.powersetCard 2 ∧ e ∈ B ∧ B.card ≤ 2 * (K.card - 3) ∧
      ∀ t ⊆ K, t.card = 3 → ∃ q ∈ B, q ⊆ t := by
  classical
  let B := insert e ((K \ e).powersetCard 2)
  have hd := card_sdiff_of_subset he
  refine ⟨B,insert_subset (pc he he2) (fun q hq =>
    pc ((mem_powersetCard.mp hq).1.trans sdiff_subset) (mem_powersetCard.mp hq).2),
    mem_insert_self _ _, ?_, ?_⟩
  · have h := card_insert_le e ((K \ e).powersetCard 2)
    rw [card_powersetCard, hd, he2] at h
    change (insert e ((K \ e).powersetCard 2)).card ≤ 2 * (K.card - 3)
    rcases hK with hK | hK <;> rw [hK] at h ⊢
    · exact h
    · exact h
  · intro t ht ht3
    by_cases h : e ⊆ t
    · exact ⟨e, mem_insert_self _ _, h⟩
    have hsmall : (t ∩ e).card ≤ 1 := by
      have hlt := card_lt_card (show t ∩ e ⊂ e from
        ⟨inter_subset_right, fun h' => h (h'.trans inter_subset_left)⟩)
      omega
    have hsplit := card_sdiff_add_card_inter t e
    obtain ⟨q,hq,hq2⟩ := exists_subset_card_eq (show 2 ≤ (t \ e).card by omega)
    exact ⟨q,mem_insert_of_mem (pc (hq.trans (sdiff_subset_sdiff ht (Subset.refl e))) hq2),
      hq.trans sdiff_subset⟩

private theorem blockPack {K : Finset V} (hK : K.card = 4 ∨ K.card = 5)
    (p : V) (R : Finset V) (hR : R.card ≤ 2) :
    ∃ P : Finset (Finset V), P ⊆ K.powersetCard 3 ∧ 2 * (K.card - 3) = 2 * P.card ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ P, ∀ q ∈ R, q ≠ p → ¬ ({p,q} : Finset V) ⊆ t) := by
  classical
  by_cases hp : p ∈ K
  · rcases hK with hK | hK
    · let t := K.erase p
      have ht : t.card = 3 := by rw [card_erase_of_mem hp,hK]
      refine ⟨{t}, ?_, by simp [hK], ?_, ?_⟩
      · exact singleton_subset_iff.mpr (mem_powersetCard.mpr ⟨erase_subset p K, ht⟩)
      · simp
      · intro u hu q _ _ hs
        rw [mem_singleton.mp hu] at hs
        exact notMem_erase p K (pairSub.mp hs).1
    · have hle : 2 ≤ ((K.erase p) \ R).card := by
        have h := card_le_card (inter_subset_right : K.erase p ∩ R ⊆ R)
        have hd := card_sdiff_add_card_inter (K.erase p) R
        rw [card_erase_of_mem hp,hK] at hd
        omega
      obtain ⟨e,he,he2⟩ := exists_subset_card_eq hle
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he2
      obtain ⟨ha,hb⟩ := pairSub.mp he
      obtain ⟨hac,haR⟩ := mem_sdiff.mp ha
      obtain ⟨hbc,hbR⟩ := mem_sdiff.mp hb
      let t : Finset V := {p,a,b}
      let u := (K.erase p).erase a
      have ht : t.card = 3 := card_eq_three.mpr
        ⟨p,a,b,(mem_erase.mp hac).1.symm,(mem_erase.mp hbc).1.symm,hab,rfl⟩
      have hu : u.card = 3 := by rw [card_erase_of_mem hac,card_erase_of_mem hp,hK]
      have hpu : p ∉ u := fun h => notMem_erase p K (erase_subset _ _ h)
      have hpt : p ∈ t := mem_insert_self _ _
      have htu : t ≠ u := fun h => hpu (h ▸ hpt)
      have hi : (t ∩ u).card ≤ 1 := by
        let : Nonempty V := ⟨p⟩
        apply card_le_one_iff_subset_singleton.mpr
        refine ⟨b,?_⟩
        intro z hz
        obtain ⟨hzt,hzu⟩ := mem_inter.mp hz
        simp only [t,mem_insert,mem_singleton] at hzt
        rcases hzt with rfl | rfl | rfl
        · exact (hpu hzu).elim
        · exact (notMem_erase _ _ hzu).elim
        · simp
      refine ⟨{t,u}, ?_, by simp [hK,htu], ?_, ?_⟩
      · simp only [pairSub]
        exact ⟨mem_powersetCard.mpr ⟨insert_subset hp (pairSub.mpr ⟨erase_subset _ _ hac,erase_subset _ _ hbc⟩), ht⟩,
          mem_powersetCard.mpr ⟨(erase_subset _ _).trans (erase_subset _ _),hu⟩⟩
      · intro k hk l hl hkl
        simp only [mem_insert,mem_singleton] at hk hl
        rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
        · exact (hkl rfl).elim
        · exact hi
        · rwa [inter_comm]
        · exact (hkl rfl).elim
      · intro k hk q hq hqp hsub
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl | rfl
        · have h := (pairSub.mp hsub).2
          simp only [t,mem_insert,mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact hqp rfl
          · exact haR hq
          · exact hbR hq
        · exact hpu (pairSub.mp hsub).1
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by omega)
    obtain ⟨P,hP,hcard,hdis,_⟩ := blockPack hK a ∅ (by simp)
    exact ⟨P,hP,hcard,hdis,fun t ht q _ _ hs => hp ((mem_powersetCard.mp (hP ht)).1 (pairSub.mp hs).1)⟩
termination_by if p ∈ K then 0 else 1
decreasing_by simp [ha,hp]

private theorem blockCoverAll [Fintype V] {D L F : Finset (Finset V)} (hL : Blocks D L)
    (hF : ∀ K ∈ L, ∀ e ∈ F, ∀ f ∈ F, e ⊆ K → f ⊆ K → e = f)
    (h2 : ∀ e ∈ F, e.card = 2) :
    ∃ B, Cover D B ∧ B.card ≤ ∑ K ∈ L, (2 * (K.card - 3)) ∧
      ∀ e ∈ F, (∃ K ∈ L, e ⊆ K) → e ∈ B := by
  classical
  have get (K : {K // K ∈ L}) :
      ∃ B : Finset (Finset V), B ⊆ K.val.powersetCard 2 ∧
        B.card ≤ 2 * (K.val.card - 3) ∧
        (∀ t ⊆ K.val, t.card = 3 → ∃ e ∈ B, e ⊆ t) ∧
        (∀ e ∈ F, e ⊆ K.val → e ∈ B) := by
    have hk := (hL.1 K.val K.property).1
    by_cases h : ∃ e ∈ F, e ⊆ K.val
    · obtain ⟨e,he,heK⟩ := h
      obtain ⟨B,hB,heB,hcard,hhit⟩ := partitionCover hk heK (h2 e he)
      exact ⟨B,hB,hcard,hhit,fun f hf hfK => (hF K.val K.property e he f hf heK hfK) ▸ heB⟩
    · obtain ⟨e,heK,he2⟩ := exists_subset_card_eq (show 2 ≤ K.val.card by omega)
      obtain ⟨B,hB,_,hcard,hhit⟩ := partitionCover hk heK he2
      exact ⟨B,hB,hcard,hhit,fun f hf hfK => (h ⟨f,hf,hfK⟩).elim⟩
  let B (K : {K // K ∈ L}) := Classical.choose (get K)
  have hB (K : {K // K ∈ L}) := Classical.choose_spec (get K)
  refine ⟨L.attach.biUnion B, ⟨?_,?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨K,_,heK⟩ := mem_biUnion.mp he
    exact (hL.1 K.val K.property).2 ((hB K).1 heK)
  · intro t ht
    obtain ⟨K,hK,htK⟩ := hL.2.2 t ht
    obtain ⟨e,he,het⟩ := (hB ⟨K,hK⟩).2.2.1 t htK (tr.mp ht).1
    exact ⟨e,mem_biUnion.mpr ⟨⟨K,hK⟩,mem_attach _ _,he⟩,het⟩
  · refine card_biUnion_le.trans ?_
    exact (sum_le_sum fun K _ => (hB K).2.1).trans_eq (sum_attach L (fun K : Finset V => 2 * (K.card - 3)))
  · rintro e he ⟨K,hK,heK⟩
    exact mem_biUnion.mpr ⟨⟨K,hK⟩,mem_attach _ _,(hB ⟨K,hK⟩).2.2.2 e he heK⟩

private theorem blockPackAll [Fintype V] {D L F : Finset (Finset V)} (hL : Blocks D L)
    (hF : ∀ K ∈ L, ∃ p : V, ∃ R : Finset V, R.card ≤ 2 ∧
      ∀ e ∈ F, e ⊆ K → e.card = 2 → ∃ q ∈ R, q ≠ p ∧ e = {p,q}) :
    ∃ P, Pack D P ∧ (∑ K ∈ L, (2 * (K.card - 3))) = 2 * P.card ∧
      ∀ t ∈ P, ∀ e ∈ F, e.card = 2 → ¬ e ⊆ t := by
  classical
  have get (K : {K // K ∈ L}) :
      ∃ P : Finset (Finset V), P ⊆ K.val.powersetCard 3 ∧ 2 * (K.val.card - 3) = 2 * P.card ∧
        (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
        (∀ t ∈ P, ∀ e ∈ F, e.card = 2 → ¬ e ⊆ t) := by
    obtain ⟨p,R,hR,havoid⟩ := hF K.val K.property
    obtain ⟨P,hP,hcard,hdis,hp⟩ := blockPack (hL.1 K.val K.property).1 p R hR
    refine ⟨P,hP,hcard,hdis,?_⟩
    intro t ht e he he2 het
    obtain ⟨q,hq,hqp,rfl⟩ := havoid e he (het.trans (mem_powersetCard.mp (hP ht)).1) he2
    exact hp t ht q hq hqp het
  let P (K : {K // K ∈ L}) := Classical.choose (get K)
  have hP (K : {K // K ∈ L}) := Classical.choose_spec (get K)
  have cross {K W : {K // K ∈ L}} (hKW : K ≠ W)
      {t u} (ht : t ∈ P K) (hu : u ∈ P W) : (t ∩ u).card ≤ 1 :=
    (card_le_card (inter_subset_inter (mem_powersetCard.mp ((hP K).1 ht)).1
      (mem_powersetCard.mp ((hP W).1 hu)).1)).trans
        (hL.2.1 K.val K.property W.val W.property (fun h => hKW (Subtype.ext h)))
  refine ⟨L.attach.biUnion P, ⟨?_,?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨K,_,htK⟩ := mem_biUnion.mp ht
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ((hP K).1 htK)
    exact tr.mpr ⟨hcard,fun e he => (hL.1 K.val K.property).2
      (pc ((mem_powersetCard.mp he).1.trans hsub) (mem_powersetCard.mp he).2)⟩
  · intro t ht u hu htu
    obtain ⟨K,_,htK⟩ := mem_biUnion.mp ht
    obtain ⟨W,_,huW⟩ := mem_biUnion.mp hu
    by_cases h : K = W
    · subst W
      exact (hP K).2.2.1 t htK u huW htu
    · exact cross h htK huW
  · rw [card_biUnion (fun K _ W _ hKW => disjoint_left.mpr (fun _ ht hu => by
        have hi := cross hKW ht hu
        rw [inter_self,(mem_powersetCard.mp ((hP K).1 ht)).2] at hi
        omega)), ← sum_attach L (fun K => 2 * (K.card - 3))]
    have twice (n : ℕ) : 2 * n = n + n := by omega
    calc
      _ = ∑ K ∈ L.attach, 2 * (P K).card :=
        sum_congr rfl fun K _ => (hP K).2.1
      _ = _ := by simp only [twice, sum_add_distrib]
  · intro t ht e he he2
    obtain ⟨K,_,htK⟩ := mem_biUnion.mp ht
    exact (hP K).2.2.2 t htK e he he2

private theorem combine [Fintype V] {D E P Q : Finset (Finset V)} (hDE : D ⊆ E)
    (hP : Pack D P) (hQ : Pack E Q)
    (hcross : ∀ t ∈ P, ∀ u ∈ Q, (t ∩ u).card ≤ 1) :
    Pack E (P ∪ Q) ∧ (P ∪ Q).card = P.card + Q.card := by
  refine ⟨⟨union_subset (fun t ht => tr.mpr ⟨(tr.mp (hP.1 ht)).1,
    (tr.mp (hP.1 ht)).2.trans hDE⟩) hQ.1, ?_⟩, ?_⟩
  · intro t ht u hu hn
    rcases mem_union.mp ht with ht | ht <;> rcases mem_union.mp hu with hu | hu
    · exact hP.2 t ht u hu hn
    · exact hcross t ht u hu
    · rw [inter_comm]
      exact hcross u hu t ht
    · exact hQ.2 t ht u hu hn
  · apply card_union_of_disjoint
    exact disjoint_left.mpr fun _ ht hu => by
      have h := hcross _ ht _ hu
      rw [inter_self,(tr.mp (hP.1 ht)).1] at h
      omega


private theorem sides {e : Finset V} {a b c : V} (h2 : e.card = 2)
    (he : e ⊆ {a,b,c}) : e = {a,b} ∨ e = {a,c} ∨ e = {b,c} := by
  obtain ⟨u,w,huw,rfl⟩ := card_eq_two.mp h2
  have hu := (pairSub.mp he).1
  have hw := (pairSub.mp he).2
  simp only [mem_insert,mem_singleton] at hu hw
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
  all_goals first | contradiction | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr rfl) | (rw [pair_comm]; simp)

private theorem threePack [Fintype V] {E : Finset (Finset V)} {a b c : Finset V}
    (ha : a ∈ Tr E) (hb : b ∈ Tr E) (hc : c ∈ Tr E)
    (hab : (a ∩ b).card ≤ 1) (hac : (a ∩ c).card ≤ 1) (hbc : (b ∩ c).card ≤ 1) :
    Pack E {a,b,c} ∧ ({a,b,c} : Finset (Finset V)).card = 3 := by
  have ne {s t : Finset V} (hs : s ∈ Tr E) (hi : (s ∩ t).card ≤ 1) : s ≠ t := by
    rintro rfl
    rw [inter_self,(tr.mp hs).1] at hi
    omega
  refine ⟨⟨insert_subset ha (pairSub.mpr ⟨hb,hc⟩),?_⟩,
    card_eq_three.mpr ⟨a,b,c,ne ha hab,ne ha hac,ne hb hbc,rfl⟩⟩
  intro t ht u hu hn
  simp only [mem_insert,mem_singleton] at ht hu
  rcases ht with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
    first | exact (hn rfl).elim | exact hab | exact hac | exact hbc |
      rwa [inter_comm]

private theorem overlapTriples {a b c d e f m : V}
    (h : ∀ z, (z = a ∨ z = b ∨ z = c) → (z = d ∨ z = e ∨ z = f) → z = m) :
    (({a,b,c} : Finset V) ∩ {d,e,f}).card ≤ 1 := by
  let : Nonempty V := ⟨m⟩
  apply card_le_one_iff_subset_singleton.mpr
  exact ⟨m,fun z hz => mem_singleton.mpr
    (h z (by simpa using (mem_inter.mp hz).1) (by simpa using (mem_inter.mp hz).2))⟩

end TuzaUnsupportedPair

open TuzaUnsupportedPair in
theorem Conjectures.Erdos.TuzaUnsupportedPairExchange : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E M : Finset (Finset V)) (v : V) (C : Finset V),
    let tri := fun D : Finset (Finset V) =>
      ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
    let pack := fun (D P : Finset (Finset V)) =>
      P ⊆ tri D ∧ (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)
    let cover := fun (D B : Finset (Finset V)) =>
      B ⊆ D ∧ (∀ t ∈ tri D, ∃ e ∈ B, e ⊆ t)
    let slack := fun D : Finset (Finset V) =>
      ∃ P B : Finset (Finset V), pack D P ∧ cover D B ∧ B.card + 1 ≤ 2 * P.card
    let blocks := fun (D L : Finset (Finset V)) =>
      (∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D) ∧
      (∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1) ∧
      (∀ t ∈ tri D, ∃ K ∈ L, t ⊆ K)
    let bp := fun D : Finset (Finset V) => ∃ L, blocks D L
    let internalEdge := fun (D : Finset (Finset V)) (K e : Finset V) =>
      e ∈ K.powersetCard 2 ∧ (∀ t ∈ tri D, e ⊆ t → t ⊆ K)
    let adjacent := fun (D : Finset (Finset V)) (K : Finset V) =>
      ∃ e f : Finset V, e ≠ f ∧ (e ∩ f).Nonempty ∧ internalEdge D K e ∧ internalEdge D K f
    let bad := fun (D : Finset (Finset V)) (r : ℕ) =>
      ∃ K : Finset V, K.card = r ∧ K.powersetCard 2 ⊆ D ∧ adjacent D K
    let supp := fun D : Finset (Finset V) => D.biUnion (fun e => e)
    let link := fun (D : Finset (Finset V)) (v : V) =>
      D.filter (fun e => v ∉ e ∧ ∀ x ∈ e, ({v, x} : Finset V) ∈ D)
    let cert := fun (L M : Finset (Finset V)) (C : Finset V) =>
      M.Nonempty ∧ M ⊆ L ∧ C ⊆ supp L ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ L \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty)
    let Y := E.filter (fun e => e ∉ M ∧ ¬(v ∈ e ∧ (e ∩ supp M).Nonempty))
    let mark := fun (x i : V) =>
      x ∈ supp M ∧ i ∈ supp M ∧ i ∉ C ∧ ({x, i} : Finset V) ∈ link E v \ M ∧
      ¬ ∃ t ∈ tri Y, ({x, i} : Finset V) ⊆ t
    (∀ e ∈ E, e.card = 2) →
    (∀ e ∈ E, 2 ≤ ((tri E).filter (fun t => e ⊆ t)).card) →
    cert (link E v) M C → bp Y →
    (∃ x ∈ C, ∃ i : V, mark x i) →
    slack E ∨ bad E 4 ∨ bad E 5) := by
  classical
  intro V _ _ E M v C tri pack cover slack blocks bp internalEdge adjacent bad supp link cert Y mark
    hE hdeg hcert hbp hmark
  obtain ⟨_,hML,hCs,hCM,hMd,hCert⟩ := hcert
  obtain ⟨L,hL⟩ := hbp
  change Blocks Y L at hL
  change (∀ e ∈ E, 2 ≤ ((Tr E).filter (fun t => e ⊆ t)).card) at hdeg
  change (∃ P B, Pack E P ∧ Cover E B ∧ B.card + 1 ≤ 2 * P.card) ∨ _ ∨ _
  let S := supp M
  let spoke (a : V) : Finset V := {v,a}
  have yE : Y ⊆ E := fun _ h => (mem_filter.mp h).1
  have linkData {e : Finset V} (he : e ∈ link E v) :
      e ∈ E ∧ v ∉ e ∧ ∀ a ∈ e, spoke a ∈ E := mem_filter.mp he
  have mE : M ⊆ E := fun _ h => (linkData (hML h)).1
  have memS {a : V} {e : Finset V} (he : e ∈ M) (ha : a ∈ e) : a ∈ S :=
    mem_biUnion.mpr ⟨e,he,ha⟩
  have vS : v ∉ S := by
    intro hv
    obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
    exact (linkData (hML he)).2.1 hve
  have spokeS {a : V} (ha : a ∈ S) : Edge E v a := by
    obtain ⟨e,he,hae⟩ := mem_biUnion.mp ha
    exact (linkData (hML he)).2.2 a hae
  have mUnique {e f : Finset V} (he : e ∈ M) (hf : f ∈ M) {a : V}
      (ha : a ∈ e) (hb : a ∈ f) : e = f := by
    by_contra hn
    exact disjoint_left.mp (hMd e he f hf hn) ha hb
  have noRim {K e : Finset V} (hK : K ∈ L) (he : e ∈ M) : ¬ e ⊆ K := by
    intro hes
    exact (mem_filter.mp ((hL.1 K hK).2 (pc hes (hE e (mE he))))).2.1 he
  have noSpoke {K : Finset V} (hK : K ∈ L) {a : V} (ha : a ∈ S) :
      ¬ ({v,a} : Finset V) ⊆ K := by
    intro hs
    have hav : v ≠ a := fun h => vS (h ▸ ha)
    exact (mem_filter.mp ((hL.1 K hK).2 (pc hs (pairCard hav)))).2.2
      ⟨by simp,⟨a,mem_inter.mpr ⟨by simp,ha⟩⟩⟩
  have neighborV {t : Finset V} (ht : t ∈ Tr E) (hv : v ∈ t) :
      t.erase v ∈ link E v := by
    have hc : (t.erase v).card = 2 := by rw [card_erase_of_mem hv,(tr.mp ht).1]
    refine mem_filter.mpr ⟨(tr.mp ht).2 (pc (erase_subset _ _) hc),notMem_erase _ _,?_⟩
    intro a ha
    exact (tr.mp ht).2 (pc (pairSub.mpr ⟨hv,erase_subset _ _ ha⟩)
      (pairCard (mem_erase.mp ha).1.symm))
  have throughV {e : Finset V} (he : e ∈ M) : insert v e ∈ Tr E := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hE e (mE he))
    have ha : a ∈ S := memS he (by simp)
    have hb : b ∈ S := memS he (by simp)
    exact triangle (fun h => vS (h ▸ ha)) (fun h => vS (h ▸ hb)) hab
      (spokeS ha) (spokeS hb) (mE he)
  let U := C.image spoke
  have uE : U ⊆ E := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨f,hf,haf⟩ := mem_biUnion.mp (hCs ha)
    exact (linkData hf).2.2 a haf
  have uCard : U.card ≤ M.card := card_image_le.trans hCM
  have classified {t : Finset V} (ht : t ∈ Tr E) :
      t ∈ Tr Y ∨ (∃ e ∈ U, e ⊆ t) ∨ ∃ e ∈ M, e ⊆ t := by
    by_cases hr : ∃ e ∈ M, e ⊆ t
    · exact Or.inr (Or.inr hr)
    by_cases hv : v ∈ t ∧ (t ∩ S).Nonempty
    · obtain ⟨hvt,a,ha⟩ := hv
      obtain ⟨hat,haS⟩ := mem_inter.mp ha
      have hav : a ≠ v := fun h => vS (h ▸ haS)
      have hlink := neighborV ht hvt
      have hnot : t.erase v ∉ M := fun h => hr ⟨_,h,erase_subset _ _⟩
      obtain ⟨b,hb⟩ := hCert _ (mem_sdiff.mpr ⟨hlink,hnot⟩)
        ⟨a,mem_inter.mpr ⟨mem_erase.mpr ⟨hav,hat⟩,haS⟩⟩
      exact Or.inr (Or.inl ⟨spoke b,mem_image_of_mem _ (mem_inter.mp hb).2,
        pairSub.mpr ⟨hvt,erase_subset _ _ (mem_inter.mp hb).1⟩⟩)
    · refine Or.inl (tr.mpr ⟨(tr.mp ht).1,?_⟩)
      intro e he
      have hs := (mem_powersetCard.mp he).1
      exact mem_filter.mpr ⟨(tr.mp ht).2 he,fun h => hr ⟨e,h,hs⟩,fun h =>
        hv ⟨hs h.1,Nonempty.mono (inter_subset_inter hs (Subset.refl S)) h.2⟩⟩
  have rimCross {t e : Finset V} (ht : t ∈ Tr Y) (he : e ∈ M) :
      (t ∩ insert v e).card ≤ 1 := by
    refine small (fun f hf hft hfe => ?_)
    have hy := mem_filter.mp ((tr.mp ht).2 (pc hft hf))
    by_cases hvf : v ∈ f
    · obtain ⟨a,haf,hav⟩ := exists_mem_notMem_of_card_lt_card
        (show ({v} : Finset V).card < f.card by simp [hf])
      have ha := mem_of_mem_insert_of_ne (hfe haf) (fun h => hav (by simp [h]))
      exact hy.2.2 ⟨hvf,⟨a,mem_inter.mpr ⟨haf,memS he ha⟩⟩⟩
    · have hsub := (subset_insert_iff_of_notMem hvf).mp hfe
      have hfeq := eq_of_subset_of_card_le hsub (by rw [hf,hE e (mE he)])
      exact hy.2.1 (hfeq.symm ▸ he)
  have base (N : Finset (Finset V)) (hN : N ⊆ M) :
      Pack E (N.image (insert v)) ∧ (N.image (insert v)).card = N.card := by
    have inj (e f : Finset V) (he : e ∈ N) (hf : f ∈ N)
        (h : insert v e = insert v f) : e = f := by
      have h1 := congrArg (fun t : Finset V => t.erase v) h
      simpa only [erase_insert (linkData (hML (hN he))).2.1,
        erase_insert (linkData (hML (hN hf))).2.1] using h1
    refine ⟨⟨?_,?_⟩,card_image_of_injOn (fun e he f hf h => inj e f he hf h)⟩
    · rintro t ht
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      exact throughV (hN he)
    · intro t ht u hu hn
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
      have hd := hMd e (hN he) f (hN hf) (fun h => hn (congrArg (insert v) h))
      refine card_le_one_iff.mpr (fun {a b} ha hb => ?_)
      have unique {w : V} (hw : w ∈ insert v e ∩ insert v f) : w = v := by
        by_contra h
        exact disjoint_left.mp hd (mem_of_mem_insert_of_ne (mem_inter.mp hw).1 h)
          (mem_of_mem_insert_of_ne (mem_inter.mp hw).2 h)
      exact (unique ha).trans (unique hb).symm
  have coverAll {B : Finset (Finset V)} (hB : Cover Y B) : Cover E ((B ∪ U) ∪ M) := by
    refine ⟨union_subset (union_subset (hB.1.trans yE) uE) mE,?_⟩
    intro t ht
    rcases classified ht with hy | ⟨e,he,het⟩ | ⟨e,he,het⟩
    · obtain ⟨e,he,het⟩ := hB.2 t hy
      exact ⟨e,mem_union_left _ (mem_union_left _ he),het⟩
    · exact ⟨e,mem_union_left _ (mem_union_right _ he),het⟩
    · exact ⟨e,mem_union_right _ he,het⟩
  let cost := ∑ K ∈ L, (2 * (K.card - 3))
  have emptyAvoid : ∀ K ∈ L, ∃ p : V, ∃ R : Finset V, R.card ≤ 2 ∧
      ∀ e ∈ (∅ : Finset (Finset V)), e ⊆ K → e.card = 2 →
        ∃ q ∈ R, q ≠ p ∧ e = {p,q} :=
    fun _ _ => ⟨v,∅,by simp,fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨P₀,hP₀,hCost₀,_⟩ := blockPackAll hL emptyAvoid
  have hCost₀ : cost = 2 * P₀.card := hCost₀
  obtain ⟨B₀,hB₀,hBc₀,_⟩ := blockCoverAll hL (F := ∅)
    (fun _ _ _ he => (notMem_empty _ he).elim) (fun _ he => (notMem_empty _ he).elim)
  have hBc₀ : B₀.card ≤ cost := hBc₀
  obtain ⟨hPM,hPMc⟩ := base M (Subset.refl _)
  obtain ⟨hBase,hBaseCard⟩ := combine yE hP₀ hPM (by
    intro t ht u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    exact rimCross (hP₀.1 ht) he)
  by_cases hslack : ∃ P B, Pack E P ∧ Cover E B ∧ B.card + 1 ≤ 2 * P.card
  · exact Or.inl hslack
  right
  have noSlack {P B : Finset (Finset V)} (hP : Pack E P) (hB : Cover E B) :
      2 * P.card ≤ B.card := by
    by_contra h
    exact hslack ⟨P,B,hP,hB,by omega⟩
  have maxBase {P : Finset (Finset V)} (hP : Pack E P) :
      2 * P.card ≤ cost + 2 * M.card := by
    have h := noSlack hP (coverAll hB₀)
    have h₁ := card_union_le B₀ U
    have h₂ := card_union_le (B₀ ∪ U) M
    omega
  let Supported (a b : V) : Prop := ∃ K ∈ L, ({a,b} : Finset V) ⊆ K
  have supportTri {a b : V} (h : Supported a b) (hab : a ≠ b) :
      ∃ t ∈ Tr Y, ({a,b} : Finset V) ⊆ t := by
    obtain ⟨K,hK,hs⟩ := h
    have hK' := (hL.1 K hK).1
    obtain ⟨w,hwK,hwn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a,b} : Finset V).card < K.card by rw [pairCard hab]; omega)
    have hw : w ≠ a ∧ w ≠ b := by simpa using hwn
    have ht : ({a,b,w} : Finset V) ⊆ K :=
      insert_subset (pairSub.mp hs).1 (pairSub.mpr ⟨(pairSub.mp hs).2,hwK⟩)
    exact ⟨{a,b,w}, tr.mpr ⟨card_eq_three.mpr ⟨a,b,w,hab,hw.1.symm,hw.2.symm,rfl⟩,
      fun e he => (hL.1 K hK).2
        (pc ((mem_powersetCard.mp he).1.trans ht) (mem_powersetCard.mp he).2)⟩, by simp⟩
  have outsideEdge {a b w : V} (hm : ({a,b} : Finset V) ∈ M)
      (haw : w ≠ a) (hbw : w ≠ b) (hwv : w ≠ v) (he : Edge E a w) :
      Edge Y a w := by
    have ha : a ∈ S := memS hm (by simp)
    have hav : v ≠ a := fun h => vS (h ▸ ha)
    refine mem_filter.mpr ⟨he,fun hf => ?_,fun h => ?_⟩
    · have heq := mUnique hf hm (a := a) (by simp) (by simp)
      have hw : w ∈ ({a,b} : Finset V) := heq ▸ (by simp : w ∈ ({a,w} : Finset V))
      simp [haw,hbw] at hw
    · simpa [hav,hwv.symm] using h.1
  have pageEdges {a b w : V} (hm : ({a,b} : Finset V) ∈ M)
      (hwa : w ≠ a) (hwb : w ≠ b) (hwv : w ≠ v)
      (ha : Edge E a w) (hb : Edge E b w) : Edge Y a w ∧ Edge Y b w :=
    ⟨outsideEdge hm hwa hwb hwv ha,
      outsideEdge (show ({b,a} : Finset V) ∈ M by rwa [pair_comm]) hwb hwa hwv hb⟩
  let Page (a b w : V) : Prop :=
    w ≠ a ∧ w ≠ b ∧ w ≠ v ∧ Edge E a w ∧ Edge E b w
  -- Force one side of each page into its block cover, then omit the matching edge.
  have coverDrop {a b : V} (hab : a ≠ b) (hm : ({a,b} : Finset V) ∈ M) (haC : a ∈ C)
      (allSupported : ∀ w, Page a b w → Supported a w ∨ Supported b w) : False := by
    let W := (univ : Finset V).filter (Page a b)
    have choices (w : {w // w ∈ W}) :
        ∃ e : Finset V, (e = {a,w.val} ∨ e = {b,w.val}) ∧ ∃ K ∈ L, e ⊆ K := by
      rcases allSupported w.val (mem_filter.mp w.property).2 with h | h
      · exact ⟨{a,w.val},Or.inl rfl,h⟩
      · exact ⟨{b,w.val},Or.inr rfl,h⟩
    let pick (w : {w // w ∈ W}) := Classical.choose (choices w)
    have hpick (w : {w // w ∈ W}) := Classical.choose_spec (choices w)
    let F := W.attach.image pick
    have valid {e : Finset V} (he : e ∈ F) :
        ∃ w : {w // w ∈ W}, e = pick w ∧ (e = {a,w.val} ∨ e = {b,w.val}) := by
      obtain ⟨w,_,rfl⟩ := mem_image.mp he
      exact ⟨w,rfl,(hpick w).1⟩
    -- Two distinct apices in a block would put the opposite endpoint there too.
    have onePer : ∀ K ∈ L, ∀ e ∈ F, ∀ f ∈ F, e ⊆ K → f ⊆ K → e = f := by
      intro K hK e he f hf heK hfK
      obtain ⟨w,hew,hsw⟩ := valid he
      obtain ⟨z,hfz,hsz⟩ := valid hf
      by_cases hwz : w.val = z.val
      · exact hew.trans ((congrArg pick (Subtype.ext hwz)).trans hfz.symm)
      have hwK : w.val ∈ K := heK (by rcases hsw with rfl | rfl <;> simp)
      have hzK : z.val ∈ K := hfK (by rcases hsz with rfl | rfl <;> simp)
      have hw : Page a b w.val := (mem_filter.mp w.property).2
      have hz : Page a b z.val := (mem_filter.mp z.property).2
      have hwY := pageEdges hm hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2
      have hzY := pageEdges hm hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2
      have opposite {c d : V} (hc : c ∈ K) (hr : ({c,d} : Finset V) ∈ M)
          (hdw : w.val ≠ d) (hdz : z.val ≠ d)
          (hdwY : Edge Y d w.val) (hdzY : Edge Y d z.val) : False := by
        have hwzY : Edge Y w.val z.val := (hL.1 K hK).2
          (pc (pairSub.mpr ⟨hwK,hzK⟩) (pairCard hwz))
        obtain ⟨J,hJ,htJ⟩ := hL.2.2 _ (triangle hdw.symm hdz.symm hwz hdwY hdzY hwzY)
        have heq := sameBlock (pairCard hwz) (pairSub.mpr ⟨hwK,hzK⟩)
          (pairSub.mpr ⟨htJ (by simp),htJ (by simp)⟩) (hL.2.1 K hK J hJ)
        exact noRim hK hr (pairSub.mpr ⟨hc,heq.symm ▸ htJ (by simp)⟩)
      exfalso
      rcases hsw with rfl | rfl
      · exact opposite ((pairSub.mp heK).1) hm hw.2.1 hz.2.1 hwY.2 hzY.2
      · exact opposite ((pairSub.mp heK).1)
          (show ({b,a} : Finset V) ∈ M by rwa [pair_comm]) hw.1 hz.1 hwY.1 hzY.1
    have f2 : ∀ e ∈ F, e.card = 2 := by
      intro e he
      obtain ⟨w,_,hw⟩ := valid he
      have hw' : Page a b w.val := (mem_filter.mp w.property).2
      rcases hw with rfl | rfl
      · exact pairCard hw'.1.symm
      · exact pairCard hw'.2.1.symm
    obtain ⟨B,hB,hBc,hForce⟩ := blockCoverAll hL onePer f2
    have hBc : B.card ≤ cost := hBc
    let r : Finset V := {a,b}
    have hcov : Cover E ((B ∪ U) ∪ M.erase r) := by
      refine ⟨union_subset (union_subset (hB.1.trans yE) uE)
        ((erase_subset _ _).trans mE),?_⟩
      intro t ht
      rcases classified ht with hy | ⟨e,he,het⟩ | ⟨e,he,het⟩
      · obtain ⟨e,he,het⟩ := hB.2 t hy
        exact ⟨e,mem_union_left _ (mem_union_left _ he),het⟩
      · exact ⟨e,mem_union_left _ (mem_union_right _ he),het⟩
      · by_cases hr : e = r
        · subst e
          obtain ⟨w,hwa,hwb,rfl,haw,hbw⟩ := page hab ht het
          by_cases hwv : w = v
          · subst w
            exact ⟨spoke a,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ haC)),
              pairSub.mpr ⟨by simp,by simp⟩⟩
          · have hwW : w ∈ W := mem_filter.mpr ⟨mem_univ _,hwa,hwb,hwv,haw,hbw⟩
            let z : {w // w ∈ W} := ⟨w,hwW⟩
            have hzF : pick z ∈ F := mem_image_of_mem _ (mem_attach _ _)
            refine ⟨pick z,mem_union_left _ (mem_union_left _ (hForce _ hzF (hpick z).2)),?_⟩
            have hh : pick z = {a,z.val} ∨ pick z = {b,z.val} := (hpick z).1
            rcases hh with h | h <;> rw [h] <;>
              exact pairSub.mpr ⟨by simp,by simp [z]⟩
        · exact ⟨e,mem_union_right _ (mem_erase.mpr ⟨hr,he⟩),het⟩
    have hc := noSlack hBase hcov
    rw [hBaseCard,hPMc] at hc
    have h₁ := card_union_le B U
    have h₂ := card_union_le (B ∪ U) (M.erase r)
    rw [card_erase_of_mem (show r ∈ M from hm)] at h₂
    have hpos := card_pos.mpr (show M.Nonempty from ⟨r,hm⟩)
    omega
  have unsupportedPage {a b : V} (hab : a ≠ b) (hm : ({a,b} : Finset V) ∈ M) (ha : a ∈ C) :
      ∃ w, Page a b w ∧ ¬ Supported a w ∧ ¬ Supported b w := by
    by_contra hn
    exact coverDrop hab hm ha (fun w hw => by
      by_contra h
      exact hn ⟨w,hw,fun ha => h (Or.inl ha),fun hb => h (Or.inr hb)⟩)
  have later {a b : V} (hab : a ≠ b) (he : Edge E a b) :
      ∃ w, Page a b w := by
    let T := (Tr E).filter (fun t => ({a,b} : Finset V) ⊆ t)
    have hT : 2 ≤ T.card := hdeg _ he
    obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({({a,b,v} : Finset V)} : Finset (Finset V)).card < T.card by simp; omega)
    obtain ⟨w,hwa,hwb,rfl,haw,hbw⟩ := page hab (mem_filter.mp ht).1 (mem_filter.mp ht).2
    exact ⟨w,hwa,hwb,fun h => hn (by simp [h]),haw,hbw⟩
  have unsupportedApex {a b w : V} (hab : a ≠ b) (hw : Page a b w)
      (haS : a ∈ S) (hbS : b ∈ S) (he : Edge E a b)
      (hnM : ({a,b} : Finset V) ∉ M) (hn : ¬ Supported a b) :
      ({a,w} : Finset V) ∈ M ∨ ({b,w} : Finset V) ∈ M := by
    by_contra h
    have hav : v ≠ a := fun h => vS (h ▸ haS)
    have hbv : v ≠ b := fun h => vS (h ▸ hbS)
    have ht := triangle hab hw.1.symm hw.2.1.symm
      he hw.2.2.2.1 hw.2.2.2.2
    have hy : ({a,b,w} : Finset V) ∈ Tr Y := by
      refine tr.mpr ⟨(tr.mp ht).1,?_⟩
      intro e he
      have hs := (mem_powersetCard.mp he).1
      refine mem_filter.mpr ⟨(tr.mp ht).2 he,?_,fun h => ?_⟩
      · intro hm
        rcases sides (mem_powersetCard.mp he).2 hs with rfl | rfl | rfl
        · exact hnM hm
        · exact h (Or.inl hm)
        · exact h (Or.inr hm)
      · have hv := hs h.1
        simp [hav,hbv,hw.2.2.1.symm] at hv
    obtain ⟨K,hK,hs⟩ := hL.2.2 _ hy
    exact hn ⟨K,hK,pairSub.mpr ⟨hs (by simp),hs (by simp)⟩⟩
  let Outside (a b c d w : V) : Prop := Page a b w ∧ w ≠ c ∧ w ≠ d
  have sep {a b c d : V} (hab : ({a,b} : Finset V) ∈ M) (hcd : ({c,d} : Finset V) ∈ M)
      (hne : ({a,b} : Finset V) ≠ {c,d}) : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    have hd := disjoint_left.mp (hMd _ hab _ hcd hne)
    refine ⟨?_,?_,?_,?_⟩ <;> intro h
    · subst c; exact hd (by simp : a ∈ ({a,b} : Finset V)) (by simp)
    · subst d; exact hd (by simp : a ∈ ({a,b} : Finset V)) (by simp)
    · subst c; exact hd (by simp : b ∈ ({a,b} : Finset V)) (by simp)
    · subst d; exact hd (by simp : b ∈ ({a,b} : Finset V)) (by simp)
  have noAugment {r s : Finset V} (hr : r ∈ M) (hs : s ∈ M) (hrs : r ≠ s)
      {T : Finset (Finset V)} (hT : Pack E T) (hTc : T.card = 3)
      (hcross : ∀ t ∈ T, ∀ e ∈ M, e ≠ r → e ≠ s → (t ∩ insert v e).card ≤ 1)
      (avoid : ∀ K ∈ L, ∃ p : V, ∃ R : Finset V, R.card ≤ 2 ∧
        ∀ t ∈ T, ∀ e : Finset V, e ⊆ t → e ⊆ K → e.card = 2 →
          ∃ q ∈ R, q ≠ p ∧ e = {p,q}) : False := by
    let N := (M.erase r).erase s
    have hN : N ⊆ M := (erase_subset _ _).trans (erase_subset _ _)
    have hNc : N.card = M.card - 1 - 1 := by
      dsimp only [N]
      rw [card_erase_of_mem (mem_erase.mpr ⟨hrs.symm,hs⟩),card_erase_of_mem hr]
    have hM2 : 2 ≤ M.card := (pairCard hrs).symm.le.trans
      (card_le_card (pairSub.mpr ⟨hr,hs⟩))
    let F := T.biUnion (fun t => t.powersetCard 2)
    obtain ⟨P,hP,hcost,havoid⟩ := blockPackAll (F := F) hL (by
      intro K hK
      obtain ⟨p,R,hR,h⟩ := avoid K hK
      refine ⟨p,R,hR,?_⟩
      intro e he heK h2
      obtain ⟨t,ht,het⟩ := mem_biUnion.mp he
      exact h t ht e (mem_powersetCard.mp het).1 heK h2)
    have hcost : cost = 2 * P.card := hcost
    obtain ⟨hQ,hQc⟩ := base N hN
    obtain ⟨hQ',hQ'c⟩ := combine (Subset.refl E) hT hQ (by
      intro t ht u hu
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      exact hcross t ht e (hN he) (mem_erase.mp (mem_erase.mp he).2).1 (mem_erase.mp he).1)
    obtain ⟨hfinal,hfinalc⟩ := combine yE hP hQ' (by
      intro t ht u hu
      rcases mem_union.mp hu with hu | hu
      · exact small fun e h2 het heu => havoid t ht e
          (mem_biUnion.mpr ⟨u,hu,pc heu h2⟩) h2 het
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hu
        exact rimCross (hP.1 ht) (hN he))
    have h := maxBase hfinal
    rw [hfinalc,hQ'c,hQc,hTc,hNc] at h
    omega
  have otherRim {r s e : Finset V} (hr : r ∈ M) (hs : s ∈ M) (he : e ∈ M)
      (her : e ≠ r) (hes : e ≠ s) {z : V} (hz : z ∈ r ∨ z ∈ s) : z ∉ e := by
    intro hz'
    rcases hz with hz | hz
    · exact her (mUnique he hr hz' hz)
    · exact hes (mUnique he hs hz' hz)
  have baseOverlap {e : Finset V} {a b w : V} (ha : a ∉ e) (hb : b ∉ e)
      (hav : a ≠ v) (hbv : b ≠ v) :
      (({a,b,w} : Finset V) ∩ insert v e).card ≤ 1 := by
    refine card_le_one_iff.mpr (fun {p q} hp hq => ?_)
    have onlyW {z : V} (hz : z ∈ ({a,b,w} : Finset V) ∩ insert v e) : z = w := by
      obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
      simp only [mem_insert,mem_singleton] at hz₁
      rcases hz₁ with rfl | rfl | rfl
      · exact (ha (mem_of_mem_insert_of_ne hz₂ hav)).elim
      · exact (hb (mem_of_mem_insert_of_ne hz₂ hbv)).elim
      · rfl
    exact (onlyW hp).trans (onlyW hq).symm
  have baseOverlapV {e : Finset V} {a b : V} (ha : a ∉ e) (hb : b ∉ e) :
      (({v,a,b} : Finset V) ∩ insert v e).card ≤ 1 := by
    refine card_le_one_iff.mpr (fun {p q} hp hq => ?_)
    have onlyV {z : V} (hz : z ∈ ({v,a,b} : Finset V) ∩ insert v e) : z = v := by
      obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
      simp only [mem_insert,mem_singleton] at hz₁
      rcases hz₁ with rfl | rfl | rfl
      · rfl
      · by_contra hn
        exact ha (mem_of_mem_insert_of_ne hz₂ hn)
      · by_contra hn
        exact hb (mem_of_mem_insert_of_ne hz₂ hn)
    exact (onlyV hp).trans (onlyV hq).symm
  have avoidTwo {K : Finset V} {a b p w : V} (hK : K ∈ L)
      (hm : ({a,b} : Finset V) ∈ M) (hpa : p ≠ a) (hpb : p ≠ b) (hpw : p ≠ w) :
      ∃ R : Finset V, R.card ≤ 2 ∧ ∀ e : Finset V, e ⊆ K →
        (e = {a,p} ∨ e = {b,p} ∨ e = {p,w}) → ∃ q ∈ R, q ≠ p ∧ e = {p,q} := by
    have hn := noRim hK hm
    by_cases ha : a ∈ K
    · refine ⟨{a,w},(card_insert_le _ _).trans (by simp),?_⟩
      rintro e he (rfl | rfl | rfl)
      · exact ⟨a,by simp,hpa.symm,pair_comm _ _⟩
      · exact (hn (pairSub.mpr ⟨ha,(pairSub.mp he).1⟩)).elim
      · exact ⟨w,by simp,hpw.symm,rfl⟩
    · refine ⟨{b,w},(card_insert_le _ _).trans (by simp),?_⟩
      rintro e he (rfl | rfl | rfl)
      · exact (ha (pairSub.mp he).1).elim
      · exact ⟨b,by simp,hpb.symm,pair_comm _ _⟩
      · exact ⟨w,by simp,hpw.symm,rfl⟩
  -- The three new triangles use at most two incident edges in any old block.
  have commonExchange {a b c d w : V}
      (hab : a ≠ b) (hcd : c ≠ d)
      (hm₁ : ({a,b} : Finset V) ∈ M) (hm₂ : ({c,d} : Finset V) ∈ M)
      (hne : ({a,b} : Finset V) ≠ {c,d})
      (hac : Edge E a c) (hbc : Edge E b c) (had : Edge E a d)
      (hw : Outside c d a b w) : False := by
    obtain ⟨hac',had',hbc',hbd'⟩ := sep hm₁ hm₂ hne
    have as : a ∈ S := memS hm₁ (by simp)
    have bs : b ∈ S := memS hm₁ (by simp)
    have cs : c ∈ S := memS hm₂ (by simp)
    have ds : d ∈ S := memS hm₂ (by simp)
    have av : a ≠ v := fun h => vS (h ▸ as)
    have bv : b ≠ v := fun h => vS (h ▸ bs)
    have cv : c ≠ v := fun h => vS (h ▸ cs)
    have dv : d ≠ v := fun h => vS (h ▸ ds)
    obtain ⟨⟨hwc,hwd,hwv,hcw,hdw⟩,hwa,hwb⟩ := hw
    obtain ⟨hT,hTc⟩ := threePack
      (triangle hab hac' hbc' (mE hm₁) hac hbc)
      (triangle hcd hwc.symm hwd.symm (mE hm₂) hcw hdw)
      (triangle av.symm dv.symm had' (spokeS as) (spokeS ds) had)
      (overlapTriples (m := c) (by grind only []))
      (overlapTriples (m := a) (by grind only []))
      (overlapTriples (m := d) (by grind only []))
    refine noAugment hm₁ hm₂ hne hT hTc ?_ ?_
    · intro t ht e he her hes
      have ha := otherRim hm₁ hm₂ he her hes (z := a) (Or.inl (by simp))
      have hb := otherRim hm₁ hm₂ he her hes (z := b) (Or.inl (by simp))
      have hc := otherRim hm₁ hm₂ he her hes (z := c) (Or.inr (by simp))
      have hd := otherRim hm₁ hm₂ he her hes (z := d) (Or.inr (by simp))
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact baseOverlap ha hb av bv
      · exact baseOverlap hc hd cv dv
      · exact baseOverlapV ha hd
    · intro K hK
      have noab := noRim hK hm₁
      have nocd := noRim hK hm₂
      have nova := noSpoke hK as
      have novd := noSpoke hK ds
      by_cases hc : c ∈ K
      · have hnd : d ∉ K := fun hd => nocd (pairSub.mpr ⟨hc,hd⟩)
        obtain ⟨R,hR,h⟩ := avoidTwo hK hm₁ hac'.symm hbc'.symm hwc.symm
        refine ⟨c,R,hR,?_⟩
        intro t ht e het heK he2
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> rcases sides he2 het with rfl | rfl | rfl
        · exact (noab heK).elim
        · exact h _ heK (Or.inl rfl)
        · exact h _ heK (Or.inr (Or.inl rfl))
        · exact (nocd heK).elim
        · exact h _ heK (Or.inr (Or.inr rfl))
        · exact (hnd (pairSub.mp heK).1).elim
        · exact (nova heK).elim
        · exact (novd heK).elim
        · exact (hnd (pairSub.mp heK).2).elim
      · obtain ⟨R,hR,h⟩ := avoidTwo hK hm₁ had'.symm hbd'.symm hwd.symm
        refine ⟨d,R,hR,?_⟩
        intro t ht e het heK he2
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> rcases sides he2 het with rfl | rfl | rfl
        · exact (noab heK).elim
        · exact (hc (pairSub.mp heK).2).elim
        · exact (hc (pairSub.mp heK).2).elim
        · exact (nocd heK).elim
        · exact (hc (pairSub.mp heK).1).elim
        · exact h _ heK (Or.inr (Or.inr rfl))
        · exact (nova heK).elim
        · exact (novd heK).elim
        · exact h _ heK (Or.inl rfl)
  -- An unsupported page and the marked edge leave only the second page to avoid.
  have twoOutside {a b c d w z : V} (hab : a ≠ b) (hcd : c ≠ d)
      (hm₁ : ({a,b} : Finset V) ∈ M) (hm₂ : ({c,d} : Finset V) ∈ M)
      (hne : ({a,b} : Finset V) ≠ {c,d}) (hac : Edge E a c)
      (hw : Outside a b c d w) (hz : Outside c d a b z)
      (haw : ¬ Supported a w) (hbw : ¬ Supported b w) (hax : ¬ Supported a c) : False := by
    obtain ⟨hac',_,_,_⟩ := sep hm₁ hm₂ hne
    have as : a ∈ S := memS hm₁ (by simp)
    have bs : b ∈ S := memS hm₁ (by simp)
    have cs : c ∈ S := memS hm₂ (by simp)
    have ds : d ∈ S := memS hm₂ (by simp)
    have av : a ≠ v := fun h => vS (h ▸ as)
    have bv : b ≠ v := fun h => vS (h ▸ bs)
    have cv : c ≠ v := fun h => vS (h ▸ cs)
    have dv : d ≠ v := fun h => vS (h ▸ ds)
    obtain ⟨⟨hwa,hwb,hwv,hawE,hbwE⟩,hwc,hwd⟩ := hw
    obtain ⟨⟨hzc,hzd,hzv,hczE,hdzE⟩,hza,hzb⟩ := hz
    obtain ⟨hT,hTc⟩ := threePack
      (triangle hab hwa.symm hwb.symm (mE hm₁) hawE hbwE)
      (triangle hcd hzc.symm hzd.symm (mE hm₂) hczE hdzE)
      (triangle av.symm cv.symm hac' (spokeS as) (spokeS cs) hac)
      (overlapTriples (m := w) (by have hs := sep hm₁ hm₂ hne; grind only []))
      (overlapTriples (m := a) (by have hs := sep hm₁ hm₂ hne; grind only []))
      (overlapTriples (m := c) (by have hs := sep hm₁ hm₂ hne; grind only []))
    refine noAugment hm₁ hm₂ hne hT hTc ?_ ?_
    · intro t ht e he her hes
      have ha := otherRim hm₁ hm₂ he her hes (z := a) (Or.inl (by simp))
      have hb := otherRim hm₁ hm₂ he her hes (z := b) (Or.inl (by simp))
      have hc := otherRim hm₁ hm₂ he her hes (z := c) (Or.inr (by simp))
      have hd := otherRim hm₁ hm₂ he her hes (z := d) (Or.inr (by simp))
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact baseOverlap ha hb av bv
      · exact baseOverlap hc hd cv dv
      · exact baseOverlapV ha hc
    · intro K hK
      refine ⟨z,{c,d},(pairCard hcd).le,?_⟩
      intro t ht e het heK he2
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> rcases sides he2 het with rfl | rfl | rfl
      · exact (noRim hK hm₁ heK).elim
      · exact (haw ⟨K,hK,heK⟩).elim
      · exact (hbw ⟨K,hK,heK⟩).elim
      · exact (noRim hK hm₂ heK).elim
      · exact ⟨c,by simp,hzc.symm,pair_comm _ _⟩
      · exact ⟨d,by simp,hzd.symm,pair_comm _ _⟩
      · exact (noSpoke hK as heK).elim
      · exact (noSpoke hK cs heK).elim
      · exact (hax ⟨K,hK,heK⟩).elim
  have mate {a : V} (ha : a ∈ S) :
      ∃ b, a ≠ b ∧ ({a,b} : Finset V) ∈ M := by
    obtain ⟨e,he,hae⟩ := mem_biUnion.mp ha
    obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp (hE e (mE he))
    simp only [mem_insert,mem_singleton] at hae
    rcases hae with rfl | rfl
    · exact ⟨c,hbc,he⟩
    · exact ⟨b,hbc.symm,by rwa [pair_comm]⟩
  obtain ⟨x,hxC,i,hxS,hiS,_,hxiLink,hxiY⟩ := hmark
  have hxiE : Edge E x i := (linkData (mem_sdiff.mp hxiLink).1).1
  have hxiM : ({x,i} : Finset V) ∉ M := (mem_sdiff.mp hxiLink).2
  have hxi : x ≠ i := by
    rintro rfl
    have h := hE _ hxiE
    simp at h
  have xiUnsupported : ¬ Supported x i := fun h => hxiY (supportTri h hxi)
  obtain ⟨y,hxy,hmxy⟩ := mate hxS
  obtain ⟨j,hij,hmij⟩ := mate hiS
  have hne : ({x,y} : Finset V) ≠ {i,j} := by
    intro h
    have hi : i ∈ ({x,y} : Finset V) := h.symm ▸ (by simp : i ∈ ({i,j} : Finset V))
    have heq : i = y := by simpa [hxi.symm] using hi
    subst i
    exact hxiM hmxy
  obtain ⟨_,hxj, hyi,hyj⟩ := sep hmxy hmij hne
  have hyS : y ∈ S := memS hmxy (by simp)
  have hjS : j ∈ S := memS hmij (by simp)
  have hjv : j ≠ v := fun h => vS (h ▸ hjS)
  have exy : Edge E x y := mE hmxy
  have eij : Edge E i j := mE hmij
  have eix : Edge E i x := (edge_comm E _ _).mp hxiE
  have hmji : ({j,i} : Finset V) ∈ M := by rwa [pair_comm]
  have hmyx : ({y,x} : Finset V) ∈ M := by rwa [pair_comm]
  have swapL : ({y,x} : Finset V) ≠ {i,j} := by rwa [pair_comm y x]
  have limitCross {a b c d : V} (hab : a ≠ b)
      (hm₁ : ({a,c} : Finset V) ∈ M) (hm₂ : ({b,d} : Finset V) ∈ M)
      (hbc : b ≠ c) (had : a ≠ d)
      (he : Edge E a b) (hn : ¬ Supported a b) :
      ∀ w, Page a b w → w = c ∨ w = d := by
    intro w hw
    have ha := memS hm₁ (a := a) (by simp)
    have hb := memS hm₂ (a := b) (by simp)
    have hnM : ({a,b} : Finset V) ∉ M := by
      intro hm
      have heq := mUnique hm hm₁ (a := a) (by simp) (by simp)
      have hh : b ∈ ({a,c} : Finset V) := heq ▸ (by simp : b ∈ ({a,b} : Finset V))
      simp [hab.symm,hbc] at hh
    rcases unsupportedApex hab hw ha hb he hnM hn with h | h
    · have eq := mUnique h hm₁ (a := a) (by simp) (by simp)
      have hh : w ∈ ({a,c} : Finset V) := eq ▸ (by simp : w ∈ ({a,w} : Finset V))
      exact Or.inl (by simpa [hw.1] using hh)
    · have eq := mUnique h hm₂ (a := b) (by simp) (by simp)
      have hh : w ∈ ({b,d} : Finset V) := eq ▸ (by simp : w ∈ ({b,w} : Finset V))
      exact Or.inr (by simpa [hw.2.1] using hh)
  have limXi := limitCross hxi hmxy hmij hyi.symm hxj hxiE xiUnsupported
  have xiOptions : Edge E y i ∨ Edge E x j := by
    obtain ⟨w,hw⟩ := later hxi hxiE
    rcases limXi w hw with rfl | rfl
    · exact Or.inl ((edge_comm E _ _).mp hw.2.2.2.2)
    · exact Or.inr hw.2.2.2.1
  have clip {K : Finset V} {a : V} (hK : K.powersetCard 2 ⊆ E)
      (ha : ∀ b ∈ K, Edge E a b) : (insert a K).powersetCard 2 ⊆ E := by
    intro e he
    obtain ⟨hs,h2⟩ := mem_powersetCard.mp he
    by_cases h : a ∈ e
    · obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp h2
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact ha c (mem_of_mem_insert_of_ne (hs (by simp)) hbc.symm)
      · exact (edge_comm E _ _).mp (ha b (mem_of_mem_insert_of_ne (hs (by simp)) hbc))
    · exact hK (pc ((subset_insert_iff_of_notMem h).mp hs) h2)
  have clique4 {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (eab : Edge E a b) (eac : Edge E a c) (ebc : Edge E b c) :
      ({v,a,b,c} : Finset V).card = 4 ∧ ({v,a,b,c} : Finset V).powersetCard 2 ⊆ E := by
    have hv : v ∉ ({a,b,c} : Finset V) := by
      intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> exact vS (by assumption)
    refine ⟨?_,clip (tr.mp (triangle hab hac hbc eab eac ebc)).2 ?_⟩
    · rw [card_insert_of_notMem hv,card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩]
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact spokeS (by assumption)
  have badAt {K : Finset V} {r : ℕ} {a b c : V} (hK : K.card = r)
      (hEdges : K.powersetCard 2 ⊆ E) (hvK : v ∈ K)
      (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (lim₁ : ∀ w, Page a b w → w ∈ K) (lim₂ : ∀ w, Page a c w → w ∈ K) :
      bad E r := by
    have int {p q : V} (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q)
        (lim : ∀ w, Page p q w → w ∈ K) : internalEdge E K {p,q} := by
      refine ⟨pc (pairSub.mpr ⟨hp,hq⟩) (pairCard hpq),?_⟩
      intro t ht hs
      obtain ⟨w,hwp,hwq,rfl,epw,eqw⟩ := page hpq ht hs
      refine insert_subset hp (pairSub.mpr ⟨hq,?_⟩)
      by_cases h : w = v
      · exact h.symm ▸ hvK
      · exact lim w ⟨hwp,hwq,h,epw,eqw⟩
    refine ⟨K,hK,hEdges,{a,b},{a,c},?_,⟨a,mem_inter.mpr ⟨by simp,by simp⟩⟩,
      int ha hb hab lim₁,int ha hc hac lim₂⟩
    intro h
    have hb' : b ∈ ({a,c} : Finset V) := h ▸ (by simp : b ∈ ({a,b} : Finset V))
    simp [hab.symm,hbc] at hb'
  have limFlip {a b w : V} (h : Page a b w) : Page b a w :=
    ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.2,h.2.2.2.1⟩
  have noLeft1 (eyi : Edge E y i) (exj : Edge E x j) :
      ∀ w, ¬ Outside x y i j w := by
    intro w hw
    exact commonExchange hij hxy hmij hmxy hne.symm eix ((edge_comm E _ _).mp exj)
      ((edge_comm E _ _).mp eyi) hw
  have noLeft2 (eyi : Edge E y i) (eyj : Edge E y j) :
      ∀ w, ¬ Outside x y i j w := by
    intro w ⟨hw,hwi,hwj⟩
    exact commonExchange hij hxy.symm hmij hmyx swapL.symm
      ((edge_comm E _ _).mp eyi) ((edge_comm E _ _).mp eyj) eix ⟨limFlip hw,hwi,hwj⟩
  have leftOnlyI (noLeft : ∀ w, ¬ Outside x y i j w)
      (noJ : ¬ (Edge E x j ∧ Edge E y j)) : ∀ w, Page x y w → w = i := by
    intro w hw
    by_contra hwi
    have hwj : w ≠ j := fun h => noJ (h ▸ ⟨hw.2.2.2.1,hw.2.2.2.2⟩)
    exact noLeft w ⟨hw,hwi,hwj⟩
  have rightOnlyX (noRight : ∀ w, ¬ Outside i j x y w)
      (noYi : ¬ Edge E y i) : ∀ w, Page i j w → w = x := by
    intro w hw
    by_contra hwx
    have hwy : w ≠ y := fun h => noYi ((edge_comm E _ _).mp (h ▸ hw.2.2.2.1))
    exact noRight w ⟨hw,hwx,hwy⟩
  have outsideXY (noYi : ¬ Edge E y i) (noYj : ¬ Edge E y j)
      {w : V} (hw : Page x y w) : Outside x y i j w :=
    ⟨hw,fun h => noYi (h ▸ hw.2.2.2.2),fun h => noYj (h ▸ hw.2.2.2.2)⟩
  have finishI (exj : Edge E x j) (noYi : ¬ Edge E y i)
      (limIJ : ∀ w, Page i j w → w = x) : bad E 4 := by
    obtain ⟨hc,hE'⟩ := clique4 hxS hiS hjS hxi hxj hij hxiE exj eij
    refine badAt hc hE' (by simp) (a := i) (b := j) (c := x)
      (by simp) (by simp) (by simp) hij hxi.symm hxj.symm ?_ ?_
    · intro w hw
      rw [limIJ w hw]
      simp
    · intro w hw
      rcases limXi w (limFlip hw) with rfl | rfl
      · exact (noYi ((edge_comm E _ _).mp hw.2.2.2.1)).elim
      · simp
  by_cases eyi : Edge E y i
  · obtain ⟨hc,hE'⟩ := clique4 hxS hyS hiS hxy hxi hyi exy hxiE eyi
    have limYi (hyis : ¬ Supported y i) :=
      limitCross hyi hmyx hmij hxi.symm hyj eyi hyis
    by_cases exj : Edge E x j
    · by_cases eyj : Edge E y j
      · right
        have hjK : j ∉ ({v,x,y,i} : Finset V) := by
          simp [hjv,hxj.symm,hyj.symm,hij.symm]
        have clique5 : (insert j ({v,x,y,i} : Finset V)).powersetCard 2 ⊆ E :=
          clip hE' (by
            intro z hz
            simp only [mem_insert,mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (edge_comm E _ _).mp (spokeS hjS)
            · exact (edge_comm E _ _).mp exj
            · exact (edge_comm E _ _).mp eyj
            · exact (edge_comm E _ _).mp eij)
        refine badAt (by rw [card_insert_of_notMem hjK,hc]) clique5
          (by simp) (a := x) (b := y) (c := i) (by simp) (by simp) (by simp) hxy hxi hyi ?_ ?_
        · intro w hw
          by_cases hi : w = i
          · simp [hi]
          by_cases hj : w = j
          · simp [hj]
          exact (noLeft1 eyi exj w ⟨hw,hi,hj⟩).elim
        · intro w hw
          rcases limXi w hw with rfl | rfl <;> simp
      · have onlyI := leftOnlyI (noLeft1 eyi exj) (fun h => eyj h.2)
        by_cases hyis : Supported y i
        · exact (coverDrop hxy hmxy hxC (fun w hw =>
            Or.inr ((onlyI w hw).symm ▸ hyis))).elim
        · left
          refine badAt hc hE' (by simp) (a := y) (b := x) (c := i)
            (by simp) (by simp) (by simp) hxy.symm hyi hxi ?_ ?_
          · intro w hw
            rw [onlyI w (limFlip hw)]
            simp
          · intro w hw
            rcases limYi hyis w hw with rfl | rfl
            · simp
            · exact (eyj hw.2.2.2.1).elim
    · by_cases eyj : Edge E y j
      · left
        have onlyI := leftOnlyI (noLeft2 eyi eyj) (fun h => exj h.1)
        refine badAt hc hE' (by simp) (a := x) (b := y) (c := i)
          (by simp) (by simp) (by simp) hxy hxi hyi ?_ ?_
        · intro w hw
          rw [onlyI w hw]
          simp
        · intro w hw
          rcases limXi w hw with rfl | rfl
          · simp
          · exact (exj hw.2.2.2.1).elim
      · obtain ⟨z,hz⟩ := later hij eij
        have hzOut : Outside i j x y z :=
          ⟨hz,fun h => exj ((edge_comm E _ _).mp (h ▸ hz.2.2.2.2)),
            fun h => eyj ((edge_comm E _ _).mp (h ▸ hz.2.2.2.2))⟩
        obtain ⟨w,hw,hnX,hnY⟩ := unsupportedPage hxy hmxy hxC
        by_cases hwi : w = i
        · subst w
          left
          refine badAt hc hE' (by simp) (a := i) (b := x) (c := y)
            (by simp) (by simp) (by simp) hxi.symm hyi.symm hxy ?_ ?_
          · intro w h
            rcases limXi w (limFlip h) with rfl | rfl
            · simp
            · exact (exj h.2.2.2.2).elim
          · intro w h
            rcases limYi hnY w (limFlip h) with rfl | rfl
            · simp
            · exact (eyj h.2.2.2.2).elim
        · exact (twoOutside hxy hij hmxy hmij hne hxiE
            ⟨hw,hwi,fun h => eyj (h ▸ hw.2.2.2.2)⟩ hzOut hnX hnY xiUnsupported).elim
  · have exj := xiOptions.resolve_left eyi
    left
    apply finishI exj eyi
    apply rightOnlyX _ eyi
    by_cases eyj : Edge E y j
    · intro w ⟨hw,hwx,hwy⟩
      exact commonExchange hxy hij.symm hmxy hmji
        (by rwa [pair_comm j i]) exj eyj hxiE ⟨limFlip hw,hwx,hwy⟩
    · obtain ⟨w,hw,hnX,hnY⟩ := unsupportedPage hxy hmxy hxC
      intro z hz
      exact twoOutside hxy hij hmxy hmij hne hxiE (outsideXY eyi eyj hw) hz hnX hnY xiUnsupported

