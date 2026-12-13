import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace Conjectures.Erdos

section
variable {V : Type} [DecidableEq V]

private theorem pairCard {p q : V} (h : p ≠ q) : ({p, q} : Finset V).card = 2 :=
  card_pair h

private theorem pairSubset {p q : V} {S : Finset V} (hp : p ∈ S) (hq : q ∈ S) :
    ({p, q} : Finset V) ⊆ S := by simp [insert_subset_iff, hp, hq]

private theorem smallInter {S T : Finset V}
    (h : ∀ e ⊆ S, e.card = 2 → ¬ e ⊆ T) : (S ∩ T).card ≤ 1 := by
  by_contra! hn
  obtain ⟨e, he, hc⟩ := exists_subset_card_eq (show 2 ≤ (S ∩ T).card from hn)
  exact h e (he.trans inter_subset_left) hc (he.trans inter_subset_right)

private theorem tripleFromPair {p q : V} {T : Finset V}
    (hpq : p ≠ q) (hT : T.card = 3) (he : ({p, q} : Finset V) ⊆ T) :
    ∃ z, z ≠ p ∧ z ≠ q ∧ T = {p, q, z} := by
  have hlt : ({p, q} : Finset V).card < T.card := by rw [pairCard hpq, hT]; decide
  obtain ⟨z, hz, hzn⟩ := exists_of_ssubset (show ({p, q} : Finset V) ⊂ T from ⟨he, fun h => (not_le_of_gt hlt) (card_le_card h)⟩)
  have hzp : z ≠ p := by intro h; exact hzn (by simp [h])
  have hzq : z ≠ q := by intro h; exact hzn (by simp [h])
  refine ⟨z, hzp, hzq, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact insert_subset_iff.mpr ⟨he (by simp), pairSubset (he (by simp)) hz⟩
  · rw [hT, card_insert_of_notMem (by simp [hpq, hzp.symm]), pairCard hzq.symm]

private theorem tripleEdges {p q z : V} {e : Finset V}
    (he : e ⊆ {p, q, z}) (hc : e.card = 2) :
    e = {p, q} ∨ e = {p, z} ∨ e = {q, z} := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hc
  have hi := he (show i ∈ ({i, j} : Finset V) by simp)
  have hj := he (show j ∈ ({i, j} : Finset V) by simp)
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals first | contradiction | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl (pair_comm ..) | exact Or.inr (Or.inl (pair_comm ..)) | exact Or.inr (Or.inr (pair_comm ..))

private theorem blockUpper (K : Finset V) (Q : Finset (Finset V))
    (hQ : ∀ T ∈ Q, T ⊆ K ∧ T.card = 3)
    (hm : ∀ T ∈ Q, ∀ U ∈ Q, T ≠ U → (T ∩ U).card ≤ 1) :
    (K.card = 4 → Q.card ≤ 1) ∧ (K.card = 5 → Q.card ≤ 2) := by
  have pairUnion (T U : Finset V) (hT : T ∈ Q) (hU : U ∈ Q) (hne : T ≠ U) :
      T ∪ U ⊆ K ∧ 5 ≤ (T ∪ U).card := by
    refine ⟨union_subset (hQ T hT).1 (hQ U hU).1, ?_⟩
    have h := card_union_add_card_inter T U
    rw [(hQ T hT).2, (hQ U hU).2] at h
    have := hm T hT U hU hne
    omega
  constructor
  · intro hk
    apply card_le_one.mpr
    intro T hT U hU
    by_contra hne
    obtain ⟨hs, hc⟩ := pairUnion T U hT hU hne
    have := card_le_card hs
    omega
  · intro hk
    by_contra! hcard
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (show 3 ≤ Q.card from hcard)
    obtain ⟨T, U, W, hTU, hTW, hUW, rfl⟩ := card_eq_three.mp hc
    have hT := hS (show T ∈ ({T, U, W} : Finset _) by simp)
    have hU := hS (show U ∈ ({T, U, W} : Finset _) by simp)
    have hW := hS (show W ∈ ({T, U, W} : Finset _) by simp)
    obtain ⟨hs, hc⟩ := pairUnion T U hT hU hTU
    have hK := eq_of_subset_of_card_le hs (hk ▸ hc)
    have hsub : W ⊆ (W ∩ T) ∪ (W ∩ U) := by
      intro z hz
      have hzK := (hQ W hW).1 hz
      rw [← hK] at hzK
      exact (mem_union.mp hzK).elim
        (fun h => mem_union_left _ (mem_inter.mpr ⟨hz, h⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨hz, h⟩))
    have hbound := (card_le_card hsub).trans (card_union_le _ _)
    rw [(hQ W hW).2] at hbound
    have := hm W hW T hT hTW.symm
    have := hm W hW U hU hUW.symm
    omega

private theorem blockPacking (K : Finset V) (c s t : V) (hc : c ∈ K)
    (hcs : c ≠ s) (hct : c ≠ t) (hk : K.card = 4 ∨ K.card = 5) :
    ∃ Q : Finset (Finset V),
      (if K.card = 4 then 1 else 2) ≤ Q.card ∧
      (∀ T ∈ Q, T ⊆ K ∧ T.card = 3 ∧
        ¬ ({c, s} : Finset V) ⊆ T ∧ ¬ ({c, t} : Finset V) ⊆ T) ∧
      (∀ T ∈ Q, ∀ U ∈ Q, T ≠ U → (T ∩ U).card ≤ 1) := by
  let S := K.erase c
  have hS : S.card = K.card - 1 := card_erase_of_mem hc
  have hcS : c ∉ S := notMem_erase _ _
  have hSK : S ⊆ K := erase_subset _ _
  have away (T : Finset V) (hT : T ⊆ S) (z : V) : ¬ ({c, z} : Finset V) ⊆ T :=
    fun h => hcS (hT (h (by simp)))
  rcases hk with hk | hk
  · refine ⟨{S}, by simp [hk], ?_, ?_⟩
    · intro T hT
      have h : T = S := mem_singleton.mp hT
      subst T
      exact ⟨hSK, by omega, away S Subset.rfl s, away S Subset.rfl t⟩
    · intro T hT U hU hne
      exact (hne ((mem_singleton.mp hT).trans (mem_singleton.mp hU).symm)).elim
  · have hsize : 2 ≤ (S \ ({s, t} : Finset V)).card := by
      have := le_card_sdiff ({s, t} : Finset V) S
      have := card_le_two (a := s) (b := t)
      omega
    obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hsize
    have hJS := hJ.trans (sdiff_subset : S \ {s, t} ⊆ S)
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < J.card by omega)
    let T := insert c J
    let U := S.erase p
    have hTc : T.card = 3 := by rw [card_insert_of_notMem (fun h => hcS (hJS h)), hJc]
    have hUc : U.card = 3 := by rw [card_erase_of_mem (hJS hp)]; omega
    have hUS : U ⊆ S := erase_subset _ _
    have hTK : T ⊆ K := insert_subset_iff.mpr ⟨hc, hJS.trans hSK⟩
    have hcT : c ∈ T := mem_insert_self _ _
    have hne : T ≠ U := fun h => hcS (hUS (h ▸ hcT))
    have hmeet : (T ∩ U).card ≤ 1 := by
      have hsub : T ∩ U ⊆ J.erase p := by
        intro y hy
        obtain ⟨hyT, hyU⟩ := mem_inter.mp hy
        have hyc : y ≠ c := fun h => hcS (hUS (h ▸ hyU))
        exact mem_erase.mpr ⟨(mem_erase.mp hyU).1, (mem_insert.mp hyT).resolve_left hyc⟩
      have hb := card_le_card hsub
      rw [card_erase_of_mem hp, hJc] at hb
      exact hb
    have hbad (z : V) (hz : z ∈ ({s, t} : Finset V)) : ¬ ({c, z} : Finset V) ⊆ T := by
      intro h
      have hzT := h (show z ∈ ({c, z} : Finset V) by simp)
      rcases mem_insert.mp hzT with heq | hzJ
      · rcases mem_insert.mp hz with hzs | hzt
        · exact hcs (heq.symm.trans hzs)
        · exact hct (heq.symm.trans (mem_singleton.mp hzt))
      · exact (mem_sdiff.mp (hJ hzJ)).2 hz
    refine ⟨{T, U}, ?_, ?_, ?_⟩
    · simp [hk, pairCard hne]
    · intro Z hZ
      rcases mem_insert.mp hZ with rfl | hZ
      · exact ⟨hTK, hTc, hbad s (by simp), hbad t (by simp)⟩
      · have h : Z = U := mem_singleton.mp hZ
        subst Z
        exact ⟨hUS.trans hSK, hUc, away U hUS s, away U hUS t⟩
    · intro Z hZ W hW hn
      simp only [mem_insert, mem_singleton] at hZ hW
      rcases hZ with rfl | rfl <;> rcases hW with rfl | rfl
      · exact (hn rfl).elim
      · exact hmeet
      · simpa only [inter_comm U T] using hmeet
      · exact (hn rfl).elim

private theorem blockCenter {K : Finset V} {u a x s t : V}
    (hcard : K.card = 4 ∨ K.card = 5)
    (hsu : s ≠ u) (hsa : s ≠ a) (hsx : s ≠ x)
    (htu : t ≠ u) (hta : t ≠ a) (htx : t ≠ x)
    (huaK : u ∈ K → a ∈ K → False) (haxK : a ∈ K → x ∈ K → False)
    (huxK : u ∈ K → x ∈ K → False) :
    ∃ c ∈ K, c ≠ s ∧ c ≠ t ∧
      (u ∈ K → u = c) ∧ (a ∈ K → a = c) ∧ (x ∈ K → x = c) := by
  by_cases hu : u ∈ K
  · exact ⟨u, hu, hsu.symm, htu.symm, fun _ => rfl,
      fun ha => (huaK hu ha).elim, fun hx => (huxK hu hx).elim⟩
  by_cases ha : a ∈ K
  · exact ⟨a, ha, hsa.symm, hta.symm, fun h => (hu h).elim,
      fun _ => rfl, fun hx => (haxK ha hx).elim⟩
  by_cases hx : x ∈ K
  · exact ⟨x, hx, hsx.symm, htx.symm, fun h => (hu h).elim,
      fun h => (ha h).elim, fun _ => rfl⟩
  have hpos : 0 < (K \ ({s, t} : Finset V)).card := by
    have := le_card_sdiff ({s, t} : Finset V) K
    have := card_le_two (a := s) (b := t)
    omega
  obtain ⟨c, hc⟩ := card_pos.mp hpos
  obtain ⟨hcK, hcn⟩ := mem_sdiff.mp hc
  refine ⟨c, hcK, ?_, ?_, fun h => (hu h).elim,
    fun h => (ha h).elim, fun h => (hx h).elim⟩
  · exact fun h => hcn (by simp [h])
  · exact fun h => hcn (by simp [h])

end

section
variable {V : Type} [Fintype V] [DecidableEq V]

private def triangles (G : Finset (Finset V)) :=
  ((univ : Finset V).powersetCard 3).filter (fun T => T.powersetCard 2 ⊆ G)

private def packing (G Q : Finset (Finset V)) : Prop :=
  Q ⊆ triangles G ∧ (∀ T ∈ Q, ∀ U ∈ Q, T ≠ U → (T ∩ U).card ≤ 1)

private theorem triMem {G : Finset (Finset V)} {T : Finset V} :
    T ∈ triangles G ↔ T.card = 3 ∧ ∀ e ⊆ T, e.card = 2 → e ∈ G := by
  simp [triangles, mem_powersetCard, and_comm, subset_iff]
  -- The two conditions for an edge are exactly membership in the powerset by size.
  aesop

private theorem triMono {G H : Finset (Finset V)} (h : G ⊆ H) :
    triangles G ⊆ triangles H := by
  intro T hT
  obtain ⟨hc, he⟩ := triMem.mp hT
  exact triMem.mpr ⟨hc, fun e hs hn => h (he e hs hn)⟩

private theorem insertTriangle {G Q : Finset (Finset V)} {T : Finset V}
    (hQ : packing G Q) (hT : T ∈ triangles G)
    (hmeet : ∀ U ∈ Q, (T ∩ U).card ≤ 1) :
    packing G (insert T Q) ∧ (insert T Q).card = Q.card + 1 := by
  have hn : T ∉ Q := by
    intro h
    have := hmeet T h
    rw [inter_self, (triMem.mp hT).1] at this
    omega
  refine ⟨⟨insert_subset_iff.mpr ⟨hT, hQ.1⟩, ?_⟩, card_insert_of_notMem hn⟩
  intro U hU W hW hne
  rcases mem_insert.mp hU with h | hUQ
  · subst U
    exact hmeet W ((mem_insert.mp hW).resolve_left hne.symm)
  · rcases mem_insert.mp hW with h | hWQ
    · subst W
      rw [inter_comm]
      exact hmeet U hUQ
    · exact hQ.2 U hUQ W hWQ hne

private theorem restoredTriangle {Y Q : Finset (Finset V)} {e : Finset V} {r : ℕ}
    (he : e.card = 2) (hQ : packing (insert e Y) Q)
    (hbig : r < Q.card) (hmax : ∀ U, packing Y U → U.card ≤ r) :
    ∃ T ∈ Q, e ⊆ T ∧ Q.card ≤ r + 1 := by
  have hit : ∃ T ∈ Q, e ⊆ T := by
    by_contra! hn
    apply (not_le_of_gt hbig)
    refine hmax Q ⟨?_, hQ.2⟩
    intro T hT
    obtain ⟨hc, ht⟩ := triMem.mp (hQ.1 hT)
    exact triMem.mpr ⟨hc, fun f hf hfc =>
      (mem_insert.mp (ht f hf hfc)).resolve_left (fun h => hn T hT (h ▸ hf))⟩
  obtain ⟨T, hT, ht⟩ := hit
  have hsmall : packing Y (Q.erase T) := by
    constructor
    · intro W hW
      obtain ⟨hne, hWQ⟩ := mem_erase.mp hW
      obtain ⟨hc, hw⟩ := triMem.mp (hQ.1 hWQ)
      refine triMem.mpr ⟨hc, fun f hf hfc => (mem_insert.mp (hw f hf hfc)).resolve_left ?_⟩
      intro h
      subst f
      have hb := card_le_card (subset_inter hf ht)
      have hm := hQ.2 W hWQ T hT hne
      omega
    · intro W hW Z hZ hn
      exact hQ.2 W (mem_of_mem_erase hW) Z (mem_of_mem_erase hZ) hn
  have h := hmax _ hsmall
  rw [card_erase_of_mem hT] at h
  exact ⟨T, hT, ht, by omega⟩

private theorem repackBlocks {Y R F : Finset (Finset V)} {L : Finset (Finset V)} {s t : V}
    (hR : packing Y R)
    (hL : ∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ Y)
    (hsep : ∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1)
    (hcontain : ∀ T ∈ triangles Y, ∃ K ∈ L, T ⊆ K)
    (hpivot : ∀ K ∈ L, ∃ c ∈ K, c ≠ s ∧ c ≠ t ∧
      ∀ e ∈ F, e ⊆ K → e = {c, s} ∨ e = {c, t}) :
    ∃ Q, packing Y Q ∧ R.card ≤ Q.card ∧ ∀ T ∈ Q, ∀ e ∈ F, ¬ e ⊆ T := by
  classical
  let old (K : Finset V) := R.filter (fun T => T ⊆ K)
  have localPack (K : Finset V) (hK : K ∈ L) :
      ∃ U : Finset (Finset V), (old K).card ≤ U.card ∧
        (∀ T ∈ U, T ⊆ K ∧ T.card = 3 ∧ ∀ e ∈ F, ¬ e ⊆ T) ∧
        (∀ T ∈ U, ∀ W ∈ U, T ≠ W → (T ∩ W).card ≤ 1) := by
    obtain ⟨c, hc, hcs, hct, hf⟩ := hpivot K hK
    obtain ⟨U, hu, hlocal, hmeet⟩ := blockPacking K c s t hc hcs hct (hL K hK).1
    have hbound := blockUpper K (old K)
      (fun T hT => ⟨(mem_filter.mp hT).2, (triMem.mp (hR.1 (mem_filter.mp hT).1)).1⟩)
      (fun T hT W hW hn => hR.2 T (mem_filter.mp hT).1 W (mem_filter.mp hW).1 hn)
    refine ⟨U, ?_, ?_, hmeet⟩
    · rcases (hL K hK).1 with hk | hk
      · simp only [hk, ite_true] at hu
        exact (hbound.1 hk).trans hu
      · have hn : K.card ≠ 4 := by omega
        simp only [hn, ite_false] at hu
        exact (hbound.2 hk).trans hu
    · intro T hT
      obtain ⟨hTK, hTc, hs, ht⟩ := hlocal T hT
      refine ⟨hTK, hTc, fun e he hsub => ?_⟩
      rcases hf e he (hsub.trans hTK) with rfl | rfl
      · exact hs hsub
      · exact ht hsub
  choose! localQ hlocal using localPack
  let Q := L.biUnion localQ
  have cross (K : Finset V) (hK : K ∈ L) (W : Finset V) (hW : W ∈ L) (hne : K ≠ W)
      (T : Finset V) (hT : T ∈ localQ K) (U : Finset V) (hU : U ∈ localQ W) :
      (T ∩ U).card ≤ 1 :=
    (card_le_card (inter_subset_inter ((hlocal K hK).2.1 T hT).1
      ((hlocal W hW).2.1 U hU).1)).trans (hsep K hK W hW hne)
  have hdis : (L : Set (Finset V)).PairwiseDisjoint localQ := by
    intro K hK W hW hne
    refine disjoint_left.mpr fun T hT hTW => ?_
    have h := cross K hK W hW hne T hT T hTW
    rw [inter_self, ((hlocal K hK).2.1 T hT).2.1] at h
    omega
  refine ⟨Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro T hT
    obtain ⟨K, hK, ht⟩ := mem_biUnion.mp hT
    obtain ⟨hTK, hc, _⟩ := (hlocal K hK).2.1 T ht
    exact triMem.mpr ⟨hc, fun e he hn =>
      (hL K hK).2 (mem_powersetCard.mpr ⟨he.trans hTK, hn⟩)⟩
  · intro T hT U hU hne
    obtain ⟨K, hK, ht⟩ := mem_biUnion.mp hT
    obtain ⟨W, hW, hu⟩ := mem_biUnion.mp hU
    by_cases h : K = W
    · subst W
      exact (hlocal K hK).2.2 T ht U hu hne
    · exact cross K hK W hW h T ht U hu
  · have hs : R ⊆ L.biUnion old := by
      intro T hT
      obtain ⟨K, hK, hTK⟩ := hcontain T (hR.1 hT)
      exact mem_biUnion.mpr ⟨K, hK, mem_filter.mpr ⟨hT, hTK⟩⟩
    change R.card ≤ (L.biUnion localQ).card
    rw [card_biUnion hdis]
    exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun K hK => (hlocal K hK).1))
  · intro T hT
    obtain ⟨K, hK, ht⟩ := mem_biUnion.mp hT
    exact ((hlocal K hK).2.1 T ht).2.2

private theorem trianglesThrough {G : Finset (Finset V)} {p q : V}
    (hpq : p ≠ q) (h : 2 ≤ ((triangles G).filter (fun T => {p, q} ⊆ T)).card)
    (v : V) :
    ∃ z, z ≠ p ∧ z ≠ q ∧ z ≠ v ∧ ({p, q, z} : Finset V) ∈ triangles G := by
  let U := (triangles G).filter (fun T => {p, q} ⊆ T)
  have hU : 2 ≤ U.card := h
  have hpos : 0 < (U.erase ({p, q, v} : Finset V)).card := by
    by_cases hv : ({p, q, v} : Finset V) ∈ U
    · rw [card_erase_of_mem hv]
      omega
    · rw [erase_eq_of_notMem hv]
      omega
  obtain ⟨T, hT⟩ := card_pos.mp hpos
  obtain ⟨hne, hm⟩ := mem_erase.mp hT
  obtain ⟨htri, he⟩ := mem_filter.mp hm
  obtain ⟨z, hzp, hzq, rfl⟩ := tripleFromPair hpq (triMem.mp htri).1 he
  exact ⟨z, hzp, hzq, fun hz => hne (by rw [hz]), htri⟩

private theorem halfPathObstruction {E D R L : Finset (Finset V)} {u a x : V}
    (hua : u ≠ a) (hux : u ≠ x) (hax : a ≠ x)
    (huxE : ({u, x} : Finset V) ∉ E)
    (huaD : ({u, a} : Finset V) ∈ D) (haxD : ({a, x} : Finset V) ∈ D)
    (hmany : ∀ e ∈ D, 2 ≤ ((triangles E).filter (fun T => e ⊆ T)).card)
    (hR : packing (E \ D) R)
    (hL : ∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ E \ D)
    (hsep : ∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1)
    (hcontain : ∀ T ∈ triangles (E \ D), ∃ K ∈ L, T ⊆ K) :
    ∃ Q, packing E Q ∧ R.card + 2 ≤ Q.card := by
  classical
  obtain ⟨t, hta, htx, htu, hT⟩ := trianglesThrough hax (hmany {a, x} haxD) u
  obtain ⟨s, hsu, hsa, hst, hS⟩ := trianglesThrough hua (hmany {u, a} huaD) t
  have hsx : s ≠ x := by
    intro h
    subst s
    exact huxE ((triMem.mp hS).2 _ (pairSubset (by simp) (by simp)) (pairCard hux))
  let F : Finset (Finset V) := {{u, s}, {a, s}, {a, t}, {x, t}}
  have pivot (K : Finset V) (hK : K ∈ L) : ∃ c ∈ K, c ≠ s ∧ c ≠ t ∧
      ∀ e ∈ F, e ⊆ K → e = {c, s} ∨ e = {c, t} := by
    obtain ⟨hcard, hclique⟩ := hL K hK
    have forbid {p q : V} (hn : p ≠ q) (he : ({p, q} : Finset V) ∉ E \ D) :
        p ∈ K → q ∈ K → False :=
      fun hp hq => he (hclique (mem_powersetCard.mpr ⟨pairSubset hp hq, pairCard hn⟩))
    have huaK := forbid hua (fun h => (mem_sdiff.mp h).2 huaD)
    have haxK := forbid hax (fun h => (mem_sdiff.mp h).2 haxD)
    have huxK := forbid hux (fun h => huxE (mem_sdiff.mp h).1)
    obtain ⟨c, hc, hcs, hct, hu, ha, hx⟩ := blockCenter hcard hsu hsa hsx htu hta htx huaK haxK huxK
    refine ⟨c, hc, hcs, hct, fun e he hes => ?_⟩
    simp only [F, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [hu (hes (by simp))])
    · exact Or.inl (by rw [ha (hes (by simp))])
    · exact Or.inr (by rw [ha (hes (by simp))])
    · exact Or.inr (by rw [hx (hes (by simp))])
  obtain ⟨Q, hQ, hsize, hav⟩ := repackBlocks hR hL hsep hcontain pivot
  have meet (p q z : V) (hpq : ({p, q} : Finset V) ∈ D)
      (hpz : ({p, z} : Finset V) ∈ F) (hqz : ({q, z} : Finset V) ∈ F)
      (W : Finset V) (hW : W ∈ Q) : (({p, q, z} : Finset V) ∩ W).card ≤ 1 := by
    apply smallInter
    intro e he hc
    rcases tripleEdges he hc with rfl | rfl | rfl
    · intro hw
      exact (mem_sdiff.mp ((triMem.mp (hQ.1 hW)).2 _ hw hc)).2 hpq
    · exact hav W hW _ hpz
    · exact hav W hW _ hqz
  have hsQ := meet u a s huaD (by simp [F]) (by simp [F])
  have htQ := meet a x t haxD (by simp [F]) (by simp [F])
  have hstMeet : (({a, x, t} : Finset V) ∩ {u, a, s}).card ≤ 1 := by
    apply smallInter
    intro e he hc hsub
    have hx : x ∉ ({u, a, s} : Finset V) := by simp [hux.symm, hax.symm, hsx.symm]
    have ht : t ∉ ({u, a, s} : Finset V) := by simp [htu, hta, hst.symm]
    rcases tripleEdges he hc with rfl | rfl | rfl
    · exact hx (hsub (by simp))
    · exact ht (hsub (by simp))
    · exact hx (hsub (by simp))
  have hQE : packing E Q := ⟨hQ.1.trans (triMono sdiff_subset), hQ.2⟩
  obtain ⟨hQS, hSc⟩ := insertTriangle hQE hS hsQ
  obtain ⟨hQST, hTc⟩ := insertTriangle hQS hT (fun W hW => by
    rcases mem_insert.mp hW with h | h
    · rw [h]
      exact hstMeet
    · exact htQ W h)
  exact ⟨_, hQST, by omega⟩

end

private theorem chooseHalf {W : Type} [DecidableEq W] {D : Finset W} {p q r s : W}
    (hD : D ⊆ {p, q, r, s}) (hcard : 3 ≤ D.card) :
    (p ∈ D ∧ q ∈ D) ∨ (r ∈ D ∧ s ∈ D) := by
  classical
  by_contra! hn
  have hleft : p ∉ D ∨ q ∉ D := by tauto
  have hright : r ∉ D ∨ s ∉ D := by tauto
  have impossible (i j : W) (h : D ⊆ {i, j}) : False := by
    have hb := (card_le_card h).trans (card_le_two (a := i) (b := j))
    omega
  rcases hleft with hp | hq <;> rcases hright with hr | hs
  · apply impossible q s
    intro e he
    have hm := hD he
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl
    · exact (hp he).elim
    · exact Or.inl rfl
    · exact (hr he).elim
    · exact Or.inr rfl
  · apply impossible q r
    intro e he
    have hm := hD he
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl
    · exact (hp he).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hs he).elim
  · apply impossible p s
    intro e he
    have hm := hD he
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hq he).elim
    · exact (hr he).elim
    · exact Or.inr rfl
  · apply impossible p r
    intro e he
    have hm := hD he
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hq he).elim
    · exact Or.inr rfl
    · exact (hs he).elim

end Conjectures.Erdos

theorem Conjectures.Erdos.TuzaMinimalPathDeletion : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E D P B R A : Finset (Finset V)) (u a x b w : V),
    let tri := fun D : Finset (Finset V) =>
      ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
    let pack := fun (D P : Finset (Finset V)) =>
      P ⊆ tri D ∧ (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)
    let cover := fun (D B : Finset (Finset V)) =>
      B ⊆ D ∧ (∀ t ∈ tri D, ∃ e ∈ B, e ⊆ t)
    let opt := fun (D P B : Finset (Finset V)) =>
      pack D P ∧ cover D B ∧
      (∀ P', pack D P' → P'.card ≤ P.card) ∧ (∀ B', cover D B' → B.card ≤ B'.card)
    let slack := fun D : Finset (Finset V) =>
      ∃ P B : Finset (Finset V), pack D P ∧ cover D B ∧ B.card + 1 ≤ 2 * P.card
    let blocks := fun (D L : Finset (Finset V)) =>
      (∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D) ∧
      (∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1) ∧
      (∀ t ∈ tri D, ∃ K ∈ L, t ⊆ K)
    let bp := fun D : Finset (Finset V) => ∃ L, blocks D L
    let good := fun D : Finset (Finset V) => slack D ∨ bp D
    let path : Finset (Finset V) := {{u, a}, {a, x}, {x, b}, {b, w}}
    let Y := E \ D
    (∀ e ∈ E, e.card = 2) →
    ({u, a, x, b, w} : Finset V).card = 5 →
    Disjoint (({u, x, w} : Finset V).powersetCard 2) E →
    path ⊆ E → D ⊆ path → 3 ≤ D.card →
    (∀ e ∈ D, 2 ≤ ((tri E).filter (fun t => e ⊆ t)).card) →
    opt E P B → opt Y R A → R.card < P.card →
    (∀ e ∈ D, ∃ U : Finset (Finset V), pack (insert e Y) U ∧ U.card = P.card) →
    R.card + 1 = P.card ∧ ¬ bp Y ∧
      (good Y → A.card + 1 ≤ 2 * R.card ∧
        2 * R.card + B.card + 2 ≤ A.card + 2 * P.card + D.card)) := by
  classical
  intro V _ _ E D P B R A u a x b w tri pack cover opt slack blocks bp good path Y
    hEdge hFive hIndependent hPath hD hCard hMany hE hY hDrop hRestore
  have hDE : D ⊆ E := hD.trans hPath
  have hYE : Y ⊆ E := sdiff_subset
  have hMaxY : ∀ Q, packing Y Q → Q.card ≤ R.card := hY.2.2.1
  have hOne : R.card + 1 = P.card := by
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨Q, hQ, hc⟩ := hRestore e he
    obtain ⟨_, _, _, hb⟩ := restoredTriangle (hEdge e (hDE he)) hQ
      (show R.card < Q.card by omega) hMaxY
    omega
  have hNoBlocks : ¬ bp Y := by
    rintro ⟨L, hL, hSep, hContain⟩
    have h₄ : ({a, x, b, w} : Finset V).card ≤ 4 :=
      (card_insert_le a _).trans (Nat.succ_le_succ (card_insert_le x _ |>.trans
        (Nat.succ_le_succ card_le_two)))
    have h₃ : ({x, b, w} : Finset V).card ≤ 3 :=
      (card_insert_le x _).trans (Nat.succ_le_succ card_le_two)
    have hu : u ∉ ({a, x, b, w} : Finset V) := by
      intro h
      rw [card_insert_of_mem h] at hFive
      omega
    have ha : a ∉ ({x, b, w} : Finset V) := by
      intro h
      have h4 := card_insert_le u ({a, x, b, w} : Finset V)
      rw [card_insert_of_mem h] at h4
      omega
    have hx : x ∉ ({b, w} : Finset V) := by
      intro h
      have h5 := card_insert_le u ({a, x, b, w} : Finset V)
      have h4 := card_insert_le a ({x, b, w} : Finset V)
      rw [card_insert_of_mem h] at h4
      have := card_le_two (a := b) (b := w)
      omega
    have hbw : b ≠ w := by
      intro h
      subst w
      have h5 := card_insert_le u ({a, x, b, b} : Finset V)
      have h4 := card_insert_le a ({x, b, b} : Finset V)
      have h3 := card_insert_le x ({b, b} : Finset V)
      have h2 : ({b, b} : Finset V).card = 1 := by simp
      omega
    have hua : u ≠ a := fun h => hu (by simp [h])
    have hux : u ≠ x := fun h => hu (by simp [h])
    have hax : a ≠ x := fun h => ha (by simp [h])
    have hxb : x ≠ b := fun h => hx (by simp [h])
    have hxw : x ≠ w := fun h => hx (by simp [h])
    have hMissing {p q : V} (hp : p ∈ ({u, x, w} : Finset V))
        (hq : q ∈ ({u, x, w} : Finset V)) (hn : p ≠ q) : ({p, q} : Finset V) ∉ E :=
      fun he => disjoint_left.mp hIndependent
        (mem_powersetCard.mpr ⟨pairSubset hp hq, pairCard hn⟩) he
    have hHalf : (({u, a} : Finset V) ∈ D ∧ ({a, x} : Finset V) ∈ D) ∨
        (({x, b} : Finset V) ∈ D ∧ ({b, w} : Finset V) ∈ D) := chooseHalf hD hCard
    have hImprove : ∃ Q, packing E Q ∧ R.card + 2 ≤ Q.card := by
      rcases hHalf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact halfPathObstruction hua hux hax (hMissing (by simp) (by simp) hux)
          h1 h2 hMany hY.1 hL hSep hContain
      · have hwbD : ({w, b} : Finset V) ∈ D := (pair_comm b w) ▸ h2
        have hbxD : ({b, x} : Finset V) ∈ D := (pair_comm x b) ▸ h1
        exact halfPathObstruction hbw.symm hxw.symm hxb.symm
          (hMissing (by simp) (by simp) hxw.symm) hwbD hbxD hMany hY.1 hL hSep hContain
    obtain ⟨Q, hQ, hSize⟩ := hImprove
    have hMax : Q.card ≤ P.card := hE.2.2.1 Q hQ
    omega
  refine ⟨hOne, hNoBlocks, ?_⟩
  intro hGood
  have hSlack : slack Y := hGood.resolve_right hNoBlocks
  obtain ⟨Q, C, hQ, hC, hSlackCard⟩ := hSlack
  have hQCard := hY.2.2.1 Q hQ
  have hCCard := hY.2.2.2 C hC
  have hCover : cover E (A ∪ D) := by
    refine ⟨union_subset (hY.2.1.1.trans hYE) hDE, ?_⟩
    intro T hT
    by_cases ht : T ∈ tri Y
    · obtain ⟨e, he, hes⟩ := hY.2.1.2 T ht
      exact ⟨e, mem_union_left _ he, hes⟩
    · have hHit : ∃ e ∈ D, e ⊆ T := by
        by_contra! h
        apply ht
        obtain ⟨hc, hEdges⟩ := triMem.mp hT
        exact triMem.mpr ⟨hc, fun e he hh => mem_sdiff.mpr ⟨hEdges e he hh, fun hd => h e hd he⟩⟩
      obtain ⟨e, he, hes⟩ := hHit
      exact ⟨e, mem_union_right _ he, hes⟩
  have hBCard := (hE.2.2.2 (A ∪ D) hCover).trans (card_union_le A D)
  omega
