import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Conjectures.Erdos.TuzaCriticalEdgeSubgraph.Part3

open Finset
open scoped BigOperators

private theorem Conjectures.Erdos.TuzaBlockTripleLift : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (Q : Finset V),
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
    let detached := fun (D : Finset (Finset V)) (K : Finset V) =>
      K.powersetCard 2 ⊆ D ∧ (∀ t ∈ tri D, 2 ≤ (t ∩ K).card → t ⊆ K)
    let Y := E \ Q.powersetCard 2
    let X := E ∪ Q.powersetCard 2
    (∀ e ∈ E, e.card = 2) → Q.card = 3 → bp Y →
    (slack X ∨ bp X) ∧
      (¬ slack X ↔ ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ detached X K)) := by
  classical
  intro V _ _ E Q tri pack cover slack blocks bp detached Y X hE2 hQ3 hbpY
  obtain ⟨L, hL1, hL2, hL3⟩ := hbpY
  have hX2 : ∀ e ∈ X, e.card = 2 := by
    intro e he
    rcases Finset.mem_union.mp he with heE | heQ
    · exact hE2 e heE
    · exact (Finset.mem_powersetCard.mp heQ).2
  have hYX : Y ⊆ X := Finset.sdiff_subset.trans Finset.subset_union_left
  have hQX : Q.powersetCard 2 ⊆ X := Finset.subset_union_right
  have hXY_eq : X = Y ∪ Q.powersetCard 2 := by
    ext e
    simp only [X, Y, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have htriYX : tri Y ⊆ tri X := fun t ht => by
    have h := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨h.1, h.2.trans hYX⟩
  have hQtri : Q ∈ tri X :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ3⟩, hQX⟩
  -- Step A: detached K_4 containing Q implies bp X
  have hdet_imp_bp : (∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ detached X K) → bp X := by
    rintro ⟨K, hK4, hQK, hKsub, hKdet⟩
    refine ⟨insert K L, ?_, ?_, ?_⟩
    · intro W hW
      rcases Finset.mem_insert.mp hW with rfl | hWL
      · exact ⟨Or.inl hK4, hKsub⟩
      · exact ⟨(hL1 W hWL).1, (hL1 W hWL).2.trans hYX⟩
    · have hKW_le : ∀ W ∈ L, (K ∩ W).card ≤ 1 := by
        intro W hWL
        by_contra h
        have h2 : 2 ≤ (K ∩ W).card := by omega
        obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
        have hWsubK : W ⊆ K := by
          intro w hwW
          by_cases hwe : w ∈ e
          · exact (Finset.mem_inter.mp (hesub hwe)).1
          · have htW : insert w e ⊆ W :=
              Finset.insert_subset hwW (hesub.trans Finset.inter_subset_right)
            have ht3 : (insert w e).card = 3 := by rw [Finset.card_insert_of_notMem hwe, he2]
            have httri : insert w e ∈ tri X := Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
                (Finset.powersetCard_mono htW).trans ((hL1 W hWL).2.trans hYX)⟩
            have h2int : 2 ≤ (insert w e ∩ K).card := by
              have : e ⊆ insert w e ∩ K :=
                Finset.subset_inter (Finset.subset_insert w e) (hesub.trans Finset.inter_subset_left)
              exact he2 ▸ Finset.card_le_card this
            exact hKdet (insert w e) httri h2int (Finset.mem_insert_self w e)
        have hWcard : 4 ≤ W.card := by rcases (hL1 W hWL).1 with h4 | h5 <;> omega
        have hWeqK : W = K := Finset.eq_of_subset_of_card_le hWsubK (by omega)
        obtain ⟨eQ, heQ⟩ := Finset.card_pos.mp (by
          rw [Finset.card_powersetCard, hQ3]; decide : 0 < (Q.powersetCard 2).card)
        have heQ_in_Y : eQ ∈ Y := (hL1 W hWL).2 (hWeqK ▸ Finset.powersetCard_mono hQK heQ)
        exact (Finset.mem_sdiff.mp heQ_in_Y).2 heQ
      intro W1 hW1 W2 hW2 hne
      rcases Finset.mem_insert.mp hW1 with rfl | h1 <;>
        rcases Finset.mem_insert.mp hW2 with rfl | h2
      · exact (hne rfl).elim
      · exact hKW_le W2 h2
      · rw [Finset.inter_comm]; exact hKW_le W1 h1
      · exact hL2 W1 h1 W2 h2 hne
    · intro t ht
      by_cases htY : t ∈ tri Y
      · obtain ⟨W, hWL, htW⟩ := hL3 t htY
        exact ⟨W, Finset.mem_insert_of_mem hWL, htW⟩
      · have hnotY : ¬ t.powersetCard 2 ⊆ Y := fun h =>
          htY (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, h⟩)
        rw [Finset.not_subset] at hnotY
        obtain ⟨e, het, henotY⟩ := hnotY
        have heX : e ∈ X := (Finset.mem_filter.mp ht).2 het
        have heQ : e ∈ Q.powersetCard 2 := by
          rw [hXY_eq] at heX
          exact (Finset.mem_union.mp heX).resolve_left henotY
        have h2int : 2 ≤ (t ∩ K).card := by
          have hesub : e ⊆ t ∩ K :=
            Finset.subset_inter (Finset.mem_powersetCard.mp het).1
              ((Finset.mem_powersetCard.mp heQ).1.trans hQK)
          exact (Finset.mem_powersetCard.mp heQ).2 ▸ Finset.card_le_card hesub
        exact ⟨K, Finset.mem_insert_self _ _, hKdet t ht h2int⟩
  -- Step B: bp X implies ¬ slack X
  have hbp_no_slack : bp X → ¬ slack X := by
    rintro ⟨L', h1, h2, h3⟩
    exact TuzaBlockTripleLiftAux.blocks_no_slack hX2 h1 h2 h3
  -- Step C: ¬ (∃ K detached) implies slack X
  have hno_det_imp_slack : (¬ ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ detached X K) → slack X := by
    intro hnodet
    let νL : ℕ := ∑ W ∈ L, (if W.card = 4 then 1 else 2)
    -- Any t ∈ tri Y has (t ∩ Q).card ≤ 1
    have htriY_inter_Q : ∀ t ∈ tri Y, (t ∩ Q).card ≤ 1 := by
      intro t ht
      by_contra h
      have h2 : 2 ≤ (t ∩ Q).card := by omega
      obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
      have het : e ∈ t.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hesub.trans Finset.inter_subset_left, he2⟩
      have heQ : e ∈ Q.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hesub.trans Finset.inter_subset_right, he2⟩
      exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp ht).2 het)).2 heQ
    -- Any W ∈ L has (W ∩ Q).card ≤ 1
    have hW_inter_Q : ∀ W ∈ L, (W ∩ Q).card ≤ 1 := by
      intro W hWL
      by_contra h
      have h2 : 2 ≤ (W ∩ Q).card := by omega
      obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
      have heW : e ∈ W.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hesub.trans Finset.inter_subset_left, he2⟩
      have heQ : e ∈ Q.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hesub.trans Finset.inter_subset_right, he2⟩
      exact (Finset.mem_sdiff.mp ((hL1 W hWL).2 heW)).2 heQ
    -- Pages: triangles in tri X \ tri Y other than Q
    let Pages : Finset (Finset V) := (tri X \ tri Y).erase Q
    -- Structure of a page: t ∩ Q has card 2, t \ Q has card 1
    have hpage_struct : ∀ t ∈ Pages, (t ∩ Q).card = 2 ∧ ∃ v, v ∉ Q ∧ t = insert v (t ∩ Q) := by
      intro t ht
      have htneQ : t ≠ Q := (Finset.mem_erase.mp ht).1
      have htsdiff := Finset.mem_sdiff.mp (Finset.mem_erase.mp ht).2
      have htX : t ∈ tri X := htsdiff.1
      have htnotY : t ∉ tri Y := htsdiff.2
      have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htX).1).2
      have hge2 : 2 ≤ (t ∩ Q).card := by
        have hnotY : ¬ t.powersetCard 2 ⊆ Y := fun h =>
          htnotY (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htX).1, h⟩)
        rw [Finset.not_subset] at hnotY
        obtain ⟨e, het, henotY⟩ := hnotY
        have heX : e ∈ X := (Finset.mem_filter.mp htX).2 het
        have heQ : e ∈ Q.powersetCard 2 := by
          rw [hXY_eq] at heX
          exact (Finset.mem_union.mp heX).resolve_left henotY
        have hesub : e ⊆ t ∩ Q :=
          Finset.subset_inter (Finset.mem_powersetCard.mp het).1 (Finset.mem_powersetCard.mp heQ).1
        exact (Finset.mem_powersetCard.mp heQ).2 ▸ Finset.card_le_card hesub
      have hle2 : (t ∩ Q).card ≤ 2 := by
        by_contra h
        have h3 : 3 ≤ (t ∩ Q).card := by omega
        have h1 : t ∩ Q = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h2 : t ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact htneQ (h1.symm.trans h2)
      have hcard2 : (t ∩ Q).card = 2 := by omega
      have hdiff1 : (t \ Q).card = 1 := by
        have := Finset.card_sdiff_add_card_inter t Q
        omega
      obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hdiff1
      have hvmem : v ∈ t \ Q := hvEq ▸ Finset.mem_singleton_self v
      refine ⟨hcard2, v, (Finset.mem_sdiff.mp hvmem).2, ?_⟩
      ext z
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · intro hzt
        by_cases hzQ : z ∈ Q
        · exact Or.inr ⟨hzt, hzQ⟩
        · have hzdiff : z ∈ t \ Q := Finset.mem_sdiff.mpr ⟨hzt, hzQ⟩
          rw [hvEq, Finset.mem_singleton] at hzdiff
          exact Or.inl hzdiff
      · rintro (rfl | ⟨hzt, _⟩)
        · exact (Finset.mem_sdiff.mp hvmem).1
        · exact hzt
    let UsedBases : Finset (Finset V) := (Q.powersetCard 2).filter (fun e => ∃ t ∈ Pages, e ⊆ t)
    by_cases hUB1 : UsedBases.card ≤ 1
    · -- Case 1: UsedBases.card ≤ 1
      obtain ⟨P_Y, hPY_sub, hPY_card, hPY_disj, _⟩ :=
        TuzaBlockTripleLiftAux.blocks_exists_pack_avoid hL1 hL2 ∅ (fun W _ => by
          obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
          exact ⟨v, v, v, fun e he => (Finset.notMem_empty e he).elim⟩)
      obtain ⟨B_Y, hBY_sub, hBY_card, hBY_cov, _⟩ :=
        TuzaBlockTripleLiftAux.blocks_exists_cover hL1 hL2 hL3 ∅ ∅
          (Or.inr fun h0 => by have := (hL1 ∅ h0).1; simp at this)
      have hex_e0 : ∃ e0 ∈ Q.powersetCard 2, ∀ t ∈ Pages, e0 ⊆ t := by
        rcases UsedBases.eq_empty_or_nonempty with hUB0 | ⟨e0, he0UB⟩
        · obtain ⟨e0, he0Q⟩ := Finset.card_pos.mp (by
            rw [Finset.card_powersetCard, hQ3]; decide : 0 < (Q.powersetCard 2).card)
          refine ⟨e0, he0Q, fun t ht => ?_⟩
          have htQ : t ∩ Q ∈ UsedBases := Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (hpage_struct t ht).1⟩,
              t, ht, Finset.inter_subset_left⟩
          rw [hUB0] at htQ
          exact (Finset.notMem_empty _ htQ).elim
        · refine ⟨e0, (Finset.mem_filter.mp he0UB).1, fun t ht => ?_⟩
          have htQ : t ∩ Q ∈ UsedBases := Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (hpage_struct t ht).1⟩,
              t, ht, Finset.inter_subset_left⟩
          have heq : t ∩ Q = e0 := Finset.card_le_one.mp hUB1 _ htQ _ he0UB
          exact heq ▸ Finset.inter_subset_left
      obtain ⟨e0, he0Q, he0Pages⟩ := hex_e0
      have hQnotPY : Q ∉ P_Y := fun h => by
        have hle := htriY_inter_Q Q (hPY_sub h)
        rw [Finset.inter_self, hQ3] at hle; omega
      have he0notBY : e0 ∉ B_Y := fun h => (Finset.mem_sdiff.mp (hBY_sub h)).2 he0Q
      refine ⟨insert Q P_Y, insert e0 B_Y, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact Finset.insert_subset hQtri (hPY_sub.trans htriYX)
      · intro t ht u hu htu
        rcases Finset.mem_insert.mp ht with rfl | htY <;>
          rcases Finset.mem_insert.mp hu with rfl | huY
        · exact (htu rfl).elim
        · rw [Finset.inter_comm]; exact htriY_inter_Q u (hPY_sub huY)
        · exact htriY_inter_Q t (hPY_sub htY)
        · exact hPY_disj t htY u huY htu
      · exact Finset.insert_subset (hQX he0Q) (hBY_sub.trans hYX)
      · intro t ht
        by_cases htY : t ∈ tri Y
        · obtain ⟨e, heB, het⟩ := hBY_cov t htY
          exact ⟨e, Finset.mem_insert_of_mem heB, het⟩
        · by_cases htQ : t = Q
          · subst htQ
            exact ⟨e0, Finset.mem_insert_self _ _, (Finset.mem_powersetCard.mp he0Q).1⟩
          · have htP : t ∈ Pages := Finset.mem_erase.mpr ⟨htQ, Finset.mem_sdiff.mpr ⟨ht, htY⟩⟩
            exact ⟨e0, Finset.mem_insert_self _ _, he0Pages t htP⟩
      · rw [Finset.card_insert_of_notMem hQnotPY, Finset.card_insert_of_notMem he0notBY,
          hPY_card, hBY_card]
        omega
    · -- UsedBases.card ≥ 2
      by_cases htwo : ∃ t1 ∈ Pages, ∃ t2 ∈ Pages, t1 ∩ Q ≠ t2 ∩ Q ∧ t1 \ Q ≠ t2 \ Q
      · -- Case 2: Two pages with distinct bases and distinct apices
        obtain ⟨t1, ht1P, t2, ht2P, hbase_ne, hapex_ne⟩ := htwo
        obtain ⟨hb1, v1, hv1Q, ht1eq⟩ := hpage_struct t1 ht1P
        obtain ⟨hb2, v2, hv2Q, ht2eq⟩ := hpage_struct t2 ht2P
        have hv12 : v1 ≠ v2 := fun h => by
          apply hapex_ne
          have h1 : t1 \ Q = {v1} := by
            ext z; rw [ht1eq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | ⟨_, hzQ⟩, hznQ⟩
              · rfl
              · exact (hznQ hzQ).elim
            · rintro rfl; exact ⟨Or.inl rfl, hv1Q⟩
          have h2 : t2 \ Q = {v2} := by
            ext z; rw [ht2eq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | ⟨_, hzQ⟩, hznQ⟩
              · rfl
              · exact (hznQ hzQ).elim
            · rintro rfl; exact ⟨Or.inl rfl, hv2Q⟩
          rw [h1, h2, h]
        -- t1 ∩ Q and t2 ∩ Q are two distinct 2-subsets of Q (card 3), so their intersection has card 1
        have hinter_bases : ((t1 ∩ Q) ∩ (t2 ∩ Q)).card = 1 := by
          have hun : ((t1 ∩ Q) ∪ (t2 ∩ Q)).card ≤ 3 :=
            (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans hQ3.le
          have hcard := Finset.card_union_add_card_inter (t1 ∩ Q) (t2 ∩ Q)
          have hlt2 : ((t1 ∩ Q) ∩ (t2 ∩ Q)).card < 2 := by
            by_contra hge
            have h2 : 2 ≤ ((t1 ∩ Q) ∩ (t2 ∩ Q)).card := by omega
            have h1 : (t1 ∩ Q) ∩ (t2 ∩ Q) = t1 ∩ Q :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have h2' : (t1 ∩ Q) ∩ (t2 ∩ Q) = t2 ∩ Q :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hbase_ne (h1.symm.trans h2')
          omega
        obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hinter_bases
        have hu_mem : u ∈ (t1 ∩ Q) ∩ (t2 ∩ Q) := huEq ▸ Finset.mem_singleton_self u
        have hu1 : u ∈ t1 ∩ Q := (Finset.mem_inter.mp hu_mem).1
        have hu2 : u ∈ t2 ∩ Q := (Finset.mem_inter.mp hu_mem).2
        have huQ : u ∈ Q := (Finset.mem_inter.mp hu1).2
        obtain ⟨w1, hw1Eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hu1, hb1] : ((t1 ∩ Q).erase u).card = 1)
        obtain ⟨w2, hw2Eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hu2, hb2] : ((t2 ∩ Q).erase u).card = 1)
        have hw1_mem : w1 ∈ (t1 ∩ Q).erase u := hw1Eq ▸ Finset.mem_singleton_self w1
        have hw2_mem : w2 ∈ (t2 ∩ Q).erase u := hw2Eq ▸ Finset.mem_singleton_self w2
        have hw1u : w1 ≠ u := (Finset.mem_erase.mp hw1_mem).1
        have hw2u : w2 ≠ u := (Finset.mem_erase.mp hw2_mem).1
        have hw1Q : w1 ∈ Q := (Finset.mem_inter.mp (Finset.mem_erase.mp hw1_mem).2).2
        have hw2Q : w2 ∈ Q := (Finset.mem_inter.mp (Finset.mem_erase.mp hw2_mem).2).2
        have hb1_eq : t1 ∩ Q = {u, w1} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            by_cases hzu : z = u
            · exact Or.inl hzu
            · right
              have : z ∈ (t1 ∩ Q).erase u := Finset.mem_erase.mpr ⟨hzu, hz⟩
              rwa [hw1Eq, Finset.mem_singleton] at this
          · rintro (rfl | rfl)
            · exact hu1
            · exact (Finset.mem_erase.mp hw1_mem).2
        have hb2_eq : t2 ∩ Q = {u, w2} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            by_cases hzu : z = u
            · exact Or.inl hzu
            · right
              have : z ∈ (t2 ∩ Q).erase u := Finset.mem_erase.mpr ⟨hzu, hz⟩
              rwa [hw2Eq, Finset.mem_singleton] at this
          · rintro (rfl | rfl)
            · exact hu2
            · exact (Finset.mem_erase.mp hw2_mem).2
        have hw12 : w1 ≠ w2 := fun h => hbase_ne (by rw [hb1_eq, hb2_eq, h])
        have hv1u : v1 ≠ u := fun h => hv1Q (h ▸ huQ)
        have hv1w1 : v1 ≠ w1 := fun h => hv1Q (h ▸ hw1Q)
        have hv2u : v2 ≠ u := fun h => hv2Q (h ▸ huQ)
        have hv2w2 : v2 ≠ w2 := fun h => hv2Q (h ▸ hw2Q)
        have ht1_eq3 : t1 = {v1, u, w1} := by rw [ht1eq, hb1_eq]
        have ht2_eq3 : t2 = {v2, u, w2} := by rw [ht2eq, hb2_eq]
        have ht12_inter : (t1 ∩ t2).card ≤ 1 := by
          have hsub : t1 ∩ t2 ⊆ {u} := by
            intro z hz
            have hz1 := (Finset.mem_inter.mp hz).1
            have hz2 := (Finset.mem_inter.mp hz).2
            rw [ht1_eq3] at hz1; rw [ht2_eq3] at hz2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 ⊢
            rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
            · exact (hv12 h).elim
            · exact (hv1u h).elim
            · exact (hv1Q (h ▸ hw2Q)).elim
            · exact (hv2u h.symm).elim
            · exact rfl
            · exact (hw2u h.symm).elim
            · exact (hv2Q (h.symm ▸ hw1Q)).elim
            · exact (hw1u h).elim
            · exact (hw12 h).elim
          exact (Finset.card_le_card hsub).trans (by simp)
        have ht12_ne : t1 ≠ t2 := fun h => by
          have h1 : t1.card = 3 :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht1P).2).1).1).2
          rw [h, Finset.inter_self] at ht12_inter
          rw [← h] at ht12_inter; omega
        let S : Finset (Finset V) := {{v1, u}, {v1, w1}, {v2, u}, {v2, w2}}
        have hS_star : ∀ W ∈ L, ∃ v a1 a2 : V, ∀ e ∈ S, e ⊆ W → e.card = 2 ∧ v ∈ e ∧ e ⊆ {v, a1, a2} := by
          intro W hWL
          have hWQ1 := hW_inter_Q W hWL
          have hno_pair : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → x ∈ W → y ∉ W := fun x hx y hy hne hxW hyW => by
            have hsub : ({x, y} : Finset V) ⊆ W ∩ Q := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h2
            omega
          by_cases huW : u ∈ W
          · have hw1nW : w1 ∉ W := hno_pair u huQ w1 hw1Q hw1u.symm huW
            have hw2nW : w2 ∉ W := hno_pair u huQ w2 hw2Q hw2u.symm huW
            refine ⟨u, v1, v2, fun e heS heW => ?_⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
            rcases heS with rfl | rfl | rfl | rfl
            · exact ⟨by rw [Finset.card_insert_of_notMem (by simp [hv1u]), Finset.card_singleton],
                by simp, fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with rfl | rfl <;> simp⟩
            · exact (hw1nW (heW (by simp))).elim
            · exact ⟨by rw [Finset.card_insert_of_notMem (by simp [hv2u]), Finset.card_singleton],
                by simp, fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with rfl | rfl <;> simp⟩
            · exact (hw2nW (heW (by simp))).elim
          · by_cases hw1W : w1 ∈ W
            · have hw2nW : w2 ∉ W := hno_pair w1 hw1Q w2 hw2Q hw12 hw1W
              refine ⟨w1, v1, v1, fun e heS heW => ?_⟩
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
              rcases heS with rfl | rfl | rfl | rfl
              · exact (huW (heW (by simp))).elim
              · exact ⟨by rw [Finset.card_insert_of_notMem (by simp [hv1w1]), Finset.card_singleton],
                  by simp, fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with rfl | rfl <;> simp⟩
              · exact (huW (heW (by simp))).elim
              · exact (hw2nW (heW (by simp))).elim
            · by_cases hw2W : w2 ∈ W
              · refine ⟨w2, v2, v2, fun e heS heW => ?_⟩
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
                rcases heS with rfl | rfl | rfl | rfl
                · exact (huW (heW (by simp))).elim
                · exact (hw1W (heW (by simp))).elim
                · exact (huW (heW (by simp))).elim
                · exact ⟨by rw [Finset.card_insert_of_notMem (by simp [hv2w2]), Finset.card_singleton],
                    by simp, fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with rfl | rfl <;> simp⟩
              · refine ⟨u, u, u, fun e heS heW => ?_⟩
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
                rcases heS with rfl | rfl | rfl | rfl
                · exact (huW (heW (by simp))).elim
                · exact (hw1W (heW (by simp))).elim
                · exact (huW (heW (by simp))).elim
                · exact (hw2W (heW (by simp))).elim
        obtain ⟨P_Y, hPY_sub, hPY_card, hPY_disj, hPY_avoid⟩ :=
          TuzaBlockTripleLiftAux.blocks_exists_pack_avoid hL1 hL2 S hS_star
        obtain ⟨B_Y, hBY_sub, hBY_card, hBY_cov, _⟩ :=
          TuzaBlockTripleLiftAux.blocks_exists_cover hL1 hL2 hL3 ∅ ∅
            (Or.inr fun h0 => by have := (hL1 ∅ h0).1; simp at this)
        have hPY_disj_t1 : ∀ t ∈ P_Y, (t ∩ t1).card ≤ 1 := by
          intro t ht
          by_contra h
          have h2 : 2 ≤ (t ∩ t1).card := by omega
          obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
          have het : e ⊆ t := hesub.trans Finset.inter_subset_left
          have het1 : e ⊆ t1 := hesub.trans Finset.inter_subset_right
          by_cases hv1e : v1 ∈ e
          · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv1e, he2]; omega : 0 < (e.erase v1).card)
            have hzv1 : z ≠ v1 := (Finset.mem_erase.mp hz).1
            have hze : z ∈ e := (Finset.mem_erase.mp hz).2
            have heEq : e = {v1, z} :=
              (Finset.eq_of_subset_of_card_le (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
                (by rw [Finset.card_insert_of_notMem (by simp [hzv1.symm]), Finset.card_singleton, he2])).symm
            have hzt1 : z ∈ t1 := het1 hze
            rw [ht1_eq3] at hzt1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzt1
            rcases hzt1 with h | h | h
            · exact hzv1 h
            · rw [h] at heEq; exact hPY_avoid t ht {v1, u} (by simp [S]) (heEq ▸ het)
            · rw [h] at heEq; exact hPY_avoid t ht {v1, w1} (by simp [S]) (heEq ▸ het)
          · have heQ : e ⊆ Q := by
              intro z hz
              have hzt1 : z ∈ t1 := het1 hz
              rw [ht1_eq3] at hzt1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzt1
              rcases hzt1 with rfl | rfl | rfl
              · exact (hv1e hz).elim
              · exact huQ
              · exact hw1Q
            have hle := htriY_inter_Q t (hPY_sub ht)
            have h2' := Finset.card_le_card (Finset.subset_inter het heQ)
            omega
        have hPY_disj_t2 : ∀ t ∈ P_Y, (t ∩ t2).card ≤ 1 := by
          intro t ht
          by_contra h
          have h2 : 2 ≤ (t ∩ t2).card := by omega
          obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
          have het : e ⊆ t := hesub.trans Finset.inter_subset_left
          have het2 : e ⊆ t2 := hesub.trans Finset.inter_subset_right
          by_cases hv2e : v2 ∈ e
          · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv2e, he2]; omega : 0 < (e.erase v2).card)
            have hzv2 : z ≠ v2 := (Finset.mem_erase.mp hz).1
            have hze : z ∈ e := (Finset.mem_erase.mp hz).2
            have heEq : e = {v2, z} :=
              (Finset.eq_of_subset_of_card_le (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
                (by rw [Finset.card_insert_of_notMem (by simp [hzv2.symm]), Finset.card_singleton, he2])).symm
            have hzt2 : z ∈ t2 := het2 hze
            rw [ht2_eq3] at hzt2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzt2
            rcases hzt2 with h | h | h
            · exact hzv2 h
            · rw [h] at heEq; exact hPY_avoid t ht {v2, u} (by simp [S]) (heEq ▸ het)
            · rw [h] at heEq; exact hPY_avoid t ht {v2, w2} (by simp [S]) (heEq ▸ het)
          · have heQ : e ⊆ Q := by
              intro z hz
              have hzt2 : z ∈ t2 := het2 hz
              rw [ht2_eq3] at hzt2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzt2
              rcases hzt2 with rfl | rfl | rfl
              · exact (hv2e hz).elim
              · exact huQ
              · exact hw2Q
            have hle := htriY_inter_Q t (hPY_sub ht)
            have h2' := Finset.card_le_card (Finset.subset_inter het heQ)
            omega
        have ht1X : t1 ∈ tri X := (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht1P).2).1
        have ht2X : t2 ∈ tri X := (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht2P).2).1
        have ht1notPY : t1 ∉ P_Y := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht1P).2).2 (hPY_sub h)
        have ht2notPY : t2 ∉ P_Y := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht2P).2).2 (hPY_sub h)
        have hdisj_BQ : Disjoint B_Y (Q.powersetCard 2) :=
          Finset.disjoint_left.mpr fun e heB heQ => (Finset.mem_sdiff.mp (hBY_sub heB)).2 heQ
        refine ⟨insert t1 (insert t2 P_Y), B_Y ∪ Q.powersetCard 2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · exact Finset.insert_subset ht1X (Finset.insert_subset ht2X (hPY_sub.trans htriYX))
        · intro t ht u hu htu
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact (htu rfl).elim
            · rcases Finset.mem_insert.mp hu' with rfl | huY
              · exact ht12_inter
              · rw [Finset.inter_comm]; exact hPY_disj_t1 u huY
          · rcases Finset.mem_insert.mp ht' with rfl | htY
            · rcases Finset.mem_insert.mp hu with rfl | hu'
              · rw [Finset.inter_comm]; exact ht12_inter
              · rcases Finset.mem_insert.mp hu' with rfl | huY
                · exact (htu rfl).elim
                · rw [Finset.inter_comm]; exact hPY_disj_t2 u huY
            · rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hPY_disj_t1 t htY
              · rcases Finset.mem_insert.mp hu' with rfl | huY
                · exact hPY_disj_t2 t htY
                · exact hPY_disj t htY u huY htu
        · exact Finset.union_subset (hBY_sub.trans hYX) hQX
        · intro t ht
          by_cases htY : t ∈ tri Y
          · obtain ⟨e, heB, het⟩ := hBY_cov t htY
            exact ⟨e, Finset.mem_union_left _ heB, het⟩
          · have hnotY : ¬ t.powersetCard 2 ⊆ Y := fun h =>
              htY (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, h⟩)
            rw [Finset.not_subset] at hnotY
            obtain ⟨e, het, henotY⟩ := hnotY
            have heX : e ∈ X := (Finset.mem_filter.mp ht).2 het
            have heQ : e ∈ Q.powersetCard 2 := by
              rw [hXY_eq] at heX
              exact (Finset.mem_union.mp heX).resolve_left henotY
            exact ⟨e, Finset.mem_union_right _ heQ, (Finset.mem_powersetCard.mp het).1⟩
        · rw [Finset.card_insert_of_notMem (by simp [ht12_ne, ht1notPY]),
            Finset.card_insert_of_notMem ht2notPY,
            Finset.card_union_of_disjoint hdisj_BQ,
            Finset.card_powersetCard, hQ3, hPY_card, hBY_card]
          have hch : Nat.choose 3 2 = 3 := by decide
          omega
      · -- Case 3: UsedBases.card ≥ 2 and all pages share a common apex v
        push Not at htwo
        obtain ⟨e1, he1UB, e2, he2UB, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < UsedBases.card)
        obtain ⟨t1, ht1P, he1t1⟩ := (Finset.mem_filter.mp he1UB).2
        obtain ⟨t2, ht2P, he2t2⟩ := (Finset.mem_filter.mp he2UB).2
        have he1Q : e1 ∈ Q.powersetCard 2 := (Finset.mem_filter.mp he1UB).1
        have he2Q : e2 ∈ Q.powersetCard 2 := (Finset.mem_filter.mp he2UB).1
        have ht1b : t1 ∩ Q = e1 :=
          (Finset.eq_of_subset_of_card_le
            (Finset.subset_inter he1t1 (Finset.mem_powersetCard.mp he1Q).1)
            (by rw [(Finset.mem_powersetCard.mp he1Q).2, (hpage_struct t1 ht1P).1])).symm
        have ht2b : t2 ∩ Q = e2 :=
          (Finset.eq_of_subset_of_card_le
            (Finset.subset_inter he2t2 (Finset.mem_powersetCard.mp he2Q).1)
            (by rw [(Finset.mem_powersetCard.mp he2Q).2, (hpage_struct t2 ht2P).1])).symm
        obtain ⟨_, v, hvQ, ht1eq⟩ := hpage_struct t1 ht1P
        have ht1diff : t1 \ Q = {v} := by
          ext z; rw [ht1eq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
            Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | ⟨_, hzQ⟩, hznQ⟩
            · rfl
            · exact (hznQ hzQ).elim
          · rintro rfl; exact ⟨Or.inl rfl, hvQ⟩
        have ht2diff : t2 \ Q = {v} := (htwo t1 ht1P t2 ht2P (by rw [ht1b, ht2b]; exact he12)).symm.trans ht1diff
        have hall_apex : ∀ t ∈ Pages, t \ Q = {v} := by
          intro t ht
          by_cases hbase : t ∩ Q = e1
          · exact (htwo t ht t2 ht2P (by rw [hbase, ht2b]; exact he12)).trans ht2diff
          · exact (htwo t ht t1 ht1P (by rw [ht1b]; exact hbase)).trans ht1diff
        have hall_v_in : ∀ t ∈ Pages, v ∈ t := fun t ht =>
          (Finset.mem_sdiff.mp (hall_apex t ht ▸ Finset.mem_singleton_self v)).1
        -- K = insert v Q is a K_4 in X
        let K : Finset V := insert v Q
        have hK4 : K.card = 4 := by rw [Finset.card_insert_of_notMem hvQ, hQ3]
        have hQK : Q ⊆ K := Finset.subset_insert v Q
        have he12_union : e1 ∪ e2 = Q := by
          have hsub : e1 ∪ e2 ⊆ Q :=
            Finset.union_subset (Finset.mem_powersetCard.mp he1Q).1 (Finset.mem_powersetCard.mp he2Q).1
          have hcard : 3 ≤ (e1 ∪ e2).card := by
            by_contra hlt
            have hle2 : (e1 ∪ e2).card ≤ 2 := by omega
            have h1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
              (by rw [(Finset.mem_powersetCard.mp he1Q).2]; omega)
            have h2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right
              (by rw [(Finset.mem_powersetCard.mp he2Q).2]; omega)
            exact he12 (h1.trans h2.symm)
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        have hKsub : K.powersetCard 2 ⊆ X := by
          intro e he
          have heK := Finset.mem_powersetCard.mp he
          by_cases hve : v ∈ e
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hve, heK.2]; omega : 0 < (e.erase v).card)
            have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
            have hxe : x ∈ e := (Finset.mem_erase.mp hx).2
            have hxQ : x ∈ Q := (Finset.mem_insert.mp (heK.1 hxe)).resolve_left hxv
            have heEq : e = {v, x} :=
              (Finset.eq_of_subset_of_card_le (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption)
                (by rw [Finset.card_insert_of_notMem (by simp [hxv.symm]), Finset.card_singleton, heK.2])).symm
            have hx12 : x ∈ e1 ∪ e2 := he12_union.symm ▸ hxQ
            rcases Finset.mem_union.mp hx12 with hx1 | hx2
            · have het1 : e ∈ t1.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨by
                rw [heEq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hall_v_in t1 ht1P
                · exact he1t1 hx1, heK.2⟩
              exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht1P).2).1).2 het1
            · have het2 : e ∈ t2.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨by
                rw [heEq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hall_v_in t2 ht2P
                · exact he2t2 hx2, heK.2⟩
              exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht2P).2).1).2 het2
          · have heQ : e ⊆ Q := fun z hz =>
              (Finset.mem_insert.mp (heK.1 hz)).resolve_left (fun h => hve (h ▸ hz))
            exact hQX (Finset.mem_powersetCard.mpr ⟨heQ, heK.2⟩)
        -- Since K is not detached, there is an outside triangle t0 ∈ tri X sharing an edge with K
        have hnotdetK : ¬ detached X K := fun h => hnodet ⟨K, hK4, hQK, h⟩
        have hex_out : ∃ t0 ∈ tri X, 2 ≤ (t0 ∩ K).card ∧ ¬ t0 ⊆ K := by
          by_contra hall
          push Not at hall
          exact hnotdetK ⟨hKsub, hall⟩
        obtain ⟨t0, ht0X, ht0K2, ht0nsubK⟩ := hex_out
        -- t0 cannot be in Pages or equal to Q, so t0 ∈ tri Y
        have ht0Y : t0 ∈ tri Y := by
          by_contra ht0notY
          by_cases ht0Q : t0 = Q
          · exact ht0nsubK (ht0Q ▸ hQK)
          · have ht0P : t0 ∈ Pages := Finset.mem_erase.mpr ⟨ht0Q, Finset.mem_sdiff.mpr ⟨ht0X, ht0notY⟩⟩
            have hsubK : t0 ⊆ K := by
              intro z hz
              by_cases hzQ : z ∈ Q
              · exact Finset.mem_insert_of_mem hzQ
              · have hzdiff : z ∈ t0 \ Q := Finset.mem_sdiff.mpr ⟨hz, hzQ⟩
                rw [hall_apex t0 ht0P, Finset.mem_singleton] at hzdiff
                exact hzdiff ▸ Finset.mem_insert_self v Q
            exact ht0nsubK hsubK
        -- Since t0 ∈ tri Y, (t0 ∩ Q).card ≤ 1, while (t0 ∩ K).card ≥ 2, so v ∈ t0 and ∃ x ∈ t0 ∩ Q
        have hvt0 : v ∈ t0 := by
          by_contra hvn
          have hsub : t0 ∩ K ⊆ t0 ∩ Q := fun z hz => by
            have hzt := (Finset.mem_inter.mp hz).1
            have hzK := (Finset.mem_inter.mp hz).2
            exact Finset.mem_inter.mpr ⟨hzt, (Finset.mem_insert.mp hzK).resolve_left (fun h => hvn (h ▸ hzt))⟩
          have hle := (Finset.card_le_card hsub).trans (htriY_inter_Q t0 ht0Y)
          omega
        have hex_x : ∃ x ∈ t0 ∩ Q, True := by
          have hpos : 0 < ((t0 ∩ K).erase v).card := by
            have h1 := Finset.card_erase_of_mem (s := t0 ∩ K) (a := v)
              (Finset.mem_inter.mpr ⟨hvt0, Finset.mem_insert_self v Q⟩)
            omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hxK := Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
          exact ⟨x, Finset.mem_inter.mpr ⟨hxK.1, (Finset.mem_insert.mp hxK.2).resolve_left hxv⟩, trivial⟩
        obtain ⟨x, hx, _⟩ := hex_x
        have hxt0 : x ∈ t0 := (Finset.mem_inter.mp hx).1
        have hxQ : x ∈ Q := (Finset.mem_inter.mp hx).2
        have hxv : x ≠ v := fun h => hvQ (h ▸ hxQ)
        obtain ⟨W0, hW0L, ht0W0⟩ := hL3 t0 ht0Y
        let e_spoke : Finset V := {v, x}
        have he_spoke_W0 : e_spoke ∈ W0.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨by
            intro z hz; simp only [e_spoke, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact ht0W0 hvt0
            · exact ht0W0 hxt0,
            by rw [Finset.card_insert_of_notMem (by simp [hxv.symm]), Finset.card_singleton]⟩
        obtain ⟨B_Y, hBY_sub, hBY_card, hBY_cov, hspoke_in_BY⟩ :=
          TuzaBlockTripleLiftAux.blocks_exists_cover hL1 hL2 hL3 e_spoke W0
            (Or.inl ⟨hW0L, he_spoke_W0⟩)
        obtain ⟨P_Y, hPY_sub, hPY_card, hPY_disj, _⟩ :=
          TuzaBlockTripleLiftAux.blocks_exists_pack_avoid hL1 hL2 ∅ (fun _ _ =>
            ⟨v, v, v, fun e he => (Finset.notMem_empty e he).elim⟩)
        let e_opp : Finset V := Q.erase x
        have he_opp_Q : e_opp ∈ Q.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.erase_subset x Q, by rw [Finset.card_erase_of_mem hxQ, hQ3]⟩
        have hQnotPY : Q ∉ P_Y := fun h => by
          have hle := htriY_inter_Q Q (hPY_sub h)
          rw [Finset.inter_self, hQ3] at hle; omega
        have he_opp_not_BY : e_opp ∉ B_Y := fun h => (Finset.mem_sdiff.mp (hBY_sub h)).2 he_opp_Q
        refine ⟨insert Q P_Y, insert e_opp B_Y, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · exact Finset.insert_subset hQtri (hPY_sub.trans htriYX)
        · intro t ht u hu htu
          rcases Finset.mem_insert.mp ht with rfl | htY <;>
            rcases Finset.mem_insert.mp hu with rfl | huY
          · exact (htu rfl).elim
          · rw [Finset.inter_comm]; exact htriY_inter_Q u (hPY_sub huY)
          · exact htriY_inter_Q t (hPY_sub htY)
          · exact hPY_disj t htY u huY htu
        · exact Finset.insert_subset (hQX he_opp_Q) (hBY_sub.trans hYX)
        · intro t ht
          by_cases htY : t ∈ tri Y
          · obtain ⟨e, heB, het⟩ := hBY_cov t htY
            exact ⟨e, Finset.mem_insert_of_mem heB, het⟩
          · by_cases htQ : t = Q
            · subst htQ
              exact ⟨e_opp, Finset.mem_insert_self _ _, Finset.erase_subset x _⟩
            · have htP : t ∈ Pages := Finset.mem_erase.mpr ⟨htQ, Finset.mem_sdiff.mpr ⟨ht, htY⟩⟩
              by_cases hxt : x ∈ t
              · refine ⟨e_spoke, Finset.mem_insert_of_mem (hspoke_in_BY hW0L), ?_⟩
                intro z hz; simp only [e_spoke, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hall_v_in t htP
                · exact hxt
              · refine ⟨e_opp, Finset.mem_insert_self _ _, ?_⟩
                have hsub : t ∩ Q ⊆ e_opp := fun z hz =>
                  Finset.mem_erase.mpr ⟨fun h => hxt (h ▸ (Finset.mem_inter.mp hz).1),
                    (Finset.mem_inter.mp hz).2⟩
                have hEq : t ∩ Q = e_opp := Finset.eq_of_subset_of_card_le hsub
                  (by rw [(hpage_struct t htP).1, Finset.card_erase_of_mem hxQ, hQ3])
                exact hEq ▸ Finset.inter_subset_left
        · rw [Finset.card_insert_of_notMem hQnotPY, Finset.card_insert_of_notMem he_opp_not_BY,
            hPY_card, hBY_card]
          omega
  -- Combine Steps A, B, C
  by_cases hdet : ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ detached X K
  · have hbpX : bp X := hdet_imp_bp hdet
    have hns : ¬ slack X := hbp_no_slack hbpX
    exact ⟨Or.inr hbpX, ⟨fun _ => hdet, fun _ => hns⟩⟩
  · have hs : slack X := hno_det_imp_slack hdet
    exact ⟨Or.inl hs, ⟨fun hns => (hns hs).elim, fun h => (hdet h).elim⟩⟩
namespace Conjectures.Erdos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

-- Optimal packings and covers and the minimum failing edge set.
private def Optimal (D P B : Finset (Finset V)) : Prop :=
  pack D P ∧ cover D B ∧
  (∀ P', pack D P' → P'.card ≤ P.card) ∧
  (∀ B', cover D B' → B.card ≤ B'.card)

private def Good (D : Finset (Finset V)) : Prop :=
  slack D ∨ ∃ L, blocks D L

private theorem optimal_exists (D : Finset (Finset V))
    : ∃ P B, Optimal D P B := by
  classical
  let Ps := (tri D).powerset.filter (pack D)
  let Bs := D.powerset.filter (cover D)
  have hp : ∅ ∈ Ps := by simp [Ps, pack]
  have hc : cover D D := by
    refine ⟨Subset.rfl, ?_⟩
    intro t ht
    obtain ⟨e,he,hc⟩ := exists_subset_card_eq
      (s := t) (n := 2) (by rw [(mem_tri.mp ht).1]; omega)
    exact ⟨e, (mem_tri.mp ht).2 (mem_powersetCard.mpr ⟨he,hc⟩),he⟩
  have hb : D ∈ Bs := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hc⟩
  obtain ⟨P,hP,hm⟩ := exists_max_image Ps card ⟨∅,hp⟩
  obtain ⟨B,hB,hn⟩ := exists_max_image Bs (fun B => D.card - B.card) ⟨D,hb⟩
  refine ⟨P,B,(mem_filter.mp hP).2,(mem_filter.mp hB).2,?_,?_⟩
  · intro Q hQ
    exact hm Q (mem_filter.mpr ⟨mem_powerset.mpr hQ.1,hQ⟩)
  · intro C hC
    have hh := hn C (mem_filter.mpr ⟨mem_powerset.mpr hC.1,hC⟩)
    have hbc := card_le_card (mem_filter.mp hB).2.1
    have hcc := card_le_card hC.1
    omega

private theorem add_removed_cover {D F A : Finset (Finset V)} (hF : F ⊆ D)
    (hA : cover (D \ F) A) : cover D (A ∪ F) :=
  cover_join sdiff_subset hA hF fun _ ht hn => by
    obtain ⟨e,he,het⟩ := lost ht hn
    exact ⟨e,mem_union_right _ he,(mem_powersetCard.mp het).1⟩

private theorem minimum_failure (E : Finset (Finset V)) (h : ¬ Good E) :
    ∃ D ⊆ E, ¬ Good D ∧ ∀ Y ⊆ D, Y ≠ D → Good Y := by
  classical
  let candidates := E.powerset.filter (fun Y => ¬ Good Y)
  obtain ⟨D,hD,hmin⟩ := exists_max_image candidates (fun Y => E.card - Y.card)
    ⟨E,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  have hDE := mem_powerset.mp (mem_filter.mp hD).1
  refine ⟨D,hDE,(mem_filter.mp hD).2,?_⟩
  intro Y hYD hnY
  by_contra hn
  have hYE := hYD.trans hDE
  have hh := hmin Y (mem_filter.mpr ⟨mem_powerset.mpr hYE,hn⟩)
  have hY := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYD,hnY⟩)
  have hD := card_le_card hDE
  omega

omit [Fintype V] in
private theorem strict_subset_difference {D F : Finset (Finset V)}
    (he : ∃ e ∈ F, e ∈ D) : D \ F ≠ D := by
  obtain ⟨e,heF,heD⟩ := he
  intro h
  exact (mem_sdiff.mp (h.symm ▸ heD)).2 heF

private theorem triangle_residual_slack {D : Finset (Finset V)}
    (hD : ∀ e ∈ D, e.card = 2) (hn : ¬ Good D)
    (hm : ∀ Y ⊆ D, Y ≠ D → Good Y) {t : Finset V} (ht : t ∈ tri D) :
    slack (D \ t.powersetCard 2) := by
  obtain ⟨hc,hs⟩ := mem_tri.mp ht
  obtain ⟨e,he,hec⟩ := exists_subset_card_eq (s := t) (n := 2) (by omega)
  have het := mem_powersetCard.mpr ⟨he,hec⟩
  have hnY := strict_subset_difference ⟨e,het,hs het⟩
  rcases hm _ sdiff_subset hnY with hs' | hblocks
  · exact hs'
  · have h := TuzaBlockTripleLift D t hD hc hblocks
    have hEq : D ∪ t.powersetCard 2 = D := union_eq_left.mpr hs
    exact (hn (hEq ▸ h.1)).elim

private theorem minimal_has_pages {D : Finset (Finset V)}
    (hD : ∀ e ∈ D, e.card = 2) (hn : ¬ Good D)
    (hm : ∀ Y ⊆ D, Y ≠ D → Good Y) :
    ∀ e ∈ D, 2 ≤ ((tri D).filter (fun t => e ⊆ t)).card := by
  classical
  intro e he
  by_contra! h
  have he2 := hD e he
  let F := (tri D).filter (fun t => e ⊆ t)
  change F.card < 2 at h
  by_cases hz : F.Nonempty
  · obtain ⟨t,ht⟩ := hz
    have htD := (mem_filter.mp ht).1
    have het := (mem_filter.mp ht).2
    let Y := D \ t.powersetCard 2
    have hc : (t.powersetCard 2 \ {e}).card = 2 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_powersetCard.mpr ⟨het,he2⟩)),
        card_powersetCard, (mem_tri.mp htD).1, card_singleton]
      decide
    let C := t.powersetCard 2 \ {e}
    change C.card = 2 at hc
    have hit : ∀ u ∈ tri D, u ∉ tri Y → ∃ f ∈ C, f ⊆ u := by
      intro u hu hn
      obtain ⟨f,hf,hfu⟩ := lost hu hn
      by_cases hf' : f = e
      · subst f
        have huF : u ∈ F := mem_filter.mpr ⟨hu,(mem_powersetCard.mp hfu).1⟩
        have hut : u = t := card_le_one.mp (by omega : F.card ≤ 1) u huF t ht
        subst u
        obtain ⟨g,hg⟩ := card_pos.mp (show 0 < C.card by omega)
        exact ⟨g,hg,(mem_powersetCard.mp (mem_sdiff.mp hg).1).1⟩
      · exact ⟨f,mem_sdiff.mpr ⟨hf,by simpa using hf'⟩,(mem_powersetCard.mp hfu).1⟩
    obtain ⟨R,A,hR,hA,hcRA⟩ := triangle_residual_slack hD hn hm htD
    obtain ⟨hP,hpc⟩ := pack_extend (F := ∅) (show Y ⊆ D from sdiff_subset) hR
      (pack_one htD) (by simp) (by
        intro f hf hfY
        exact ((mem_sdiff.mp hfY).2 (by simpa [edges] using hf)).elim)
    apply hn
    left
    refine ⟨R ∪ {t},A ∪ C,hP,cover_join sdiff_subset hA
      (sdiff_subset.trans (mem_tri.mp htD).2) ?_,?_⟩
    · intro u hu hnu
      obtain ⟨f,hf,hfu⟩ := hit u hu hnu
      exact ⟨f,mem_union_right _ hf,hfu⟩
    · rw [card_singleton] at hpc
      have := card_union_le A C
      change C.card = 2 at hc
      change (R ∪ {t}).card = R.card + 1 at hpc
      omega
  · let Y := D \ {e}
    have htri : tri Y = tri D := by
      apply Subset.antisymm (tri_mono sdiff_subset)
      intro t ht
      refine mem_tri.mpr ⟨(mem_tri.mp ht).1,fun f hf => mem_sdiff.mpr
        ⟨(mem_tri.mp ht).2 hf,?_⟩⟩
      intro hfe
      simp only [mem_singleton] at hfe
      subst f
      exact hz ⟨t,mem_filter.mpr ⟨ht,(mem_powersetCard.mp hf).1⟩⟩
    apply hn
    rcases hm Y sdiff_subset (strict_subset_difference ⟨e,by simp,he⟩) with
      ⟨P,B,hP,hB,hc⟩ | ⟨L,hL,hsep,hcov⟩
    · exact Or.inl ⟨P,B,⟨by simpa [htri] using hP.1,hP.2⟩,
        ⟨hB.1.trans sdiff_subset,fun t ht => hB.2 t (htri.symm ▸ ht)⟩,hc⟩
    · exact Or.inr ⟨L,fun K hK => ⟨(hL K hK).1,(hL K hK).2.trans sdiff_subset⟩,
        hsep,fun t ht => hcov t (htri.symm ▸ ht)⟩

end Conjectures.Erdos
namespace Conjectures.Erdos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem different_triangle_on_edge {D : Finset (Finset V)} {a b c : V}
    (hab : a ≠ b) (he : 2 ≤ ((tri D).filter (fun t => ({a,b} : Finset V) ⊆ t)).card) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ({a,b,x} : Finset V) ∈ tri D := by
  have hc : ({{a,b,c}} : Finset (Finset V)).card <
      ((tri D).filter (fun t => ({a,b} : Finset V) ⊆ t)).card := by
    rw [card_singleton]
    omega
  obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨htD,habt⟩ := mem_filter.mp ht
  obtain ⟨x,_,hxa,hxb,rfl⟩ := triangle_on (mem_tri.mp htD).1 hab habt
  exact ⟨x,hxa,hxb,fun h => hn (by simp [h]),htD⟩

end Conjectures.Erdos
namespace Conjectures.Erdos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private def Bad (D : Finset (Finset V)) (r : ℕ) :=
  ∃ K : Finset V, K.card = r ∧ K.powersetCard 2 ⊆ D ∧
    ∃ e f : Finset V, e ≠ f ∧ (e ∩ f).Nonempty ∧
      (e ∈ K.powersetCard 2 ∧ ∀ t ∈ tri D, e ⊆ t → t ⊆ K) ∧
      (f ∈ K.powersetCard 2 ∧ ∀ t ∈ tri D, f ⊆ t → t ⊆ K)

private theorem triangle_removal {D P B : Finset (Finset V)} {t : Finset V}
    (hopt : Optimal D P B) (hs : ¬ slack D) (ht : t ∈ tri D)
    (hY : slack (D \ t.powersetCard 2)) :
    ∃ R A, Optimal (D \ t.powersetCard 2) R A ∧
      R.card + 1 = P.card ∧ A.card + 3 = B.card ∧ B.card = 2 * P.card := by
  classical
  obtain ⟨R,A,hRA⟩ := optimal_exists (D \ t.powersetCard 2)
  obtain ⟨Q,C,hQ,hC,hc⟩ := hY
  have hA := hRA.2.2.2 C hC
  have hR := hRA.2.2.1 Q hQ
  have hB := (hopt.2.2.2 _ (add_removed_cover (mem_tri.mp ht).2 hRA.2.1)).trans
    (card_union_le A (t.powersetCard 2))
  rw [card_powersetCard,(mem_tri.mp ht).1] at hB
  have hc3 : Nat.choose 3 2 = 3 := by decide
  rw [hc3] at hB
  obtain ⟨hpr,hcount⟩ := pack_extend (F := ∅)
      (show D \ t.powersetCard 2 ⊆ D from sdiff_subset) hRA.1 (pack_one ht)
      (by simp) (by
        intro e he hy
        exact ((mem_sdiff.mp hy).2 (by simpa [edges] using he)).elim)
  have hmax := hopt.2.2.1 _ hpr
  rw [hcount,card_singleton] at hmax
  have hmin : 2 * P.card ≤ B.card := by
    by_contra! hh
    exact hs ⟨P,B,hopt.1,hopt.2.1,by omega⟩
  exact ⟨R,A,hRA,by omega,by omega,by omega⟩

private theorem detached_lift {D : Finset (Finset V)} {K : Finset V}
    (hk : K.card = 4 ∨ K.card = 5) (hK : K.powersetCard 2 ⊆ D)
    (hd : ∀ t ∈ tri D, 2 ≤ (t ∩ K).card → t ⊆ K)
    (hg : Good (D \ K.powersetCard 2)) : Good D := by
  classical
  let Y := D \ K.powersetCard 2
  have contain {t : Finset V} (ht : t ∈ tri D) (htY : t ∉ tri Y) : t ⊆ K := by
    obtain ⟨e,he,het⟩ := lost ht htY
    have hh := card_le_card (subset_inter (mem_powersetCard.mp het).1 (mem_powersetCard.mp he).1)
    rw [(mem_powersetCard.mp he).2] at hh
    exact hd t ht hh
  have hblock : blocks (K.powersetCard 2) {K} := by
    refine ⟨?_,?_,?_⟩
    · intro W hW
      obtain rfl := mem_singleton.mp hW
      exact ⟨hk,Subset.rfl⟩
    · intro W hW U hU hn
      exact (hn ((mem_singleton.mp hW).trans (mem_singleton.mp hU).symm)).elim
    · intro t ht
      refine ⟨K,by simp,?_⟩
      intro x hx
      have ht2 : 2 ≤ t.card := by rw [(mem_tri.mp ht).1]; omega
      obtain ⟨y,hy,hyx⟩ := exists_mem_ne (show 1 < t.card by omega) x
      have hxy := pair_mem (mem_tri.mp ht).2 hyx.symm hx hy
      exact (mem_powersetCard.mp hxy).1 (by simp)
  rcases hg with ⟨P,B,hP,hB,hbc⟩ | ⟨L,hL⟩
  · obtain ⟨m,hm,hm2⟩ := exists_subset_card_eq (s := K) (n := 2) (by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by omega)
    obtain ⟨Q,C,hQ,hC,_,_,hc⟩ := solve_blocks (F := ∅) hblock hm2
      (fun _ _ => ⟨x,x,x,by simp⟩)
    obtain ⟨hp,hpc⟩ := pack_extend (F := ∅) (show Y ⊆ D from sdiff_subset) hP
      ⟨hQ.1.trans (tri_mono hK),hQ.2⟩ (by simp) (by
        intro e he heY
        obtain ⟨t,ht,het⟩ := mem_biUnion.mp he
        exact ((mem_sdiff.mp heY).2 ((mem_tri.mp (hQ.1 ht)).2 het)).elim)
    left
    refine ⟨P ∪ Q,B ∪ C,hp,cover_join sdiff_subset hB (hC.1.trans hK) ?_,?_⟩
    · intro t ht htY
      have htK : t ∈ tri (K.powersetCard 2) :=
        mem_tri.mpr ⟨(mem_tri.mp ht).1, powersetCard_mono (contain ht htY)⟩
      obtain ⟨e,he,het⟩ := hC.2 t htK
      exact ⟨e,mem_union_right _ he,het⟩
    · have := card_union_le B C
      omega
  · right
    have hsep : ∀ W ∈ L, (K ∩ W).card ≤ 1 := by
      intro W hW
      apply small_inter.mpr
      intro e heK heW
      exact (mem_sdiff.mp ((hL.1 W hW).2 heW)).2 heK
    refine ⟨insert K L,?_,?_,?_⟩
    · intro W hW
      rcases mem_insert.mp hW with rfl | hW
      · exact ⟨hk,hK⟩
      · exact ⟨(hL.1 W hW).1,(hL.1 W hW).2.trans sdiff_subset⟩
    · intro W hW U hU hn
      rcases mem_insert.mp hW with he | hW
      · subst W
        exact hsep U ((mem_insert.mp hU).resolve_left (Ne.symm hn))
      · rcases mem_insert.mp hU with he | hU
        · subst U
          rw [inter_comm]
          exact hsep W hW
        · exact hL.2.1 _ hW _ hU hn
    · intro t ht
      by_cases h : t ∈ tri Y
      · obtain ⟨W,hW,htW⟩ := hL.2.2 _ h
        exact ⟨W,mem_insert_of_mem hW,htW⟩
      · exact ⟨K,mem_insert_self _ _,contain ht h⟩

private theorem no_bad_clique {D : Finset (Finset V)}
    (hD : ∀ e ∈ D, e.card = 2) (hn : ¬ Good D)
    (hm : ∀ Y ⊆ D, Y ≠ D → Good Y) {r : ℕ} (hr : r = 4 ∨ r = 5) :
    ¬ Bad D r := by
  classical
  rintro ⟨K,hKr,hKD,hadj⟩
  have hk : K.card = 4 ∨ K.card = 5 := hKr ▸ hr
  have hpeels : Peels D K := by
    intro P hp hc _
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨e,he,hec⟩ := exists_subset_card_eq (s := t) (n := 2)
      (by rw [(mem_tri.mp (hp.1 ht)).1]; omega)
    have het := mem_powersetCard.mpr ⟨he,hec⟩
    exact hm _ sdiff_subset (strict_subset_difference
      ⟨e,mem_biUnion.mpr ⟨t,ht,het⟩,(mem_tri.mp (hp.1 ht)).2 het⟩)
  have res := TuzaUnexposedCliquePeeling D K hD hk hKD hadj hpeels
  rcases res with hs | ⟨_,hdet⟩
  · exact hn (Or.inl hs)
  obtain ⟨e,he,hec⟩ := exists_subset_card_eq (s := K) (n := 2) (by omega)
  have heK := mem_powersetCard.mpr ⟨he,hec⟩
  exact hn (detached_lift hk hKD hdet
    (hm _ sdiff_subset (strict_subset_difference ⟨e,heK,hKD heK⟩)))

private theorem two_edge_resilience {D P B : Finset (Finset V)}
    (hD : ∀ e ∈ D, e.card = 2) (hn : ¬ Good D)
    (hm : ∀ Y ⊆ D, Y ≠ D → Good Y)
    (hPages : ∀ e ∈ D, 2 ≤ ((tri D).filter (fun t => e ⊆ t)).card)
    (hopt : Optimal D P B) (hb : ¬ Bad D 4)
    {e f : Finset V} (he : e ∈ D) (hf : f ∈ D) (hef : e ≠ f) :
    ∃ R, pack (D \ {e,f}) R ∧ R.card = P.card := by
  classical
  have hgood := hm (D \ {e,f}) sdiff_subset
    (strict_subset_difference ⟨e,by simp,he⟩)
  rcases TuzaOppositeEdgeResilience D e f hD hPages he hf hef hgood with
    hs | hr | ⟨hd,hKD,x,hxf,hx⟩
  · exact (hn (Or.inl hs)).elim
  · obtain ⟨R,hR,hc⟩ := hr P hopt.1
    exact ⟨R,hR,le_antisymm
      (hopt.2.2.1 _ ⟨hR.1.trans (tri_mono sdiff_subset),hR.2⟩) hc⟩
  · exfalso
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hD e he)
    have hcard : (({a,b} : Finset V) ∪ f).card = 4 := by
      rw [card_union_of_disjoint hd,card_pair hab,hD f hf]
    exact hb ⟨_,hcard,hKD,{x,a},{x,b},fun hh => by
        have hax : a ≠ x := fun hh => disjoint_left.mp hd (by simp [hh]) hxf
        have ha : a ∈ ({x,b} : Finset V) := hh ▸ (by simp)
        simp [hax,hab] at ha,
      ⟨x,by simp⟩,hx a (by simp),hx b (by simp)⟩

end Conjectures.Erdos
namespace TuzaUnsupportedPair

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private def vertexSupport (D : Finset (Finset V)) := D.biUnion (fun e => e)

private def vertexLink (D : Finset (Finset V)) (v : V) :=
  D.filter (fun e => v ∉ e ∧ ∀ x ∈ e, ({v,x} : Finset V) ∈ D)

private def Certificate (L M : Finset (Finset V)) (C : Finset V) :=
  M.Nonempty ∧ M ⊆ L ∧ C ⊆ vertexSupport L ∧ C.card ≤ M.card ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
    (∀ e ∈ L \ M, (e ∩ vertexSupport M).Nonempty → (e ∩ C).Nonempty)

-- Exclude a matching certificate using the proper residual subgraph.
private theorem no_link_certificate {E M : Finset (Finset V)} {v : V} {C : Finset V}
    (hE : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ e ∈ E, 2 ≤ ((Tr E).filter (fun t => e ⊆ t)).card)
    (hn : ¬ Conjectures.Erdos.Good E)
    (hmin : ∀ Y ⊆ E, Y ≠ E → Conjectures.Erdos.Good Y)
    (hb4 : ¬ Conjectures.Erdos.Bad E 4) (hb5 : ¬ Conjectures.Erdos.Bad E 5)
    (hcert : Certificate (vertexLink E v) M C) : False := by
  classical
  obtain ⟨hm,hML,hCs,hCM,hMd,hCert⟩ := hcert
  let Y := E.filter (fun e => e ∉ M ∧ ¬(v ∈ e ∧ (e ∩ vertexSupport M).Nonempty))
  let S := vertexSupport M
  let spoke (a : V) : Finset V := {v,a}
  have yE : Y ⊆ E := fun _ h => (mem_filter.mp h).1
  have linkData {e : Finset V} (he : e ∈ vertexLink E v) :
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
  have neighborV {t : Finset V} (ht : t ∈ Tr E) (hv : v ∈ t) :
      t.erase v ∈ vertexLink E v := by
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
  have hnY : Y ≠ E := by
    obtain ⟨e,he⟩ := hm
    intro h
    exact (mem_filter.mp (h.symm ▸ mE he)).2.1 he
  rcases hmin Y yE hnY with ⟨P,B,hp,hb,hc⟩ | hblocks
  · obtain ⟨hPM,hPMc⟩ := base M (Subset.refl _)
    have hp' : Pack Y P := hp
    obtain ⟨hpack,hcard⟩ := combine yE hp' hPM (by
      intro t ht u hu
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      exact rimCross (hp'.1 ht) he)
    have hcov := coverAll hb
    have h₁ := card_union_le B U
    have h₂ := card_union_le (B ∪ U) M
    apply hn
    left
    exact ⟨_,_,hpack,hcov,by omega⟩
  · rcases Conjectures.Erdos.TuzaAnchoredSupportDichotomy E M v C hE hdeg
      ⟨hm,hML,hCs,hCM,hMd,hCert⟩ hblocks with hs | hbad | ⟨_,ha⟩
    · exact hn (Or.inl hs)
    · exact hb4 hbad
    · have hC : C.Nonempty := card_pos.mp (by have := card_pos.mpr hm; omega)
      obtain ⟨x,hx⟩ := hC
      obtain ⟨i,hi⟩ := ha x hx
      rcases Conjectures.Erdos.TuzaUnsupportedPairExchange E M v C hE hdeg
        ⟨hm,hML,hCs,hCM,hMd,hCert⟩ hblocks ⟨x,hx,i,hi⟩ with hs | hbad | hbad
      · exact hn (Or.inl hs)
      · exact hb4 hbad
      · exact hb5 hbad

end TuzaUnsupportedPair
namespace Conjectures.Erdos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

-- Use the link certificate obstruction to bound the degree.
private theorem minimum_degree {D : Finset (Finset V)}
    (hD : ∀ e ∈ D, e.card = 2)
    (hPages : ∀ e ∈ D, 2 ≤ ((tri D).filter (fun t => e ⊆ t)).card)
    (hNo : ∀ v, ¬ ∃ M C, TuzaUnsupportedPair.Certificate (TuzaUnsupportedPair.vertexLink D v) M C)
    (v : V) (hv : v ∈ TuzaUnsupportedPair.vertexSupport D) :
    4 ≤ (D.filter (fun e => v ∈ e)).card := by
  classical
  obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
  obtain ⟨a,hva,rfl⟩ := edge_at (hD e he) hve
  have n := hPages _ he
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 <
      ((tri D).filter (fun t => ({v,a} : Finset V) ⊆ t)).card by omega)
  obtain ⟨b,_,hbv,hba,rfl⟩ := triangle_on (mem_tri.mp (mem_filter.mp ht).1).1
    hva (mem_filter.mp ht).2
  obtain ⟨c,hcv,hca,hcb,hc⟩ := different_triangle_on_edge (c := b) hva n
  let N : Finset V := {a,b,c}
  let spoke (x : V) : Finset V := {v,x}
  let G := D.filter (fun e => v ∈ e)
  have vN : v ∉ N := by simp [N,hva,hbv.symm,hcv.symm]
  have Nc : N.card = 3 := by simp [N,card_insert_of_notMem,hba.symm,hca.symm,hcb.symm]
  have hvs {x : V} (hx : x ∈ N) : spoke x ∈ D := by
    simp only [N,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact he
    · exact pair_mem (mem_tri.mp (mem_filter.mp ht).1).2 hbv.symm (by simp) (by simp)
    · exact pair_mem (mem_tri.mp hc).2 hcv.symm (by simp) (by simp)
  by_contra! h
  change G.card < 4 at h
  have hsub : N.image spoke ⊆ G := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact mem_filter.mpr ⟨hvs hx,by simp [spoke]⟩
  have hcard : (N.image spoke).card = 3 := by
    rw [card_image_of_injOn, Nc]
    intro x hx y hy heq
    have hh : x ∈ spoke y := heq ▸ (by simp [spoke])
    exact mem_singleton.mp ((mem_insert.mp hh).resolve_left (fun h => vN (h ▸ hx)))
  have heq := eq_of_subset_of_card_le hsub (by omega : G.card ≤ (N.image spoke).card)
  have allN {x : V} (hx : x ≠ v) (hsp : spoke x ∈ D) : x ∈ N := by
    have hh : spoke x ∈ G := mem_filter.mpr ⟨hsp,by simp [spoke]⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp (heq.symm ▸ hh)
    have hxy : x ∈ spoke y := he.symm ▸ (by simp [spoke])
    have hh := (mem_insert.mp hxy).resolve_left hx
    exact (mem_singleton.mp hh).symm ▸ hy
  have linkab : ({a,b} : Finset V) ∈ TuzaUnsupportedPair.vertexLink D v := by
    refine mem_filter.mpr ⟨pair_mem (mem_tri.mp (mem_filter.mp ht).1).2 hba.symm
      (by simp) (by simp),by simp [hva,hbv.symm],?_⟩
    intro x hx
    exact hvs ((show ({a,b} : Finset V) ⊆ N from by simp [N,insert_subset_iff]) hx)
  have linkac : ({a,c} : Finset V) ∈ TuzaUnsupportedPair.vertexLink D v := by
    refine mem_filter.mpr ⟨pair_mem (mem_tri.mp hc).2 hca.symm
      (by simp) (by simp),by simp [hva,hcv.symm],?_⟩
    intro x hx
    exact hvs ((show ({a,c} : Finset V) ⊆ N from by simp [N,insert_subset_iff]) hx)
  apply hNo v
  refine ⟨{{a,b}},{c},by simp,singleton_subset_iff.mpr linkab,?_ ,by simp,?_ ,?_⟩
  · exact singleton_subset_iff.mpr (mem_biUnion.mpr ⟨{a,c},linkac,by simp⟩)
  · intro e he f hf hn
    exact (hn ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim
  · intro e he _
    have hlink := mem_filter.mp (mem_sdiff.mp he).1
    refine ⟨c,mem_inter.mpr ⟨?_,by simp⟩⟩
    by_contra hnc
    have hsub : e ⊆ ({a,b} : Finset V) := by
      intro x hx
      have hxv : x ≠ v := fun h => hlink.2.1 (h ▸ hx)
      have hxN := allN hxv (hlink.2.2 x hx)
      simp only [N,mem_insert,mem_singleton] at hxN ⊢
      exact hxN.elim Or.inl fun hh => Or.inr (hh.resolve_right (fun h => hnc (h ▸ hx)))
    have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hba.symm,hD e hlink.1])
    exact (mem_sdiff.mp he).2 (by simp [heq])

private theorem good_empty : Good (∅ : Finset (Finset V)) := by
  right
  refine ⟨∅,by simp,by simp,?_⟩
  intro t ht
  obtain ⟨e,he,hc⟩ := exists_subset_card_eq (s := t) (n := 2)
    (by rw [(mem_tri.mp ht).1]; omega)
  exact (notMem_empty e ((mem_tri.mp ht).2 (mem_powersetCard.mpr ⟨he,hc⟩))).elim

end Conjectures.Erdos
theorem Conjectures.Erdos.TuzaCriticalEdgeSubgraph : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)),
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
    (∀ e ∈ E, e.card = 2) →
    good E ∨
    ∃ D P B : Finset (Finset V), D ⊆ E ∧ D.Nonempty ∧ ¬ bp D ∧
      opt D P B ∧ B.card = 2 * P.card ∧
      (∀ Y : Finset (Finset V), Y ⊆ D → Y ≠ D → good Y) ∧
      (∀ e ∈ D, 2 ≤ ((tri D).filter (fun t => e ⊆ t)).card) ∧
      (∀ v ∈ supp D, 4 ≤ (D.filter (fun e => v ∈ e)).card) ∧
      (∀ t ∈ tri D, ∃ R A : Finset (Finset V), opt (D \ t.powersetCard 2) R A ∧
        R.card + 1 = P.card ∧ A.card + 3 = B.card) ∧
      ¬ bad D 4 ∧ ¬ bad D 5 ∧
      (∀ e ∈ D, ∀ f ∈ D, e ≠ f →
        ∃ R : Finset (Finset V), pack (D \ {e, f}) R ∧ R.card = P.card) ∧
      (∀ v ∈ supp D, ¬ ∃ (M : Finset (Finset V)) (C : Finset V), cert (link D v) M C)) := by
  classical
  intro V _ _ E
  dsimp only
  intro hE
  by_cases hG : Conjectures.Erdos.Good E
  · exact Or.inl hG
  obtain ⟨D,hDE,hD,hmin⟩ := Conjectures.Erdos.minimum_failure E hG
  have hd₂ : ∀ e ∈ D, e.card = 2 := fun e he => hE e (hDE he)
  have hDne : D.Nonempty := by
    by_cases h : D = ∅
    · exact (hD (h.symm ▸ Conjectures.Erdos.good_empty)).elim
    · exact Finset.nonempty_iff_ne_empty.mpr h
  have hnb : ¬ ∃ L, Conjectures.Erdos.blocks D L := fun h => hD (Or.inr h)
  have hns : ¬ Conjectures.Erdos.slack D := fun h => hD (Or.inl h)
  have hPages := Conjectures.Erdos.minimal_has_pages hd₂ hD hmin
  have hb₄ := Conjectures.Erdos.no_bad_clique hd₂ hD hmin (Or.inl rfl : 4 = 4 ∨ 4 = 5)
  have hb₅ := Conjectures.Erdos.no_bad_clique hd₂ hD hmin (Or.inr rfl : 5 = 4 ∨ 5 = 5)
  have hNo : ∀ v, ¬ ∃ M C,
      TuzaUnsupportedPair.Certificate (TuzaUnsupportedPair.vertexLink D v) M C := by
    rintro v ⟨M,C,h⟩
    exact TuzaUnsupportedPair.no_link_certificate hd₂ hPages hD hmin hb₄ hb₅ h
  obtain ⟨P,B,hopt⟩ := Conjectures.Erdos.optimal_exists D
  have hrem : ∀ t ∈ Conjectures.Erdos.tri D, ∃ R A,
      Conjectures.Erdos.Optimal (D \ t.powersetCard 2) R A ∧
      R.card + 1 = P.card ∧ A.card + 3 = B.card ∧ B.card = 2 * P.card := by
    intro t ht
    exact Conjectures.Erdos.triangle_removal hopt hns ht
      (Conjectures.Erdos.triangle_residual_slack hd₂ hD hmin ht)
  obtain ⟨e,he⟩ := show ∃ e, e ∈ D from hDne
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show
      0 < ((Conjectures.Erdos.tri D).filter (fun u => e ⊆ u)).card by
      have := hPages e he
      omega)
  obtain ⟨_,_,_,_,_,hEq⟩ := hrem t (Finset.mem_filter.mp ht).1
  right
  refine ⟨D,P,B,hDE,hDne,hnb,hopt,hEq,hmin,hPages,
    Conjectures.Erdos.minimum_degree hd₂ hPages hNo,?_,hb₄,hb₅,?_,fun v _ => hNo v⟩
  · intro u hu
    obtain ⟨R,A,hRA,hRc,hAc,_⟩ := hrem u hu
    exact ⟨R,A,hRA,hRc,hAc⟩
  · intro f hf g hg hfg
    exact Conjectures.Erdos.two_edge_resilience hd₂ hD hmin hPages hopt hb₄ hf hg hfg
