import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace TuzaOppositeEdgeResilienceAux

lemma pack_K4 {V : Type} [DecidableEq V] {K : Finset V} (hK : K.card = 4) :
    ∃ t : Finset V, t ⊆ K ∧ t.card = 3 := by
  exact Finset.exists_subset_card_eq (by omega)

lemma pack_K5 {V : Type} [DecidableEq V] {K : Finset V} (hK : K.card = 5) :
    ∃ t₁ t₂ : Finset V, t₁ ⊆ K ∧ t₂ ⊆ K ∧ t₁.card = 3 ∧ t₂.card = 3 ∧
      t₁ ≠ t₂ ∧ (t₁ ∩ t₂).card ≤ 1 := by
  obtain ⟨a, haK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have h1 : (K.erase a).card = 4 := by rw [Finset.card_erase_of_mem haK, hK]
  obtain ⟨S, hSK, hS2⟩ := Finset.exists_subset_card_eq (show 2 ≤ (K.erase a).card by omega)
  let T := (K.erase a) \ S
  have hT2 : T.card = 2 := by rw [Finset.card_sdiff_of_subset hSK, h1, hS2]
  have haS : a ∉ S := fun h => (Finset.mem_erase.mp (hSK h)).1 rfl
  have haT : a ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  refine ⟨insert a S, insert a T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact haK
    · exact Finset.erase_subset a K (hSK hxS)
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact haK
    · exact Finset.erase_subset a K (Finset.mem_sdiff.mp hxT).1
  · rw [Finset.card_insert_of_notMem haS, hS2]
  · rw [Finset.card_insert_of_notMem haT, hT2]
  · intro heq
    obtain ⟨b, hbS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hb_in : b ∈ insert a T := heq ▸ Finset.mem_insert_of_mem hbS
    rcases Finset.mem_insert.mp hb_in with rfl | hbT
    · exact haS hbS
    · exact (Finset.mem_sdiff.mp hbT).2 hbS
  · have hsub : insert a S ∩ insert a T ⊆ {a} := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert] at hx
      rcases hx with ⟨rfl | hxS, h2⟩
      · exact Finset.mem_singleton_self _
      · rcases h2 with rfl | hxT
        · exact Finset.mem_singleton_self _
        · exact absurd hxS (Finset.mem_sdiff.mp hxT).2
    exact (Finset.card_le_card hsub).trans (by simp)

lemma cover_K4_with_edge {V : Type} [DecidableEq V] {K g : Finset V}
    (hK : K.card = 4) (hg : g ∈ K.powersetCard 2) :
    ∃ B : Finset (Finset V), B ⊆ K.powersetCard 2 ∧ B.card ≤ 2 ∧ g ∈ B ∧
      ∀ t : Finset V, t ⊆ K → t.card = 3 → ∃ e ∈ B, e ⊆ t := by
  have ⟨hgK, hg2⟩ := Finset.mem_powersetCard.mp hg
  let g' := K \ g
  have hg'2 : g'.card = 2 := by rw [Finset.card_sdiff_of_subset hgK, hK, hg2]
  have hg'_mem : g' ∈ K.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hg'2⟩
  refine ⟨{g, g'}, ?_, Finset.card_le_two, Finset.mem_insert_self g {g'}, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  · intro t htK ht3
    by_cases hgt : g ⊆ t
    · exact ⟨g, Finset.mem_insert_self _ _, hgt⟩
    · refine ⟨g', Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      rw [Finset.not_subset] at hgt
      rcases hgt with ⟨u, hug, hut⟩
      have huK : u ∈ K := hgK hug
      have hsub : t ⊆ K.erase u := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hut (h ▸ hx), htK hx⟩
      have heq : t = K.erase u :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem huK, hK, ht3])
      intro x hxg'
      rw [heq]
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hxg').2 (h ▸ hug),
        (Finset.mem_sdiff.mp hxg').1⟩

lemma cover_K5_with_edge {V : Type} [DecidableEq V] {K g : Finset V}
    (hK : K.card = 5) (hg : g ∈ K.powersetCard 2) :
    ∃ B : Finset (Finset V), B ⊆ K.powersetCard 2 ∧ B.card ≤ 4 ∧ g ∈ B ∧
      ∀ t : Finset V, t ⊆ K → t.card = 3 → ∃ e ∈ B, e ⊆ t := by
  have ⟨hgK, hg2⟩ := Finset.mem_powersetCard.mp hg
  let R := K \ g
  have hR3 : R.card = 3 := by rw [Finset.card_sdiff_of_subset hgK, hK, hg2]
  let B := insert g (R.powersetCard 2)
  have hR_card : (R.powersetCard 2).card = 3 := by simp [hR3]
  refine ⟨B, ?_, ?_, Finset.mem_insert_self g _, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heR
    · exact hg
    · have ⟨he1, he2⟩ := Finset.mem_powersetCard.mp heR
      exact Finset.mem_powersetCard.mpr ⟨he1.trans Finset.sdiff_subset, he2⟩
  · exact (Finset.card_insert_le g _).trans (by omega)
  · intro t htK ht3
    by_cases hgt : g ⊆ t
    · exact ⟨g, Finset.mem_insert_self _ _, hgt⟩
    · have hlt : (t ∩ g).card ≤ 1 := by
        by_contra hge
        have heq : t ∩ g = g :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hgt (heq ▸ Finset.inter_subset_left)
      have hsplit : (t ∩ g).card + (t ∩ R).card = t.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff]
          constructor
          · rintro (⟨hxt, _⟩ | ⟨hxt, _⟩) <;> exact hxt
          · intro hxt
            by_cases hxg : x ∈ g
            · exact Or.inl ⟨hxt, hxg⟩
            · exact Or.inr ⟨hxt, htK hxt, hxg⟩
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
      have h2 : 2 ≤ (t ∩ R).card := by omega
      obtain ⟨e, he_sub, he2⟩ := Finset.exists_subset_card_eq h2
      refine ⟨e, Finset.mem_insert_of_mem (Finset.mem_powersetCard.mpr
        ⟨he_sub.trans Finset.inter_subset_right, he2⟩), he_sub.trans Finset.inter_subset_left⟩

end TuzaOppositeEdgeResilienceAux

theorem Conjectures.Erdos.TuzaOppositeEdgeResilience : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (e f : Finset V),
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
    let good := fun D : Finset (Finset V) => slack D ∨ bp D
    let internalEdge := fun (D : Finset (Finset V)) (K e : Finset V) =>
      e ∈ K.powersetCard 2 ∧ (∀ t ∈ tri D, e ⊆ t → t ⊆ K)
    let Y := E \ {e, f}
    (∀ a ∈ E, a.card = 2) →
    (∀ a ∈ E, 2 ≤ ((tri E).filter (fun t => a ⊆ t)).card) →
    e ∈ E → f ∈ E → e ≠ f → good Y →
    slack E ∨
    (∀ P : Finset (Finset V), pack E P → ∃ R, pack Y R ∧ P.card ≤ R.card) ∨
    (Disjoint e f ∧ (e ∪ f).powersetCard 2 ⊆ E ∧
      ∃ x ∈ f, ∀ a ∈ e, internalEdge E (e ∪ f) {x, a})) := by
  classical
  intro V _ _ E e f
  dsimp only
  intro hE2 hEdeg heE hfE hef hgoodY
  set tri : Finset (Finset V) → Finset (Finset V) :=
    fun D => ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
  let pack : Finset (Finset V) → Finset (Finset V) → Prop :=
    fun D P => P ⊆ tri D ∧ (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)
  let cover : Finset (Finset V) → Finset (Finset V) → Prop :=
    fun D B => B ⊆ D ∧ (∀ t ∈ tri D, ∃ g ∈ B, g ⊆ t)
  let slack : Finset (Finset V) → Prop :=
    fun D => ∃ P B : Finset (Finset V), pack D P ∧ cover D B ∧ B.card + 1 ≤ 2 * P.card
  set Y : Finset (Finset V) := E \ {e, f}
  have hYE : Y ⊆ E := Finset.sdiff_subset
  have he_notY : e ∉ Y := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self e {f})
  have hf_notY : f ∉ Y := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self f))
  have htri_split : ∀ t ∈ tri E, t ∈ tri Y ∨ e ⊆ t ∨ f ⊆ t := by
    intro t ht
    by_cases hsub : t.powersetCard 2 ⊆ Y
    · exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hsub⟩)
    · right
      rw [Finset.not_subset] at hsub
      rcases hsub with ⟨g, hg_t, hg_notY⟩
      have hgE : g ∈ E := (Finset.mem_filter.mp ht).2 hg_t
      have hg_ef : g ∈ ({e, f} : Finset (Finset V)) := by
        by_contra hnef
        exact hg_notY (Finset.mem_sdiff.mpr ⟨hgE, hnef⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg_ef
      rcases hg_ef with rfl | rfl
      · exact Or.inl (Finset.mem_powersetCard.mp hg_t).1
      · exact Or.inr (Finset.mem_powersetCard.mp hg_t).1
  by_cases hslackE : slack E
  · exact Or.inl hslackE
  right
  by_cases hnu : ∀ P : Finset (Finset V), pack E P → ∃ R, pack Y R ∧ P.card ≤ R.card
  · exact Or.inl hnu
  right
  push Not at hnu
  obtain ⟨Pmax, hPmax, hPmax_gt⟩ := hnu
  -- Rule out slack Y
  rcases hgoodY with hslackY | ⟨L, hL_cliques, hL_disj, hL_cov⟩
  · exfalso
    rcases hslackY with ⟨P₀, B₀, hP₀, ⟨hB₀_sub, hB₀_cov⟩, hB₀_card⟩
    have hlt : P₀.card < Pmax.card := hPmax_gt P₀ hP₀
    have hcovE : cover E (B₀ ∪ {e, f}) := by
      refine ⟨?_, ?_⟩
      · refine Finset.union_subset (hB₀_sub.trans hYE) ?_
        intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl <;> assumption
      · intro t ht
        rcases htri_split t ht with htY | het | hft
        · obtain ⟨g, hgB, hgt⟩ := hB₀_cov t htY
          exact ⟨g, Finset.mem_union_left _ hgB, hgt⟩
        · exact ⟨e, Finset.mem_union_right _ (Finset.mem_insert_self e {f}), het⟩
        · exact ⟨f, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self f)), hft⟩
    have hcard_le : (B₀ ∪ {e, f}).card + 1 ≤ 2 * Pmax.card := by
      have h1 : (B₀ ∪ {e, f}).card ≤ B₀.card + ({e, f} : Finset (Finset V)).card :=
        Finset.card_union_le _ _
      have h2 : ({e, f} : Finset (Finset V)).card ≤ 2 := Finset.card_le_two
      omega
    exact hslackE ⟨Pmax, B₀ ∪ {e, f}, hPmax, hcovE, hcard_le⟩
  -- Now we have blocks Y L!
  -- Step 1: Construct packing R_L in Y of size ∑ K ∈ L, (if K.card = 4 then 1 else 2)
  have hRL_ex : ∃ R : Finset (Finset V), pack Y R ∧
      R.card = ∑ K ∈ L, if K.card = 4 then 1 else 2 := by
    have hpiece : ∀ K : Finset V, K ∈ L → ∃ P_K : Finset (Finset V),
        P_K ⊆ tri Y ∧ (∀ t ∈ P_K, t ⊆ K) ∧
        (∀ t ∈ P_K, ∀ u ∈ P_K, t ≠ u → (t ∩ u).card ≤ 1) ∧
        P_K.card = if K.card = 4 then 1 else 2 := by
      intro K hKL
      rcases (hL_cliques K hKL).1 with hK4 | hK5
      · obtain ⟨t, htK, ht3⟩ := TuzaOppositeEdgeResilienceAux.pack_K4 hK4
        refine ⟨{t}, ?_, ?_, ?_, by simp [hK4]⟩
        · intro u hu
          rw [Finset.mem_singleton.mp hu]
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
            (Finset.powersetCard_mono htK).trans (hL_cliques K hKL).2⟩
        · intro u hu; rw [Finset.mem_singleton.mp hu]; exact htK
        · intro u hu v hv huv
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv
          exact absurd rfl huv
      · obtain ⟨t₁, t₂, ht₁K, ht₂K, ht₁3, ht₂3, hne, hinter⟩ :=
          TuzaOppositeEdgeResilienceAux.pack_K5 hK5
        refine ⟨{t₁, t₂}, ?_, ?_, ?_, by rw [Finset.card_pair hne]; simp [hK5]⟩
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht₁3⟩,
              (Finset.powersetCard_mono ht₁K).trans (hL_cliques K hKL).2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht₂3⟩,
              (Finset.powersetCard_mono ht₂K).trans (hL_cliques K hKL).2⟩
        · intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        · intro u hu v hv huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact hinter
          · rw [Finset.inter_comm]; exact hinter
          · exact absurd rfl huv
    let P_of : Finset V → Finset (Finset V) := fun K =>
      if hK : K ∈ L then (hpiece K hK).choose else ∅
    have hP_spec : ∀ K (hK : K ∈ L),
        P_of K ⊆ tri Y ∧ (∀ t ∈ P_of K, t ⊆ K) ∧
        (∀ t ∈ P_of K, ∀ u ∈ P_of K, t ≠ u → (t ∩ u).card ≤ 1) ∧
        (P_of K).card = if K.card = 4 then 1 else 2 := by
      intro K hK
      simp only [P_of, dite_eq_left hK]
      exact (hpiece K hK).choose_spec
    have hdisj : Set.PairwiseDisjoint (L : Set (Finset V)) P_of := by
      intro K₁ hK₁ K₂ hK₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      have ht3 : t.card = 3 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ((hP_spec K₁ hK₁).1 ht₁)).1).2
      have hsub : t ⊆ K₁ ∩ K₂ :=
        Finset.subset_inter ((hP_spec K₁ hK₁).2.1 t ht₁) ((hP_spec K₂ hK₂).2.1 t ht₂)
      have := (Finset.card_le_card hsub).trans (hL_disj K₁ hK₁ K₂ hK₂ hne)
      omega
    refine ⟨L.biUnion P_of, ⟨?_, ?_⟩, ?_⟩
    · intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨K, hKL, htK⟩
      exact (hP_spec K hKL).1 htK
    · intro t ht u hu htu
      rcases Finset.mem_biUnion.mp ht with ⟨K₁, hK₁, ht₁⟩
      rcases Finset.mem_biUnion.mp hu with ⟨K₂, hK₂, hu₂⟩
      by_cases hKeq : K₁ = K₂
      · subst hKeq; exact (hP_spec K₁ hK₁).2.2.1 t ht₁ u hu₂ htu
      · have hsub : t ∩ u ⊆ K₁ ∩ K₂ :=
          Finset.inter_subset_inter ((hP_spec K₁ hK₁).2.1 t ht₁) ((hP_spec K₂ hK₂).2.1 u hu₂)
        exact (Finset.card_le_card hsub).trans (hL_disj K₁ hK₁ K₂ hK₂ hKeq)
    · rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl (fun K hK => (hP_spec K hK).2.2.2)
  obtain ⟨R_L, hRL_pack, hRL_card⟩ := hRL_ex
  have hRL_lt : R_L.card < Pmax.card := hPmax_gt R_L hRL_pack
  -- Write e = {a, b}
  obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp (hE2 e heE)
  -- Define X = {x : V | x ∉ e ∧ {a, b, x} ∈ tri E ∧ ¬ (f ⊆ {a, b, x})}
  let X : Finset V := Finset.univ.filter (fun x =>
    x ∉ e ∧ ({a, b, x} : Finset V) ∈ tri E ∧ ¬ (f ⊆ {a, b, x}))
  -- Key property: each block K ∈ L contains at most one side edge among all x ∈ X!
  have hside_Y : ∀ x ∈ X, ({a, x} : Finset V) ∈ Y ∧ ({b, x} : Finset V) ∈ Y := by
    intro x hx
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hxa : x ≠ a := fun h => hx.1 (by rw [he_eq]; simp [h])
    have hxb : x ≠ b := fun h => hx.1 (by rw [he_eq]; simp [h])
    have hax_t : ({a, x} : Finset V) ∈ ({a, b, x} : Finset V).powersetCard 2 := by
      simp only [Finset.mem_powersetCard, Finset.card_pair hxa.symm, and_true]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> simp
    have hbx_t : ({b, x} : Finset V) ∈ ({a, b, x} : Finset V).powersetCard 2 := by
      simp only [Finset.mem_powersetCard, Finset.card_pair hxb.symm, and_true]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> simp
    have haxE : ({a, x} : Finset V) ∈ E := (Finset.mem_filter.mp hx.2.1).2 hax_t
    have hbxE : ({b, x} : Finset V) ∈ E := (Finset.mem_filter.mp hx.2.1).2 hbx_t
    have hax_ne_e : ({a, x} : Finset V) ≠ e := fun h => hx.1 (h ▸ by simp)
    have hbx_ne_e : ({b, x} : Finset V) ≠ e := fun h => hx.1 (h ▸ by simp)
    have hax_ne_f : ({a, x} : Finset V) ≠ f := fun h => hx.2.2 (h ▸ (Finset.mem_powersetCard.mp hax_t).1)
    have hbx_ne_f : ({b, x} : Finset V) ≠ f := fun h => hx.2.2 (h ▸ (Finset.mem_powersetCard.mp hbx_t).1)
    exact ⟨Finset.mem_sdiff.mpr ⟨haxE, by simp [hax_ne_e, hax_ne_f]⟩,
      Finset.mem_sdiff.mpr ⟨hbxE, by simp [hbx_ne_e, hbx_ne_f]⟩⟩
  have hK_not_ab : ∀ K ∈ L, ¬ (a ∈ K ∧ b ∈ K) := by
    intro K hKL ⟨haK, hbK⟩
    have heK : e ∈ K.powersetCard 2 := by
      rw [he_eq]
      simp only [Finset.mem_powersetCard, Finset.card_pair hab, and_true]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact he_notY ((hL_cliques K hKL).2 heK)
  have hK_unique_x : ∀ K ∈ L, ∀ x ∈ X, ∀ y ∈ X,
      (({a, x} : Finset V) ⊆ K ∨ ({b, x} : Finset V) ⊆ K) →
      (({a, y} : Finset V) ⊆ K ∨ ({b, y} : Finset V) ⊆ K) → x = y := by
    intro K hKL x hx y hy hKx hKy
    by_contra hxy
    have hax_not_ab := hK_not_ab K hKL
    have hxa : x ≠ a := fun h => (Finset.mem_filter.mp hx).2.1 (by rw [he_eq]; simp [h])
    have hxb : x ≠ b := fun h => (Finset.mem_filter.mp hx).2.1 (by rw [he_eq]; simp [h])
    have hya : y ≠ a := fun h => (Finset.mem_filter.mp hy).2.1 (by rw [he_eq]; simp [h])
    have hyb : y ≠ b := fun h => (Finset.mem_filter.mp hy).2.1 (by rw [he_eq]; simp [h])
    have hside_x := hside_Y x hx
    have hside_y := hside_Y y hy
    have hcase_ab : (a ∈ K ∧ x ∈ K ∧ y ∈ K) ∨ (b ∈ K ∧ x ∈ K ∧ y ∈ K) := by
      rcases hKx with haxK | hbxK <;> rcases hKy with hayK | hbyK
      · exact Or.inl ⟨haxK (by simp), haxK (by simp), hayK (by simp)⟩
      · exact absurd ⟨haxK (by simp), hbyK (by simp)⟩ hax_not_ab
      · exact absurd ⟨hayK (by simp), hbxK (by simp)⟩ hax_not_ab
      · exact Or.inr ⟨hbxK (by simp), hbxK (by simp), hbyK (by simp)⟩
    rcases hcase_ab with ⟨haK, hxK, hyK⟩ | ⟨hbK, hxK, hyK⟩
    · -- {b, x, y} ∈ tri Y!
      have hxyY : ({x, y} : Finset V) ∈ Y := (hL_cliques K hKL).2 (by
        simp only [Finset.mem_powersetCard, Finset.card_pair hxy, and_true]
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      have hbxy_tri : ({b, x, y} : Finset V) ∈ tri Y := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hxb.symm, hyb.symm]), Finset.card_pair hxy]
        · intro g hg
          have ⟨hg_sub, hg2⟩ := Finset.mem_powersetCard.mp hg
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hg2
          have hu := hg_sub (Finset.mem_insert_self u {v})
          have hv := hg_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact hside_x.2
          · exact hside_y.2
          · rw [Finset.pair_comm]; exact hside_x.2
          · exact absurd rfl huv
          · exact hxyY
          · rw [Finset.pair_comm]; exact hside_y.2
          · rw [Finset.pair_comm]; exact hxyY
          · exact absurd rfl huv
      obtain ⟨W, hWL, hWsub⟩ := hL_cov {b, x, y} hbxy_tri
      have hKW : K = W := by
        by_contra hne
        have hsub : ({x, y} : Finset V) ⊆ K ∩ W := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hxK, hWsub (by simp)⟩
          · exact Finset.mem_inter.mpr ⟨hyK, hWsub (by simp)⟩
        have := (Finset.card_le_card hsub).trans (hL_disj K hKL W hWL hne)
        rw [Finset.card_pair hxy] at this; omega
      subst hKW
      exact hax_not_ab ⟨haK, hWsub (by simp)⟩
    · -- Symmetric: {a, x, y} ∈ tri Y!
      have hxyY : ({x, y} : Finset V) ∈ Y := (hL_cliques K hKL).2 (by
        simp only [Finset.mem_powersetCard, Finset.card_pair hxy, and_true]
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      have haxy_tri : ({a, x, y} : Finset V) ∈ tri Y := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hxa.symm, hya.symm]), Finset.card_pair hxy]
        · intro g hg
          have ⟨hg_sub, hg2⟩ := Finset.mem_powersetCard.mp hg
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hg2
          have hu := hg_sub (Finset.mem_insert_self u {v})
          have hv := hg_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact hside_x.1
          · exact hside_y.1
          · rw [Finset.pair_comm]; exact hside_x.1
          · exact absurd rfl huv
          · exact hxyY
          · rw [Finset.pair_comm]; exact hside_y.1
          · rw [Finset.pair_comm]; exact hxyY
          · exact absurd rfl huv
      obtain ⟨W, hWL, hWsub⟩ := hL_cov {a, x, y} haxy_tri
      have hKW : K = W := by
        by_contra hne
        have hsub : ({x, y} : Finset V) ⊆ K ∩ W := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hxK, hWsub (by simp)⟩
          · exact Finset.mem_inter.mpr ⟨hyK, hWsub (by simp)⟩
        have := (Finset.card_le_card hsub).trans (hL_disj K hKL W hWL hne)
        rw [Finset.card_pair hxy] at this; omega
      subst hKW
      exact hax_not_ab ⟨hWsub (by simp), hbK⟩
  -- Step 2: Check whether every x ∈ X is supported by some block K ∈ L
  let supported : V → Prop := fun x =>
    ∃ K ∈ L, ({a, x} : Finset V) ⊆ K ∨ ({b, x} : Finset V) ⊆ K
  by_cases hall_sup : ∀ x ∈ X, supported x
  · -- Contradiction: build a cover B of E of size ≤ 2 * R_L.card + 1 ≤ 2 * Pmax.card - 1!
    exfalso
    -- For each K ∈ L, pick a prescribed edge g_K ∈ K.powersetCard 2 (if some x ∈ X uses K, pick that side edge!)
    have hBK_ex : ∀ K ∈ L, ∃ B_K : Finset (Finset V),
        B_K ⊆ K.powersetCard 2 ∧
        B_K.card ≤ (if K.card = 4 then 2 else 4) ∧
        (∀ t : Finset V, t ⊆ K → t.card = 3 → ∃ g ∈ B_K, g ⊆ t) ∧
        (∀ x ∈ X, (({a, x} : Finset V) ⊆ K ∨ ({b, x} : Finset V) ⊆ K) →
          ∃ g ∈ B_K, g ⊆ {a, b, x}) := by
      intro K hKL
      have hpick : ∃ g ∈ K.powersetCard 2,
          ∀ x ∈ X, (({a, x} : Finset V) ⊆ K ∨ ({b, x} : Finset V) ⊆ K) → g ⊆ {a, b, x} := by
        by_cases hex : ∃ x ∈ X, ({a, x} : Finset V) ⊆ K ∨ ({b, x} : Finset V) ⊆ K
        · obtain ⟨x, hxX, hKx⟩ := hex
          have hxa : x ≠ a := fun h => (Finset.mem_filter.mp hxX).2.1 (by rw [he_eq]; simp [h])
          have hxb : x ≠ b := fun h => (Finset.mem_filter.mp hxX).2.1 (by rw [he_eq]; simp [h])
          rcases hKx with haxK | hbxK
          · refine ⟨{a, x}, Finset.mem_powersetCard.mpr ⟨haxK, Finset.card_pair hxa.symm⟩, ?_⟩
            intro y hyX hKy
            have hxy : x = y := hK_unique_x K hKL x hxX y hyX (Or.inl haxK) hKy
            subst hxy
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> simp
          · refine ⟨{b, x}, Finset.mem_powersetCard.mpr ⟨hbxK, Finset.card_pair hxb.symm⟩, ?_⟩
            intro y hyX hKy
            have hxy : x = y := hK_unique_x K hKL x hxX y hyX (Or.inr hbxK) hKy
            subst hxy
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> simp
        · push Not at hex
          have h2le : 2 ≤ K.card := by rcases (hL_cliques K hKL).1 with h4 | h5 <;> omega
          obtain ⟨g, hgK, hg2⟩ := Finset.exists_subset_card_eq h2le
          refine ⟨g, Finset.mem_powersetCard.mpr ⟨hgK, hg2⟩, fun x hxX hKx => ?_⟩
          rcases hKx with h1 | h2
          · exact absurd h1 (hex x hxX).1
          · exact absurd h2 (hex x hxX).2
      obtain ⟨g, hgK, hg_cov⟩ := hpick
      rcases (hL_cliques K hKL).1 with hK4 | hK5
      · obtain ⟨B_K, hBK_sub, hBK_card, hgB, hBK_tri⟩ :=
          TuzaOppositeEdgeResilienceAux.cover_K4_with_edge hK4 hgK
        exact ⟨B_K, hBK_sub, by simpa [hK4] using hBK_card, hBK_tri,
          fun x hxX hKx => ⟨g, hgB, hg_cov x hxX hKx⟩⟩
      · obtain ⟨B_K, hBK_sub, hBK_card, hgB, hBK_tri⟩ :=
          TuzaOppositeEdgeResilienceAux.cover_K5_with_edge hK5 hgK
        exact ⟨B_K, hBK_sub, by simpa [hK5] using hBK_card, hBK_tri,
          fun x hxX hKx => ⟨g, hgB, hg_cov x hxX hKx⟩⟩
    let B_of : Finset V → Finset (Finset V) := fun K =>
      if hK : K ∈ L then (hBK_ex K hK).choose else ∅
    have hB_spec : ∀ K (hK : K ∈ L),
        B_of K ⊆ K.powersetCard 2 ∧
        (B_of K).card ≤ (if K.card = 4 then 2 else 4) ∧
        (∀ t : Finset V, t ⊆ K → t.card = 3 → ∃ g ∈ B_of K, g ⊆ t) ∧
        (∀ x ∈ X, (({a, x} : Finset V) ⊆ K ∨ ({b, x} : Finset V) ⊆ K) →
          ∃ g ∈ B_of K, g ⊆ {a, b, x}) := by
      intro K hK
      simp only [B_of, dite_eq_left hK]
      exact (hBK_ex K hK).choose_spec
    let B := insert f (L.biUnion B_of)
    have hB_cov : cover E B := by
      refine ⟨?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hgU
        · exact hfE
        · rcases Finset.mem_biUnion.mp hgU with ⟨K, hKL, hgK⟩
          exact hYE ((hL_cliques K hKL).2 ((hB_spec K hKL).1 hgK))
      · intro t ht
        rcases htri_split t ht with htY | het | hft
        · obtain ⟨K, hKL, htK⟩ := hL_cov t htY
          have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
          obtain ⟨g, hgK, hgt⟩ := (hB_spec K hKL).2.2.1 t htK ht3
          exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨K, hKL, hgK⟩), hgt⟩
        · by_cases hft : f ⊆ t
          · exact ⟨f, Finset.mem_insert_self _ _, hft⟩
          · have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
            have he2 : e.card = 2 := hE2 e heE
            have hsdiff : (t \ e).card = 1 := by rw [Finset.card_sdiff_of_subset het, ht3, he2]
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff
            have hx_mem : x ∈ t \ e := hx_eq ▸ Finset.mem_singleton_self x
            have hxt : x ∈ t := (Finset.mem_sdiff.mp hx_mem).1
            have hxne : x ∉ e := (Finset.mem_sdiff.mp hx_mem).2
            have ht_eq : t = {a, b, x} := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz
                by_cases hze : z ∈ e
                · rw [he_eq] at hze; simp only [Finset.mem_insert, Finset.mem_singleton] at hze ⊢
                  rcases hze with rfl | rfl <;> simp
                · have : z ∈ t \ e := Finset.mem_sdiff.mpr ⟨hz, hze⟩
                  rw [hx_eq, Finset.mem_singleton] at this; simp [this]
              · have hxa : x ≠ a := fun h => hxne (by rw [he_eq]; simp [h])
                have hxb : x ≠ b := fun h => hxne (by rw [he_eq]; simp [h])
                rw [ht3, Finset.card_insert_of_notMem (by simp [hab, hxa.symm]),
                  Finset.card_pair hxb.symm]
            have hxX : x ∈ X := by
              simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hxne, ht_eq ▸ ht, ht_eq ▸ hft⟩
            obtain ⟨K, hKL, hKx⟩ := hall_sup x hxX
            obtain ⟨g, hgK, hgt⟩ := (hB_spec K hKL).2.2.2 x hxX hKx
            exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨K, hKL, hgK⟩), ht_eq.symm ▸ hgt⟩
        · exact ⟨f, Finset.mem_insert_self _ _, hft⟩
    have hB_card : B.card + 1 ≤ 2 * Pmax.card := by
      have h1 : B.card ≤ (L.biUnion B_of).card + 1 := Finset.card_insert_le _ _
      have h2 : (L.biUnion B_of).card ≤ ∑ K ∈ L, (B_of K).card := Finset.card_biUnion_le
      have h3 : ∑ K ∈ L, (B_of K).card ≤ ∑ K ∈ L, (if K.card = 4 then 2 else 4) :=
        Finset.sum_le_sum (fun K hK => (hB_spec K hK).2.1)
      have h4 : ∑ K ∈ L, (if K.card = 4 then 2 else 4) = 2 * R_L.card := by
        rw [hRL_card, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun K _ => by split_ifs <;> rfl)
      omega
    exact hslackE ⟨Pmax, B, hPmax, hB_cov, hB_card⟩
  -- Step 3: Some x ∈ X is unsupported!
  push Not at hall_sup
  obtain ⟨x, hxX, hx_unsup⟩ := hall_sup
  have hx_spec := Finset.mem_filter.mp hxX
  have hxne : x ∉ e := hx_spec.2.1
  have habx_tri : ({a, b, x} : Finset V) ∈ tri E := hx_spec.2.2.1
  have hnot_f_abx : ¬ (f ⊆ {a, b, x}) := hx_spec.2.2.2
  have hxa : x ≠ a := fun h => hxne (by rw [he_eq]; simp [h])
  have hxb : x ≠ b := fun h => hxne (by rw [he_eq]; simp [h])
  have hax_Y : ({a, x} : Finset V) ∈ Y := (hside_Y x hxX).1
  have hbx_Y : ({b, x} : Finset V) ∈ Y := (hside_Y x hxX).2
  have hax_noY : ∀ t ∈ tri Y, ¬ ({a, x} ⊆ t) := by
    intro t htY hsub
    obtain ⟨K, hKL, htK⟩ := hL_cov t htY
    exact hx_unsup ⟨K, hKL, Or.inl (hsub.trans htK)⟩
  have hbx_noY : ∀ t ∈ tri Y, ¬ ({b, x} ⊆ t) := by
    intro t htY hsub
    obtain ⟨K, hKL, htK⟩ := hL_cov t htY
    exact hx_unsup ⟨K, hKL, Or.inr (hsub.trans htK)⟩
  -- Each of {a, x} and {b, x} lies in another triangle of tri E besides {a, b, x}, which must contain f!
  have hother : ∀ v : V, v ∈ e → ({v, x} : Finset V) ∈ E →
      (∀ t ∈ tri Y, ¬ ({v, x} ⊆ t)) →
      ∃ t ∈ tri E, ({v, x} : Finset V) ⊆ t ∧ t ≠ {a, b, x} ∧ f ⊆ t := by
    intro v hve hvxE hnoY
    have hdeg : 2 ≤ ((tri E).filter (fun t => ({v, x} : Finset V) ⊆ t)).card := hEdeg {v, x} hvxE
    have hmem_abx : ({a, b, x} : Finset V) ∈ (tri E).filter (fun t => ({v, x} : Finset V) ⊆ t) := by
      refine Finset.mem_filter.mpr ⟨habx_tri, ?_⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rw [he_eq] at hve; simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hz with rfl | rfl
      · rcases hve with rfl | rfl <;> simp
      · simp
    have hgt1 : 1 < ((tri E).filter (fun t => ({v, x} : Finset V) ⊆ t)).card := by omega
    obtain ⟨t, ht_filt, ht_ne⟩ := Finset.exists_mem_ne hgt1 {a, b, x}
    have ⟨htE, hvxt⟩ := Finset.mem_filter.mp ht_filt
    refine ⟨t, htE, hvxt, ht_ne, ?_⟩
    rcases htri_split t htE with htY | het | hft
    · exact absurd hvxt (hnoY t htY)
    · exfalso
      have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htE).1).2
      have hsub : ({a, b, x} : Finset V) ⊆ t := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact het (by rw [he_eq]; simp)
        · exact het (by rw [he_eq]; simp)
        · exact hvxt (by simp)
      have heq : ({a, b, x} : Finset V) = t :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [ht3, Finset.card_insert_of_notMem (by simp [hab, hxa.symm]),
            Finset.card_pair hxb.symm])
      exact ht_ne heq.symm
    · exact hft
  obtain ⟨t_a, ht_aE, hax_ta, _, hf_ta⟩ :=
    hother a (by rw [he_eq]; simp) (hYE hax_Y) hax_noY
  obtain ⟨t_b, ht_bE, hbx_tb, _, hf_tb⟩ :=
    hother b (by rw [he_eq]; simp) (hYE hbx_Y) hbx_noY
  have hta3 : t_a.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht_aE).1).2
  have htb3 : t_b.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht_bE).1).2
  have hf2 : f.card = 2 := hE2 f hfE
  -- Show x ∈ f!
  have hx_f : x ∈ f := by
    by_contra hnx
    have ha_f : a ∈ f := by
      by_contra hna
      have hdisj : Disjoint ({a, x} : Finset V) f := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact hna hz2
        · exact hnx hz2
      have hle := Finset.card_le_card (Finset.union_subset hax_ta hf_ta)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxa.symm, hf2, hta3] at hle
      omega
    have hb_f : b ∈ f := by
      by_contra hnb
      have hdisj : Disjoint ({b, x} : Finset V) f := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact hnb hz2
        · exact hnx hz2
      have hle := Finset.card_le_card (Finset.union_subset hbx_tb hf_tb)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxb.symm, hf2, htb3] at hle
      omega
    have hsub : e ⊆ f := by
      rw [he_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact hef (Finset.eq_of_subset_of_card_le hsub (by rw [hf2, hE2 e heE]))
  -- Write f = {x, y}
  have hf_er : (f.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx_f, hf2]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hf_er
  have hy_mem : y ∈ f.erase x := hy_eq ▸ Finset.mem_singleton_self y
  have hy_f : y ∈ f := Finset.mem_of_mem_erase hy_mem
  have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
  have hf_xy : f = {x, y} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_cases hzx : z = x
      · simp [hzx]
      · have : z ∈ f.erase x := Finset.mem_erase.mpr ⟨hzx, hz⟩
        rw [hy_eq, Finset.mem_singleton] at this; simp [this]
    · rw [hf2, Finset.card_pair hyx.symm]
  have hy_not_abx : y ∉ ({a, b, x} : Finset V) := fun hy => hnot_f_abx (by
    rw [hf_xy]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp
    · exact hy)
  have hya : y ≠ a := fun h => hy_not_abx (by simp [h])
  have hyb : y ≠ b := fun h => hy_not_abx (by simp [h])
  -- 1. Disjoint e f
  have hdisj_ef : Disjoint e f := by
    rw [Finset.disjoint_left, he_eq, hf_xy]
    intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
    · exact hxa rfl
    · exact hya rfl
    · exact hxb rfl
    · exact hyb rfl
  -- 2. (e ∪ f).powersetCard 2 ⊆ E
  have hayE : ({a, y} : Finset V) ∈ E := by
    apply (Finset.mem_filter.mp ht_aE).2
    simp only [Finset.mem_powersetCard, Finset.card_pair hya.symm, and_true]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hax_ta (by simp)
    · exact hf_ta hy_f
  have hbyE : ({b, y} : Finset V) ∈ E := by
    apply (Finset.mem_filter.mp ht_bE).2
    simp only [Finset.mem_powersetCard, Finset.card_pair hyb.symm, and_true]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hbx_tb (by simp)
    · exact hf_tb hy_f
  have hK4_sub : (e ∪ f).powersetCard 2 ⊆ E := by
    intro g hg
    have ⟨hg_sub, hg2⟩ := Finset.mem_powersetCard.mp hg
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hg2
    have hu := hg_sub (Finset.mem_insert_self u {v})
    have hv := hg_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    rw [he_eq, hf_xy] at hu hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with (rfl | rfl) | (rfl | rfl) <;> rcases hv with (rfl | rfl) | (rfl | rfl)
    · exact absurd rfl huv
    · rw [← he_eq]; exact heE
    · exact hYE hax_Y
    · exact hayE
    · rw [Finset.pair_comm, ← he_eq]; exact heE
    · exact absurd rfl huv
    · exact hYE hbx_Y
    · exact hbyE
    · rw [Finset.pair_comm]; exact hYE hax_Y
    · rw [Finset.pair_comm]; exact hYE hbx_Y
    · exact absurd rfl huv
    · rw [← hf_xy]; exact hfE
    · rw [Finset.pair_comm]; exact hayE
    · rw [Finset.pair_comm]; exact hbyE
    · rw [Finset.pair_comm, ← hf_xy]; exact hfE
    · exact absurd rfl huv
  -- 3. ∃ x ∈ f, ∀ v ∈ e, internalEdge E (e ∪ f) {x, v}
  refine ⟨hdisj_ef, hK4_sub, x, hx_f, fun v hve => ⟨?_, ?_⟩⟩
  · have hxv : x ≠ v := fun h => hxne (h ▸ hve)
    simp only [Finset.mem_powersetCard, Finset.card_pair hxv, and_true]
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_union_right _ hx_f
    · exact Finset.mem_union_left _ hve
  · intro t htE hxvt
    have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htE).1).2
    have hnoY : ¬ (t ∈ tri Y) := by
      intro htY
      rw [he_eq] at hve
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact hax_noY t htY (by rw [Finset.pair_comm]; exact hxvt)
      · exact hbx_noY t htY (by rw [Finset.pair_comm]; exact hxvt)
    rcases htri_split t htE with htY | het | hft
    · exact absurd htY hnoY
    · have hsub : insert x e ⊆ t := Finset.insert_subset (hxvt (by simp)) het
      have heq : insert x e = t :=
        Finset.eq_of_subset_of_card_le hsub (by rw [ht3, Finset.card_insert_of_notMem hxne, hE2 e heE])
      rw [← heq]
      exact Finset.insert_subset (Finset.mem_union_right _ hx_f) Finset.subset_union_left
    · have hve_notf : v ∉ f := Finset.disjoint_left.mp hdisj_ef hve
      have hsub : insert v f ⊆ t := Finset.insert_subset (hxvt (by simp)) hft
      have heq : insert v f = t :=
        Finset.eq_of_subset_of_card_le hsub (by rw [ht3, Finset.card_insert_of_notMem hve_notf, hf2])
      rw [← heq]
      exact Finset.insert_subset (Finset.mem_union_left _ hve) Finset.subset_union_right
