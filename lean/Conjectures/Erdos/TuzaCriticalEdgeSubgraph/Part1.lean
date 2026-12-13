import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

-- Packs and covers after deleting two edges.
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



-- Exchanges inside four- and five-cliques.
namespace Conjectures.Erdos

open Finset
open scoped Finset

variable {V : Type} [DecidableEq V]

def tri [Fintype V] (D : Finset (Finset V)) :=
  ((univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)

def pack [Fintype V] (D P : Finset (Finset V)) :=
  P ⊆ tri D ∧ ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1

def cover [Fintype V] (D B : Finset (Finset V)) :=
  B ⊆ D ∧ ∀ t ∈ tri D, ∃ e ∈ B, e ⊆ t

def slack [Fintype V] (D : Finset (Finset V)) :=
  ∃ P B, pack D P ∧ cover D B ∧ B.card + 1 ≤ 2 * P.card

def blocks [Fintype V] (D L : Finset (Finset V)) :=
  (∀ W ∈ L, (W.card = 4 ∨ W.card = 5) ∧ W.powersetCard 2 ⊆ D) ∧
  (∀ W ∈ L, ∀ U ∈ L, W ≠ U → (W ∩ U).card ≤ 1) ∧
  (∀ t ∈ tri D, ∃ W ∈ L, t ⊆ W)

def hidden [Fintype V] (D : Finset (Finset V)) (K e : Finset V) :=
  ∀ t ∈ tri D, e ⊆ t → t ⊆ K

def edges (P : Finset (Finset V)) := P.biUnion (fun t => t.powersetCard 2)

theorem pair_sub {a b : V} {s : Finset V} :
    ({a,b} : Finset V) ⊆ s ↔ a ∈ s ∧ b ∈ s := by
  simp [insert_subset_iff]

theorem pair_mem {a b : V} {D : Finset (Finset V)} {s : Finset V}
    (h : s.powersetCard 2 ⊆ D) (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    {a,b} ∈ D :=
  h (mem_powersetCard.mpr ⟨pair_sub.mpr ⟨ha,hb⟩, card_pair hab⟩)

theorem mem_tri [Fintype V] {D : Finset (Finset V)} {s : Finset V} :
    s ∈ tri D ↔ s.card = 3 ∧ s.powersetCard 2 ⊆ D := by
  simp [tri, mem_powersetCard, and_comm]

theorem small_inter {s t : Finset V} :
    (s ∩ t).card ≤ 1 ↔ ∀ e, e ∈ s.powersetCard 2 → e ∉ t.powersetCard 2 := by
  constructor
  · intro h e he ht
    rw [mem_powersetCard] at he ht
    have := card_le_card (subset_inter he.1 ht.1)
    omega
  · intro h
    by_contra! hc
    obtain ⟨e, hs, he⟩ := exists_subset_card_eq (s := s ∩ t) (n := 2) (by omega)
    exact h e (mem_powersetCard.mpr ⟨hs.trans inter_subset_left, he⟩)
      (mem_powersetCard.mpr ⟨hs.trans inter_subset_right, he⟩)

theorem face_edges {a b c : V} {e : Finset V}
    (h : e ∈ ({a,b,c} : Finset V).powersetCard 2) :
    e = {a,b} ∨ e = {a,c} ∨ e = {b,c} := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  rw [pair_sub] at hs
  simp only [mem_insert, mem_singleton] at hs
  grind [Finset.pair_comm]

theorem face [Fintype V] {D : Finset (Finset V)} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : {a,b} ∈ D) (h₂ : {a,c} ∈ D) (h₃ : {b,c} ∈ D) :
    {a,b,c} ∈ tri D := by
  refine mem_tri.mpr ⟨?_, ?_⟩
  · simp [card_insert_of_notMem, hab, hac, hbc]
  · intro e he
    rcases face_edges he with rfl | rfl | rfl <;> assumption

theorem clique_face [Fintype V] {D : Finset (Finset V)} {W : Finset V}
    {s : Finset V} (hW : W.powersetCard 2 ⊆ D) (hs : s ⊆ W) (hc : s.card = 3) :
    s ∈ tri D :=
  mem_tri.mpr ⟨hc, fun _ he =>
    hW (mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans hs, (mem_powersetCard.mp he).2⟩)⟩

theorem tri_mono [Fintype V] {D G : Finset (Finset V)} (h : D ⊆ G) :
    tri D ⊆ tri G := fun _ ht => mem_tri.mpr ⟨(mem_tri.mp ht).1, (mem_tri.mp ht).2.trans h⟩

theorem pack_join [Fintype V] {D P Q : Finset (Finset V)}
    (hp : pack D P) (hq : pack D Q)
    (hc : ∀ t ∈ P, ∀ u ∈ Q, (t ∩ u).card ≤ 1) :
    pack D (P ∪ Q) ∧ (P ∪ Q).card = P.card + Q.card := by
  refine ⟨⟨union_subset hp.1 hq.1, ?_⟩, card_union_of_disjoint (disjoint_left.mpr ?_)⟩
  · intro t ht u hu hne
    rcases mem_union.mp ht with htp | htq <;> rcases mem_union.mp hu with hup | huq
    · exact hp.2 t htp u hup hne
    · exact hc t htp u huq
    · rw [inter_comm]
      exact hc u hup t htq
    · exact hq.2 t htq u huq hne
  · intro t hp' hq'
    have h := hc t hp' t hq'
    rw [inter_self, (mem_tri.mp (hp.1 hp')).1] at h
    omega

theorem pack_one [Fintype V] {D : Finset (Finset V)} {s : Finset V}
    (hs : s ∈ tri D) : pack D {s} := by
  simp [pack, hs]

theorem pack_two [Fintype V] {D : Finset (Finset V)} {s t : Finset V}
    (hs : s ∈ tri D) (ht : t ∈ tri D) (h : (s ∩ t).card ≤ 1) :
    pack D {s,t} ∧ ({s,t} : Finset (Finset V)).card = 2 := by
  simpa [singleton_union] using pack_join (pack_one hs) (pack_one ht)
    (show ∀ u ∈ ({s} : Finset (Finset V)), ∀ v ∈ ({t} : Finset (Finset V)),
      (u ∩ v).card ≤ 1 by simpa)

theorem pack_three [Fintype V] {D : Finset (Finset V)} {s t u : Finset V}
    (hs : s ∈ tri D) (ht : t ∈ tri D) (hu : u ∈ tri D)
    (hst : (s ∩ t).card ≤ 1) (hsu : (s ∩ u).card ≤ 1) (htu : (t ∩ u).card ≤ 1) :
    pack D {s,t,u} ∧ ({s,t,u} : Finset (Finset V)).card = 3 := by
  obtain ⟨hp, hc⟩ := pack_two ht hu htu
  simpa [singleton_union, insert_comm, hc] using pack_join (pack_one hs) hp
    (show ∀ v ∈ ({s} : Finset (Finset V)), ∀ w ∈ ({t,u} : Finset (Finset V)),
      (v ∩ w).card ≤ 1 by
      intro v hv w hw
      simp only [mem_singleton] at hv
      simp only [mem_insert, mem_singleton] at hw
      rcases hv with rfl
      rcases hw with rfl | rfl <;> assumption)

theorem pack_extend [Fintype V] {E D P Q F : Finset (Finset V)}
    (hDE : D ⊆ E) (hp : pack D P) (hq : pack E Q)
    (ha : ∀ t ∈ P, ∀ e ∈ t.powersetCard 2, e ∉ F)
    (hf : ∀ e ∈ edges Q, e ∈ D → e ∈ F) :
    pack E (P ∪ Q) ∧ (P ∪ Q).card = P.card + Q.card := by
  apply pack_join ⟨hp.1.trans (tri_mono hDE), hp.2⟩ hq
  intro t ht u hu
  apply small_inter.mpr
  intro e het heu
  exact ha t ht e het (hf e (mem_biUnion.mpr ⟨u, hu, heu⟩) ((mem_tri.mp (hp.1 ht)).2 het))

theorem lost [Fintype V] {E R : Finset (Finset V)} {t : Finset V}
    (ht : t ∈ tri E) (hn : t ∉ tri (E \ R)) :
    ∃ e ∈ R, e ∈ t.powersetCard 2 := by
  classical
  by_contra! h
  exact hn (mem_tri.mpr ⟨(mem_tri.mp ht).1, fun e he =>
    mem_sdiff.mpr ⟨(mem_tri.mp ht).2 he, fun hr => h e hr he⟩⟩)

theorem cover_join [Fintype V] {E D B C : Finset (Finset V)}
    (hDE : D ⊆ E) (hB : cover D B) (hC : C ⊆ E)
    (h : ∀ t ∈ tri E, t ∉ tri D → ∃ e ∈ B ∪ C, e ⊆ t) :
    cover E (B ∪ C) := by
  refine ⟨union_subset (hB.1.trans hDE) hC, ?_⟩
  intro t ht
  by_cases hd : t ∈ tri D
  · obtain ⟨e, he, hs⟩ := hB.2 t hd
    exact ⟨e, mem_union_left _ he, hs⟩
  · exact h t ht hd

theorem path_star {W : Finset V} {a b c d e : V}
    (h₁ : ¬ (({a,b} : Finset V) ⊆ W ∧ ({c,d} : Finset V) ⊆ W))
    (h₂ : ¬ (({a,b} : Finset V) ⊆ W ∧ ({d,e} : Finset V) ⊆ W))
    (h₃ : ¬ (({b,c} : Finset V) ⊆ W ∧ ({d,e} : Finset V) ⊆ W)) :
    ∃ x y z : V, ∀ f ∈ ({({a,b} : Finset V),{b,c},{c,d},{d,e}} : Finset (Finset V)),
      f ⊆ W → f = {x,y} ∨ f = {x,z} := by
  by_cases hab : ({a,b} : Finset V) ⊆ W
  · refine ⟨b,a,c, ?_⟩
    simp only [mem_insert, mem_singleton]
    grind [Finset.pair_comm]
  by_cases hde : ({d,e} : Finset V) ⊆ W
  · refine ⟨d,c,e, ?_⟩
    simp only [mem_insert, mem_singleton]
    grind [Finset.pair_comm]
  · refine ⟨c,b,d, ?_⟩
    simp only [mem_insert, mem_singleton]
    grind [Finset.pair_comm]

-- Split a block into a pair and its complement. Every triangle meets one part twice.
theorem block_cover {W m : Finset V} (hm : m.card = 2)
    (hW : W.card = 4 ∨ W.card = 5) :
    ∃ B : Finset (Finset V), B ⊆ W.powersetCard 2 ∧
      (∀ t ⊆ W, t.card = 3 → ∃ e ∈ B, e ⊆ t) ∧
      (m ⊆ W → m ∈ B) ∧ B.card ≤ 2 * (W.card - 3) := by
  obtain ⟨p, hp, hc, hmark⟩ : ∃ p ⊆ W, p.card = 2 ∧ (m ⊆ W → m = p) := by
    by_cases h : m ⊆ W
    · exact ⟨m,h,hm,fun _ => rfl⟩
    · obtain ⟨p,hp,hc⟩ := exists_subset_card_eq (s := W) (n := 2) (by omega)
      exact ⟨p,hp,hc,fun hn => (h hn).elim⟩
  refine ⟨insert p ((W \ p).powersetCard 2), ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact mem_powersetCard.mpr ⟨hp,hc⟩
    · obtain ⟨hs,hec⟩ := mem_powersetCard.mp he
      exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset,hec⟩
  · intro t ht htcard
    by_cases hpt : p ⊆ t
    · exact ⟨p,mem_insert_self _ _,hpt⟩
    have hlt : (p ∩ t).card < 2 := by
      have hh : p ∩ t ⊂ p := by
        rw [ssubset_iff_subset_ne]
        exact ⟨inter_subset_left, fun he => hpt (he ▸ inter_subset_right)⟩
      simpa [hc] using card_lt_card hh
    have hr : 2 ≤ (t \ p).card := by rw [card_sdiff, htcard]; omega
    obtain ⟨e,he,hec⟩ := exists_subset_card_eq hr
    exact ⟨e,mem_insert_of_mem (mem_powersetCard.mpr
      ⟨he.trans (fun x hx => mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩),hec⟩),
      he.trans sdiff_subset⟩
  · intro h
    rw [hmark h]
    exact mem_insert_self _ _
  · have h := card_insert_le p ((W \ p).powersetCard 2)
    rw [card_powersetCard, card_sdiff_of_subset hp, hc] at h
    rcases hW with hW | hW
    · rw [hW] at h ⊢
      exact h
    · rw [hW] at h ⊢
      exact h

-- The forbidden edges in each block are contained in a star with two edges.
theorem block_pack [Fintype V] {D F : Finset (Finset V)} {W : Finset V}
    (hW : W.card = 4 ∨ W.card = 5) (hD : W.powersetCard 2 ⊆ D)

    (hstar : ∃ x y z : V, ∀ f ∈ F, f ⊆ W → f = {x,y} ∨ f = {x,z}) :
    ∃ P, pack D P ∧ (∀ t ∈ P, t ⊆ W) ∧
      (∀ t ∈ P, ∀ f ∈ t.powersetCard 2, f ∉ F) ∧ P.card = W.card - 3 := by
  obtain ⟨x,y,z, hx, hstar⟩ : ∃ x y z : V, x ∈ W ∧
      ∀ f ∈ F, f ⊆ W → f = {x,y} ∨ f = {x,z} := by
    obtain ⟨x,y,z,hs⟩ := hstar
    by_cases hx : x ∈ W
    · exact ⟨x,y,z,hx,hs⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < W.card by omega)
    refine ⟨v,v,v,hv,fun f hf hw => ?_⟩
    rcases hs f hf hw with rfl | rfl <;> exact (hx (hw (mem_insert_self _ _))).elim
  have hasX : ∀ f ∈ F, f ⊆ W → x ∈ f := by
    intro f hf hw
    rcases hstar f hf hw with rfl | rfl <;> exact mem_insert_self _ _
  rcases hW with hW | hW
  · let s := W.erase x
    have hc : s.card = 3 := by rw [card_erase_of_mem hx, hW]
    have hs : s ⊆ W := erase_subset _ _
    refine ⟨{s},pack_one (clique_face hD hs hc), ?_, ?_, by simp [hW]⟩
    · simpa
    · intro t ht f hf hbad
      obtain rfl : t = s := mem_singleton.mp ht
      have hfs := (mem_powersetCard.mp hf).1
      exact (notMem_erase x W) (hfs (hasX f hbad (hfs.trans hs)))
  · have hclean : 2 ≤ (W \ {x,y,z}).card := by
      have h₁ := card_insert_le x ({y,z} : Finset V)
      have h₂ := card_insert_le y ({z} : Finset V)
      have h₃ := card_le_card (inter_subset_left (s₁ := ({x,y,z} : Finset V)) (s₂ := W))
      simp only [card_singleton] at h₂
      rw [card_sdiff, hW]
      omega
    obtain ⟨p,hp,hpc⟩ := exists_subset_card_eq hclean
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hpc
    obtain ⟨ha,hb⟩ := pair_sub.mp hp
    obtain ⟨haW,haF⟩ := mem_sdiff.mp ha
    obtain ⟨hbW,hbF⟩ := mem_sdiff.mp hb
    simp only [mem_insert, mem_singleton, not_or] at haF hbF
    let s : Finset V := {x,a,b}
    have hs : s ⊆ W := by simp [s, insert_subset_iff, hx, haW, hbW]
    have hsc : s.card = 3 := by
      simp [s, card_insert_of_notMem, hab, Ne.symm haF.1, Ne.symm hbF.1]
    have hrest : (W \ s).card = 2 := by rw [card_sdiff_of_subset hs, hW, hsc]
    obtain ⟨c,d,hcd,hr⟩ := card_eq_two.mp hrest
    have hcdW : ({c,d} : Finset V) ⊆ W \ s := hr ▸ subset_refl _
    obtain ⟨hc,hd⟩ := pair_sub.mp hcdW
    obtain ⟨hcW,hcF⟩ := mem_sdiff.mp hc
    obtain ⟨hdW,hdF⟩ := mem_sdiff.mp hd
    simp only [s, mem_insert, mem_singleton, not_or] at hcF hdF
    let t : Finset V := {a,c,d}
    have ht : t ⊆ W := by simp [t, insert_subset_iff, haW, hcW, hdW]
    have htc : t.card = 3 := by
      simp [t, card_insert_of_notMem, hcd, Ne.symm hcF.2.1, Ne.symm hdF.2.1]
    have hi : (s ∩ t).card ≤ 1 := by
      simp [s,t,haF,hcF,hdF,hab]
    obtain ⟨hP,hPc⟩ := pack_two (clique_face hD hs hsc) (clique_face hD ht htc) hi
    refine ⟨{s,t},hP, ?_, ?_, by simp [hPc,hW]⟩
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · intro u hu f hf hbad
      have hfs := (mem_powersetCard.mp hf).1
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · have hfc := (mem_powersetCard.mp hf).2
        rcases hstar f hbad (hfs.trans hs) with rfl | rfl
        · have hy := (pair_sub.mp hfs).2
          simp only [s, mem_insert, mem_singleton] at hy
          rcases hy with he | he | he
          · simp [he] at hfc
          · exact haF.2.1 he.symm
          · exact hbF.2.1 he.symm
        · have hz := (pair_sub.mp hfs).2
          simp only [s, mem_insert, mem_singleton] at hz
          rcases hz with he | he | he
          · simp [he] at hfc
          · exact haF.2.2 he.symm
          · exact hbF.2.2 he.symm
      · have hxT := hfs (hasX f hbad (hfs.trans ht))
        simp [t, Ne.symm haF.1, Ne.symm hcF.1, Ne.symm hdF.1] at hxT

theorem assemble [Fintype V] {D F : Finset (Finset V)} {m : Finset V}
    (hm : m.card = 2) (L : Finset (Finset V))
    (hL : ∀ W ∈ L, (W.card = 4 ∨ W.card = 5) ∧ W.powersetCard 2 ⊆ D)
    (hsep : ∀ W ∈ L, ∀ U ∈ L, W ≠ U → (W ∩ U).card ≤ 1)
    (hstar : ∀ W ∈ L, ∃ x y z : V, ∀ f ∈ F, f ⊆ W → f = {x,y} ∨ f = {x,z}) :
    ∃ P B, pack D P ∧ B ⊆ D ∧
      (∀ t ∈ P, ∃ W ∈ L, t ⊆ W) ∧
      (∀ t, t.card = 3 → (∃ W ∈ L, t ⊆ W) → ∃ e ∈ B, e ⊆ t) ∧
      (∀ t ∈ P, ∀ f ∈ t.powersetCard 2, f ∉ F) ∧
      ((∃ W ∈ L, m ⊆ W) → m ∈ B) ∧ B.card ≤ 2 * P.card := by
  induction L using Finset.induction_on with
  | empty =>
    exact ⟨∅,∅,by simp [pack],by simp,by simp,by simp,by simp,by simp,by simp⟩
  | insert W L hWL ih =>
    have hin : W ∈ insert W L := mem_insert_self _ _
    have hsub := subset_insert W L
    obtain ⟨hW,hWD⟩ := hL W hin
    obtain ⟨Q,C,hQ,hC,hQloc,hCloc,hQav,hCm,hCc⟩ :=
      ih (fun U hU => hL U (hsub hU))
        (fun U hU U' hU' => hsep U (hsub hU) U' (hsub hU'))
        (fun U hU => hstar U (hsub hU))
    obtain ⟨P,hP,hPloc,hPav,hPc⟩ := block_pack hW hWD (hstar W hin)
    obtain ⟨B,hB,hBloc,hBm,hBc⟩ := block_cover hm hW
    obtain ⟨hp,hpc⟩ := pack_join hP hQ (by
      intro t ht u hu
      obtain ⟨U,hU,huW⟩ := hQloc u hu
      have hn : W ≠ U := fun he => hWL (he ▸ hU)
      exact (card_le_card (inter_subset_inter (hPloc t ht) huW)).trans
        (hsep W hin U (hsub hU) hn))
    refine ⟨P ∪ Q,B ∪ C,hp,union_subset (hB.trans hWD) hC,?_,?_,?_,?_,?_⟩
    · intro t ht
      rcases mem_union.mp ht with ht | ht
      · exact ⟨W,hin,hPloc t ht⟩
      · obtain ⟨U,hU,htU⟩ := hQloc t ht
        exact ⟨U,hsub hU,htU⟩
    · rintro t ht ⟨U,hU,htU⟩
      rcases mem_insert.mp hU with rfl | hU
      · obtain ⟨e,he,het⟩ := hBloc t htU ht
        exact ⟨e,mem_union_left _ he,het⟩
      · obtain ⟨e,he,het⟩ := hCloc t ht ⟨U,hU,htU⟩
        exact ⟨e,mem_union_right _ he,het⟩
    · intro t ht
      rcases mem_union.mp ht with ht | ht
      · exact hPav t ht
      · exact hQav t ht
    · rintro ⟨U,hU,hmU⟩
      rcases mem_insert.mp hU with rfl | hU
      · exact mem_union_left _ (hBm hmU)
      · exact mem_union_right _ (hCm ⟨U,hU,hmU⟩)
    · have := card_union_le B C
      omega

theorem solve_blocks [Fintype V] {D F L : Finset (Finset V)} {m : Finset V}
    (hb : blocks D L) (hm : m.card = 2)
    (hstar : ∀ W ∈ L, ∃ x y z : V, ∀ f ∈ F, f ⊆ W → f = {x,y} ∨ f = {x,z}) :
    ∃ P B, pack D P ∧ cover D B ∧
      (∀ t ∈ P, ∀ f ∈ t.powersetCard 2, f ∉ F) ∧
      ((∃ t ∈ tri D, m ⊆ t) → m ∈ B) ∧ B.card ≤ 2 * P.card := by
  obtain ⟨P,B,hp,hbD,_,hcov,hav,hmB,hc⟩ := assemble hm L hb.1 hb.2.1 hstar
  refine ⟨P,B,hp,⟨hbD,fun t ht => hcov t (mem_tri.mp ht).1 (hb.2.2 t ht)⟩,hav,?_,hc⟩
  rintro ⟨t,ht,hmt⟩
  obtain ⟨W,hW,htW⟩ := hb.2.2 t ht
  exact hmB ⟨W,hW,hmt.trans htW⟩

theorem residual_blocks [Fintype V] {E R Q C : Finset (Finset V)}
    (hn : ¬ slack E) (hq : pack E Q) (hr : R = edges Q)
    (hg : slack (E \ R) ∨ ∃ L, blocks (E \ R) L)
    (hc : C ⊆ E) (hcost : C.card ≤ 2 * Q.card)
    (hlost : ∀ t ∈ tri E, t ∉ tri (E \ R) → ∃ e ∈ C, e ⊆ t) :
    ∃ L, blocks (E \ R) L := by
  rcases hg with ⟨P,B,hp,hb,hbc⟩ | h
  · exfalso
    apply hn
    obtain ⟨hpack,hpc⟩ := pack_extend (F := ∅) sdiff_subset hp hq
      (by simp) (by
        intro e he he'
        exact ((mem_sdiff.mp he').2 (hr ▸ he)).elim)
    refine ⟨P ∪ Q,B ∪ C,hpack,cover_join sdiff_subset hb hc ?_,?_⟩
    · intro t ht hd
      obtain ⟨e,he,het⟩ := hlost t ht hd
      exact ⟨e,mem_union_right _ he,het⟩
    · have := card_union_le B C
      omega
  · exact h

theorem upgrade [Fintype V] {E R Q C F L : Finset (Finset V)} {m : Finset V}
    (hb : blocks (E \ R) L) (hm : m.card = 2)
    (hstar : ∀ W ∈ L, ∃ x y z : V, ∀ f ∈ F, f ⊆ W → f = {x,y} ∨ f = {x,z})
    (hq : pack E Q) (hqF : ∀ e ∈ edges Q, e ∈ E \ R → e ∈ F)
    (hc : C ⊆ E) (hcost : C.card + 1 ≤ 2 * Q.card)
    (hlost : ∀ t ∈ tri E, t ∉ tri (E \ R) →
      (∃ e ∈ C, e ⊆ t) ∨ ((∃ u ∈ tri (E \ R), m ⊆ u) ∧ m ⊆ t)) :
    slack E := by
  obtain ⟨P,B,hp,hB,hav,hmB,hBc⟩ := solve_blocks hb hm hstar
  obtain ⟨hpack,hpc⟩ := pack_extend sdiff_subset hp hq hav hqF
  refine ⟨P ∪ Q,B ∪ C,hpack,cover_join sdiff_subset hB hc ?_,?_⟩
  · intro t ht hd
    rcases hlost t ht hd with ⟨e,he,het⟩ | ⟨hu,hmt⟩
    · exact ⟨e,mem_union_right _ he,het⟩
    · exact ⟨m,mem_union_left _ (hmB hu),hmt⟩
  · have := card_union_le B C
    omega

theorem triangle_on {s : Finset V} {a b : V}
    (hc : s.card = 3) (hab : a ≠ b) (hs : ({a,b} : Finset V) ⊆ s) :
    ∃ w ∈ s, w ≠ a ∧ w ≠ b ∧ s = {a,b,w} := by
  have h : (s \ {a,b}).card = 1 := by rw [card_sdiff_of_subset hs, hc, card_pair hab]
  obtain ⟨w,hw⟩ := card_eq_one.mp h
  have hwn : w ∈ s \ {a,b} := by simp [hw]
  obtain ⟨hws,hwn⟩ := mem_sdiff.mp hwn
  simp only [mem_insert, mem_singleton, not_or] at hwn
  refine ⟨w,hws,hwn.1,hwn.2,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simp [insert_subset_iff, (pair_sub.mp hs).1, (pair_sub.mp hs).2, hws]
  · rw [hc]
    simp [card_insert_of_notMem, hab, Ne.symm hwn.1, Ne.symm hwn.2]

theorem page [Fintype V] {E : Finset (Finset V)} {K : Finset V} {a b : V}
    (hab : a ≠ b) (ha : a ∈ K) (hb : b ∈ K) (hn : ¬ hidden E K {a,b}) :
    ∃ w ∉ K, ({a,b,w} : Finset V) ∈ tri E := by
  classical
  unfold hidden at hn
  push Not at hn
  obtain ⟨t,ht,hsub,hnot⟩ := hn
  obtain ⟨w,_,_,_,rfl⟩ := triangle_on (mem_tri.mp ht).1 hab hsub
  exact ⟨w,fun hw => hnot (by simp [insert_subset_iff,ha,hb,hw]),ht⟩

theorem avoid_outside {K : Finset V} {R : Finset (Finset V)} {w a : V}
    (hR : ∀ e ∈ R, e ⊆ K) (hw : w ∉ K) :
    ({a,w} : Finset V) ∉ R := fun he => hw ((pair_sub.mp (hR _ he)).2)

theorem edges_inside {K : Finset V} {Q : Finset (Finset V)}
    (hQ : ∀ t ∈ Q, t ⊆ K) : ∀ e ∈ edges Q, e ⊆ K := by
  intro e he
  obtain ⟨t,ht,het⟩ := mem_biUnion.mp he
  exact (mem_powersetCard.mp het).1.trans (hQ t ht)

theorem edges_one {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    edges ({({a,b,c} : Finset V)} : Finset (Finset V)) = {{a,b},{a,c},{b,c}} := by
  ext e
  simp only [edges, mem_biUnion, mem_singleton, exists_eq_left, mem_insert]
  constructor
  · exact face_edges
  · rintro (rfl | rfl | rfl) <;>
      simp [mem_powersetCard, *]

theorem edges_two {s t : Finset V} :
    edges ({s,t} : Finset (Finset V)) = edges {s} ∪ edges {t} := by
  ext e
  simp [edges]

theorem edges_three {s t u : Finset V} :
    edges ({s,t,u} : Finset (Finset V)) = edges {s} ∪ edges {t,u} := by
  ext e
  simp [edges]

theorem missing_pair {D : Finset (Finset V)} {W : Finset V} {a b : V}
    (hW : W.powersetCard 2 ⊆ D) (hab : a ≠ b) (hn : ({a,b} : Finset V) ∉ D) :
    ¬ (a ∈ W ∧ b ∈ W) := fun h => hn (pair_mem hW hab h.1 h.2)

theorem partition_hit {s A B : Finset V} (hc : s.card = 3) (hs : s ⊆ A ∪ B) :
    ∃ e, e ⊆ s ∧ (e ∈ A.powersetCard 2 ∨ e ∈ B.powersetCard 2) := by
  by_cases ha : 2 ≤ (A ∩ s).card
  · obtain ⟨e,he,hec⟩ := exists_subset_card_eq ha
    exact ⟨e,he.trans inter_subset_right,Or.inl (mem_powersetCard.mpr
      ⟨he.trans inter_subset_left,hec⟩)⟩
  · have hb : 2 ≤ (s \ A).card := by rw [card_sdiff,hc]; omega
    obtain ⟨e,he,hec⟩ := exists_subset_card_eq hb
    refine ⟨e,he.trans sdiff_subset,Or.inr (mem_powersetCard.mpr ⟨?_,hec⟩)⟩
    intro x hx
    obtain ⟨hxs,hxn⟩ := mem_sdiff.mp (he hx)
    exact (mem_union.mp (hs hxs)).resolve_left hxn

theorem pair_edges {a b : V} (hab : a ≠ b) :
    ({a,b} : Finset V).powersetCard 2 = {{a,b}} := by
  ext e
  simp only [mem_powersetCard, mem_singleton]
  constructor
  · rintro ⟨hes,hec⟩
    exact eq_of_subset_of_card_le hes (by rw [card_pair hab, hec])
  · rintro rfl
    exact ⟨subset_refl _,card_pair hab⟩

theorem lost_by_hidden [Fintype V] {E R C : Finset (Finset V)} {K : Finset V}
    (hr : ∀ e ∈ R, e ∈ C ∨ hidden E K e)
    (hi : ∀ t ⊆ K, t.card = 3 → ∃ e ∈ C, e ⊆ t) :
    ∀ t ∈ tri E, t ∉ tri (E \ R) → ∃ e ∈ C, e ⊆ t := by
  intro t ht htn
  obtain ⟨e,hr',he⟩ := lost ht htn
  have hes := (mem_powersetCard.mp he).1
  rcases hr e hr' with h | h
  · exact ⟨e,h,hes⟩
  · exact hi t (h t ht hes) (mem_tri.mp ht).1

def Peels [Fintype V] (E : Finset (Finset V)) (K : Finset V) :=
  ∀ P : Finset (Finset V), pack E P → (P.card = 1 ∨ P.card = 2) →
    (∀ t ∈ P, t ⊆ K) → slack (E \ edges P) ∨ ∃ L, blocks (E \ edges P) L

theorem peel_four [Fintype V] {E : Finset (Finset V)} {x a b d : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxd : x ≠ d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hK : ({x,a,b,d} : Finset V).powersetCard 2 ⊆ E)
    (ha : hidden E {x,a,b,d} {x,a}) (hb : hidden E {x,a,b,d} {x,b})
    (hp : Peels E {x,a,b,d}) (hn : ¬ slack E) :
    ∀ e ∈ ({x,a,b,d} : Finset V).powersetCard 2, hidden E {x,a,b,d} e := by
  classical
  let K : Finset V := {x,a,b,d}
  let Q : Finset (Finset V) := {{x,a,b}}
  let R : Finset (Finset V) := {{x,a},{x,b},{a,b}}
  let C : Finset (Finset V) := {{a,b},{x,d}}
  let D := E \ R
  have hxaE : ({x,a} : Finset V) ∈ E := pair_mem hK hxa (by simp) (by simp)
  have hxbE : ({x,b} : Finset V) ∈ E := pair_mem hK hxb (by simp) (by simp)
  have hxdE : ({x,d} : Finset V) ∈ E := pair_mem hK hxd (by simp) (by simp)
  have habE : ({a,b} : Finset V) ∈ E := pair_mem hK hab (by simp) (by simp)
  have hadE : ({a,d} : Finset V) ∈ E := pair_mem hK had (by simp) (by simp)
  have hbdE : ({b,d} : Finset V) ∈ E := pair_mem hK hbd (by simp) (by simp)
  have htab := face hxa hxb hab hxaE hxbE habE
  have hq : pack E Q := pack_one htab
  have hr : R = edges Q := (edges_one hxa hxb hab).symm
  have hqK : ∀ t ∈ Q, t ⊆ K := by simp [Q,K,insert_subset_iff]
  have hc : C ⊆ E := by simp [C,insert_subset_iff,habE,hxdE]
  have hcc : C.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hlost : ∀ t ∈ tri E, t ∉ tri D → ∃ e ∈ C, e ⊆ t := by
    apply lost_by_hidden (K := K)
    · intro e he
      simp only [R, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inr ha
      · exact Or.inr hb
      · exact Or.inl (mem_insert_self _ _)
    · intro t ht htc
      have hi : t ⊆ ({a,b} : Finset V) ∪ {x,d} := by
        apply ht.trans
        simp [K]
      obtain ⟨e,he,he'⟩ := partition_hit htc hi
      rw [pair_edges hab, pair_edges hxd] at he'
      exact ⟨e,by simpa [C] using he',he⟩
  obtain ⟨L,hL⟩ := residual_blocks hn hq hr
    (by simpa [← hr] using hp Q hq (Or.inl (card_singleton _)) hqK)
    hc (by simpa [Q] using hcc) hlost
  -- An outside triangle on ab lets us add two triangles to the residual packing.
  have habH : hidden E K {a,b} := by
    by_contra hnab
    obtain ⟨w,hw,htw⟩ := page hab (by simp [K]) (by simp [K]) hnab
    have wx : w ≠ x := fun h => hw (h ▸ by simp [K])
    have wa : w ≠ a := fun h => hw (h ▸ by simp [K])
    have wb : w ≠ b := fun h => hw (h ▸ by simp [K])
    have wd : w ≠ d := fun h => hw (h ▸ by simp [K])
    have htx := face hxa hxd had hxaE hxdE hadE
    have hi : (({a,b,w} : Finset V) ∩ {x,a,d}).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,mem_insert,mem_singleton] at hu hv
      grind
    obtain ⟨hP,hPc⟩ := pack_two htw htx hi
    let F : Finset (Finset V) := {{b,w},{w,a},{a,d},{d,x}}
    apply hn
    refine upgrade hL (card_pair hab) (F := F) ?_ hP ?_ hc (by omega)
      (fun t ht ht' => Or.inl (hlost t ht ht'))
    · intro W hW
      have hWD := (hL.1 W hW).2
      have h₁ := missing_pair hWD hab (show ({a,b} : Finset V) ∉ D by simp [D,R])
      have h₂ := missing_pair hWD hxb (show ({x,b} : Finset V) ∉ D by simp [D,R])
      have h₃ := missing_pair hWD hxa (show ({x,a} : Finset V) ∉ D by simp [D,R])
      apply path_star
      all_goals simp only [pair_sub]; grind
    · intro e he hed
      rw [edges_two,edges_one hab wa.symm wb.symm,edges_one hxa hxd had] at he
      simp only [mem_union, mem_insert, mem_singleton] at he
      have hnr := (mem_sdiff.mp hed).2
      rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      all_goals first | (simp [F,Finset.pair_comm]; done) | exact (hnr (by simp [R])).elim
  -- A surviving outside triangle lets the residual cover supply one edge of a matching.
  have save : ∀ m, m ∈ K.powersetCard 2 → m ∉ R → hidden E K m := by
    intro m hm hmR
    by_contra hnm
    have ⟨hmK,hmc⟩ := mem_powersetCard.mp hm
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hmc
    obtain ⟨hu,hv⟩ := pair_sub.mp hmK
    obtain ⟨w,hw,htw⟩ := page huv hu hv hnm
    have help : ∀ e ∈ ({u,v,w} : Finset V).powersetCard 2, e ∈ D := by
      intro e he
      refine mem_sdiff.mpr ⟨(mem_tri.mp htw).2 he,?_⟩
      rcases face_edges he with rfl | rfl | rfl
      · exact hmR
      · exact avoid_outside (hr ▸ edges_inside hqK) hw
      · exact avoid_outside (hr ▸ edges_inside hqK) hw
    have hpage : ({u,v,w} : Finset V) ∈ tri D := mem_tri.mpr ⟨(mem_tri.mp htw).1,help⟩
    let n := K \ ({u,v} : Finset V)
    have hncard : n.card = 2 := by
      have hKcard : K.card = 4 := by simp [K,card_insert_of_notMem, *]
      rw [card_sdiff_of_subset hmK,hKcard,card_pair huv]
    have hnE : n ∈ E := hK (mem_powersetCard.mpr ⟨sdiff_subset,hncard⟩)
    apply hn
    refine upgrade hL (card_pair huv) (F := ∅) (fun _ _ => ⟨x,x,x,by simp⟩)
      hq ?_ (C := {n}) (by simpa) (by simp [Q]) ?_
    · intro e he hed
      exact ((mem_sdiff.mp hed).2 (hr ▸ he)).elim
    · intro t ht htn
      have htK : t ⊆ K := by
        obtain ⟨e,he,het⟩ := lost ht htn
        have hes := (mem_powersetCard.mp het).1
        simp only [R, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ha t ht hes
        · exact hb t ht hes
        · exact habH t ht hes
      have hs : t ⊆ ({u,v} : Finset V) ∪ n := by
        intro z hz
        by_cases hz' : z ∈ ({u,v} : Finset V)
        · exact mem_union_left _ hz'
        · exact mem_union_right _ (mem_sdiff.mpr ⟨htK hz,hz'⟩)
      obtain ⟨e,hes,he⟩ := partition_hit (mem_tri.mp ht).1 hs
      rcases he with he | he
      · rw [pair_edges huv,mem_singleton] at he
        exact Or.inr ⟨⟨_,hpage,pair_sub.mpr ⟨by simp,by simp⟩⟩,he ▸ hes⟩
      · have hen := eq_of_subset_of_card_le (mem_powersetCard.mp he).1
          (by rw [hncard,(mem_powersetCard.mp he).2])
        exact Or.inl ⟨n,mem_singleton_self _,hen ▸ hes⟩
  intro e he
  by_cases heR : e ∈ R
  · simp only [R,mem_insert,mem_singleton] at heR
    rcases heR with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact habH
  · exact save e he heR

theorem peel_five [Fintype V] {E : Finset (Finset V)} {x a b c d : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hK : ({x,a,b,c,d} : Finset V).powersetCard 2 ⊆ E)
    (ha : hidden E {x,a,b,c,d} {x,a}) (hb : hidden E {x,a,b,c,d} {x,b})
    (hp : Peels E {x,a,b,c,d}) (hn : ¬ slack E) :
    hidden E {x,a,b,c,d} {x,c} ∧ hidden E {x,a,b,c,d} {a,b} := by
  classical
  let K : Finset V := {x,a,b,c,d}
  let Q : Finset (Finset V) := {{x,a,b},{x,c,d}}
  let R : Finset (Finset V) := {{x,a},{x,b},{a,b}} ∪ {{x,c},{x,d},{c,d}}
  let C : Finset (Finset V) := {{a,b},{c,d},{x,c},{x,d}}
  let D := E \ R
  have hxaE : ({x,a} : Finset V) ∈ E := pair_mem hK hxa (by simp) (by simp)
  have hxbE : ({x,b} : Finset V) ∈ E := pair_mem hK hxb (by simp) (by simp)
  have hxcE : ({x,c} : Finset V) ∈ E := pair_mem hK hxc (by simp) (by simp)
  have hxdE : ({x,d} : Finset V) ∈ E := pair_mem hK hxd (by simp) (by simp)
  have habE : ({a,b} : Finset V) ∈ E := pair_mem hK hab (by simp) (by simp)
  have hacE : ({a,c} : Finset V) ∈ E := pair_mem hK hac (by simp) (by simp)
  have hadE : ({a,d} : Finset V) ∈ E := pair_mem hK had (by simp) (by simp)
  have hbdE : ({b,d} : Finset V) ∈ E := pair_mem hK hbd (by simp) (by simp)
  have hcdE : ({c,d} : Finset V) ∈ E := pair_mem hK hcd (by simp) (by simp)
  have htab := face hxa hxb hab hxaE hxbE habE
  have htcd := face hxc hxd hcd hxcE hxdE hcdE
  have hi : (({x,a,b} : Finset V) ∩ {x,c,d}).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    simp only [mem_inter,mem_insert,mem_singleton] at hu hv
    grind
  obtain ⟨hq,hqc⟩ := pack_two htab htcd hi
  have hr : R = edges Q := by
    dsimp only [Q]
    rw [edges_two,edges_one hxa hxb hab,edges_one hxc hxd hcd]
  have hqK : ∀ t ∈ Q, t ⊆ K := by
    intro t ht
    simp only [Q,mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [K,insert_subset_iff]
  have hc : C ⊆ E := by simp [C,insert_subset_iff,habE,hcdE,hxcE,hxdE]
  have hcc : C.card ≤ 4 := by
    have h₁ := card_insert_le ({a,b} : Finset V) ({{c,d},{x,c},{x,d}} : Finset (Finset V))
    have h₂ := card_insert_le ({c,d} : Finset V) ({{x,c},{x,d}} : Finset (Finset V))
    have h₃ := card_insert_le ({x,c} : Finset V) ({{x,d}} : Finset (Finset V))
    simp only [card_singleton] at h₃
    change ({{a,b},{c,d},{x,c},{x,d}} : Finset (Finset V)).card ≤ 4
    omega
  have hlost : ∀ t ∈ tri E, t ∉ tri D → ∃ e ∈ C, e ⊆ t := by
    apply lost_by_hidden (K := K)
    · intro e he
      simp only [R,mem_union,mem_insert,mem_singleton] at he
      rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact Or.inr ha
      · exact Or.inr hb
      all_goals exact Or.inl (by simp [C])
    · intro t ht htc
      have hs : t ⊆ ({a,b} : Finset V) ∪ {x,c,d} := ht.trans (by simp [K,insert_subset_iff])
      obtain ⟨e,he,he'⟩ := partition_hit htc hs
      refine ⟨e,?_,he⟩
      rcases he' with he' | he'
      · rw [pair_edges hab,mem_singleton] at he'
        subst e
        exact mem_insert_self _ _
      · rcases face_edges he' with rfl | rfl | rfl <;> simp [C]
  obtain ⟨L,hL⟩ := residual_blocks hn hq hr
    (by simpa [← hr] using hp Q hq (Or.inr hqc) hqK)
    hc (by omega) hlost
  have hmiss {u v : V} (huv : u ≠ v) (huvR : ({u,v} : Finset V) ∈ R)
      (W : Finset V) (hW : W ∈ L) : ¬ (u ∈ W ∧ v ∈ W) :=
    missing_pair (hL.1 W hW).2 huv (fun h => (mem_sdiff.mp h).2 huvR)
  have Wne {w u : V} (hw : w ∉ K) (hu : u ∈ K) : w ≠ u := fun h => hw (h ▸ hu)
  -- Each outside triangle permits three new triangles. The surviving edges form a path.
  constructor
  · by_contra hnx
    obtain ⟨w,hw,htw⟩ := page hxc (by simp) (by simp) hnx
    have wx := Wne hw (u := x) (by simp [K])
    have wa := Wne hw (u := a) (by simp [K])
    have wb := Wne hw (u := b) (by simp [K])
    have wc := Wne hw (u := c) (by simp [K])
    have wd := Wne hw (u := d) (by simp [K])
    have hfac := face hac had hcd hacE hadE hcdE
    have h₁ : (({x,a,b} : Finset V) ∩ {x,c,w}).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,mem_insert,mem_singleton] at hu hv
      grind
    have h₂ : (({x,a,b} : Finset V) ∩ {a,c,d}).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,mem_insert,mem_singleton] at hu hv
      grind
    have h₃ : (({x,c,w} : Finset V) ∩ {a,c,d}).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,mem_insert,mem_singleton] at hu hv
      grind
    obtain ⟨hP,hPc⟩ := pack_three htab htw hfac h₁ h₂ h₃
    let F : Finset (Finset V) := {{x,w},{w,c},{c,a},{a,d}}
    apply hn
    refine upgrade hL (card_pair hab) (F := F) ?_ hP ?_ hc (by omega)
      (fun t ht ht' => Or.inl (hlost t ht ht'))
    · intro W hW
      have hxam := hmiss hxa (by simp [R]) W hW
      have hxcm := hmiss hxc (by simp [R]) W hW
      have hcdm := hmiss hcd (by simp [R]) W hW
      apply path_star
      all_goals simp only [pair_sub]; grind
    · intro e he hed
      rw [edges_three,edges_two,edges_one hxa hxb hab,edges_one hxc wx.symm wc.symm,
        edges_one hac had hcd] at he
      simp only [mem_union,mem_insert,mem_singleton] at he
      have hnr := (mem_sdiff.mp hed).2
      rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)
      all_goals first | (simp [F,Finset.pair_comm]; done) | exact (hnr (by simp [R])).elim
  · by_contra hnb
    obtain ⟨w,hw,htw⟩ := page hab (by simp) (by simp) hnb
    have wx := Wne hw (u := x) (by simp [K])
    have wa := Wne hw (u := a) (by simp [K])
    have wb := Wne hw (u := b) (by simp [K])
    have wc := Wne hw (u := c) (by simp [K])
    have wd := Wne hw (u := d) (by simp [K])
    have htac := face hxa hxc hac hxaE hxcE hacE
    have htbd := face hxb hxd hbd hxbE hxdE hbdE
    have h₁ : (({a,b,w} : Finset V) ∩ {x,a,c}).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,mem_insert,mem_singleton] at hu hv
      grind
    have h₂ : (({a,b,w} : Finset V) ∩ {x,b,d}).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,mem_insert,mem_singleton] at hu hv
      grind
    have h₃ : (({x,a,c} : Finset V) ∩ {x,b,d}).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      simp only [mem_inter,mem_insert,mem_singleton] at hu hv
      grind
    obtain ⟨hP,hPc⟩ := pack_three htw htac htbd h₁ h₂ h₃
    let F : Finset (Finset V) := {{c,a},{a,w},{w,b},{b,d}}
    apply hn
    refine upgrade hL (card_pair hab) (F := F) ?_ hP ?_ hc (by omega)
      (fun t ht ht' => Or.inl (hlost t ht ht'))
    · intro W hW
      have habm := hmiss hab (by simp [R]) W hW
      apply path_star
      all_goals simp only [pair_sub]; grind
    · intro e he hed
      rw [edges_three,edges_two,edges_one hab wa.symm wb.symm,edges_one hxa hxc hac,
        edges_one hxb hxd hbd] at he
      simp only [mem_union,mem_insert,mem_singleton] at he
      have hnr := (mem_sdiff.mp hed).2
      rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)
      all_goals first | (simp [F,Finset.pair_comm]; done) | exact (hnr (by simp [R])).elim

theorem edge_at {e : Finset V} {x : V} (he : e.card = 2) (hx : x ∈ e) :
    ∃ a, x ≠ a ∧ e = {x,a} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,Finset.pair_comm _ _⟩

theorem rem_three {K : Finset V} {x a b : V}
    (hx : x ∈ K) (ha : a ∈ K) (hb : b ∈ K) :
    K = {x,a,b} ∪ (K \ {x,a,b}) := by
  ext v
  have hs : ({x,a,b} : Finset V) ⊆ K := by simp [insert_subset_iff,hx,ha,hb]
  simp only [mem_union, mem_sdiff]
  constructor
  · exact fun h => if hm : v ∈ ({x,a,b} : Finset V) then Or.inl hm else Or.inr ⟨h,hm⟩
  · exact fun h => h.elim (fun hm => hs hm) And.left

theorem four_order {K : Finset V} {x a b : V}
    (hK : K.card = 4) (hx : x ∈ K) (ha : a ∈ K) (hb : b ∈ K)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    ∃ d, x ≠ d ∧ a ≠ d ∧ b ≠ d ∧ K = {x,a,b,d} := by
  have hs : ({x,a,b} : Finset V) ⊆ K := by simp [insert_subset_iff,hx,ha,hb]
  have hc : ({x,a,b} : Finset V).card = 3 := by simp [card_insert_of_notMem,hxa,hxb,hab]
  have hrest : (K \ {x,a,b}).card = 1 := by rw [card_sdiff_of_subset hs,hK,hc]
  obtain ⟨d,hd⟩ := card_eq_one.mp hrest
  have hd' : d ∈ K \ {x,a,b} := by simp [hd]
  have hdn := (mem_sdiff.mp hd').2
  simp only [mem_insert,mem_singleton,not_or] at hdn
  refine ⟨d,(Ne.symm hdn.1),(Ne.symm hdn.2.1),(Ne.symm hdn.2.2),?_⟩
  rw [rem_three hx ha hb, hd]
  ext v
  simp only [mem_union,mem_insert,mem_singleton]
  grind

theorem five_order {K : Finset V} {x a b : V}
    (hK : K.card = 5) (hx : x ∈ K) (ha : a ∈ K) (hb : b ∈ K)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    ∃ c d, x ≠ c ∧ x ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      K = {x,a,b,c,d} := by
  have hs : ({x,a,b} : Finset V) ⊆ K := by simp [insert_subset_iff,hx,ha,hb]
  have hc : ({x,a,b} : Finset V).card = 3 := by simp [card_insert_of_notMem,hxa,hxb,hab]
  have hrest : (K \ {x,a,b}).card = 2 := by rw [card_sdiff_of_subset hs,hK,hc]
  obtain ⟨c,d,hcd,hcd'⟩ := card_eq_two.mp hrest
  have hc' : c ∈ K \ {x,a,b} := by simp [hcd']
  have hd' : d ∈ K \ {x,a,b} := by simp [hcd']
  have hcn := (mem_sdiff.mp hc').2
  have hdn := (mem_sdiff.mp hd').2
  simp only [mem_insert,mem_singleton,not_or] at hcn hdn
  refine ⟨c,d,(Ne.symm hcn.1),(Ne.symm hdn.1),(Ne.symm hcn.2.1),(Ne.symm hdn.2.1),
    (Ne.symm hcn.2.2),(Ne.symm hdn.2.2),hcd,?_⟩
  rw [rem_three hx ha hb, hcd']
  ext v
  simp only [mem_union,mem_insert,mem_singleton]
  grind

theorem clique_hidden [Fintype V] {E : Finset (Finset V)} {K : Finset V}
    (hk : K.card = 4 ∨ K.card = 5) (hKE : K.powersetCard 2 ⊆ E)
    (hp : Peels E K) (hn : ¬ slack E)
    {x a b : V} (hx : x ∈ K) (ha : a ∈ K) (hb : b ∈ K)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hA : hidden E K {x,a}) (hB : hidden E K {x,b}) :
    ∀ e ∈ K.powersetCard 2, hidden E K e := by
  rcases hk with hk | hk
  · obtain ⟨d,hxd,had,hbd,rfl⟩ := four_order hk hx ha hb hxa hxb hab
    exact peel_four hxa hxb hxd hab had hbd hKE hA hB hp hn
  · have spokes : ∀ v ∈ K, v ≠ x → hidden E K {x,v} := by
      intro v hv hvx
      obtain ⟨c,d,hxc,hxd,hac,had,hbc,hbd,hcd,rfl⟩ := five_order hk hx ha hb hxa hxb hab
      have hswap : ({x,a,b,c,d} : Finset V) = {x,a,b,d,c} := by
        rw [Finset.pair_comm c d]
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact (hvx rfl).elim
      · exact hA
      · exact hB
      · exact (peel_five hxa hxb hxc hxd hab hac had hbc hbd hcd hKE hA hB hp hn).1
      · rw [hswap] at hKE hA hB hp ⊢
        exact (peel_five hxa hxb hxd hxc hab had hac hbd hbc hcd.symm hKE hA hB hp hn).1
    intro e he
    obtain ⟨heK,hec⟩ := mem_powersetCard.mp he
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hec
    obtain ⟨hu,hv⟩ := pair_sub.mp heK
    by_cases hux : u = x
    · subst u
      exact spokes v hv huv.symm
    by_cases hvx : v = x
    · subst v
      rw [Finset.pair_comm]
      exact spokes u hu hux
    obtain ⟨c,d,hxc,hxd,huc,hud,hvc,hvd,hcd,rfl⟩ := five_order hk hx hu hv (Ne.symm hux) (Ne.symm hvx) huv
    exact (peel_five (Ne.symm hux) (Ne.symm hvx) hxc hxd huv huc hud hvc hvd hcd hKE
      (spokes u hu hux) (spokes v hv hvx) hp hn).2

end Conjectures.Erdos

theorem Conjectures.Erdos.TuzaUnexposedCliquePeeling : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (K : Finset V),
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
    let detached := fun (D : Finset (Finset V)) (K : Finset V) =>
      K.powersetCard 2 ⊆ D ∧ (∀ t ∈ tri D, 2 ≤ (t ∩ K).card → t ⊆ K)
    let internalEdge := fun (D : Finset (Finset V)) (K e : Finset V) =>
      e ∈ K.powersetCard 2 ∧ (∀ t ∈ tri D, e ⊆ t → t ⊆ K)
    let adjacent := fun (D : Finset (Finset V)) (K : Finset V) =>
      ∃ e f : Finset V, e ≠ f ∧ (e ∩ f).Nonempty ∧ internalEdge D K e ∧ internalEdge D K f
    (∀ e ∈ E, e.card = 2) →
    (K.card = 4 ∨ K.card = 5) → K.powersetCard 2 ⊆ E → adjacent E K →
    (∀ P : Finset (Finset V), pack E P → (P.card = 1 ∨ P.card = 2) →
      (∀ t ∈ P, t ⊆ K) → good (E \ P.biUnion (fun t => t.powersetCard 2))) →
    slack E ∨ detached E K) := by
  classical
  intro V _ _ E K
  dsimp only
  intro _ hsize hKE had hp
  change Conjectures.Erdos.Peels E K at hp
  change Conjectures.Erdos.slack E ∨
    (K.powersetCard 2 ⊆ E ∧ ∀ t ∈ Conjectures.Erdos.tri E, 2 ≤ (t ∩ K).card → t ⊆ K)
  by_cases hs : Conjectures.Erdos.slack E
  · exact Or.inl hs
  · right
    refine ⟨hKE, ?_⟩
    obtain ⟨e,f,hef,⟨x,hx⟩,⟨he,heh⟩,⟨hf,hfh⟩⟩ := had
    obtain ⟨hxe,hxf⟩ := Finset.mem_inter.mp hx
    obtain ⟨heK,hec⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨hfK,hfc⟩ := Finset.mem_powersetCard.mp hf
    have hxK := heK hxe
    obtain ⟨a,hxa,rfl⟩ := Conjectures.Erdos.edge_at hec hxe
    obtain ⟨b,hxb,rfl⟩ := Conjectures.Erdos.edge_at hfc hxf
    have haK : a ∈ K := heK (by simp)
    have hbK : b ∈ K := hfK (by simp)
    have hab : a ≠ b := fun h => hef (by rw [h])
    have hall := Conjectures.Erdos.clique_hidden hsize hKE hp hs hxK haK hbK hxa hxb hab heh hfh
    intro t ht hc
    obtain ⟨g,hg,hgc⟩ := Finset.exists_subset_card_eq hc
    exact hall g (Finset.mem_powersetCard.mpr ⟨hg.trans Finset.inter_subset_right,hgc⟩)
      t ht (hg.trans Finset.inter_subset_left)


