import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Conjectures.Erdos
open Finset
open scoped BigOperators

private abbrev Edges (V : Type) := Finset (Finset V)

variable {V : Type} [DecidableEq V]

private def Triangle (D : Edges V) (t : Finset V) : Prop :=
  t.card = 3 ∧ t.powersetCard 2 ⊆ D

private def triangles [Fintype V] (D : Edges V) : Edges V :=
  ((univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)

private theorem mem_triangles [Fintype V] {D : Edges V} {t : Finset V} :
    t ∈ triangles D ↔ Triangle D t := by
  simp [triangles,Triangle,mem_filter,mem_powersetCard,and_comm]

private def Many [Fintype V] (E : Edges V) : Prop :=
  ∀ e ∈ E, 2 ≤ ((triangles E).filter (fun t => e ⊆ t)).card

private def Packing (D P : Edges V) : Prop :=
  (∀ t ∈ P, Triangle D t) ∧ (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)

private def Coverage (D B : Edges V) : Prop :=
  B ⊆ D ∧ ∀ t, Triangle D t → ∃ e ∈ B, e ⊆ t

private def Slack (D : Edges V) : Prop :=
  ∃ P B, Packing D P ∧ Coverage D B ∧ B.card + 1 ≤ 2 * P.card

private def Blocks (D L : Edges V) : Prop :=
  (∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D) ∧
  (∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1) ∧
  (∀ t, Triangle D t → ∃ K ∈ L, t ⊆ K)

private def Bad (D : Edges V) : Prop :=
  ∃ K : Finset V, K.card = 4 ∧ K.powersetCard 2 ⊆ D ∧
    ∃ e f : Finset V, e ≠ f ∧ (e ∩ f).Nonempty ∧
    (e ∈ K.powersetCard 2 ∧ ∀ t, Triangle D t → e ⊆ t → t ⊆ K) ∧
    (f ∈ K.powersetCard 2 ∧ ∀ t, Triangle D t → f ⊆ t → t ⊆ K)

private def support (D : Edges V) : Finset V := D.biUnion id

private def links (D : Edges V) (v : V) : Edges V :=
  D.filter (fun e => v ∉ e ∧ ∀ x ∈ e, ({v, x} : Finset V) ∈ D)

private def Residual (E M : Edges V) (v : V) : Edges V :=
  E.filter (fun e => e ∉ M ∧ ¬(v ∈ e ∧ (e ∩ support M).Nonempty))

private def spokes (v : V) (C : Finset V) : Edges V :=
  C.image (fun x => {v, x})

private theorem pair_sub {a b : V} {s : Finset V} :
    ({a,b} : Finset V) ⊆ s ↔ a ∈ s ∧ b ∈ s := by simp [insert_subset_iff]

private theorem triple_sub {a b c : V} {s : Finset V} :
    ({a,b,c} : Finset V) ⊆ s ↔ a ∈ s ∧ b ∈ s ∧ c ∈ s := by simp [insert_subset_iff]

private theorem pair_comm (a b : V) : ({a,b} : Finset V) = {b,a} := by
  ext x
  simp [or_comm]

private theorem pair_in {a b : V} {s : Finset V} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    ({a,b} : Finset V) ∈ s.powersetCard 2 :=
  mem_powersetCard.mpr ⟨pair_sub.mpr ⟨ha,hb⟩, card_pair hab⟩

private theorem overlap {s t : Finset V} :
    (s ∩ t).card ≤ 1 ↔ ¬ ∃ e ∈ s.powersetCard 2, e ⊆ t := by
  rw [not_exists]
  constructor
  · intro h e ⟨he,hsub⟩
    have hle := card_le_card (subset_inter (mem_powersetCard.mp he).1 hsub)
    rw [(mem_powersetCard.mp he).2] at hle
    omega
  · intro h
    by_contra! hh
    obtain ⟨e, he, hc⟩ := exists_subset_card_eq (s := s ∩ t) (n := 2) (by omega)
    exact h e ⟨mem_powersetCard.mpr ⟨he.trans inter_subset_left, hc⟩, he.trans inter_subset_right⟩

omit [DecidableEq V] in
private theorem triangle_edge {D : Edges V} {t : Finset V} (ht : Triangle D t)
    {e : Finset V} (he : e.card = 2) (hes : e ⊆ t) : e ∈ D :=
  ht.2 (mem_powersetCard.mpr ⟨hes, he⟩)

private theorem pair_edge {D : Edges V} {t : Finset V} (ht : Triangle D t)
    {a b : V} (hab : a ≠ b) (ha : a ∈ t) (hb : b ∈ t) : ({a,b} : Finset V) ∈ D :=
  ht.2 (pair_in hab ha hb)

private theorem triple_edges {a b c : V} {e : Finset V} (he : e.card = 2)
    (hs : e ⊆ ({a,b,c} : Finset V)) : e = {a,b} ∨ e = {a,c} ∨ e = {b,c} := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he
  have hx := pair_sub.mp hs
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with ⟨hx,hy⟩
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | contradiction | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl) | exact Or.inl (pair_comm _ _) |
      exact Or.inr (Or.inl (pair_comm _ _)) | exact Or.inr (Or.inr (pair_comm _ _))

private theorem triangle_triple {D : Edges V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : ({a,b} : Finset V) ∈ D) (h₂ : ({a,c} : Finset V) ∈ D)
    (h₃ : ({b,c} : Finset V) ∈ D) : Triangle D {a,b,c} := by
  refine ⟨card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩, ?_⟩
  intro e he
  rcases triple_edges (mem_powersetCard.mp he).2 (mem_powersetCard.mp he).1 with rfl | rfl | rfl
  · exact h₁
  · exact h₂
  · exact h₃

private theorem extend_edge {t : Finset V} (ht : t.card = 3) {a b : V}
    (hab : a ≠ b) (ha : a ∈ t) (hb : b ∈ t) :
    ∃ c ∈ t, c ≠ a ∧ c ≠ b ∧ t = {a,b,c} := by
  let e : Finset V := {a,b}
  have hes : e ⊆ t := pair_sub.mpr ⟨ha,hb⟩
  have hc : (t \ e).card = 1 := by rw [card_sdiff_of_subset hes, ht, card_pair hab]
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (t \ e).card by omega)
  have hz := mem_sdiff.mp hc
  have hca : c ≠ a := by intro h; exact hz.2 (by simp [e,h])
  have hcb : c ≠ b := by intro h; exact hz.2 (by simp [e,h])
  refine ⟨c,hz.1,hca,hcb, (eq_of_subset_of_card_le (triple_sub.mpr ⟨ha,hb,hz.1⟩) ?_).symm⟩
  rw [ht, card_eq_three.mpr ⟨a,b,c,hab,hca.symm,hcb.symm,rfl⟩]

omit [DecidableEq V] in
private theorem subset_clique_triangle {K t : Finset V} (ht : t.card = 3) (hs : t ⊆ K) :
    Triangle (K.powersetCard 2) t :=
  ⟨ht, fun _ he => mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp he).1.trans hs, (mem_powersetCard.mp he).2⟩⟩

omit [DecidableEq V] in
private theorem triangle_mono {D E : Edges V} (h : D ⊆ E) {t : Finset V}
    (ht : Triangle D t) : Triangle E t := ⟨ht.1, ht.2.trans h⟩

private theorem two_in {s : Finset V} (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hs
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp ht
  exact ⟨a,hts (by simp),b,hts (by simp),hab⟩

-- Inside a clique, the forbidden edges that can occur are contained in a two-edge star.
private theorem local_pack (K : Finset V) (F : Edges V)
    (hK : K.card = 4 ∨ K.card = 5) {a b c : V} (ha : a ∈ K)
    (hFc : ∀ e ∈ F, e.card = 2)
    (hF : ∀ e ∈ F, e ⊆ K → e = {a,b} ∨ e = {a,c}) :
    ∃ P : Edges V, P.card = K.card - 3 ∧ (∀ t ∈ P, t ⊆ K ∧ t.card = 3) ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ P, ∀ e ∈ F, ¬ e ⊆ t) := by
  rcases hK with hK | hK
  · let t := K.erase a
    have ht : t ⊆ K := erase_subset _ _
    have htc : t.card = 3 := by simp [t, card_erase_of_mem ha, hK]
    refine ⟨{t}, by simp [hK], ?_, ?_, ?_⟩
    · simpa using And.intro ht htc
    · simp
    · intro u hu e he hs
      rw [mem_singleton] at hu
      subst u
      have h := hF e he (hs.trans ht)
      have hne : a ∉ t := notMem_erase _ _
      rcases h with rfl | rfl <;> exact hne (hs (by simp))
  · let s := K \ ({a,b,c} : Finset V)
    have hs : 2 ≤ s.card := by
      dsimp [s]
      have h := card_sdiff_add_card_inter K ({a,b,c} : Finset V)
      have hc := card_le_card (inter_subset_right (s₁ := K) (s₂ := ({a,b,c} : Finset V)))
      have hb := card_insert_le (s := ({b,c} : Finset V)) (a := a)
      have hp : ({b,c} : Finset V).card ≤ 2 := card_le_two
      omega
    obtain ⟨d,hd,e,he,hde⟩ := two_in hs
    obtain ⟨hdK,hdout⟩ := mem_sdiff.mp hd
    obtain ⟨heK,heout⟩ := mem_sdiff.mp he
    simp only [mem_insert, mem_singleton, not_or] at hdout heout
    let r := K \ ({a,d,e} : Finset V)
    have hr : r.card = 2 := by
      rw [card_sdiff_of_subset (triple_sub.mpr ⟨ha,hdK,heK⟩), hK,
        card_eq_three.mpr ⟨a,d,e,(Ne.symm hdout.1),(Ne.symm heout.1),hde,rfl⟩]
    obtain ⟨p,q,hpq,hrpq⟩ := card_eq_two.mp hr
    have hpr : p ∈ r := by simp [hrpq]
    have hqr : q ∈ r := by simp [hrpq]
    obtain ⟨hpK,hpout⟩ := mem_sdiff.mp hpr
    obtain ⟨hqK,hqout⟩ := mem_sdiff.mp hqr
    simp only [mem_insert, mem_singleton, not_or] at hpout hqout
    let t : Finset V := {a,d,e}
    let u : Finset V := {p,q,d}
    have ht : t ⊆ K := triple_sub.mpr ⟨ha,hdK,heK⟩
    have hu : u ⊆ K := triple_sub.mpr ⟨hpK,hqK,hdK⟩
    have hat : a ∈ t := by simp [t]
    have hau : a ∉ u := by simp [u,(Ne.symm hpout.1),(Ne.symm hqout.1),(Ne.symm hdout.1)]
    have htu : t ≠ u := fun h => hau (h ▸ hat)
    have hint : t ∩ u ⊆ ({d} : Finset V) := by
      intro x hx
      simp only [t,u,mem_inter,mem_insert,mem_singleton] at hx
      rcases hx with ⟨rfl | rfl | rfl, hx⟩
      · exact (hau (by simpa [u] using hx)).elim
      · simp
      · rcases hx with h | h | h
        · exact (hpout.2.2 h.symm).elim
        · exact (hqout.2.2 h.symm).elim
        · exact (hde h.symm).elim
    have hle : (t ∩ u).card ≤ 1 := by simpa using card_le_card hint
    refine ⟨{t,u}, by rw [card_pair htu,hK], ?_, ?_, ?_⟩
    · intro w hw
      rcases (show w = t ∨ w = u by simpa using hw) with rfl | rfl
      · exact ⟨ht,card_eq_three.mpr ⟨a,d,e,(Ne.symm hdout.1),(Ne.symm heout.1),hde,rfl⟩⟩
      · exact ⟨hu,card_eq_three.mpr ⟨p,q,d,hpq,hpout.2.1,hqout.2.1,rfl⟩⟩
    · intro w hw w' hw' hne
      simp only [mem_insert,mem_singleton] at hw hw'
      rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
      · contradiction
      · exact hle
      · simpa [inter_comm] using hle
      · contradiction
    · intro w hw f hf hsub
      rcases (show w = t ∨ w = u by simpa using hw) with rfl | rfl
      · have hf2 := hFc f hf
        rcases hF f hf (hsub.trans ht) with rfl | rfl
        · have hba : b ≠ a := by intro h; subst b; simp at hf2
          have hb : b ∈ t := (pair_sub.mp hsub).2
          simp [t,hba,Ne.symm hdout.2.1,Ne.symm heout.2.1] at hb
        · have hca : c ≠ a := by intro h; subst c; simp at hf2
          have hc : c ∈ t := (pair_sub.mp hsub).2
          simp [t,hca,Ne.symm hdout.2.2,Ne.symm heout.2.2] at hc
      · rcases hF f hf (hsub.trans hu) with rfl | rfl <;> exact hau (hsub (by simp))

-- The two sides of the partition cover every triangle and can put any designated edge on one side.
private theorem local_cover (K : Finset V) {g : Finset V}
    (hK : K.card = 4 ∨ K.card = 5) (hg : g ∈ K.powersetCard 2) :
    ∃ B : Edges V, B ⊆ K.powersetCard 2 ∧ B.card ≤ 2 * (K.card - 3) ∧ g ∈ B ∧
      ∀ t ⊆ K, t.card = 3 → ∃ e ∈ B, e ⊆ t := by
  obtain ⟨hgK,hg2⟩ := mem_powersetCard.mp hg
  let r := K \ g
  let B := insert g (r.powersetCard 2)
  have hrK : r ⊆ K := sdiff_subset
  have hr : r.card = K.card - 2 := by rw [card_sdiff_of_subset hgK,hg2]
  have hB : B ⊆ K.powersetCard 2 := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact hg
    · exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans hrK,(mem_powersetCard.mp he).2⟩
  refine ⟨B,hB,?_,mem_insert_self _ _,?_⟩
  · have h := card_insert_le (a := g) (s := r.powersetCard 2)
    rw [card_powersetCard,hr] at h
    rcases hK with hK | hK <;> rw [hK] at h ⊢ <;> exact h
  · intro t ht ht3
    by_cases hgt : g ⊆ t
    · exact ⟨g,mem_insert_self _ _,hgt⟩
    · have htg : (t ∩ g).card ≤ 1 := by
        by_contra! h
        have heq : t ∩ g = g := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hgt (heq ▸ inter_subset_left)
      have hcard := card_sdiff_add_card_inter t g
      obtain ⟨e,he,he2⟩ := exists_subset_card_eq (s := t \ g) (n := 2) (by omega)
      have her : e ⊆ r := by
        intro x hx
        obtain ⟨hxt,hxg⟩ := mem_sdiff.mp (he hx)
        exact mem_sdiff.mpr ⟨ht hxt,hxg⟩
      exact ⟨e,mem_insert_of_mem (mem_powersetCard.mpr ⟨her,he2⟩),he.trans sdiff_subset⟩

private theorem residual_construction {D L : Edges V} (hL : Blocks D L)
    (F Q : Edges V) (hF2 : ∀ e ∈ F, e.card = 2) (hQ2 : ∀ e ∈ Q, e.card = 2)
    (hF : ∀ K ∈ L, ∃ a ∈ K, ∃ b c : V, ∀ e ∈ F, e ⊆ K → e = {a,b} ∨ e = {a,c})
    (hQ : ∀ K ∈ L, ∀ e ∈ Q, ∀ f ∈ Q, e ⊆ K → f ⊆ K → e = f) :
    ∃ P B : Edges V, Packing D P ∧ Coverage D B ∧ B.card ≤ 2 * P.card ∧
      (∀ t ∈ P, ∀ e ∈ F, ¬ e ⊆ t) ∧
      (∀ e ∈ Q, (∃ K ∈ L, e ⊆ K) → e ∈ B) := by
  classical
  have hpick (K : Finset V) (hKL : K ∈ L) :
      ∃ P : Edges V, P.card = K.card - 3 ∧ (∀ t ∈ P, t ⊆ K ∧ t.card = 3) ∧
        (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
        (∀ t ∈ P, ∀ e ∈ F, ¬ e ⊆ t) := by
    obtain ⟨a,ha,b,c,h⟩ := hF K hKL
    exact local_pack K F (hL.1 K hKL).1 ha hF2 h
  have bpick (K : Finset V) (hKL : K ∈ L) :
      ∃ B : Edges V, B ⊆ K.powersetCard 2 ∧ B.card ≤ 2 * (K.card - 3) ∧
        (∀ e ∈ Q, e ⊆ K → e ∈ B) ∧
        (∀ t ⊆ K, t.card = 3 → ∃ e ∈ B, e ⊆ t) := by
    have hK := (hL.1 K hKL).1
    by_cases hex : ∃ e ∈ Q, e ⊆ K
    · obtain ⟨g,hgQ,hgK⟩ := hex
      obtain ⟨B,hB,hBc,hgB,hcover⟩ := local_cover K hK (mem_powersetCard.mpr ⟨hgK,hQ2 g hgQ⟩)
      exact ⟨B,hB,hBc,fun e he hes => hQ K hKL g hgQ e he hgK hes ▸ hgB,hcover⟩
    · obtain ⟨g,hgK,hg2⟩ := exists_subset_card_eq (s := K) (n := 2) (by omega)
      obtain ⟨B,hB,hBc,_,hcover⟩ := local_cover K hK (mem_powersetCard.mpr ⟨hgK,hg2⟩)
      exact ⟨B,hB,hBc,fun e he hes => (hex ⟨e,he,hes⟩).elim,hcover⟩
  let P (K : Finset V) := if h : K ∈ L then (hpick K h).choose else ∅
  let B (K : Finset V) := if h : K ∈ L then (bpick K h).choose else ∅
  have hP (K : Finset V) (hK : K ∈ L) :
      (P K).card = K.card - 3 ∧ (∀ t ∈ P K, t ⊆ K ∧ t.card = 3) ∧
      (∀ t ∈ P K, ∀ u ∈ P K, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ P K, ∀ e ∈ F, ¬ e ⊆ t) := by
    simpa [P,hK] using (hpick K hK).choose_spec
  have hB (K : Finset V) (hK : K ∈ L) :
      B K ⊆ K.powersetCard 2 ∧ (B K).card ≤ 2 * (K.card - 3) ∧
      (∀ e ∈ Q, e ⊆ K → e ∈ B K) ∧
      (∀ t ⊆ K, t.card = 3 → ∃ e ∈ B K, e ⊆ t) := by
    simpa [B,hK] using (bpick K hK).choose_spec
  have hcross {K W t u : Finset V} (hK : K ∈ L) (hW : W ∈ L) (hne : K ≠ W)
      (ht : t ∈ P K) (hu : u ∈ P W) : (t ∩ u).card ≤ 1 := by
    exact (card_le_card (inter_subset_inter ((hP K hK).2.1 t ht).1
      ((hP W hW).2.1 u hu).1)).trans (hL.2.1 K hK W hW hne)
  have hdis : (↑L : Set (Finset V)).PairwiseDisjoint P := by
    intro K hK W hW hne
    refine disjoint_left.mpr ?_
    intro t ht hu
    have h := hcross hK hW hne ht hu
    rw [inter_self, ((hP K hK).2.1 t ht).2] at h
    omega
  refine ⟨L.biUnion P,L.biUnion B,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · intro t ht
    obtain ⟨K,hK,ht⟩ := mem_biUnion.mp ht
    obtain ⟨hs,h3⟩ := (hP K hK).2.1 t ht
    exact triangle_mono (hL.1 K hK).2 (subset_clique_triangle h3 hs)
  · intro t ht u hu hne
    obtain ⟨K,hK,ht⟩ := mem_biUnion.mp ht
    obtain ⟨W,hW,hu⟩ := mem_biUnion.mp hu
    by_cases h : K = W
    · subst W
      exact (hP K hK).2.2.1 t ht u hu hne
    · exact hcross hK hW h ht hu
  · intro e he
    obtain ⟨K,hK,he⟩ := mem_biUnion.mp he
    exact (hL.1 K hK).2 ((hB K hK).1 he)
  · intro t ht
    obtain ⟨K,hK,htK⟩ := hL.2.2 t ht
    obtain ⟨e,he,hes⟩ := (hB K hK).2.2.2 t htK ht.1
    exact ⟨e,mem_biUnion.mpr ⟨K,hK,he⟩,hes⟩
  · have double (n : ℕ) : 2 * n = n + n := by omega
    rw [card_biUnion hdis, double, ← sum_add_distrib]
    exact card_biUnion_le.trans (sum_le_sum fun K hK => by
      rw [(hP K hK).1, ← double]
      exact (hB K hK).2.1)
  · intro t ht e he
    obtain ⟨K,hK,ht⟩ := mem_biUnion.mp ht
    exact (hP K hK).2.2.2 t ht e he
  · intro e he hex
    obtain ⟨K,hK,hes⟩ := hex
    exact mem_biUnion.mpr ⟨K,hK,(hB K hK).2.2.1 e he hes⟩

private theorem packing_union {D P A : Edges V} (hP : Packing D P) (hA : Packing D A)
    (hcross : ∀ t ∈ A, ∀ u ∈ P, (t ∩ u).card ≤ 1) :
    Packing D (P ∪ A) ∧ (P ∪ A).card = P.card + A.card := by
  refine ⟨⟨?_,?_⟩,card_union_of_disjoint (disjoint_left.mpr ?_)⟩
  · intro t ht
    exact (mem_union.mp ht).elim (hP.1 t) (hA.1 t)
  · intro t ht u hu hne
    rcases mem_union.mp ht with ht | ht <;> rcases mem_union.mp hu with hu | hu
    · exact hP.2 t ht u hu hne
    · simpa [inter_comm] using hcross u hu t ht
    · exact hcross t ht u hu
    · exact hA.2 t ht u hu hne
  · intro t hp ha
    have h := hcross t ha t hp
    rw [inter_self,(hP.1 t hp).1] at h
    omega

private theorem plain_star (K : Finset V) (hK : K.card = 4 ∨ K.card = 5) :
    ∃ a ∈ K, ∃ b c : V, ∀ e ∈ (∅ : Edges V), e ⊆ K → e = {a,b} ∨ e = {a,c} := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by omega)
  exact ⟨a,ha,a,a,fun e he => (notMem_empty e he).elim⟩

private structure Setup (E M : Edges V) (v : V) (C : Finset V) : Prop where
  size : ∀ e ∈ E, e.card = 2
  rims : M ⊆ links E v
  allowed : C ⊆ support (links E v)
  budget : C.card ≤ M.card
  matching : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f
  meets : ∀ e ∈ links E v \ M, (e ∩ support M).Nonempty → (e ∩ C).Nonempty

variable {E M : Edges V} {v : V} {C : Finset V}

private theorem support_mem {x : V} {e : Finset V} (he : e ∈ M) (hx : x ∈ e) :
    x ∈ support M :=
  mem_biUnion.mpr ⟨e,he,hx⟩

private theorem link_data {e : Finset V} :
    e ∈ links E v ↔ e ∈ E ∧ v ∉ e ∧ ∀ x ∈ e, ({v,x} : Finset V) ∈ E :=
  mem_filter

private theorem rim_data (h : Setup E M v C) {e : Finset V} (he : e ∈ M) :
    e ∈ E ∧ v ∉ e ∧ ∀ x ∈ e, ({v,x} : Finset V) ∈ E :=
  mem_filter.mp (h.rims he)

private theorem root_free (h : Setup E M v C) : v ∉ support M := by
  intro hs
  obtain ⟨e,he,hve⟩ := mem_biUnion.mp hs
  exact (rim_data h he).2.1 hve

private theorem link_pair {a b : V}
    (ht : Triangle E {v,a,b}) (ha : a ≠ v) (hb : b ≠ v) (hab : a ≠ b) :
    ({a,b} : Finset V) ∈ links E v := by
  refine mem_filter.mpr ⟨pair_edge ht hab (by simp) (by simp),by simp [Ne.symm ha,Ne.symm hb],?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact pair_edge ht (Ne.symm ha) (by simp) (by simp)
  · rw [mem_singleton] at hx
    subst x
    exact pair_edge ht (Ne.symm hb) (by simp) (by simp)

private theorem residual_sub : Residual E M v ⊆ E := filter_subset _ _

private theorem residual_rim {e : Finset V} (he : e ∈ M) : e ∉ Residual E M v :=
  fun hr => (mem_filter.mp hr).2.1 he

private theorem residual_spoke {x : V} (hx : x ∈ support M) :
    ({v,x} : Finset V) ∉ Residual E M v :=
  fun he => (mem_filter.mp he).2.2 ⟨by simp,⟨x,mem_inter.mpr ⟨by simp,hx⟩⟩⟩

private theorem residual_nonroot {e : Finset V} (he : e ∈ E)
    (hv : v ∉ e) (hm : e ∉ M) : e ∈ Residual E M v :=
  mem_filter.mpr ⟨he,hm,fun hr => hv hr.1⟩

private theorem rim_unique (h : Setup E M v C) {e f : Finset V} (he : e ∈ M) (hf : f ∈ M)
    {x : V} (hxe : x ∈ e) (hxf : x ∈ f) : e = f := by
  by_contra hn
  exact disjoint_left.mp (h.matching e he f hf hn) hxe hxf

private theorem pair_rim_ne (h : Setup E M v C) {a b c : V}
    (hab : ({a,b} : Finset V) ∈ M) (hca : c ≠ a) (hcb : c ≠ b) :
    ({a,c} : Finset V) ∉ M := by
  intro hm
  have he := rim_unique h hab hm (x := a) (by simp) (by simp)
  have hc : c ∈ ({a,b} : Finset V) := he ▸ (show c ∈ ({a,c} : Finset V) by simp)
  simp [hca,hcb] at hc

private def anchors (v : V) (R : Edges V) : Edges V := R.image (insert v)

private theorem anchor_pack (h : Setup E M v C) {R : Edges V} (hR : R ⊆ M) :
    Packing E (anchors v R) ∧ (anchors v R).card = R.card := by
  have ht (e : Finset V) (he : e ∈ R) : Triangle E (insert v e) := by
    obtain ⟨hE,hv,hs⟩ := rim_data h (hR he)
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (h.size e hE)
    simp only [mem_insert,mem_singleton,not_or] at hv
    exact triangle_triple hv.1 hv.2 hab (hs a (by simp)) (hs b (by simp)) hE
  refine ⟨⟨?_,?_⟩,card_image_of_injOn ?_⟩
  · intro t htr
    obtain ⟨e,he,rfl⟩ := mem_image.mp htr
    exact ht e he
  · intro t htr u hur hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp htr
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hur
    have hd := disjoint_left.mp (h.matching e (hR he) f (hR hf) (fun hh => hn (congrArg _ hh)))
    apply card_le_one.mpr
    intro x hx y hy
    have hxv : x = v := by
      obtain ⟨hx₁,hx₂⟩ := mem_inter.mp hx
      exact (mem_insert.mp hx₁).elim id (fun hx₁ =>
        (mem_insert.mp hx₂).elim id (fun hx₂ => (hd hx₁ hx₂).elim))
    have hyv : y = v := by
      obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
      exact (mem_insert.mp hy₁).elim id (fun hy₁ =>
        (mem_insert.mp hy₂).elim id (fun hy₂ => (hd hy₁ hy₂).elim))
    exact hxv.trans hyv.symm
  · intro e he f hf heq
    have hve := (rim_data h (hR he)).2.1
    have hvf := (rim_data h (hR hf)).2.1
    simpa [erase_insert hve,erase_insert hvf] using congrArg (fun t : Finset V => t.erase v) heq

private theorem anchor_cross (h : Setup E M v C) {R : Edges V} (hR : R ⊆ M)
    {t u : Finset V} (ht : t ∈ anchors v R) (hu : Triangle (Residual E M v) u) :
    (t ∩ u).card ≤ 1 := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  obtain ⟨hE,hv,_⟩ := rim_data h (hR he)
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (h.size e hE)
  rw [overlap]
  rintro ⟨f,hf,hfu⟩
  have hfr := triangle_edge hu (mem_powersetCard.mp hf).2 hfu
  rcases triple_edges (mem_powersetCard.mp hf).2 (mem_powersetCard.mp hf).1 with rfl | rfl | rfl
  · exact residual_spoke (support_mem (hR he) (by simp)) hfr
  · exact residual_spoke (support_mem (hR he) (by simp)) hfr
  · exact residual_rim (hR he) hfr

private theorem assemble_cover (h : Setup E M v C) {B : Edges V} {X : Finset V}
    (hB : Coverage (Residual E M v) B) (hX : X ⊆ C)
    (hbuy : ∀ a b : V, a ∈ support M → ({a,b} : Finset V) ∈ links E v \ M →
      a ∉ X → b ∉ X → ({a,b} : Finset V) ∈ B) :
    Coverage E ((B ∪ M) ∪ spokes v X) := by
  refine ⟨?_,?_⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · exact (mem_union.mp he).elim (fun he => residual_sub (hB.1 he)) (fun he => (rim_data h he).1)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      obtain ⟨f,hf,hxf⟩ := mem_biUnion.mp (h.allowed (hX hx))
      exact (mem_filter.mp hf).2.2 x hxf
  · intro t ht
    by_cases hY : Triangle (Residual E M v) t
    · obtain ⟨e,he,hs⟩ := hB.2 t hY
      exact ⟨e,mem_union_left _ (mem_union_left _ he),hs⟩
    · have hbad : ∃ e ∈ t.powersetCard 2, e ∉ Residual E M v := by
        by_contra! hh
        exact hY ⟨ht.1,hh⟩
      obtain ⟨e,he,heY⟩ := hbad
      have ⟨het,he2⟩ := mem_powersetCard.mp he
      by_cases hem : e ∈ M
      · exact ⟨e,mem_union_left _ (mem_union_right _ hem),het⟩
      · have hdel : v ∈ e ∧ (e ∩ support M).Nonempty := by
          by_contra hn
          exact heY (mem_filter.mpr ⟨ht.2 he,hem,hn⟩)
        obtain ⟨a,ha⟩ := hdel.2
        obtain ⟨hae,haM⟩ := mem_inter.mp ha
        have hav : a ≠ v := fun h' => root_free h (h' ▸ haM)
        obtain ⟨b,_,hbv,hba,rfl⟩ := extend_edge ht.1 (Ne.symm hav) (het hdel.1) (het hae)
        have hab := link_pair ht hav hbv (Ne.symm hba)
        by_cases hrim : ({a,b} : Finset V) ∈ M
        · exact ⟨{a,b},mem_union_left _ (mem_union_right _ hrim),pair_sub.mpr ⟨by simp,by simp⟩⟩
        · by_cases haX : a ∈ X
          · exact ⟨{v,a},mem_union_right _ (mem_image_of_mem _ haX),pair_sub.mpr ⟨by simp,by simp⟩⟩
          · by_cases hbX : b ∈ X
            · exact ⟨{v,b},mem_union_right _ (mem_image_of_mem _ hbX),pair_sub.mpr ⟨by simp,by simp⟩⟩
            · exact ⟨{a,b},mem_union_left _ (mem_union_left _
                (hbuy a b haM (mem_sdiff.mpr ⟨hab,hrim⟩) haX hbX)),
                pair_sub.mpr ⟨by simp,by simp⟩⟩

private theorem full_cover (h : Setup E M v C) {B : Edges V}
    (hB : Coverage (Residual E M v) B) :
    Coverage E ((B ∪ M) ∪ spokes v C) := by
  apply assemble_cover h hB (fun _ hx => hx)
  intro i j hi he hiC hjC
  obtain ⟨a,ha⟩ := h.meets _ he ⟨i,by simp [hi]⟩
  simp [hiC,hjC] at ha

private theorem cover_budget (B : Edges V) (X : Finset V) :
    ((B ∪ M) ∪ spokes v X).card ≤ B.card + M.card + X.card := by
  have h₁ := card_union_le (B ∪ M) (spokes v X)
  have h₂ := card_union_le B M
  have h₃ : (spokes v X).card ≤ X.card := card_image_le
  omega

private theorem basic_construction (h : Setup E M v C) {P : Edges V}
    (hP : Packing (Residual E M v) P) :
    Packing E (P ∪ anchors v M) ∧ (P ∪ anchors v M).card = P.card + M.card := by
  obtain ⟨ha,hac⟩ := anchor_pack h (R := M) (fun _ he => he)
  obtain ⟨hp,hpc⟩ := packing_union ⟨fun t ht => triangle_mono residual_sub (hP.1 t ht),hP.2⟩
    ha (fun _ ht u hu => anchor_cross h (fun _ he => he) ht (hP.1 u hu))
  exact ⟨hp,hpc.trans (congrArg (P.card + ·) hac)⟩

private theorem apex [Fintype V] {a b p : V} (hab : a ≠ b)
    (h₂ : 2 ≤ ((triangles E).filter (fun t => ({a,b} : Finset V) ⊆ t)).card) :
    ∃ w, w ≠ p ∧ w ≠ a ∧ w ≠ b ∧ Triangle E {a,b,w} := by
  obtain ⟨t,ht,hne⟩ := exists_mem_ne (show 1 < _ from h₂) ({a,b,p} : Finset V)
  obtain ⟨ht,habt⟩ := mem_filter.mp ht
  have ht' := mem_triangles.mp ht
  obtain ⟨w,_,hwa,hwb,rfl⟩ := extend_edge ht'.1 hab (pair_sub.mp habt).1 (pair_sub.mp habt).2
  refine ⟨w,?_,hwa,hwb,ht'⟩
  intro h
  subst w
  exact hne rfl

private theorem link_triangle (h : Setup E M v C) {a b : V}
    (he : ({a,b} : Finset V) ∈ links E v) : Triangle E {v,a,b} := by
  obtain ⟨hE,hv,hs⟩ := mem_filter.mp he
  have hab : a ≠ b := by intro heq; subst b; have hc := h.size _ hE; simp at hc
  simp only [mem_insert,mem_singleton,not_or] at hv
  exact triangle_triple hv.1 hv.2 hab (hs a (by simp)) (hs b (by simp)) hE

private theorem cross_single {t u : Finset V} (x : V)
    (h : ∀ y ∈ t, y ∈ u → y = x) : (t ∩ u).card ≤ 1 := by
  have hs : t ∩ u ⊆ {x} := by
    intro y hy
    exact mem_singleton.mpr (h y (mem_inter.mp hy).1 (mem_inter.mp hy).2)
  simpa using card_le_card hs

omit [DecidableEq V] in
private theorem block_missing {K e : Finset V} {D : Edges V}
    (hK : K.powersetCard 2 ⊆ D) (he : e.card = 2) (hn : e ∉ D) : ¬ e ⊆ K :=
  fun hs => hn (hK (mem_powersetCard.mpr ⟨hs,he⟩))

-- Splitting one anchored triangle into two is possible if an unmatched neighbor and
-- the second apex differ. The residual packing avoids the edges used by both new triangles.
private theorem augmentation (h : Setup E M v C) {L : Edges V}
    (hL : Blocks (Residual E M v) L) {a b z w : V}
    (hm : ({a,b} : Finset V) ∈ M) (haz : ({a,z} : Finset V) ∈ links E v)
    (hz : z ∉ support M) (hwv : w ≠ v) (hwa : w ≠ a) (hwb : w ≠ b)
    (hwz : w ≠ z) (ht : Triangle E {a,b,w}) : Slack E := by
  have ⟨hmE,hvm,_⟩ := rim_data h hm
  have hab : a ≠ b := by intro heq; subst b; have hc := h.size _ hmE; simp at hc
  have haM := support_mem hm (x := a) (by simp)
  have hbM := support_mem hm (x := b) (by simp)
  have hza : z ≠ a := fun heq => hz (heq.symm ▸ haM)
  have hzb : z ≠ b := fun heq => hz (heq.symm ▸ hbM)
  have htv := link_triangle h haz
  have hvz : v ≠ z := fun heq => (mem_filter.mp haz).2.1 (by simp [heq])
  have hva : v ≠ a := fun heq => hvm (by simp [heq])
  have hvb : v ≠ b := fun heq => hvm (by simp [heq])
  let F : Edges V := {{a,z},{v,z},{a,w},{b,w}}
  have hF2 : ∀ e ∈ F, e.card = 2 := by
    intro e he
    simp only [F,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact card_pair (Ne.symm hza)
    · exact card_pair hvz
    · exact card_pair (Ne.symm hwa)
    · exact card_pair (Ne.symm hwb)
  have hstar : ∀ K ∈ L, ∃ x ∈ K, ∃ y y' : V,
      ∀ e ∈ F, e ⊆ K → e = {x,y} ∨ e = {x,y'} := by
    intro K hKL
    have hk := (hL.1 K hKL).2
    have hnAB := block_missing hk (card_pair hab) (residual_rim (E := E) (v := v) hm)
    have hnVA := block_missing hk (card_pair hva) (residual_spoke (E := E) (v := v) haM)
    have hnVB := block_missing hk (card_pair hvb) (residual_spoke (E := E) (v := v) hbM)
    by_cases ha : a ∈ K
    · refine ⟨a,ha,z,w,?_⟩
      intro e he hs
      simp only [F,mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hnVA (pair_sub.mpr ⟨(pair_sub.mp hs).1,ha⟩)).elim
      · exact Or.inr rfl
      · exact (hnAB (pair_sub.mpr ⟨ha,(pair_sub.mp hs).1⟩)).elim
    · by_cases hv : v ∈ K
      · refine ⟨v,hv,z,z,?_⟩
        intro e he hs
        simp only [F,mem_insert,mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact (ha (pair_sub.mp hs).1).elim
        · exact Or.inl rfl
        · exact (ha (pair_sub.mp hs).1).elim
        · exact (hnVB (pair_sub.mpr ⟨hv,(pair_sub.mp hs).1⟩)).elim
      · by_cases hb : b ∈ K
        · refine ⟨b,hb,w,w,?_⟩
          intro e he hs
          simp only [F,mem_insert,mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact (ha (pair_sub.mp hs).1).elim
          · exact (hv (pair_sub.mp hs).1).elim
          · exact (ha (pair_sub.mp hs).1).elim
          · exact Or.inl rfl
        · obtain ⟨x,hx,_,_,_⟩ := plain_star K (hL.1 K hKL).1
          refine ⟨x,hx,x,x,?_⟩
          intro e he hs
          simp only [F,mem_insert,mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact (ha (pair_sub.mp hs).1).elim
          · exact (hv (pair_sub.mp hs).1).elim
          · exact (ha (pair_sub.mp hs).1).elim
          · exact (hb (pair_sub.mp hs).1).elim
  obtain ⟨P,B,hP,hB,hPB,havoid,_⟩ :=
    residual_construction hL F ∅ hF2 (by simp) hstar (by simp)
  have hcov := full_cover h hB
  let R := M.erase ({a,b} : Finset V)
  have hR : R ⊆ M := erase_subset _ _
  obtain ⟨hA,hAc⟩ := anchor_pack h hR
  obtain ⟨hPA,hPAc⟩ := packing_union ⟨fun t ht => triangle_mono residual_sub (hP.1 t ht),hP.2⟩
    hA (fun _ ht u hu => anchor_cross h hR ht (hP.1 u hu))
  let t₁ : Finset V := {v,a,z}
  let t₂ : Finset V := {a,b,w}
  have hne : t₁ ≠ t₂ := by
    intro heq
    have hvt : v ∈ t₂ := heq ▸ (show v ∈ t₁ by simp [t₁])
    simp [t₂,hva,hvb,Ne.symm hwv] at hvt
  have h₁₂ : (t₁ ∩ t₂).card ≤ 1 := by
    apply cross_single a
    intro x hx hy
    simp only [t₁,t₂,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl
    · exact (by simp [hva,hvb,Ne.symm hwv] at hy)
    · rfl
    · exact (by simp [hza,hzb,Ne.symm hwz] at hy)
  have hNew : Packing E {t₁,t₂} := by
    constructor
    · intro t hmem
      rcases (show t = t₁ ∨ t = t₂ by simpa using hmem) with rfl | rfl
      · exact htv
      · exact ht
    · intro t hm₁ u hm₂ htu
      simp only [mem_insert,mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
      · contradiction
      · exact h₁₂
      · simpa [inter_comm] using h₁₂
      · contradiction
  have hNewCross : ∀ t ∈ ({t₁,t₂} : Edges V), ∀ u ∈ P ∪ anchors v R, (t ∩ u).card ≤ 1 := by
    intro t htNew u hu
    rcases mem_union.mp hu with hu | hu
    · have huY := hP.1 u hu
      rw [overlap]
      rintro ⟨e,he,heu⟩
      obtain ⟨hes,he2⟩ := mem_powersetCard.mp he
      have heY := triangle_edge huY he2 heu
      rcases (show t = t₁ ∨ t = t₂ by simpa using htNew) with rfl | rfl
      · rcases triple_edges he2 (show e ⊆ ({v,a,z} : Finset V) from hes) with rfl | rfl | rfl
        · exact residual_spoke haM heY
        · exact havoid u hu _ (by simp [F]) heu
        · exact havoid u hu _ (by simp [F]) heu
      · rcases triple_edges he2 (show e ⊆ ({a,b,w} : Finset V) from hes) with rfl | rfl | rfl
        · exact residual_rim hm heY
        · exact havoid u hu _ (by simp [F]) heu
        · exact havoid u hu _ (by simp [F]) heu
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
      obtain ⟨hfne,hfm⟩ := mem_erase.mp hf
      have hd := disjoint_left.mp (h.matching _ hm f hfm (Ne.symm hfne))
      have haf : a ∉ f := fun ha => hd (by simp) ha
      have hbf : b ∉ f := fun hb => hd (by simp) hb
      have hzf : z ∉ f := fun hzf => hz (support_mem hfm hzf)
      rcases (show t = t₁ ∨ t = t₂ by simpa using htNew) with rfl | rfl
      · apply cross_single v
        intro x hx hy
        simp only [t₁,mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rfl
        · simp [Ne.symm hva,haf] at hy
        · simp [Ne.symm hvz,hzf] at hy
      · apply cross_single w
        intro x hx hy
        simp only [t₂,mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · simp [Ne.symm hva,haf] at hy
        · simp [Ne.symm hvb,hbf] at hy
        · rfl
  obtain ⟨hAll,hAllc⟩ := packing_union hPA hNew hNewCross
  refine ⟨_,_,hAll,hcov,?_⟩
  have hc := cover_budget (M := M) (v := v) B C
  have hRcard : R.card = M.card - 1 := card_erase_of_mem hm
  have hmpos := card_pos.mpr (show M.Nonempty from ⟨_,hm⟩)
  have hb := h.budget
  rw [hAllc,hPAc,hAc,hRcard,card_pair hne]
  omega

private theorem partner (h : Setup E M v C) {a : V} (ha : a ∈ support M) :
    ∃ b, a ≠ b ∧ ({a,b} : Finset V) ∈ M := by
  obtain ⟨e,he,hae⟩ := mem_biUnion.mp ha
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (h.size e (rim_data h he).1)
  rcases (show a = i ∨ a = j by simpa using hae) with rfl | rfl
  · exact ⟨j,hij,he⟩
  · refine ⟨i,Ne.symm hij,?_⟩
    rw [pair_comm]
    exact he

private theorem unmatched_apex [Fintype V] (h : Setup E M v C) {L : Edges V}
    (hL : Blocks (Residual E M v) L) (h₂ : Many E) (hsl : ¬ Slack E)
    {a b z : V} (hab : a ≠ b) (hm : ({a,b} : Finset V) ∈ M)
    (hz : z ∉ support M) (hl : ({a,z} : Finset V) ∈ links E v) :
    Triangle E {a,b,z} ∧
    ∀ t, Triangle E t → ({a,b} : Finset V) ⊆ t → t ⊆ {v,a,b,z} := by
  have hfixed (w : V) (hwv : w ≠ v) (hwa : w ≠ a) (hwb : w ≠ b)
      (ht : Triangle E {a,b,w}) : w = z := by
    by_contra hwz
    exact hsl (augmentation h hL hm hl hz hwv hwa hwb hwz ht)
  obtain ⟨w,hwv,hwa,hwb,ht⟩ := apex (p := v) hab (h₂ _ (rim_data h hm).1)
  rw [hfixed w hwv hwa hwb ht] at ht
  refine ⟨ht,?_⟩
  intro t htt hsub
  obtain ⟨p,_,hpa,hpb,rfl⟩ := extend_edge htt.1 hab (pair_sub.mp hsub).1 (pair_sub.mp hsub).2
  by_cases hpv : p = v
  · subst p
    exact triple_sub.mpr ⟨by simp,by simp,by simp⟩
  · rw [hfixed p hpv hpa hpb htt]
    exact triple_sub.mpr ⟨by simp,by simp,by simp⟩

private theorem unmatched_unique [Fintype V] (h : Setup E M v C) {L : Edges V}
    (hL : Blocks (Residual E M v) L) (h₂ : Many E) (hsl : ¬ Slack E)
    {a z w : V} (ha : a ∈ support M) (hz : z ∉ support M) (hw : w ∉ support M)
    (hlz : ({a,z} : Finset V) ∈ links E v) (hlw : ({a,w} : Finset V) ∈ links E v) :
    z = w := by
  obtain ⟨b,hab,hm⟩ := partner h ha
  have ht := (unmatched_apex h hL h₂ hsl hab hm hz hlz).1
  have hwv : z ≠ v := fun he => (link_data.mp hlz).2.1 (by simp [he])
  have hza : z ≠ a := fun he => hz (he.symm ▸ ha)
  have hb := support_mem hm (x := b) (by simp)
  have hzb : z ≠ b := fun he => hz (he.symm ▸ hb)
  by_contra hne
  exact hsl (augmentation h hL hm hlw hw hwv hza hzb hne ht)

private theorem insert_clique {D : Edges V} {s : Finset V} {v : V}
    (hcl : s.powersetCard 2 ⊆ D) (hsp : ∀ a ∈ s, ({v,a} : Finset V) ∈ D) :
    (insert v s).powersetCard 2 ⊆ D := by
  intro e he
  obtain ⟨hes,he2⟩ := mem_powersetCard.mp he
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he2
  obtain ⟨ha,hb⟩ := pair_sub.mp hes
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with hb | hb
  · exact (hab hb.symm).elim
  · exact hsp b hb
  · subst b
    exact pair_comm v a ▸ hsp a ha
  · exact hcl (pair_in hab ha hb)

private theorem unmatched_supported [Fintype V] (h : Setup E M v C) {L : Edges V}
    (hL : Blocks (Residual E M v) L) (h₂ : Many E) (hsl : ¬ Slack E)
    (hbad : ¬ Bad E) {a z : V} (ha : a ∈ support M) (hz : z ∉ support M)
    (hl : ({a,z} : Finset V) ∈ links E v) :
    ∃ t, Triangle (Residual E M v) t ∧ ({a,z} : Finset V) ⊆ t := by
  by_contra hs
  obtain ⟨b,hab,hm⟩ := partner h ha
  obtain ⟨ht,hinternal⟩ := unmatched_apex h hL h₂ hsl hab hm hz hl
  obtain ⟨_,hvrim,hrimsp⟩ := rim_data h hm
  obtain ⟨hE,hvl,hlinksp⟩ := link_data.mp hl
  have hza : z ≠ a := fun he => hz (he.symm ▸ ha)
  have hvz : v ≠ z := fun he => hvl (by simp [he])
  have hvb : v ≠ b := fun he => hvrim (by simp [he])
  have hva : v ≠ a := fun he => hvrim (by simp [he])
  let K : Finset V := {v,a,b,z}
  have hK : K.card = 4 := by
    have hv : v ∉ ({a,b,z} : Finset V) := by simp [hva,hvb,hvz]
    rw [show K = insert v ({a,b,z} : Finset V) from rfl,card_insert_of_notMem hv,ht.1]
  have hcl : K.powersetCard 2 ⊆ E := by
    apply insert_clique ht.2
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hrimsp _ (by simp)
    · exact hrimsp _ (by simp)
    · exact hlinksp _ (by simp)
  have hne : ({a,b} : Finset V) ≠ {a,z} := by
    intro he
    exact hz (support_mem hm (he ▸ (show z ∈ ({a,z} : Finset V) by simp)))
  refine hbad ⟨K,hK,hcl,{a,b},{a,z},hne,⟨a,by simp⟩,
    ⟨pair_in hab (by simp [K]) (by simp [K]),hinternal⟩,
    ⟨pair_in (Ne.symm hza) (by simp [K]) (by simp [K]),?_⟩⟩
  intro t ht' hsub
  obtain ⟨w,_,hwa,hwz,rfl⟩ := extend_edge ht'.1 (Ne.symm hza)
    (pair_sub.mp hsub).1 (pair_sub.mp hsub).2
  by_contra hnot
  have hwK : w ∉ K := fun hw => hnot (triple_sub.mpr ⟨by simp [K],by simp [K],hw⟩)
  have hwv : w ≠ v := fun he => hwK (by simp [K,he])
  have hwb : w ≠ b := fun he => hwK (by simp [K,he])
  have hno (x : V) : ({z,x} : Finset V) ∉ M := fun he => hz (support_mem he (by simp))
  have hY₁ : ({a,z} : Finset V) ∈ Residual E M v := by
    apply residual_nonroot hE hvl
    rw [pair_comm]
    exact hno a
  have hY₂ : ({a,w} : Finset V) ∈ Residual E M v :=
    residual_nonroot (pair_edge ht' (Ne.symm hwa) (by simp) (by simp))
      (by simp [hva,Ne.symm hwv]) (pair_rim_ne h hm hwa hwb)
  have hY₃ : ({z,w} : Finset V) ∈ Residual E M v :=
    residual_nonroot (pair_edge ht' (Ne.symm hwz) (by simp) (by simp))
      (by simp [hvz,Ne.symm hwv]) (hno w)
  exact hs ⟨_,triangle_triple (Ne.symm hza) (Ne.symm hwa) (Ne.symm hwz) hY₁ hY₂ hY₃,
    pair_sub.mpr ⟨by simp,by simp⟩⟩

private def Mark (E M : Edges V) (v : V) (C : Finset V) (x i : V) : Prop :=
  x ∈ support M ∧ i ∈ support M ∧ i ∉ C ∧ ({x,i} : Finset V) ∈ links E v \ M ∧
  ¬ ∃ t, Triangle (Residual E M v) t ∧ ({x,i} : Finset V) ⊆ t

private theorem outside_pair (h : Setup E M v C) {i j : V} {K : Finset V}
    (hK : K.powersetCard 2 ⊆ Residual E M v) (hij : i ≠ j)
    (hi : i ∈ K) (hj : j ∈ K) (hiC : i ∉ C) (hjC : j ∉ C)
    (hiS : i ∈ support M ∨ j ∈ support M) (hvi : v ≠ i) (hvj : v ≠ j)
    (hiE : ({v,i} : Finset V) ∈ E) (hjE : ({v,j} : Finset V) ∈ E) : False := by
  have he := hK (pair_in hij hi hj)
  have hlink : ({i,j} : Finset V) ∈ links E v \ M := by
    refine mem_sdiff.mpr ⟨link_data.mpr ⟨residual_sub he,by simp [hvi,hvj],?_⟩,
      (mem_filter.mp he).2.1⟩
    intro z hz
    rcases (show z = i ∨ z = j by simpa using hz) with rfl | rfl
    · exact hiE
    · exact hjE
  have hhit : (({i,j} : Finset V) ∩ support M).Nonempty := by
    rcases hiS with hS | hS
    · exact ⟨i,by simp [hS]⟩
    · exact ⟨j,by simp [hS]⟩
  obtain ⟨z,hz⟩ := h.meets _ hlink hhit
  obtain ⟨hz,hzC⟩ := mem_inter.mp hz
  rcases (show z = i ∨ z = j by simpa using hz) with rfl | rfl
  · exact hiC hzC
  · exact hjC hzC

-- Purchase supported edges in their respective blocks and remove the spoke at x.
private theorem saving_spoke [Fintype V] (h : Setup E M v C) {L : Edges V}
    (hL : Blocks (Residual E M v) L) (h₂ : Many E) (hsl : ¬ Slack E) (hbad : ¬ Bad E)
    {x : V} (hx : x ∈ C) (hmark : ¬ ∃ i, Mark E M v C x i) : Slack E := by
  classical
  let I : Finset V := univ.filter (fun i =>
    i ∉ C ∧ ({x,i} : Finset V) ∈ links E v \ M ∧ (x ∈ support M ∨ i ∈ support M))
  let Q : Edges V := I.image (fun i => {x,i})
  have hI (i : V) (hi : i ∈ I) :
      i ∉ C ∧ ({x,i} : Finset V) ∈ links E v \ M ∧ (x ∈ support M ∨ i ∈ support M) :=
    (mem_filter.mp hi).2
  have hQ2 : ∀ e ∈ Q, e.card = 2 := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact h.size _ (link_data.mp (mem_sdiff.mp (hI i hi).2.1).1).1
  have hQsupported : ∀ e ∈ Q, ∃ K ∈ L, e ⊆ K := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨hiC,hiL,hiS⟩ := hI i hi
    have hiL' := (mem_sdiff.mp hiL).1
    have hs : ∃ t, Triangle (Residual E M v) t ∧ ({x,i} : Finset V) ⊆ t := by
      by_cases hxs : x ∈ support M
      · by_cases his : i ∈ support M
        · by_contra hs
          exact hmark ⟨i,hxs,his,hiC,hiL,hs⟩
        · exact unmatched_supported h hL h₂ hsl hbad hxs his hiL'
      · have hil : ({i,x} : Finset V) ∈ links E v := pair_comm x i ▸ hiL'
        obtain ⟨t,ht,hes⟩ := unmatched_supported h hL h₂ hsl hbad (hiS.resolve_left hxs) hxs hil
        exact ⟨t,ht,pair_comm i x ▸ hes⟩
    obtain ⟨t,ht,hes⟩ := hs
    obtain ⟨K,hK,htK⟩ := hL.2.2 t ht
    exact ⟨K,hK,hes.trans htK⟩
  have hQunique : ∀ K ∈ L, ∀ e ∈ Q, ∀ f ∈ Q, e ⊆ K → f ⊆ K → e = f := by
    intro K hKL e he f hf heK hfK
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    obtain ⟨hiC,hiL,hiS⟩ := hI i hi
    obtain ⟨hjC,hjL,_⟩ := hI j hj
    have hiL' := (mem_sdiff.mp hiL).1
    have hjL' := (mem_sdiff.mp hjL).1
    by_cases hij : i = j
    · rw [hij]
    · by_cases hs : i ∈ support M ∨ j ∈ support M
      · obtain ⟨_,hvi,hiE⟩ := link_data.mp hiL'
        obtain ⟨_,hvj,hjE⟩ := link_data.mp hjL'
        exact (outside_pair h (hL.1 K hKL).2 hij (pair_sub.mp heK).2 (pair_sub.mp hfK).2
          hiC hjC hs (fun he => hvi (by simp [he])) (fun he => hvj (by simp [he]))
          (hiE i (by simp)) (hjE j (by simp))).elim
      · push Not at hs
        exact (hij (unmatched_unique h hL h₂ hsl (hiS.resolve_right hs.1) hs.1 hs.2 hiL' hjL')).elim
  obtain ⟨P,B,hP,hB,hPB,_,hQB⟩ :=
    residual_construction hL ∅ Q (by simp) hQ2
      (fun K hK => plain_star K (hL.1 K hK).1) hQunique
  have hbuy {i : V} (hiC : i ∉ C) (hiL : ({x,i} : Finset V) ∈ links E v \ M)
      (hiS : x ∈ support M ∨ i ∈ support M) : ({x,i} : Finset V) ∈ B := by
    have hi : i ∈ I := mem_filter.mpr ⟨mem_univ _,hiC,hiL,hiS⟩
    have he : ({x,i} : Finset V) ∈ Q := mem_image_of_mem _ hi
    exact hQB _ he (hQsupported _ he)
  have hcov := assemble_cover h hB (erase_subset x C) (by
    intro a b ha he hax hbx
    obtain ⟨k,hk⟩ := h.meets _ he ⟨a,mem_inter.mpr ⟨by simp,ha⟩⟩
    obtain ⟨hk₁,hkC⟩ := mem_inter.mp hk
    have hab : a ≠ b := by
      intro hab
      subst b
      have hc := h.size _ (link_data.mp (mem_sdiff.mp he).1).1
      simp at hc
    rcases (show k = a ∨ k = b by simpa using hk₁) with hka | hkb
    · subst k
      have heq : a = x := by
        by_contra hh
        exact hax (mem_erase.mpr ⟨hh,hkC⟩)
      subst a
      exact hbuy (fun hbC => hbx (mem_erase.mpr ⟨Ne.symm hab,hbC⟩)) he (Or.inl ha)
    · subst k
      have heq : b = x := by
        by_contra hh
        exact hbx (mem_erase.mpr ⟨hh,hkC⟩)
      subst b
      rw [pair_comm a x] at he ⊢
      exact hbuy (fun haC => hax (mem_erase.mpr ⟨hab,haC⟩)) he (Or.inr ha))
  obtain ⟨hp,hpc⟩ := basic_construction h hP
  refine ⟨_,_,hp,hcov,?_⟩
  have hc := cover_budget (M := M) (v := v) B (C.erase x)
  rw [card_erase_of_mem hx] at hc
  have hCpos := card_pos.mpr (show C.Nonempty from ⟨x,hx⟩)
  have hb := h.budget
  omega

private theorem dichotomy [Fintype V] (h : Setup E M v C) (h₂ : Many E) {L : Edges V}
    (hL : Blocks (Residual E M v) L) :
    Slack E ∨ Bad E ∨ (C.card = M.card ∧ ∀ x ∈ C, ∃ i, Mark E M v C x i) := by
  classical
  by_cases hsl : Slack E
  · exact Or.inl hsl
  by_cases hbad : Bad E
  · exact Or.inr (Or.inl hbad)
  refine Or.inr (Or.inr ⟨?_,?_⟩)
  · have hb := h.budget
    by_contra hne
    obtain ⟨P,B,hP,hB,hPB,_,_⟩ := residual_construction hL ∅ ∅ (by simp) (by simp)
      (fun K hK => plain_star K (hL.1 K hK).1) (by simp)
    obtain ⟨hp,hpc⟩ := basic_construction h hP
    have hcov := full_cover h hB
    have hc := cover_budget (M := M) (v := v) B C
    exact hsl ⟨_,_,hp,hcov,by omega⟩
  · intro x hx
    by_contra hn
    exact hsl (saving_spoke h hL h₂ hsl hbad hx hn)

end Conjectures.Erdos

open Conjectures.Erdos in
theorem Conjectures.Erdos.TuzaAnchoredSupportDichotomy : (by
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
    slack E ∨ bad E 4 ∨ (C.card = M.card ∧ ∀ x ∈ C, ∃ i : V, mark x i)) := by
  classical
  intro V _ _ E M v C
  dsimp only
  intro hsize htwo hcert hblocks
  have hlink_eq : E.filter (fun e => v ∉ e ∧ ∀ x ∈ e, ({v,x} : Finset V) ∈ E) =
      links E v := by
    ext e
    simp only [Finset.mem_filter,link_data]
  rw [hlink_eq] at hcert ⊢
  have hsetup : Setup E M v C := ⟨hsize,hcert.2.1,hcert.2.2.1,hcert.2.2.2.1,
    hcert.2.2.2.2.1,hcert.2.2.2.2.2⟩
  change Many E at htwo
  obtain ⟨L,hL⟩ := hblocks
  have hblock : Blocks (Residual E M v) L :=
    ⟨hL.1,hL.2.1,fun t ht => hL.2.2 t (mem_triangles.mpr ht)⟩
  have hout := dichotomy hsetup htwo hblock
  rcases hout with hs | hb | hm
  · obtain ⟨P,B,hP,hB,hcard⟩ := hs
    exact Or.inl ⟨P,B,⟨fun _ ht => mem_triangles.mpr (hP.1 _ ht),hP.2⟩,
      ⟨hB.1,fun t ht => hB.2 t (mem_triangles.mp ht)⟩,hcard⟩
  · obtain ⟨K,hK,hcl,e,f,hne,hint,he,hf⟩ := hb
    exact Or.inr (Or.inl ⟨K,hK,hcl,e,f,hne,hint,
      ⟨he.1,fun t ht => he.2 t (mem_triangles.mp ht)⟩,
      ⟨hf.1,fun t ht => hf.2 t (mem_triangles.mp ht)⟩⟩)
  · refine Or.inr (Or.inr ⟨hm.1,?_⟩)
    intro x hx
    obtain ⟨i,hi₁,hi₂,hi₃,hi₄,hi₅⟩ := hm.2 x hx
    refine ⟨i,hi₁,hi₂,hi₃,hi₄,?_⟩
    rintro ⟨t,ht,hes⟩
    exact hi₅ ⟨t,mem_triangles.mp ht,hes⟩
