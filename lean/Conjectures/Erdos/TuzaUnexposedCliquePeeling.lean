import Mathlib.Data.Finset.Powerset

namespace Conjectures.Erdos

open Finset
open scoped Finset

variable {V : Type} [DecidableEq V]

private def tri [Fintype V] (D : Finset (Finset V)) :=
  ((univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)

private def pack [Fintype V] (D P : Finset (Finset V)) :=
  P ⊆ tri D ∧ ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1

private def cover [Fintype V] (D B : Finset (Finset V)) :=
  B ⊆ D ∧ ∀ t ∈ tri D, ∃ e ∈ B, e ⊆ t

private def slack [Fintype V] (D : Finset (Finset V)) :=
  ∃ P B, pack D P ∧ cover D B ∧ B.card + 1 ≤ 2 * P.card

private def blocks [Fintype V] (D L : Finset (Finset V)) :=
  (∀ W ∈ L, (W.card = 4 ∨ W.card = 5) ∧ W.powersetCard 2 ⊆ D) ∧
  (∀ W ∈ L, ∀ U ∈ L, W ≠ U → (W ∩ U).card ≤ 1) ∧
  (∀ t ∈ tri D, ∃ W ∈ L, t ⊆ W)

private def hidden [Fintype V] (D : Finset (Finset V)) (K e : Finset V) :=
  ∀ t ∈ tri D, e ⊆ t → t ⊆ K

private def edges (P : Finset (Finset V)) := P.biUnion (fun t => t.powersetCard 2)

private theorem pair_sub {a b : V} {s : Finset V} :
    ({a,b} : Finset V) ⊆ s ↔ a ∈ s ∧ b ∈ s := by
  simp [insert_subset_iff]

private theorem pair_mem {a b : V} {D : Finset (Finset V)} {s : Finset V}
    (h : s.powersetCard 2 ⊆ D) (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    {a,b} ∈ D :=
  h (mem_powersetCard.mpr ⟨pair_sub.mpr ⟨ha,hb⟩, card_pair hab⟩)

private theorem mem_tri [Fintype V] {D : Finset (Finset V)} {s : Finset V} :
    s ∈ tri D ↔ s.card = 3 ∧ s.powersetCard 2 ⊆ D := by
  simp [tri, mem_powersetCard, and_comm]

private theorem small_inter {s t : Finset V} :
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

private theorem face_edges {a b c : V} {e : Finset V}
    (h : e ∈ ({a,b,c} : Finset V).powersetCard 2) :
    e = {a,b} ∨ e = {a,c} ∨ e = {b,c} := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  rw [pair_sub] at hs
  simp only [mem_insert, mem_singleton] at hs
  grind [Finset.pair_comm]

private theorem face [Fintype V] {D : Finset (Finset V)} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : {a,b} ∈ D) (h₂ : {a,c} ∈ D) (h₃ : {b,c} ∈ D) :
    {a,b,c} ∈ tri D := by
  refine mem_tri.mpr ⟨?_, ?_⟩
  · simp [card_insert_of_notMem, hab, hac, hbc]
  · intro e he
    rcases face_edges he with rfl | rfl | rfl <;> assumption

private theorem clique_face [Fintype V] {D : Finset (Finset V)} {W : Finset V}
    {s : Finset V} (hW : W.powersetCard 2 ⊆ D) (hs : s ⊆ W) (hc : s.card = 3) :
    s ∈ tri D :=
  mem_tri.mpr ⟨hc, fun _ he =>
    hW (mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans hs, (mem_powersetCard.mp he).2⟩)⟩

private theorem tri_mono [Fintype V] {D G : Finset (Finset V)} (h : D ⊆ G) :
    tri D ⊆ tri G := fun _ ht => mem_tri.mpr ⟨(mem_tri.mp ht).1, (mem_tri.mp ht).2.trans h⟩

private theorem pack_join [Fintype V] {D P Q : Finset (Finset V)}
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

private theorem pack_one [Fintype V] {D : Finset (Finset V)} {s : Finset V}
    (hs : s ∈ tri D) : pack D {s} := by
  simp [pack, hs]

private theorem pack_two [Fintype V] {D : Finset (Finset V)} {s t : Finset V}
    (hs : s ∈ tri D) (ht : t ∈ tri D) (h : (s ∩ t).card ≤ 1) :
    pack D {s,t} ∧ ({s,t} : Finset (Finset V)).card = 2 := by
  simpa [singleton_union] using pack_join (pack_one hs) (pack_one ht)
    (show ∀ u ∈ ({s} : Finset (Finset V)), ∀ v ∈ ({t} : Finset (Finset V)),
      (u ∩ v).card ≤ 1 by simpa)

private theorem pack_three [Fintype V] {D : Finset (Finset V)} {s t u : Finset V}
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

private theorem pack_extend [Fintype V] {E D P Q F : Finset (Finset V)}
    (hDE : D ⊆ E) (hp : pack D P) (hq : pack E Q)
    (ha : ∀ t ∈ P, ∀ e ∈ t.powersetCard 2, e ∉ F)
    (hf : ∀ e ∈ edges Q, e ∈ D → e ∈ F) :
    pack E (P ∪ Q) ∧ (P ∪ Q).card = P.card + Q.card := by
  apply pack_join ⟨hp.1.trans (tri_mono hDE), hp.2⟩ hq
  intro t ht u hu
  apply small_inter.mpr
  intro e het heu
  exact ha t ht e het (hf e (mem_biUnion.mpr ⟨u, hu, heu⟩) ((mem_tri.mp (hp.1 ht)).2 het))

private theorem lost [Fintype V] {E R : Finset (Finset V)} {t : Finset V}
    (ht : t ∈ tri E) (hn : t ∉ tri (E \ R)) :
    ∃ e ∈ R, e ∈ t.powersetCard 2 := by
  classical
  by_contra! h
  exact hn (mem_tri.mpr ⟨(mem_tri.mp ht).1, fun e he =>
    mem_sdiff.mpr ⟨(mem_tri.mp ht).2 he, fun hr => h e hr he⟩⟩)

private theorem cover_join [Fintype V] {E D B C : Finset (Finset V)}
    (hDE : D ⊆ E) (hB : cover D B) (hC : C ⊆ E)
    (h : ∀ t ∈ tri E, t ∉ tri D → ∃ e ∈ B ∪ C, e ⊆ t) :
    cover E (B ∪ C) := by
  refine ⟨union_subset (hB.1.trans hDE) hC, ?_⟩
  intro t ht
  by_cases hd : t ∈ tri D
  · obtain ⟨e, he, hs⟩ := hB.2 t hd
    exact ⟨e, mem_union_left _ he, hs⟩
  · exact h t ht hd

private theorem path_star {W : Finset V} {a b c d e : V}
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
private theorem block_cover {W m : Finset V} (hm : m.card = 2)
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
private theorem block_pack [Fintype V] {D F : Finset (Finset V)} {W : Finset V}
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

private theorem assemble [Fintype V] {D F : Finset (Finset V)} {m : Finset V}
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

private theorem solve_blocks [Fintype V] {D F L : Finset (Finset V)} {m : Finset V}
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

private theorem residual_blocks [Fintype V] {E R Q C : Finset (Finset V)}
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

private theorem upgrade [Fintype V] {E R Q C F L : Finset (Finset V)} {m : Finset V}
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

private theorem triangle_on {s : Finset V} {a b : V}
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

private theorem page [Fintype V] {E : Finset (Finset V)} {K : Finset V} {a b : V}
    (hab : a ≠ b) (ha : a ∈ K) (hb : b ∈ K) (hn : ¬ hidden E K {a,b}) :
    ∃ w ∉ K, ({a,b,w} : Finset V) ∈ tri E := by
  classical
  unfold hidden at hn
  push Not at hn
  obtain ⟨t,ht,hsub,hnot⟩ := hn
  obtain ⟨w,_,_,_,rfl⟩ := triangle_on (mem_tri.mp ht).1 hab hsub
  exact ⟨w,fun hw => hnot (by simp [insert_subset_iff,ha,hb,hw]),ht⟩

private theorem avoid_outside {K : Finset V} {R : Finset (Finset V)} {w a : V}
    (hR : ∀ e ∈ R, e ⊆ K) (hw : w ∉ K) :
    ({a,w} : Finset V) ∉ R := fun he => hw ((pair_sub.mp (hR _ he)).2)

private theorem edges_inside {K : Finset V} {Q : Finset (Finset V)}
    (hQ : ∀ t ∈ Q, t ⊆ K) : ∀ e ∈ edges Q, e ⊆ K := by
  intro e he
  obtain ⟨t,ht,het⟩ := mem_biUnion.mp he
  exact (mem_powersetCard.mp het).1.trans (hQ t ht)

private theorem edges_one {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    edges ({({a,b,c} : Finset V)} : Finset (Finset V)) = {{a,b},{a,c},{b,c}} := by
  ext e
  simp only [edges, mem_biUnion, mem_singleton, exists_eq_left, mem_insert]
  constructor
  · exact face_edges
  · rintro (rfl | rfl | rfl) <;>
      simp [mem_powersetCard, *]

private theorem edges_two {s t : Finset V} :
    edges ({s,t} : Finset (Finset V)) = edges {s} ∪ edges {t} := by
  ext e
  simp [edges]

private theorem edges_three {s t u : Finset V} :
    edges ({s,t,u} : Finset (Finset V)) = edges {s} ∪ edges {t,u} := by
  ext e
  simp [edges]

private theorem missing_pair {D : Finset (Finset V)} {W : Finset V} {a b : V}
    (hW : W.powersetCard 2 ⊆ D) (hab : a ≠ b) (hn : ({a,b} : Finset V) ∉ D) :
    ¬ (a ∈ W ∧ b ∈ W) := fun h => hn (pair_mem hW hab h.1 h.2)

private theorem partition_hit {s A B : Finset V} (hc : s.card = 3) (hs : s ⊆ A ∪ B) :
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

private theorem pair_edges {a b : V} (hab : a ≠ b) :
    ({a,b} : Finset V).powersetCard 2 = {{a,b}} := by
  ext e
  simp only [mem_powersetCard, mem_singleton]
  constructor
  · rintro ⟨hes,hec⟩
    exact eq_of_subset_of_card_le hes (by rw [card_pair hab, hec])
  · rintro rfl
    exact ⟨subset_refl _,card_pair hab⟩

private theorem lost_by_hidden [Fintype V] {E R C : Finset (Finset V)} {K : Finset V}
    (hr : ∀ e ∈ R, e ∈ C ∨ hidden E K e)
    (hi : ∀ t ⊆ K, t.card = 3 → ∃ e ∈ C, e ⊆ t) :
    ∀ t ∈ tri E, t ∉ tri (E \ R) → ∃ e ∈ C, e ⊆ t := by
  intro t ht htn
  obtain ⟨e,hr',he⟩ := lost ht htn
  have hes := (mem_powersetCard.mp he).1
  rcases hr e hr' with h | h
  · exact ⟨e,h,hes⟩
  · exact hi t (h t ht hes) (mem_tri.mp ht).1

private def Peels [Fintype V] (E : Finset (Finset V)) (K : Finset V) :=
  ∀ P : Finset (Finset V), pack E P → (P.card = 1 ∨ P.card = 2) →
    (∀ t ∈ P, t ⊆ K) → slack (E \ edges P) ∨ ∃ L, blocks (E \ edges P) L

private theorem peel_four [Fintype V] {E : Finset (Finset V)} {x a b d : V}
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

private theorem peel_five [Fintype V] {E : Finset (Finset V)} {x a b c d : V}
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

private theorem edge_at {e : Finset V} {x : V} (he : e.card = 2) (hx : x ∈ e) :
    ∃ a, x ≠ a ∧ e = {x,a} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,Finset.pair_comm _ _⟩

private theorem rem_three {K : Finset V} {x a b : V}
    (hx : x ∈ K) (ha : a ∈ K) (hb : b ∈ K) :
    K = {x,a,b} ∪ (K \ {x,a,b}) := by
  ext v
  have hs : ({x,a,b} : Finset V) ⊆ K := by simp [insert_subset_iff,hx,ha,hb]
  simp only [mem_union, mem_sdiff]
  constructor
  · exact fun h => if hm : v ∈ ({x,a,b} : Finset V) then Or.inl hm else Or.inr ⟨h,hm⟩
  · exact fun h => h.elim (fun hm => hs hm) And.left

private theorem four_order {K : Finset V} {x a b : V}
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

private theorem five_order {K : Finset V} {x a b : V}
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

private theorem clique_hidden [Fintype V] {E : Finset (Finset V)} {K : Finset V}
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
