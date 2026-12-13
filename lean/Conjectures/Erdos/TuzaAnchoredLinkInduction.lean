import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Defs

open Finset

theorem Conjectures.Erdos.TuzaAnchoredLinkInduction : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)),
    let tri := fun D : Finset (Finset V) =>
      ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
    let supp := fun F : Finset (Finset V) => F.biUnion (fun e => e)
    let cert := fun (L M : Finset (Finset V)) (C : Finset V) =>
      M.Nonempty ∧ M ⊆ L ∧ C ⊆ supp L ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ L \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty)
    (∀ e ∈ E, e.card = 2) →
    (∀ D : Finset (Finset V), D ⊆ E → D.Nonempty →
      (∀ e ∈ D, 2 ≤ ((tri D).filter (fun t => e ⊆ t)).card) →
      ∃ v ∈ supp D,
        let L := D.filter (fun e => v ∉ e ∧ ∀ x ∈ e, ({v, x} : Finset V) ∈ D)
        ∃ (M : Finset (Finset V)) (C : Finset V), cert L M C) →
    ∃ (P : Finset (Finset V)) (B : Finset (Finset V)),
      P ⊆ tri E ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B ⊆ E ∧ (∀ t ∈ tri E, ∃ e ∈ B, e ⊆ t) ∧
      B.card ≤ 2 * P.card) := by
  classical
  intro V _ _ E tri supp cert hE hcert
  have tri_mem {D : Finset (Finset V)} {t : Finset V} :
      t ∈ tri D ↔ t.card = 3 ∧ t.powersetCard 2 ⊆ D := by
    simp only [tri, mem_filter, mem_powersetCard, subset_univ, true_and]
  have tri_mono {D F : Finset (Finset V)} (h : D ⊆ F) : tri D ⊆ tri F := by
    intro t ht
    obtain ⟨hc, he⟩ := tri_mem.mp ht
    exact tri_mem.mpr ⟨hc, he.trans h⟩
  have three_edges {t : Finset V} (ht : t.card = 3) : (t.powersetCard 2).card = 3 := by
    rw [card_powersetCard, ht]
    decide
  have spoke_shape {v : V} {e : Finset V} (hc : e.card = 2) (hv : v ∈ e) :
      ∃ x ∈ e, x ≠ v ∧ ({v, x} : Finset V) = e := by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    rcases (show v = a ∨ v = b by simpa only [mem_insert, mem_singleton] using hv) with rfl | rfl
    · exact ⟨b, by simp, hab.symm, rfl⟩
    · exact ⟨a, by simp, hab, pair_comm _ _⟩
  let packing (P : Finset (Finset V)) :=
    ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1
  let result (D : Finset (Finset V)) :=
    ∃ P B : Finset (Finset V),
      P ⊆ tri D ∧ packing P ∧ B ⊆ D ∧
      (∀ t ∈ tri D, ∃ e ∈ B, e ⊆ t) ∧ B.card ≤ 2 * P.card
  change result E
  suffices all : ∀ D ⊆ E, result D from all E (Subset.refl E)
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro hDE
    -- Extend a solution on the remaining edges by a packing whose edges were removed.
    have extend (R Q A : Finset (Finset V)) (hR : ∃ e ∈ R, e ∈ D)
        (hQ : Q ⊆ tri D) (hQpack : packing Q)
        (hremoved : ∀ t ∈ Q, t.powersetCard 2 ⊆ R)
        (hA : A ⊆ D) (hcost : A.card ≤ 2 * Q.card)
        (hlost : ∀ t ∈ tri D, ∀ e ∈ R, e ∈ t.powersetCard 2 → ∃ f ∈ A, f ⊆ t) :
        result D := by
      have hsub : D \ R ⊆ D := fun _ he => (mem_sdiff.mp he).1
      have hstrict : D \ R ⊂ D := by
        obtain ⟨e, heR, heD⟩ := hR
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => ?_⟩
        have he : e ∈ D \ R := h.symm ▸ heD
        exact (mem_sdiff.mp he).2 heR
      obtain ⟨P, B, hP, hPpack, hB, hcover, hbound⟩ := ih (D \ R) hstrict (hsub.trans hDE)
      have cross (t : Finset V) (ht : t ∈ Q) (u : Finset V) (hu : u ∈ P) :
          (t ∩ u).card ≤ 1 := by
        by_contra! h
        obtain ⟨e, he, hc⟩ := exists_subset_card_eq (show 2 ≤ (t ∩ u).card by omega)
        have het : e ∈ t.powersetCard 2 :=
          mem_powersetCard.mpr ⟨fun _ hx => (mem_inter.mp (he hx)).1, hc⟩
        have heu : e ∈ u.powersetCard 2 :=
          mem_powersetCard.mpr ⟨fun _ hx => (mem_inter.mp (he hx)).2, hc⟩
        exact (mem_sdiff.mp ((tri_mem.mp (hP hu)).2 heu)).2 (hremoved t ht het)
      have hdisj : Disjoint Q P := by
        refine disjoint_left.mpr (fun t ht hu => ?_)
        have h := cross t ht t hu
        rw [inter_self, (tri_mem.mp (hQ ht)).1] at h
        omega
      refine ⟨Q ∪ P, A ∪ B, union_subset hQ (hP.trans (tri_mono hsub)), ?_,
        union_subset hA (hB.trans hsub), ?_, ?_⟩
      · intro t ht u hu hne
        rcases mem_union.mp ht with ht | ht <;> rcases mem_union.mp hu with hu | hu
        · exact hQpack t ht u hu hne
        · exact cross t ht u hu
        · rw [inter_comm]
          exact cross u hu t ht
        · exact hPpack t ht u hu hne
      · intro t ht
        by_cases hremain : t ∈ tri (D \ R)
        · obtain ⟨e, he, het⟩ := hcover t hremain
          exact ⟨e, mem_union_right A he, het⟩
        · have hmeet : ∃ e ∈ R, e ∈ t.powersetCard 2 := by
            by_contra! havoid
            apply hremain
            refine tri_mem.mpr ⟨(tri_mem.mp ht).1, ?_⟩
            exact fun e he => mem_sdiff.mpr ⟨(tri_mem.mp ht).2 he,
              fun heR => havoid e heR he⟩
          obtain ⟨e, heR, het⟩ := hmeet
          obtain ⟨f, hf, hft⟩ := hlost t ht e heR het
          exact ⟨f, mem_union_left B hf, hft⟩
      · rw [card_union_of_disjoint hdisj]
        have h := card_union_le A B
        omega
    by_cases hd : D.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at hd
      subst D
      refine ⟨∅, ∅, empty_subset _, ?_, empty_subset _, ?_, by simp⟩
      · simp [packing]
      · intro t ht
        obtain ⟨hc, he⟩ := tri_mem.mp ht
        have h := card_le_card he
        rw [three_edges hc, card_empty] at h
        omega
    by_cases hlow : ∃ e ∈ D, ((tri D).filter (fun t => e ⊆ t)).card < 2
    · obtain ⟨e, heD, heLow⟩ := hlow
      let T := (tri D).filter (fun t => e ⊆ t)
      change T.card < 2 at heLow
      by_cases hzero : T.card = 0
      · refine extend {e} ∅ ∅ ⟨e, by simp, heD⟩ (empty_subset _) (by simp [packing])
          (by simp) (empty_subset _) (by simp) ?_
        intro t ht f hf hft
        have hfe := mem_singleton.mp hf
        subst f
        have htT : t ∈ T := mem_filter.mpr ⟨ht, (mem_powersetCard.mp hft).1⟩
        rw [card_eq_zero.mp hzero] at htT
        exact (notMem_empty t htT).elim
      · have hone : T.card = 1 := by omega
        obtain ⟨t, htT⟩ := card_eq_one.mp hone
        have ht : t ∈ T := by rw [htT]; simp
        obtain ⟨htD, het⟩ := mem_filter.mp ht
        let R := t.powersetCard 2
        have heR : e ∈ R := mem_powersetCard.mpr ⟨het, hE e (hDE heD)⟩
        have hAcard : (R.erase e).card = 2 := by
          rw [card_erase_of_mem heR, three_edges (tri_mem.mp htD).1]
        refine extend R {t} (R.erase e) ⟨e, heR, heD⟩ (singleton_subset_iff.mpr htD)
          (by simp [packing]) ?_ ((erase_subset _ _).trans (tri_mem.mp htD).2)
          (by simp [hAcard]) ?_
        · intro u hu
          rw [mem_singleton.mp hu]
        · intro u hu f hf hfu
          by_cases hfe : f = e
          · subst f
            have huT : u ∈ T := mem_filter.mpr ⟨hu, (mem_powersetCard.mp hfu).1⟩
            rw [htT] at huT
            obtain rfl := mem_singleton.mp huT
            obtain ⟨g, hg⟩ := card_pos.mp (show 0 < (R.erase e).card by rw [hAcard]; decide)
            exact ⟨g, hg, (mem_powersetCard.mp (mem_erase.mp hg).2).1⟩
          · exact ⟨f, mem_erase.mpr ⟨hfe, hf⟩, (mem_powersetCard.mp hfu).1⟩
    · have hhigh : ∀ e ∈ D, 2 ≤ ((tri D).filter (fun t => e ⊆ t)).card := by
        intro e he
        exact Nat.le_of_not_gt (fun h => hlow ⟨e, he, h⟩)
      obtain ⟨v, _, M, C, hM, hML, hCL, hCM, hmatch, hmeet⟩ := hcert D hDE hd hhigh
      let L := D.filter (fun e => v ∉ e ∧ ∀ x ∈ e, ({v, x} : Finset V) ∈ D)
      have link {e : Finset V} (he : e ∈ L) :
          e ∈ D ∧ v ∉ e ∧ ∀ x ∈ e, ({v, x} : Finset V) ∈ D := mem_filter.mp he
      have linkM {e : Finset V} (he : e ∈ M) :
          e ∈ D ∧ v ∉ e ∧ ∀ x ∈ e, ({v, x} : Finset V) ∈ D := link (hML he)
      let spoke (x : V) : Finset V := {v, x}
      let R := M ∪ (supp M).image spoke
      let Q := M.image (insert v)
      let A := M ∪ C.image spoke
      have edges {e : Finset V} (he : e ∈ M) : (insert v e).powersetCard 2 ⊆ R := by
        intro f hf
        obtain ⟨hfe, hfc⟩ := mem_powersetCard.mp hf
        by_cases hvf : v ∈ f
        · obtain ⟨x, hxf, hxv, rfl⟩ := spoke_shape hfc hvf
          have hxe : x ∈ e := (mem_insert.mp (hfe hxf)).resolve_left hxv
          exact mem_union_right M (mem_image.mpr ⟨x, mem_biUnion.mpr ⟨e, he, hxe⟩, rfl⟩)
        · have hfsub : f ⊆ e := fun x hx =>
            (mem_insert.mp (hfe hx)).resolve_left (fun h => hvf (h ▸ hx))
          have hEq : f = e :=
            eq_of_subset_of_card_le hfsub (by rw [hfc, hE e (hDE (linkM he).1)])
          exact mem_union_left _ (hEq.symm ▸ he)
      have hRD : R ⊆ D := by
        intro f hf
        rcases mem_union.mp hf with hf | hf
        · exact (linkM hf).1
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
          obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
          exact (linkM he).2.2 x hxe
      have hQD : Q ⊆ tri D := by
        intro t ht
        obtain ⟨e, he, rfl⟩ := mem_image.mp ht
        refine tri_mem.mpr ⟨?_, (edges he).trans hRD⟩
        rw [card_insert_of_notMem (linkM he).2.1, hE e (hDE (linkM he).1)]
      have hQpack : packing Q := by
        intro t ht u hu htu
        obtain ⟨e, he, rfl⟩ := mem_image.mp ht
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hu
        have hef : e ≠ f := fun h => htu (congrArg (insert v) h)
        have hxv : ∀ x ∈ insert v e ∩ insert v f, x = v := by
          intro x hx
          obtain ⟨hxe, hxf⟩ := mem_inter.mp hx
          by_contra h
          exact disjoint_left.mp (hmatch e he f hf hef)
            ((mem_insert.mp hxe).resolve_left h) ((mem_insert.mp hxf).resolve_left h)
        exact card_le_one.mpr (fun x hx y hy => (hxv x hx).trans (hxv y hy).symm)
      have hQcard : Q.card = M.card := by
        apply card_image_of_injOn
        intro e he f hf h
        have herase (g : Finset V) (hg : g ∈ M) : (insert v g).erase v = g := by
          rw [erase_insert (linkM hg).2.1]
        exact (herase e he).symm.trans ((congrArg (fun t : Finset V => t.erase v) h).trans (herase f hf))
      have hAD : A ⊆ D := by
        intro f hf
        rcases mem_union.mp hf with hf | hf
        · exact (linkM hf).1
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
          obtain ⟨e, he, hxe⟩ := mem_biUnion.mp (hCL hx)
          exact (link he).2.2 x hxe
      have hcost : A.card ≤ 2 * Q.card := by
        change (M ∪ C.image spoke).card ≤ 2 * Q.card
        have hu := card_union_le M (C.image spoke)
        have hi := card_image_le (s := C) (f := spoke)
        rw [hQcard]
        omega
      obtain ⟨e₀, he₀⟩ := hM
      refine extend R Q A ⟨e₀, mem_union_left _ he₀, (linkM he₀).1⟩ hQD hQpack
        ?_ hAD hcost ?_
      · intro t ht
        obtain ⟨e, he, rfl⟩ := mem_image.mp ht
        exact edges he
      · intro t ht f hf hft
        obtain ⟨hc, htD⟩ := tri_mem.mp ht
        have hsub := (mem_powersetCard.mp hft).1
        rcases mem_union.mp hf with hf | hf
        · exact ⟨f, mem_union_left _ hf, hsub⟩
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
          have hvt : v ∈ t := hsub (by simp [spoke])
          have hxt : x ∈ t := hsub (by simp [spoke])
          have hxv : x ≠ v := by
            obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
            exact fun h => (linkM he).2.1 (h ▸ hxe)
          have hOpp : t.erase v ∈ L := by
            have hoop : t.erase v ∈ t.powersetCard 2 :=
              mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hvt, hc]⟩
            refine mem_filter.mpr ⟨htD hoop, notMem_erase _ _, ?_⟩
            intro y hy
            obtain ⟨hyv, hyt⟩ := mem_erase.mp hy
            exact htD (mem_powersetCard.mpr ⟨
              insert_subset_iff.mpr ⟨hvt, singleton_subset_iff.mpr hyt⟩, card_pair hyv.symm⟩)
          by_cases hOppM : t.erase v ∈ M
          · exact ⟨t.erase v, mem_union_left _ hOppM, erase_subset _ _⟩
          · have hTouch : (t.erase v ∩ supp M).Nonempty :=
              ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hxv, hxt⟩, hx⟩⟩
            obtain ⟨y, hy⟩ := hmeet (t.erase v) (mem_sdiff.mpr ⟨hOpp, hOppM⟩) hTouch
            obtain ⟨hye, hyC⟩ := mem_inter.mp hy
            exact ⟨spoke y, mem_union_right M (mem_image.mpr ⟨y, hyC, rfl⟩),
              insert_subset_iff.mpr ⟨hvt, singleton_subset_iff.mpr (erase_subset _ _ hye)⟩⟩
