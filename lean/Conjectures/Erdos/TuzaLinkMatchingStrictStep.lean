import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Defs

theorem Conjectures.Erdos.TuzaLinkMatchingStrictStep : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E M : Finset (Finset V)) (v : V) (C : Finset V),
    let triples := (Finset.univ : Finset V).powersetCard 3
    let triangles := fun (D : Finset (Finset V)) =>
      triples.filter (fun t => t.powersetCard 2 ⊆ D)
    let link := E.filter (fun e => v ∉ e ∧
      ∀ x ∈ e, ({v, x} : Finset V) ∈ E)
    let residual := E.filter (fun e => v ∉ e ∧ e ∉ M)
    let isPackingCover := fun (D P B : Finset (Finset V)) =>
      P ⊆ triangles D ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B ⊆ D ∧ (∀ t ∈ triangles D, ∃ e ∈ B, e ⊆ t)
    (∀ e ∈ E, e.card = 2) →
    (triangles E).Nonempty →
    triangles link = ∅ →
    M ⊆ link →
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) →
    (∀ x ∈ C, ({v, x} : Finset V) ∈ E) →
    (∀ e ∈ link, (e ∩ C).Nonempty) →
    M.card = C.card →
    (triangles residual = ∅ ∨
      ∃ P₀ B₀ : Finset (Finset V),
        isPackingCover residual P₀ B₀ ∧ B₀.card + 1 ≤ 2 * P₀.card) →
    ∃ P B : Finset (Finset V), isPackingCover E P B ∧ B.card + 1 ≤ 2 * P.card) := by
  classical
  intro V _ _ E M v C triples triangles link residual isPackingCover hE hnon hfree hM
    hmatching hC hcover hMC hstep
  let spoke (x : V) : Finset V := {v, x}
  let neighbor (x : V) : Prop := spoke x ∈ E
  have hv : ¬ neighbor v := by
    intro h
    have hc := hE (spoke v) h
    simp [spoke] at hc
  have tri {D : Finset (Finset V)} {t : Finset V} :
      t ∈ triangles D ↔ t.card = 3 ∧ t.powersetCard 2 ⊆ D := by
    simp [triangles, triples, Finset.mem_powersetCard]
  have linkData {e : Finset V} (he : e ∈ link) :
      e ∈ E ∧ v ∉ e ∧ ∀ x ∈ e, neighbor x := by
    simpa only [link, Finset.mem_filter] using he
  have mE : M ⊆ E := fun _ he => (linkData (hM he)).1
  have resE : residual ⊆ E := fun _ he => (Finset.mem_filter.mp he).1
  have extend {e t : Finset V} (he : e.card = 2) (ht : t.card = 3) (het : e ⊆ t) :
      ∃ a, a ∉ e ∧ t = insert a e := by
    obtain ⟨a, hat, hae⟩ := Finset.exists_mem_notMem_of_card_lt_card (show e.card < t.card by omega)
    refine ⟨a, hae, (Finset.eq_of_subset_of_card_le (Finset.insert_subset hat het) ?_).symm⟩
    rw [Finset.card_insert_of_notMem hae, he, ht]
  have small {t u : Finset V}
      (h : ∀ q : Finset V, q.card = 2 → q ⊆ t → q ⊆ u → False) :
      (t ∩ u).card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr (fun {x y} hx hy => ?_)
    by_contra hxy
    obtain ⟨hxt, hxu⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyt, hyu⟩ := Finset.mem_inter.mp hy
    exact h {x, y} (Finset.card_eq_two.mpr ⟨x, y, hxy, rfl⟩)
      (Finset.insert_subset hxt (Finset.singleton_subset_iff.mpr hyt))
      (Finset.insert_subset hxu (Finset.singleton_subset_iff.mpr hyu))
  have baseV {t : Finset V} (ht : t ∈ triangles E) (hvt : v ∈ t) :
      t.erase v ∈ link := by
    have hc : (t.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvt, (tri.mp ht).1]
    refine Finset.mem_filter.mpr ⟨(tri.mp ht).2
      (Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, hc⟩), Finset.notMem_erase _ _, ?_⟩
    intro x hx
    obtain ⟨hxv, hxt⟩ := Finset.mem_erase.mp hx
    exact (tri.mp ht).2 (Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hvt (Finset.singleton_subset_iff.mpr hxt),
        Finset.card_eq_two.mpr ⟨v, x, hxv.symm, rfl⟩⟩)
  have throughV {e : Finset V} (he : e ∈ link) : insert v e ∈ triangles E := by
    obtain ⟨heE, hve, hN⟩ := linkData he
    refine tri.mpr ⟨by rw [Finset.card_insert_of_notMem hve, hE e heE], ?_⟩
    intro q hq
    obtain ⟨hqe, hc⟩ := Finset.mem_powersetCard.mp hq
    by_cases hvq : v ∈ q
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      rcases Finset.mem_insert.mp hvq with hvx | hvy
      · subst x
        exact hN y (Finset.mem_of_mem_insert_of_ne (hqe (by simp)) hxy.symm)
      · have hvy : v = y := Finset.mem_singleton.mp hvy
        subst y
        have hx := hN x (Finset.mem_of_mem_insert_of_ne (hqe (by simp)) hxy)
        rw [Finset.pair_comm]
        exact hx
    · have hsub := (Finset.subset_insert_iff_of_notMem hvq).mp hqe
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, hE e heE])
      exact heq ▸ heE
  have away {t : Finset V} (ht : t ∈ triangles E) (hvt : v ∉ t) :
      t ∈ triangles residual ∨ ∃ e ∈ M, e ⊆ t := by
    by_cases h : ∃ e ∈ M, e ⊆ t
    · exact Or.inr h
    · refine Or.inl (tri.mpr ⟨(tri.mp ht).1, ?_⟩)
      intro e he
      have het := (Finset.mem_powersetCard.mp he).1
      exact Finset.mem_filter.mpr ⟨(tri.mp ht).2 he, fun hv' => hvt (het hv'),
        fun hem => h ⟨e, hem, het⟩⟩
  have fullNeighbor {t : Finset V} (ht : t ∈ triangles E) (hvt : v ∉ t) :
      ¬ (∀ x ∈ t, neighbor x) := by
    intro hN
    have ht' : t ∈ triangles link := tri.mpr ⟨(tri.mp ht).1, by
      intro e he
      have het := (Finset.mem_powersetCard.mp he).1
      exact Finset.mem_filter.mpr ⟨(tri.mp ht).2 he, fun hv' => hvt (het hv'),
        fun x hx => hN x (het hx)⟩⟩
    simp [hfree] at ht'
  -- Distinct apices outside the neighborhood leave every common vertex in both bases.
  have overlap {e f : Finset V} {a b : V} (he : e ∈ link) (hf : f ∈ link)
      (ha : ¬ neighbor a) (hb : ¬ neighbor b) (hef : e ≠ f)
      (hab : a ≠ b ∨ Disjoint e f) : ((insert a e) ∩ (insert b f)).card ≤ 1 := by
    by_cases h : a = b
    · subst b
      have hd := hab.resolve_left (fun hn => hn rfl)
      refine Finset.card_le_one_iff.mpr (fun {x y} hx hy => ?_)
      have unique {z : V} (hz : z ∈ insert a e ∩ insert a f) : z = a := by
        by_contra hza
        obtain ⟨hze, hzf⟩ := Finset.mem_inter.mp hz
        exact Finset.disjoint_left.mp hd (Finset.mem_of_mem_insert_of_ne hze hza)
          (Finset.mem_of_mem_insert_of_ne hzf hza)
      exact (unique hx).trans (unique hy).symm
    · refine small (fun q hc hqe hqf => ?_)
      have hae : a ∉ insert b f := by
        intro ham
        exact ha ((linkData hf).2.2 a (Finset.mem_of_mem_insert_of_ne ham h))
      have hbf : b ∉ insert a e := by
        intro hbm
        exact hb ((linkData he).2.2 b (Finset.mem_of_mem_insert_of_ne hbm (Ne.symm h)))
      have hqe' := (Finset.subset_insert_iff_of_notMem (fun hm => hae (hqf hm))).mp hqe
      have hqf' := (Finset.subset_insert_iff_of_notMem (fun hm => hbf (hqe hm))).mp hqf
      have h1 := Finset.eq_of_subset_of_card_le hqe' (by rw [hc, hE e (linkData he).1])
      have h2 := Finset.eq_of_subset_of_card_le hqf' (by rw [hc, hE f (linkData hf).1])
      exact hef (h1.symm.trans h2)
  have pack (apex : {e // e ∈ M} → V)
      (hN : ∀ e, ¬ neighbor (apex e))
      (hT : ∀ e, insert (apex e) e.val ∈ triangles E) :
      let P := M.attach.image (fun e => insert (apex e) e.val)
      P.card = M.card ∧ P ⊆ triangles E ∧
        (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) := by
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective, Finset.card_attach]
      intro e f hef
      change insert (apex e) e.val = insert (apex f) f.val at hef
      apply Subtype.ext
      apply Finset.Subset.antisymm
      · intro x hx
        have hxm : x ∈ insert (apex f) f.val := hef ▸ Finset.mem_insert_of_mem hx
        exact Finset.mem_of_mem_insert_of_ne hxm (fun h => hN f (h ▸ (linkData (hM e.property)).2.2 x hx))
      · intro x hx
        have hxm : x ∈ insert (apex e) e.val := hef.symm ▸ Finset.mem_insert_of_mem hx
        exact Finset.mem_of_mem_insert_of_ne hxm (fun h => hN e (h ▸ (linkData (hM f.property)).2.2 x hx))
    · intro t ht
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
      exact hT e
    · intro t ht u hu htu
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hu
      have hef : e.val ≠ f.val := fun h => htu (congrArg (fun i => insert (apex i) i.val) (Subtype.ext h))
      exact overlap (hM e.property) (hM f.property) (hN e) (hN f) hef
        (Or.inr (hmatching e.val e.property f.val f.property hef))
  let Pᵥ := M.attach.image (fun e => insert v e.val)
  obtain ⟨hPvCard, hPvTri, hPvPack⟩ :=
    pack (fun _ => v) (fun _ => hv) (fun e => throughV (hM e.property))
  change Pᵥ.card = M.card at hPvCard
  let S := C.image spoke
  have hSE : S ⊆ E := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact hC x hx
  have hSCard : S.card ≤ C.card := Finset.card_image_le
  have hitV {t : Finset V} (ht : t ∈ triangles E) (hvt : v ∈ t) :
      ∃ e ∈ S, e ⊆ t := by
    obtain ⟨x, hx⟩ := hcover _ (baseV ht hvt)
    obtain ⟨hxt, hxC⟩ := Finset.mem_inter.mp hx
    exact ⟨spoke x, Finset.mem_image_of_mem spoke hxC,
      Finset.insert_subset hvt (Finset.singleton_subset_iff.mpr (Finset.erase_subset _ _ hxt))⟩
  rcases hstep with hEmpty | ⟨P₀, B₀, ⟨hP₀, hPack₀, hB₀, hHit₀⟩, hStrict₀⟩
  · have hitM {t : Finset V} (ht : t ∈ triangles E) (hvt : v ∉ t) :
        ∃ e ∈ M, e ⊆ t := by
      rcases away ht hvt with hr | hm
      · simp [hEmpty] at hr
      · exact hm
    have hMpos : 0 < M.card := by
      obtain ⟨t, ht⟩ := hnon
      by_cases hvt : v ∈ t
      · obtain ⟨x, hx, _⟩ := hitV ht hvt
        obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx
        rw [hMC]
        exact Finset.card_pos.mpr ⟨y, hy⟩
      · obtain ⟨e, he, _⟩ := hitM ht hvt
        exact Finset.card_pos.mpr ⟨e, he⟩
    by_cases missing : ∃ e ∈ M, ¬ ∃ t ∈ triangles E, v ∉ t ∧ e ⊆ t
    · -- This edge can be dropped from the cover because the spokes hit triangles through v.
      obtain ⟨e, he, hmissing⟩ := missing
      refine ⟨Pᵥ, M.erase e ∪ S, ⟨hPvTri, hPvPack,
        Finset.union_subset (fun _ hf => mE (Finset.mem_erase.mp hf).2) hSE, ?_⟩, ?_⟩
      · intro t ht
        by_cases hvt : v ∈ t
        · obtain ⟨f, hf, hft⟩ := hitV ht hvt
          exact ⟨f, Finset.mem_union_right _ hf, hft⟩
        · obtain ⟨f, hf, hft⟩ := hitM ht hvt
          have hfe : f ≠ e := fun h => hmissing ⟨t, ht, hvt, h ▸ hft⟩
          exact ⟨f, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfe, hf⟩), hft⟩
      · have hbound := Finset.card_union_le (M.erase e) S
        rw [Finset.card_erase_of_mem he] at hbound
        omega
    · by_cases hAll : link ⊆ M
      · refine ⟨Pᵥ, M, ⟨hPvTri, hPvPack, mE, ?_⟩, by omega⟩
        intro t ht
        by_cases hvt : v ∈ t
        · exact ⟨t.erase v, hAll (baseV ht hvt), Finset.erase_subset _ _⟩
        · exact hitM ht hvt
      · obtain ⟨f, hf, hfM⟩ : ∃ f ∈ link, f ∉ M := by
          by_contra h
          exact hAll (fun e he => by
            by_contra heM
            exact h ⟨e, he, heM⟩)
        -- The triangle-free link forces each witness apex outside the neighborhood.
        have witnesses (e : {e // e ∈ M}) :
            ∃ a : V, ¬ neighbor a ∧ v ∉ insert a e.val ∧ insert a e.val ∈ triangles E := by
          have hExists : ∃ t ∈ triangles E, v ∉ t ∧ e.val ⊆ t := by
            by_contra h
            exact missing ⟨e.val, e.property, h⟩
          obtain ⟨t, ht, hvt, het⟩ := hExists
          obtain ⟨a, _, rfl⟩ := extend (hE e.val (mE e.property)) (tri.mp ht).1 het
          refine ⟨a, ?_, hvt, ht⟩
          intro ha
          apply fullNeighbor ht hvt
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ha
          · exact (linkData (hM e.property)).2.2 x hx
        let apex (e : {e // e ∈ M}) : V := Classical.choose (witnesses e)
        have data (e : {e // e ∈ M}) :
            ¬ neighbor (apex e) ∧ v ∉ insert (apex e) e.val ∧
              insert (apex e) e.val ∈ triangles E := Classical.choose_spec (witnesses e)
        let Q := M.attach.image (fun e => insert (apex e) e.val)
        obtain ⟨hQCard, hQTri, hQPack⟩ :=
          pack apex (fun e => (data e).1) (fun e => (data e).2.2)
        change Q.card = M.card at hQCard
        have hnew : insert v f ∉ Q := by
          intro h
          obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
          exact (data e).2.1 (he.symm ▸ Finset.mem_insert_self v f)
        have hcross {t : Finset V} (ht : t ∈ Q) : (t ∩ insert v f).card ≤ 1 := by
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ht
          have hav : apex e ≠ v := fun h => (data e).2.1 (h ▸ Finset.mem_insert_self (apex e) e.val)
          exact overlap (hM e.property) hf (data e).1 hv (fun h => hfM (h ▸ e.property)) (Or.inl hav)
        refine ⟨insert (insert v f) Q, M ∪ S,
          ⟨Finset.insert_subset (throughV hf) hQTri, ?_, Finset.union_subset mE hSE, ?_⟩, ?_⟩
        · intro t ht u hu htu
          rcases Finset.mem_insert.mp ht with rfl | ht
          · have hu' := (Finset.mem_insert.mp hu).resolve_left (Ne.symm htu)
            rw [Finset.inter_comm]
            exact hcross hu'
          · rcases Finset.mem_insert.mp hu with rfl | hu
            · exact hcross ht
            · exact hQPack t ht u hu htu
        · intro t ht
          by_cases hvt : v ∈ t
          · obtain ⟨e, he, het⟩ := hitV ht hvt
            exact ⟨e, Finset.mem_union_right _ he, het⟩
          · obtain ⟨e, he, het⟩ := hitM ht hvt
            exact ⟨e, Finset.mem_union_left _ he, het⟩
        · rw [Finset.card_insert_of_notMem hnew, hQCard]
          have := Finset.card_union_le M S
          omega
  · -- A shared edge would be the matching edge, which is absent from the residual.
    have hcross {t u : Finset V} (ht : t ∈ P₀) (hu : u ∈ Pᵥ) : (t ∩ u).card ≤ 1 := by
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu
      refine small (fun q hc hqt hqu => ?_)
      have hqr := Finset.mem_filter.mp ((tri.mp (hP₀ ht)).2
        (Finset.mem_powersetCard.mpr ⟨hqt, hc⟩))
      have hqe := (Finset.subset_insert_iff_of_notMem hqr.2.1).mp hqu
      have heq := Finset.eq_of_subset_of_card_le hqe (by rw [hc, hE e.val (mE e.property)])
      exact hqr.2.2 (heq.symm ▸ e.property)
    have hDisj : Disjoint P₀ Pᵥ := Finset.disjoint_left.mpr (by
      intro t ht hu
      have hh := hcross ht hu
      rw [Finset.inter_self, (tri.mp (hP₀ ht)).1] at hh
      omega)
    refine ⟨P₀ ∪ Pᵥ, (B₀ ∪ M) ∪ S, ⟨?_, ?_,
      Finset.union_subset (Finset.union_subset (fun _ he => resE (hB₀ he)) mE) hSE, ?_⟩, ?_⟩
    · exact Finset.union_subset (fun _ ht => tri.mpr
        ⟨(tri.mp (hP₀ ht)).1, fun _ he => resE ((tri.mp (hP₀ ht)).2 he)⟩) hPvTri
    · intro t ht u hu htu
      rcases Finset.mem_union.mp ht with ht | ht <;> rcases Finset.mem_union.mp hu with hu | hu
      · exact hPack₀ t ht u hu htu
      · exact hcross ht hu
      · rw [Finset.inter_comm]
        exact hcross hu ht
      · exact hPvPack t ht u hu htu
    · intro t ht
      by_cases hvt : v ∈ t
      · obtain ⟨e, he, het⟩ := hitV ht hvt
        exact ⟨e, Finset.mem_union_right _ he, het⟩
      · rcases away ht hvt with hr | hm
        · obtain ⟨e, he, het⟩ := hHit₀ t hr
          exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ he), het⟩
        · obtain ⟨e, he, het⟩ := hm
          exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ he), het⟩
    · rw [Finset.card_union_of_disjoint hDisj, hPvCard]
      have := Finset.card_union_le B₀ M
      have := Finset.card_union_le (B₀ ∪ M) S
      omega
