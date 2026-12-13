import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Conjectures.Erdos.TuzaCriticalEdgeSubgraph.Part2

open Finset
open scoped BigOperators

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
          obtain ⟨w,hwa,hwb,rfl,haw,hbw⟩ := TuzaUnsupportedPair.page hab ht het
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
    obtain ⟨w,hwa,hwb,rfl,haw,hbw⟩ := TuzaUnsupportedPair.page hab (mem_filter.mp ht).1 (mem_filter.mp ht).2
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
      obtain ⟨w,hwp,hwq,rfl,epw,eqw⟩ := TuzaUnsupportedPair.page hpq ht hs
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


open scoped BigOperators

-- Lifting a block decomposition after the deletion of a triangle.
namespace TuzaBlockTripleLiftAux

lemma k4_pack_le_one {V : Type} [DecidableEq V] {W : Finset V} {P : Finset (Finset V)}
    (hW : W.card = 4)
    (hP : ∀ t ∈ P, t ⊆ W ∧ t.card = 3)
    (hdisj : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) :
    P.card ≤ 1 := by
  by_contra h
  have h2 : 1 < P.card := by omega
  obtain ⟨t, ht, u, hu, htu⟩ := Finset.one_lt_card.mp h2
  have htu_sub : t ∪ u ⊆ W := Finset.union_subset (hP t ht).1 (hP u hu).1
  have hle : (t ∪ u).card ≤ 4 := (Finset.card_le_card htu_sub).trans hW.le
  have hint : (t ∩ u).card ≤ 1 := hdisj t ht u hu htu
  have hcard := Finset.card_union_add_card_inter t u
  have ht3 := (hP t ht).2
  have hu3 := (hP u hu).2
  omega

lemma k4_cover_ge_two {V : Type} [DecidableEq V] {W : Finset V} {B : Finset (Finset V)}
    (hW : W.card = 4)
    (hB2 : ∀ e ∈ B, e.card = 2)
    (hcov : ∀ t ⊆ W, t.card = 3 → ∃ e ∈ B, e ⊆ t) :
    2 ≤ B.card := by
  by_contra h
  have hle1 : B.card ≤ 1 := by omega
  rcases B.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · obtain ⟨t, htW, ht3⟩ := Finset.exists_subset_card_eq (show 3 ≤ W.card by omega)
    obtain ⟨e, he, _⟩ := hcov t htW ht3
    exact Finset.notMem_empty e he
  · have hBeq : B = {e} := by
      ext f
      simp only [Finset.mem_singleton]
      exact ⟨fun hf => Finset.card_le_one.mp hle1 _ hf _ he, fun hfe => hfe ▸ he⟩
    have he2 : e.card = 2 := hB2 e he
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    by_cases huW : u ∈ W
    · have ht3 : (W.erase u).card = 3 := by rw [Finset.card_erase_of_mem huW, hW]
      obtain ⟨f, hfB, hft⟩ := hcov (W.erase u) (Finset.erase_subset u W) ht3
      rw [hBeq, Finset.mem_singleton] at hfB
      subst hfB
      exact (Finset.notMem_erase u W) (hft hu)
    · obtain ⟨t, htW, ht3⟩ := Finset.exists_subset_card_eq (show 3 ≤ W.card by omega)
      obtain ⟨f, hfB, hft⟩ := hcov t htW ht3
      rw [hBeq, Finset.mem_singleton] at hfB
      subst hfB
      exact huW (htW (hft hu))

lemma k5_pack_le_two {V : Type} [DecidableEq V] {W : Finset V} {P : Finset (Finset V)}
    (hW : W.card = 5)
    (hP : ∀ t ∈ P, t ⊆ W ∧ t.card = 3)
    (hdisj : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) :
    P.card ≤ 2 := by
  by_contra h
  have h3 : 2 < P.card := by omega
  obtain ⟨t1, ht1, P1, hP1sub, hP1card⟩ :
      ∃ t1 ∈ P, ∃ P1 ⊆ P.erase t1, P1.card = 2 := by
    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have hcard : 2 ≤ (P.erase t1).card := by rw [Finset.card_erase_of_mem ht1]; omega
    obtain ⟨P1, hP1sub, hP1card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨t1, ht1, P1, hP1sub, hP1card⟩
  obtain ⟨t2, ht2', t3, ht3', h23⟩ := Finset.one_lt_card.mp (by omega : 1 < P1.card)
  have ht2 : t2 ∈ P := Finset.mem_of_mem_erase (hP1sub ht2')
  have ht3 : t3 ∈ P := Finset.mem_of_mem_erase (hP1sub ht3')
  have h12 : t1 ≠ t2 := (Finset.mem_erase.mp (hP1sub ht2')).1.symm
  have h13 : t1 ≠ t3 := (Finset.mem_erase.mp (hP1sub ht3')).1.symm
  have h12_union : (t1 ∪ t2).card = 5 := by
    have hle : (t1 ∪ t2).card ≤ 5 :=
      (Finset.card_le_card (Finset.union_subset (hP t1 ht1).1 (hP t2 ht2).1)).trans hW.le
    have hint : (t1 ∩ t2).card ≤ 1 := hdisj t1 ht1 t2 ht2 h12
    have hcard := Finset.card_union_add_card_inter t1 t2
    have h1 := (hP t1 ht1).2
    have h2 := (hP t2 ht2).2
    omega
  have hWeq : t1 ∪ t2 = W :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset (hP t1 ht1).1 (hP t2 ht2).1)
      (by rw [h12_union, hW])
  have ht3sub : t3 ⊆ (t3 ∩ t1) ∪ (t3 ∩ t2) := by
    intro x hx
    have hxW : x ∈ t1 ∪ t2 := hWeq.symm ▸ (hP t3 ht3).1 hx
    rcases Finset.mem_union.mp hxW with hx1 | hx2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx2⟩)
  have h3le : t3.card ≤ (t3 ∩ t1).card + (t3 ∩ t2).card :=
    (Finset.card_le_card ht3sub).trans (Finset.card_union_le _ _)
  have hi1 : (t3 ∩ t1).card ≤ 1 := hdisj t3 ht3 t1 ht1 h13.symm
  have hi2 : (t3 ∩ t2).card ≤ 1 := hdisj t3 ht3 t2 ht2 h23.symm
  have ht3c := (hP t3 ht3).2
  omega

lemma k5_cover_ge_four {V : Type} [DecidableEq V] {W : Finset V} {B : Finset (Finset V)}
    (hW : W.card = 5)
    (hB : B ⊆ W.powersetCard 2)
    (hcov : ∀ t ⊆ W, t.card = 3 → ∃ e ∈ B, e ⊆ t) :
    4 ≤ B.card := by
  by_contra h
  have hB3 : B.card ≤ 3 := by omega
  have hsum : ∑ v ∈ W, (B.filter (fun e => v ∈ e)).card = 2 * B.card := by
    have h1 : ∑ v ∈ W, (B.filter (fun e => v ∈ e)).card =
        ∑ v ∈ W, ∑ e ∈ B, if v ∈ e then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ e ∈ B, ∑ v ∈ W, (if v ∈ e then 1 else 0) = ∑ _e ∈ B, 2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have heW := Finset.mem_powersetCard.mp (hB he)
      rw [← Finset.card_filter]
      have hfeq : W.filter (fun v => v ∈ e) = e := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun hv => hv.2, fun hv => ⟨heW.1 hv, hv⟩⟩
      rw [hfeq, heW.2]
    rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.cast_id]
  have hex_deg : ∃ v ∈ W, (B.filter (fun e => v ∈ e)).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge : ∑ _v ∈ W, 2 ≤ ∑ v ∈ W, (B.filter (fun e => v ∈ e)).card :=
      Finset.sum_le_sum fun v hv => hall v hv
    rw [Finset.sum_const, hW, nsmul_eq_mul, hsum] at hge
    omega
  obtain ⟨v, hvW, hvdeg⟩ := hex_deg
  have hsub_of_no_inc : ∀ U ⊆ W.erase v, (∀ e ∈ B, v ∈ e → Disjoint e U) →
      U.powersetCard 2 ⊆ B := by
    intro U hUW hno e he
    have heU := Finset.mem_powersetCard.mp he
    have hvnotU : v ∉ U := fun hv => (Finset.notMem_erase v W) (hUW hv)
    have hvnote : v ∉ e := fun hv => hvnotU (heU.1 hv)
    have htW : insert v e ⊆ W :=
      Finset.insert_subset hvW (heU.1.trans (hUW.trans (Finset.erase_subset v W)))
    have ht3 : (insert v e).card = 3 := by rw [Finset.card_insert_of_notMem hvnote, heU.2]
    obtain ⟨f, hfB, hft⟩ := hcov (insert v e) htW ht3
    have hf2 : f.card = 2 := (Finset.mem_powersetCard.mp (hB hfB)).2
    have hvnf : v ∉ f := by
      intro hvf
      have hfe_sub : f.erase v ⊆ e := by
        intro x hx
        have hxf := (Finset.mem_erase.mp hx).2
        have hxv := (Finset.mem_erase.mp hx).1
        exact (Finset.mem_insert.mp (hft hxf)).resolve_left hxv
      have hpos : 0 < (f.erase v).card := by rw [Finset.card_erase_of_mem hvf, hf2]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact Finset.disjoint_left.mp (hno f hfB hvf) (Finset.mem_of_mem_erase hx) (heU.1 (hfe_sub hx))
    have hfe : f ⊆ e := by
      intro x hx
      have hxv : x ≠ v := fun h => hvnf (h ▸ hx)
      exact (Finset.mem_insert.mp (hft hx)).resolve_left hxv
    have heq : f = e := Finset.eq_of_subset_of_card_le hfe (by rw [hf2, heU.2])
    exact heq ▸ hfB
  rcases Nat.eq_zero_or_pos (B.filter (fun e => v ∈ e)).card with h0 | h1
  · have hno : ∀ e ∈ B, v ∈ e → Disjoint e (W.erase v) := fun e he hv => by
      have : e ∈ B.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he, hv⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact (Finset.notMem_empty e this).elim
    have hsub : (W.erase v).powersetCard 2 ⊆ B :=
      hsub_of_no_inc (W.erase v) Finset.Subset.rfl hno
    have hcard : ((W.erase v).powersetCard 2).card ≤ B.card := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hvW, hW] at hcard
    have hch : Nat.choose (5 - 1) 2 = 6 := by decide
    omega
  · obtain ⟨e0, he0⟩ := Finset.card_pos.mp h1
    have he0B : e0 ∈ B := (Finset.mem_filter.mp he0).1
    have hve0 : v ∈ e0 := (Finset.mem_filter.mp he0).2
    have he0eq : B.filter (fun e => v ∈ e) = {e0} := by
      ext f
      simp only [Finset.mem_singleton]
      exact ⟨fun hf => Finset.card_le_one.mp hvdeg _ hf _ he0, fun hfe => hfe ▸ he0⟩
    have he02 : e0.card = 2 := (Finset.mem_powersetCard.mp (hB he0B)).2
    have hpos : 0 < (e0.erase v).card := by rw [Finset.card_erase_of_mem hve0, he02]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hue0 : u ∈ e0 := (Finset.mem_erase.mp hu).2
    have huW : u ∈ W.erase v :=
      Finset.mem_erase.mpr ⟨huv, (Finset.mem_powersetCard.mp (hB he0B)).1 hue0⟩
    let U : Finset V := (W.erase v).erase u
    have hUcard : U.card = 3 := by
      rw [Finset.card_erase_of_mem huW, Finset.card_erase_of_mem hvW, hW]
    have hno : ∀ e ∈ B, v ∈ e → Disjoint e U := by
      intro e he hve
      have heq : e = e0 := Finset.mem_singleton.mp (he0eq ▸ Finset.mem_filter.mpr ⟨he, hve⟩)
      subst heq
      rw [Finset.disjoint_left]
      intro x hxe hxU
      have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxU)).1
      have hxu : x ≠ u := (Finset.mem_erase.mp hxU).1
      have hsub3 : ({v, u, x} : Finset V) ⊆ e := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hve0
        · exact hue0
        · exact hxe
      have h3 : ({v, u, x} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv.symm, hxv.symm]),
          Finset.card_insert_of_notMem (by simp [hxu.symm]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub3
      omega
    have hsub : U.powersetCard 2 ⊆ B := hsub_of_no_inc U (Finset.erase_subset u _) hno
    have he0not : e0 ∉ U.powersetCard 2 := fun h => by
      have hvU : v ∈ U := (Finset.mem_powersetCard.mp h).1 hve0
      exact (Finset.notMem_erase v W) (Finset.mem_of_mem_erase hvU)
    have hsub2 : insert e0 (U.powersetCard 2) ⊆ B := Finset.insert_subset he0B hsub
    have hcard := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem he0not, Finset.card_powersetCard, hUcard] at hcard
    have hch : Nat.choose 3 2 = 3 := by decide
    omega

lemma k4_exists_pack_avoid_star {V : Type} [DecidableEq V] (W : Finset V)
    (hW : W.card = 4) (v : V) :
    ∃ P : Finset (Finset V), P.card = 1 ∧ (∀ t ∈ P, t ⊆ W ∧ t.card = 3 ∧ v ∉ t) := by
  by_cases hv : v ∈ W
  · refine ⟨{W.erase v}, Finset.card_singleton _, fun t ht => ?_⟩
    rw [Finset.mem_singleton.mp ht]
    exact ⟨Finset.erase_subset v W, by rw [Finset.card_erase_of_mem hv, hW], Finset.notMem_erase v W⟩
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    refine ⟨{W.erase u}, Finset.card_singleton _, fun t ht => ?_⟩
    rw [Finset.mem_singleton.mp ht]
    exact ⟨Finset.erase_subset u W, by rw [Finset.card_erase_of_mem hu, hW],
      fun h => hv (Finset.mem_of_mem_erase h)⟩

lemma k5_exists_pack_avoid_two_star {V : Type} [DecidableEq V] (W : Finset V)
    (hW : W.card = 5) (v u1 u2 : V) :
    ∃ P : Finset (Finset V), P.card = 2 ∧
      (∀ t ∈ P, t ⊆ W ∧ t.card = 3) ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ P, ∀ e : Finset V, e.card = 2 → v ∈ e → e ⊆ {v, u1, u2} → ¬ e ⊆ t) := by
  by_cases hvW : v ∈ W
  · let W' : Finset V := W.erase v
    have hW' : W'.card = 4 := by rw [Finset.card_erase_of_mem hvW, hW]
    let S0 : Finset V := ({u1, u2} : Finset V) ∩ W'
    have hS0sub : S0 ⊆ W' := Finset.inter_subset_right
    have hS0card : S0.card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans
        ((Finset.card_insert_le u1 {u2}).trans (by simp))
    have hexAB : ∃ A ⊆ W', S0 ⊆ A ∧ A.card = 2 := by
      have hdiff : 2 - S0.card ≤ (W' \ S0).card := by
        rw [Finset.card_sdiff_of_subset hS0sub, hW']; omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hdiff
      have hdisj : Disjoint S0 R := Finset.disjoint_sdiff.mono_right hRsub
      refine ⟨S0 ∪ R, Finset.union_subset hS0sub (hRsub.trans Finset.sdiff_subset),
        Finset.subset_union_left, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
    obtain ⟨A, hAW', hS0A, hAcard⟩ := hexAB
    let B : Finset V := W' \ A
    have hBcard : B.card = 2 := by rw [Finset.card_sdiff_of_subset hAW', hW', hAcard]
    obtain ⟨c, hcB, d, hdB, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hcnotA : c ∉ A := (Finset.mem_sdiff.mp hcB).2
    have hdnA : d ∉ A := (Finset.mem_sdiff.mp hdB).2
    have hcW : c ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hcB).1
    have hdW : d ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hdB).1
    have hcv : c ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hcB).1).1
    have hdv : d ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hdB).1).1
    have hvnotA : v ∉ A := fun h => (Finset.notMem_erase v W) (hAW' h)
    let t1 : Finset V := insert c A
    let t2 : Finset V := {c, d, v}
    have ht1sub : t1 ⊆ W := Finset.insert_subset hcW (hAW'.trans (Finset.erase_subset v W))
    have ht1card : t1.card = 3 := by rw [Finset.card_insert_of_notMem hcnotA, hAcard]
    have ht2sub : t2 ⊆ W := by
      intro x hx; simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have ht2card : t2.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, hcv]),
        Finset.card_insert_of_notMem (by simp [hdv]), Finset.card_singleton]
    have hint : t1 ∩ t2 ⊆ {c} := by
      intro x hx
      have hx1 := (Finset.mem_inter.mp hx).1
      have hx2 := (Finset.mem_inter.mp hx).2
      simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl
      · exact Finset.mem_singleton_self x
      · rcases Finset.mem_insert.mp hx1 with h | h
        · exact (hcd h.symm).elim
        · exact (hdnA h).elim
      · rcases Finset.mem_insert.mp hx1 with h | h
        · exact (hcv h.symm).elim
        · exact (hvnotA h).elim
    have h12ne : t1 ≠ t2 := fun h => by
      have hv1 : v ∈ t1 := h ▸ by simp [t2]
      rcases Finset.mem_insert.mp hv1 with h1 | h1
      · exact hcv h1.symm
      · exact hvnotA h1
    refine ⟨{t1, t2}, by rw [Finset.card_insert_of_notMem (by simp [h12ne]), Finset.card_singleton],
      ?_, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨ht1sub, ht1card⟩
      · exact ⟨ht2sub, ht2card⟩
    · intro t ht u hu htu
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
      · exact (htu rfl).elim
      · exact (Finset.card_le_card hint).trans (by simp)
      · rw [Finset.inter_comm]; exact (Finset.card_le_card hint).trans (by simp)
      · exact (htu rfl).elim
    · intro t ht e he2 hve hesub het
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · have hv1 : v ∈ t1 := het hve
        rcases Finset.mem_insert.mp hv1 with h1 | h1
        · exact hcv h1.symm
        · exact hvnotA h1
      · have hpos : 0 < (e.erase v).card := by rw [Finset.card_erase_of_mem hve, he2]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hxe : x ∈ e := (Finset.mem_erase.mp hx).2
        have hxt2 : x ∈ t2 := het hxe
        have hx12 : x = u1 ∨ x = u2 := by
          have := hesub hxe
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · exact (hxv h).elim
          · exact Or.inl h
          · exact Or.inr h
        simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hxt2
        rcases hxt2 with rfl | rfl | rfl
        · exact hcnotA (hS0A (Finset.mem_inter.mpr ⟨by simp [hx12], (Finset.mem_sdiff.mp hcB).1⟩))
        · exact hdnA (hS0A (Finset.mem_inter.mpr ⟨by simp [hx12], (Finset.mem_sdiff.mp hdB).1⟩))
        · exact hxv rfl
  · obtain ⟨v', hv'W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    let W' : Finset V := W.erase v'
    have hW' : W'.card = 4 := by rw [Finset.card_erase_of_mem hv'W, hW]
    obtain ⟨A, hAW', hAcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ W'.card by omega)
    let B : Finset V := W' \ A
    have hBcard : B.card = 2 := by rw [Finset.card_sdiff_of_subset hAW', hW', hAcard]
    obtain ⟨c, hcB, d, hdB, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hcnotA : c ∉ A := (Finset.mem_sdiff.mp hcB).2
    have hdnA : d ∉ A := (Finset.mem_sdiff.mp hdB).2
    have hcW : c ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hcB).1
    have hdW : d ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hdB).1
    have hcv : c ≠ v' := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hcB).1).1
    have hdv : d ≠ v' := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hdB).1).1
    have hvnotA : v' ∉ A := fun h => (Finset.notMem_erase v' W) (hAW' h)
    let t1 : Finset V := insert c A
    let t2 : Finset V := {c, d, v'}
    have ht1sub : t1 ⊆ W := Finset.insert_subset hcW (hAW'.trans (Finset.erase_subset v' W))
    have ht1card : t1.card = 3 := by rw [Finset.card_insert_of_notMem hcnotA, hAcard]
    have ht2sub : t2 ⊆ W := by
      intro x hx; simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have ht2card : t2.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, hcv]),
        Finset.card_insert_of_notMem (by simp [hdv]), Finset.card_singleton]
    have hint : t1 ∩ t2 ⊆ {c} := by
      intro x hx
      have hx1 := (Finset.mem_inter.mp hx).1
      have hx2 := (Finset.mem_inter.mp hx).2
      simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl
      · exact Finset.mem_singleton_self x
      · rcases Finset.mem_insert.mp hx1 with h | h
        · exact (hcd h.symm).elim
        · exact (hdnA h).elim
      · rcases Finset.mem_insert.mp hx1 with h | h
        · exact (hcv h.symm).elim
        · exact (hvnotA h).elim
    have h12ne : t1 ≠ t2 := fun h => by
      have hv1 : v' ∈ t1 := h ▸ by simp [t2]
      rcases Finset.mem_insert.mp hv1 with h1 | h1
      · exact hcv h1.symm
      · exact hvnotA h1
    refine ⟨{t1, t2}, by rw [Finset.card_insert_of_notMem (by simp [h12ne]), Finset.card_singleton],
      ?_, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨ht1sub, ht1card⟩
      · exact ⟨ht2sub, ht2card⟩
    · intro t ht u hu htu
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
      · exact (htu rfl).elim
      · exact (Finset.card_le_card hint).trans (by simp)
      · rw [Finset.inter_comm]; exact (Finset.card_le_card hint).trans (by simp)
      · exact (htu rfl).elim
    · intro t ht e _ hve _ het
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hvW (ht1sub (het hve))
      · exact hvW (ht2sub (het hve))

lemma k4_exists_cover_with_edge {V : Type} [DecidableEq V] (W : Finset V)
    (hW : W.card = 4) (e : Finset V) (he : e ∈ W.powersetCard 2) :
    ∃ B : Finset (Finset V), B ⊆ W.powersetCard 2 ∧ B.card = 2 ∧ e ∈ B ∧
      (∀ t ⊆ W, t.card = 3 → ∃ f ∈ B, f ⊆ t) := by
  have heW := Finset.mem_powersetCard.mp he
  let e' : Finset V := W \ e
  have he'card : e'.card = 2 := by rw [Finset.card_sdiff_of_subset heW.1, hW, heW.2]
  have he'mem : e' ∈ W.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, he'card⟩
  have hne : e ≠ e' := fun h => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have hu' : u ∈ e' := h ▸ hu
    exact (Finset.mem_sdiff.mp hu').2 hu
  refine ⟨{e, e'}, ?_, by rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton],
    by simp, ?_⟩
  · intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> assumption
  · intro t htW ht3
    have hunion : (t ∩ e) ∪ (t ∩ e') = t := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, e', Finset.mem_sdiff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hxe : x ∈ e
        · exact Or.inl ⟨hx, hxe⟩
        · exact Or.inr ⟨hx, htW hx, hxe⟩
    have hdisj : Disjoint (t ∩ e) (t ∩ e') :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hsum : (t ∩ e).card + (t ∩ e').card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, ht3]
    by_cases h2 : 2 ≤ (t ∩ e).card
    · have hEq : t ∩ e = e :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact ⟨e, by simp, hEq ▸ Finset.inter_subset_left⟩
    · have h2' : 2 ≤ (t ∩ e').card := by omega
      have hEq : t ∩ e' = e' :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact ⟨e', by simp, hEq ▸ Finset.inter_subset_left⟩

lemma k5_exists_cover_with_edge {V : Type} [DecidableEq V] (W : Finset V)
    (hW : W.card = 5) (e : Finset V) (he : e ∈ W.powersetCard 2) :
    ∃ B : Finset (Finset V), B ⊆ W.powersetCard 2 ∧ B.card = 4 ∧ e ∈ B ∧
      (∀ t ⊆ W, t.card = 3 → ∃ f ∈ B, f ⊆ t) := by
  have heW := Finset.mem_powersetCard.mp he
  let R : Finset V := W \ e
  have hRcard : R.card = 3 := by rw [Finset.card_sdiff_of_subset heW.1, hW, heW.2]
  let B : Finset (Finset V) := insert e (R.powersetCard 2)
  have henot : e ∉ R.powersetCard 2 := fun h => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h).1 hu)).2 hu
  have hBcard : B.card = 4 := by
    rw [Finset.card_insert_of_notMem henot, Finset.card_powersetCard, hRcard]
    decide
  refine ⟨B, ?_, hBcard, Finset.mem_insert_self _ _, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hfR
    · exact he
    · have hf' := Finset.mem_powersetCard.mp hfR
      exact Finset.mem_powersetCard.mpr ⟨hf'.1.trans Finset.sdiff_subset, hf'.2⟩
  · intro t htW ht3
    have hunion : (t ∩ e) ∪ (t ∩ R) = t := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hxe : x ∈ e
        · exact Or.inl ⟨hx, hxe⟩
        · exact Or.inr ⟨hx, htW hx, hxe⟩
    have hdisj : Disjoint (t ∩ e) (t ∩ R) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hsum : (t ∩ e).card + (t ∩ R).card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, ht3]
    by_cases h2 : 2 ≤ (t ∩ e).card
    · have hEq : t ∩ e = e :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact ⟨e, Finset.mem_insert_self _ _, hEq ▸ Finset.inter_subset_left⟩
    · have h2' : 2 ≤ (t ∩ R).card := by omega
      obtain ⟨f, hfsub, hf2⟩ := Finset.exists_subset_card_eq h2'
      refine ⟨f, Finset.mem_insert_of_mem (Finset.mem_powersetCard.mpr
        ⟨hfsub.trans Finset.inter_subset_right, hf2⟩), hfsub.trans Finset.inter_subset_left⟩

lemma blocks_no_slack {V : Type} [Fintype V] [DecidableEq V]
    {D L : Finset (Finset V)}
    (hE2 : ∀ e ∈ D, e.card = 2)
    (hL1 : ∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D)
    (hL2 : ∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1)
    (hL3 : ∀ t ∈ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D),
      ∃ K ∈ L, t ⊆ K) :
    ¬ (∃ P B : Finset (Finset V),
      (P ⊆ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D) ∧
        (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)) ∧
      (B ⊆ D ∧ ∀ t ∈ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D),
        ∃ e ∈ B, e ⊆ t) ∧
      B.card + 1 ≤ 2 * P.card) := by
  classical
  rintro ⟨P, B, ⟨hPsub, hPdisj⟩, ⟨hBsub, hBcov⟩, hslack⟩
  let triD := ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
  let PW (W : Finset V) : Finset (Finset V) := P.filter (fun t => t ⊆ W)
  let BW (W : Finset V) : Finset (Finset V) := B ∩ W.powersetCard 2
  have hP_le : P.card ≤ ∑ W ∈ L, (PW W).card := by
    have hsub : P ⊆ L.biUnion PW := by
      intro t ht
      obtain ⟨W, hWL, htW⟩ := hL3 t (hPsub ht)
      exact Finset.mem_biUnion.mpr ⟨W, hWL, Finset.mem_filter.mpr ⟨ht, htW⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hB_disj : Set.PairwiseDisjoint (L : Set (Finset V)) BW := by
    intro W1 hW1 W2 hW2 hne
    show Disjoint (BW W1) (BW W2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := Finset.mem_powersetCard.mp (Finset.mem_inter.mp he1).2
    have h2 := Finset.mem_powersetCard.mp (Finset.mem_inter.mp he2).2
    have hsub : e ⊆ W1 ∩ W2 := Finset.subset_inter h1.1 h2.1
    have hle := (Finset.card_le_card hsub).trans (hL2 W1 hW1 W2 hW2 hne)
    omega
  have hB_ge : ∑ W ∈ L, (BW W).card ≤ B.card := by
    rw [← Finset.card_biUnion hB_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
  have hperW : ∀ W ∈ L, 2 * (PW W).card ≤ (BW W).card := by
    intro W hWL
    have hWprop : ∀ t ∈ PW W, t ⊆ W ∧ t.card = 3 := fun t ht => by
      have htP := (Finset.mem_filter.mp ht).1
      have htW := (Finset.mem_filter.mp ht).2
      have ht3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hPsub htP)).1).2
      exact ⟨htW, ht3⟩
    have hWdisj : ∀ t ∈ PW W, ∀ u ∈ PW W, t ≠ u → (t ∩ u).card ≤ 1 := fun t ht u hu hne =>
      hPdisj t (Finset.mem_filter.mp ht).1 u (Finset.mem_filter.mp hu).1 hne
    have hWcov : ∀ t ⊆ W, t.card = 3 → ∃ e ∈ BW W, e ⊆ t := by
      intro t htW ht3
      have httri : t ∈ triD := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
          (Finset.powersetCard_mono htW).trans (hL1 W hWL).2⟩
      obtain ⟨e, heB, het⟩ := hBcov t httri
      refine ⟨e, Finset.mem_inter.mpr ⟨heB,
        Finset.mem_powersetCard.mpr ⟨het.trans htW, hE2 e (hBsub heB)⟩⟩, het⟩
    rcases (hL1 W hWL).1 with h4 | h5
    · have hp1 := k4_pack_le_one h4 hWprop hWdisj
      have hc2 : 2 ≤ (BW W).card :=
        k4_cover_ge_two h4 (fun e he => hE2 e (hBsub (Finset.mem_inter.mp he).1)) hWcov
      omega
    · have hp2 := k5_pack_le_two h5 hWprop hWdisj
      have hc4 : 4 ≤ (BW W).card := k5_cover_ge_four h5 Finset.inter_subset_right hWcov
      omega
  have hsum_le : 2 * P.card ≤ B.card := by
    calc
      2 * P.card ≤ 2 * ∑ W ∈ L, (PW W).card := Nat.mul_le_mul_left 2 hP_le
      _ = ∑ W ∈ L, 2 * (PW W).card := Finset.mul_sum _ _ _
      _ ≤ ∑ W ∈ L, (BW W).card := Finset.sum_le_sum hperW
      _ ≤ B.card := hB_ge
  omega

lemma blocks_exists_cover {V : Type} [Fintype V] [DecidableEq V]
    {Y L : Finset (Finset V)}
    (hL1 : ∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ Y)
    (hL2 : ∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1)
    (hL3 : ∀ t ∈ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ Y),
      ∃ K ∈ L, t ⊆ K)
    (e0 : Finset V) (W0 : Finset V)
    (hopt : (W0 ∈ L ∧ e0 ∈ W0.powersetCard 2) ∨ W0 ∉ L) :
    ∃ B : Finset (Finset V),
      B ⊆ Y ∧
      B.card = 2 * ∑ W ∈ L, (if W.card = 4 then 1 else 2) ∧
      (∀ t ∈ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ Y),
        ∃ e ∈ B, e ⊆ t) ∧
      (W0 ∈ L → e0 ∈ B) := by
  classical
  have hBW_ex : ∀ W : Finset V, ∃ BW : Finset (Finset V),
      W ∈ L →
      BW ⊆ W.powersetCard 2 ∧
      BW.card = 2 * (if W.card = 4 then 1 else 2) ∧
      (∀ t ⊆ W, t.card = 3 → ∃ f ∈ BW, f ⊆ t) ∧
      (W = W0 → e0 ∈ BW) := by
    intro W
    by_cases hWL : W ∈ L
    · have hex_e : ∃ e ∈ W.powersetCard 2, (W = W0 → e = e0) := by
        by_cases hW0 : W = W0
        · subst hW0
          rcases hopt with ⟨_, he0⟩ | hnot
          · exact ⟨e0, he0, fun _ => rfl⟩
          · exact (hnot hWL).elim
        · have h2le : 2 ≤ W.card := by rcases (hL1 W hWL).1 with h4 | h5 <;> omega
          obtain ⟨e, heW, he2⟩ := Finset.exists_subset_card_eq h2le
          exact ⟨e, Finset.mem_powersetCard.mpr ⟨heW, he2⟩, fun h => (hW0 h).elim⟩
      obtain ⟨e, heW, heEq⟩ := hex_e
      rcases (hL1 W hWL).1 with h4 | h5
      · obtain ⟨BW, hsub, hcard, heB, hcov⟩ := k4_exists_cover_with_edge W h4 e heW
        refine ⟨BW, fun _ => ⟨hsub, by rw [ite_eq_left h4]; omega, hcov, fun h => heEq h ▸ heB⟩⟩
      · obtain ⟨BW, hsub, hcard, heB, hcov⟩ := k5_exists_cover_with_edge W h5 e heW
        refine ⟨BW, fun _ => ⟨hsub, by rw [ite_eq_right (by omega)]; omega, hcov, fun h => heEq h ▸ heB⟩⟩
    · exact ⟨∅, fun h => (hWL h).elim⟩
  choose BW hBW using hBW_ex
  have hdisj : Set.PairwiseDisjoint (L : Set (Finset V)) BW := by
    intro W1 hW1 W2 hW2 hne
    show Disjoint (BW W1) (BW W2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := Finset.mem_powersetCard.mp ((hBW W1 hW1).1 he1)
    have h2 := Finset.mem_powersetCard.mp ((hBW W2 hW2).1 he2)
    have hle := (Finset.card_le_card (Finset.subset_inter h1.1 h2.1)).trans (hL2 W1 hW1 W2 hW2 hne)
    omega
  refine ⟨L.biUnion BW, ?_, ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.mpr fun W hW => (hBW W hW).1.trans (hL1 W hW).2
  · rw [Finset.card_biUnion hdisj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun W hW => (hBW W hW).2.1
  · intro t ht
    obtain ⟨W, hWL, htW⟩ := hL3 t ht
    have ht3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
    obtain ⟨f, hfBW, hft⟩ := (hBW W hWL).2.2.1 t htW ht3
    exact ⟨f, Finset.mem_biUnion.mpr ⟨W, hWL, hfBW⟩, hft⟩
  · intro hW0L
    exact Finset.mem_biUnion.mpr ⟨W0, hW0L, (hBW W0 hW0L).2.2.2 rfl⟩

lemma blocks_exists_pack_avoid {V : Type} [Fintype V] [DecidableEq V]
    {Y L : Finset (Finset V)}
    (hL1 : ∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ Y)
    (hL2 : ∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1)
    (S : Finset (Finset V))
    (hS : ∀ W ∈ L, ∃ v u1 u2 : V, ∀ e ∈ S, e ⊆ W → e.card = 2 ∧ v ∈ e ∧ e ⊆ {v, u1, u2}) :
    ∃ P : Finset (Finset V),
      P ⊆ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ Y) ∧
      P.card = ∑ W ∈ L, (if W.card = 4 then 1 else 2) ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ P, ∀ e ∈ S, ¬ e ⊆ t) := by
  classical
  have hPW_ex : ∀ W : Finset V, ∃ PW : Finset (Finset V),
      W ∈ L →
      PW.card = (if W.card = 4 then 1 else 2) ∧
      (∀ t ∈ PW, t ⊆ W ∧ t.card = 3) ∧
      (∀ t ∈ PW, ∀ u ∈ PW, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ PW, ∀ e ∈ S, ¬ e ⊆ t) := by
    intro W
    by_cases hWL : W ∈ L
    · obtain ⟨v, u1, u2, hWv⟩ := hS W hWL
      rcases (hL1 W hWL).1 with h4 | h5
      · obtain ⟨PW, hcard, hprop⟩ := k4_exists_pack_avoid_star W h4 v
        refine ⟨PW, fun _ => ⟨by rw [ite_eq_left h4]; exact hcard,
          fun t ht => ⟨(hprop t ht).1, (hprop t ht).2.1⟩,
          fun t ht u hu hne => by
            have := Finset.card_le_one.mp (by omega : PW.card ≤ 1) _ ht _ hu
            exact (hne this).elim,
          fun t ht e heS het => by
            have heW : e ⊆ W := het.trans (hprop t ht).1
            exact (hprop t ht).2.2 (het (hWv e heS heW).2.1)⟩⟩
      · obtain ⟨PW, hcard, hprop, hdisj, havoid⟩ := k5_exists_pack_avoid_two_star W h5 v u1 u2
        refine ⟨PW, fun _ => ⟨by rw [ite_eq_right (by omega)]; exact hcard, hprop, hdisj,
          fun t ht e heS het => by
            have heW : e ⊆ W := het.trans (hprop t ht).1
            obtain ⟨he2, hve, hesub⟩ := hWv e heS heW
            exact havoid t ht e he2 hve hesub het⟩⟩
    · exact ⟨∅, fun h => (hWL h).elim⟩
  choose PW hPW using hPW_ex
  have hdisj : Set.PairwiseDisjoint (L : Set (Finset V)) PW := by
    intro W1 hW1 W2 hW2 hne
    show Disjoint (PW W1) (PW W2)
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := (hPW W1 hW1).2.1 t ht1
    have h2 := (hPW W2 hW2).2.1 t ht2
    have hle := (Finset.card_le_card (Finset.subset_inter h1.1 h2.1)).trans (hL2 W1 hW1 W2 hW2 hne)
    omega
  refine ⟨L.biUnion PW, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨W, hWL, htW⟩ := Finset.mem_biUnion.mp ht
    have htprop := (hPW W hWL).2.1 t htW
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htprop.2⟩,
      (Finset.powersetCard_mono htprop.1).trans (hL1 W hWL).2⟩
  · rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun W hW => (hPW W hW).1
  · intro t ht u hu htu
    obtain ⟨W1, hW1, ht1⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨W2, hW2, hu2⟩ := Finset.mem_biUnion.mp hu
    by_cases hW : W1 = W2
    · subst hW
      exact (hPW W1 hW1).2.2.1 t ht1 u hu2 htu
    · have hsub : t ∩ u ⊆ W1 ∩ W2 :=
        Finset.inter_subset_inter ((hPW W1 hW1).2.1 t ht1).1 ((hPW W2 hW2).2.1 u hu2).1
      exact (Finset.card_le_card hsub).trans (hL2 W1 hW1 W2 hW2 hW)
  · intro t ht e heS
    obtain ⟨W, hWL, htW⟩ := Finset.mem_biUnion.mp ht
    exact (hPW W hWL).2.2.2 t htW e heS

end TuzaBlockTripleLiftAux

