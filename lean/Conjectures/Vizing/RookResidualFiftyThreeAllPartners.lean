import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped BigOperators

namespace VizingRook53

private theorem completeOmissions {Y : Type} [Fintype Y] (H : SimpleGraph Y)
    (B : Y → Prop) (A : Y → Finset (Fin 3)) (head : Y → Fin 3)
    (neighbor : ∀ y, B y → (A y).Nonempty ∨ ∃ z, H.Adj y z ∧ B z) :
    ∃ o : Y → Fin 3, ∀ y, B y →
      ((A y).Nonempty → o y ∈ A y) ∧
      ((∃ i ∈ A y, i ≠ head y) → o y ≠ head y) ∧
      (o y ∈ A y ∨ ∃ z, H.Adj y z ∧ B z ∧ o y ≠ o z) := by
  classical
  let R := univ.filter B
  let S₀ := R.filter fun y => (A y).Nonempty
  have seed (y : Y) (hy : (A y).Nonempty) :
      ∃ i ∈ A y, (∃ j ∈ A y, j ≠ head y) → i ≠ head y := by
    by_cases h : ∃ j ∈ A y, j ≠ head y
    · obtain ⟨i, hi, hn⟩ := h
      exact ⟨i, hi, fun _ => hn⟩
    · obtain ⟨i, hi⟩ := hy
      exact ⟨i, hi, fun hn => (h hn).elim⟩
  let o₀ (y : Y) : Fin 3 := if hy : (A y).Nonempty then (seed y hy).choose else 0
  let good (S : Finset Y) (o : Y → Fin 3) :=
    ∀ y ∈ S, ((A y).Nonempty → o y ∈ A y) ∧
      ((∃ i ∈ A y, i ≠ head y) → o y ≠ head y) ∧
      (o y ∈ A y ∨ ∃ z ∈ S, H.Adj y z ∧ o y ≠ o z)
  have extend (S N : Finset Y) (o f : Y → Fin 3)
      (hS : good S o) (hdis : Disjoint S N)
      (hN : ∀ y ∈ N, ¬ (A y).Nonempty ∧
        ∃ z ∈ S ∪ N, H.Adj y z ∧ f y ≠ (if z ∈ N then f z else o z)) :
      good (S ∪ N) (fun y => if y ∈ N then f y else o y) := by
    intro y hy
    by_cases hyn : y ∈ N
    · obtain ⟨ha, z, hz, hadj, hne⟩ := hN y hyn
      simpa only [ite_eq_left hyn] using (show
        ((A y).Nonempty → f y ∈ A y) ∧
        ((∃ i ∈ A y, i ≠ head y) → f y ≠ head y) ∧
        (f y ∈ A y ∨ ∃ z ∈ S ∪ N, H.Adj y z ∧
          f y ≠ (if z ∈ N then f z else o z)) from
        ⟨fun h => (ha h).elim, fun ⟨i, hi, _⟩ => (ha ⟨i, hi⟩).elim,
          Or.inr ⟨z, hz, hadj, hne⟩⟩)
    · have hys := (mem_union.mp hy).resolve_right hyn
      obtain ⟨ha, hh, hs⟩ := hS y hys
      simp only [ite_eq_right hyn]
      refine ⟨ha, hh, hs.imp_right ?_⟩
      rintro ⟨z, hz, hadj, hne⟩
      exact ⟨z, mem_union_left _ hz, hadj, by
        simpa only [ite_eq_right (disjoint_left.mp hdis hz)] using hne⟩
  have step (k : ℕ) (S : Finset Y) (o : Y → Fin 3) :
      (R \ S).card = k → S₀ ⊆ S → S ⊆ R → good S o → ∃ f, good R f := by
    induction k using Nat.strong_induction_on generalizing S o with
    | ind k ih =>
      intro hk hseed hsub hg
      by_cases hfull : R ⊆ S
      · rw [subset_antisymm hsub hfull] at hg
        exact ⟨o, hg⟩
      obtain ⟨y, hyr, hys⟩ : ∃ y ∈ R, y ∉ S := by
        by_contra hn
        exact hfull (fun v hv => Classical.byContradiction fun hs => hn ⟨v, hv, hs⟩)
      have noExternal (v : Y) (hvr : v ∈ R) (hvs : v ∉ S) : ¬ (A v).Nonempty :=
        fun hv => hvs (hseed (mem_filter.mpr ⟨hvr, hv⟩))
      obtain ⟨z, hyz, hzb⟩ := (neighbor y (mem_filter.mp hyr).2).resolve_left
        (noExternal y hyr hys)
      have hzr : z ∈ R := mem_filter.mpr ⟨mem_univ _, hzb⟩
      have grow (N : Finset Y) (f : Y → Fin 3) (hyN : y ∈ N)
          (hsubN : N ⊆ R) (hd : Disjoint S N)
          (hn : ∀ v ∈ N, ∃ w ∈ S ∪ N, H.Adj v w ∧ f v ≠
            (if w ∈ N then f w else o w)) : ∃ f, good R f := by
        have hlt : (R \ (S ∪ N)).card < k := by
          rw [← hk]
          apply card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset_sdiff_right R subset_union_left, ?_⟩
          intro he
          have hyold : y ∈ R \ S := mem_sdiff.mpr ⟨hyr, hys⟩
          rw [← he] at hyold
          exact (mem_sdiff.mp hyold).2 (mem_union_right _ hyN)
        exact ih _ hlt _ _ rfl (hseed.trans subset_union_left) (union_subset hsub hsubN)
          (extend S N o f hg hd fun v hv => ⟨
            noExternal v (hsubN hv) (fun hs => disjoint_left.mp hd hs hv), hn v hv⟩)
      by_cases hzs : z ∈ S
      · let i : Fin 3 := if o z = 0 then 1 else 0
        have hi : i ≠ o z := by
          by_cases h : o z = 0
          · simp [i, h]
          · exact fun he => h (by simpa [i, h] using he.symm)
        refine grow {y} (fun _ => i) (mem_singleton_self _) (singleton_subset_iff.mpr hyr)
          (by simpa using hys) ?_
        intro v hv
        rw [mem_singleton.mp hv]
        exact ⟨z, mem_union_left _ hzs, hyz, by simpa [hyz.ne.symm] using hi⟩
      · refine grow {y, z} (fun v => if v = y then 0 else 1) (mem_insert_self _ _)
          (insert_subset hyr (singleton_subset_iff.mpr hzr))
          (by simp [hys, hzs]) ?_
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact ⟨z, mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)), hyz,
            by simp [hyz.ne.symm]⟩
        · obtain rfl := mem_singleton.mp hv
          exact ⟨y, mem_union_right _ (mem_insert_self _ _), hyz.symm, by simp [hyz.ne.symm]⟩
  have hinit : good S₀ o₀ := by
    intro y hy
    have ha := (mem_filter.mp hy).2
    simpa only [o₀, dite_eq_left ha] using
      (show ((A y).Nonempty → (seed y ha).choose ∈ A y) ∧
        ((∃ i ∈ A y, i ≠ head y) → (seed y ha).choose ≠ head y) ∧
        ((seed y ha).choose ∈ A y ∨ ∃ z ∈ S₀, H.Adj y z ∧ (seed y ha).choose ≠ o₀ z) from
        ⟨fun _ => (seed y ha).choose_spec.1, (seed y ha).choose_spec.2,
          Or.inl (seed y ha).choose_spec.1⟩)
  obtain ⟨o, ho⟩ := step _ S₀ o₀ rfl Subset.rfl (filter_subset _ _) hinit
  refine ⟨o, fun y hy => ?_⟩
  obtain ⟨ha, hh, hs⟩ := ho y (mem_filter.mpr ⟨mem_univ _, hy⟩)
  exact ⟨ha, hh, hs.imp_right fun ⟨z, hz, hj, hn⟩ => ⟨z, hj, (mem_filter.mp hz).2, hn⟩⟩

private noncomputable def requests {V : Type} (C : Fin 3 → Finset V)
    (cov : Finset V → V → Prop) (S : Finset V) : Finset (Fin 3) := by
  classical
  exact univ.filter fun i => (∃ w ∈ S, w ∈ C i) ∨ ∀ w ∈ C i, cov S w

private theorem project {V Y : Type} [Fintype Y] [DecidableEq V] (H : SimpleGraph Y)
    (W : Finset V) (C : Fin 3 → Finset V) (a : Fin 3 → V)
    (cov : Finset V → V → Prop) (X : Y → Finset V)
    (marker : ∀ i, a i ∈ C i) (block : ∀ i, C i ⊆ W)
    (empty : ∀ w, ¬ cov ∅ w)
    (miss : ∀ y, (X y).card ≤ 2 → ∃ w ∈ W, ¬ cov (X y) w)
    (supply : ∀ y w, w ∈ W → cov (X y) w ∨ ∃ z, H.Adj y z ∧ w ∈ X z)
    (small : ∀ (y : Y),
      let hit (i : Fin 3) := ∃ w ∈ X y, w ∈ C i
      let ask := requests C cov (X y)
      (X y).card < ask.card →
        (X y).card = 2 ∧ (∀ i j, hit i → hit j → i = j) ∧ (∀ i, a i ∉ X y)) :
    ∃ L : Y → Finset (Fin 3),
      (∀ y, (L y).card ≤ (X y).card) ∧
      ∀ y i, ∃ z, (z = y ∨ H.Adj z y) ∧ i ∈ L z := by
  classical
  let hit (y : Y) (i : Fin 3) := ∃ w ∈ X y, w ∈ C i
  let ask (y : Y) := requests C cov (X y)
  let B (y : Y) := (X y).card < (ask y).card
  have askMem (y : Y) (i : Fin 3) : i ∈ ask y ↔ hit y i ∨ ∀ w ∈ C i, cov (X y) w := by
    simp only [ask, requests, hit, mem_filter, mem_univ, true_and]
  let F (y : Y) := if (ask y).Nonempty ∨ X y = ∅ then ask y else {0}
  have askF (y : Y) : ask y ⊆ F y := by
    intro i hi
    simp [F, show (ask y).Nonempty from ⟨i, hi⟩, hi]
  have Fnon (y : Y) (hx : (X y).Nonempty) : (F y).Nonempty := by
    by_cases ha : (ask y).Nonempty
    · exact ha.mono (askF y)
    · simp [F, ha, hx.ne_empty]
  have Fcard (y : Y) (hy : ¬ B y) : (F y).card ≤ (X y).card := by
    by_cases hf : (ask y).Nonempty ∨ X y = ∅
    · simpa only [F, ite_eq_left hf] using Nat.le_of_not_gt hy
    · simp only [F, ite_eq_right hf, card_singleton]
      exact card_pos.mpr (nonempty_iff_ne_empty.mpr fun he => hf (Or.inr he))
  let A (y : Y) := univ.filter fun i : Fin 3 => ∃ z, H.Adj y z ∧ ¬ B z ∧ i ∈ F z
  have Amem (y : Y) (i : Fin 3) :
      i ∈ A y ↔ ∃ z, H.Adj y z ∧ ¬ B z ∧ i ∈ F z := by
    simp only [A, mem_filter, mem_univ, true_and]
  let head (y : Y) : Fin 3 := if hy : ∃ i, hit y i then hy.choose else 0
  have head_eq (y : Y) (hy : B y) (i : Fin 3) (hi : hit y i) : head y = i := by
    have he : ∃ j, hit y j := ⟨i, hi⟩
    exact (dite_eq_left he).trans ((small y hy).2.1 _ _ he.choose_spec hi)
  have neigh (y : Y) (hy : B y) : (A y).Nonempty ∨ ∃ z, H.Adj y z ∧ B z := by
    obtain ⟨w, hw, hn⟩ := miss y (le_of_eq (small y hy).1)
    obtain ⟨z, hj, hwz⟩ := (supply y w hw).resolve_left hn
    by_cases hz : B z
    · exact Or.inr ⟨z, hj, hz⟩
    · obtain ⟨i, hi⟩ := Fnon z ⟨w, hwz⟩
      exact Or.inl ⟨i, (Amem y i).mpr ⟨z, hj, hz, hi⟩⟩
  obtain ⟨o, ho⟩ := completeOmissions H B A head neigh
  let L (y : Y) := if B y then univ.erase (o y) else F y
  have ordinary (y : Y) (hy : ¬ B y) : L y = F y := ite_eq_right hy
  have retained (y : Y) (hy : B y) (i : Fin 3) (hi : i ≠ o y) : i ∈ L y := by
    simp [L, hy, hi]
  refine ⟨L, ?_, ?_⟩
  · intro y
    by_cases hy : B y
    · simp only [L, ite_eq_left hy, card_erase_of_mem (mem_univ _), (small y hy).1,
        card_univ, Fintype.card_fin]
      decide
    · exact (ordinary y hy).symm ▸ Fcard y hy
  intro y i
  by_cases hil : i ∈ L y
  · exact ⟨y, Or.inl rfl, hil⟩
  by_cases hy : B y
  · have hi : i = o y := by
      by_contra hn
      exact hil (retained y hy i hn)
    subst i
    rcases (ho y hy).2.2 with hA | ⟨z, hz, hBz, hoz⟩
    · obtain ⟨z, hz, hn, hf⟩ := (Amem _ _).mp hA
      exact ⟨z, Or.inr hz.symm, (ordinary z hn).symm ▸ hf⟩
    · exact ⟨z, Or.inr hz.symm, retained z hBz _ hoz⟩
  have hno : i ∉ ask y := fun hh => hil ((ordinary y hy).symm ▸ askF y hh)
  have relay (w : V) (hw : w ∈ C i) (hn : ¬ cov (X y) w) :
      ∃ z, H.Adj y z ∧ w ∈ X z := (supply y w (block i hw)).resolve_left hn
  by_cases hx : (X y).Nonempty
  · obtain ⟨w, hw, hn⟩ : ∃ w ∈ C i, ¬ cov (X y) w := by
      by_contra h
      exact hno ((askMem y i).mpr (Or.inr fun v hv => by
        by_contra hnv
        exact h ⟨v, hv, hnv⟩))
    obtain ⟨z, hj, hwz⟩ := relay w hw hn
    have hhit : hit z i := ⟨w, hwz, hw⟩
    by_cases hz : B z
    · obtain ⟨j, hjf⟩ := Fnon y hx
      have hji : j ≠ i := fun he => hil ((ordinary y hy).symm ▸ (he ▸ hjf))
      have hA : j ∈ A z := (Amem z j).mpr ⟨y, hj.symm, hy, hjf⟩
      have hhead := head_eq z hz i hhit
      have hne := (ho z hz).2.1 ⟨j, hA, hhead.symm ▸ hji⟩
      exact ⟨z, Or.inr hj.symm, retained z hz i (hhead ▸ hne).symm⟩
    · exact ⟨z, Or.inr hj.symm, (ordinary z hz).symm ▸ askF z
        ((askMem z i).mpr (Or.inl hhit))⟩
  · have he := not_nonempty_iff_eq_empty.mp hx
    obtain ⟨z, hj, haz⟩ := relay (a i) (marker i) (he.symm ▸ empty _)
    have hz : ¬ B z := fun hz => (small z hz).2.2 i haz
    exact ⟨z, Or.inr hj.symm, (ordinary z hz).symm ▸ askF z
      ((askMem z i).mpr (Or.inl ⟨a i, haz, marker i⟩))⟩

private def Minimum {V : Type} (G : SimpleGraph V) (n : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧
    ∀ w, ∃ u ∈ S, u = w ∨ G.Adj u w} n

private def Covers {V : Type} (G : SimpleGraph V) (S : Finset V) (w : V) : Prop :=
  ∃ u ∈ S, u = w ∨ G.Adj u w

private theorem productBound {V Y : Type} [Fintype V] [Fintype Y]
    (G : SimpleGraph V) (H : SimpleGraph Y) (h : ℕ) (hh : Minimum H h)
    (T W : Finset V) (x : V)
    (center : ∀ u, (u = x ∨ G.Adj u x) → u ∈ T)
    (outside : ∀ w ∈ W, ¬ Covers G T w)
    (D : Finset (V × Y)) (dom : ∀ p, Covers (G.boxProd H) D p)
    (labels : ∀ X : Y → Finset V, (∀ y u, u ∈ X y → u ∉ T) →
      (∀ y w, w ∈ W → Covers G (X y) w ∨ ∃ z, H.Adj y z ∧ w ∈ X z) →
      ∃ L : Y → Finset (Fin 3), (∀ y, (L y).card ≤ (X y).card) ∧
        ∀ y i, ∃ z, (z = y ∨ H.Adj z y) ∧ i ∈ L z) :
    4 * h ≤ D.card := by
  classical
  let D₀ := D.filter fun p => p.1 ∈ T
  let D₁ := D.filter fun p => p.1 ∉ T
  let X (y : Y) := univ.filter fun u => (u, y) ∈ D₁
  have hmin (S : Finset Y) (hs : ∀ y, Covers H S y) : h ≤ S.card :=
    hh.2 ⟨S, rfl, hs⟩
  have fiber (y : Y) (w : V) :
      (∃ u, (u, y) ∈ D ∧ (u = w ∨ G.Adj u w)) ∨
      (∃ z, (w, z) ∈ D ∧ H.Adj z y) := by
    obtain ⟨⟨u,z⟩, ht, he | he⟩ := dom (w,y)
    · obtain ⟨hu, hz⟩ := Prod.mk.inj he
      exact Or.inl ⟨u, hz ▸ ht, Or.inl hu⟩
    · rcases SimpleGraph.boxProd_adj.mp he with ⟨hu, hz⟩ | ⟨hz, hu⟩
      · change z = y at hz
        subst z
        exact Or.inl ⟨u, ht, Or.inr hu⟩
      · change u = w at hu
        subst u
        exact Or.inr ⟨z, ht, hz⟩
  have h₀ : h ≤ D₀.card := by
    refine (hmin (D₀.image Prod.snd) ?_).trans card_image_le
    intro y
    rcases fiber y x with ⟨u, hu, hc⟩ | ⟨z, hz, hj⟩
    · exact ⟨y, mem_image.mpr ⟨(u,y), mem_filter.mpr ⟨hu, center u hc⟩, rfl⟩,
        Or.inl rfl⟩
    · exact ⟨z, mem_image.mpr ⟨(x,z), mem_filter.mpr ⟨hz, center x (Or.inl rfl)⟩, rfl⟩,
        Or.inr hj⟩
  have xin (u : V) (y : Y) : u ∈ X y ↔ (u,y) ∈ D ∧ u ∉ T := by
    simp only [X, D₁, mem_filter, mem_univ, true_and]
  obtain ⟨L, hL, hdom⟩ := labels X (fun y u hu => ((xin u y).mp hu).2) (by
    intro y w hw
    have hn := outside w hw
    rcases fiber y w with ⟨u, hu, hc⟩ | ⟨z, hz, hj⟩
    · exact Or.inl ⟨u, (xin u y).mpr ⟨hu, fun ht => hn ⟨u, ht, hc⟩⟩, hc⟩
    · exact Or.inr ⟨z, hj.symm, (xin w z).mpr ⟨hz, fun ht => hn ⟨w, ht, Or.inl rfl⟩⟩⟩)
  let Q (i : Fin 3) := univ.filter fun y => i ∈ L y
  have hQ (i : Fin 3) : h ≤ (Q i).card := hmin _ fun y => by
    obtain ⟨z, hz, hi⟩ := hdom y i
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, hi⟩, hz⟩
  have hCount : (∑ i, (Q i).card) = ∑ y, (L y).card := by
    simp only [Q, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_filter]
    simp
  have hX : (∑ y, (X y).card) = D₁.card := by
    simp only [X, card_filter]
    rw [sum_comm, ← Fintype.sum_prod_type' (fun (u : V) (y : Y) =>
      if (u,y) ∈ D₁ then 1 else 0)]
    rw [← sum_filter]
    simp
  have h₁ : 3 * h ≤ D₁.card := calc
    3 * h = ∑ _i : Fin 3, h := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (Q i).card := sum_le_sum fun i _ => hQ i
    _ = ∑ y, (L y).card := hCount
    _ ≤ ∑ y, (X y).card := sum_le_sum fun y _ => hL y
    _ = D₁.card := hX
  have hpart : D₀.card + D₁.card = D.card :=
    card_filter_add_card_filter_not (s := D) fun p => p.1 ∈ T
  omega

private def masks : List ℕ := [3, 9007199254478851, 8865349369611388, 8919238320097468, 157697463095612, 357708353643068, 3377699686729668, 5333976713300936, 4138057337476048, 8983748528710624, 8443112816671812, 5617247984073864, 4150035218251024, 8582462807359008, 8172273633838148, 8760907150641288, 3797570522435856, 6751000857666080, 9007199254724318, 9007199254722542, 9007199254732014, 9007199254707662, 9007199254704758, 9007199254739790, 9007199254676478, 9007199254674094, 9007199254658430, 9007199254696414, 9007199254641390, 9007199254531822, 9007199254691454, 9007199254725470, 9007199254666986, 9007199254732618, 9007199254721662, 9007199254715358, 9007199254719726, 9007199254673118, 9007199254715518, 9007199254736718, 9007199254716922, 9007199254648798, 9007199254592638, 9007199254738526, 9007199254724038, 9007199254691790, 9007199254687462, 9007199254618074, 9007199254728302, 9007199254657998, 9007199254738702, 9007199254607694, 9007199254670990]

private abbrev Vertex := Fin 53

private def bit (u v : Vertex) : Bool :=
  (masks[u.val]?.getD 0).testBit v.val

private def firstBlock (i : Fin 3) : List Vertex :=
  if i = 0 then [2, 5, 6, 10, 14]
  else if i = 1 then [3, 4, 11, 15, 16] else [7, 8, 9, 12, 13, 17]

private def mark (i : Fin 3) : Vertex := if i = 0 then 2 else if i = 1 then 3 else 7

private def target : List Vertex := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

private def centerSet : Finset Vertex := {0, 1}

private def four : List Vertex := [0, 2, 3, 19]

private def rowHit (s : List Vertex) (i : Fin 3) : Bool :=
  s.any fun u => (firstBlock i).contains u

private def rowCover (s : List Vertex) (w : Vertex) : Bool :=
  s.any fun u => bit u w

private def rowAsk (s : List Vertex) (i : Fin 3) : Bool :=
  rowHit s i || (firstBlock i).all (rowCover s)

private def distinctHits (s : List Vertex) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    !(rowHit s i && rowHit s j) || decide (i = j)

private def smallCheck (u v : Vertex) : Bool :=
  if 2 ≤ u.val ∧ 2 ≤ v.val then
    (target.any fun w => !rowCover [u,v] w) &&
    (!(List.finRange 3 |>.all (rowAsk [u,v])) ||
      (distinctHits [u,v] && (List.finRange 3).all fun i => !([u,v].contains (mark i))))
  else true

private theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (i : Fin n) : p i = true := List.all_eq_true.mp h i (List.mem_finRange i)

private theorem bitSymmetric (u v : Vertex) : bit u v = bit v u := by
  have h : (List.finRange 53).all (fun x => (List.finRange 53).all
    (fun y => bit x y == bit y x)) = true := by decide +kernel
  exact beq_iff_eq.mp (allFin (allFin h u) v)

private theorem bitDiagonal (u : Vertex) : bit u u = true :=
  allFin (p := fun v => bit v v) (by decide +kernel) u

private theorem centerOnly (u : Vertex) (hu : bit u 0 = true) : u ∈ centerSet := by
  have h : (List.finRange 53).all (fun u => !bit u 0 || decide (u ∈ centerSet)) = true := by
    decide +kernel
  simpa [hu] using allFin h u

private theorem outsideBit (u w : Vertex) (hu : u ∈ centerSet) (hw : w ∈ target) :
    bit u w = false := by
  have h : target.all (fun w => !bit 0 w && !bit 1 w) = true := by decide +kernel
  have hw' := List.all_eq_true.mp h w hw
  simp only [centerSet, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · simpa using (Bool.and_eq_true_iff.mp hw').1
  · simpa using (Bool.and_eq_true_iff.mp hw').2

private theorem markerMem (i : Fin 3) : mark i ∈ firstBlock i := by
  have h : (List.finRange 3).all (fun i => (firstBlock i).contains (mark i)) = true := by
    decide +kernel
  simpa using allFin h i

private theorem blockSub (i : Fin 3) (w : Vertex) (hw : w ∈ firstBlock i) :
    w ∈ target := by
  have h : (List.finRange 3).all (fun i => (firstBlock i).all (fun w => target.contains w)) =
      true := by decide +kernel
  simpa using List.all_eq_true.mp (allFin h i) w hw

private theorem centerVal (u : Vertex) (hu : u ∉ centerSet) : 2 ≤ u.val := by
  have h : (List.finRange 53).all (fun u => decide (u ∈ centerSet) || decide (2 ≤ u.val)) =
      true := by decide +kernel
  simpa [hu] using allFin h u

private theorem singleCheck (u : Vertex) (hu : u ∉ centerSet) (i j : Fin 3)
    (hi : rowAsk [u] i = true) (hj : rowAsk [u] j = true) : i = j := by
  have h : (List.finRange 53).all (fun u => decide (u ∈ centerSet) ||
      (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
        !(rowAsk [u] i && rowAsk [u] j) || decide (i = j)) = true := by decide +kernel
  have hc : (List.finRange 3).all (fun i => (List.finRange 3).all fun j =>
      !(rowAsk [u] i && rowAsk [u] j) || decide (i = j)) = true := by
    simpa only [decide_eq_false hu, Bool.false_or] using allFin h u
  simpa [hi, hj] using allFin (allFin hc i) j

private theorem pairCheck (u v : Vertex) (hu : u ∉ centerSet) (hv : v ∉ centerSet) :
    (∃ w ∈ target, rowCover [u,v] w = false) ∧
    ((∀ i, rowAsk [u,v] i = true) →
      (∀ i j, rowHit [u,v] i = true → rowHit [u,v] j = true → i = j) ∧
      ∀ i, mark i ∉ ([u,v] : List Vertex)) := by
  have h : (List.finRange 53).all (fun u => (List.finRange 53).all (smallCheck u)) =
      true := by decide +kernel
  have hc := allFin (allFin h u) v
  simp only [smallCheck, ite_eq_left (show 2 ≤ u.val ∧ 2 ≤ v.val from ⟨centerVal u hu, centerVal v hv⟩)] at hc
  obtain ⟨hm, hr⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, hn⟩ := List.any_eq_true.mp hm
    exact ⟨w, hw, by simpa using hn⟩
  · intro ha
    have hall : (List.finRange 3).all (rowAsk [u,v]) = true :=
      List.all_eq_true.mpr fun i _ => ha i
    simp only [hall, Bool.not_true, Bool.false_or] at hr
    obtain ⟨hd, ha⟩ := Bool.and_eq_true_iff.mp hr
    refine ⟨fun i j hi hj => ?_, fun i => ?_⟩
    · have hh := allFin (allFin (show (List.finRange 3).all _ = true from hd) i) j
      simpa [hi, hj] using hh
    · simpa using allFin ha i

private theorem fourCovers (w : Vertex) : rowCover four w = true :=
  allFin (p := rowCover four) (by decide +kernel) w

private def graph : SimpleGraph Vertex where
  Adj u v := u ≠ v ∧ bit u v = true
  symm := ⟨fun u v h => ⟨h.1.symm, (bitSymmetric v u).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem closedBit (u v : Vertex) : (u = v ∨ graph.Adj u v) ↔ bit u v = true := by
  by_cases he : u = v
  · subst v
    simp [bitDiagonal]
  · simp [graph, he]

private theorem coversList (s : List Vertex) (w : Vertex) :
    Covers graph s.toFinset w ↔ rowCover s w = true := by
  simp only [Covers, List.mem_toFinset, closedBit, rowCover, List.any_eq_true]

private theorem hitsList (s : List Vertex) (i : Fin 3) :
    (∃ w ∈ s.toFinset, w ∈ (firstBlock i).toFinset) ↔ rowHit s i = true := by
  simp [rowHit]

private theorem asksList (s : List Vertex) (i : Fin 3) :
    i ∈ requests (fun j => (firstBlock j).toFinset) (Covers graph) s.toFinset ↔
      rowAsk s i = true := by
  simp only [requests, mem_filter, mem_univ, true_and]
  change _ ↔ (rowHit s i || (firstBlock i).all (rowCover s)) = true
  rw [Bool.or_eq_true, hitsList]
  simp only [List.mem_toFinset, coversList, List.all_eq_true]

private theorem targetOutside (w : Vertex) (hw : w ∈ target.toFinset) :
    ¬ Covers graph centerSet w := by
  rintro ⟨u, hu, hc⟩
  have hb := outsideBit u w hu (List.mem_toFinset.mp hw)
  exact Bool.noConfusion (hb.symm.trans ((closedBit u w).mp hc))

private theorem noSmallCover (S : Finset Vertex) (hout : ∀ u ∈ S, u ∉ centerSet)
    (hc : S.card ≤ 2) : ∃ w ∈ target.toFinset, ¬ Covers graph S w := by
  by_cases ht : S.card = 2
  · obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp ht
    obtain ⟨w, hw, hn⟩ := (pairCheck u v (hout u (mem_insert_self _ _))
      (hout v (mem_insert_of_mem (mem_singleton_self _)))).1
    refine ⟨w, List.mem_toFinset.mpr hw, fun h => ?_⟩
    have hs : ([u,v] : List Vertex).toFinset = {u,v} := by simp
    exact Bool.noConfusion (hn.symm.trans ((coversList _ _).mp (hs.symm ▸ h)))
  by_cases hs : S.card = 1
  · obtain ⟨u, rfl⟩ := card_eq_one.mp hs
    have hu := hout u (mem_singleton_self _)
    obtain ⟨w, hw, hn⟩ := (pairCheck u u hu hu).1
    refine ⟨w, List.mem_toFinset.mpr hw, fun h => ?_⟩
    have hs : ([u,u] : List Vertex).toFinset = {u} := by simp
    exact Bool.noConfusion (hn.symm.trans ((coversList _ _).mp (hs.symm ▸ h)))
  have he : S = ∅ := card_eq_zero.mp (by omega)
  exact ⟨2, by decide, by simp [he, Covers]⟩

private theorem exceptional (S : Finset Vertex) (hout : ∀ u ∈ S, u ∉ centerSet)
    (h : S.card < (requests (fun i => (firstBlock i).toFinset) (Covers graph) S).card) :
    S.card = 2 ∧ (∀ i j : Fin 3, (∃ w ∈ S, w ∈ (firstBlock i).toFinset) →
      (∃ w ∈ S, w ∈ (firstBlock j).toFinset) → i = j) ∧ ∀ i, mark i ∉ S := by
  let C (i : Fin 3) := (firstBlock i).toFinset
  have hcap : (requests C (Covers graph) S).card ≤ 3 := card_finset_fin_le _
  change S.card < (requests C (Covers graph) S).card at h
  have hne : S.card ≠ 0 := by
    intro he
    have hempty : requests C (Covers graph) S = ∅ := by
      have hs := card_eq_zero.mp he
      apply eq_empty_of_forall_notMem
      intro i hi
      have hm : mark i ∈ C i := List.mem_toFinset.mpr (markerMem i)
      have hbad : ∀ w ∈ C i, Covers graph ∅ w := by
        simpa only [requests, hs, mem_filter, mem_univ, true_and, notMem_empty,
          false_and, exists_const, false_or] using hi
      simpa [Covers] using hbad _ hm
    rw [hempty, card_empty] at h
    exact Nat.not_lt_zero _ h
  have hone : S.card ≠ 1 := by
    intro hc
    obtain ⟨u, rfl⟩ := card_eq_one.mp hc
    have hs : ([u] : List Vertex).toFinset = {u} := by simp
    have hle : (requests C (Covers graph) {u}).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact singleCheck u (hout u (mem_singleton_self _)) i j
        ((asksList _ _).mp (hs.symm ▸ hi)) ((asksList _ _).mp (hs.symm ▸ hj))
    simp only [card_singleton] at h
    omega
  have htwo : S.card = 2 := by omega
  refine ⟨htwo, ?_⟩
  obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp htwo
  have hs : ([u,v] : List Vertex).toFinset = {u,v} := by simp
  have hfull : requests C (Covers graph) {u,v} = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [Finset.card_fin]
    omega
  obtain ⟨hh, hm⟩ := (pairCheck u v (hout u (mem_insert_self _ _))
    (hout v (mem_insert_of_mem (mem_singleton_self _)))).2 (fun i => (asksList _ _).mp
      (hs.symm ▸ (hfull.symm ▸ mem_univ i)))
  exact ⟨fun i j hi hj => hh i j ((hitsList _ _).mp (hs.symm ▸ hi))
    ((hitsList _ _).mp (hs.symm ▸ hj)), fun i hi => hm i (List.mem_toFinset.mp (hs.symm ▸ hi))⟩

private theorem graphMinimum : Minimum graph 4 := by
  classical
  constructor
  · exact ⟨four.toFinset, by decide, fun w => (coversList four w).mpr (fourCovers w)⟩
  rintro n ⟨S, rfl, dom⟩
  by_contra hn
  obtain ⟨u, hu, hc⟩ := dom 0
  have huT := centerOnly u ((closedBit u 0).mp hc)
  let R := S.filter fun v => v ∉ centerSet
  have hsub : R ⊆ S.erase u := by
    intro v hv
    obtain ⟨hvS, hvT⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨fun he => hvT (he.symm ▸ huT), hvS⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hu] at hcard
  obtain ⟨w, hw, hwR⟩ := noSmallCover R (fun _ hv => (mem_filter.mp hv).2) (by omega)
  obtain ⟨v, hv, hc⟩ := dom w
  by_cases hvT : v ∈ centerSet
  · exact targetOutside w hw ⟨v, hvT, hc⟩
  · exact hwR ⟨v, mem_filter.mpr ⟨hv, hvT⟩, hc⟩

private theorem allPartners (Y : Type) [Fintype Y] (H : SimpleGraph Y) (h : ℕ)
    (hh : Minimum H h) (D : Finset (Vertex × Y)) (dom : ∀ z, Covers (graph.boxProd H) D z) :
    4 * h ≤ D.card := by
  refine productBound graph H h hh centerSet target.toFinset 0
    (fun u hu => centerOnly u ((closedBit u 0).mp hu)) targetOutside D dom ?_
  intro X hout supply
  refine project H target.toFinset (fun i => (firstBlock i).toFinset) mark (Covers graph) X
    (fun i => List.mem_toFinset.mpr (markerMem i))
    (fun i w hw => List.mem_toFinset.mpr (blockSub i w (List.mem_toFinset.mp hw)))
    (by simp [Covers]) (fun y => noSmallCover (X y) (hout y)) supply
    (fun y => exceptional (X y) (hout y))

end VizingRook53

theorem Conjectures.Vizing.RookResidualFiftyThreeAllPartners : (by
  classical
  exact
    let masks : List ℕ := [3, 9007199254478851, 8865349369611388, 8919238320097468, 157697463095612, 357708353643068, 3377699686729668, 5333976713300936, 4138057337476048, 8983748528710624, 8443112816671812, 5617247984073864, 4150035218251024, 8582462807359008, 8172273633838148, 8760907150641288, 3797570522435856, 6751000857666080, 9007199254724318, 9007199254722542, 9007199254732014, 9007199254707662, 9007199254704758, 9007199254739790, 9007199254676478, 9007199254674094, 9007199254658430, 9007199254696414, 9007199254641390, 9007199254531822, 9007199254691454, 9007199254725470, 9007199254666986, 9007199254732618, 9007199254721662, 9007199254715358, 9007199254719726, 9007199254673118, 9007199254715518, 9007199254736718, 9007199254716922, 9007199254648798, 9007199254592638, 9007199254738526, 9007199254724038, 9007199254691790, 9007199254687462, 9007199254618074, 9007199254728302, 9007199254657998, 9007199254738702, 9007199254607694, 9007199254670990]
    let minD := fun {A : Type} (K : SimpleGraph A) (m : ℕ) =>
      IsLeast {n : ℕ | ∃ S : Finset A, S.card = n ∧
        ∀ z : A, ∃ t ∈ S, t = z ∨ K.Adj t z} m
    ∃ G : SimpleGraph (Fin 53),
      (∀ u v : Fin 53, ((u = v ∨ G.Adj u v) ↔
        (masks[u.val]?.getD 0).testBit v.val = true)) ∧
      minD G 4 ∧
    ∀ (Y : Type) [Fintype Y] (H : SimpleGraph Y) (h : ℕ), minD H h →
      ∀ D : Finset (Fin 53 × Y),
      (∀ z, ∃ t ∈ D, t = z ∨ (G.boxProd H).Adj t z) →
      4 * h ≤ D.card) := by
  exact ⟨VizingRook53.graph, VizingRook53.closedBit, VizingRook53.graphMinimum,
    VizingRook53.allPartners⟩
