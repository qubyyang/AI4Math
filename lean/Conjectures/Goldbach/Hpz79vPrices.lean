import Mathlib

namespace HpzPrices

open scoped BigOperators

inductive V
  | row (i : ℕ)
  | col (j : ℕ)
  | source
  | sink
  deriving DecidableEq

def matchGood (S : Finset (ℕ × ℕ)) : Prop :=
  Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ))

def weight (w : ℕ × ℕ → ℤ) (S : Finset (ℕ × ℕ)) : ℤ :=
  ∑ e ∈ S, w e

def forward (e : ℕ × ℕ) : V × V :=
  (V.row e.1, V.col e.2)

def reverse (e : ℕ × ℕ) : V × V :=
  (V.col e.2, V.row e.1)

def arcs (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) : Finset (V × V) :=
  E.image forward ∪ S.image reverse ∪
    (P \ S.image Prod.fst).image (fun i => (V.source, V.row i)) ∪
    (P ∩ S.image Prod.fst).image (fun i => (V.row i, V.source)) ∪
    (Q \ S.image Prod.snd).image (fun j => (V.col j, V.sink)) ∪
    (Q ∩ S.image Prod.snd).image (fun j => (V.sink, V.col j))

def gain (w : ℕ × ℕ → ℤ) : V × V → ℤ
  | (.row i, .col j) => w (i, j)
  | (.col j, .row i) => -w (i, j)
  | _ => 0

def arcAllowed (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) : V × V → Prop
  | (.row i, .col j) => (i, j) ∈ E
  | (.col j, .row i) => (i, j) ∈ S
  | (.source, .row i) => i ∈ P ∧ i ∉ S.image Prod.fst
  | (.row i, .source) => i ∈ P ∧ i ∈ S.image Prod.fst
  | (.col j, .sink) => j ∈ Q ∧ j ∉ S.image Prod.snd
  | (.sink, .col j) => j ∈ Q ∧ j ∈ S.image Prod.snd
  | _ => False

theorem mem_arcs_cases (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (a : V × V) :
    a ∈ arcs P Q E S ↔ arcAllowed P Q E S a := by
  obtain ⟨x, y⟩ := a
  cases x <;> cases y <;>
    simp [arcs, arcAllowed, forward, reverse, Finset.mem_image, Prod.exists]

theorem mem_forward (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (i j : ℕ) :
    (V.row i, V.col j) ∈ arcs P Q E S ↔ (i, j) ∈ E :=
  mem_arcs_cases P Q E S _

theorem mem_reverse (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (i j : ℕ) :
    (V.col j, V.row i) ∈ arcs P Q E S ↔ (i, j) ∈ S :=
  mem_arcs_cases P Q E S _

theorem mem_source_row (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (i : ℕ) :
    (V.source, V.row i) ∈ arcs P Q E S ↔ i ∈ P ∧ i ∉ S.image Prod.fst :=
  mem_arcs_cases P Q E S _

theorem mem_row_source (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (i : ℕ) :
    (V.row i, V.source) ∈ arcs P Q E S ↔ i ∈ P ∧ i ∈ S.image Prod.fst :=
  mem_arcs_cases P Q E S _

theorem mem_col_sink (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (j : ℕ) :
    (V.col j, V.sink) ∈ arcs P Q E S ↔ j ∈ Q ∧ j ∉ S.image Prod.snd :=
  mem_arcs_cases P Q E S _

theorem mem_sink_col (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (j : ℕ) :
    (V.sink, V.col j) ∈ arcs P Q E S ↔ j ∈ Q ∧ j ∈ S.image Prod.snd :=
  mem_arcs_cases P Q E S _

def forwardPart (E : Finset (ℕ × ℕ)) (C : Finset (V × V)) : Finset (ℕ × ℕ) :=
  E.filter fun e => forward e ∈ C

def reversePart (S : Finset (ℕ × ℕ)) (C : Finset (V × V)) : Finset (ℕ × ℕ) :=
  S.filter fun e => reverse e ∈ C

end HpzPrices

namespace HpzPrices

open Finset
open scoped BigOperators

theorem backward_of_same_row (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (C : Finset (V × V))
    (hC : C ⊆ arcs P Q E S) (hb : C.image Prod.fst = C.image Prod.snd)
    (hgood : matchGood S) {a b : ℕ × ℕ}
    (ha : a ∈ forwardPart E C) (hbS : b ∈ S) (he : a.1 = b.1) :
    b ∈ reversePart S C := by
  classical
  have haC : forward a ∈ C := (Finset.mem_filter.mp ha).2
  have hout : V.row b.1 ∈ C.image Prod.fst := by
    simpa [forward, he] using (Finset.mem_image_of_mem Prod.fst haC)
  rw [hb] at hout
  obtain ⟨⟨v, y⟩, hv, hy⟩ := Finset.mem_image.mp hout
  change y = V.row b.1 at hy
  subst y
  have hv' := (mem_arcs_cases P Q E S (v, V.row b.1)).mp (hC hv)
  cases v with
  | source =>
      have hnot := ((mem_source_row P Q E S b.1).mp (hC hv)).2
      exact (hnot (Finset.mem_image_of_mem Prod.fst hbS)).elim
  | sink => simp [arcAllowed] at hv'
  | row i => simp [arcAllowed] at hv'
  | col j =>
      have hj : (b.1, j) ∈ S := (mem_reverse P Q E S b.1 j).mp (hC hv)
      have heq : b = (b.1, j) := hgood.1 hbS hj rfl
      refine Finset.mem_filter.mpr ⟨hbS, ?_⟩
      show reverse b ∈ C
      rw [heq]
      exact hv

theorem backward_of_same_col (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (C : Finset (V × V))
    (hC : C ⊆ arcs P Q E S) (hb : C.image Prod.fst = C.image Prod.snd)
    (hgood : matchGood S) {a b : ℕ × ℕ}
    (ha : a ∈ forwardPart E C) (hbS : b ∈ S) (he : a.2 = b.2) :
    b ∈ reversePart S C := by
  classical
  have haC : forward a ∈ C := (Finset.mem_filter.mp ha).2
  have hin : V.col b.2 ∈ C.image Prod.snd := by
    simpa [forward, he] using (Finset.mem_image_of_mem Prod.snd haC)
  rw [← hb] at hin
  obtain ⟨⟨y, v⟩, hv, hy⟩ := Finset.mem_image.mp hin
  change y = V.col b.2 at hy
  subst y
  have hv' := (mem_arcs_cases P Q E S (V.col b.2, v)).mp (hC hv)
  cases v with
  | source => simp [arcAllowed] at hv'
  | sink =>
      have hnot := ((mem_col_sink P Q E S b.2).mp (hC hv)).2
      exact (hnot (Finset.mem_image_of_mem Prod.snd hbS)).elim
  | row i =>
      have hi : (i, b.2) ∈ S := (mem_reverse P Q E S i b.2).mp (hC hv)
      have heq : b = (i, b.2) := hgood.2 hbS hi rfl
      refine Finset.mem_filter.mpr ⟨hbS, ?_⟩
      show reverse b ∈ C
      rw [heq]
      exact hv
  | col j => simp [arcAllowed] at hv'

theorem flip_disjoint (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (C : Finset (V × V))
    (hC : C ⊆ arcs P Q E S) (hb : C.image Prod.fst = C.image Prod.snd)
    (hgood : matchGood S) :
    Disjoint (S \ reversePart S C) (forwardPart E C) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro b hbR hbA
  obtain ⟨hbS, hbB⟩ := Finset.mem_sdiff.mp hbR
  exact hbB (backward_of_same_row P Q E S C hC hb hgood hbA hbS rfl)

theorem flip_good (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (C : Finset (V × V))
    (hC : C ⊆ arcs P Q E S) (hf : Set.InjOn Prod.fst (↑C : Set (V × V)))
    (hs : Set.InjOn Prod.snd (↑C : Set (V × V)))
    (hb : C.image Prod.fst = C.image Prod.snd) (hgood : matchGood S) :
    matchGood ((S \ reversePart S C) ∪ forwardPart E C) := by
  classical
  have hfA : Set.InjOn Prod.fst (↑(forwardPart E C) : Set (ℕ × ℕ)) := by
    intro a ha b hb' h
    have haC : forward a ∈ C := (Finset.mem_filter.mp ha).2
    have hbC : forward b ∈ C := (Finset.mem_filter.mp hb').2
    have hh : (forward a).1 = (forward b).1 := congrArg V.row h
    have heq := hf haC hbC hh
    exact Prod.ext h (by simpa [forward] using congrArg Prod.snd heq)
  have hsA : Set.InjOn Prod.snd (↑(forwardPart E C) : Set (ℕ × ℕ)) := by
    intro a ha b hb' h
    have haC : forward a ∈ C := (Finset.mem_filter.mp ha).2
    have hbC : forward b ∈ C := (Finset.mem_filter.mp hb').2
    have hh : (forward a).2 = (forward b).2 := congrArg V.col h
    have heq := hs haC hbC hh
    exact Prod.ext (by simpa [forward] using congrArg Prod.fst heq) h
  constructor
  · intro a ha b hb' h
    obtain ha | ha := Finset.mem_union.mp ha
    · obtain ⟨haS, haB⟩ := Finset.mem_sdiff.mp ha
      obtain hb' | hb' := Finset.mem_union.mp hb'
      · exact hgood.1 haS (Finset.mem_sdiff.mp hb').1 h
      · exact (haB (backward_of_same_row P Q E S C hC hb hgood hb' haS h.symm)).elim
    · obtain hb' | hb' := Finset.mem_union.mp hb'
      · obtain ⟨hbS, hbB⟩ := Finset.mem_sdiff.mp hb'
        exact (hbB (backward_of_same_row P Q E S C hC hb hgood ha hbS h)).elim
      · exact hfA ha hb' h
  · intro a ha b hb' h
    obtain ha | ha := Finset.mem_union.mp ha
    · obtain ⟨haS, haB⟩ := Finset.mem_sdiff.mp ha
      obtain hb' | hb' := Finset.mem_union.mp hb'
      · exact hgood.2 haS (Finset.mem_sdiff.mp hb').1 h
      · exact (haB (backward_of_same_col P Q E S C hC hb hgood hb' haS h.symm)).elim
    · obtain hb' | hb' := Finset.mem_union.mp hb'
      · obtain ⟨hbS, hbB⟩ := Finset.mem_sdiff.mp hb'
        exact (hbB (backward_of_same_col P Q E S C hC hb hgood ha hbS h)).elim
      · exact hsA ha hb' h

theorem cycle_gain_eq (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (C : Finset (V × V))
    (w : ℕ × ℕ → ℤ) (hC : C ⊆ arcs P Q E S) :
    (∑ e ∈ C, gain w e) = weight w (forwardPart E C) - weight w (reversePart S C) := by
  classical
  let f : (ℕ × ℕ) ↪ (V × V) := ⟨forward, by
    intro ⟨i, j⟩ ⟨i', j'⟩ h
    simpa [forward] using h⟩
  let r : (ℕ × ℕ) ↪ (V × V) := ⟨reverse, by
    intro ⟨i, j⟩ ⟨i', j'⟩ h
    simpa [reverse, and_comm] using h⟩
  let A := (forwardPart E C).map f
  let B := (reversePart S C).map r
  have hAC : A ⊆ C := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ha
    exact (Finset.mem_filter.mp he).2
  have hBC : B ⊆ C := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ha
    exact (Finset.mem_filter.mp he).2
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha ha'
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨⟨i', j'⟩, _, hh⟩ := Finset.mem_map.mp ha'
    change reverse (i', j') = forward (i, j) at hh
    simp [forward, reverse] at hh
  have hzero : ∀ a ∈ C, a ∉ A ∪ B → gain w a = 0 := by
    rintro ⟨x, y⟩ ha hh
    cases x <;> cases y <;> try rfl
    · rename_i i j
      exfalso
      apply hh
      refine Finset.mem_union_left B (Finset.mem_map.mpr ⟨(i, j), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨(mem_forward P Q E S i j).mp (hC ha), ha⟩
    · rename_i j i
      exfalso
      apply hh
      refine Finset.mem_union_right A (Finset.mem_map.mpr ⟨(i, j), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨(mem_reverse P Q E S i j).mp (hC ha), ha⟩
  rw [← Finset.sum_subset (Finset.union_subset hAC hBC) hzero, Finset.sum_union hd]
  change (∑ e ∈ (forwardPart E C).map f, gain w e) +
    (∑ e ∈ (reversePart S C).map r, gain w e) = _
  rw [Finset.sum_map, Finset.sum_map]
  change (∑ e ∈ forwardPart E C, w e) + (∑ e ∈ reversePart S C, -w e) = _
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

theorem flip_weight (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (C : Finset (V × V))
    (w : ℕ × ℕ → ℤ) (hC : C ⊆ arcs P Q E S)
    (hd : Disjoint (S \ reversePart S C) (forwardPart E C)) :
    weight w ((S \ reversePart S C) ∪ forwardPart E C) =
      weight w S + ∑ e ∈ C, gain w e := by
  classical
  have hBS : reversePart S C ⊆ S := Finset.filter_subset _ _
  have h := Finset.sum_sdiff (f := w) hBS
  rw [cycle_gain_eq P Q E S C w hC]
  unfold weight
  rw [Finset.sum_union hd]
  omega


theorem cycle_parts_card (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (C : Finset (V × V))
    (hC : C ⊆ arcs P Q E S) (hf : Set.InjOn Prod.fst (↑C : Set (V × V)))
    (hs : Set.InjOn Prod.snd (↑C : Set (V × V)))
    (hb : C.image Prod.fst = C.image Prod.snd) :
    (forwardPart E C).card = (reversePart S C).card := by
  classical
  let side : V → ℤ
    | .source | .row _ => 0
    | .sink | .col _ => 1
  have hleft : (∑ a ∈ C.image Prod.fst, side a) = ∑ e ∈ C, side e.1 :=
    Finset.sum_image (fun _ ha _ hb' he => hf ha hb' he)
  have hright : (∑ a ∈ C.image Prod.snd, side a) = ∑ e ∈ C, side e.2 :=
    Finset.sum_image (fun _ ha _ hb' he => hs ha hb' he)
  have heq : (∑ e ∈ C, side e.2) = ∑ e ∈ C, side e.1 := by
    rw [← hleft, ← hright, hb]
  have hzero : (∑ e ∈ C, gain (fun _ => 1) e) = 0 := by
    calc
      _ = ∑ e ∈ C, (side e.2 - side e.1) := by
        apply Finset.sum_congr rfl
        rintro ⟨x, y⟩ hxy
        have ha := (mem_arcs_cases P Q E S (x, y)).mp (hC hxy)
        cases x <;> cases y <;> simp_all [arcAllowed, gain, side]
      _ = 0 := by rw [Finset.sum_sub_distrib, heq, sub_self]
  rw [cycle_gain_eq P Q E S C (fun _ => 1) hC] at hzero
  simp [weight] at hzero
  omega

theorem cycle_nonpos (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℤ)
    (hSE : S ⊆ E) (hgood : matchGood S)
    (hmax : ∀ T : Finset (ℕ × ℕ), T ⊆ E → matchGood T → T.card = S.card →
      weight w T ≤ weight w S)
    (C : Finset (V × V)) (hC : C ⊆ arcs P Q E S)
    (hf : Set.InjOn Prod.fst (↑C : Set (V × V))) (hs : Set.InjOn Prod.snd (↑C : Set (V × V)))
    (hb : C.image Prod.fst = C.image Prod.snd) :
    (∑ e ∈ C, gain w e) ≤ 0 := by
  classical
  let T := (S \ reversePart S C) ∪ forwardPart E C
  have hTE : T ⊆ E := Finset.union_subset
    ((Finset.sdiff_subset : S \ reversePart S C ⊆ S).trans hSE) (Finset.filter_subset _ _)
  have hTgood : matchGood T := flip_good P Q E S C hC hf hs hb hgood
  have hd := flip_disjoint P Q E S C hC hb hgood
  have hcardPart := cycle_parts_card P Q E S C hC hf hs hb
  have hTcard : T.card = S.card := by
    unfold T
    rw [Finset.card_union_of_disjoint hd, hcardPart]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hw : weight w T = weight w S + ∑ e ∈ C, gain w e := flip_weight P Q E S C w hC hd
  have h := hmax T hTE hTgood hTcard
  omega

end HpzPrices

namespace HpzPrices

private inductive PriceWalk {V : Type*} (A : V → V → Prop) :
    V → V → List (V × V) → Prop
  | nil (x : V) : PriceWalk A x x []
  | cons {x y z : V} {l : List (V × V)} :
      A x y → PriceWalk A y z l → PriceWalk A x z ((x, y) :: l)

private def priceWeight {V : Type*} (c : V → V → ℤ) (l : List (V × V)) : ℤ :=
  (l.map fun e => c e.1 e.2).sum

private theorem priceWeight_cons {V : Type*} (c : V → V → ℤ) (x y : V)
    (l : List (V × V)) :
    priceWeight c ((x, y) :: l) = c x y + priceWeight c l := rfl

private theorem priceWeight_append {V : Type*} (c : V → V → ℤ)
    (l r : List (V × V)) :
    priceWeight c (l ++ r) = priceWeight c l + priceWeight c r := by
  simp [priceWeight]

private theorem priceWalk_mem {V : Type*} {A : V → V → Prop} {x y : V} {l}
    (p : PriceWalk A x y l) : ∀ e ∈ l, A e.1 e.2 := by
  induction p with
  | nil => simp
  | cons hae _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hae
    · exact ih e he

private theorem priceWalk_maps {V : Type*} {A : V → V → Prop} {x y : V} {l}
    (p : PriceWalk A x y l) :
    l.map Prod.fst ++ [y] = x :: l.map Prod.snd := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.cons_append, ih]

private theorem priceWalk_split {V : Type*} {A : V → V → Prop} {x y b : V} {l}
    (p : PriceWalk A x y l) (hb : b ∈ l.map Prod.fst) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ PriceWalk A x b l₁ ∧ PriceWalk A b y l₂ ∧
      b ∈ l₂.map Prod.fst := by
  induction p with
  | nil => simp at hb
  | @cons x z y l hx hp ih =>
    simp only [List.map_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨[], (b, z) :: l, rfl, .nil b, .cons hx hp, by simp⟩
    · obtain ⟨l₁, l₂, hl, hp₁, hp₂, hmem⟩ := ih hb
      exact ⟨(x, z) :: l₁, l₂, congrArg (List.cons (x, z)) hl, .cons hx hp₁, hp₂, hmem⟩

private theorem priceCycle_nonpos {V : Type*} [DecidableEq V]
    {A : V → V → Prop} {c : V → V → ℤ}
    (hcycle : ∀ C : Finset (V × V), (∀ e ∈ C, A e.1 e.2) →
      Set.InjOn Prod.fst (↑C : Set (V × V)) →
      Set.InjOn Prod.snd (↑C : Set (V × V)) →
      C.image Prod.fst = C.image Prod.snd → (∑ e ∈ C, c e.1 e.2) ≤ 0)
    {x : V} {l : List (V × V)} (p : PriceWalk A x x l)
    (hl : (l.map Prod.fst).Nodup) : priceWeight c l ≤ 0 := by
  have hsrc : (l.map Prod.fst ++ [x]).Perm (x :: l.map Prod.fst) := by
    simpa only [List.append_nil] using
      (List.perm_middle (a := x) (l₁ := l.map Prod.fst) (l₂ := []))
  rw [priceWalk_maps p] at hsrc
  have hp := hsrc.cons_inv
  have hr : (l.map Prod.snd).Nodup := hp.symm.nodup hl
  have heq : l.toFinset.image Prod.fst = l.toFinset.image Prod.snd := by
    ext v
    simpa only [Finset.mem_image, List.mem_toFinset, List.mem_map] using
      (hp.symm.mem_iff : v ∈ l.map Prod.fst ↔ v ∈ l.map Prod.snd)
  have h := hcycle l.toFinset
    (fun e he => priceWalk_mem p e (List.mem_toFinset.mp he))
    (fun _ h₁ _ h₂ h => List.inj_on_of_nodup_map hl
      (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) h)
    (fun _ h₁ _ h₂ h => List.inj_on_of_nodup_map hr
      (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) h) heq
  simpa only [List.sum_toFinset _ (hl.of_map Prod.fst), priceWeight] using h

private theorem priceWalk_reduce {V : Type*} [DecidableEq V]
    {A : V → V → Prop} {c : V → V → ℤ}
    (hcycle : ∀ ⦃x : V⦄ ⦃l : List (V × V)⦄, PriceWalk A x x l →
      (l.map Prod.fst).Nodup → priceWeight c l ≤ 0)
    {x y : V} {l : List (V × V)} (p : PriceWalk A x y l) :
    ∃ l', PriceWalk A x y l' ∧ (l'.map Prod.fst).Nodup ∧
      priceWeight c l ≤ priceWeight c l' := by
  induction p with
  | nil x => exact ⟨[], .nil x, List.nodup_nil, le_rfl⟩
  | @cons x z y l he _ ih =>
    obtain ⟨l', hp', hnd, hle⟩ := ih
    by_cases hx : x ∈ l'.map Prod.fst
    · obtain ⟨l₁, l₂, hsplit, hp₁, hp₂, hx₂⟩ := priceWalk_split hp' hx
      rw [hsplit, List.map_append, List.nodup_append] at hnd
      have hx₁ : x ∉ l₁.map Prod.fst := fun hx₁ => hnd.2.2 x hx₁ x hx₂ rfl
      have hc := hcycle (PriceWalk.cons he hp₁)
        (List.nodup_cons.mpr ⟨hx₁, hnd.1⟩)
      refine ⟨l₂, hp₂, hnd.2.1, ?_⟩
      rw [hsplit, priceWeight_append] at hle
      rw [priceWeight_cons]
      rw [priceWeight_cons] at hc
      omega
    · refine ⟨(x, z) :: l', .cons he hp', List.nodup_cons.mpr ⟨hx, hnd⟩, ?_⟩
      rw [priceWeight_cons, priceWeight_cons]
      omega

theorem hpzPotentials {V : Type*} [DecidableEq V]
    (A : V → V → Prop) (c : V → V → ℤ) (B : Finset V)
    (hB : ∀ ⦃x y⦄, A x y → x ∈ B ∧ y ∈ B)
    (hcycle : ∀ C : Finset (V × V), (∀ e ∈ C, A e.1 e.2) →
      Set.InjOn Prod.fst (↑C : Set (V × V)) →
      Set.InjOn Prod.snd (↑C : Set (V × V)) →
      C.image Prod.fst = C.image Prod.snd → (∑ e ∈ C, c e.1 e.2) ≤ 0) :
    ∃ d : V → ℤ, ∀ x y, A x y → c x y ≤ d y - d x := by
  let U (x : V) (a : ℤ) := ∃ y l, PriceWalk A x y l ∧ priceWeight c l = a
  have hg : ∀ x, ∃ a, U x a ∧ ∀ b, U x b → b ≤ a := by
    intro x
    apply Int.exists_greatest_of_bdd
    · refine ⟨∑ e ∈ B ×ˢ B, max 0 (c e.1 e.2), ?_⟩
      rintro _ ⟨y, l, hp, rfl⟩
      obtain ⟨l', hp', hnd, hle⟩ := priceWalk_reduce
        (fun {_ _} p h => priceCycle_nonpos hcycle p h) hp
      refine le_trans hle ?_
      rw [priceWeight, ← List.sum_toFinset _ (hnd.of_map Prod.fst)]
      refine le_trans (Finset.sum_le_sum fun e _ => le_max_right 0 (c e.1 e.2)) ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => le_max_left 0 (c e.1 e.2))
      intro e he
      exact Finset.mem_product.mpr (hB (priceWalk_mem hp' e (List.mem_toFinset.mp he)))
    · exact ⟨0, x, [], .nil x, rfl⟩
  choose b hb hmax using hg
  refine ⟨fun x => -b x, ?_⟩
  intro x y hxy
  obtain ⟨z, l, hp, hw⟩ := hb y
  have h : U x (c x y + b y) :=
    ⟨z, (x, y) :: l, .cons hxy hp, by rw [priceWeight_cons, hw]⟩
  have hle := hmax x _ h
  dsimp
  omega

end HpzPrices

namespace HpzPrices

private theorem sum_prices (S : Finset (ℕ × ℕ)) (u v : ℕ → ℕ) (t : ℤ) :
    (∑ e ∈ S, ((u e.1 : ℤ) + (v e.2 : ℤ) + t)) =
      (∑ e ∈ S, (u e.1 : ℤ)) + (∑ e ∈ S, (v e.2 : ℤ)) + (S.card : ℤ) * t := by
  simp [Finset.sum_add_distrib]

theorem price_bound (P Q : Finset ℕ) (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℤ)
    (hS : S ⊆ P ×ˢ Q)
    (hrow : Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)))
    (hcol : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)))
    (u v : ℕ → ℕ) (t : ℤ)
    (hcover : ∀ e ∈ S, w e ≤ (u e.1 : ℤ) + (v e.2 : ℤ) + t) :
    (∑ e ∈ S, w e) ≤ (∑ i ∈ P, (u i : ℤ)) + (∑ j ∈ Q, (v j : ℤ)) +
      (S.card : ℤ) * t := by
  classical
  have hl : S.image Prod.fst ⊆ P := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
    exact (Finset.mem_product.mp (hS he)).1
  have hr : S.image Prod.snd ⊆ Q := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
    exact (Finset.mem_product.mp (hS he)).2
  have h₁ : (∑ e ∈ S, (u e.1 : ℤ)) ≤ ∑ i ∈ P, (u i : ℤ) := by
    rw [← Finset.sum_image (f := fun i => (u i : ℤ)) hrow]
    exact Finset.sum_le_sum_of_subset_of_nonneg hl (fun i _ _ => Int.natCast_nonneg (u i))
  have h₂ : (∑ e ∈ S, (v e.2 : ℤ)) ≤ ∑ j ∈ Q, (v j : ℤ) := by
    rw [← Finset.sum_image (f := fun j => (v j : ℤ)) hcol]
    exact Finset.sum_le_sum_of_subset_of_nonneg hr (fun j _ _ => Int.natCast_nonneg (v j))
  calc
    (∑ e ∈ S, w e) ≤ ∑ e ∈ S, ((u e.1 : ℤ) + (v e.2 : ℤ) + t) :=
      Finset.sum_le_sum hcover
    _ ≤ _ := by
      rw [sum_prices]
      omega

theorem price_certificate (P Q : Finset ℕ) (E S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℤ)
    (hE : E ⊆ P ×ˢ Q) (hSE : S ⊆ E)
    (hrow : Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)))
    (hcol : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)))
    (r c : ℕ → ℤ) (s t : ℤ)
    (hrused : ∀ i ∈ S.image Prod.fst, r i ≤ s)
    (hrfree : ∀ i ∈ P, i ∉ S.image Prod.fst → s ≤ r i)
    (hcused : ∀ j ∈ S.image Prod.snd, t ≤ c j)
    (hcfree : ∀ j ∈ Q, j ∉ S.image Prod.snd → c j ≤ t)
    (hfwd : ∀ e ∈ E, w e ≤ c e.2 - r e.1)
    (hbwd : ∀ e ∈ S, c e.2 - r e.1 ≤ w e) :
    ∃ (u v : ℕ → ℕ) (τ : ℤ),
      (∀ e ∈ E, w e ≤ (u e.1 : ℤ) + (v e.2 : ℤ) + τ) ∧
      (∑ e ∈ S, w e) = (∑ i ∈ P, (u i : ℤ)) + (∑ j ∈ Q, (v j : ℤ)) +
        (S.card : ℤ) * τ := by
  classical
  let u : ℕ → ℕ := fun i => (s - r i).toNat
  let v : ℕ → ℕ := fun j => (c j - t).toNat
  let τ := t - s
  have hu (i : ℕ) : s - r i ≤ (u i : ℤ) := by
    dsimp [u]
    omega
  have hv (j : ℕ) : c j - t ≤ (v j : ℤ) := by
    dsimp [v]
    omega
  have hcover (e : ℕ × ℕ) (he : e ∈ E) :
      w e ≤ (u e.1 : ℤ) + (v e.2 : ℤ) + τ := by
    have h := hfwd e he
    dsimp [τ]
    have h₁ := hu e.1
    have h₂ := hv e.2
    omega
  have htight (e : ℕ × ℕ) (he : e ∈ S) :
      w e = (u e.1 : ℤ) + (v e.2 : ℤ) + τ := by
    have h₁ := hrused e.1 (Finset.mem_image_of_mem Prod.fst he)
    have h₂ := hcused e.2 (Finset.mem_image_of_mem Prod.snd he)
    have h₃ := hbwd e he
    have h₄ := hcover e (hSE he)
    dsimp [u, v, τ] at h₄ ⊢
    omega
  have hl : S.image Prod.fst ⊆ P := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
    exact (Finset.mem_product.mp (hE (hSE he))).1
  have hr : S.image Prod.snd ⊆ Q := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
    exact (Finset.mem_product.mp (hE (hSE he))).2
  have h₁ : (∑ e ∈ S, (u e.1 : ℤ)) = ∑ i ∈ P, (u i : ℤ) := by
    rw [← Finset.sum_image (f := fun i => (u i : ℤ)) hrow]
    apply Finset.sum_subset hl
    intro i hi hnot
    have h := hrfree i hi hnot
    dsimp [u]
    omega
  have h₂ : (∑ e ∈ S, (v e.2 : ℤ)) = ∑ j ∈ Q, (v j : ℤ) := by
    rw [← Finset.sum_image (f := fun j => (v j : ℤ)) hcol]
    apply Finset.sum_subset hr
    intro j hj hnot
    have h := hcfree j hj hnot
    dsimp [v]
    omega
  refine ⟨u, v, τ, hcover, ?_⟩
  calc
    (∑ e ∈ S, w e) = ∑ e ∈ S, ((u e.1 : ℤ) + (v e.2 : ℤ) + τ) :=
      Finset.sum_congr rfl htight
    _ = _ := by rw [sum_prices, h₁, h₂]

end HpzPrices

theorem Conjectures.Goldbach.Hpz79vPrices : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (E : Finset (ℕ × ℕ)), E ⊆ P ×ˢ Q →
      let good := fun S : Finset (ℕ × ℕ) =>
        Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ))
      ∀ (w : ℕ × ℕ → ℤ) (k : ℕ),
      let F := fun j : ℕ => {S : Finset (ℕ × ℕ) | S ⊆ E ∧ good S ∧ S.card = j}
      let W := fun S : Finset (ℕ × ℕ) => ∑ e ∈ S, w e
      (F k).Nonempty →
      ∃ z : ℤ, IsGreatest (W '' F k) z ∧
        IsLeast {x : ℤ | ∃ (u v : ℕ → ℕ) (t : ℤ),
          (∀ e ∈ E, w e ≤ (u e.1 : ℤ) + (v e.2 : ℤ) + t) ∧
          x = (∑ i ∈ P, (u i : ℤ)) + (∑ j ∈ Q, (v j : ℤ)) + (k : ℤ)*t} z) := by
  classical
  intro P Q E hE
  dsimp only
  intro w k hfeas
  let choices := E.powerset.filter fun T => HpzPrices.matchGood T ∧ T.card = k
  have mem_choices (T : Finset (ℕ × ℕ)) :
      T ∈ choices ↔ T ⊆ E ∧ HpzPrices.matchGood T ∧ T.card = k := by
    simp only [choices, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨T, hT⟩ := hfeas
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image choices (HpzPrices.weight w)
    ⟨T, (mem_choices T).mpr hT⟩
  obtain ⟨hSE, hgood, hkS⟩ := (mem_choices S).mp hS
  have hmax' (U : Finset (ℕ × ℕ)) (hUE : U ⊆ E)
      (hU : HpzPrices.matchGood U) (hcard : U.card = S.card) :
      HpzPrices.weight w U ≤ HpzPrices.weight w S :=
    hmax U ((mem_choices U).mpr ⟨hUE, hU, hcard.trans hkS⟩)
  let R := HpzPrices.arcs P Q E S
  let B := R.image Prod.fst ∪ R.image Prod.snd
  obtain ⟨d, hd⟩ := HpzPrices.hpzPotentials (fun x y => (x, y) ∈ R)
    (fun x y => HpzPrices.gain w (x, y)) B
    (fun {x y} hxy => ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hxy),
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hxy)⟩)
    (fun C hC hf hs hb => HpzPrices.cycle_nonpos P Q E S w hSE hgood hmax' C
      (fun a ha => hC a ha) hf hs hb)
  have hrowP : S.image Prod.fst ⊆ P := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (hE (hSE he))).1
  have hcolQ : S.image Prod.snd ⊆ Q := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_product.mp (hE (hSE he))).2
  obtain ⟨u, v, t, hcover, hcost⟩ :=
    HpzPrices.price_certificate P Q E S w hE hSE hgood.1 hgood.2
      (fun i => d (.row i)) (fun j => d (.col j)) (d .source) (d .sink)
      (by
        intro i hi
        have h := hd (.row i) .source ((HpzPrices.mem_row_source P Q E S i).mpr ⟨hrowP hi, hi⟩)
        change 0 ≤ d .source - d (.row i) at h
        omega)
      (by
        intro i hi hu
        have h := hd .source (.row i) ((HpzPrices.mem_source_row P Q E S i).mpr ⟨hi, hu⟩)
        change 0 ≤ d (.row i) - d .source at h
        omega)
      (by
        intro j hj
        have h := hd .sink (.col j) ((HpzPrices.mem_sink_col P Q E S j).mpr ⟨hcolQ hj, hj⟩)
        change 0 ≤ d (.col j) - d .sink at h
        omega)
      (by
        intro j hj hv
        have h := hd (.col j) .sink ((HpzPrices.mem_col_sink P Q E S j).mpr ⟨hj, hv⟩)
        change 0 ≤ d .sink - d (.col j) at h
        omega)
      (by
        rintro ⟨i, j⟩ he
        exact hd (.row i) (.col j) ((HpzPrices.mem_forward P Q E S i j).mpr he))
      (by
        rintro ⟨i, j⟩ he
        have h := hd (.col j) (.row i) ((HpzPrices.mem_reverse P Q E S i j).mpr he)
        change -w (i, j) ≤ d (.row i) - d (.col j) at h
        change d (.col j) - d (.row i) ≤ w (i, j)
        omega)
  refine ⟨HpzPrices.weight w S, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨S, ⟨hSE, hgood, hkS⟩, rfl⟩
  · rintro x ⟨U, ⟨hUE, hU, hcard⟩, rfl⟩
    exact hmax U ((mem_choices U).mpr ⟨hUE, hU, hcard⟩)
  · exact ⟨u, v, t, hcover, by simpa only [HpzPrices.weight, hkS] using hcost⟩
  · rintro x ⟨u', v', t', hcover', rfl⟩
    have h := HpzPrices.price_bound P Q S w (hSE.trans hE) hgood.1 hgood.2 u' v' t'
      (fun e he => hcover' e (hSE he))
    simpa only [HpzPrices.weight, hkS] using h
