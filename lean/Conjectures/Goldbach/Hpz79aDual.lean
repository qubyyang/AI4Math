import Mathlib

open scoped BigOperators

private theorem hpExtend {E I : Type*} [Fintype E] [DecidableEq I]
    (f : E → I) (a : I → ℕ) (S A : Finset E)
    (hS : ∀ i, (S.filter fun e => f e = i).card ≤ a i)
    (hA : ∀ i, (A.filter fun e => f e = i).card = a i) :
    ∃ T : Finset E, S ⊆ T ∧ ∀ i, (T.filter fun e => f e = i).card = a i := by
  classical
  have hfiber (i : I) :
      ∃ U : Finset E, (S.filter fun e => f e = i) ⊆ U ∧
        U ⊆ ((Finset.univ : Finset E).filter fun e => f e = i) ∧ U.card = a i := by
    apply Finset.exists_subsuperset_card_eq
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩
    · exact hS i
    · rw [← hA i]
      apply Finset.card_le_card
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩
  choose U hSU hU hcard using hfiber
  let T := Finset.univ.filter fun e : E => e ∈ U (f e)
  refine ⟨T, ?_, ?_⟩
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hSU (f e) (Finset.mem_filter.mpr ⟨he, rfl⟩)⟩
  · intro i
    have heq : (T.filter fun e => f e = i) = U i := by
      ext e
      constructor
      · intro he
        obtain ⟨heT, hfi⟩ := Finset.mem_filter.mp he
        have heU : e ∈ U (f e) := (Finset.mem_filter.mp heT).2
        simpa only [hfi] using heU
      · intro he
        have hfi := (Finset.mem_filter.mp (hU i he)).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simpa only [hfi] using he⟩, hfi⟩
    rw [heq, hcard]

private theorem hpFiberSum {E I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset E) (f : E → I) (x : I → ℕ) :
    (∑ e ∈ S, x (f e)) = ∑ i, (S.filter fun e => f e = i).card * x i :=
  (Finset.sum_fiberwise' S f x).symm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_const_nat fun _ _ => rfl)

private theorem hpWeak {E I J : Type*} [Fintype E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Finset E) (f : E → I) (g : E → J) (a : I → ℕ) (b : J → ℕ)
    (w : E → ℕ) (x : I → ℕ) (y : J → ℕ) (z : E → ℕ)
    (ha : ∀ i, (S.filter fun e => f e = i).card ≤ a i)
    (hb : ∀ j, (S.filter fun e => g e = j).card ≤ b j)
    (hw : ∀ e, w e ≤ x (f e) + y (g e) + z e) :
    (∑ e ∈ S, w e) ≤ (∑ i, a i * x i) + (∑ j, b j * y j) + ∑ e, z e := by
  have hx : (∑ e ∈ S, x (f e)) ≤ ∑ i, a i * x i := by
    rw [hpFiberSum S f x]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right (x i) (ha i)
  have hy : (∑ e ∈ S, y (g e)) ≤ ∑ j, b j * y j := by
    rw [hpFiberSum S g y]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right (y j) (hb j)
  have hz : (∑ e ∈ S, z e) ≤ ∑ e, z e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  have h := Finset.sum_le_sum (s := S) (fun e _ => hw e)
  simp only [Finset.sum_add_distrib] at h
  omega

private theorem hpTight {E I J : Type*} [Fintype E] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (S : Finset E) (f : E → I) (g : E → J) (a : I → ℕ) (b : J → ℕ)
    (w : E → ℕ) (x : I → ℕ) (y : J → ℕ) (z : E → ℕ)
    (ha : ∀ i, (S.filter fun e => f e = i).card ≤ a i)
    (hb : ∀ j, (S.filter fun e => g e = j).card ≤ b j)
    (hw : ∀ e ∈ S, w e = x (f e) + y (g e) + z e)
    (hx : ∀ i, (S.filter fun e => f e = i).card < a i → x i = 0)
    (hy : ∀ j, (S.filter fun e => g e = j).card < b j → y j = 0)
    (hz : ∀ e, e ∉ S → z e = 0) :
    (∑ e ∈ S, w e) = (∑ i, a i * x i) + (∑ j, b j * y j) + ∑ e, z e := by
  have hrow : (∑ e ∈ S, x (f e)) = ∑ i, a i * x i := by
    rw [hpFiberSum S f x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_eq_of_le (ha i) with hi | hi
    · simp [hx i hi]
    · rw [hi]
  have hcol : (∑ e ∈ S, y (g e)) = ∑ j, b j * y j := by
    rw [hpFiberSum S g y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_or_eq_of_le (hb j) with hj | hj
    · simp [hy j hj]
    · rw [hj]
  have hslot : (∑ e ∈ S, z e) = ∑ e, z e :=
    Finset.sum_subset (Finset.subset_univ _) fun e _ he => hz e he
  calc
    (∑ e ∈ S, w e) = ∑ e ∈ S, (x (f e) + y (g e) + z e) :=
      Finset.sum_congr rfl hw
    _ = _ := by simp only [Finset.sum_add_distrib, hrow, hcol, hslot]

private inductive HpPath {V E : Type*} (src dst : E → V) (enabled : E → Prop) :
    V → V → List E → Prop
  | empty (v : V) : HpPath src dst enabled v v []
  | step (e : E) {v : V} {es : List E} (he : enabled e)
      (p : HpPath src dst enabled (dst e) v es) :
      HpPath src dst enabled (src e) v (e :: es)

section

variable {V E : Type*} {src dst : E → V} {enabled : E → Prop}

private theorem hpPathEnabled {u v : V} {es : List E}
    (p : HpPath src dst enabled u v es) : ∀ e ∈ es, enabled e := by
  induction p with
  | empty _ => simp
  | step e he _ ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact he
    · exact ih k hk

private theorem hpPathStart {u v : V} {es : List E}
    (p : HpPath src dst enabled u v es) : u ∈ es.map src ++ [v] := by
  cases p <;> simp

private theorem hpPathSplit {u v : V} {es : List E}
    (p : HpPath src dst enabled u v es) {t : V} (ht : t ∈ es.map src ++ [v]) :
    ∃ l r, es = l ++ r ∧ HpPath src dst enabled u t l ∧ HpPath src dst enabled t v r := by
  induction p with
  | empty v =>
    have h : t = v := by simpa using ht
    subst t
    exact ⟨[], [], rfl, .empty v, .empty v⟩
  | @step e v es he p ih =>
    change t ∈ src e :: (es.map src ++ [v]) at ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨[], e :: es, rfl, .empty (src e), .step e he p⟩
    · obtain ⟨l, r, hes, hl, hr⟩ := ih h
      exact ⟨e :: l, r, congrArg (List.cons e) hes, .step e he hl, hr⟩

private theorem hpPathCount [DecidableEq V] {u v : V} {es : List E}
    (p : HpPath src dst enabled u v es) (t : V) :
    (es.map src).count t + (if v = t then 1 else 0) =
        (es.map dst).count t + (if u = t then 1 else 0) := by
  induction p with
  | empty _ => simp
  | step e _ _ ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    omega

private theorem hpListGain [DecidableEq E] (gain : E → ℤ) {es : List E}
    (hn : es.Nodup) : (es.map gain).sum = ∑ e ∈ es.toFinset, gain e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.nodup_cons] at hn
    simp [List.toFinset_cons, Finset.sum_insert, hn.1, ih hn.2]

private theorem hpClosedGain [DecidableEq E] [DecidableEq V] (gain : E → ℤ)
    (hcycle : ∀ C : Finset E, (∀ e ∈ C, enabled e) →
      (∀ v, (C.filter fun e => src e = v).card = (C.filter fun e => dst e = v).card) →
      (∀ v, (C.filter fun e => src e = v).card ≤ 1) → ∑ e ∈ C, gain e ≤ 0)
    {u : V} {es : List E} (p : HpPath src dst enabled u u es)
    (hn : (es.map src).Nodup) : (es.map gain).sum ≤ 0 := by
  have hd := hn.of_map src
  have hc (k : E → V) (v : V) :
      (es.toFinset.filter fun e => k e = v).card = (es.map k).count v := by
    rw [hd.card_eq_countP, List.count_eq_countP, List.countP_map]
    congr 1
  rw [hpListGain gain hd]
  apply hcycle
  · simpa only [List.mem_toFinset] using hpPathEnabled p
  · intro v
    rw [hc, hc]
    have h := hpPathCount p v
    omega
  · intro v
    rw [hc]
    exact List.nodup_iff_count_le_one.mp hn v

private theorem hpPotential [Fintype E] [DecidableEq E] [DecidableEq V] (gain : E → ℤ)
    (hcycle : ∀ C : Finset E, (∀ e ∈ C, enabled e) →
      (∀ v, (C.filter fun e => src e = v).card = (C.filter fun e => dst e = v).card) →
      (∀ v, (C.filter fun e => src e = v).card ≤ 1) → ∑ e ∈ C, gain e ≤ 0) :
    ∃ pot : V → ℤ, ∀ e, enabled e → pot (src e) + gain e ≤ pot (dst e) := by
  let Good (u : V) (z : ℤ) :=
    ∃ v es, HpPath src dst enabled u v es ∧ (es.map src ++ [v]).Nodup ∧
      z = (es.map gain).sum
  have hmax (u : V) : ∃ m, Good u m ∧ ∀ z, Good u z → z ≤ m := by
    apply Int.exists_greatest_of_bdd
    · refine ⟨∑ e, max (gain e) 0, ?_⟩
      rintro z ⟨v, es, _, hn, rfl⟩
      have hd : es.Nodup := (List.nodup_append.mp hn).1.of_map src
      rw [hpListGain gain hd]
      calc
        (∑ e ∈ es.toFinset, gain e) ≤ ∑ e ∈ es.toFinset, max (gain e) 0 :=
          Finset.sum_le_sum fun e _ => le_max_left _ _
        _ ≤ ∑ e, max (gain e) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ =>
            le_max_right _ _
    · exact ⟨0, u, [], .empty u, by simp, by simp⟩
  choose m hm hbound using hmax
  refine ⟨fun u => -m u, ?_⟩
  intro e he
  change -m (src e) + gain e ≤ -m (dst e)
  obtain ⟨v, es, p, hn, hval⟩ := hm (dst e)
  by_cases hmem : src e ∈ es.map src ++ [v]
  · obtain ⟨l, r, hes, hl, hr⟩ := hpPathSplit p hmem
    have hlr : (l.map src ++ (r.map src ++ [v])).Nodup := by
      simpa [hes, List.map_append, List.append_assoc] using hn
    obtain ⟨_, hrn, hdisj⟩ := List.nodup_append.mp hlr
    have hsn : ((e :: l).map src).Nodup :=
      List.nodup_cons.mpr
        ⟨fun h => hdisj _ h _ (hpPathStart hr) rfl, (List.nodup_append.mp hlr).1⟩
    have hc := hpClosedGain gain hcycle (.step e he hl) hsn
    have hb := hbound (src e) (r.map gain).sum ⟨v, r, hr, hrn, rfl⟩
    simp only [hes, List.map_append, List.sum_append] at hval
    simp only [List.map_cons, List.sum_cons] at hc
    omega
  · have hgood : Good (src e) (gain e + m (dst e)) := by
      refine ⟨v, e :: es, .step e he p, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨hmem, hn⟩
      · simp [hval]
    have hb := hbound _ _ hgood
    omega

end

private abbrev HpVertex (I J : Type*) := Unit ⊕ (I ⊕ J)
private abbrev HpArc (E I J : Type*) := E ⊕ ((I × Bool) ⊕ (J × Bool))

private abbrev hpHub {I J : Type*} : HpVertex I J := .inl ()
private abbrev hpRow {I J : Type*} (i : I) : HpVertex I J := .inr (.inl i)
private abbrev hpCol {I J : Type*} (j : J) : HpVertex I J := .inr (.inr j)

private abbrev hpSlot {E I J : Type*} (e : E) : HpArc E I J := .inl e
private abbrev hpRowArc {E I J : Type*} (i : I) (d : Bool) : HpArc E I J :=
  .inr (.inl (i, d))
private abbrev hpColArc {E I J : Type*} (j : J) (d : Bool) : HpArc E I J :=
  .inr (.inr (j, d))

section

variable {E I J : Type*} [DecidableEq E]

private def hpSrc (f : E → I) (g : E → J) (S : Finset E) : HpArc E I J → HpVertex I J
  | .inl e => if e ∈ S then hpCol (g e) else hpRow (f e)
  | .inr (.inl (_, true)) => hpHub
  | .inr (.inl (i, false)) => hpRow i
  | .inr (.inr (j, true)) => hpCol j
  | .inr (.inr (_, false)) => hpHub

private def hpDst (f : E → I) (g : E → J) (S : Finset E) : HpArc E I J → HpVertex I J
  | .inl e => if e ∈ S then hpRow (f e) else hpCol (g e)
  | .inr (.inl (i, true)) => hpRow i
  | .inr (.inl (_, false)) => hpHub
  | .inr (.inr (_, true)) => hpHub
  | .inr (.inr (j, false)) => hpCol j

private def hpGain (S : Finset E) (w : E → ℕ) : HpArc E I J → ℤ
  | .inl e => if e ∈ S then -(w e : ℤ) else w e
  | .inr _ => 0

variable [DecidableEq I] [DecidableEq J]

private def hpEnabled (f : E → I) (g : E → J) (S : Finset E)
    (a : I → ℕ) (b : J → ℕ) : HpArc E I J → Prop
  | .inr (.inl (i, true)) => (S.filter fun e => f e = i).card < a i
  | .inr (.inr (j, true)) => (S.filter fun e => g e = j).card < b j
  | _ => True

private theorem hpSwapCap {K : Type*} [DecidableEq K] (f : E → K)
    (S U D : Finset E) (a : K → ℕ)
    (hDS : D ⊆ S) (hSU : Disjoint S U)
    (hS : ∀ i, (S.filter fun e => f e = i).card ≤ a i)
    (hU : ∀ i, (U.filter fun e => f e = i).card ≤ 1)
    (hSlack : ∀ i, (U.filter fun e => f e = i).Nonempty →
      (D.filter fun e => f e = i) = ∅ → (S.filter fun e => f e = i).card < a i) :
    ∀ i, (((S \ D) ∪ U).filter fun e => f e = i).card ≤ a i := by
  intro i
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · have hc := Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset_filter (p := fun e => f e = i) hDS)
    have hf : (S \ D).filter (fun e => f e = i) =
        S.filter (fun e => f e = i) \ D.filter (fun e => f e = i) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [hf]
    have ha := hS i
    have hu := hU i
    by_cases hD : (D.filter fun e => f e = i) = ∅
    · by_cases hUi : (U.filter fun e => f e = i).Nonempty
      · have hh := hSlack i hUi hD
        omega
      · have hUi0 := Finset.not_nonempty_iff_eq_empty.mp hUi
        rw [hUi0, Finset.card_empty, Nat.add_zero]
        omega
    · have hD0 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
      omega
  · exact hSU.mono
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      (Finset.filter_subset _ _)

private theorem hpNoGain [Fintype E]
    (f : E → I) (g : E → J) (a : I → ℕ) (b : J → ℕ) (w : E → ℕ) (S : Finset E)
    (hs : ∀ i, (S.filter fun e => f e = i).card ≤ a i)
    (ht : ∀ j, (S.filter fun e => g e = j).card ≤ b j)
    (hmax : ∀ T : Finset E,
      (∀ i, (T.filter fun e => f e = i).card ≤ a i) →
      (∀ j, (T.filter fun e => g e = j).card ≤ b j) →
      (∑ e ∈ T, w e) ≤ ∑ e ∈ S, w e)
    (C : Finset (HpArc E I J)) (hen : ∀ k ∈ C, hpEnabled f g S a b k)
    (hbal : ∀ v, (C.filter (fun k => hpSrc f g S k = v)).card =
      (C.filter (fun k => hpDst f g S k = v)).card)
    (hout : ∀ v, (C.filter (fun k => hpSrc f g S k = v)).card ≤ 1) :
    (∑ k ∈ C, hpGain S w k) ≤ 0 := by
  let U := Finset.univ.filter (fun e : E => e ∉ S ∧ hpSlot e ∈ C)
  let D := S.filter (fun e => hpSlot e ∈ C)
  have hUm (e : E) : e ∈ U ↔ e ∉ S ∧ hpSlot e ∈ C := by simp [U]
  have hDm (e : E) : e ∈ D ↔ e ∈ S ∧ hpSlot e ∈ C := Finset.mem_filter
  have hDS : D ⊆ S := fun _ h => ((hDm _).mp h).1
  have hSU : Disjoint S U := Finset.disjoint_left.mpr fun _ hs' hu =>
    ((hUm _).mp hu).1 hs'
  have hIn (v : HpVertex I J) : (C.filter (fun k => hpDst f g S k = v)).card ≤ 1 :=
    (hbal v) ▸ hout v
  have hRow : ∀ i, (((S \ D) ∪ U).filter fun e => f e = i).card ≤ a i := by
    apply hpSwapCap f S U D a hDS hSU hs
    · intro i
      have hSub : ((U.filter fun e => f e = i).image hpSlot) ⊆
          C.filter (fun k => hpSrc f g S k = hpRow i) := by
        intro k hk
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hu, hi⟩ := Finset.mem_filter.mp he
        obtain ⟨hn, hc⟩ := (hUm e).mp hu
        exact Finset.mem_filter.mpr ⟨hc, by simp [hpSrc, hn, hi]⟩
      have hc := (Finset.card_le_card hSub).trans (hout (hpRow i))
      rwa [Finset.card_image_of_injective _ Sum.inl_injective] at hc
    · intro i hu hd
      obtain ⟨e, he⟩ := hu
      obtain ⟨heu, hei⟩ := Finset.mem_filter.mp he
      obtain ⟨henS, heC⟩ := (hUm e).mp heu
      have heOut : hpSlot e ∈ C.filter (fun k => hpSrc f g S k = hpRow i) :=
        Finset.mem_filter.mpr ⟨heC, by simp [hpSrc, henS, hei]⟩
      have hpos := Finset.card_pos.mpr ⟨_, heOut⟩
      rw [hbal (hpRow i)] at hpos
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      obtain ⟨hkC, hki⟩ := Finset.mem_filter.mp hk
      rcases k with k | (⟨k, d⟩ | ⟨k, d⟩)
      · by_cases hkS : k ∈ S
        · have hki' : f k = i := by simpa [hpDst, hkS] using hki
          have hkD : k ∈ D.filter (fun e => f e = i) :=
            Finset.mem_filter.mpr ⟨(hDm k).mpr ⟨hkS, hkC⟩, hki'⟩
          rw [hd] at hkD
          exact (Finset.notMem_empty k hkD).elim
        · simp [hpDst, hkS] at hki
      · cases d
        · simp [hpDst] at hki
        · have hki' : k = i := by simpa [hpDst] using hki
          subst k
          exact hen _ hkC
      · cases d <;> simp [hpDst] at hki
  have hCol : ∀ j, (((S \ D) ∪ U).filter fun e => g e = j).card ≤ b j := by
    apply hpSwapCap g S U D b hDS hSU ht
    · intro j
      have hSub : ((U.filter fun e => g e = j).image hpSlot) ⊆
          C.filter (fun k => hpDst f g S k = hpCol j) := by
        intro k hk
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hu, hj⟩ := Finset.mem_filter.mp he
        obtain ⟨hn, hc⟩ := (hUm e).mp hu
        exact Finset.mem_filter.mpr ⟨hc, by simp [hpDst, hn, hj]⟩
      have hc := (Finset.card_le_card hSub).trans (hIn (hpCol j))
      rwa [Finset.card_image_of_injective _ Sum.inl_injective] at hc
    · intro j hu hd
      obtain ⟨e, he⟩ := hu
      obtain ⟨heu, hej⟩ := Finset.mem_filter.mp he
      obtain ⟨henS, heC⟩ := (hUm e).mp heu
      have heIn : hpSlot e ∈ C.filter (fun k => hpDst f g S k = hpCol j) :=
        Finset.mem_filter.mpr ⟨heC, by simp [hpDst, henS, hej]⟩
      have hpos := Finset.card_pos.mpr ⟨_, heIn⟩
      rw [← hbal (hpCol j)] at hpos
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      obtain ⟨hkC, hkj⟩ := Finset.mem_filter.mp hk
      rcases k with k | (⟨k, d⟩ | ⟨k, d⟩)
      · by_cases hkS : k ∈ S
        · have hkj' : g k = j := by simpa [hpSrc, hkS] using hkj
          have hkD : k ∈ D.filter (fun e => g e = j) :=
            Finset.mem_filter.mpr ⟨(hDm k).mpr ⟨hkS, hkC⟩, hkj'⟩
          rw [hd] at hkD
          exact (Finset.notMem_empty k hkD).elim
        · simp [hpSrc, hkS] at hkj
      · cases d <;> simp [hpSrc] at hkj
      · cases d
        · simp [hpSrc] at hkj
        · have hkj' : k = j := by simpa [hpSrc] using hkj
          subst k
          exact hen _ hkC
  have hSub : (U ∪ D).image hpSlot ⊆ C := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    rcases Finset.mem_union.mp he with he | he
    · exact ((hUm e).mp he).2
    · exact ((hDm e).mp he).2
  have hGain : (∑ k ∈ C, hpGain S w k) =
      (∑ e ∈ U, (w e : ℤ)) - ∑ e ∈ D, (w e : ℤ) := by
    rw [← Finset.sum_subset hSub (f := hpGain S w)]
    · rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h)]
      rw [Finset.sum_union (hSU.symm.mono_right hDS)]
      have hu : (∑ e ∈ U, hpGain S w (hpSlot e : HpArc E I J)) = ∑ e ∈ U, (w e : ℤ) := by
        apply Finset.sum_congr rfl
        intro e he
        simp [hpGain, ((hUm e).mp he).1]
      have hd : (∑ e ∈ D, hpGain S w (hpSlot e : HpArc E I J)) = ∑ e ∈ D, -(w e : ℤ) := by
        apply Finset.sum_congr rfl
        intro e he
        simp [hpGain, ((hDm e).mp he).1]
      rw [hu, hd]
      rw [Finset.sum_neg_distrib, sub_eq_add_neg]
    · intro k hk hnot
      cases k with
      | inl e =>
        exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨e, ?_, rfl⟩
        by_cases he : e ∈ S
        · exact Finset.mem_union_right _ ((hDm e).mpr ⟨he, hk⟩)
        · exact Finset.mem_union_left _ ((hUm e).mpr ⟨he, hk⟩)
      | inr d => rfl
  have hOpt := hmax _ hRow hCol
  have hOptZ : (∑ e ∈ (S \ D) ∪ U, (w e : ℤ)) ≤
      ∑ e ∈ S, (w e : ℤ) := by exact_mod_cast hOpt
  rw [Finset.sum_union (hSU.mono_left Finset.sdiff_subset)] at hOptZ
  have hSplit := Finset.sum_sdiff (f := fun e => (w e : ℤ)) hDS
  rw [hGain]
  omega

end

private theorem hpPrices {E I J : Type*} [DecidableEq E] [DecidableEq I] [DecidableEq J]
    (f : E → I) (g : E → J) (a : I → ℕ) (b : J → ℕ) (w : E → ℕ) (S : Finset E)
    (p : HpVertex I J → ℤ)
    (hp : ∀ k, hpEnabled f g S a b k → p (hpSrc f g S k) + hpGain S w k ≤ p (hpDst f g S k)) :
    ∃ (x : I → ℕ) (y : J → ℕ) (z : E → ℕ),
      (∀ e, w e ≤ x (f e) + y (g e) + z e) ∧
      (∀ e ∈ S, w e = x (f e) + y (g e) + z e) ∧
      (∀ i, (S.filter fun e => f e = i).card < a i → x i = 0) ∧
      (∀ j, (S.filter fun e => g e = j).card < b j → y j = 0) ∧
      (∀ e, e ∉ S → z e = 0) := by
  let x (i : I) := (p hpHub - p (hpRow i)).toNat
  let y (j : J) := (p (hpCol j) - p hpHub).toNat
  let z (e : E) := if e ∈ S then w e - x (f e) - y (g e) else 0
  have hrow (i : I) : p (hpRow i) ≤ p hpHub := by
    simpa [hpSrc, hpDst, hpGain] using hp (hpRowArc i false) (by trivial)
  have hcol (j : J) : p hpHub ≤ p (hpCol j) := by
    simpa [hpSrc, hpDst, hpGain] using hp (hpColArc j false) (by trivial)
  have hx (i : I) : (x i : ℤ) = p hpHub - p (hpRow i) :=
    Int.toNat_of_nonneg (Int.sub_nonneg_of_le (hrow i))
  have hy (j : J) : (y j : ℤ) = p (hpCol j) - p hpHub :=
    Int.toNat_of_nonneg (Int.sub_nonneg_of_le (hcol j))
  have hxy (e : E) : ((x (f e) + y (g e) : ℕ) : ℤ) =
      p (hpCol (g e)) - p (hpRow (f e)) := by
    have hr := hx (f e)
    have hc := hy (g e)
    omega
  have hsel (e : E) (he : e ∈ S) : w e = x (f e) + y (g e) + z e := by
    have hr : p (hpCol (g e)) + -(w e : ℤ) ≤ p (hpRow (f e)) := by
      simpa [hpSrc, hpDst, hpGain, he] using hp (hpSlot e) (by trivial)
    have hc := hxy e
    simp only [z, he, ite_true]
    omega
  refine ⟨x, y, z, ?_, hsel, ?_, ?_, ?_⟩
  · intro e
    by_cases he : e ∈ S
    · exact (hsel e he).le
    · have hr : p (hpRow (f e)) + (w e : ℤ) ≤ p (hpCol (g e)) := by
        simpa [hpSrc, hpDst, hpGain, he] using hp (hpSlot e) (by trivial)
      have hc := hxy e
      simp only [z, he, ite_false]
      omega
  · intro i hi
    have hr : p hpHub ≤ p (hpRow i) := by
      simpa [hpSrc, hpDst, hpGain] using hp (hpRowArc i true) hi
    have hc := hx i
    omega
  · intro j hj
    have hc : p (hpCol j) ≤ p hpHub := by
      simpa [hpSrc, hpDst, hpGain] using hp (hpColArc j true) hj
    have hr := hy j
    omega
  · intro e he
    simp [z, he]

theorem Conjectures.Goldbach.Hpz79aDual : (by
  classical
  exact
    ∀ (n r c : ℕ) (f : Fin n → Fin r) (g : Fin n → Fin c)
      (a : Fin r → ℕ) (b : Fin c → ℕ),
      let L := fun A : Finset (Fin n) => ∀ i, (A.filter fun e => f e = i).card = a i
      let R := fun B : Finset (Fin n) => ∀ j, (B.filter fun e => g e = j).card = b j
      (∃ A, L A) → (∃ B, R B) →
      ∀ w : Fin n → ℕ, ∃ t : ℕ,
        IsGreatest {v : ℕ | ∃ A B, L A ∧ R B ∧ v = ∑ e ∈ A ∩ B, w e} t ∧
        IsLeast {v : ℕ | ∃ (x : Fin r → ℕ) (y : Fin c → ℕ) (z : Fin n → ℕ),
          (∀ e, w e ≤ x (f e) + y (g e) + z e) ∧
          v = (∑ i, a i * x i) + (∑ j, b j * y j) + ∑ e, z e} t) := by
  classical
  intro n r c f g a b
  dsimp only
  rintro ⟨A₀, hA₀⟩ ⟨B₀, hB₀⟩ w
  let RowOK (S : Finset (Fin n)) := ∀ i, (S.filter fun e => f e = i).card ≤ a i
  let ColOK (S : Finset (Fin n)) := ∀ j, (S.filter fun e => g e = j).card ≤ b j
  let W (S : Finset (Fin n)) := ∑ e ∈ S, w e
  let feasible := (Finset.univ : Finset (Finset (Fin n))).filter fun S => RowOK S ∧ ColOK S
  have hfeasible (S : Finset (Fin n)) : S ∈ feasible ↔ RowOK S ∧ ColOK S := by
    simp [feasible]
  have hne : feasible.Nonempty := ⟨∅, (hfeasible _).mpr
    ⟨fun _ => by simp, fun _ => by simp⟩⟩
  obtain ⟨S, hS, hbest⟩ := Finset.exists_max_image feasible W hne
  obtain ⟨hs, ht⟩ := (hfeasible S).mp hS
  have hmax (T : Finset (Fin n)) (hr : RowOK T) (hc : ColOK T) : W T ≤ W S :=
    hbest T ((hfeasible T).mpr ⟨hr, hc⟩)
  have hupper (A B : Finset (Fin n))
      (hA : ∀ i, (A.filter fun e => f e = i).card = a i)
      (hB : ∀ j, (B.filter fun e => g e = j).card = b j) : W (A ∩ B) ≤ W S := by
    apply hmax
    · intro i
      rw [← hA i]
      exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
    · intro j
      rw [← hB j]
      exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
  obtain ⟨A, hSA, hA⟩ := hpExtend f a S A₀ hs hA₀
  obtain ⟨B, hSB, hB⟩ := hpExtend g b S B₀ ht hB₀
  have hval : W S = W (A ∩ B) :=
    le_antisymm
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_inter hSA hSB)
        fun e _ _ => Nat.zero_le (w e))
      (hupper A B hA hB)
  obtain ⟨p, hp⟩ := hpPotential (hpGain (I := Fin r) (J := Fin c) S w)
    (hpNoGain f g a b w S hs ht hmax)
  obtain ⟨x, y, z, hcover, heq, hx, hy, hz⟩ := hpPrices f g a b w S p hp
  refine ⟨W S, ⟨⟨A, B, hA, hB, hval⟩, ?_⟩, ⟨⟨x, y, z, hcover, ?_⟩, ?_⟩⟩
  · rintro _ ⟨A', B', hA', hB', rfl⟩
    exact hupper A' B' hA' hB'
  · exact hpTight S f g a b w x y z hs ht heq hx hy hz
  · rintro _ ⟨x', y', z', hcover', rfl⟩
    exact hpWeak S f g a b w x' y' z' hs ht hcover'
