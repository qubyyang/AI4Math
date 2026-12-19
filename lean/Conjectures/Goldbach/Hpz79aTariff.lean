import Mathlib

namespace Hpz79aTariffAux

inductive HpWalk {V E : Type*} (s t : E → V) : V → V → List E → Prop
  | nil (v : V) : HpWalk s t v v []
  | cons (e : E) {v : V} {es : List E} : HpWalk s t (t e) v es → HpWalk s t (s e) v (e :: es)

private theorem hpWalkJoin {V E : Type*} {s t : E → V} {u v : V} {xs : List E}
    (hx : HpWalk s t u v xs) {w : V} {ys : List E} (hy : HpWalk s t v w ys) :
    HpWalk s t u w (xs ++ ys) := by
  induction hx with
  | nil _ => exact hy
  | cons e _ ih => exact HpWalk.cons e (ih hy)

private theorem hpWalkSplit {V E : Type*} {s t : E → V} {u v : V} {xs ys : List E}
    (h : HpWalk s t u v (xs ++ ys)) :
    ∃ m, HpWalk s t u m xs ∧ HpWalk s t m v ys := by
  induction xs generalizing u with
  | nil => exact ⟨u, HpWalk.nil u, h⟩
  | cons e xs ih =>
    cases h with
    | cons _ ht =>
      obtain ⟨m, hm, hy⟩ := ih ht
      exact ⟨m, HpWalk.cons e hm, hy⟩

private theorem hpWalkSource {V E : Type*} {s t : E → V} {u v : V} {e : E} {es : List E}
    (h : HpWalk s t u v (e :: es)) : u = s e := by
  cases h
  rfl

private theorem hpWalkRemove {V E : Type*} {s t : E → V} {u v : V}
    {e : E} {xs ys zs : List E}
    (h : HpWalk s t u v (xs ++ ((e :: ys) ++ (e :: zs)))) :
    HpWalk s t (s e) (s e) (e :: ys) ∧ HpWalk s t u v (xs ++ (e :: zs)) := by
  obtain ⟨m, hx, hr⟩ := hpWalkSplit (xs := xs) (ys := (e :: ys) ++ (e :: zs)) h
  obtain ⟨q, hy, hz⟩ := hpWalkSplit (xs := e :: ys) (ys := e :: zs) hr
  have hm := hpWalkSource hy
  have hq := hpWalkSource hz
  subst m
  subst q
  exact ⟨hy, hpWalkJoin hx hz⟩

private theorem hpRepeat {E : Type*} {es : List E} (h : ¬ es.Nodup) :
    ∃ xs e ys zs, es = xs ++ ((e :: ys) ++ (e :: zs)) := by
  classical
  induction es with
  | nil => simp at h
  | cons e es ih =>
    by_cases he : e ∈ es
    · obtain ⟨ys, zs, rfl⟩ := List.append_of_mem he
      exact ⟨[], e, ys, zs, rfl⟩
    · have ht : ¬ es.Nodup := fun hn => h (List.nodup_cons.mpr ⟨he, hn⟩)
      obtain ⟨xs, d, ys, zs, rfl⟩ := ih ht
      exact ⟨e :: xs, d, ys, zs, rfl⟩

private theorem hpWalkBound {V E : Type*} (s t : E → V) (k : E → ℤ) (b : ℤ)
    (hb : ∀ es : List E, es.Nodup → b ≤ (es.map k).sum)
    (hc : ∀ v es, HpWalk s t v v es → es.Nodup → 0 ≤ (es.map k).sum) :
    ∀ es u v, HpWalk s t u v es → (u = v → 0 ≤ (es.map k).sum) ∧ b ≤ (es.map k).sum := by
  classical
  have aux : ∀ m : ℕ, ∀ es : List E, es.length = m → ∀ u v,
      HpWalk s t u v es → (u = v → 0 ≤ (es.map k).sum) ∧ b ≤ (es.map k).sum := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro es han u v hw
      by_cases hn : es.Nodup
      · exact ⟨fun huv => hc u es (huv ▸ hw) hn, hb es hn⟩
      · obtain ⟨xs, e, ys, zs, rfl⟩ := hpRepeat hn
        obtain ⟨hcyc, hrem⟩ := hpWalkRemove hw
        have h₁ : (e :: ys).length < m := by
          simp only [List.length_append, List.length_cons] at han ⊢
          omega
        have h₂ : (xs ++ (e :: zs)).length < m := by
          simp only [List.length_append, List.length_cons] at han ⊢
          omega
        have hcost := (ih _ h₁ _ rfl _ _ hcyc).1 rfl
        obtain ⟨hclose, hbound⟩ := ih _ h₂ _ rfl _ _ hrem
        simp only [List.map_append, List.sum_append] at hbound hclose ⊢
        constructor
        · intro huv
          have hzero := hclose huv
          omega
        · omega
  exact fun es u v hw => aux es.length es rfl u v hw

private theorem hpPotential {V E : Type*} [Fintype E] (s t : E → V) (k : E → ℤ)
    (hc : ∀ v es, HpWalk s t v v es → es.Nodup → 0 ≤ (es.map k).sum) :
    ∃ p : V → ℤ, ∀ e, p (t e) ≤ p (s e) + k e := by
  classical
  let b : ℤ := ∑ e : E, min 0 (k e)
  have hb (es : List E) (hn : es.Nodup) : b ≤ (es.map k).sum := by
    calc
      b ≤ ∑ e ∈ es.toFinset, min 0 (k e) :=
        Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _) fun e _ _ =>
          min_le_left 0 (k e)
      _ ≤ ∑ e ∈ es.toFinset, k e :=
        Finset.sum_le_sum fun e _ => min_le_right 0 (k e)
      _ = (es.map k).sum := by
        rw [← List.toFinset_eq hn]
        rfl
  have least (v : V) : ∃ z : ℤ,
      (∃ u es, HpWalk s t u v es ∧ z = (es.map k).sum) ∧
        ∀ y : ℤ, (∃ u es, HpWalk s t u v es ∧ y = (es.map k).sum) → z ≤ y := by
    apply Int.exists_least_of_bdd
    · refine ⟨b, ?_⟩
      rintro _ ⟨u, es, hw, rfl⟩
      exact (hpWalkBound s t k b hb hc es u v hw).2
    · exact ⟨0, v, [], HpWalk.nil v, rfl⟩
  choose p hp hmin using least
  refine ⟨p, fun e => ?_⟩
  obtain ⟨u, es, hw, hcost⟩ := hp (s e)
  apply hmin (t e)
  refine ⟨u, es ++ [e], hpWalkJoin hw (HpWalk.cons e (HpWalk.nil (t e))), ?_⟩
  simp [hcost]

def hpBalance {V E : Type*} [DecidableEq V] (s t : E → V) (F : Finset E)
    (v : V) : ℤ :=
  ∑ e ∈ F, ((if s e = v then 1 else 0) - (if t e = v then 1 else 0) : ℤ)

def hpTotal {E : Type*} (k : E → ℤ) (F : Finset E) : ℤ :=
  ∑ e ∈ F, k e

def hpSrc {V E : Type*} [DecidableEq E] (s t : E → V) (F : Finset E) (e : E) : V :=
  if e ∈ F then t e else s e

def hpDst {V E : Type*} [DecidableEq E] (s t : E → V) (F : Finset E) (e : E) : V :=
  if e ∈ F then s e else t e

def hpWeight {E : Type*} [DecidableEq E] (k : E → ℤ) (F : Finset E) (e : E) : ℤ :=
  if e ∈ F then -k e else k e

private theorem hpReplaceSum {E : Type*} [DecidableEq E] [Fintype E]
    (F C : Finset E) (k : E → ℤ) :
    hpTotal k ((F \ C) ∪ (C \ F)) = hpTotal k F + hpTotal (hpWeight k F) C := by
  have hind (D : Finset E) (p : E → ℤ) :
      hpTotal p D = ∑ e, if e ∈ D then p e else 0 := by
    have h : (Finset.univ : Finset E).filter (· ∈ D) = D := by
      ext e
      simp
    simp only [hpTotal, ← Finset.sum_filter, h]
  rw [hind, hind F, hind C, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hF : e ∈ F <;> by_cases hC : e ∈ C <;> simp [hF, hC, hpWeight]

private theorem hpListSum {E : Type*} [DecidableEq E] (k : E → ℤ) {es : List E}
    (hn : es.Nodup) : hpTotal k es.toFinset = (es.map k).sum := by
  induction es with
  | nil => simp [hpTotal]
  | cons e es ih =>
    have hn' := List.nodup_cons.mp hn
    have h := ih hn'.2
    unfold hpTotal at h
    simp [hpTotal, Finset.sum_insert, hn'.1, h]

private theorem hpWalkSum {V E : Type*} [DecidableEq V] (s t : E → V)
    (z : V) {u v : V} {es : List E} (hw : HpWalk s t u v es) :
    (es.map (fun e => ((if s e = z then 1 else 0) - (if t e = z then 1 else 0) : ℤ))).sum =
      (if u = z then 1 else 0) - (if v = z then 1 else 0) := by
  induction hw with
  | nil => simp
  | cons e h ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem hpNoNegCycle {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (s t : E → V) (k : E → ℤ) (F : Finset E)
    (hmin : ∀ G : Finset E, (∀ v, hpBalance s t G v = hpBalance s t F v) →
      hpTotal k F ≤ hpTotal k G)
    {v : V} {es : List E} (hw : HpWalk (hpSrc s t F) (hpDst s t F) v v es)
    (hn : es.Nodup) : 0 ≤ (es.map (hpWeight k F)).sum := by
  let G := (F \ es.toFinset) ∪ (es.toFinset \ F)
  have hG (z : V) : hpBalance s t G z = hpBalance s t F z := by
    let d := fun e => ((if s e = z then 1 else 0) - (if t e = z then 1 else 0) : ℤ)
    change hpTotal d G = hpTotal d F
    change hpTotal d ((F \ es.toFinset) ∪ (es.toFinset \ F)) = hpTotal d F
    rw [hpReplaceSum, hpListSum _ hn]
    have hd : hpWeight d F = fun e =>
        ((if hpSrc s t F e = z then 1 else 0) - (if hpDst s t F e = z then 1 else 0) : ℤ) := by
      funext e
      by_cases he : e ∈ F <;> simp [hpWeight, hpSrc, hpDst, he, d, neg_sub]
    rw [hd, hpWalkSum _ _ z hw, sub_self, add_zero]
  have hh := hmin G hG
  change hpTotal k F ≤ hpTotal k ((F \ es.toFinset) ∪ (es.toFinset \ F)) at hh
  rw [hpReplaceSum, hpListSum _ hn] at hh
  omega

abbrev HpV (r c n : ℕ) := Option (Fin r ⊕ Fin c ⊕ Fin n)

abbrev HpE (n : ℕ) := Fin n × (Bool × Bool)

def hpRow {r c n : ℕ} (i : Fin r) : HpV r c n := some (.inl i)

def hpCol {r c n : ℕ} (j : Fin c) : HpV r c n := some (.inr (.inl j))

def hpSlot {r c n : ℕ} (e : Fin n) : HpV r c n := some (.inr (.inr e))

def hpSrc0 {r c n : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c) :
    HpE n → HpV r c n
  | (e, false, false) => hpRow (f e)
  | (e, false, true) => hpCol (g e)
  | (e, true, _) => hpSlot e

def hpDst0 {r c n : ℕ} : HpE n → HpV r c n
  | (e, false, _) => hpSlot e
  | (_, true, _) => none

def hpCost {n : ℕ} (w : Fin n → ℕ) : HpE n → ℤ
  | (e, true, true) => (w e : ℤ)
  | _ => 0

def hpEncode {n : ℕ} (A B : Finset (Fin n)) : Finset (HpE n) :=
  Finset.univ.filter fun z =>
    (z.2.1 = false ∧ z.2.2 = false ∧ z.1 ∈ A) ∨
    (z.2.1 = false ∧ z.2.2 = true ∧ z.1 ∈ B) ∨
    (z.2.1 = true ∧ z.2.2 = false ∧ (z.1 ∈ A ∨ z.1 ∈ B)) ∨
    (z.2.1 = true ∧ z.2.2 = true ∧ z.1 ∈ A ∧ z.1 ∈ B)

def hpDecodeLeft {n : ℕ} (F : Finset (HpE n)) : Finset (Fin n) :=
  Finset.univ.filter fun e => (e, false, false) ∈ F

def hpDecodeRight {n : ℕ} (F : Finset (HpE n)) : Finset (Fin n) :=
  Finset.univ.filter fun e => (e, false, true) ∈ F

theorem hpEncodeMemRow {n : ℕ} (A B : Finset (Fin n)) (e : Fin n) :
    (e, false, false) ∈ hpEncode A B ↔ e ∈ A := by
  simp [hpEncode]

theorem hpEncodeMemCol {n : ℕ} (A B : Finset (Fin n)) (e : Fin n) :
    (e, false, true) ∈ hpEncode A B ↔ e ∈ B := by
  simp [hpEncode]

theorem hpEncodeMemFree {n : ℕ} (A B : Finset (Fin n)) (e : Fin n) :
    (e, true, false) ∈ hpEncode A B ↔ e ∈ A ∨ e ∈ B := by
  simp [hpEncode]

theorem hpEncodeMemPaid {n : ℕ} (A B : Finset (Fin n)) (e : Fin n) :
    (e, true, true) ∈ hpEncode A B ↔ e ∈ A ∧ e ∈ B := by
  simp [hpEncode]

theorem hpSumAllEdges {n : ℕ} (k : HpE n → ℤ) :
    (∑ z, k z) =
      ∑ e, (k (e, false, false) + k (e, false, true) +
        k (e, true, false) + k (e, true, true)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  omega

theorem hpSumSelected {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α) (k : α → ℤ) :
    (∑ z ∈ F, k z) = ∑ z, if z ∈ F then k z else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem hpSumEdges {n : ℕ} (F : Finset (HpE n)) (k : HpE n → ℤ) :
    (∑ z ∈ F, k z) = ∑ e,
      ((if (e, false, false) ∈ F then k (e, false, false) else 0) +
        (if (e, false, true) ∈ F then k (e, false, true) else 0) +
        (if (e, true, false) ∈ F then k (e, true, false) else 0) +
        (if (e, true, true) ∈ F then k (e, true, true) else 0)) := by
  rw [hpSumSelected F]
  exact hpSumAllEdges _

theorem hpBalanceRow {r c n : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (F : Finset (HpE n)) (i : Fin r) :
    hpBalance (hpSrc0 f g) hpDst0 F (hpRow i) =
      ((hpDecodeLeft F).filter (fun e => f e = i)).card := by
  rw [hpBalance, hpSumEdges, Finset.natCast_card_filter, hpSumSelected (hpDecodeLeft F)]
  apply Finset.sum_congr rfl
  intro e _
  simp [hpSrc0, hpDst0, hpRow, hpCol, hpSlot, hpDecodeLeft]

theorem hpBalanceCol {r c n : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (F : Finset (HpE n)) (j : Fin c) :
    hpBalance (hpSrc0 f g) hpDst0 F (hpCol j) =
      ((hpDecodeRight F).filter (fun e => g e = j)).card := by
  rw [hpBalance, hpSumEdges, Finset.natCast_card_filter, hpSumSelected (hpDecodeRight F)]
  apply Finset.sum_congr rfl
  intro e _
  simp [hpSrc0, hpDst0, hpRow, hpCol, hpSlot, hpDecodeRight]

theorem hpBalanceSlot {r c n : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (F : Finset (HpE n)) (e : Fin n) :
    hpBalance (hpSrc0 f g) hpDst0 F (hpSlot e) =
      (if (e, true, false) ∈ F then 1 else 0) +
      (if (e, true, true) ∈ F then 1 else 0) -
      (if (e, false, false) ∈ F then 1 else 0) -
      (if (e, false, true) ∈ F then 1 else 0) := by
  rw [hpBalance, hpSumEdges, Finset.sum_eq_single e]
  · simp [hpSrc0, hpDst0, hpSlot, hpRow, hpCol]
    split_ifs <;> omega
  · intro d _ hd
    simp [hpSrc0, hpDst0, hpSlot, hpRow, hpCol, hd]
  · simp

theorem hpCostSum {n : ℕ} (w : Fin n → ℕ) (F : Finset (HpE n)) :
    hpTotal (hpCost w) F = ∑ e, if (e, true, true) ∈ F then (w e : ℤ) else 0 := by
  rw [hpTotal, hpSumEdges]
  simp [hpCost]

theorem hpEncodeCost {n : ℕ} (w : Fin n → ℕ) (A B : Finset (Fin n)) :
    hpTotal (hpCost w) (hpEncode A B) = ∑ e ∈ A ∩ B, (w e : ℤ) := by
  rw [hpCostSum, hpSumSelected (A ∩ B)]
  simp [hpEncode]

theorem hpDecodeCost {r c n : ℕ} (w : Fin n → ℕ) (f : Fin n → Fin r) (g : Fin n → Fin c)
    (F : Finset (HpE n)) (hslot : ∀ e, hpBalance (hpSrc0 f g) hpDst0 F (hpSlot e) = 0) :
    (∑ e ∈ hpDecodeLeft F ∩ hpDecodeRight F, (w e : ℤ)) ≤ hpTotal (hpCost w) F := by
  rw [hpCostSum, hpSumSelected (hpDecodeLeft F ∩ hpDecodeRight F)]
  apply Finset.sum_le_sum
  intro e _
  have hb := hslot e
  rw [hpBalanceSlot] at hb
  simp only [Finset.mem_inter, hpDecodeLeft, hpDecodeRight, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hl : (e, false, false) ∈ F <;> by_cases hr : (e, false, true) ∈ F <;>
    by_cases hf : (e, true, false) ∈ F <;> by_cases hp : (e, true, true) ∈ F <;>
    simp [hl, hr, hf, hp] at hb ⊢

theorem hpEncodeLeft {n : ℕ} (A B : Finset (Fin n)) :
    hpDecodeLeft (hpEncode A B) = A := by
  ext e
  simp [hpDecodeLeft, hpEncode]

theorem hpEncodeRight {n : ℕ} (A B : Finset (Fin n)) :
    hpDecodeRight (hpEncode A B) = B := by
  ext e
  simp [hpDecodeRight, hpEncode]

theorem hpEncodeSlot {r c n : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (A B : Finset (Fin n)) (e : Fin n) :
    hpBalance (hpSrc0 f g) hpDst0 (hpEncode A B) (hpSlot e) = 0 := by
  rw [hpBalanceSlot]
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> simp [hpEncode, hA, hB]

theorem hpEncodeRoot {r c n : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (A B : Finset (Fin n)) :
    hpBalance (hpSrc0 f g) hpDst0 (hpEncode A B) none = -((A.card : ℤ) + B.card) := by
  have hcard (S : Finset (Fin n)) :
      (S.card : ℤ) = ∑ e : Fin n, if e ∈ S then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_one]
  rw [hpBalance, hpSumEdges, hcard A, hcard B]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;>
    simp [hpSrc0, hpDst0, hpRow, hpCol, hpSlot, hpEncode, hA, hB]

theorem hpEncodeBalance {r c n : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (A B A' B' : Finset (Fin n))
    (hrow : ∀ i, (A.filter fun e => f e = i).card = (A'.filter fun e => f e = i).card)
    (hcol : ∀ j, (B.filter fun e => g e = j).card = (B'.filter fun e => g e = j).card)
    (v : HpV r c n) :
    hpBalance (hpSrc0 f g) hpDst0 (hpEncode A B) v =
      hpBalance (hpSrc0 f g) hpDst0 (hpEncode A' B') v := by
  rcases v with _ | (i | j | e)
  · have hA : A.card = A'.card := by
      rw [Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.univ)
        (f := f) (fun _ _ => Finset.mem_univ _),
        Finset.card_eq_sum_card_fiberwise (s := A') (t := Finset.univ)
        (f := f) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun i _ => hrow i
    have hB : B.card = B'.card := by
      rw [Finset.card_eq_sum_card_fiberwise (s := B) (t := Finset.univ)
        (f := g) (fun _ _ => Finset.mem_univ _),
        Finset.card_eq_sum_card_fiberwise (s := B') (t := Finset.univ)
        (f := g) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun j _ => hcol j
    simp only [hpEncodeRoot, hA, hB]
  · change hpBalance _ _ _ (hpRow i) = hpBalance _ _ _ (hpRow i)
    simp only [hpBalanceRow, hpEncodeLeft, hrow i]
  · change hpBalance _ _ _ (hpCol j) = hpBalance _ _ _ (hpCol j)
    simp only [hpBalanceCol, hpEncodeRight, hcol j]
  · change hpBalance _ _ _ (hpSlot e) = hpBalance _ _ _ (hpSlot e)
    simp only [hpEncodeSlot]

private def hpFee (u v w : ℤ) : ℤ :=
  max (max u v) (u + v - w)

private theorem hpFeeBound (u v w : ℤ) (hu : 0 ≤ u)
    (l r : Bool) :
    (if l then u else 0) + (if r then v else 0) - (if l && r then w else 0) ≤
      hpFee u v w := by
  have hl : u ≤ hpFee u v w := (le_max_left _ _).trans (le_max_left _ _)
  have hr : v ≤ hpFee u v w := (le_max_right _ _).trans (le_max_left _ _)
  have hb : u + v - w ≤ hpFee u v w := le_max_right _ _
  cases l <;> cases r <;> simp <;> omega

private theorem hpClippedFee (u v q w : ℤ) (hw : 0 ≤ w) (l r : Prop) [Decidable l] [Decidable r]
    (hl : if l then q ≤ u else u ≤ q)
    (hr : if r then q ≤ v else v ≤ q)
    (hf : if l ∨ r then 0 ≤ q else q ≤ 0)
    (hp : if l ∧ r then w ≤ q else q ≤ w) :
    hpFee (u.toNat : ℤ) (v.toNat : ℤ) w =
      (if l then (u.toNat : ℤ) else 0) + (if r then (v.toNat : ℤ) else 0) -
        (if l ∧ r then w else 0) := by
  by_cases h₁ : l <;> by_cases h₂ : r <;> simp [h₁, h₂, hpFee] at * <;> omega

private def hpScore {n : ℕ} (A B : Finset (Fin n))
    (X Y W : Fin n → ℤ) (e : Fin n) : ℤ :=
  (if e ∈ A then X e else 0) + (if e ∈ B then Y e else 0) -
    (if e ∈ A ∩ B then W e else 0)

private theorem hpSumRevenue {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : κ → ι) (A : Finset κ) (a : ι → ℕ) (x : ι → ℕ)
    (hA : ∀ i, (A.filter fun e => f e = i).card = a i) :
    (∑ e ∈ A, (x (f e) : ℤ)) = ∑ i, (a i : ℤ) * x i := by
  rw [← Finset.sum_fiberwise A f (fun e => (x (f e) : ℤ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hA i, ← nsmul_eq_mul]
  apply Finset.sum_eq_card_nsmul
  intro e he
  rw [(Finset.mem_filter.mp he).2]

private theorem hpSumScore {n r c : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (a : Fin r → ℕ) (b : Fin c → ℕ) (A B : Finset (Fin n))
    (hA : ∀ i, (A.filter fun e => f e = i).card = a i)
    (hB : ∀ j, (B.filter fun e => g e = j).card = b j)
    (x : Fin r → ℕ) (y : Fin c → ℕ) (w : Fin n → ℕ) :
    (∑ e, hpScore A B (fun e => (x (f e) : ℤ)) (fun e => (y (g e) : ℤ))
        (fun e => (w e : ℤ)) e) =
      (∑ i, (a i : ℤ) * x i) + (∑ j, (b j : ℤ) * y j) - ∑ e ∈ A ∩ B, (w e : ℤ) := by
  simp only [hpScore, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hpSumRevenue f A a x hA, hpSumRevenue g B b y hB]

private theorem hpScoreLeFee {n : ℕ} (A B : Finset (Fin n)) (X Y W : Fin n → ℤ)
    (e : Fin n) (hX : 0 ≤ X e) :
    hpScore A B X Y W e ≤ hpFee (X e) (Y e) (W e) := by
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B
  · simpa [hpScore, hA, hB] using hpFeeBound (X e) (Y e) (W e) hX true true
  · simpa [hpScore, hA, hB] using hpFeeBound (X e) (Y e) (W e) hX true false
  · simpa [hpScore, hA, hB] using hpFeeBound (X e) (Y e) (W e) hX false true
  · simpa [hpScore, hA, hB] using hpFeeBound (X e) (Y e) (W e) hX false false

private theorem hpWeakDual {n r c : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (a : Fin r → ℕ) (b : Fin c → ℕ) (A B : Finset (Fin n))
    (hA : ∀ i, (A.filter fun e => f e = i).card = a i)
    (hB : ∀ j, (B.filter fun e => g e = j).card = b j)
    (x : Fin r → ℕ) (y : Fin c → ℕ) (w : Fin n → ℕ) :
    (∑ i, (a i : ℤ) * x i) + (∑ j, (b j : ℤ) * y j) -
        ∑ e, hpFee (x (f e)) (y (g e)) (w e) ≤ ∑ e ∈ A ∩ B, (w e : ℤ) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun (e : Fin n) _ => hpScoreLeFee A B (fun e => (x (f e) : ℤ))
      (fun e => (y (g e) : ℤ)) (fun e => (w e : ℤ)) e (Int.natCast_nonneg _))
  rw [hpSumScore f g a b A B hA hB x y w] at h
  omega

private theorem hpPriceAtSlot {n r c : ℕ} (f : Fin n → Fin r) (g : Fin n → Fin c)
    (A B : Finset (Fin n)) (w : Fin n → ℕ) (p : HpV r c n → ℤ)
    (h : ∀ z, p (hpDst (hpSrc0 f g) hpDst0 (hpEncode A B) z) ≤
      p (hpSrc (hpSrc0 f g) hpDst0 (hpEncode A B) z) +
        hpWeight (hpCost w) (hpEncode A B) z)
    (e : Fin n) :
    hpFee ((p none - p (hpRow (f e))).toNat : ℤ)
        ((p none - p (hpCol (g e))).toNat : ℤ) (w e) =
      hpScore A B (fun d => ((p none - p (hpRow (f d))).toNat : ℤ))
        (fun d => ((p none - p (hpCol (g d))).toNat : ℤ)) (fun d => (w d : ℤ)) e := by
  have hArc (z : HpE n) :
      if z ∈ hpEncode A B then p (hpSrc0 f g z) + hpCost w z ≤ p (hpDst0 z)
      else p (hpDst0 z) ≤ p (hpSrc0 f g z) + hpCost w z := by
    have hz := h z
    by_cases he : z ∈ hpEncode A B
    · simp only [hpSrc, hpDst, hpWeight, ite_eq_left he] at hz ⊢
      omega
    · simpa only [hpSrc, hpDst, hpWeight, ite_eq_right he] using hz
  let u := p none - p (hpRow (f e))
  let v := p none - p (hpCol (g e))
  let q := p none - p (hpSlot e)
  have hRow : if e ∈ A then q ≤ u else u ≤ q := by
    have hh := hArc (e, false, false)
    simp only [hpEncodeMemRow, hpSrc0, hpDst0, hpCost, add_zero] at hh
    by_cases he : e ∈ A <;> simp [he, q, u] at hh ⊢ <;> omega
  have hCol : if e ∈ B then q ≤ v else v ≤ q := by
    have hh := hArc (e, false, true)
    simp only [hpEncodeMemCol, hpSrc0, hpDst0, hpCost, add_zero] at hh
    by_cases he : e ∈ B <;> simp [he, q, v] at hh ⊢ <;> omega
  have hFree : if e ∈ A ∨ e ∈ B then 0 ≤ q else q ≤ 0 := by
    have hh := hArc (e, true, false)
    simp only [hpEncodeMemFree, hpSrc0, hpDst0, hpCost, add_zero] at hh
    by_cases he : e ∈ A ∨ e ∈ B <;> simp [he, q] at hh ⊢ <;> omega
  have hPaid : if e ∈ A ∧ e ∈ B then (w e : ℤ) ≤ q else q ≤ (w e : ℤ) := by
    have hh := hArc (e, true, true)
    simp only [hpEncodeMemPaid, hpSrc0, hpDst0, hpCost] at hh
    by_cases he : e ∈ A ∧ e ∈ B <;> simp [he, q] at hh ⊢ <;> omega
  simpa only [hpScore, Finset.mem_inter, u, v] using
    hpClippedFee u v q (w e) (Int.natCast_nonneg _) (e ∈ A) (e ∈ B) hRow hCol hFree hPaid

end Hpz79aTariffAux

open Hpz79aTariffAux in
theorem Conjectures.Goldbach.Hpz79aTariff : (by
  classical
  exact
    ∀ (n r c : ℕ) (f : Fin n → Fin r) (g : Fin n → Fin c)
      (a : Fin r → ℕ) (b : Fin c → ℕ),
      let L := fun A : Finset (Fin n) => ∀ i, (A.filter fun e => f e = i).card = a i
      let R := fun B : Finset (Fin n) => ∀ j, (B.filter fun e => g e = j).card = b j
      (∃ A, L A) → (∃ B, R B) →
      ∀ w : Fin n → ℕ, ∃ t : ℤ,
        IsLeast {v : ℤ | ∃ A B, L A ∧ R B ∧ v = ∑ e ∈ A ∩ B, (w e : ℤ)} t ∧
        IsGreatest {v : ℤ | ∃ (x : Fin r → ℕ) (y : Fin c → ℕ),
          v = (∑ i, (a i : ℤ) * x i) + (∑ j, (b j : ℤ) * y j) -
            ∑ e, max (max (x (f e) : ℤ) (y (g e) : ℤ)) ((x (f e) : ℤ) + y (g e) - w e)} t) := by
  classical
  intro n r c f g a b
  dsimp only
  intro hL hR w
  obtain ⟨A₀, hA₀⟩ := hL
  obtain ⟨B₀, hB₀⟩ := hR
  let F₀ := hpEncode A₀ B₀
  let S : Set (Finset (HpE n)) :=
    {F | ∀ v, hpBalance (hpSrc0 f g) hpDst0 F v = hpBalance (hpSrc0 f g) hpDst0 F₀ v}
  obtain ⟨F, hF, hmin⟩ :=
    Set.exists_min_image S (hpTotal (hpCost w)) (Set.toFinite S) ⟨F₀, fun _ => rfl⟩
  change ∀ v, hpBalance (hpSrc0 f g) hpDst0 F v = hpBalance (hpSrc0 f g) hpDst0 F₀ v at hF
  let A := hpDecodeLeft F
  let B := hpDecodeRight F
  have hA (i : Fin r) : (A.filter fun e => f e = i).card = a i := by
    have hh := hF (hpRow i)
    rw [hpBalanceRow, hpBalanceRow] at hh
    change ((A.filter fun e => f e = i).card : ℤ) =
      (((hpDecodeLeft (hpEncode A₀ B₀)).filter fun e => f e = i).card : ℤ) at hh
    rw [hpEncodeLeft, hA₀ i] at hh
    exact Int.ofNat_inj.mp hh
  have hB (j : Fin c) : (B.filter fun e => g e = j).card = b j := by
    have hh := hF (hpCol j)
    rw [hpBalanceCol, hpBalanceCol] at hh
    change ((B.filter fun e => g e = j).card : ℤ) =
      (((hpDecodeRight (hpEncode A₀ B₀)).filter fun e => g e = j).card : ℤ) at hh
    rw [hpEncodeRight, hB₀ j] at hh
    exact Int.ofNat_inj.mp hh
  have hslot (e : Fin n) : hpBalance (hpSrc0 f g) hpDst0 F (hpSlot e) = 0 :=
    (hF _).trans (hpEncodeSlot f g A₀ B₀ e)
  have hcanon : hpEncode A B ∈ S :=
    hpEncodeBalance f g A B A₀ B₀ (fun i => (hA i).trans (hA₀ i).symm)
      (fun j => (hB j).trans (hB₀ j).symm)
  have hcost : hpTotal (hpCost w) (hpEncode A B) ≤ hpTotal (hpCost w) F := by
    rw [hpEncodeCost]
    exact hpDecodeCost w f g F hslot
  have hbest (G : Finset (HpE n))
      (hG : ∀ v, hpBalance (hpSrc0 f g) hpDst0 G v =
        hpBalance (hpSrc0 f g) hpDst0 (hpEncode A B) v) :
      hpTotal (hpCost w) (hpEncode A B) ≤ hpTotal (hpCost w) G :=
    hcost.trans (hmin G (fun v => (hG v).trans (hcanon v)))
  obtain ⟨p, hp⟩ :=
    hpPotential (hpSrc (hpSrc0 f g) hpDst0 (hpEncode A B))
      (hpDst (hpSrc0 f g) hpDst0 (hpEncode A B)) (hpWeight (hpCost w) (hpEncode A B))
      (fun _ _ walk hn => hpNoNegCycle (hpSrc0 f g) hpDst0 (hpCost w) (hpEncode A B) hbest walk hn)
  let x (i : Fin r) := (p none - p (hpRow i)).toNat
  let y (j : Fin c) := (p none - p (hpCol j)).toNat
  have hs :
      (∑ e, hpFee (x (f e)) (y (g e)) (w e)) =
        (∑ i, (a i : ℤ) * x i) + (∑ j, (b j : ℤ) * y j) - ∑ e ∈ A ∩ B, (w e : ℤ) := by
    rw [← hpSumScore f g a b A B hA hB x y w]
    exact Finset.sum_congr rfl (fun e _ => hpPriceAtSlot f g A B w p hp e)
  have heq :
      (∑ i, (a i : ℤ) * x i) + (∑ j, (b j : ℤ) * y j) -
        (∑ e, hpFee (x (f e)) (y (g e)) (w e)) = ∑ e ∈ A ∩ B, (w e : ℤ) := by
    omega
  refine ⟨_, ⟨⟨A, B, hA, hB, rfl⟩, ?_⟩, ⟨⟨x, y, heq.symm⟩, ?_⟩⟩
  · rintro _ ⟨C, D, hC, hD, rfl⟩
    have h := hpWeakDual f g a b C D hC hD x y w
    rwa [heq] at h
  · rintro _ ⟨x', y', rfl⟩
    exact hpWeakDual f g a b A B hA hB x' y' w
