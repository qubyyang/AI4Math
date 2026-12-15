import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin

open scoped BigOperators

private abbrev SXPoint := Fin 10 × Fin 10

private abbrev sxBlock (L : Fin 3 → SXPoint → Fin 10) (p : SXPoint) : Prop :=
  (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4

private abbrev sxFar (L : Fin 3 → SXPoint → Fin 10) (p : SXPoint) : Prop :=
  4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val

private theorem sxFibre
    (L : Fin 3 → SXPoint → Fin 10)
    (hBlock : ∀ p : SXPoint,
      (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
    (index : SXPoint → Fin 10)
    (hIndex : ∀ a : Fin 3, Function.Bijective (fun p => (index p, L a p)))
    (i : Fin 10) :
    ((Finset.univ.filter (sxFar L)).filter (fun p => index p = i)).card =
      2 * (((Finset.univ.filter (sxBlock L)).filter (fun p => index p = i)).card - 1) := by
  classical
  let S := Finset.univ.filter (fun p => index p = i)
  have memS (p) : p ∈ S ↔ index p = i := by simp [S]
  have cardOn (a : Fin 3) (T : Finset (Fin 10)) :
      (S.filter (fun p => L a p ∈ T)).card = T.card := by
    refine Finset.card_bij (fun p _ => L a p) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq he
      have hp' := (memS p).mp (Finset.mem_filter.mp hp).1
      have hq' := (memS q).mp (Finset.mem_filter.mp hq).1
      exact (hIndex a).1 (Prod.ext (hp'.trans hq'.symm) he)
    · intro v hv
      obtain ⟨p, hp⟩ := (hIndex a).2 (i, v)
      have hpi : index p = i := congrArg Prod.fst hp
      have hpv : L a p = v := congrArg Prod.snd hp
      exact ⟨p, Finset.mem_filter.mpr ⟨(memS p).mpr hpi, hpv ▸ hv⟩, hpv⟩
  have size : S.card = 10 := by
    simpa using cardOn 0 Finset.univ
  have markedSize (a : Fin 3) : (S.filter (fun p => (L a p).val < 4)).card = 4 := by
    simpa [Finset.mem_Iio, Fin.lt_def] using cardOn a (Finset.Iio (4 : Fin 10))
  have pointCount (p : Fin 10 × Fin 10) :
      (if sxFar L p then 1 else 0) +
        (if (L 0 p).val < 4 then 1 else 0) +
        (if (L 1 p).val < 4 then 1 else 0) +
        (if (L 2 p).val < 4 then 1 else 0) =
        1 + 2 * (if sxBlock L p then 1 else 0 : ℕ) := by
    have saturated := hBlock p
    simp only [sxFar, sxBlock, ← Nat.not_lt]
    by_cases h0 : (L 0 p).val < 4 <;>
      by_cases h1 : (L 1 p).val < 4 <;>
      by_cases h2 : (L 2 p).val < 4 <;>
      simp [h0, h1, h2] at saturated ⊢
  have summed :=
    Finset.sum_congr (s₁ := S) rfl (fun p _ => pointCount p)
  have count :
      (S.filter (sxFar L)).card + (S.filter (fun p => (L 0 p).val < 4)).card +
        (S.filter (fun p => (L 1 p).val < 4)).card +
        (S.filter (fun p => (L 2 p).val < 4)).card =
      S.card + 2 * (S.filter (sxBlock L)).card := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using summed
  rw [size, markedSize 0, markedSize 1, markedSize 2] at count
  rw [Finset.filter_comm Finset.univ (p := sxBlock L) (q := fun p => index p = i),
    Finset.filter_comm Finset.univ (p := sxFar L) (q := fun p => index p = i)]
  change (S.filter (sxFar L)).card = 2 * ((S.filter (sxBlock L)).card - 1)
  omega

private theorem sxProfileCover (t : Fin 10 → ℕ) (k : ℕ) (hk : k ≠ 1)
    (h : (Finset.univ.filter (fun i => t i = 1)).card +
      (Finset.univ.filter (fun i => t i = k)).card = 10) (i : Fin 10) :
    t i = 1 ∨ t i = k := by
  have hd : Disjoint (Finset.univ.filter (fun i => t i = 1))
      (Finset.univ.filter (fun i => t i = k)) := by
    refine Finset.disjoint_left.mpr (fun j hj hj' => hk ?_)
    exact ((Finset.mem_filter.mp hj').2).symm.trans (Finset.mem_filter.mp hj).2
  have hu : (Finset.univ.filter (fun i => t i = 1)) ∪
      (Finset.univ.filter (fun i => t i = k)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hd, h]
    simp
  have hi := Finset.mem_univ i
  rw [← hu] at hi
  simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using hi

private def sxSlice (S : Finset SXPoint) (index : SXPoint → Fin 10) (i : Fin 10) :
    Finset SXPoint := S.filter (fun p => index p = i)

private theorem sxSliceSub {S T : Finset SXPoint} (h : T ⊆ S)
    (index : SXPoint → Fin 10) (i : Fin 10) :
    sxSlice T index i ⊆ sxSlice S index i :=
  fun _ hp => Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

private theorem sxSliceDiff {S T : Finset SXPoint} (h : T ⊆ S)
    (index : SXPoint → Fin 10) (i : Fin 10) :
    (sxSlice (S \ T) index i).card =
      (sxSlice S index i).card - (sxSlice T index i).card := by
  have he : sxSlice (S \ T) index i = sxSlice S index i \ sxSlice T index i := by
    ext p
    simp only [sxSlice, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [he, Finset.card_sdiff_of_subset (sxSliceSub h index i)]

theorem Conjectures.MolsTen.S4SxExplicitFarGraph : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock4 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
  let Blk : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let Far : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  let degB0B : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b ∧ tC L p.2 = 2)).card
  let degB0C : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => tB L p.1 = 3 ∧ p.2 = c)).card
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    ProfOf (tB L) = (7, 0, 3, 0) → ProfOf (tC L) = (4, 6, 0, 0) →
    (∀ c : Label, tC L c = 2 → degB0C L c ≤ 1) ∧
    (∀ b : Label, tB L b = 3 → degB0B L b ≤ 2) ∧
    (∀ p : Point, ((p ∈ Far L) ↔
      (tB L p.1 = 3 ∧ tC L p.2 = 2 ∧ p ∉ Blk L ∧ ¬ (degB0B L p.1 = 1 ∧ degB0C L p.2 = 0)))))) := by
  classical
  dsimp only
  intro L hArray hBlock _ hProfB hProfC
  let B := Finset.univ.filter (sxBlock L)
  let F := Finset.univ.filter (sxFar L)
  let tB (b : Fin 10) := (sxSlice B Prod.fst b).card
  let tC (c : Fin 10) := (sxSlice B Prod.snd c).card
  let R := Finset.univ.filter (fun b => tB b = 3)
  let C := Finset.univ.filter (fun c => tC c = 2)
  let C₁ := Finset.univ.filter (fun c => tC c = 1)
  have rCard : R.card = 3 := congrArg (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1) hProfB
  have cCard : C.card = 6 := congrArg (fun q : ℕ × ℕ × ℕ × ℕ => q.2.1) hProfC
  have c₁Card : C₁.card = 4 := congrArg (fun q : ℕ × ℕ × ℕ × ℕ => q.1) hProfC
  have b₁Card : (Finset.univ.filter (fun b => tB b = 1)).card = 7 :=
    congrArg (fun q : ℕ × ℕ × ℕ × ℕ => q.1) hProfB
  have bProfile : ∀ b, tB b = 1 ∨ tB b = 3 :=
    sxProfileCover tB 3 (by decide) (by rw [b₁Card, show _ = R.card from rfl, rCard])
  have cProfile : ∀ c, tC c = 1 ∨ tC c = 2 :=
    sxProfileCover tC 2 (by decide) (by change C₁.card + C.card = 10; rw [c₁Card, cCard])
  have memR (b) : b ∈ R ↔ tB b = 3 := by simp [R]
  have memC (c) : c ∈ C ↔ tC c = 2 := by simp [C]
  have fRow (b) : (sxSlice F Prod.fst b).card = 2 * (tB b - 1) :=
    sxFibre L hBlock Prod.fst hArray.1 b
  have fCol (c) : (sxSlice F Prod.snd c).card = 2 * (tC c - 1) :=
    sxFibre L hBlock Prod.snd hArray.2.1 c
  -- In the multi-hit grid G, Q is the complement of the far graph.
  -- E consists of the block incidences in G, and D is the part of Q outside E.
  let G := R.product C
  let Q := G \ F
  let E := B ∩ G
  let D := Q \ E
  let dB (b : Fin 10) := (sxSlice E Prod.fst b).card
  let dC (c : Fin 10) := (sxSlice E Prod.snd c).card
  have farInGrid : F ⊆ G := by
    intro p hp
    have hb : 0 < (sxSlice F Prod.fst p.1).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hc : 0 < (sxSlice F Prod.snd p.2).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    rw [fRow] at hb
    rw [fCol] at hc
    exact Finset.mem_product.mpr
      ⟨(memR _).mpr (by have := bProfile p.1; omega),
       (memC _).mpr (by have := cProfile p.2; omega)⟩
  have blockNotFar {p} (hp : p ∈ B) : p ∉ F := by
    intro hf
    have hb := (Finset.mem_filter.mp hp).2.1
    have hh := (Finset.mem_filter.mp hf).2.1
    omega
  have eInQ : E ⊆ Q := by
    intro p hp
    obtain ⟨hb, hg⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hg, blockNotFar hb⟩
  have rowG (b) (hb : b ∈ R) : (sxSlice G Prod.fst b).card = 6 := by
    have hs : R.filter (fun i => i = b) = {b} := by
      ext i
      simp +contextual [hb]
    change ((R.product C).filter (fun p => p.1 = b)).card = 6
    rw [Finset.product_eq_sprod, Finset.filter_product_left (s := R) (t := C) (fun i => i = b),
      hs, Finset.card_product, Finset.card_singleton, one_mul, cCard]
  have colG (c) (hc : c ∈ C) : (sxSlice G Prod.snd c).card = 3 := by
    have hs : C.filter (fun i => i = c) = {c} := by
      ext i
      simp +contextual [hc]
    change ((R.product C).filter (fun p => p.2 = c)).card = 3
    rw [Finset.product_eq_sprod, Finset.filter_product_right (s := R) (t := C) (fun i => i = c),
      hs, Finset.card_product, Finset.card_singleton, mul_one, rCard]
  have rowQ (b) (hb : b ∈ R) : (sxSlice Q Prod.fst b).card = 2 := by
    rw [show Q = G \ F from rfl, sxSliceDiff farInGrid, rowG b hb, fRow, (memR b).mp hb]
  have colQ (c) (hc : c ∈ C) : (sxSlice Q Prod.snd c).card = 1 := by
    rw [show Q = G \ F from rfl, sxSliceDiff farInGrid, colG c hc, fCol, (memC c).mp hc]
  have rowBound (b) (hb : b ∈ R) : dB b ≤ 2 := by
    simpa only [dB, rowQ b hb] using Finset.card_le_card (sxSliceSub eInQ Prod.fst b)
  have colBound (c) (hc : c ∈ C) : dC c ≤ 1 := by
    simpa only [dC, colQ c hc] using Finset.card_le_card (sxSliceSub eInQ Prod.snd c)
  have rowD (b) (hb : b ∈ R) : (sxSlice D Prod.fst b).card = 2 - dB b := by
    rw [show D = Q \ E from rfl, sxSliceDiff eInQ, rowQ b hb]
  have colD (c) (hc : c ∈ C) : (sxSlice D Prod.snd c).card = 1 - dC c := by
    rw [show D = Q \ E from rfl, sxSliceDiff eInQ, colQ c hc]

  -- Count the block incidences on the three rows in R.
  let S := B.filter (fun p => p.1 ∈ R)
  have sCard : S.card = 9 := by
    calc
      S.card = ∑ b ∈ R, tB b :=
        (Finset.sum_card_fiberwise_eq_card_filter B R Prod.fst).symm
      _ = R.card * 3 := Finset.sum_const_nat (fun b hb => (memR b).mp hb)
      _ = 9 := by rw [rCard]
  have eInS : E ⊆ S := by
    intro p hp
    obtain ⟨hb, hg⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_filter.mpr ⟨hb, (Finset.mem_product.mp hg).1⟩
  have outsideBlockRows {p} (hp : p ∈ S \ E) : p ∈ B ∧ tC p.2 = 1 := by
    obtain ⟨hs, he⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hb, hr⟩ := Finset.mem_filter.mp hs
    refine ⟨hb, (cProfile p.2).resolve_right (fun h => he ?_)⟩
    exact Finset.mem_inter.mpr ⟨hb, Finset.mem_product.mpr ⟨hr, (memC _).mpr h⟩⟩
  have outsideCard : (S \ E).card ≤ C₁.card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (outsideBlockRows hp).2⟩
    · intro p hp q hq hpq
      obtain ⟨hb, ht⟩ := outsideBlockRows hp
      have hqB := (outsideBlockRows hq).1
      have hone : (sxSlice B Prod.snd p.2).card ≤ 1 := ht.le
      exact Finset.card_le_one.mp hone p (Finset.mem_filter.mpr ⟨hb, rfl⟩)
        q (Finset.mem_filter.mpr ⟨hqB, hpq.symm⟩)
  have eCard : 5 ≤ E.card := by
    have he := Finset.card_le_card eInS
    rw [Finset.card_sdiff_of_subset eInS, sCard, c₁Card] at outsideCard
    omega

  -- The complement has one point per column, so at most one lies outside the block.
  have qCard : Q.card = 6 := by
    calc
      Q.card = ∑ c ∈ C, (sxSlice Q Prod.snd c).card :=
        Finset.card_eq_sum_card_fiberwise
          (fun _ hp => (Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1).2)
      _ = C.card * 1 := Finset.sum_const_nat colQ
      _ = 6 := by rw [cCard]
  have dCard : D.card ≤ 1 := by
    change (Q \ E).card ≤ 1
    rw [Finset.card_sdiff_of_subset eInQ, qCard]
    omega
  have dMem (p) (hb : p.1 ∈ R) (hc : p.2 ∈ C) :
      p ∈ D ↔ dB p.1 = 1 ∧ dC p.2 = 0 := by
    constructor
    · intro hp
      have hRow : (sxSlice D Prod.fst p.1).card = 1 := by
        have hpos := Finset.card_pos.mpr
          (show (sxSlice D Prod.fst p.1).Nonempty from ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
        have hle := Finset.card_le_card (Finset.filter_subset (s := D) (fun q => q.1 = p.1))
        change (sxSlice D Prod.fst p.1).card ≤ D.card at hle
        omega
      have hCol := Finset.card_pos.mpr
        (show (sxSlice D Prod.snd p.2).Nonempty from ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
      rw [rowD _ hb] at hRow
      rw [colD _ hc] at hCol
      omega
    · rintro ⟨hr, ht⟩
      have hRow : 0 < (sxSlice D Prod.fst p.1).card := by rw [rowD _ hb, hr]; decide
      have hCol : 0 < (sxSlice D Prod.snd p.2).card := by rw [colD _ hc, ht]; decide
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hRow
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hCol
      obtain ⟨hqD, hq₁⟩ := Finset.mem_filter.mp hq
      obtain ⟨huD, hu₂⟩ := Finset.mem_filter.mp hu
      have hqu := Finset.card_le_one.mp dCard q hqD u huD
      have hqp : q = p := Prod.ext hq₁ (hqu.symm ▸ hu₂)
      exact hqp ▸ hqD
  have colDeg (c) (hc : c ∈ C) :
      dC c = (B.filter (fun p => tB p.1 = 3 ∧ p.2 = c)).card := by
    change (sxSlice E Prod.snd c).card = _
    apply congrArg Finset.card
    ext p
    simp only [sxSlice, E, G, Finset.mem_filter, Finset.mem_inter,
      Finset.product_eq_sprod, Finset.mem_product,
      memR]
    constructor
    · rintro ⟨⟨hp, hr, _⟩, he⟩
      exact ⟨hp, hr, he⟩
    · rintro ⟨hp, hr, he⟩
      exact ⟨⟨hp, hr, he.symm ▸ hc⟩, he⟩
  have rowDeg (b) (hb : b ∈ R) :
      dB b = (B.filter (fun p => p.1 = b ∧ tC p.2 = 2)).card := by
    change (sxSlice E Prod.fst b).card = _
    apply congrArg Finset.card
    ext p
    simp only [sxSlice, E, G, Finset.mem_filter, Finset.mem_inter,
      Finset.product_eq_sprod, Finset.mem_product,
      memC]
    constructor
    · rintro ⟨⟨hp, _, hc⟩, he⟩
      exact ⟨hp, he, hc⟩
    · rintro ⟨hp, he, hc⟩
      exact ⟨⟨hp, he.symm ▸ hb, hc⟩, he⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hc' := (memC c).mpr hc
    exact (colDeg c hc') ▸ colBound c hc'
  · intro b hb
    have hb' := (memR b).mpr hb
    exact (rowDeg b hb') ▸ rowBound b hb'
  · intro p
    change p ∈ F ↔ tB p.1 = 3 ∧ tC p.2 = 2 ∧ p ∉ B ∧
      ¬ ((B.filter (fun q => q.1 = p.1 ∧ tC q.2 = 2)).card = 1 ∧
         (B.filter (fun q => tB q.1 = 3 ∧ q.2 = p.2)).card = 0)
    constructor
    · intro hp
      obtain ⟨hr, hc⟩ := Finset.mem_product.mp (farInGrid hp)
      refine ⟨(memR _).mp hr, (memC _).mp hc, fun h => blockNotFar h hp, ?_⟩
      rw [← rowDeg _ hr, ← colDeg _ hc, ← dMem p hr hc]
      exact fun hd => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).2 hp
    · rintro ⟨hb, hc, hBlockFree, hDegree⟩
      have hr := (memR _).mpr hb
      have hc' := (memC _).mpr hc
      rw [← rowDeg _ hr, ← colDeg _ hc', ← dMem p hr hc'] at hDegree
      by_contra hp
      have hq : p ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hr, hc'⟩, hp⟩
      exact hDegree (Finset.mem_sdiff.mpr ⟨hq, fun he => hBlockFree (Finset.mem_inter.mp he).1⟩)
