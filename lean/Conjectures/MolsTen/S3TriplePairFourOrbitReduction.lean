import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FinCases

namespace MolsFourOrbitProof

private abbrev Label : Type := Fin 10

private abbrev Axis : Type := Fin 3

private abbrev Point : Type := Label × Label

private abbrev Levels : Type := Axis → Point → Label

private def IsArray : Levels → Prop := fun L =>
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private def z3Val : Fin 9 → Axis → Label := fun x =>
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def s3Block56 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]

private def IsFar : Levels → Point → Prop := fun L p =>
  3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val

private def IsArm : Levels → Point → Prop := fun L p =>
  (L 0 p).val < 3 ∨ (L 1 p).val < 3 ∨ (L 2 p).val < 3

private def Row2Diag : Levels → Prop := fun L =>
  ∀ a : Axis,
    L a (2, 1) = 3 ∧ L a (2, 0) = 4 ∧ L a (2, 4) = 5 ∧ L a (2, 6) = 6 ∧
    L a (2, 7) = 7 ∧ L a (2, 8) = 8 ∧ L a (2, 9) = 9

private def Norm56Base : Levels → Prop := fun L =>
  IsArray L ∧
  (∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a) ∧
  Row2Diag L ∧
  L 0 (0, 7) = 2 ∧ L 1 (0, 8) = 2 ∧ L 2 (0, 9) = 1 ∧
  (L 0 (6, 1)).val < (L 0 (7, 1)).val ∧
  (L 0 (7, 1)).val < (L 0 (8, 1)).val ∧
  (L 0 (8, 1)).val < (L 0 (9, 1)).val ∧
  (∀ p : Point, p.1 ≠ 2 → (∀ x : Fin 9, p ≠ s3Block56 x) →
    L 0 p ≠ L 1 p ∧ L 0 p ≠ L 2 p ∧ L 1 p ≠ L 2 p)

private def Norm56 : Levels → Prop := fun L =>
  Norm56Base L ∧ IsFar L (1, 6) ∧ IsArm L (3, 6) ∧ IsArm L (4, 6)

private def Orb1 : Levels → Prop := fun L => IsFar L (1, 3) ∧ IsFar L (3, 3) ∧ IsArm L (4, 3) ∧ IsArm L (5, 3)

private def Orb2 : Levels → Prop := fun L => IsFar L (1, 3) ∧ IsFar L (5, 3) ∧ IsArm L (3, 3) ∧ IsArm L (4, 3) ∧ IsArm L (1, 4) ∧ IsArm L (1, 5)

private def Orb3 : Levels → Prop := fun L => IsFar L (3, 3) ∧ IsFar L (4, 3) ∧ IsArm L (1, 3) ∧ IsArm L (5, 3) ∧ (IsFar L (1, 0) ∨ (IsFar L (1, 2) ∧ IsFar L (1, 5)))

private def Orb4 : Levels → Prop := fun L => IsFar L (3, 3) ∧ IsFar L (5, 3) ∧ IsArm L (1, 3) ∧ IsArm L (4, 3)

private def HasBlock (L : Levels) : Prop :=
  ∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a

private theorem armIff (L : Levels) (p : Point) : IsArm L p ↔ ¬ IsFar L p := by
  unfold IsArm IsFar
  omega

private instance (L : Levels) (p : Point) : Decidable (IsFar L p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))


private def reindexLevels (L : Levels) (r c : Equiv.Perm Label)
    (axes : Equiv.Perm Axis) (symbols : Axis → Equiv.Perm Label) : Levels :=
  fun a p => symbols a (L (axes a) (r p.1, c p.2))

private theorem reindexArray {L : Levels} (h : IsArray L) (r c : Equiv.Perm Label)
    (axes : Equiv.Perm Axis) (symbols : Axis → Equiv.Perm Label) :
    IsArray (reindexLevels L r c axes symbols) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have hb := (r.symm.prodCongr (symbols a)).bijective.comp
      ((h.1 (axes a)).comp (r.prodCongr c).bijective)
    change Function.Bijective (fun p : Point =>
      (r.symm (r p.1), reindexLevels L r c axes symbols a p)) at hb
    simpa only [Equiv.symm_apply_apply] using hb
  · intro a
    have hb := (c.symm.prodCongr (symbols a)).bijective.comp
      ((h.2.1 (axes a)).comp (r.prodCongr c).bijective)
    change Function.Bijective (fun p : Point =>
      (c.symm (c p.2), reindexLevels L r c axes symbols a p)) at hb
    simpa only [Equiv.symm_apply_apply] using hb
  · intro a b hab
    exact ((symbols a).prodCongr (symbols b)).bijective.comp
      ((h.2.2 (axes a) (axes b) (fun e => hab (axes.injective e))).comp
        (r.prodCongr c).bijective)

private def stabRow (k : Fin 3) : Equiv.Perm Label :=
  let rotate : Equiv.Perm Label := (Equiv.swap 1 3).trans (Equiv.swap 1 4)
  if k = 0 then rotate else if k = 1 then rotate.symm else Equiv.swap 3 4

private def stabCol (k : Fin 3) : Equiv.Perm Label :=
  let rotate : Equiv.Perm Label := (Equiv.swap 2 5).trans (Equiv.swap 2 3)
  if k = 0 then rotate else if k = 1 then rotate.symm
  else (Equiv.swap 0 4).trans (Equiv.swap 2 5)

private def stabAxis (k : Fin 3) : Equiv.Perm Axis :=
  let rotate : Equiv.Perm Axis := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  if k = 0 then rotate.symm else if k = 1 then rotate else Equiv.swap 0 1

private def stabSymbol (k : Fin 3) (a : Axis) : Equiv.Perm Label :=
  if k = 0 then
    if a = 1 then Equiv.refl Label else Equiv.swap 1 2
  else if k = 1 then
    if a = 0 then Equiv.refl Label else Equiv.swap 1 2
  else if a = 2 then Equiv.swap 0 2 else Equiv.swap 0 1

private def stabIndex (k : Fin 3) : Fin 9 → Fin 9 :=
  if k = 0 then ![0, 5, 7, 2, 4, 6, 1, 3, 8]
  else if k = 1 then ![0, 6, 3, 7, 4, 1, 5, 2, 8]
  else ![4, 1, 7, 3, 0, 6, 5, 2, 8]

private def stab (k : Fin 3) (L : Levels) : Levels :=
  reindexLevels L (stabRow k) (stabCol k) (stabAxis k) (stabSymbol k)

private theorem stabPoint : ∀ (k : Fin 3) (x : Fin 9),
    (stabRow k (s3Block56 x).1, stabCol k (s3Block56 x).2) =
      s3Block56 (stabIndex k x) := by decide

private theorem stabValues : ∀ (k : Fin 3) (x : Fin 9) (a : Axis),
    stabSymbol k a (z3Val (stabIndex k x) (stabAxis k a)) = z3Val x a := by decide

private theorem stabArray (k : Fin 3) (L : Levels) (hA : IsArray L) (hB : HasBlock L) :
    IsArray (stab k L) ∧ HasBlock (stab k L) := by
  refine ⟨reindexArray hA _ _ _ _, ?_⟩
  intro x a
  unfold stab reindexLevels
  rw [stabPoint k x, hB]
  exact stabValues k x a

private theorem stabSymbolThreshold : ∀ (k : Fin 3) (a : Axis) (v : Label),
    3 ≤ (stabSymbol k a v).val ↔ 3 ≤ v.val := by decide

private theorem stabFarAll (L : Levels) (p : Point) :
    IsFar L p ↔ ∀ a : Axis, 3 ≤ (L a p).val := by
  constructor
  · rintro ⟨h0, h1, h2⟩ a
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

private theorem stabFar (k : Fin 3) (L : Levels) (r c : Label) :
    IsFar (stab k L) (r,c) ↔ IsFar L (stabRow k r, stabCol k c) := by
  rw [stabFarAll, stabFarAll]
  unfold stab reindexLevels
  simp only [stabSymbolThreshold]
  constructor
  · intro h a
    simpa only [Equiv.apply_symm_apply] using h ((stabAxis k).symm a)
  · intro h a
    exact h (stabAxis k a)

private theorem matchSmallPair :
    ∀ a e : Axis, a ≠ e → ∀ u v : Fin 3, ∃ x : Fin 9,
      (z3Val x a).val = u.val ∧ (z3Val x e).val = v.val := by decide

private theorem anchorSmall : ∀ x : Fin 9, ∀ a : Axis, (z3Val x a).val < 3 := by decide

private theorem twoSmallAnchor (L : Levels) (h : IsArray L) (hb : HasBlock L)
    (p : Point) (a e : Axis) (hne : a ≠ e)
    (ha : (L a p).val < 3) (he : (L e p).val < 3) :
    ∃ x : Fin 9, p = s3Block56 x := by
  obtain ⟨x, hx₁, hx₂⟩ := matchSmallPair a e hne ⟨_, ha⟩ ⟨_, he⟩
  exact ⟨x, (h.2.2 a e hne).injective
    (Prod.ext ((Fin.ext hx₁).symm.trans (hb x a).symm)
      ((Fin.ext hx₂).symm.trans (hb x e).symm))⟩

private def farBit (L : Levels) (p : Point) : ℕ := if IsFar L p then 1 else 0

private def anchorBit (p : Point) : ℕ := if ∃ x : Fin 9, p = s3Block56 x then 1 else 0

private theorem farBitOne (L : Levels) (p : Point) : farBit L p = 1 ↔ IsFar L p := by
  unfold farBit
  split <;> simp_all

private theorem farBitZero (L : Levels) (p : Point) : farBit L p = 0 ↔ IsArm L p := by
  rw [armIff]
  unfold farBit
  split <;> simp_all

private theorem farBitBound (L : Levels) (p : Point) : farBit L p ≤ 1 := by
  unfold farBit
  split <;> decide

private theorem anchorNotFar (L : Levels) (hb : HasBlock L) (x : Fin 9) :
    farBit L (s3Block56 x) = 0 :=
  (farBitZero L _).mpr (Or.inl (by rw [hb x 0]; exact anchorSmall x 0))

private theorem fibreBits (L : Levels) (h : IsArray L) (hb : HasBlock L)
    (f : Label → Point) (hf : ∀ a : Axis, Function.Injective (fun i => L a (f i))) :
    (∑ i : Label, farBit L (f i)) = 2 * (∑ i : Label, anchorBit (f i)) + 1 := by
  have markedCount (a : Axis) :
      (∑ i : Label, (if (L a (f i)).val < 3 then 1 else 0 : ℕ)) = 3 := by
    rw [Finset.sum_boole]
    let T := Finset.Iio (3 : Fin 10)
    have hbiv := Finite.injective_iff_bijective.mp (hf a)
    have hc : (Finset.univ.filter (fun i : Label => (L a (f i)).val < 3)).card = T.card := by
      refine Finset.card_bij (fun i _ => L a (f i)) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ hij
        exact hf a hij
      · intro v hv
        obtain ⟨i, hi⟩ := hbiv.surjective v
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
        change L a (f i) = v at hi
        rw [hi]
        change v < (3 : Fin 10)
        exact Finset.mem_Iio.mp hv
    exact hc.trans (by decide)
  have pointCount (p : Point) :
      farBit L p + (if (L 0 p).val < 3 then 1 else 0) + (if (L 1 p).val < 3 then 1 else 0) +
        (if (L 2 p).val < 3 then 1 else 0) = 1 + 2 * anchorBit p := by
    by_cases hp : ∃ x : Fin 9, p = s3Block56 x
    · obtain ⟨x, rfl⟩ := hp
      rw [anchorNotFar L hb x, hb x 0, hb x 1, hb x 2]
      simp [anchorBit, anchorSmall]
    · have h₀₁ (h₀ : (L 0 p).val < 3) (h₁ : (L 1 p).val < 3) : False :=
        hp (twoSmallAnchor L h hb p 0 1 (by decide) h₀ h₁)
      have h₀₂ (h₀ : (L 0 p).val < 3) (h₂ : (L 2 p).val < 3) : False :=
        hp (twoSmallAnchor L h hb p 0 2 (by decide) h₀ h₂)
      have h₁₂ (h₁ : (L 1 p).val < 3) (h₂ : (L 2 p).val < 3) : False :=
        hp (twoSmallAnchor L h hb p 1 2 (by decide) h₁ h₂)
      by_cases h₀ : (L 0 p).val < 3 <;> by_cases h₁ : (L 1 p).val < 3 <;>
        by_cases h₂ : (L 2 p).val < 3
      all_goals
        first
        | exact (h₀₁ h₀ h₁).elim
        | exact (h₀₂ h₀ h₂).elim
        | exact (h₁₂ h₁ h₂).elim
        | have hz : farBit L p = 0 := (farBitZero L p).mpr (by unfold IsArm; omega)
          simp [anchorBit, hp, hz, h₀, h₁, h₂]
        | have ho : farBit L p = 1 := (farBitOne L p).mpr ⟨by omega, by omega, by omega⟩
          simp [anchorBit, hp, ho, h₀, h₁, h₂]
  have hc := Finset.sum_congr (s₁ := (Finset.univ : Finset Label)) rfl (fun i _ => pointCount (f i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.nsmul_eq_mul,
    Nat.mul_one, Finset.card_univ, Fintype.card_fin, markedCount] at hc
  omega

private theorem rowBits (L : Levels) (h : IsArray L) (hb : HasBlock L) (r : Label) :
    (∑ c : Label, farBit L (r,c)) = 2 * (∑ c : Label, anchorBit (r,c)) + 1 :=
  fibreBits L h hb (fun c => (r,c))
    (fun a c d he => by
      have same : (r,c) = (r,d) := (h.1 a).injective (Prod.ext rfl he)
      exact congrArg Prod.snd same)

private theorem colBits (L : Levels) (h : IsArray L) (hb : HasBlock L) (c : Label) :
    (∑ r : Label, farBit L (r,c)) = 2 * (∑ r : Label, anchorBit (r,c)) + 1 :=
  fibreBits L h hb (fun r => (r,c))
    (fun a r t he => by
      have same : (r,c) = (t,c) := (h.2.1 a).injective (Prod.ext rfl he)
      exact congrArg Prod.fst same)

private theorem row2Contains :
    ∀ (a : Axis) (v : Fin 3), ∃ x : Fin 9,
      (s3Block56 x).1 = 2 ∧ (z3Val x a).val = v.val := by decide

private theorem col1Contains :
    ∀ (a : Axis) (v : Fin 3), ∃ x : Fin 9,
      (s3Block56 x).2 = 1 ∧ (z3Val x a).val = v.val := by decide

private theorem row2Far (L : Levels) (h : IsArray L) (hb : HasBlock L)
    (c : Label) (hc : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5) : IsFar L (2,c) := by
  have row2Cols :
      ∀ x : Fin 9, (s3Block56 x).1 = 2 →
        (s3Block56 x).2 = 2 ∨ (s3Block56 x).2 = 3 ∨ (s3Block56 x).2 = 5 := by decide
  have axisFar (a : Axis) : 3 ≤ (L a (2,c)).val := by
    by_contra hn
    obtain ⟨x, hx, hv⟩ := row2Contains a ⟨_, Nat.lt_of_not_ge hn⟩
    have same := (h.1 a).injective (Prod.ext hx.symm
      ((Fin.ext hv).symm.trans (hb x a).symm))
    have he : c = (s3Block56 x).2 := congrArg Prod.snd same
    rw [he] at hc
    rcases row2Cols x hx with h₂ | h₃ | h₅
    · exact hc.1 h₂
    · exact hc.2.1 h₃
    · exact hc.2.2 h₅
  exact ⟨axisFar 0, axisFar 1, axisFar 2⟩

private theorem col1Far (L : Levels) (h : IsArray L) (hb : HasBlock L)
    (r : Label) (hr : r ≠ 1 ∧ r ≠ 3 ∧ r ≠ 4) : IsFar L (r,1) := by
  have col1Rows :
      ∀ x : Fin 9, (s3Block56 x).2 = 1 →
        (s3Block56 x).1 = 1 ∨ (s3Block56 x).1 = 3 ∨ (s3Block56 x).1 = 4 := by decide
  have axisFar (a : Axis) : 3 ≤ (L a (r,1)).val := by
    by_contra hn
    obtain ⟨x, hx, hv⟩ := col1Contains a ⟨_, Nat.lt_of_not_ge hn⟩
    have same := (h.2.1 a).injective (Prod.ext hx.symm
      ((Fin.ext hv).symm.trans (hb x a).symm))
    have he : r = (s3Block56 x).1 := congrArg Prod.fst same
    rw [he] at hr
    rcases col1Rows x hx with h₁ | h₃ | h₄
    · exact hr.1 h₁
    · exact hr.2.1 h₃
    · exact hr.2.2 h₄
  exact ⟨axisFar 0, axisFar 1, axisFar 2⟩

private theorem singleFar (f : Label → Point) (L : Levels) (i j : Label) (hne : j ≠ i)
    (degree : (∑ k : Label, farBit L (f k)) = 1) (hi : IsFar L (f i)) :
    IsArm L (f j) := by
  apply (farBitZero L _).mp
  have hi' := (farBitOne L _).mpr hi
  have hPair : farBit L (f i) + farBit L (f j) ≤ ∑ k : Label, farBit L (f k) := by
    rw [← Finset.sum_pair (f := fun k => farBit L (f k)) hne.symm]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

private theorem extraColArm (L : Levels) (h : IsArray L) (hb : HasBlock L)
    (c r : Label) (hc : 7 ≤ c.val) (hr : r ≠ 2) : IsArm L (r,c) := by
  have hcEq : c = 7 ∨ c = 8 ∨ c = 9 := by
    have bound := c.isLt
    have valEq : c.val = 7 ∨ c.val = 8 ∨ c.val = 9 := by omega
    rcases valEq with hv | hv | hv
    · exact Or.inl (Fin.ext hv)
    · exact Or.inr (Or.inl (Fin.ext hv))
    · exact Or.inr (Or.inr (Fin.ext hv))
  have hsum : (∑ r' : Label, anchorBit (r',c)) = 0 := by
    rcases hcEq with rfl | rfl | rfl <;> decide
  have degree := colBits L h hb c
  rw [hsum] at degree
  have hf := row2Far L h hb c ⟨by intro he; rw [he] at hc; contradiction,
    by intro he; rw [he] at hc; contradiction, by intro he; rw [he] at hc; contradiction⟩
  exact singleFar (fun r' => (r',c)) L 2 r hr degree hf

private theorem extraRowArm (L : Levels) (h : IsArray L) (hb : HasBlock L)
    (r c : Label) (hr : 6 ≤ r.val) (hc : c ≠ 1) : IsArm L (r,c) := by
  have hrEq : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
    have bound := r.isLt
    have valEq : r.val = 6 ∨ r.val = 7 ∨ r.val = 8 ∨ r.val = 9 := by omega
    rcases valEq with hv | hv | hv | hv
    · exact Or.inl (Fin.ext hv)
    · exact Or.inr (Or.inl (Fin.ext hv))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext hv)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext hv)))
  have hsum : (∑ c' : Label, anchorBit (r,c')) = 0 := by
    rcases hrEq with rfl | rfl | rfl | rfl <;> decide
  have degree := rowBits L h hb r
  rw [hsum] at degree
  have hf := col1Far L h hb r ⟨by intro he; rw [he] at hr; contradiction,
    by intro he; rw [he] at hr; contradiction, by intro he; rw [he] at hr; contradiction⟩
  exact singleFar (fun c' => (r,c')) L 1 c hc degree hf

private theorem row0Fars (L : Levels) (h : IsArray L) (hb : HasBlock L) :
    IsFar L (0,1) ∧ IsFar L (0,2) ∧ IsFar L (0,3) ∧ IsFar L (0,5) ∧ IsFar L (0,6) := by
  have degree := rowBits L h hb 0
  rw [show (∑ c : Label, anchorBit (0,c)) = 2 by decide] at degree
  have z₀ : farBit L (0,0) = 0 := anchorNotFar L hb 0
  have z₄ : farBit L (0,4) = 0 := anchorNotFar L hb 4
  have a07 := (farBitZero L _).mpr (extraColArm L h hb 7 0 (by decide) (by decide))
  have a08 := (farBitZero L _).mpr (extraColArm L h hb 8 0 (by decide) (by decide))
  have a09 := (farBitZero L _).mpr (extraColArm L h hb 9 0 (by decide) (by decide))
  have b1 := farBitBound L (0,1)
  have b2 := farBitBound L (0,2)
  have b3 := farBitBound L (0,3)
  have b5 := farBitBound L (0,5)
  have b6 := farBitBound L (0,6)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at degree
  change farBit L (0,0) + (farBit L (0,1) + (farBit L (0,2) + (farBit L (0,3) + (farBit L (0,4) + (farBit L (0,5) + (farBit L (0,6) + (farBit L (0,7) + (farBit L (0,8) + (farBit L (0,9) + (0)))))))))) = 5 at degree
  exact ⟨(farBitOne L _).mp (by omega), (farBitOne L _).mp (by omega),
    (farBitOne L _).mp (by omega), (farBitOne L _).mp (by omega), (farBitOne L _).mp (by omega)⟩

private theorem countFacts (L : Levels) (h : IsArray L) (hb : HasBlock L) :
    (farBit L (1,6) + farBit L (3,6) + farBit L (4,6) = 1) ∧
    (farBit L (1,3) + farBit L (3,3) + farBit L (4,3) + farBit L (5,3) = 2) ∧
    (farBit L (1,0) + farBit L (1,2) + farBit L (1,3) + farBit L (1,4) +
      farBit L (1,5) + farBit L (1,6) = 3) := by
  have hrow0 := row0Fars L h hb
  have d₆ := colBits L h hb 6
  have d₃ := colBits L h hb 3
  have d₁ := rowBits L h hb 1
  rw [show (∑ r : Label, anchorBit (r,6)) = 1 by decide] at d₆
  rw [show (∑ r : Label, anchorBit (r,3)) = 1 by decide] at d₃
  rw [show (∑ c : Label, anchorBit (1,c)) = 1 by decide] at d₁
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at d₆ d₃ d₁
  change farBit L (0,6) + (farBit L (1,6) + (farBit L (2,6) + (farBit L (3,6) + (farBit L (4,6) + (farBit L (5,6) + (farBit L (6,6) + (farBit L (7,6) + (farBit L (8,6) + (farBit L (9,6) + (0)))))))))) = 3 at d₆
  change farBit L (0,3) + (farBit L (1,3) + (farBit L (2,3) + (farBit L (3,3) + (farBit L (4,3) + (farBit L (5,3) + (farBit L (6,3) + (farBit L (7,3) + (farBit L (8,3) + (farBit L (9,3) + (0)))))))))) = 3 at d₃
  change farBit L (1,0) + (farBit L (1,1) + (farBit L (1,2) + (farBit L (1,3) + (farBit L (1,4) + (farBit L (1,5) + (farBit L (1,6) + (farBit L (1,7) + (farBit L (1,8) + (farBit L (1,9) + (0)))))))))) = 3 at d₁
  have f₀₆ := (farBitOne L _).mpr hrow0.2.2.2.2
  have f₀₃ := (farBitOne L _).mpr hrow0.2.2.1
  have f₂₆ := (farBitOne L _).mpr (row2Far L h hb 6 (by decide))
  have a₅₆ : farBit L (5,6) = 0 := anchorNotFar L hb 8
  have a₂₃ : farBit L (2,3) = 0 := anchorNotFar L hb 3
  have a₁₁ : farBit L (1,1) = 0 := anchorNotFar L hb 1
  have a66 := (farBitZero L _).mpr (extraRowArm L h hb 6 6 (by decide) (by decide))
  have a76 := (farBitZero L _).mpr (extraRowArm L h hb 7 6 (by decide) (by decide))
  have a86 := (farBitZero L _).mpr (extraRowArm L h hb 8 6 (by decide) (by decide))
  have a96 := (farBitZero L _).mpr (extraRowArm L h hb 9 6 (by decide) (by decide))
  have a63 := (farBitZero L _).mpr (extraRowArm L h hb 6 3 (by decide) (by decide))
  have a73 := (farBitZero L _).mpr (extraRowArm L h hb 7 3 (by decide) (by decide))
  have a83 := (farBitZero L _).mpr (extraRowArm L h hb 8 3 (by decide) (by decide))
  have a93 := (farBitZero L _).mpr (extraRowArm L h hb 9 3 (by decide) (by decide))
  have a17 := (farBitZero L _).mpr (extraColArm L h hb 7 1 (by decide) (by decide))
  have a18 := (farBitZero L _).mpr (extraColArm L h hb 8 1 (by decide) (by decide))
  have a19 := (farBitZero L _).mpr (extraColArm L h hb 9 1 (by decide) (by decide))
  exact ⟨by omega, by omega, by omega⟩


private def tailMap {k : ℕ} (f : Fin k → Label) (i : Label) : Label :=
  if hi : 10 - k ≤ i.val then f ⟨i.val - (10 - k), by omega⟩ else i

private theorem tailMap_injective {k : ℕ} (f : Fin k → Label) (hf : Function.Injective f)
    (hhigh : ∀ i, 10 - k ≤ (f i).val) : Function.Injective (tailMap f) := by
  intro a b eq
  by_cases ha : 10 - k ≤ a.val <;> by_cases hb : 10 - k ≤ b.val
  · simp only [tailMap, dite_eq_left ha, dite_eq_left hb] at eq
    have h := congrArg Fin.val (hf eq)
    apply Fin.ext
    change a.val - (10 - k) = b.val - (10 - k) at h
    omega
  · simp only [tailMap, dite_eq_left ha, dite_eq_right hb] at eq
    have h := hhigh ⟨a.val - (10 - k), by omega⟩
    rw [eq] at h
    exact (hb h).elim
  · simp only [tailMap, dite_eq_right ha, dite_eq_left hb] at eq
    have h := hhigh ⟨b.val - (10 - k), by omega⟩
    rw [← eq] at h
    exact (ha h).elim
  · simpa only [tailMap, dite_eq_right ha, dite_eq_right hb] using eq

private noncomputable def tailPerm {k : ℕ} (f : Fin k → Label) (hf : Function.Injective f)
    (hhigh : ∀ i, 10 - k ≤ (f i).val) : Equiv.Perm Label :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (tailMap_injective f hf hhigh))

private theorem tailPerm_low {k : ℕ} (f : Fin k → Label) (hf : Function.Injective f)
    (hhigh : ∀ i, 10 - k ≤ (f i).val) (i : Label) (hi : i.val < 10 - k) :
    tailPerm f hf hhigh i = i := by
  change tailMap f i = i
  simp only [tailMap, dite_eq_right (by omega : ¬ 10 - k ≤ i.val)]

private theorem tailPerm_at {k : ℕ} (hk : k ≤ 10) (f : Fin k → Label) (hf : Function.Injective f)
    (hhigh : ∀ i, 10 - k ≤ (f i).val) (i : Fin k) :
    tailPerm f hf hhigh ⟨10 - k + i.val, by omega⟩ = f i := by
  change tailMap f ⟨10 - k + i.val, by omega⟩ = f i
  rw [tailMap, dite_eq_left (by omega : 10 - k ≤ 10 - k + i.val)]
  apply congrArg f
  apply Fin.ext
  change 10 - k + i.val - (10 - k) = i.val
  omega

private theorem orderTail (u : Fin 4 → Label) (hi : Function.Injective u) :
    ∃ q : Equiv.Perm (Fin 4), StrictMono (u ∘ q) := by
  let S := Finset.univ.image u
  have hS : S.card = 4 := by
    simp [S, Finset.card_image_of_injective _ hi]
  let f (i : Fin 4) : S := ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => hi (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp y.property
    exact ⟨i, Subtype.ext he⟩
  let e := Equiv.ofBijective f hf
  let q : Equiv.Perm (Fin 4) := (S.orderIsoOfFin hS).toEquiv.trans e.symm
  have hq (i : Fin 4) : u (q i) = S.orderEmbOfFin hS i :=
    congrArg Subtype.val (e.apply_symm_apply (S.orderIsoOfFin hS i))
  refine ⟨q, ?_⟩
  intro i j hij
  simpa only [Function.comp_apply, hq] using (S.orderEmbOfFin hS).strictMono hij

private def diagCol : Axis → Label → Label :=
  ![![2,3,5,1,0,4,6,7,8,9], ![3,5,2,1,0,4,6,7,8,9], ![5,3,2,1,0,4,6,7,8,9]]

private theorem diagColInj : ∀ (a : Axis) (i j : Label),
    diagCol a i = diagCol a j → i = j := by decide

private theorem diagColLow : ∀ (a : Axis) (i : Label), i.val < 3 →
    ∃ x : Fin 9, s3Block56 x = (2, diagCol a i) ∧ z3Val x a = i := by decide

private theorem diagColHigh : ∀ (a : Axis) (i : Label), 3 ≤ i.val →
    diagCol a i = diagCol 0 i := by decide

private theorem smallDiagPair : ∀ (a e : Axis), a ≠ e → ∀ (i : Label), i.val < 3 →
    ∃ x : Fin 9, z3Val x a = i ∧ z3Val x e = i := by decide

private theorem normBlockSmall : ∀ (x : Fin 9) (a : Axis),
    (z3Val x a).val < 3 := by decide

private theorem normBlockActive : ∀ x : Fin 9,
    (s3Block56 x).1.val < 6 ∧ (s3Block56 x).2.val < 7 := by decide

private theorem orbitNormalize (L : Levels) (hL : IsArray L) (hB : HasBlock L)
    (hpin : ∃ c₀ c₁ c₂ : Label, 7 ≤ c₀.val ∧ 7 ≤ c₁.val ∧ 7 ≤ c₂.val ∧
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      L 0 (0, c₀) = 2 ∧ L 1 (0, c₁) = 2 ∧ L 2 (0, c₂) = 1) :
    ∃ M : Levels, Norm56Base M ∧
      ∀ p : Point, p.1.val < 6 → p.2.val < 7 → (IsFar M p ↔ IsFar L p) := by
  classical
  obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, h₀₁, h₀₂, h₁₂, h₀, h₁, h₂⟩ := hpin
  let cols : Fin 3 → Label := ![c₀, c₁, c₂]
  have hcols : Function.Injective cols := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact (h₀₁ h).elim
      | exact (h₀₁ h.symm).elim
      | exact (h₀₂ h).elim
      | exact (h₀₂ h.symm).elim
      | exact (h₁₂ h).elim
      | exact (h₁₂ h.symm).elim
  have hcolsHigh (i : Fin 3) : 7 ≤ (cols i).val := by
    fin_cases i
    · exact hc₀
    · exact hc₁
    · exact hc₂
  let c := tailPerm cols hcols hcolsHigh
  have cLow (i : Label) (hi : i.val < 7) : c i = i := tailPerm_low _ _ _ i hi
  have c₀eq : c 7 = c₀ := tailPerm_at (by decide) _ _ _ 0
  have c₁eq : c 8 = c₁ := tailPerm_at (by decide) _ _ _ 1
  have c₂eq : c 9 = c₂ := tailPerm_at (by decide) _ _ _ 2
  let f (a : Axis) (i : Label) := L a (2, c (diagCol a i))
  have fInj (a : Axis) : Function.Injective (f a) := by
    intro i j hij
    apply diagColInj a i j
    apply c.injective
    have he : ((2, c (diagCol a i)) : Point) = (2, c (diagCol a j)) :=
      (hL.1 a).injective (Prod.ext rfl hij)
    exact congrArg Prod.snd he
  let e (a : Axis) : Equiv.Perm Label :=
    Equiv.ofBijective (f a) (Finite.injective_iff_bijective.mp (fInj a))
  let s (a : Axis) : Equiv.Perm Label := (e a).symm
  have eLow (a : Axis) (v : Label) (hv : v.val < 3) : e a v = v := by
    obtain ⟨x, hx, hval⟩ := diagColLow a v hv
    have hcol : (s3Block56 x).2 = diagCol a v := congrArg Prod.snd hx
    have hl : (diagCol a v).val < 7 := hcol ▸ (normBlockActive x).2
    change L a (2, c (diagCol a v)) = v
    rw [cLow _ hl, ← hx, hB x a, hval]
  have sLow (a : Axis) (v : Label) (hv : v.val < 3) : s a v = v := by
    apply (e a).injective
    exact ((e a).apply_symm_apply v).trans (eLow a v hv).symm
  have sHigh (a : Axis) (v : Label) : 3 ≤ (s a v).val ↔ 3 ≤ v.val := by
    by_cases hv : v.val < 3
    · rw [sLow a v hv]
    · have h : ¬ (s a v).val < 3 := by
        intro hh
        apply hv
        have he : v = s a v := ((e a).apply_symm_apply v).symm.trans (eLow a _ hh)
        exact he.symm ▸ hh
      omega
  let u (i : Fin 4) : Label := s 0 (L 0 (⟨6 + i.val, by omega⟩, 1))
  have hu : Function.Injective u := by
    intro i j he
    have hl := (s 0).injective he
    have hp : ((⟨6 + i.val, by omega⟩, 1) : Point) = (⟨6 + j.val, by omega⟩, 1) :=
      (hL.2.1 0).injective (Prod.ext rfl hl)
    have hh := congrArg (fun p : Point => p.1.val) hp
    change 6 + i.val = 6 + j.val at hh
    exact Fin.ext (by omega)
  obtain ⟨q, hq⟩ := orderTail u hu
  let rows (i : Fin 4) : Label := ⟨6 + (q i).val, by omega⟩
  have hrows : Function.Injective rows := by
    intro i j he
    apply q.injective
    apply Fin.ext
    have hh := congrArg Fin.val he
    change 6 + (q i).val = 6 + (q j).val at hh
    omega
  have hrowsHigh (i : Fin 4) : 6 ≤ (rows i).val := by
    change 6 ≤ 6 + (q i).val
    omega
  let r := tailPerm rows hrows hrowsHigh
  have rLow (i : Label) (hi : i.val < 6) : r i = i := tailPerm_low _ _ _ i hi
  have ri (i : Fin 4) : r ⟨6 + i.val, by omega⟩ = rows i :=
    tailPerm_at (by decide) _ _ _ i
  let M := reindexLevels L r c (Equiv.refl Axis) s
  have Mval (a : Axis) (b d : Label) : M a (b, d) = s a (L a (r b, c d)) := rfl
  have hM : IsArray M := reindexArray hL r c (Equiv.refl Axis) s
  have hMB : HasBlock M := by
    intro x a
    obtain ⟨hr, hc⟩ := normBlockActive x
    change s a (L a (r (s3Block56 x).1, c (s3Block56 x).2)) = z3Val x a
    rw [rLow _ hr, cLow _ hc]
    change s a (L a (s3Block56 x)) = z3Val x a
    rw [hB x a]
    exact sLow a _ (normBlockSmall x a)
  have hd (a : Axis) (v : Label) (hv : 3 ≤ v.val) : M a (2, diagCol 0 v) = v := by
    rw [← diagColHigh a v hv, Mval, rLow 2 (by decide)]
    exact (e a).symm_apply_apply v
  have hD : Row2Diag M := fun a =>
    ⟨hd a 3 (by decide), hd a 4 (by decide), hd a 5 (by decide),
      hd a 6 (by decide), hd a 7 (by decide), hd a 8 (by decide), hd a 9 (by decide)⟩
  have r0 : r 0 = 0 := rLow 0 (by decide)
  have pin₀ : M 0 (0, 7) = 2 := by
    rw [Mval, r0, c₀eq, h₀]
    exact sLow 0 2 (by decide)
  have pin₁ : M 1 (0, 8) = 2 := by
    rw [Mval, r0, c₁eq, h₁]
    exact sLow 1 2 (by decide)
  have pin₂ : M 2 (0, 9) = 1 := by
    rw [Mval, r0, c₂eq, h₂]
    exact sLow 2 1 (by decide)
  have hsort (i : Fin 4) : M 0 (⟨6 + i.val, by omega⟩, 1) = (u ∘ q) i := by
    simp only [Mval, ri, cLow 1 (by decide), Function.comp_apply, u, rows]
  have hsorted₀ : (M 0 (6, 1)).val < (M 0 (7, 1)).val := by
    change M 0 (6, 1) < M 0 (7, 1)
    calc
      M 0 (6, 1) = (u ∘ q) 0 := hsort 0
      _ < (u ∘ q) 1 := hq (by decide)
      _ = M 0 (7, 1) := (hsort 1).symm
  have hsorted₁ : (M 0 (7, 1)).val < (M 0 (8, 1)).val := by
    change M 0 (7, 1) < M 0 (8, 1)
    calc
      M 0 (7, 1) = (u ∘ q) 1 := hsort 1
      _ < (u ∘ q) 2 := hq (by decide)
      _ = M 0 (8, 1) := (hsort 2).symm
  have hsorted₂ : (M 0 (8, 1)).val < (M 0 (9, 1)).val := by
    change M 0 (8, 1) < M 0 (9, 1)
    calc
      M 0 (8, 1) = (u ∘ q) 2 := hsort 2
      _ < (u ∘ q) 3 := hq (by decide)
      _ = M 0 (9, 1) := (hsort 3).symm
  have hdistinct (p : Point) (hr : p.1 ≠ 2) (hb : ∀ x, p ≠ s3Block56 x)
      (a e : Axis) (hae : a ≠ e) : M a p ≠ M e p := by
    intro he
    by_cases hv : (M a p).val < 3
    · obtain ⟨x, hx, hy⟩ := smallDiagPair a e hae (M a p) hv
      apply hb x
      apply (hM.2.2 a e hae).injective
      exact Prod.ext ((hMB x a).trans hx).symm (he.symm.trans ((hMB x e).trans hy).symm)
    · have hh : 3 ≤ (M a p).val := by omega
      have hp : p = (2, diagCol 0 (M a p)) := by
        apply (hM.2.2 a e hae).injective
        exact Prod.ext (hd a (M a p) hh).symm (he.symm.trans (hd e (M a p) hh).symm)
      exact hr (congrArg Prod.fst hp)
  refine ⟨M, ⟨hM, hMB, hD, pin₀, pin₁, pin₂, hsorted₀, hsorted₁, hsorted₂, ?_⟩, ?_⟩
  · intro p hr hb
    exact ⟨hdistinct p hr hb 0 1 (by decide), hdistinct p hr hb 0 2 (by decide),
      hdistinct p hr hb 1 2 (by decide)⟩
  · rintro ⟨b, d⟩ hb hd'
    simp only [IsFar, Mval, rLow b hb, cLow d hd', sHigh]


private theorem rowPins (L : Levels) (hA : IsArray L) (hB : HasBlock L)
    (hFar : IsFar L (0,1) ∧ IsFar L (0,2) ∧ IsFar L (0,3) ∧ IsFar L (0,5) ∧ IsFar L (0,6)) :
    ∃ c₀ c₁ c₂ : Label, 7 ≤ c₀.val ∧ 7 ≤ c₁.val ∧ 7 ≤ c₂.val ∧
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      L 0 (0,c₀) = 2 ∧ L 1 (0,c₁) = 2 ∧ L 2 (0,c₂) = 1 := by
  let v : Axis → Label := ![2,2,1]
  have pick (a : Axis) : ∃ c : Label, 7 ≤ c.val ∧ L a (0,c) = v a := by
    obtain ⟨⟨r,c⟩, hp⟩ := (hA.1 a).surjective (0,v a)
    have hr : r = 0 := congrArg Prod.fst hp
    subst r
    have hv : L a (0,c) = v a := congrArg Prod.snd hp
    have hs : ∀ a : Axis, (v a).val < 3 ∧ v a ≠ z3Val 0 a ∧ v a ≠ z3Val 4 a := by decide
    refine ⟨c, ?_, hv⟩
    by_contra hn
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact (hs a).2.1 (hv.symm.trans (hB 0 a))
    have hc4 : c ≠ 4 := by
      rintro rfl
      exact (hs a).2.2 (hv.symm.trans (hB 4 a))
    have cells : ∀ i : Label, i.val < 7 → i ≠ 0 → i ≠ 4 →
        i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 := by decide
    have hf : IsFar L (0,c) := by
      rcases cells c (by omega) hc0 hc4 with rfl | rfl | rfl | rfl | rfl
      · exact hFar.1
      · exact hFar.2.1
      · exact hFar.2.2.1
      · exact hFar.2.2.2.1
      · exact hFar.2.2.2.2
    obtain ⟨h0, h1, h2⟩ := hf
    have hLarge : ∀ b : Axis, 3 ≤ (L b (0,c)).val := by
      intro b
      fin_cases b
      · exact h0
      · exact h1
      · exact h2
    exact (Nat.not_lt.mpr (hLarge a)) (hv.symm ▸ (hs a).1)
  obtain ⟨c₀, hc₀, hv₀⟩ := pick 0
  obtain ⟨c₁, hc₁, hv₁⟩ := pick 1
  obtain ⟨c₂, hc₂, hv₂⟩ := pick 2
  have sep (a b : Axis) (h : a ≠ b) {c d : Label}
      (hc : 7 ≤ c.val) (ha : L a (0,c) = v a) (hb : L b (0,d) = v b) : c ≠ d := by
    rintro rfl
    have ht : ∀ i j : Axis, i ≠ j → ∃ x : Fin 9,
        z3Val x i = v i ∧ z3Val x j = v j := by decide
    obtain ⟨x,hx,hy⟩ := ht a b h
    have hp : (0,c) = s3Block56 x := (hA.2.2 a b h).injective
      (Prod.ext (ha.trans (hx.symm.trans (hB x a).symm))
        (hb.trans (hy.symm.trans (hB x b).symm)))
    have hs : ∀ x : Fin 9, (s3Block56 x).2.val < 7 := by decide
    have he := congrArg (fun p : Point => p.2.val) hp
    change c.val = (s3Block56 x).2.val at he
    exact (Nat.not_lt.mpr hc) (he.symm ▸ hs x)
  exact ⟨c₀,c₁,c₂,hc₀,hc₁,hc₂,sep 0 1 (by decide) hc₀ hv₀ hv₁,
    sep 0 2 (by decide) hc₀ hv₀ hv₂,sep 1 2 (by decide) hc₁ hv₁ hv₂,hv₀,hv₁,hv₂⟩

private def SixReady (L : Levels) : Prop :=
  IsFar L (1,6) ∧ ¬ IsFar L (3,6) ∧ ¬ IsFar L (4,6)

private def InOrbit (L : Levels) : Prop := Orb1 L ∨ Orb2 L ∨ Orb3 L ∨ Orb4 L

private theorem moveSix (L : Levels) (hA : IsArray L) (hB : HasBlock L)
    (hSix : farBit L (1,6) + farBit L (3,6) + farBit L (4,6) = 1) :
    ∃ M, IsArray M ∧ HasBlock M ∧ SixReady M := by
  have hCases : SixReady L ∨ (IsFar L (3,6) ∧ ¬ IsFar L (4,6) ∧ ¬ IsFar L (1,6)) ∨
      (IsFar L (4,6) ∧ ¬ IsFar L (1,6) ∧ ¬ IsFar L (3,6)) := by
    by_cases h₁ : IsFar L (1,6) <;> by_cases h₃ : IsFar L (3,6) <;>
      by_cases h₄ : IsFar L (4,6) <;> simp_all [SixReady, farBit]
  rcases hCases with h | h | h
  · exact ⟨L,hA,hB,h⟩
  · obtain ⟨hA',hB'⟩ := stabArray 0 L hA hB
    refine ⟨stab 0 L,hA',hB',?_⟩
    exact ⟨(stabFar 0 L 1 6).mpr h.1, (stabFar 0 L 3 6).not.mpr h.2.1,
      (stabFar 0 L 4 6).not.mpr h.2.2⟩
  · obtain ⟨hA',hB'⟩ := stabArray 1 L hA hB
    refine ⟨stab 1 L,hA',hB',?_⟩
    exact ⟨(stabFar 1 L 1 6).mpr h.1, (stabFar 1 L 3 6).not.mpr h.2.1,
      (stabFar 1 L 4 6).not.mpr h.2.2⟩

private theorem columnPairs (L : Levels)
    (hcol : farBit L (1,3) + farBit L (3,3) + farBit L (4,3) + farBit L (5,3) = 2) :
    (IsFar L (1,3) ∧ IsFar L (3,3) ∧ ¬ IsFar L (4,3) ∧ ¬ IsFar L (5,3)) ∨
    (IsFar L (1,3) ∧ IsFar L (4,3) ∧ ¬ IsFar L (3,3) ∧ ¬ IsFar L (5,3)) ∨
    (IsFar L (1,3) ∧ IsFar L (5,3) ∧ ¬ IsFar L (3,3) ∧ ¬ IsFar L (4,3)) ∨
    (IsFar L (3,3) ∧ IsFar L (4,3) ∧ ¬ IsFar L (1,3) ∧ ¬ IsFar L (5,3)) ∨
    (IsFar L (3,3) ∧ IsFar L (5,3) ∧ ¬ IsFar L (1,3) ∧ ¬ IsFar L (4,3)) ∨
    (IsFar L (4,3) ∧ IsFar L (5,3) ∧ ¬ IsFar L (1,3) ∧ ¬ IsFar L (3,3)) := by
  by_cases h₁ : IsFar L (1,3) <;> by_cases h₃ : IsFar L (3,3) <;>
    by_cases h₄ : IsFar L (4,3) <;> by_cases h₅ : IsFar L (5,3) <;> simp_all [farBit]

private theorem rowOrientTwo (L : Levels)
    (h : farBit L (1,0) + farBit L (1,2) + farBit L (1,4) + farBit L (1,5) = 1) :
    (¬ IsFar L (1,4) ∧ ¬ IsFar L (1,5)) ∨ (¬ IsFar L (1,0) ∧ ¬ IsFar L (1,2)) := by
  by_cases h₀ : IsFar L (1,0) <;> by_cases h₂ : IsFar L (1,2) <;>
    by_cases h₄ : IsFar L (1,4) <;> by_cases h₅ : IsFar L (1,5) <;> simp_all [farBit]

private theorem rowOrientThree (L : Levels)
    (h : farBit L (1,0) + farBit L (1,2) + farBit L (1,4) + farBit L (1,5) = 2) :
    IsFar L (1,0) ∨ IsFar L (1,4) ∨ (IsFar L (1,2) ∧ IsFar L (1,5)) := by
  by_cases h₀ : IsFar L (1,0) <;> by_cases h₂ : IsFar L (1,2) <;>
    by_cases h₄ : IsFar L (1,4) <;> by_cases h₅ : IsFar L (1,5) <;> simp_all [farBit]

private theorem orientColumn (L : Levels) (hA : IsArray L) (hB : HasBlock L) (hSix : SixReady L)
    (hcol : farBit L (1,3) + farBit L (3,3) + farBit L (4,3) + farBit L (5,3) = 2)
    (hrow : farBit L (1,0) + farBit L (1,2) + farBit L (1,3) +
      farBit L (1,4) + farBit L (1,5) + farBit L (1,6) = 3) :
    ∃ M, IsArray M ∧ HasBlock M ∧ SixReady M ∧ InOrbit M := by
  let N := stab 2 L
  have hFlip := stabFar 2 L
  obtain ⟨hAN,hBN⟩ := stabArray 2 L hA hB
  have hSixN : SixReady N :=
    ⟨(hFlip 1 6).mpr hSix.1,(hFlip 3 6).not.mpr hSix.2.2,(hFlip 4 6).not.mpr hSix.2.1⟩
  have forward (h : InOrbit L) : ∃ M, IsArray M ∧ HasBlock M ∧ SixReady M ∧ InOrbit M :=
    ⟨L,hA,hB,hSix,h⟩
  have flipped (h : InOrbit N) : ∃ M, IsArray M ∧ HasBlock M ∧ SixReady M ∧ InOrbit M :=
    ⟨N,hAN,hBN,hSixN,h⟩
  rcases columnPairs L hcol with h | h | h | h | h | h
  · exact forward (Or.inl ⟨h.1,h.2.1,(armIff L _).mpr h.2.2.1,(armIff L _).mpr h.2.2.2⟩)
  · exact flipped (Or.inl ⟨(hFlip 1 3).mpr h.1,(hFlip 3 3).mpr h.2.1,
      (armIff N _).mpr ((hFlip 4 3).not.mpr h.2.2.1),
      (armIff N _).mpr ((hFlip 5 3).not.mpr h.2.2.2)⟩)
  · have hSum : farBit L (1,0) + farBit L (1,2) + farBit L (1,4) + farBit L (1,5) = 1 := by
      simp only [farBit, h.1, hSix.1, ite_true] at hrow ⊢
      omega
    rcases rowOrientTwo L hSum with ⟨h₄,h₅⟩ | ⟨h₀,h₂⟩
    · exact forward (Or.inr (Or.inl ⟨h.1,h.2.1,(armIff L _).mpr h.2.2.1,
        (armIff L _).mpr h.2.2.2,(armIff L _).mpr h₄,(armIff L _).mpr h₅⟩))
    · exact flipped (Or.inr (Or.inl ⟨(hFlip 1 3).mpr h.1,(hFlip 5 3).mpr h.2.1,
        (armIff N _).mpr ((hFlip 3 3).not.mpr h.2.2.2),
        (armIff N _).mpr ((hFlip 4 3).not.mpr h.2.2.1),
        (armIff N _).mpr ((hFlip 1 4).not.mpr h₀),
        (armIff N _).mpr ((hFlip 1 5).not.mpr h₂)⟩))
  · have hSum : farBit L (1,0) + farBit L (1,2) + farBit L (1,4) + farBit L (1,5) = 2 := by
      simp only [farBit, h.2.2.1, hSix.1, ite_false, ite_true] at hrow ⊢
      omega
    have pass (hr : IsFar L (1,0) ∨ (IsFar L (1,2) ∧ IsFar L (1,5))) : InOrbit L :=
      Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,(armIff L _).mpr h.2.2.1,
        (armIff L _).mpr h.2.2.2,hr⟩))
    rcases rowOrientThree L hSum with h₀ | h₄ | h₂₅
    · exact forward (pass (Or.inl h₀))
    · exact flipped (Or.inr (Or.inr (Or.inl ⟨(hFlip 3 3).mpr h.2.1,(hFlip 4 3).mpr h.1,
        (armIff N _).mpr ((hFlip 1 3).not.mpr h.2.2.1),
        (armIff N _).mpr ((hFlip 5 3).not.mpr h.2.2.2),Or.inl ((hFlip 1 0).mpr h₄)⟩)))
    · exact forward (pass (Or.inr h₂₅))
  · exact forward (Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1,(armIff L _).mpr h.2.2.1,
      (armIff L _).mpr h.2.2.2⟩)))
  · exact flipped (Or.inr (Or.inr (Or.inr ⟨(hFlip 3 3).mpr h.1,(hFlip 5 3).mpr h.2.1,
      (armIff N _).mpr ((hFlip 1 3).not.mpr h.2.2.1),
      (armIff N _).mpr ((hFlip 4 3).not.mpr h.2.2.2)⟩)))

private theorem fourOrbit (L : Levels) (hA : IsArray L) (hB : HasBlock L) :
    ∃ M, Norm56 M ∧ InOrbit M := by
  obtain ⟨hSix, _, _⟩ := countFacts L hA hB
  obtain ⟨M,hAM,hBM,hSixM⟩ := moveSix L hA hB hSix
  obtain ⟨_,hCol,hRow⟩ := countFacts M hAM hBM
  obtain ⟨N,hAN,hBN,hSixN,hOrbit⟩ := orientColumn M hAM hBM hSixM hCol hRow
  obtain ⟨P,hP,hTransfer⟩ := orbitNormalize N hAN hBN (rowPins N hAN hBN (row0Fars N hAN hBN))
  have far (r c : Label) (hr : r.val < 6) (hc : c.val < 7) : IsFar P (r,c) ↔ IsFar N (r,c) :=
    hTransfer (r,c) hr hc
  have arm (r c : Label) (hr : r.val < 6) (hc : c.val < 7) : IsArm P (r,c) ↔ IsArm N (r,c) :=
    (armIff P _).trans ((far r c hr hc).not.trans (armIff N _).symm)
  refine ⟨P, ⟨hP,(far 1 6 (by decide) (by decide)).mpr hSixN.1,
    (armIff P _).mpr ((far 3 6 (by decide) (by decide)).not.mpr hSixN.2.1),
    (armIff P _).mpr ((far 4 6 (by decide) (by decide)).not.mpr hSixN.2.2)⟩,?_⟩
  unfold InOrbit Orb1 Orb2 Orb3 Orb4 at hOrbit ⊢
  simpa only [far 1 0 (by decide) (by decide), far 1 2 (by decide) (by decide),
    far 1 3 (by decide) (by decide), far 1 5 (by decide) (by decide),
    far 3 3 (by decide) (by decide), far 4 3 (by decide) (by decide),
    far 5 3 (by decide) (by decide), arm 1 3 (by decide) (by decide),
    arm 1 4 (by decide) (by decide), arm 1 5 (by decide) (by decide),
    arm 3 3 (by decide) (by decide), arm 4 3 (by decide) (by decide),
    arm 5 3 (by decide) (by decide)] using hOrbit

end MolsFourOrbitProof

open MolsFourOrbitProof in
theorem Conjectures.MolsTen.S3TriplePairFourOrbitReduction : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let z3Val : Fin 9 → Axis → Label := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let s3Block56 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]
  let IsFar : Levels → Point → Prop := fun L p =>
    3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val
  let IsArm : Levels → Point → Prop := fun L p =>
    (L 0 p).val < 3 ∨ (L 1 p).val < 3 ∨ (L 2 p).val < 3
  let Row2Diag : Levels → Prop := fun L =>
    ∀ a : Axis,
      L a (2, 1) = 3 ∧ L a (2, 0) = 4 ∧ L a (2, 4) = 5 ∧ L a (2, 6) = 6 ∧
      L a (2, 7) = 7 ∧ L a (2, 8) = 8 ∧ L a (2, 9) = 9
  let Norm56Base : Levels → Prop := fun L =>
    IsArray L ∧
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a) ∧
    Row2Diag L ∧
    L 0 (0, 7) = 2 ∧ L 1 (0, 8) = 2 ∧ L 2 (0, 9) = 1 ∧
    (L 0 (6, 1)).val < (L 0 (7, 1)).val ∧
    (L 0 (7, 1)).val < (L 0 (8, 1)).val ∧
    (L 0 (8, 1)).val < (L 0 (9, 1)).val ∧
    (∀ p : Point, p.1 ≠ 2 → (∀ x : Fin 9, p ≠ s3Block56 x) →
      L 0 p ≠ L 1 p ∧ L 0 p ≠ L 2 p ∧ L 1 p ≠ L 2 p)
  let Norm56 : Levels → Prop := fun L =>
    Norm56Base L ∧ IsFar L (1, 6) ∧ IsArm L (3, 6) ∧ IsArm L (4, 6)
  let Orb1 : Levels → Prop := fun L => IsFar L (1, 3) ∧ IsFar L (3, 3) ∧ IsArm L (4, 3) ∧ IsArm L (5, 3)
  let Orb2 : Levels → Prop := fun L => IsFar L (1, 3) ∧ IsFar L (5, 3) ∧ IsArm L (3, 3) ∧ IsArm L (4, 3) ∧ IsArm L (1, 4) ∧ IsArm L (1, 5)
  let Orb3 : Levels → Prop := fun L => IsFar L (3, 3) ∧ IsFar L (4, 3) ∧ IsArm L (1, 3) ∧ IsArm L (5, 3) ∧ (IsFar L (1, 0) ∨ (IsFar L (1, 2) ∧ IsFar L (1, 5)))
  let Orb4 : Levels → Prop := fun L => IsFar L (3, 3) ∧ IsFar L (5, 3) ∧ IsArm L (1, 3) ∧ IsArm L (4, 3)
  exact (∀ L : Levels, IsArray L →
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a) →
    ∃ L' : Levels, Norm56 L' ∧ (Orb1 L' ∨ Orb2 L' ∨ Orb3 L' ∨ Orb4 L'))) := by
  exact fourOrbit

