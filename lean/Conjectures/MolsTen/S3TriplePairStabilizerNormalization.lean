import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

namespace MolsStabilizer

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label

private abbrev IsArray (L : Levels) : Prop :=
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private theorem transformedArray (L : Levels) (hL : IsArray L)
    (r c : Equiv.Perm Label) (s : Axis → Equiv.Perm Label) :
    IsArray (fun a p => s a (L a (r p.1, c p.2))) := by
  let e := r.prodCongr c
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have h := (r.symm.prodCongr (s a)).bijective.comp ((hL.1 a).comp e.bijective)
    change Function.Bijective (fun p : Point =>
      (r.symm (r p.1), s a (L a (r p.1, c p.2)))) at h
    simpa only [Equiv.symm_apply_apply] using h
  · intro a
    have h := (c.symm.prodCongr (s a)).bijective.comp ((hL.2.1 a).comp e.bijective)
    change Function.Bijective (fun p : Point =>
      (c.symm (c p.2), s a (L a (r p.1, c p.2)))) at h
    simpa only [Equiv.symm_apply_apply] using h
  · intro a b hab
    exact ((s a).prodCongr (s b)).bijective.comp ((hL.2.2 a b hab).comp e.bijective)

private theorem tailBijective (k : Nat) (f : Label → Label)
    (hfix : ∀ i, i.val < k → f i = i)
    (hlarge : ∀ i, k ≤ i.val → k ≤ (f i).val)
    (hinj : ∀ i j, k ≤ i.val → k ≤ j.val → f i = f j → i = j) :
    Function.Bijective f := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · rwa [hfix i hi, hfix j hj] at h
  · have ht := hlarge j (by omega)
    rw [← h, hfix i hi] at ht
    omega
  · have ht := hlarge i (by omega)
    rw [h, hfix j hj] at ht
    omega
  · exact hinj i j (by omega) (by omega) h

private theorem columnPerm (x y z : Label)
    (hx : 7 ≤ x.val) (hy : 7 ≤ y.val) (hz : 7 ≤ z.val)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ c : Equiv.Perm Label, (∀ i, i.val ≤ 6 → c i = i) ∧
      c 7 = x ∧ c 8 = y ∧ c 9 = z := by
  let f (i : Label) := if i = 7 then x else if i = 8 then y else if i = 9 then z else i
  have htail : ∀ i : Label, 7 ≤ i.val → i = 7 ∨ i = 8 ∨ i = 9 := by decide
  have hbelow : ∀ i : Label, i.val < 7 → i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by decide
  have hfix (i : Label) (hi : i.val < 7) : f i = i := by
    obtain ⟨h7, h8, h9⟩ := hbelow i hi
    simp only [f, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9]
  have f7 : f 7 = x := by simp [f]
  have f8 : f 8 = y := by simp [f]
  have f9 : f 9 = z := by simp [f]
  have hlarge (i : Label) (hi : 7 ≤ i.val) : 7 ≤ (f i).val := by
    rcases htail i hi with rfl | rfl | rfl
    · exact f7.symm ▸ hx
    · exact f8.symm ▸ hy
    · exact f9.symm ▸ hz
  have hinj (i j : Label) (hi : 7 ≤ i.val) (hj : 7 ≤ j.val)
      (h : f i = f j) : i = j := by
    rcases htail i hi with rfl | rfl | rfl <;>
      rcases htail j hj with rfl | rfl | rfl <;> first
      | rfl
      | rw [f7, f8] at h
        exact False.elim (hxy h)
      | rw [f7, f9] at h
        exact False.elim (hxz h)
      | rw [f8, f7] at h
        exact False.elim (hxy h.symm)
      | rw [f8, f9] at h
        exact False.elim (hyz h)
      | rw [f9, f7] at h
        exact False.elim (hxz h.symm)
      | rw [f9, f8] at h
        exact False.elim (hyz h.symm)
  exact ⟨Equiv.ofBijective f (tailBijective 7 f hfix hlarge hinj),
    fun i hi => hfix i (by omega), f7, f8, f9⟩

private def diagonalColumn : Label → Label := ![2,3,5,1,0,4,6,7,8,9]

private theorem diagonalColumnInjective : Function.Injective diagonalColumn := by decide

private theorem diagonalColumnFar :
    ∀ i : Label, 3 ≤ i.val →
      diagonalColumn i ≠ 2 ∧ diagonalColumn i ≠ 3 ∧ diagonalColumn i ≠ 5 := by decide

private theorem symbolPerm (L : Levels) (hL : IsArray L)
    (hFar : ∀ (c : Label), c ≠ 2 → c ≠ 3 → c ≠ 5 → ∀ a : Axis, 3 ≤ (L a (2,c)).val)
    (a : Axis) :
    ∃ s : Equiv.Perm Label,
      (∀ i, i.val < 3 → s i = i) ∧
      (∀ i, 3 ≤ (s i).val ↔ 3 ≤ i.val) ∧
      ∀ i, 3 ≤ i.val → s (L a (2,diagonalColumn i)) = i := by
  classical
  let f (i : Label) := if i.val < 3 then i else L a (2,diagonalColumn i)
  have hfix (i : Label) (hi : i.val < 3) : f i = i := ite_eq_left hi
  have htail (i : Label) (hi : 3 ≤ i.val) : f i = L a (2,diagonalColumn i) :=
    ite_eq_right (by omega)
  have hlarge (i : Label) (hi : 3 ≤ i.val) : 3 ≤ (f i).val := by
    rw [htail i hi]
    obtain ⟨h2, h3, h5⟩ := diagonalColumnFar i hi
    exact hFar _ h2 h3 h5 a
  have hinj (i j : Label) (hi : 3 ≤ i.val) (hj : 3 ≤ j.val)
      (h : f i = f j) : i = j := by
    rw [htail i hi, htail j hj] at h
    apply diagonalColumnInjective
    have he : ((2 : Label), diagonalColumn i) = (2, diagonalColumn j) := by
      apply (hL.1 a).injective
      exact Prod.ext rfl h
    exact congrArg Prod.snd he
  let e := Equiv.ofBijective f (tailBijective 3 f hfix hlarge hinj)
  have hs (i : Label) (hi : i.val < 3) : e.symm i = i := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact (hfix i hi).symm
  refine ⟨e.symm, hs, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      by_contra! hi
      rw [hs i hi] at h
      omega
    · intro h
      by_contra! hi
      have he : i = e.symm i := e.symm.injective (hs (e.symm i) hi).symm
      rw [← he] at hi
      omega
  · intro i hi
    rw [← htail i hi]
    exact e.symm_apply_apply i

end MolsStabilizer

namespace MolsNormArms

private abbrev Lab := Fin 10
private abbrev Ax := Fin 3
private abbrev Pt := Lab × Lab
private abbrev Arr := Ax → Pt → Lab

private def cells : Fin 9 → Pt :=
  ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]

private def vals (x : Fin 9) : Ax → Lab :=
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def small (s : Fin 3) : Lab := ⟨s.val, by omega⟩

private theorem pair_table :
    ∀ a b : Ax, a ≠ b → ∀ s t : Fin 3, ∃ x : Fin 9,
      vals x a = small s ∧ vals x b = small t := by decide

private theorem tail_cells : ∀ x : Fin 9, (cells x).2.val < 7 := by decide

private theorem row_table :
    ∀ a : Ax, ∀ s : Fin 3, small s = (if a = 2 then 1 else 2) ∨
      vals 0 a = small s ∨ vals 4 a = small s := by decide

private theorem row_two_table :
    ∀ a : Ax, ∀ s : Fin 3, vals 2 a = small s ∨ vals 3 a = small s ∨
      vals 7 a = small s := by decide

private theorem row_count : Fintype.card {r : Lab // r ≠ 2} = 9 := by decide

private theorem col_count : Fintype.card {c : Lab // 7 ≤ c.val} = 3 := by decide

private theorem arm_witnesses (L : Arr)
    (row : ∀ a : Ax, Function.Bijective (fun p : Pt => (p.1, L a p)))
    (col : ∀ a : Ax, Function.Bijective (fun p : Pt => (p.2, L a p)))
    (pair : ∀ a b : Ax, a ≠ b → Function.Bijective (fun p : Pt => (L a p, L b p)))
    (block : ∀ x : Fin 9, ∀ a : Ax, L a (cells x) = vals x a) :
    ∃ c : Ax → Lab, Function.Injective c ∧
      (∀ a, 7 ≤ (c a).val) ∧ L 0 (0,c 0) = 2 ∧ L 1 (0,c 1) = 2 ∧ L 2 (0,c 2) = 1 := by
  classical
  have tailRowTwo (a : Ax) (s : Fin 3) (c : Lab) (hc : 7 ≤ c.val) :
      L a (2,c) ≠ small s := by
    intro hs
    have h (x : Fin 9) (hr : (cells x).1 = 2) (hx : vals x a = small s) : False := by
      have he : (2,c) = cells x :=
        (row a).1 (Prod.ext hr.symm (hs.trans ((block x a).trans hx).symm))
      have hb := tail_cells x
      have hcol := congrArg (fun p : Pt => p.2.val) he
      change c.val = (cells x).2.val at hcol
      omega
    rcases row_two_table a s with hs' | hs' | hs'
    · exact h 2 rfl hs'
    · exact h 3 rfl hs'
    · exact h 7 rfl hs'
  have unique_axis (r c : Lab) (hc : 7 ≤ c.val)
      (a b : Ax) (s t : Fin 3) (ha : L a (r,c) = small s)
      (hb : L b (r,c) = small t) : a = b := by
    by_contra hne
    obtain ⟨x, hx, hy⟩ := pair_table a b hne s t
    have he : (r,c) = cells x := (pair a b hne).1
      (Prod.ext (ha.trans ((block x a).trans hx).symm)
        (hb.trans ((block x b).trans hy).symm))
    have hcol := congrArg (fun p : Pt => p.2.val) he
    change c.val = (cells x).2.val at hcol
    have := tail_cells x
    omega
  have tailSmall (c : Lab) (hc : 7 ≤ c.val) : ∃ a : Ax, ∃ s : Fin 3, L a (0,c) = small s := by
    have ex (p : Ax × Fin 3) : ∃ r : {r : Lab // r ≠ 2},
        L p.1 (r.val,c) = small p.2 := by
      obtain ⟨q,hq⟩ := (col p.1).2 (c, small p.2)
      have hqc : q.2 = c := congrArg Prod.fst hq
      have hqv : L p.1 q = small p.2 := congrArg Prod.snd hq
      have he : q = (q.1,c) := Prod.ext rfl hqc
      rw [he] at hqv
      refine ⟨⟨q.1, ?_⟩, hqv⟩
      intro hr
      rw [hr] at hqv
      exact tailRowTwo p.1 p.2 c hc hqv
    let r (p : Ax × Fin 3) : {r : Lab // r ≠ 2} := Classical.choose (ex p)
    have hr (p : Ax × Fin 3) : L p.1 ((r p).val,c) = small p.2 :=
      Classical.choose_spec (ex p)
    have hi : Function.Injective r := by
      intro x y hxy
      have he : (r x).val = (r y).val := congrArg Subtype.val hxy
      have hy := hr y
      rw [← he] at hy
      have ha := unique_axis (r x).val c hc x.1 y.1 x.2 y.2 (hr x) hy
      rw [← ha] at hy
      have hs : small x.2 = small y.2 := (hr x).symm.trans hy
      apply Prod.ext ha
      apply Fin.ext
      exact congrArg (fun t : Lab => t.val) hs
    have surj := ((Fintype.bijective_iff_injective_and_card r).2
      ⟨hi, by simpa only [Fintype.card_prod, Fintype.card_fin] using row_count.symm⟩).2
    obtain ⟨a,ha⟩ := surj ⟨0, by decide⟩
    refine ⟨a.1, a.2, ?_⟩
    have hrow : (r a).val = 0 := congrArg Subtype.val ha
    have hv := hr a
    rw [hrow] at hv
    exact hv
  have tailTarget (c : {c : Lab // 7 ≤ c.val}) :
      ∃ a : Ax, L a (0,c.val) = (if a = 2 then 1 else 2) := by
    obtain ⟨a,s,hs⟩ := tailSmall c.val c.property
    refine ⟨a, ?_⟩
    have h (x : Fin 9) (hr : (cells x).1 = 0) (hx : vals x a = small s) : False := by
      have eq : (0,c.val) = cells x :=
        (row a).1 (Prod.ext hr.symm (hs.trans ((block x a).trans hx).symm))
      have hcol := congrArg (fun p : Pt => p.2.val) eq
      have hc := c.property
      change c.val.val = (cells x).2.val at hcol
      have := tail_cells x
      omega
    rcases row_table a s with ht | ht | ht
    · exact hs.trans ht
    · exact (h 0 rfl ht).elim
    · exact (h 4 rfl ht).elim
  let a (c : {c : Lab // 7 ≤ c.val}) : Ax := Classical.choose (tailTarget c)
  have ha (c : {c : Lab // 7 ≤ c.val}) :
      L (a c) (0,c.val) = (if a c = 2 then 1 else 2) := Classical.choose_spec (tailTarget c)
  have hi : Function.Injective a := by
    intro c d he
    have hd := ha d
    rw [← he] at hd
    have hv : L (a c) (0,c.val) = L (a c) (0,d.val) := (ha c).trans hd.symm
    have hp : ((0 : Lab),c.val) = (0,d.val) := by
      apply (row (a c)).1
      apply Prod.ext
      · rfl
      · exact hv
    exact Subtype.ext (congrArg Prod.snd hp)
  let e := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).2
    ⟨hi, by simpa only [Fintype.card_fin] using col_count⟩)
  let c (i : Ax) : Lab := (e.symm i).val
  have hc (i : Ax) : L i (0,c i) = (if i = 2 then 1 else 2) := by
    have h := ha (e.symm i)
    have he : a (e.symm i) = i := e.apply_symm_apply i
    rw [he] at h
    exact h
  refine ⟨c, ?_, fun i => (e.symm i).property, hc 0, hc 1, hc 2⟩
  intro i j hij
  exact e.symm.injective (Subtype.ext hij)

theorem rowZeroArms (L : Arr)
    (arr : (∀ a : Ax, Function.Bijective (fun p : Pt => (p.1, L a p))) ∧
      (∀ a : Ax, Function.Bijective (fun p : Pt => (p.2, L a p))) ∧
      (∀ a b : Ax, a ≠ b → Function.Bijective (fun p : Pt => (L a p, L b p))))
    (block : ∀ x : Fin 9, ∀ a : Ax, L a (cells x) = vals x a) :
    ∃ x y z : Lab, 7 ≤ x.val ∧ 7 ≤ y.val ∧ 7 ≤ z.val ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ L 0 (0,x) = 2 ∧ L 1 (0,y) = 2 ∧ L 2 (0,z) = 1 := by
  obtain ⟨c, hi, ht, hx, hy, hz⟩ := arm_witnesses L arr.1 arr.2.1 arr.2.2 block
  exact ⟨c 0, c 1, c 2, ht 0, ht 1, ht 2, fun h => (by decide : (0 : Ax) ≠ 1) (hi h),
    fun h => (by decide : (0 : Ax) ≠ 2) (hi h),
    fun h => (by decide : (1 : Ax) ≠ 2) (hi h), hx, hy, hz⟩

end MolsNormArms

namespace MolsNormDistinct

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label

private abbrev IsArray (L : Levels) : Prop :=
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private def z3Val (x : Fin 9) : Axis → Label :=
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def s3Block56 : Fin 9 → Point :=
  ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]

private abbrev Row2Diag (L : Levels) : Prop :=
  ∀ a : Axis,
    L a (2, 1) = 3 ∧ L a (2, 0) = 4 ∧ L a (2, 4) = 5 ∧ L a (2, 6) = 6 ∧
    L a (2, 7) = 7 ∧ L a (2, 8) = 8 ∧ L a (2, 9) = 9

private theorem rowTwoAnchor :
    ∀ (a : Axis) (v : Label), v.val < 3 →
      ∃ x : Fin 9, (s3Block56 x).1 = 2 ∧ z3Val x a = v := by
  decide

private theorem rowTwoAnchorColumns :
    ∀ x : Fin 9, (s3Block56 x).1 = 2 →
      (s3Block56 x).2 = 2 ∨ (s3Block56 x).2 = 3 ∨ (s3Block56 x).2 = 5 := by
  decide

private theorem rowTwoFar (L : Levels) (hArray : IsArray L)
    (hAnchors : ∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a)
    (c : Label) (h2 : c ≠ 2) (h3 : c ≠ 3) (h5 : c ≠ 5) (a : Axis) :
    3 ≤ (L a (2, c)).val := by
  apply Nat.le_of_not_gt
  intro hv
  obtain ⟨x, hx, hval⟩ := rowTwoAnchor a (L a (2, c)) hv
  have he : (2, c) = s3Block56 x :=
    (hArray.1 a).1 (Prod.ext hx.symm ((hAnchors x a).trans hval).symm)
  have hc : c = (s3Block56 x).2 := congrArg Prod.snd he
  rcases rowTwoAnchorColumns x hx with h | h | h
  · exact h2 (hc.trans h)
  · exact h3 (hc.trans h)
  · exact h5 (hc.trans h)

private theorem smallAxisPair :
    ∀ (a e : Axis) (v : Label), a ≠ e → v.val < 3 →
      ∃ x : Fin 9, z3Val x a = v ∧ z3Val x e = v := by
  decide

private theorem largeRowTwoValue (L : Levels) (hDiag : Row2Diag L)
    (a e : Axis) (v : Label) (hv : 3 ≤ v.val) :
    ∃ c : Label, L a (2, c) = v ∧ L e (2, c) = v := by
  have cases : ∀ v : Label, 3 ≤ v.val →
      v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by decide
  obtain ⟨ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := hDiag a
  obtain ⟨he3, he4, he5, he6, he7, he8, he9⟩ := hDiag e
  rcases cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, ha3, he3⟩
  · exact ⟨0, ha4, he4⟩
  · exact ⟨4, ha5, he5⟩
  · exact ⟨6, ha6, he6⟩
  · exact ⟨7, ha7, he7⟩
  · exact ⟨8, ha8, he8⟩
  · exact ⟨9, ha9, he9⟩

private theorem axesDistinct (L : Levels) (hArray : IsArray L)
    (hAnchors : ∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a)
    (hDiag : Row2Diag L) (p : Point) (hRow : p.1 ≠ 2)
    (hBlock : ∀ x : Fin 9, p ≠ s3Block56 x) :
    L 0 p ≠ L 1 p ∧ L 0 p ≠ L 2 p ∧ L 1 p ≠ L 2 p := by
  have pair (a e : Axis) (hae : a ≠ e) (heq : L a p = L e p) : False := by
    by_cases hSmall : (L a p).val < 3
    · obtain ⟨x, ha, he⟩ := smallAxisPair a e (L a p) hae hSmall
      have hax := (hAnchors x a).trans ha
      have hex := ((hAnchors x e).trans he).trans heq
      exact hBlock x ((hArray.2.2 a e hae).1 (Prod.ext hax.symm hex.symm))
    · have hLarge := Nat.le_of_not_gt hSmall
      obtain ⟨c, ha, he⟩ := largeRowTwoValue L hDiag a e (L a p) hLarge
      have hp : p = (2, c) :=
        (hArray.2.2 a e hae).1 (Prod.ext ha.symm (he.trans heq).symm)
      exact hRow (congrArg Prod.fst hp)
  exact ⟨pair 0 1 (by decide), pair 0 2 (by decide), pair 1 2 (by decide)⟩

end MolsNormDistinct

private theorem sortLastRows (f : Fin 10 → Fin 10) (hf : Function.Injective f) :
    ∃ r : Equiv.Perm (Fin 10), (∀ b, b.val ≤ 5 → r b = b) ∧
      (f (r 6)).val < (f (r 7)).val ∧
      (f (r 7)).val < (f (r 8)).val ∧
      (f (r 8)).val < (f (r 9)).val := by
  classical
  let value : Fin 4 → Fin 10 := fun i => f (Fin.natAdd 6 i)
  have hv : Function.Injective value := by
    intro i j hij
    have h := congrArg Fin.val (hf hij)
    change 6 + i.val = 6 + j.val at h
    exact Fin.ext (by omega)
  let values : Finset (Fin 10) := Finset.univ.image value
  have hc : values.card = 4 := by
    simp [values, Finset.card_image_of_injective _ hv]
  let imageValue : Fin 4 → values := fun i =>
    ⟨value i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let imageEquiv : Fin 4 ≃ values := Equiv.ofBijective imageValue
    ⟨fun _ _ h => hv (congrArg Subtype.val h), by
      intro y
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i, Subtype.ext hi⟩⟩
  let increasing := values.orderIsoOfFin hc
  let s : Equiv.Perm (Fin 4) := increasing.toEquiv.trans imageEquiv.symm
  let split : Fin 6 ⊕ Fin 4 ≃ Fin 10 := finSumFinEquiv
  let r : Equiv.Perm (Fin 10) :=
    split.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 6)) s).trans split)
  have hrLeft (i : Fin 6) : r (Fin.castAdd 4 i) = Fin.castAdd 4 i := by
    exact congrArg (fun x => split (Equiv.sumCongr (Equiv.refl (Fin 6)) s x))
      (split.symm_apply_apply (Sum.inl i))
  have hrRight (i : Fin 4) : r (Fin.natAdd 6 i) = Fin.natAdd 6 (s i) := by
    exact congrArg (fun x => split (Equiv.sumCongr (Equiv.refl (Fin 6)) s x))
      (split.symm_apply_apply (Sum.inr i))
  have hs (i : Fin 4) :
      f (r (Fin.natAdd 6 i)) = (increasing i).val := by
    rw [hrRight]
    change (imageEquiv (s i)).val = (increasing i).val
    simp [s]
  have hsorted (i j : Fin 4) (hij : i < j) :
      (f (r (Fin.natAdd 6 i))).val < (f (r (Fin.natAdd 6 j))).val := by
    rw [hs, hs]
    exact increasing.strictMono hij
  refine ⟨r, ?_, hsorted 0 1 (by decide), hsorted 1 2 (by decide), hsorted 2 3 (by decide)⟩
  intro b hb
  exact hrLeft ⟨b.val, by omega⟩

theorem Conjectures.MolsTen.S3TriplePairStabilizerNormalization : (by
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
  exact (∀ L : Levels, IsArray L →
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a) →
    ∃ L' : Levels, Norm56Base L' ∧
      (∀ b c : Label, b.val ≤ 5 → c.val ≤ 6 → ((IsFar L' (b, c)) ↔ (IsFar L (b, c)))))) := by
  classical
  intro Label Axis Point Levels IsArray z3Val s3Block56 IsFar Row2Diag Norm56Base
    L hArray hAnchors
  have anchorRow (i : Fin 9) : (s3Block56 i).1.val ≤ 5 := by
    fin_cases i <;> decide
  have anchorColumn (i : Fin 9) : (s3Block56 i).2.val ≤ 6 := by
    fin_cases i <;> decide
  have anchorSymbol (i : Fin 9) (a : Axis) : (z3Val i a).val < 3 := by
    fin_cases a <;> fin_cases i <;> decide
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hvx, hvy, hvz⟩ :=
    MolsNormArms.rowZeroArms L hArray hAnchors
  obtain ⟨C, hC, hC7, hC8, hC9⟩ := MolsStabilizer.columnPerm x y z hx hy hz hxy hxz hyz
  let M : Levels := fun a p => L a (p.1, C p.2)
  have hArrayM : IsArray M :=
    MolsStabilizer.transformedArray L hArray (Equiv.refl Label) C (fun _ => Equiv.refl Label)
  have hAnchorsM (i : Fin 9) (a : Axis) : M a (s3Block56 i) = z3Val i a := by
    change L a ((s3Block56 i).1, C (s3Block56 i).2) = z3Val i a
    rw [hC _ (anchorColumn i)]
    exact hAnchors i a
  choose S hSmall hThreshold hDiagonal using
    MolsStabilizer.symbolPerm M hArrayM (MolsNormDistinct.rowTwoFar M hArrayM hAnchorsM)
  let N : Levels := fun a p => S a (M a p)
  have hArrayN : IsArray N :=
    MolsStabilizer.transformedArray M hArrayM (Equiv.refl Label) (Equiv.refl Label) S
  have hAnchorsN (i : Fin 9) (a : Axis) : N a (s3Block56 i) = z3Val i a := by
    change S a (M a (s3Block56 i)) = z3Val i a
    rw [hAnchorsM, hSmall a _ (anchorSymbol i a)]
  have hRowN : Row2Diag N := by
    intro a
    exact ⟨hDiagonal a 3 (by decide), hDiagonal a 4 (by decide), hDiagonal a 5 (by decide),
      hDiagonal a 6 (by decide), hDiagonal a 7 (by decide), hDiagonal a 8 (by decide),
      hDiagonal a 9 (by decide)⟩
  have hN7 : N 0 (0, 7) = 2 := by
    change S 0 (L 0 (0, C 7)) = 2
    rw [hC7, hvx, hSmall 0 2 (by decide)]
  have hN8 : N 1 (0, 8) = 2 := by
    change S 1 (L 1 (0, C 8)) = 2
    rw [hC8, hvy, hSmall 1 2 (by decide)]
  have hN9 : N 2 (0, 9) = 1 := by
    change S 2 (L 2 (0, C 9)) = 1
    rw [hC9, hvz, hSmall 2 1 (by decide)]
  have hColumn : Function.Injective (fun b : Label => N 0 (b, 1)) := by
    intro i j h
    have he : (i, (1 : Label)) = (j, 1) := by
      apply (hArrayN.2.1 0).injective
      exact Prod.ext rfl h
    exact congrArg Prod.fst he
  obtain ⟨R, hR, h67, h78, h89⟩ := sortLastRows (fun b => N 0 (b, 1)) hColumn
  let F : Levels := fun a p => N a (R p.1, p.2)
  have hArrayF : IsArray F :=
    MolsStabilizer.transformedArray N hArrayN R (Equiv.refl Label) (fun _ => Equiv.refl Label)
  have hAnchorsF (i : Fin 9) (a : Axis) : F a (s3Block56 i) = z3Val i a := by
    change N a (R (s3Block56 i).1, (s3Block56 i).2) = z3Val i a
    rw [hR _ (anchorRow i)]
    exact hAnchorsN i a
  have hOnRow (a : Axis) (b c : Label) (hb : b.val ≤ 5) : F a (b, c) = N a (b, c) := by
    change N a (R b, c) = N a (b, c)
    rw [hR b hb]
  have hRowF : Row2Diag F := by
    intro a
    simpa only [hOnRow a 2 _ (by decide)] using hRowN a
  refine ⟨F, ⟨hArrayF, hAnchorsF, hRowF, (hOnRow 0 0 _ (by decide)).trans hN7,
    (hOnRow 1 0 _ (by decide)).trans hN8, (hOnRow 2 0 _ (by decide)).trans hN9,
    h67, h78, h89, MolsNormDistinct.axesDistinct F hArrayF hAnchorsF hRowF⟩, ?_⟩
  intro b c hb hc
  simp only [IsFar, F, N, M, hR b hb, hC c hc, hThreshold]
