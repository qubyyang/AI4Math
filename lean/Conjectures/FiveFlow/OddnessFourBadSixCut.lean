import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

namespace FiveFlowBadCut

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
private theorem incidence {R : Type} [AddCommMonoid R]
    (t h : E → V) (U : Finset V) (f : V → E → R) :
    (∑ v ∈ U, ∑ e : E, ((if t e = v then f v e else 0) +
      (if h e = v then f v e else 0))) =
    ∑ e : E, ((if t e ∈ U then f (t e) e else 0) +
      (if h e ∈ U then f (h e) e else 0)) := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]

private def cut (t h : E → V) (U : Finset V) : Finset E :=
  univ.filter fun e => ¬ (t e ∈ U ↔ h e ∈ U)

private def inside (t h : E → V) (U : Finset V) : Finset E :=
  univ.filter fun e => t e ∈ U ∧ h e ∈ U

private def degree (t h : E → V) (P : E → Prop) [DecidablePred P] (v : V) : ℕ :=
  (univ.filter fun e => P e ∧ t e = v).card +
    (univ.filter fun e => P e ∧ h e = v).card

omit [Fintype V] [DecidableEq E] in
private theorem degree_sum {R : Type} [AddCommMonoidWithOne R]
    (t h : E → V) (P : E → Prop) [DecidablePred P] (v : V) :
    ((degree t h P v : ℕ) : R) =
    ∑ e : E, ((if t e = v then (if P e then 1 else 0) else 0) +
      (if h e = v then (if P e then 1 else 0) else 0)) := by
  simp only [degree, Nat.cast_add, Finset.sum_add_distrib, ← Finset.sum_boole]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;>
    split_ifs <;> simp_all

omit [Fintype V] [DecidableEq E] in
private theorem degree_card (t h : E → V)
    (cubic : ∀ v, degree t h (fun _ => True) v = 3) (U : Finset V) :
    3 * U.card = 2 * (inside t h U).card + (cut t h U).card := by
  calc
    3 * U.card = ∑ v ∈ U, degree t h (fun _ => True) v := by
      simp [cubic, Nat.mul_comm]
    _ = ∑ e : E, ((if t e ∈ U then 1 else 0) + (if h e ∈ U then 1 else 0)) := by
      rw [← incidence t h U (fun _ _ => (1 : ℕ))]
      exact Finset.sum_congr rfl (fun v _ => by
        simpa using degree_sum (R := ℕ) t h (fun _ => True) v)
    _ = 2 * (inside t h U).card + (cut t h U).card := by
      rw [show (inside t h U).card = ∑ e : E, if t e ∈ U ∧ h e ∈ U then 1 else 0 by
        simp [inside], show (cut t h U).card = ∑ e : E, if ¬ (t e ∈ U ↔ h e ∈ U) then 1 else 0 by
        exact Finset.natCast_card_filter _ _, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases ht : t e ∈ U <;> by_cases hh : h e ∈ U <;> simp [ht, hh]

private def circ (t h : E → V) (g : E → ZMod 2) : Prop :=
  ∀ v : V, (∑ e : E, ((if t e = v then g e else 0) +
    (if h e = v then g e else 0))) = 0

private def hasCycle (t h : E → V) (U : Finset V) : Prop :=
  ∃ g : E → ZMod 2, (∃ e, g e ≠ 0) ∧
    (∀ e, g e ≠ 0 → t e ∈ U ∧ h e ∈ U) ∧ circ t h g

private theorem forest_card (t h : E → V) (U : Finset V)
    (nonempty : U.Nonempty) (acyclic : ¬ hasCycle t h U) :
    (inside t h U).card + 1 ≤ U.card := by
  classical
  obtain ⟨r, hr⟩ := nonempty
  let I := inside t h U
  let W := U.erase r
  let extend (g : I → ZMod 2) (e : E) : ZMod 2 :=
    if he : e ∈ I then g ⟨e, he⟩ else 0
  let boundary (g : I → ZMod 2) (v : V) : ZMod 2 :=
    ∑ e : E, ((if t e = v then extend g e else 0) +
      (if h e = v then extend g e else 0))
  have vanish (g : I → ZMod 2) (v : V) (hv : v ∉ U) : boundary g v = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : e ∈ I
    · have ends : t e ∈ U ∧ h e ∈ U := (Finset.mem_filter.mp he).2
      have ht : t e ≠ v := fun eq => hv (eq ▸ ends.1)
      have hh : h e ≠ v := fun eq => hv (eq ▸ ends.2)
      simp [ht, hh]
    · simp [extend, he]
  have total (g : I → ZMod 2) : ∑ v ∈ U, boundary g v = 0 := by
    change (∑ v ∈ U, ∑ e : E, _) = 0
    rw [incidence t h U (fun _ e => extend g e)]
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : e ∈ I
    · have ends : t e ∈ U ∧ h e ∈ U := (Finset.mem_filter.mp he).2
      simp only [ends.1, ends.2, ite_true]
      rw [← two_mul]
      have hz : (2 : ZMod 2) = 0 := by decide
      rw [hz, zero_mul]
    · simp [extend, he]
  -- The sum of all boundary coordinates is zero, so one coordinate can be omitted.
  let L : (I → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) :=
    { toFun := fun g v => boundary g v
      map_add' := by
        intro g₁ g₂
        funext v
        change boundary (g₁ + g₂) v = boundary g₁ v + boundary g₂ v
        unfold boundary
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        unfold extend
        split_ifs <;> simp [Pi.add_apply]
        abel
      map_smul' := by
        intro a g
        funext v
        change boundary (a • g) v = a * boundary g v
        unfold boundary
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        unfold extend
        split_ifs <;> simp [Pi.smul_apply, smul_eq_mul, mul_add] }
  have injective : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply bot_unique
    intro g hg
    have hg0 : L g = 0 := LinearMap.mem_ker.mp hg
    have rest : ∀ v ∈ W, boundary g v = 0 := fun v hv => congrFun hg0 ⟨v, hv⟩
    have atRoot : boundary g r = 0 := by
      have ht := total g
      rw [← Finset.sum_erase_add _ _ hr, Finset.sum_eq_zero rest, zero_add] at ht
      exact ht
    have closed : circ t h (extend g) := by
      intro v
      change boundary g v = 0
      by_cases hv : v ∈ U
      · by_cases eq : v = r
        · simpa [eq] using atRoot
        · exact rest v (Finset.mem_erase.mpr ⟨eq, hv⟩)
      · exact vanish g v hv
    change g = 0
    funext e
    by_contra hn
    have he : extend g e ≠ 0 := by simpa [extend, e.property] using hn
    apply acyclic
    refine ⟨extend g, ⟨e, he⟩, ?_, closed⟩
    intro a ha
    have haI : a ∈ I := by
      by_contra hnI
      exact ha (by simp [extend, hnI])
    exact (Finset.mem_filter.mp haI).2
  have hd := LinearMap.finrank_le_finrank_of_injective injective
  rw [Module.finrank_pi, Module.finrank_pi] at hd
  simp only [Fintype.card_coe, W, Finset.card_erase_of_mem hr] at hd
  have hrpos := Finset.card_pos.mpr (show U.Nonempty from ⟨r, hr⟩)
  change I.card + 1 ≤ U.card
  omega

private def imbalance (U A : Finset V) : ℤ :=
  ((U ∩ A).card : ℤ) - ((U \ A).card : ℤ)

private def weight (A : Finset V) (v : V) : ℤ := if v ∈ A then 1 else -1

omit [Fintype V] in
private theorem weight_sum (U A : Finset V) :
    ∑ v ∈ U, weight A v = imbalance U A := by
  unfold imbalance weight
  have eq : ∀ v : V, (if v ∈ A then (1 : ℤ) else -1) =
      (if v ∈ A then 1 else 0) - (if v ∉ A then 1 else 0) := by
    intro v
    by_cases hv : v ∈ A <;> simp [hv]
  simp_rw [eq, Finset.sum_sub_distrib, Finset.sum_boole]
  rw [Finset.filter_mem_eq_inter]
  have eqFilter : U.filter (fun v => v ∉ A) = U \ A := by
    ext v
    simp
  rw [eqFilter]

omit [Fintype V] [DecidableEq E] in
private theorem balance (t h : E → V) (P : E → Prop) [DecidablePred P]
    (A U : Finset V) (cross : ∀ e, P e → ¬ (t e ∈ A ↔ h e ∈ A)) :
    |∑ v ∈ U, weight A v * (degree t h P v : ℤ)| ≤
      ((cut t h U).filter P).card := by
  classical
  let term (e : E) : ℤ :=
    (if t e ∈ U then (if P e then weight A (t e) else 0) else 0) +
    (if h e ∈ U then (if P e then weight A (h e) else 0) else 0)
  have eq : (∑ v ∈ U, weight A v * (degree t h P v : ℤ)) = ∑ e : E, term e := by
    rw [← incidence t h U (fun v e => if P e then weight A v else 0)]
    apply Finset.sum_congr rfl
    intro v _
    rw [degree_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases ht : t e = v <;> by_cases hh : h e = v <;>
      by_cases hp : P e <;> simp [ht, hh, hp, mul_two]
  have terms (e : E) : |term e| =
      if e ∈ (cut t h U).filter P then 1 else 0 := by
    by_cases hp : P e
    · have opp : weight A (t e) + weight A (h e) = 0 := by
        have hc := cross e hp
        by_cases ht : t e ∈ A <;> by_cases hh : h e ∈ A <;>
          simp_all [weight]
      have mag (v : V) : |weight A v| = 1 := by
        by_cases hv : v ∈ A <;> simp [weight, hv]
      by_cases ht : t e ∈ U <;> by_cases hh : h e ∈ U <;>
        simp [term, cut, hp, ht, hh, opp, mag]
    · simp [term, cut, hp]
  rw [eq]
  calc
    |∑ e : E, term e| ≤ ∑ e : E, |term e| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      have same : (univ.filter fun e => e ∈ (cut t h U).filter P) = (cut t h U).filter P := by
        ext e
        simp
      simp only [terms, Finset.sum_boole, same]

omit [Fintype V] [DecidableEq E] in
private theorem balance_two_sum (t h : E → V) (P : E → Prop) [DecidablePred P]
    (A Z U : Finset V) (deg : ∀ v, degree t h P v = if v ∈ Z then 0 else 1) :
    (∑ v ∈ U, weight A v * (degree t h P v : ℤ)) =
      imbalance U A - imbalance (U ∩ Z) A := by
  rw [← weight_sum, ← weight_sum, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ Z <;> simp [deg, hv]

omit [DecidableEq E] in
private theorem cut_compl (t h : E → V) (U : Finset V) :
    cut t h (univ \ U) = cut t h U := by
  ext e
  by_cases ht : t e ∈ U <;> by_cases hh : h e ∈ U <;> simp [cut, ht, hh]

private theorem connected_of_cut_six (t h : E → V)
    (three : ∀ U : Finset V, U.Nonempty → 3 ≤ (univ \ U).card →
      (cut t h U).card = 3 → U.card = 1)
    (small : ∀ U : Finset V, U.Nonempty → (univ \ U).Nonempty → 3 ≤ (cut t h U).card)
    (U : Finset V) (hc : (cut t h U).card = 6)
    (hu : 3 ≤ U.card) (hv : 3 ≤ (univ \ U).card) :
    U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U,
      Relation.ReflTransGen (fun x y => ∃ e : E, t e ∈ U ∧ h e ∈ U ∧
        ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))) x y := by
  classical
  refine ⟨Finset.card_pos.mp (by omega), ?_⟩
  intro x hx y hy
  by_contra hxy
  let adj (a b : V) := ∃ e : E, t e ∈ U ∧ h e ∈ U ∧
    ((t e = a ∧ h e = b) ∨ (h e = a ∧ t e = b))
  -- Separate the vertices reachable from x and count the two disjoint cuts.
  let K := U.filter fun v => Relation.ReflTransGen adj x v
  let J := U \ K
  have memK (v : V) : v ∈ K ↔ v ∈ U ∧ Relation.ReflTransGen adj x v :=
    Finset.mem_filter
  have memJ (v : V) : v ∈ J ↔ v ∈ U ∧ v ∉ K := Finset.mem_sdiff
  have hxK : x ∈ K := (memK x).2 ⟨hx, .refl⟩
  have hyJ : y ∈ J := (memJ y).2 ⟨hy, fun hk => hxy ((memK y).1 hk).2⟩
  have splitEdge (e : E) (ht : t e ∈ U) (hh : h e ∈ U) : t e ∈ K ↔ h e ∈ K := by
    constructor
    · intro hk
      exact (memK _).2 ⟨hh, ((memK _).1 hk).2.tail ⟨e, ht, hh, Or.inl ⟨rfl, rfl⟩⟩⟩
    · intro hk
      exact (memK _).2 ⟨ht, ((memK _).1 hk).2.tail ⟨e, ht, hh, Or.inr ⟨rfl, rfl⟩⟩⟩
  have cutSplit : cut t h U = cut t h K ∪ cut t h J ∧
      Disjoint (cut t h K) (cut t h J) := by
    constructor
    · ext e
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, memJ]
      have htK := fun hk => ((memK (t e)).1 hk).1
      have hhK := fun hk => ((memK (h e)).1 hk).1
      by_cases ht : t e ∈ U <;> by_cases hh : h e ∈ U <;>
        by_cases ht' : t e ∈ K <;> by_cases hh' : h e ∈ K <;>
        simp_all
    · apply Finset.disjoint_left.mpr
      intro e heK heJ
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, memJ] at heK heJ
      have htK := fun hk => ((memK (t e)).1 hk).1
      have hhK := fun hk => ((memK (h e)).1 hk).1
      by_cases ht : t e ∈ U <;> by_cases hh : h e ∈ U <;>
        by_cases ht' : t e ∈ K <;> by_cases hh' : h e ∈ K <;>
        simp_all
  have subsetK : K ⊆ U := fun _ he => (Finset.mem_filter.mp he).1
  have subsetJ : J ⊆ U := Finset.sdiff_subset
  have bounds (B : Finset V) (hB : B ⊆ U) :
      3 ≤ (univ \ B).card :=
    le_trans hv (Finset.card_le_card (fun v hv' =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvB => (Finset.mem_sdiff.mp hv').2 (hB hvB)⟩))
  have kcomp := bounds K subsetK
  have jcomp := bounds J subsetJ
  have kmin := small K ⟨x, hxK⟩ (Finset.card_pos.mp (by omega))
  have jmin := small J ⟨y, hyJ⟩ (Finset.card_pos.mp (by omega))
  have hsum := Finset.card_union_of_disjoint cutSplit.2
  rw [← cutSplit.1, hc] at hsum
  have ksize := three K ⟨x, hxK⟩ kcomp (by omega)
  have jsize := three J ⟨y, hyJ⟩ jcomp (by omega)
  have := Finset.card_sdiff_add_card_eq_card subsetK
  change J.card + K.card = U.card at this
  omega

end FiveFlowBadCut

open FiveFlowBadCut

theorem Conjectures.FiveFlow.OddnessFourBadSixCut : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (t h : E → V) (c : E → Fin 4) (Z A S : Finset V),
    let Cut : Finset V → Finset E := fun U =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ U ↔ h e ∈ U))
    let Closed : Prop := ∀ U : Finset V, (Cut U).card ≠ 1
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let Circ2 : (E → ZMod 2) → Prop := fun g =>
      ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
    let HasCycle : Finset V → Prop := fun U =>
      ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
        (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ U ∧ h e ∈ U) ∧ Circ2 g
    let CycConn6 : Prop := ∀ U : Finset V, HasCycle U →
      HasCycle ((Finset.univ : Finset V) \ U) → 6 ≤ (Cut U).card
    let GirthGe6 : Prop := ∀ g : E → ZMod 2, Circ2 g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      6 ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
    let DegC : Fin 4 → V → ℕ := fun col v =>
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
    let AdjF2 : V → V → Prop := fun x y =>
      ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    let CanonColor : Prop :=
      (∀ v : V, DegC (1 : Fin 4) v = 1) ∧
      (∀ v : V, v ∉ Z → DegC (2 : Fin 4) v = 1 ∧ DegC (0 : Fin 4) v + DegC (3 : Fin 4) v = 1) ∧
      (∀ z ∈ Z, DegC (2 : Fin 4) z = 0 ∧ DegC (0 : Fin 4) z = 1 ∧ DegC (3 : Fin 4) z = 1) ∧
      (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen AdjF2 z₁ z₂ → z₁ = z₂)
    let FlowPart : Prop :=
      ∀ e : E, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) → ¬ (t e ∈ A ↔ h e ∈ A)
    let AdjIn : Finset V → V → V → Prop := fun U x y =>
      ∃ e : E, t e ∈ U ∧ h e ∈ U ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    let ConnIn : Finset V → Prop := fun U =>
      U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (AdjIn U) x y
    Closed → (∀ v : V, Deg v = 3) → CycConn6 → GirthGe6 → CanonColor → Z.card = 4 → FlowPart →
    (3 : ℤ) * ((Cut S).card : ℤ) < (5 : ℤ) * |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| →
    (Cut S).card = 6 ∧
    ((Cut S).filter (fun e : E => c e = (1 : Fin 4))).card = 4 ∧
    ((Cut S).filter (fun e : E => c e = (2 : Fin 4))).card = 2 ∧
    (∀ e ∈ Cut S, c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) ∧
    (S ∩ Z).card = 2 ∧
    |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)| = (2 : ℤ) ∧
    ConnIn S ∧ ConnIn ((Finset.univ : Finset V) \ S)) := by
  classical
  intro V E _ _ _ _ t h c Z A S
  dsimp only
  intro _closed cubic cyclic _girth canon four flow bad
  let P₁ : E → Prop := fun e => c e = (1 : Fin 4)
  let P₂ : E → Prop := fun e => c e = (2 : Fin 4)
  let C := cut t h
  let T : Finset V := Finset.univ \ S
  let d (U : Finset V) := imbalance U A
  let z (U : Finset V) := imbalance (U ∩ Z) A
  have cubic' : ∀ v, degree t h (fun _ => True) v = 3 := by
    simpa [degree] using cubic
  have deg₁ : ∀ v, degree t h P₁ v = 1 := canon.1
  have deg₂ : ∀ v, degree t h P₂ v = if v ∈ Z then 0 else 1 := by
    intro v
    by_cases hv : v ∈ Z
    · simp only [hv, ite_true]
      exact (canon.2.2.1 v hv).1
    · simp only [hv, ite_false]
      exact (canon.2.1 v hv).1
  have b₁ (U : Finset V) : |d U| ≤ ((C U).filter P₁).card := by
    simpa only [deg₁, Nat.cast_one, mul_one, weight_sum, d] using
      balance t h P₁ A U (fun e he => flow e (Or.inl he))
  have b₂ (U : Finset V) : |d U - z U| ≤ ((C U).filter P₂).card := by
    simpa only [balance_two_sum t h P₂ A Z U deg₂, d, z] using
      balance t h P₂ A U (fun e he => flow e (Or.inr he))
  have cu : C (Finset.univ : Finset V) = ∅ := by
    ext e
    simp [C, cut]
  have dAll : d Finset.univ = 0 := by
    have hb := b₁ Finset.univ
    rw [cu] at hb
    simpa using hb
  have zAll : imbalance Z A = 0 := by
    have hb := b₂ Finset.univ
    rw [cu, dAll] at hb
    simpa [z] using hb
  have twoZ : (Z ∩ A).card = 2 ∧ (Z \ A).card = 2 := by
    have hz := Finset.card_inter_add_card_sdiff Z A
    unfold imbalance at zAll
    omega
  have zbound (U : Finset V) : |z U| ≤ 2 := by
    have h₁ : ((U ∩ Z) ∩ A).card ≤ (Z ∩ A).card :=
      Finset.card_le_card (fun _ hm => by
        simp only [Finset.mem_inter] at hm ⊢
        exact ⟨hm.1.2, hm.2⟩)
    have h₂ : ((U ∩ Z) \ A).card ≤ (Z \ A).card :=
      Finset.card_le_card (fun _ hm => by
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hm ⊢
        exact ⟨hm.1.2, hm.2⟩)
    apply abs_le.mpr
    change -(2 : ℤ) ≤ imbalance (U ∩ Z) A ∧ imbalance (U ∩ Z) A ≤ 2
    unfold imbalance
    omega
  have dcomp (U : Finset V) : d (Finset.univ \ U) = -d U := by
    have hh := Finset.sum_sdiff (Finset.subset_univ U) (f := weight A)
    simp only [weight_sum] at hh
    change d (Finset.univ \ U) + d U = d Finset.univ at hh
    omega
  have dsize (U : Finset V) : |d U| ≤ (U.card : ℤ) := by
    have hh := Finset.card_inter_add_card_sdiff U A
    apply abs_le.mpr
    change -((U.card : ℕ) : ℤ) ≤ imbalance U A ∧ imbalance U A ≤ (U.card : ℤ)
    unfold imbalance
    omega
  have forestCut (U : Finset V) (hn : U.Nonempty) (ha : ¬ hasCycle t h U) :
      U.card + 2 ≤ (C U).card := by
    have h₁ := forest_card t h U hn ha
    have h₂ := degree_card t h cubic' U
    change U.card + 2 ≤ (cut t h U).card
    omega
  have smallSide (U : Finset V) (hu : U.Nonempty) (hv : (Finset.univ \ U).Nonempty)
      (hk : (C U).card < 6) :
      U.card + 2 ≤ (C U).card ∨ (Finset.univ \ U).card + 2 ≤ (C U).card := by
    by_cases hU : hasCycle t h U
    · right
      change (Finset.univ \ U).card + 2 ≤ (cut t h U).card
      rw [← cut_compl t h U]
      apply forestCut _ hv
      intro hV
      exact (Nat.not_le_of_lt hk) (cyclic U hU hV)
    · exact Or.inl (forestCut U hu hU)
  change 3 * ((C S).card : ℤ) < 5 * |d S| at bad
  have ct : C T = C S := cut_compl t h S
  have dt : d T = -d S := dcomp S
  have badT : 3 * ((C T).card : ℤ) < 5 * |d T| := by simpa only [ct, dt, abs_neg] using bad
  have sn : S.Nonempty := Finset.card_pos.mp (by have := dsize S; omega)
  have tn : T.Nonempty := Finset.card_pos.mp (by have := dsize T; omega)
  let k := (C S).card
  let a := ((C S).filter P₁).card
  let b := ((C S).filter P₂).card
  have kmin : 6 ≤ k := by
    by_contra! hk
    rcases smallSide S sn tn hk with h | h
    · have := dsize S
      omega
    · change T.card + 2 ≤ (C S).card at h
      have := dsize T
      rw [ct] at badT
      omega
  have colorDisjoint : Disjoint ((C S).filter P₁) ((C S).filter P₂) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    have e₁ : c e = 1 := (Finset.mem_filter.mp h₁).2
    have e₂ : c e = 2 := (Finset.mem_filter.mp h₂).2
    rw [e₁] at e₂
    exact (by decide : (1 : Fin 4) ≠ 2) e₂
  have colSubset : (C S).filter P₁ ∪ (C S).filter P₂ ⊆ C S := by
    intro e he
    rcases Finset.mem_union.mp he with he | he <;> exact (Finset.mem_filter.mp he).1
  have colCard : ((C S).filter P₁ ∪ (C S).filter P₂).card = a + b :=
    Finset.card_union_of_disjoint colorDisjoint
  have cutBounds : a + b ≤ k := by
    have hh := Finset.card_le_card colSubset
    rw [colCard] at hh
    exact hh
  have parity : (k : ℤ) % 2 = |d S| % 2 := by
    have h₁ : 3 * S.card = 2 * (inside t h S).card + k := degree_card t h cubic' S
    have h₂ := Finset.card_inter_add_card_sdiff S A
    change (k : ℤ) % 2 = |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| % 2
    by_cases hs : ((S \ A).card : ℤ) ≤ (S ∩ A).card
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  have hb₁ : |d S| ≤ (a : ℤ) := b₁ S
  have hb₂ : |d S - z S| ≤ (b : ℤ) := b₂ S
  have hbz := zbound S
  have triangle : |d S| ≤ |d S - z S| + |z S| := by
    have eq : d S - z S + z S = d S := by omega
    simpa only [eq] using (abs_add_le (d S - z S) (z S))
  have sumBound : 2 * |d S| - 2 ≤ (k : ℤ) := by omega
  have hkBad : 3 * (k : ℤ) < 5 * |d S| := bad
  have hk : k = 6 := by omega
  have hd : |d S| = 4 := by omega
  have hz₂ : |z S| = 2 := by omega
  have ha : a = 4 := by omega
  have hb : b = 2 := by omega
  have allColors : ∀ e ∈ C S, P₁ e ∨ P₂ e := by
    have heq := Finset.eq_of_subset_of_card_le colSubset (by rw [colCard]; omega)
    intro e he
    rw [← heq] at he
    rcases Finset.mem_union.mp he with he | he
    · exact Or.inl (Finset.mem_filter.mp he).2
    · exact Or.inr (Finset.mem_filter.mp he).2
  have zCard : (S ∩ Z).card = 2 := by
    have h₁ : ((S ∩ Z) ∩ A).card ≤ (Z ∩ A).card :=
      Finset.card_le_card (fun _ hm => by
        simp only [Finset.mem_inter] at hm ⊢
        exact ⟨hm.1.2, hm.2⟩)
    have h₂ : ((S ∩ Z) \ A).card ≤ (Z \ A).card :=
      Finset.card_le_card (fun _ hm => by
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hm ⊢
        exact ⟨hm.1.2, hm.2⟩)
    have hs := Finset.card_inter_add_card_sdiff (S ∩ Z) A
    change |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)| = 2 at hz₂
    by_cases hle : (((S ∩ Z) \ A).card : ℤ) ≤ ((S ∩ Z) ∩ A).card
    · rw [abs_of_nonneg (by omega)] at hz₂
      omega
    · rw [abs_of_nonpos (by omega)] at hz₂
      omega
  have small (U : Finset V) (hu : U.Nonempty) (hv : (Finset.univ \ U).Nonempty) :
      3 ≤ (C U).card := by
    by_contra! h
    have p := Finset.card_pos.mpr hu
    have q := Finset.card_pos.mpr hv
    rcases smallSide U hu hv (by omega) with hh | hh <;> omega
  have three (U : Finset V) (hu : U.Nonempty) (hv : 3 ≤ (Finset.univ \ U).card)
      (hc : (C U).card = 3) : U.card = 1 := by
    have p := Finset.card_pos.mpr hu
    rcases smallSide U hu (Finset.card_pos.mp (by omega)) (by omega) with hh | hh <;> omega
  have hs₃ : 3 ≤ S.card := by have := dsize S; omega
  have ht₃ : 3 ≤ T.card := by
    have ht := dsize T
    rw [dt, abs_neg, hd] at ht
    omega
  have htt : Finset.univ \ T = S := by
    ext v
    simp [T]
  exact ⟨hk, ha, hb, allColors, zCard, hz₂,
    connected_of_cut_six t h three small S hk hs₃ ht₃,
    connected_of_cut_six t h three small T (by change (C T).card = 6; rw [ct]; exact hk) ht₃ (by rwa [htt])⟩
