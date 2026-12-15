import Conjectures.FiveFlow.KocholFiveCutReduction
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation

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

private abbrev F := ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

omit [Fintype V] [DecidableEq E] in
private def bd (t h : E → V) (g : E → F) (v : V) : F :=
  ∑ e, ((if t e = v then g e else 0) + (if h e = v then g e else 0))

omit [Fintype V] in
private def edge (d : E) : E → F := fun e => if e = d then 1 else 0

private def pt (x : V) : V → F := fun v => if x = v then 1 else 0

omit [Fintype V] [DecidableEq E] in
private theorem bd_add (t h : E → V) (f g : E → F) :
    bd t h (f + g) = bd t h f + bd t h g := by
  funext v
  simp only [bd, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> abel

omit [Fintype V] in
private theorem bd_edge (t h : E → V) (d : E) :
    bd t h (edge d) = pt (t d) + pt (h d) := by
  funext v
  simp only [bd, pt, Pi.add_apply, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_eq_single d] <;> simp_all [edge]

private theorem characteristic (z : F) : z + z = 0 := by
  have hh : (2 : F) = 0 := by decide
  rw [← two_mul, hh, zero_mul]

private theorem characteristic_fun {X : Type} (f : X → F) : f + f = 0 :=
  funext fun x => characteristic (f x)

private def Adj (t h : E → V) (e : E) (x y : V) : Prop :=
  (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)

omit [Fintype V] in
private theorem bd_adj (t h : E → V) {e : E} {x y : V} (he : Adj t h e x y) :
    bd t h (edge e) = pt x + pt y := by
  rw [bd_edge]
  rcases he with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · rw [ht, hh]
  · rw [ht, hh, add_comm]

private def suppt (g : E → F) : Finset E := univ.filter (fun e => g e ≠ 0)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem mem_suppt (g : E → F) (e : E) : e ∈ suppt g ↔ g e ≠ 0 := by simp [suppt]

omit [Fintype V] [DecidableEq V] in
private theorem suppt_edge (d : E) : suppt (edge d) = {d} := by
  ext e
  simp only [mem_suppt, mem_singleton, edge]
  split_ifs <;> simp_all

omit [Fintype V] [DecidableEq V] in
private theorem suppt_add (f g : E → F) : suppt (f + g) ⊆ suppt f ∪ suppt g := by
  intro e he
  simp only [mem_union, mem_suppt, Pi.add_apply] at *
  by_contra! hn
  simp_all

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem suppt_zero : suppt (0 : E → F) = ∅ := by ext e; simp [mem_suppt]

private def PathC (t h : E → V) (r : V) (U : Finset V) (A : Finset E) (l : ℕ) : Prop :=
  ∀ x ∈ U, ∃ f : E → F, bd t h f = pt r + pt x ∧ suppt f ⊆ A ∧ (suppt f).card ≤ l

omit [Fintype V] in
private theorem inside_le (t h : E → V) {r : V} {U : Finset V} {A : Finset E} {l k : ℕ}
    (paths : PathC t h r U A l) (hk : 2 * l + 1 < k)
    (girth : ∀ g, circ t h g → (∃ e, g e ≠ 0) → k ≤ (suppt g).card) :
    inside t h U ⊆ A := by
  intro e he
  obtain ⟨ht, hh⟩ := (mem_filter.mp he).2
  by_contra ha
  obtain ⟨f, hf, hfa, hfl⟩ := paths (t e) ht
  obtain ⟨g, hg, hga, hgl⟩ := paths (h e) hh
  have f0 : f e = 0 := by simpa [mem_suppt] using (fun he => ha (hfa he) : e ∉ suppt f)
  have g0 : g e = 0 := by simpa [mem_suppt] using (fun he => ha (hga he) : e ∉ suppt g)
  let p := f + g + edge e
  have bp : bd t h p = 0 := by
    simp only [p, bd_add, hf, hg, bd_edge]
    rw [show pt r + pt (t e) + (pt r + pt (h e)) + (pt (t e) + pt (h e)) =
      (pt r + pt r) + (pt (t e) + pt (t e)) + (pt (h e) + pt (h e)) by abel]
    simp [characteristic_fun]
  have hn : p e ≠ 0 := by simp [p, f0, g0, edge]
  have H := girth p (fun v => congrFun bp v) ⟨e, hn⟩
  have H₁ := card_le_card (suppt_add (f + g) (edge e))
  have H₂ := card_union_le (suppt (f + g)) (suppt (edge e))
  have H₃ := card_le_card (suppt_add f g)
  have H₄ := card_union_le (suppt f) (suppt g)
  rw [suppt_edge] at H₁ H₂
  rw [card_singleton] at H₂
  change k ≤ (suppt (f + g + edge e)).card at H
  omega

private noncomputable def grow (t h : E → V) (U : Finset V) : Finset V := by
  classical
  exact U ∪ univ.filter (fun x => ∃ y ∈ U, ∃ e, Adj t h e y x)

omit [Fintype V] in
private theorem inside_grow {U W : Finset V} (t h : E → V) (hUW : U ⊆ W)
    (step : ∀ e x y, x ∈ U → Adj t h e x y → y ∈ W) :
    inside t h U ∪ cut t h U ⊆ inside t h W := by
  intro e he
  simp only [mem_union, inside, cut, mem_filter, mem_univ, true_and] at he ⊢
  rcases he with ⟨ht, hh⟩ | hcross
  · exact ⟨hUW ht, hUW hh⟩
  · by_cases ht : t e ∈ U
    · exact ⟨hUW ht, step e _ _ ht (Or.inl ⟨rfl, rfl⟩)⟩
    · have hh : h e ∈ U := by tauto
      exact ⟨step e _ _ hh (Or.inr ⟨rfl, rfl⟩), hUW hh⟩

omit [Fintype V] [DecidableEq E] in
private theorem disj_inside_cut (t h : E → V) (U : Finset V) :
    Disjoint (inside t h U) (cut t h U) := by
  apply disjoint_left.mpr
  intro e he hc
  exact (mem_filter.mp hc).2 (iff_of_true (mem_filter.mp he).2.1 (mem_filter.mp he).2.2)

private theorem card_grow (t h : E → V) (U : Finset V) :
    (inside t h U).card + (cut t h U).card ≤ (inside t h (grow t h U)).card := by
  classical
  rw [← card_union_of_disjoint (disj_inside_cut t h U)]
  apply card_le_card
  apply inside_grow t h
  · exact subset_union_left
  · intro e x y hx hxy
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, x, hx, e, hxy⟩)

private theorem grow_paths (t h : E → V) {r : V} {U : Finset V} {A : Finset E} {l : ℕ}
    (paths : PathC t h r U A l) (hc : A.card + 1 ≤ U.card) :
    ∃ B : Finset E, PathC t h r (grow t h U) B (l + 1) ∧ B.card + 1 ≤ (grow t h U).card := by
  classical
  let W := grow t h U
  let D := W \ U
  have choices (x : D) : ∃ y ∈ U, ∃ e, Adj t h e y x.val := by
    have hx := mem_sdiff.mp x.property
    rcases mem_union.mp hx.1 with h | h
    · exact (hx.2 h).elim
    · exact (mem_filter.mp h).2
  choose p hp a ha using choices
  let B := A ∪ univ.image a
  refine ⟨B, ?_, ?_⟩
  · intro x hx
    by_cases hxU : x ∈ U
    · obtain ⟨f, hf, hs, hl⟩ := paths x hxU
      exact ⟨f, hf, hs.trans subset_union_left, by omega⟩
    · let z : D := ⟨x, mem_sdiff.mpr ⟨hx, hxU⟩⟩
      obtain ⟨f, hf, hs, hl⟩ := paths (p z) (hp z)
      refine ⟨f + edge (a z), ?_, ?_, ?_⟩
      · rw [bd_add, hf, bd_adj t h (ha z), ← add_assoc, add_assoc (pt r),
          characteristic_fun, add_zero]
      · apply (suppt_add _ _).trans
        rw [suppt_edge]
        apply union_subset
        · exact hs.trans subset_union_left
        · exact singleton_subset_iff.mpr (mem_union_right _ (mem_image.mpr ⟨z, mem_univ _, rfl⟩))
      · have H := card_le_card (suppt_add f (edge (a z)))
        have H' := card_union_le (suppt f) (suppt (edge (a z)))
        rw [suppt_edge] at H H'
        rw [card_singleton] at H'
        omega
  · have H := card_union_le A (univ.image a)
    have H' := card_image_le (s := (univ : Finset D)) (f := a)
    rw [card_univ, Fintype.card_coe] at H'
    have Hd := card_sdiff_of_subset (show U ⊆ W from subset_union_left)
    have Hle := card_le_card (show U ⊆ W from subset_union_left)
    change B.card + 1 ≤ W.card
    change B.card ≤ A.card + (univ.image a).card at H
    change D.card = W.card - U.card at Hd
    omega

omit [DecidableEq E] in
private theorem cut_sdiff (t h : E → V) (U : Finset V) :
    cut t h (univ \ U) = cut t h U := by
  ext e
  simp only [cut, mem_filter, mem_univ, true_and, mem_sdiff]
  tauto

private theorem moore (t h : E → V) (r : V)
    (cubic : ∀ v, degree t h (fun _ => True) v = 3)
    (girth : ∀ g, circ t h g → (∃ e, g e ≠ 0) → 6 ≤ (suppt g).card) :
    14 ≤ Fintype.card V := by
  let R : Finset V := {r}
  let U := grow t h R
  let S := grow t h U
  have p0 : PathC t h r R ∅ 0 := by
    intro x hx
    have hx' : x = r := mem_singleton.mp hx
    subst x
    refine ⟨0, ?_, by simp [suppt_zero], by simp [suppt_zero]⟩
    rw [characteristic_fun]
    funext v
    simp [bd]
  have r0 : (inside t h R).card = 0 := by
    have hh := card_le_card (inside_le t h p0 (by decide : 2 * 0 + 1 < 6) girth)
    simpa using hh
  have c0 := degree_card t h cubic R
  rw [r0] at c0
  have cR : (cut t h R).card = 3 := by simpa [R] using c0.symm
  obtain ⟨A, p1, a1⟩ := grow_paths t h p0 (by simp [R])
  obtain ⟨B, p2, a2⟩ := grow_paths t h p1 a1
  have i1 := card_le_card (inside_le t h p1 (by decide : 2 * (0+1) + 1 < 6) girth)
  have i2 := card_le_card (inside_le t h p2 (by decide : 2 * (0+1+1) + 1 < 6) girth)
  have g1 := card_grow t h R
  have g2 := card_grow t h U
  have d1 := degree_card t h cubic U
  have d2 := degree_card t h cubic S
  have d3 := degree_card t h cubic (univ \ S)
  rw [cut_sdiff] at d3
  have total := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at total
  change A.card + 1 ≤ U.card at a1
  change B.card + 1 ≤ S.card at a2
  change (inside t h U).card ≤ A.card at i1
  change (inside t h S).card ≤ B.card at i2
  change (inside t h R).card + (cut t h R).card ≤ (inside t h U).card at g1
  change (inside t h U).card + (cut t h U).card ≤ (inside t h S).card at g2
  omega

private def verts (t h : E → V) (g : E → F) : Finset V :=
  (suppt g).image t ∪ (suppt g).image h

omit [Fintype V] [DecidableEq E] in
private theorem ends_in_verts (t h : E → V) (g : E → F) {e : E} (he : g e ≠ 0) :
    t e ∈ verts t h g ∧ h e ∈ verts t h g :=
  ⟨mem_union_left _ (mem_image.mpr ⟨e, (mem_suppt _ _).mpr he, rfl⟩),
   mem_union_right _ (mem_image.mpr ⟨e, (mem_suppt _ _).mpr he, rfl⟩)⟩

omit [Fintype V] [DecidableEq E] in
private theorem verts_card (t h : E → V) (g : E → F)
    (hc : ∀ v, degree t h (fun _ => True) v = 3) (hg : circ t h g) :
    (verts t h g).card = (suppt g).card := by
  have vertex_degree (v : V) (hv : v ∈ verts t h g) : degree t h (fun e => g e ≠ 0) v = 2 := by
    have hlo : 0 < degree t h (fun e => g e ≠ 0) v := by
      rcases mem_union.mp hv with ht | hh
      · obtain ⟨e, he, heq⟩ := mem_image.mp ht
        have hp : 0 < (univ.filter (fun d => g d ≠ 0 ∧ t d = v)).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ e, (mem_suppt _ _).mp he, heq⟩⟩
        simp only [degree]
        omega
      · obtain ⟨e, he, heq⟩ := mem_image.mp hh
        have hp : 0 < (univ.filter (fun d => g d ≠ 0 ∧ h d = v)).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ e, (mem_suppt _ _).mp he, heq⟩⟩
        simp only [degree]
        omega
    have hhi : degree t h (fun e => g e ≠ 0) v ≤ 3 := by
      rw [← hc v]
      unfold degree
      have hh (u : E → V) :
          (univ.filter (fun e => g e ≠ 0 ∧ u e = v)).card ≤
            (univ.filter (fun e => True ∧ u e = v)).card :=
        card_le_card fun e he => mem_filter.mpr ⟨mem_univ e, trivial, (mem_filter.mp he).2.2⟩
      have Ht := hh t
      have Hh := hh h
      change (univ.filter (fun e => g e ≠ 0 ∧ t e = v)).card +
        (univ.filter (fun e => g e ≠ 0 ∧ h e = v)).card ≤
        (univ.filter (fun e => True ∧ t e = v)).card +
        (univ.filter (fun e => True ∧ h e = v)).card
      omega
    have eq : ∀ z : F, (if z ≠ 0 then (1 : F) else 0) = z := by decide
    have hz : ((degree t h (fun e => g e ≠ 0) v : ℕ) : F) = 0 := by
      rw [degree_sum]
      simp_rw [eq]
      exact hg v
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    omega
  have left : (∑ v ∈ verts t h g, degree t h (fun e => g e ≠ 0) v) = 2 * (verts t h g).card := by
    rw [sum_congr rfl vertex_degree]
    simp [Nat.mul_comm]
  have right : (∑ v ∈ verts t h g, degree t h (fun e => g e ≠ 0) v) = 2 * (suppt g).card := by
    have d (v : V) :
        degree t h (fun e => g e ≠ 0) v = ∑ e,
          ((if t e = v then (if g e ≠ 0 then 1 else 0) else 0) +
            (if h e = v then (if g e ≠ 0 then 1 else 0) else 0)) :=
      degree_sum (R := ℕ) t h _ v
    simp_rw [d]
    rw [incidence t h (verts t h g) (fun _ e => if g e ≠ 0 then (1 : ℕ) else 0)]
    rw [show (suppt g).card = ∑ e : E, if g e ≠ 0 then 1 else 0 by
      exact Finset.natCast_card_filter _ _, mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases he : g e ≠ 0
    · obtain ⟨ht, hh⟩ := ends_in_verts t h g he
      simp [he, ht, hh]
    · simp [he]
  omega

private theorem cyclic_girth_seven (t h : E → V)
    (cubic : ∀ v, degree t h (fun _ => True) v = 3)
    (cyclic : ∀ S, hasCycle t h S → hasCycle t h (univ \ S) → 7 ≤ (cut t h S).card)
    (girth : ∀ g, circ t h g → (∃ e, g e ≠ 0) → 6 ≤ (suppt g).card) :
    ∀ g, circ t h g → (∃ e, g e ≠ 0) → 7 ≤ (suppt g).card := by
  intro g hg hne
  by_contra! hs
  have h6 := girth g hg hne
  let S := verts t h g
  have hS : S.card = 6 := by
    change (verts t h g).card = 6
    rw [verts_card t h g cubic hg]
    omega
  have hi : (suppt g).card ≤ (inside t h S).card := by
    apply card_le_card
    intro e he
    exact mem_filter.mpr ⟨mem_univ e, ends_in_verts t h g ((mem_suppt _ _).mp he)⟩
  have dS := degree_card t h cubic S
  have cS : (cut t h S).card ≤ 6 := by omega
  have lower : 14 ≤ Fintype.card V := by
    obtain ⟨e, _⟩ := hne
    exact moore t h (t e) cubic girth
  let W := univ \ S
  have hW : 8 ≤ W.card := by
    have hh := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at hh
    change W.card + S.card = Fintype.card V at hh
    omega
  have noCycle : ¬ hasCycle t h W := by
    intro cycW
    exact (by omega : ¬ 7 ≤ (cut t h S).card)
      (cyclic S ⟨g, hne, fun _ he => ends_in_verts t h g he, hg⟩ cycW)
  have hw := forest_card t h W (card_pos.mp (by omega)) noCycle
  have dw := degree_card t h cubic W
  change 3 * W.card = 2 * (inside t h W).card + (cut t h (univ \ S)).card at dw
  rw [cut_sdiff] at dw
  omega

end FiveFlowBadCut

open scoped BigOperators

namespace FiveFlowCubic

private abbrev Field := ZMod 5

private def balance {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (f : E → Field) (v : V) : Field :=
  ∑ e, ((if t e = v then f e else 0) - (if h e = v then f e else 0))

private def degree {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun e => t e = v)).card +
  (Finset.univ.filter (fun e => h e = v)).card

private theorem degree_sum {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (v : V) :
    degree t h v = ∑ e, ((if t e = v then 1 else 0) + (if h e = v then 1 else 0)) := by
  rw [degree, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp

private def NoSingle {V E : Type} (t h : E → V) : Prop :=
  ∀ (P : V → Prop) (d : E), (∀ e, e ≠ d → (P (t e) ↔ P (h e))) →
    (P (t d) ↔ P (h d))

private theorem noSingle_of_walks {V E : Type} (t h : E → V)
    (walks : ∀ d : E, Relation.ReflTransGen
      (fun x y => ∃ e, (e ≠ d ∧ t e = x ∧ h e = y) ∨
        (e ≠ d ∧ h e = x ∧ t e = y)) (h d) (t d)) : NoSingle t h := by
  intro P d other
  have step : ∀ x y, (∃ e, (e ≠ d ∧ t e = x ∧ h e = y) ∨
      (e ≠ d ∧ h e = x ∧ t e = y)) → (P x ↔ P y) := by
    rintro x y ⟨e, ⟨hne, rfl, rfl⟩ | ⟨hne, rfl, rfl⟩⟩
    · exact other e hne
    · exact (other e hne).symm
  have path : ∀ x y, Relation.ReflTransGen
      (fun x y => ∃ e, (e ≠ d ∧ t e = x ∧ h e = y) ∨
        (e ≠ d ∧ h e = x ∧ t e = y)) x y → (P x ↔ P y) := by
    intro x y r
    induction r with
    | refl => exact Iff.rfl
    | tail _ hxy ih => exact ih.trans (step _ _ hxy)
  exact (path _ _ (walks d)).symm

private theorem closed_of_noSingle {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (ok : NoSingle t h) (S : Finset V) :
    (Finset.univ.filter (fun e => ¬ (t e ∈ S ↔ h e ∈ S))).card ≠ 1 := by
  classical
  intro hc
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hc
  have cross : ∀ e, (¬ (t e ∈ S ↔ h e ∈ S)) ↔ e = d := by
    intro e
    have hm := Finset.ext_iff.mp hd e
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hm
  apply (cross d).mpr rfl
  exact ok (fun v => v ∈ S) d (fun e he => by
    by_contra hn
    exact he ((cross e).mp hn))

private def spin {V : Type} (n : V → ℕ) : Equiv.Perm (Σ v, Fin (n v)) :=
  Equiv.sigmaCongrRight (fun v => finRotate (n v))

private theorem rotate_constant {n : ℕ} (P : Fin n → Prop)
    (step : ∀ i, P i ↔ P (finRotate n i)) (i j : Fin n) : P i ↔ P j := by
  have reach : ∀ (k : ℕ) (hk : k < n), P ⟨0, Nat.zero_lt_of_lt hk⟩ ↔ P ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Iff.rfl
    | succ k ih =>
      intro hk
      have hprev : k < n := Nat.lt_trans (Nat.lt_succ_self k) hk
      have hs := step ⟨k, hprev⟩
      have inst : NeZero n := i.neZero
      have next : finRotate n ⟨k, hprev⟩ = ⟨k + 1, hk⟩ := by
        rw [finRotate_apply]
        exact Fin.ext (Fin.val_add_one_of_lt' hk)
      rw [next] at hs
      exact (ih hprev).trans hs
  exact (reach i.val i.isLt).symm.trans (reach j.val j.isLt)

private theorem perm_cross {W : Type} [Fintype W] (s : Equiv.Perm W)
    (P : W → Prop) (d : W) (other : ∀ w, w ≠ d → (P w ↔ P (s w))) :
    P d ↔ P (s d) := by
  classical
  let a (w : W) : ℤ := if P w then 1 else 0
  have hs : (∑ w, (a w - a (s w))) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp s a, sub_self]
  have hone : (∑ w, (a w - a (s w))) = a d - a (s d) := by
    apply Finset.sum_eq_single d
    · intro w _ hw
      simp [a, (other w hw).eq]
    · simp
  rw [hone, sub_eq_zero] at hs
  by_cases hd : P d <;> by_cases hr : P (s d) <;> simp_all [a]

private theorem expand_closed {V E : Type} [Fintype V] (n : V → ℕ)
    (a b : E → Σ v, Fin (n v)) (t h : E → V)
    (ha : ∀ e, (a e).1 = t e) (hb : ∀ e, (b e).1 = h e) (old : NoSingle t h) :
    NoSingle (Sum.elim a id) (Sum.elim b (spin n)) := by
  classical
  intro P d other
  cases d with
  | inr w =>
    exact perm_cross (spin n) P w (fun z hz => other (Sum.inr z) (by simpa using hz))
  | inl d =>
    have step (v : V) (i : Fin (n v)) :
        P ⟨v, i⟩ ↔ P ⟨v, finRotate (n v) i⟩ :=
      other (Sum.inr ⟨v, i⟩) (by simp)
    let Q (v : V) := ∃ i : Fin (n v), P ⟨v, i⟩
    have convert (w : Σ v, Fin (n v)) : Q w.1 ↔ P w := by
      rcases w with ⟨v, i⟩
      exact ⟨fun ⟨j, hj⟩ => (rotate_constant (fun k => P ⟨v, k⟩) (step v) j i).mp hj,
        fun hi => ⟨i, hi⟩⟩
    have atTail (e : E) : Q (t e) ↔ P (a e) := ha e ▸ convert (a e)
    have atHead (e : E) : Q (h e) ↔ P (b e) := hb e ▸ convert (b e)
    have hold := old Q d (fun e he =>
      (atTail e).trans ((other (Sum.inl e) (by simpa using he)).trans (atHead e).symm))
    exact (atTail d).symm.trans (hold.trans (atHead d))

private theorem fiber_indicator {V W : Type} [Fintype W] [DecidableEq V] [DecidableEq W]
    (p : W → V) (v : V) (z : W) (c : Field) :
    (∑ w ∈ Finset.univ.filter (fun w => p w = v), if z = w then c else 0) =
      if p z = v then c else 0 := by
  rw [Finset.sum_ite_eq]
  simp

private theorem collapse_balance {V E W : Type} [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq W] (p : W → V)
    (a b : E → W) (s : W → W) (hs : ∀ w, p (s w) = p w)
    (f : E ⊕ W → Field) (hf : ∀ w, balance (Sum.elim a id) (Sum.elim b s) f w = 0)
    (v : V) : balance (p ∘ a) (p ∘ b) (fun e => f (Sum.inl e)) v = 0 := by
  have hsum : (∑ w ∈ Finset.univ.filter (fun w => p w = v),
      balance (Sum.elim a id) (Sum.elim b s) f w) = 0 := by simp [hf]
  unfold balance at hsum ⊢
  rw [Finset.sum_comm] at hsum
  simp only [Finset.sum_sub_distrib, fiber_indicator, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, id_eq, hs] at hsum
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (add_right_cancel (sub_eq_zero.mp hsum))

private theorem expand_degree {E W : Type} [Fintype E] [Fintype W] [DecidableEq W]
    (port : E × Bool ≃ W) (s : Equiv.Perm W) (w : W) :
    degree (Sum.elim (fun e => port (e, false)) id)
      (Sum.elim (fun e => port (e, true)) s) w = 3 := by
  rw [degree_sum, Fintype.sum_sum_type]
  change (∑ e : E, ((if port (e, false) = w then 1 else 0) +
      (if port (e, true) = w then 1 else 0))) +
    (∑ z : W, ((if z = w then 1 else 0) + (if s z = w then 1 else 0))) = 3
  have ho : (∑ e : E, ((if port (e, false) = w then 1 else 0) +
      (if port (e, true) = w then 1 else 0))) = 1 := by
    let a (z : W) : ℕ := if z = w then 1 else 0
    have hh : (∑ eb : E × Bool, a (port eb)) = 1 := by
      rw [port.sum_comp a]
      simp [a]
    rw [Fintype.sum_prod_type] at hh
    simpa only [a, Fintype.sum_bool, Nat.add_comm] using hh
  rw [ho, Finset.sum_add_distrib]
  let flag (z : W) : ℕ := if z = w then 1 else 0
  change 1 + ((∑ z, flag z) + ∑ z, flag (s z)) = 3
  rw [Equiv.sum_comp s flag]
  simp [flag]

private theorem balance_reindex {V E V' E' : Type} [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V'] (iv : V ≃ V') (ie : E ≃ E') (t h : E → V)
    (f : E' → Field) (v : V) :
    balance (iv ∘ t ∘ ie.symm) (iv ∘ h ∘ ie.symm) f (iv v) =
      balance t h (f ∘ ie) v := by
  unfold balance
  rw [← ie.sum_comp]
  simp

private theorem degree_reindex {V E V' E' : Type} [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V'] (iv : V ≃ V') (ie : E ≃ E') (t h : E → V)
    (v : V) : degree (iv ∘ t ∘ ie.symm) (iv ∘ h ∘ ie.symm) (iv v) = degree t h v := by
  rw [degree_sum, degree_sum, ← ie.sum_comp]
  simp

private theorem noSingle_reindex {V E V' E' : Type} (iv : V ≃ V') (ie : E ≃ E')
    (t h : E → V) (ok : NoSingle t h) :
    NoSingle (iv ∘ t ∘ ie.symm) (iv ∘ h ∘ ie.symm) := by
  intro P d others
  have hh := ok (P ∘ iv) (ie.symm d) (fun e he => by
    have hne : ie e ≠ d := fun eq => he (by simpa using congrArg ie.symm eq)
    simpa using others (ie e) hne)
  exact hh

end FiveFlowCubic

open FiveFlowCubic

private theorem cubicReduction : (by
  classical
  let K : Type := ZMod 5
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Circ (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) : Prop :=
    ∀ v : V, BI V E t h f v = (0 : K)
  let Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → K, Circ V E t h f ∧ ∀ e : E, f e ≠ (0 : K)
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, (Cut V E t h S).card ≠ 1
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
  let Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Reach (V E : Type) (t h : E → V) (p q : E → Prop) : V → V → Prop :=
    Relation.ReflTransGen (Arc V E t h p q)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Reach V E t h (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d)
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    Alt V E t h → ¬ Full V E t h →
    ∃ (n m : ℕ) (t' h' : Fin m → Fin n),
      Closed (Fin n) (Fin m) t' h' ∧ Cubic (Fin n) (Fin m) t' h' ∧ ¬ Full (Fin n) (Fin m) t' h') := by
  classical
  dsimp only
  intro V E _ _ _ _ t h walks noFlow
  -- The two ends of every edge occupy distinct positions, including for loops.
  let endpoint (z : E × Bool) : V := if z.2 then h z.1 else t z.1
  let n (v : V) := Fintype.card {z : E × Bool // endpoint z = v}
  let W := Σ v : V, Fin (n v)
  let port : E × Bool ≃ W :=
    (Equiv.sigmaFiberEquiv endpoint).symm.trans
      (Equiv.sigmaCongrRight (fun v => Fintype.equivFin {z : E × Bool // endpoint z = v}))
  have hport (z : E × Bool) : (port z).1 = endpoint z := rfl
  let a (e : E) : W := port (e, false)
  let b (e : E) : W := port (e, true)
  have ha (e : E) : (a e).1 = t e := hport (e, false)
  have hb (e : E) : (b e).1 = h e := hport (e, true)
  let T : E ⊕ W → W := Sum.elim a id
  let H : E ⊕ W → W := Sum.elim b (spin n)
  let iv := Fintype.equivFin W
  let ie := Fintype.equivFin (E ⊕ W)
  let t' := iv ∘ T ∘ ie.symm
  let h' := iv ∘ H ∘ ie.symm
  have good : NoSingle T H := expand_closed n a b t h ha hb (noSingle_of_walks t h walks)
  refine ⟨Fintype.card W, Fintype.card (E ⊕ W), t', h', ?_, ?_, ?_⟩
  · exact closed_of_noSingle t' h' (noSingle_reindex iv ie T H good)
  · intro v
    obtain ⟨w, rfl⟩ := iv.surjective v
    change degree t' h' (iv w) = 3
    rw [degree_reindex iv ie T H]
    exact expand_degree port (spin n) w
  · rintro ⟨f, hf, hn⟩
    apply noFlow
    refine ⟨fun e => f (ie (Sum.inl e)), ?_, fun e => hn _⟩
    intro v
    have hf' (w : W) : balance T H (f ∘ ie) w = 0 :=
      (balance_reindex iv ie T H f w).symm.trans (hf (iv w))
    have result := collapse_balance (fun w : W => w.1) a b (spin n)
      (fun _ => rfl) (f ∘ ie) hf' v
    change balance t h (fun e => f (ie (Sum.inl e))) v = 0
    simpa only [Function.comp_apply, ha, hb, balance] using result

private theorem integerLift : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let IntGood : (E → V) → (E → V) → (E → ℤ) → Prop := fun t h f => (∀ e, 1 ≤ |f e| ∧ |f e| ≤ 4) ∧ ∀ v, ZI t h f v = 0
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    (Full t h → ∃ r, IntGood t h r)) := by
  classical
  intro V E _ _ _ _ t h K ZI BI IntGood Circ Full
  have red (r : E → ℤ) (v : V) :
      BI t h (fun e => (r e : K)) v = ((ZI t h r v : ℤ) : K) := by
    simp only [BI, ZI, Int.cast_sum, Int.cast_sub, apply_ite Int.cast, Int.cast_zero]
  rintro ⟨f, hf, hn⟩
  let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
  let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
  have push (w : E → ℤ) (d : E) (s : ℤ) (v : V) :
      ZI t h (fun e => w e + if e = d then s else 0) v =
      ZI t h w v + ((if t d = v then s else 0) - (if h d = v then s else 0)) := by
    let F (e : E) (u : ℤ) := (if t e = v then u else 0) - (if h e = v then u else 0)
    calc
      _ = ∑ e, (F e (w e) + if e = d then F e s else 0) := by
        refine Finset.sum_congr rfl ?_
        intro e _
        by_cases he : e = d
        · subst e
          by_cases ht : t d = v <;> by_cases hh : h d = v <;> simp [F, ht, hh]
          ring
        · simp [F, he]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have path (p q : E → Prop) (x y : V) (hr : Reach p q x y) :
      ∃ w, Path p q x y w ∧ ∀ e, w e ≠ 0 → t e ≠ h e := by
    let Good (S : Finset V) := ∀ v ∈ S, ∃ w, Path p q x v w ∧
      ∀ e, w e ≠ 0 → t e ∈ S ∧ h e ∈ S ∧ t e ≠ h e
    have grow (v : V) (hv : Reach p q x v) : ∃ S, Good S ∧ v ∈ S := by
      induction hv with
      | refl =>
        refine ⟨{x}, ?_, Finset.mem_singleton_self _⟩
        intro u hu
        have hux := Finset.mem_singleton.mp hu
        subst u
        refine ⟨fun _ => 0, ⟨fun _ => Or.inl rfl, ?_⟩, ?_⟩
        · intro v
          simp [ZI]
        · simp
      | @tail u v _ huv ih =>
        obtain ⟨S, hg, hu⟩ := ih
        by_cases hv : v ∈ S
        · exact ⟨S, hg, hv⟩
        refine ⟨insert v S, ?_, Finset.mem_insert_self _ _⟩
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · obtain ⟨w, ⟨hw, hc⟩, hs⟩ := hg u hu
          obtain ⟨d, hd⟩ := huv
          have hsp : ∃ s : ℤ, (s = 1 ∧ p d ∧ t d = u ∧ h d = a) ∨
              (s = -1 ∧ q d ∧ h d = u ∧ t d = a) := by
            rcases hd with hd | hd
            · exact ⟨1, Or.inl ⟨rfl, hd⟩⟩
            · exact ⟨-1, Or.inr ⟨rfl, hd⟩⟩
          obtain ⟨s, hs'⟩ := hsp
          have hwd : w d = 0 := by
            by_contra hn
            obtain ⟨hm, hn', _⟩ := hs d hn
            rcases hs' with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
            · exact hv (he ▸ hn')
            · exact hv (he ▸ hm)
          refine ⟨fun e => w e + if e = d then s else 0, ⟨?_, ?_⟩, ?_⟩
          · intro e
            by_cases he : e = d
            · subst e
              simp only [ite_true, hwd, zero_add]
              rcases hs' with ⟨hs1, h1, _, _⟩ | ⟨hs1, h1, _, _⟩
              · exact Or.inr (Or.inl ⟨hs1, h1⟩)
              · exact Or.inr (Or.inr ⟨hs1, h1⟩)
            · simpa [he] using hw e
          · intro j
            rw [push, hc]
            rcases hs' with ⟨rfl, _, h1, h2⟩ | ⟨rfl, _, h1, h2⟩
            · rw [h1, h2]
              ring
            · rw [h1, h2]
              split_ifs <;> ring
          · intro e he
            by_cases he' : e = d
            · subst e
              have hua : u ≠ a := fun eq => hv (eq ▸ hu)
              rcases hs' with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
              · rw [h1, h2]
                exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _, hua⟩
              · rw [h1, h2]
                exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, hua.symm⟩
            · obtain ⟨ht, hh, hne⟩ := hs e (by simpa [he'] using he)
              exact ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_of_mem hh, hne⟩
        · obtain ⟨w, hw, hs⟩ := hg a ha
          refine ⟨w, hw, ?_⟩
          intro e he
          obtain ⟨ht, hh, hne⟩ := hs e he
          exact ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_of_mem hh, hne⟩
    obtain ⟨S, hg, hy⟩ := grow y hr
    obtain ⟨w, hw, hs⟩ := hg y hy
    exact ⟨w, hw, fun e he => (hs e he).2.2⟩
  have cut (r : E → ℤ) (S : Finset V) :
      (∑ v ∈ S, ZI t h r v) = ∑ e, ((if t e ∈ S then r e else 0)
        - (if h e ∈ S then r e else 0)) := by
    unfold ZI
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have cutneg (r : E → ℤ) (p q : E → Prop) (x : V)
      (hp : ∀ e, 0 < r e → p e) (hq : ∀ e, r e < 0 → q e) :
      (∑ v ∈ Finset.univ.filter (Reach p q x), ZI t h r v) ≤ 0 := by
    let S := Finset.univ.filter (Reach p q x)
    rw [cut]
    apply Finset.sum_nonpos
    intro e _
    change (if t e ∈ S then r e else 0) - (if h e ∈ S then r e else 0) ≤ 0
    by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S
    · simp [h1, h2]
    · simp only [h1, h2, ite_true, ite_false, sub_zero]
      by_contra! he
      have ht : Reach p q x (t e) := (Finset.mem_filter.mp h1).2
      exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail ht ⟨e, Or.inl ⟨hp e he, rfl, rfl⟩⟩⟩)
    · simp only [h1, h2, ite_true, ite_false, zero_sub, neg_nonpos]
      by_contra! he
      have hh : Reach p q x (h e) := (Finset.mem_filter.mp h2).2
      exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail hh ⟨e, Or.inr ⟨hq e he, rfl, rfl⟩⟩⟩)
    · simp [h1, h2]
  let Good (r : E → ℤ) := ∀ e, (1 ≤ |r e| ∧ |r e| ≤ 4) ∧ (r e : K) = f e
  let Cost (r : E → ℤ) := ∑ v, (ZI t h r v).toNat
  have exists_good : ∃ n : ℕ, ∃ r, Good r ∧ Cost r = n := by
    let r (e : E) : ℤ := ((f e).val : ℤ)
    refine ⟨Cost r, r, ?_, rfl⟩
    intro e
    have hu : (f e).val < 5 := (f e).val_lt
    have hl : 0 < (f e).val := ZMod.val_pos.mpr (hn e)
    refine ⟨?_, ?_⟩
    · unfold r
      rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ ↑(f e).val)]
      omega
    · unfold r
      rw [Int.cast_natCast]
      exact ZMod.natCast_zmod_val (f e)
  obtain ⟨r, hr, he⟩ := Nat.find_spec exists_good
  have hd (v : V) : (5 : ℤ) ∣ ZI t h r v := by
    have hred : (fun e => (r e : K)) = f := funext fun e => (hr e).2
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    rw [← red, hred]
    exact hf v
  have le (x : V) : ZI t h r x ≤ 0 := by
    by_contra! hx
    let p (e : E) := 0 < r e
    let q (e : E) := r e < 0
    let S := Finset.univ.filter (Reach p q x)
    have hs : (∑ v ∈ S, ZI t h r v) ≤ 0 :=
      cutneg r p q x (fun _ a => a) (fun _ a => a)
    have hxs : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hex : ∃ y ∈ S, ZI t h r y < 0 := by
      by_contra! h
      exact hs.not_gt (Finset.sum_pos' h ⟨x, hxs, hx⟩)
    obtain ⟨y, hy, hneg⟩ := hex
    have hxy : x ≠ y := fun e => hx.not_ge ((e.symm ▸ hneg).le)
    obtain ⟨w, ⟨hw, hwc⟩, _⟩ := path p q x y (Finset.mem_filter.mp hy).2
    let z (e : E) := r e - 5 * w e
    have hz : Good z := by
      intro e
      obtain ⟨⟨lo, hi⟩, hmod⟩ := hr e
      refine ⟨?_, ?_⟩
      · unfold z
        rcases hw e with he | ⟨he, hp⟩ | ⟨he, hq⟩
        · simpa [he] using And.intro lo hi
        · change 0 < r e at hp
          rw [abs_of_pos hp] at hi
          rw [abs_of_neg (by omega : r e - 5 * w e < 0)]
          omega
        · change r e < 0 at hq
          rw [abs_of_neg hq] at hi
          rw [abs_of_pos (by omega : 0 < r e - 5 * w e)]
          omega
      · have h5 : (5 : ZMod 5) = 0 := by decide
        simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, h5, zero_mul, sub_zero, hmod]
    have hchg (v : V) : ZI t h z v = ZI t h r v - 5 * ZI t h w v := by
      unfold ZI
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro e _
      by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [z, ht, hh]
      ring
    have hdec : Cost z < Cost r := by
      have hn5 := hd y
      have hp5 := hd x
      apply Finset.sum_lt_sum
      · intro v _
        rw [hchg, hwc]
        by_cases e1 : x = v
        · subst v
          simp only [ite_true, ite_eq_right (Ne.symm hxy)]
          omega
        by_cases e2 : y = v
        · subst v
          simp only [ite_true, ite_eq_right e1]
          omega
        simp [e1, e2]
      · refine ⟨x, Finset.mem_univ _, ?_⟩
        rw [hchg, hwc]
        simp only [ite_true, ite_eq_right (Ne.symm hxy)]
        omega
    exact hdec.not_ge (he.symm ▸ Nat.find_min' exists_good ⟨z, hz, rfl⟩)
  refine ⟨r, fun e => (hr e).1, ?_⟩
  have ht : (∑ v, ZI t h r v) = 0 := by
    simpa using cut r Finset.univ
  intro v
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun v _ => le v)).mp ht v (Finset.mem_univ _)

theorem cyclicSeven_of_kochol (smallCut : (by
  classical
  let K : Type := ZMod 5
  let BI (n m : ℕ) (t h : Fin m → Fin n) (f : Fin m → K) (x : Fin n) : K :=
    ∑ e : Fin m, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∃ f : Fin m → K, (∀ v : Fin n, BI n m t h f v = (0 : K)) ∧ ∀ e : Fin m, f e ≠ (0 : K)
  let Cut (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun e : Fin m => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 1
  let Deg (n m : ℕ) (t h : Fin m → Fin n) (v : Fin n) : ℕ :=
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => t e = v)).card +
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => h e = v)).card
  let Cubic (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ v : Fin n, Deg n m t h v = 3
  let Circ2 (n m : ℕ) (t h : Fin m → Fin n) (g : Fin m → ZMod 2) : Prop :=
    ∀ v : Fin n, (∑ e : Fin m, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Prop :=
    ∃ g : Fin m → ZMod 2, (∃ e : Fin m, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : Fin m, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 n m t h g
  let CycConn (n m : ℕ) (k : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), HasCycle n m t h S →
      HasCycle n m t h ((Finset.univ : Finset (Fin n)) \ S) → k ≤ (Cut n m t h S).card
  let GirthGe (n m : ℕ) (k : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ g : Fin m → ZMod 2, Circ2 n m t h g → (∃ e : Fin m, g e ≠ (0 : ZMod 2)) →
      k ≤ ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => g e ≠ (0 : ZMod 2))).card
  exact ∀ (n m : ℕ) (t h : Fin m → Fin n),
    Closed n m t h → Cubic n m t h → ¬ Full n m t h →
    (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h') →
    CycConn n m 6 t h ∧ GirthGe n m 6 t h)) : (by
  classical
  let K : Type := ZMod 5
  let ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
  let IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → K, (∀ v : V, BI V E t h f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, (Cut V E t h S).card ≠ 1
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
  let Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
  let Circ2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Prop :=
    ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 V E t h g
  let CycConn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, HasCycle V E t h S →
      HasCycle V E t h ((Finset.univ : Finset V) \ S) → k ≤ (Cut V E t h S).card
  let GirthGe (V E : Type) [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      k ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  let SixCutRed : Prop :=
    ∀ (n m : ℕ) (t h : Fin m → Fin n),
      Closed (Fin n) (Fin m) t h → Cubic (Fin n) (Fin m) t h →
      CycConn (Fin n) (Fin m) 6 t h → GirthGe (Fin n) (Fin m) 6 t h →
      (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
        n' < n → Closed (Fin n') (Fin m') t' h' → Cubic (Fin n') (Fin m') t' h' →
        Full (Fin n') (Fin m') t' h') →
      (∃ S : Finset (Fin n), HasCycle (Fin n) (Fin m) t h S ∧
        HasCycle (Fin n) (Fin m) t h ((Finset.univ : Finset (Fin n)) \ S) ∧
        (Cut (Fin n) (Fin m) t h S).card = 6) →
      Full (Fin n) (Fin m) t h
  exact SixCutRed →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → CycConn V E 7 t h → GirthGe V E 7 t h → Full V E t h) →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r)) := by
  classical
  dsimp only
  intro six seven
  have allCubic (n : ℕ) : ∀ (m : ℕ) (t h : Fin m → Fin n),
      (∀ S, (FiveFlowBadCut.cut t h S).card ≠ 1) →
      (∀ v, ((Finset.univ : Finset (Fin m)).filter (fun e => t e = v)).card +
        ((Finset.univ : Finset (Fin m)).filter (fun e => h e = v)).card = 3) →
      ∃ f : Fin m → ZMod 5,
        (∀ v, (∑ e, ((if t e = v then f e else 0) - (if h e = v then f e else 0))) = 0) ∧
        ∀ e, f e ≠ 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m t h closed cubic
      by_contra nf
      obtain ⟨c6, g6⟩ := smallCut n m t h closed cubic nf (fun a b x y hab => ih a hab b x y)
      have c7 : ∀ S, FiveFlowBadCut.hasCycle t h S →
          FiveFlowBadCut.hasCycle t h (Finset.univ \ S) →
          7 ≤ (FiveFlowBadCut.cut t h S).card := by
        intro S l r
        by_contra! H
        have lo := c6 S l r
        exact nf (six n m t h closed cubic c6 g6 (fun a b x y hab => ih a hab b x y) ⟨S, l, r, by
          change 6 ≤ (FiveFlowBadCut.cut t h S).card at lo
          exact Nat.le_antisymm (Nat.le_of_lt_succ H) lo⟩)
      have hc : ∀ v, FiveFlowBadCut.degree t h (fun _ => True) v = 3 := by
        intro v
        simpa [FiveFlowBadCut.degree] using cubic v
      apply nf
      exact seven (Fin n) (Fin m) t h closed cubic c7
        (FiveFlowBadCut.cyclic_girth_seven t h hc c7 g6)
  intro V E _ _ _ _ t h walks
  apply integerLift V E t h
  by_contra noFlow
  obtain ⟨n, m, t', h', hcl, hcu, hnf⟩ := cubicReduction V E t h walks noFlow
  exact hnf (allCubic n m t' h' hcl hcu)


theorem Conjectures.FiveFlow.CyclicSevenConditionalEliminator : (by
  classical
  let K : Type := ZMod 5
  let ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
  let IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → K, (∀ v : V, BI V E t h f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, (Cut V E t h S).card ≠ 1
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
  let Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
  let Circ2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Prop :=
    ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 V E t h g
  let CycConn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, HasCycle V E t h S →
      HasCycle V E t h ((Finset.univ : Finset V) \ S) → k ≤ (Cut V E t h S).card
  let GirthGe (V E : Type) [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      k ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  let SixCutRed : Prop :=
    ∀ (n m : ℕ) (t h : Fin m → Fin n),
      Closed (Fin n) (Fin m) t h → Cubic (Fin n) (Fin m) t h →
      CycConn (Fin n) (Fin m) 6 t h → GirthGe (Fin n) (Fin m) 6 t h →
      (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
        n' < n → Closed (Fin n') (Fin m') t' h' → Cubic (Fin n') (Fin m') t' h' →
        Full (Fin n') (Fin m') t' h') →
      (∃ S : Finset (Fin n), HasCycle (Fin n) (Fin m) t h S ∧
        HasCycle (Fin n) (Fin m) t h ((Finset.univ : Finset (Fin n)) \ S) ∧
        (Cut (Fin n) (Fin m) t h S).card = 6) →
      Full (Fin n) (Fin m) t h
  exact SixCutRed →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → CycConn V E 7 t h → GirthGe V E 7 t h → Full V E t h) →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r)) := by
  exact cyclicSeven_of_kochol Conjectures.FiveFlow.KocholFiveCutReduction
