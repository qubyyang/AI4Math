import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

open Finset

namespace HgtPair

variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable (W : Finset V) (c : V → I)

private def reps (A : Finset I) :=
  W.powerset.filter fun X => X.image c = A ∧ X.card = A.card

private def sites (i : I) := W.filter fun v => c v = i

private lemma reps_empty : reps W c ∅ = {∅} := by
  ext X
  rw [mem_singleton]
  constructor
  · intro h
    exact card_eq_zero.mp ((mem_filter.mp h).2.2.trans card_empty)
  · rintro rfl
    simp [reps]

omit [DecidableEq V] in
private lemma fresh {A : Finset I} {i : I} {X : Finset V} {v : V}
    (hi : i ∉ A) (hX : X ∈ reps W c A) (hv : v ∈ sites W c i) : v ∉ X := by
  intro hx
  apply hi
  rw [← (mem_filter.mp hX).2.1]
  exact mem_image.mpr ⟨v, hx, (mem_filter.mp hv).2⟩

private lemma split_reps {A : Finset I} {i : I} (hi : i ∉ A) (g : Finset V → ℝ) :
    ∑ X ∈ reps W c (insert i A), g X =
      ∑ X ∈ reps W c A, ∑ v ∈ sites W c i, g (insert v X) := by
  symm
  rw [← sum_product' (reps W c A) (sites W c i) (fun X v => g (insert v X))]
  refine sum_bij (fun p _ => insert p.2 p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨X, v⟩ hp
    obtain ⟨hX, hv⟩ := mem_product.mp hp
    have hn : v ∉ X := fresh W c hi hX hv
    obtain ⟨hs, he, hc⟩ := mem_filter.mp hX
    obtain ⟨hw, hv'⟩ := mem_filter.mp hv
    change insert v X ∈ reps W c (insert i A)
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw (mem_powerset.mp hs)), ?_, ?_⟩
    · rw [image_insert, hv', he]
    · rw [card_insert_of_notMem hn, card_insert_of_notMem hi, hc]
  · rintro ⟨X, v⟩ hp ⟨Y, w⟩ hr he
    obtain ⟨hX, hv⟩ := mem_product.mp hp
    obtain ⟨hY, hw⟩ := mem_product.mp hr
    change insert v X = insert w Y at he
    have hvw : v = w := by
      have hm : v ∈ insert w Y := he ▸ mem_insert_self v X
      exact (mem_insert.mp hm).resolve_right (fresh W c hi hY hv)
    subst w
    have h := congrArg (fun S : Finset V => S.erase v) he
    simpa only [erase_insert (fresh W c hi hX hv), erase_insert (fresh W c hi hY hv)]
      using congrArg (fun S : Finset V => (S, v)) h
  · intro X hX
    obtain ⟨hs, he, hc⟩ := mem_filter.mp hX
    have hw := mem_powerset.mp hs
    obtain ⟨v, hv, hv'⟩ := mem_image.mp (he.symm ▸ mem_insert_self i A : i ∈ X.image c)
    have hcard : (X.erase v).card = A.card := by
      rw [card_insert_of_notMem hi] at hc
      exact Nat.add_right_cancel ((card_erase_add_one hv).trans hc)
    have hsub := erase_image_subset_image_erase c X v
    rw [he, hv', erase_insert hi] at hsub
    have him : (X.erase v).image c = A :=
      (eq_of_subset_of_card_le hsub (card_image_le.trans hcard.le)).symm
    refine ⟨(X.erase v, v), mem_product.mpr ⟨?_, mem_filter.mpr ⟨hw hv, hv'⟩⟩, insert_erase hv⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset v X).trans hw), him, hcard⟩

private lemma single_sum (z : V → ℝ) (B : Finset I) :
    (∑ Y ∈ reps W c B, ∏ v ∈ Y, z v) = ∏ i ∈ B, ∑ v ∈ sites W c i, z v := by
  induction B using Finset.induction_on with
  | empty => simp [reps_empty]
  | @insert i B hi ih =>
    rw [split_reps W c hi, prod_insert hi, ← ih, mul_sum]
    refine sum_congr rfl fun Y hY => ?_
    rw [sum_mul]
    exact sum_congr rfl fun v hv => prod_insert (fresh W c hi hY hv)

private lemma pair_sum (s : Finset V) (q z : V → ℝ) (a b : ℝ) :
    (∑ v ∈ s, ∑ w ∈ s, q v * z w * (if v = w then a else b)) =
      ((∑ v ∈ s, q v) * (∑ w ∈ s, z w) - ∑ v ∈ s, q v * z v) * b +
        (∑ v ∈ s, q v * z v) * a := by
  calc
    _ = (∑ v ∈ s, q v) * (∑ w ∈ s, z w) * b +
        (∑ v ∈ s, q v * z v) * (a - b) := by
      rw [sum_mul_sum, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      rw [sum_mul, ← sum_ite_eq_of_mem s v (fun w => q v * z w * (a - b)) hv,
        ← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      by_cases h : v = w
      · simp only [ite_eq_left h]
        ring
      · simp only [ite_eq_right h, add_zero]
    _ = _ := by ring

private noncomputable def score (q z : V → ℝ) (A B : Finset I) (f : ℕ → ℝ) :=
  ∑ X ∈ reps W c A, ∑ Y ∈ reps W c B,
    (∏ v ∈ X, q v) * (∏ v ∈ Y, z v) * f (X ∩ Y).card

private lemma score_left (q z : V → ℝ) {A B : Finset I} {i : I}
    (ha : i ∉ A) (hb : i ∉ B) (f : ℕ → ℝ) :
    score W c q z (insert i A) B f = (∑ v ∈ sites W c i, q v) * score W c q z A B f := by
  unfold score
  rw [split_reps W c ha, mul_sum]
  refine sum_congr rfl fun X hX => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun Y hY => ?_
  rw [sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [prod_insert (fresh W c ha hX hv), insert_inter_of_notMem (fresh W c hb hY hv)]
  ring

private noncomputable def advance (u d : ℝ) (f : ℕ → ℝ) (n : ℕ) := d * f n + u * f (n + 1)

private lemma score_both (q z : V → ℝ) {A B : Finset I} {i : I}
    (ha : i ∉ A) (hb : i ∉ B) (f : ℕ → ℝ) :
    score W c q z (insert i A) (insert i B) f =
      score W c q z A B (advance (∑ v ∈ sites W c i, q v * z v)
        ((∑ v ∈ sites W c i, q v) * (∑ v ∈ sites W c i, z v) -
          ∑ v ∈ sites W c i, q v * z v) f) := by
  unfold score
  rw [split_reps W c ha]
  refine sum_congr rfl fun X hX => ?_
  simp_rw [split_reps W c hb]
  rw [sum_comm]
  refine sum_congr rfl fun Y hY => ?_
  unfold advance
  rw [← pair_sum (sites W c i) q z (f ((X ∩ Y).card + 1)) (f (X ∩ Y).card), mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hvX := fresh W c ha hX hv
  have hvY := fresh W c hb hY hv
  have hwX := fresh W c ha hX hw
  rw [prod_insert hvX, prod_insert (fresh W c hb hY hw)]
  by_cases h : v = w
  · subst w
    rw [ite_eq_left rfl, ← insert_inter_distrib, card_insert_of_notMem
      (show v ∉ X ∩ Y from fun hm => hvX (mem_inter.mp hm).1)]
    ring
  · have hn : v ∉ insert w Y := fun hm => (mem_insert.mp hm).elim h hvY
    rw [ite_eq_right h, insert_inter_of_notMem hn, inter_insert_of_notMem hwX]
    ring

private noncomputable def expansion (u d : I → ℝ) (S : Finset I) (f : ℕ → ℝ) :=
  ∑ D ∈ S.powerset, (∏ i ∈ D, u i) * (∏ i ∈ S \ D, d i) * f D.card

private lemma expansion_insert (u d : I → ℝ) {S : Finset I} {i : I}
    (hi : i ∉ S) (f : ℕ → ℝ) :
    expansion u d (insert i S) f = expansion u d S (advance (u i) (d i) f) := by
  unfold expansion advance
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun D hD => ?_
  have hd : i ∉ D := fun hm => hi (mem_powerset.mp hD hm)
  have hs : i ∉ S \ D := fun hm => hi (mem_sdiff.mp hm).1
  rw [insert_sdiff_of_notMem S hd, prod_insert hs, prod_insert hd,
    insert_sdiff_insert, sdiff_insert_of_notMem hi, card_insert_of_notMem hd]
  ring

end HgtPair

open HgtPair

theorem Conjectures.Erdos.Hgt2PairedRepresentatives : (∀ (V I : Type) [DecidableEq V] [DecidableEq I] (W : Finset V) (c : V → I)
  (A B : Finset I) (q z : V → ℝ) (j : ℕ),
  let rep := fun T : Finset I =>
    W.powerset.filter fun X => X.image c = T ∧ X.card = T.card
  let Q := fun i => ∑ v ∈ W with c v = i, q v
  let Z := fun i => ∑ v ∈ W with c v = i, z v
  let U := fun i => ∑ v ∈ W with c v = i, q v*z v
  (∑ X ∈ rep A, ∑ Y ∈ rep B with (X ∩ Y).card = j,
     (∏ v ∈ X, q v)*(∏ v ∈ Y, z v)) =
    (∏ i ∈ A \ B, Q i) * (∏ i ∈ B \ A, Z i) *
      ∑ D ∈ (A ∩ B).powersetCard j, (∏ i ∈ D, U i) *
        ∏ i ∈ ((A ∩ B) \ D), (Q i * Z i - U i)) := by
  intro V I _ _ W c A B q z j rep Q Z U
  let d := fun i => Q i * Z i - U i
  have formula (a b : Finset I) (f : ℕ → ℝ) :
      score W c q z a b f =
        (∏ i ∈ a \ b, Q i) * (∏ i ∈ b \ a, Z i) * expansion U d (a ∩ b) f := by
    induction a using Finset.induction_on generalizing b f with
    | empty =>
      simp only [score, reps_empty, sum_singleton, prod_empty, one_mul, empty_inter,
        card_empty, ← sum_mul, single_sum, empty_sdiff, sdiff_empty, expansion,
        powerset_empty]
      <;> rfl
    | @insert i a ha ih =>
      by_cases hb : i ∈ b
      · have both (t : Finset I) (ht : i ∉ t) :
            score W c q z (insert i a) (insert i t) f =
              (∏ k ∈ insert i a \ insert i t, Q k) * (∏ k ∈ insert i t \ insert i a, Z k) *
                expansion U d (insert i a ∩ insert i t) f := by
          have hn : i ∉ a ∩ t := fun hm => ha (mem_inter.mp hm).1
          rw [score_both W c q z ha ht, ih, ← insert_inter_distrib,
            expansion_insert U d hn, insert_sdiff_insert, insert_sdiff_insert,
            sdiff_insert_of_notMem ha, sdiff_insert_of_notMem ht]
          <;> rfl
        simpa only [insert_erase hb] using both (b.erase i) (notMem_erase i b)
      · have hn : i ∉ a \ b := fun hm => ha (mem_sdiff.mp hm).1
        rw [score_left W c q z ha hb, ih, insert_sdiff_of_notMem a hb,
          sdiff_insert_of_notMem hb, insert_inter_of_notMem hb, prod_insert hn]
        simp only [mul_assoc]
        <;> rfl
  have h := formula A B (fun n => if n = j then 1 else 0)
  simp only [score, expansion, mul_ite, mul_one, mul_zero] at h
  rw [powersetCard_eq_filter]
  simp only [sum_filter]
  exact h
