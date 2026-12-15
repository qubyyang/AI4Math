import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace FiveFlowValuationProof

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private def inc (t h : E → V) (r : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if t e = v then r e else 0) - (if h e = v then r e else 0))

private def arc (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
  ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)

private def reach (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
  Relation.ReflTransGen (arc t h p q) x y

private def unitPath (t h : E → V) (p q : E → Prop) (x y : V) (w : E → ℤ) : Prop :=
  (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧
  ∀ v, inc t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)

omit [Fintype V] in
private theorem getPath (t h : E → V) (p q : E → Prop) (x y : V)
    (hr : reach t h p q x y) : ∃ w, unitPath t h p q x y w ∧
    ∀ e, w e ≠ 0 → t e ≠ h e := by
  classical
  have push (w : E → ℤ) (d : E) (s : ℤ) (v : V) :
      inc t h (fun e => w e + if e = d then s else 0) v =
      inc t h w v + ((if t d = v then s else 0) - (if h d = v then s else 0)) := by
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
        rfl
  -- Maintain a path to each stored vertex, using edges entirely within the stored set.
  let Good (S : Finset V) := ∀ v ∈ S, ∃ w, unitPath t h p q x v w ∧
    ∀ e, w e ≠ 0 → t e ∈ S ∧ h e ∈ S ∧ t e ≠ h e
  have grow (v : V) (hv : reach t h p q x v) : ∃ S, Good S ∧ v ∈ S := by
    induction hv with
    | refl =>
      refine ⟨{x}, ?_, Finset.mem_singleton_self _⟩
      intro u hu
      have hux := Finset.mem_singleton.mp hu
      subst u
      refine ⟨fun _ => 0, ⟨fun _ => Or.inl rfl, ?_⟩, ?_⟩
      · intro v
        simp [inc]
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

omit [Fintype V] [DecidableEq E] in
private theorem cutSum (t h : E → V) (r : E → ℤ) (S : Finset V) :
    (∑ v ∈ S, inc t h r v) = ∑ e, ((if t e ∈ S then r e else 0)
      - (if h e ∈ S then r e else 0)) := by
  unfold inc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

omit [DecidableEq E] in
open scoped Classical in
private theorem cutNonpos (t h : E → V) (r : E → ℤ) (p q : E → Prop) (x : V)
    (hp : ∀ e, 0 < r e → p e) (hq : ∀ e, r e < 0 → q e) :
    (∑ v ∈ Finset.univ.filter (reach t h p q x), inc t h r v) ≤ 0 := by
  let S := Finset.univ.filter (reach t h p q x)
  rw [cutSum]
  apply Finset.sum_nonpos
  intro e _
  change (if t e ∈ S then r e else 0) - (if h e ∈ S then r e else 0) ≤ 0
  by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S
  · simp [h1, h2]
  · simp only [h1, h2, ite_true, ite_false, sub_zero]
    by_contra! he
    have ht : reach t h p q x (t e) := (Finset.mem_filter.mp h1).2
    exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Relation.ReflTransGen.tail ht ⟨e, Or.inl ⟨hp e he, rfl, rfl⟩⟩⟩)
  · simp only [h1, h2, ite_true, ite_false, zero_sub, neg_nonpos]
    by_contra! he
    have hh : reach t h p q x (h e) := (Finset.mem_filter.mp h2).2
    exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Relation.ReflTransGen.tail hh ⟨e, Or.inr ⟨hq e he, rfl, rfl⟩⟩⟩)
  · simp [h1, h2]

private def modInc (t h : E → V) (r : E → ZMod 5) (v : V) : ZMod 5 :=
  ∑ e, ((if t e = v then r e else 0) - (if h e = v then r e else 0))

private def outCut (t h : E → V) (S : Finset V) : ℤ :=
  ∑ e, (if t e ∈ S ∧ h e ∉ S then 1 else 0)

private noncomputable def cutCard (t h : E → V) (S : Finset V) : ℤ := by
  classical
  exact (((univ : Finset E).filter (fun e => ¬ (t e ∈ S ↔ h e ∈ S))).card : ℤ)

omit [Fintype V] [DecidableEq E] in
open scoped Classical in
private theorem cutCard_sum (t h : E → V) (S : Finset V) :
    cutCard t h S = ∑ e, (if ¬ (t e ∈ S ↔ h e ∈ S) then (1 : ℤ) else 0) := by
  classical
  rw [← sum_filter]
  simp [cutCard]

omit [Fintype V] [DecidableEq E] in
open scoped Classical in
private theorem cutParts (t h : E → V) (S : Finset V) :
    cutCard t h S = outCut t h S + outCut h t S ∧
    (∑ v ∈ S, inc t h (fun _ => 1) v) = outCut t h S - outCut h t S := by
  constructor
  · rw [cutCard_sum]
    unfold outCut
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [ht, hh]
  · rw [cutSum]
    unfold outCut
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [ht, hh]

omit [Fintype V] [DecidableEq E] in
private theorem cutUpper (t h : E → V) (r : E → ℤ) (c : ℤ)
    (hr : ∀ e, 0 ≤ r e ∧ r e ≤ c) (S : Finset V) :
    (∑ v ∈ S, inc t h r v) ≤ c * outCut t h S := by
  rw [cutSum, outCut, mul_sum]
  apply sum_le_sum
  intro e _
  obtain ⟨lo, hi⟩ := hr e
  by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;>
    simp [ht, hh, hi, lo]

omit [Fintype V] [DecidableEq E] in
private theorem incPlus (t h : E → V) (r w : E → ℤ) (v : V) :
    inc t h (fun e => r e + w e) v = inc t h r v + inc t h w v := by
  unfold inc
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh]
  ring

omit [DecidableEq E] in
private theorem totalInc (t h : E → V) (r : E → ℤ) :
    (∑ v, inc t h r v) = 0 := by
  simpa using cutSum t h r univ

private theorem feasible (t h : E → V) (b : V → ℤ) (c : ℤ) (hc : 0 ≤ c)
    (htot : (∑ v, b v) = 0)
    (hcut : ∀ S : Finset V, (∑ v ∈ S, b v) ≤ c * outCut t h S) :
    ∃ r : E → ℤ, (∀ e, 0 ≤ r e ∧ r e ≤ c) ∧ ∀ v, inc t h r v = b v := by
  classical
  let Good (r : E → ℤ) := ∀ e, 0 ≤ r e ∧ r e ≤ c
  let err (r : E → ℤ) (v : V) := b v - inc t h r v
  let cost (r : E → ℤ) := ∑ v, (err r v).toNat
  have hex : ∃ n : ℕ, ∃ r, Good r ∧ cost r = n :=
    ⟨cost (fun _ => 0), fun _ => 0, fun _ => ⟨le_rfl, hc⟩, rfl⟩
  obtain ⟨r, hr, hrmin⟩ := Nat.find_spec hex
  have hle (x : V) : err r x ≤ 0 := by
    by_contra! hx
    let p (e : E) := r e < c
    let q (e : E) := 0 < r e
    let S := univ.filter (reach t h p q x)
    have mem (v : V) : v ∈ S ↔ reach t h p q x v := by simp [S]
    have hxS : x ∈ S := (mem x).2 Relation.ReflTransGen.refl
    -- Every arc leaving the reachable set is saturated in that direction.
    have hsat : (∑ v ∈ S, inc t h r v) = c * outCut t h S := by
      rw [cutSum, outCut, mul_sum]
      apply sum_congr rfl
      intro e _
      obtain ⟨lo, hi⟩ := hr e
      by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S
      · simp [ht, hh]
      · have hs : ¬ p e := fun hp =>
          hh ((mem _).2 (Relation.ReflTransGen.tail ((mem _).1 ht)
            ⟨e, Or.inl ⟨hp, rfl, rfl⟩⟩))
        have he : r e = c := by
          change ¬ r e < c at hs
          omega
        simp [ht, hh, he]
      · have hs : ¬ q e := fun hq =>
          ht ((mem _).2 (Relation.ReflTransGen.tail ((mem _).1 hh)
            ⟨e, Or.inr ⟨hq, rfl, rfl⟩⟩))
        have he : r e = 0 := by
          change ¬ 0 < r e at hs
          omega
        simp [ht, hh, he]
      · simp [ht, hh]
    have hs : (∑ v ∈ S, err r v) ≤ 0 := by
      unfold err
      rw [sum_sub_distrib, hsat]
      exact sub_nonpos.mpr (hcut S)
    have hyex : ∃ y ∈ S, err r y < 0 := by
      by_contra! hall
      exact hs.not_gt (sum_pos' hall ⟨x, hxS, hx⟩)
    obtain ⟨y, hy, hyn⟩ := hyex
    have hxy : x ≠ y := by
      intro he
      subst y
      omega
    obtain ⟨w, ⟨hw, hwb⟩, _⟩ := getPath t h p q x y ((mem y).1 hy)
    let z (e : E) := r e + w e
    have hz : Good z := by
      intro e
      obtain ⟨lo, hi⟩ := hr e
      unfold z
      rcases hw e with he | ⟨he, hp⟩ | ⟨he, hq⟩
      · omega
      · change r e < c at hp
        omega
      · change 0 < r e at hq
        omega
    have hchg (v : V) : err z v = err r v -
        ((if x = v then 1 else 0) - (if y = v then 1 else 0)) := by
      simp only [err, z, incPlus, hwb]
      ring
    have hdec : cost z < cost r := by
      apply sum_lt_sum
      · intro v _
        rw [hchg]
        by_cases hvx : x = v
        · subst v
          simp only [ite_true, ite_eq_right (Ne.symm hxy)]
          omega
        by_cases hvy : y = v
        · subst v
          simp only [ite_true, ite_eq_right hvx]
          omega
        simp [hvx, hvy]
      · refine ⟨x, mem_univ _, ?_⟩
        rw [hchg]
        simp only [ite_true, ite_eq_right (Ne.symm hxy)]
        omega
    exact hdec.not_ge (hrmin.symm ▸ Nat.find_min' hex ⟨z, hz, rfl⟩)
  have hzero : (∑ v, err r v) = 0 := by
    simp only [err, sum_sub_distrib, htot, totalInc, sub_zero]
  refine ⟨r, hr, fun v => ?_⟩
  have hv := (sum_eq_zero_iff_of_nonpos (fun v _ => hle v)).mp hzero v (mem_univ _)
  exact (sub_eq_zero.mp hv).symm

private def tails (t : E → V) (v : V) : Finset E :=
  univ.filter (fun e => t e = v)

private def degree (t h : E → V) (v : V) : ℤ :=
  ((tails t v).card : ℤ) + ((tails h v).card : ℤ)

omit [Fintype V] [DecidableEq E] in
private theorem incTails (t h : E → V) (r : E → ℤ) (v : V) :
    inc t h r v = (∑ e ∈ tails t v, r e) - (∑ e ∈ tails h v, r e) := by
  simp [inc, tails, sum_sub_distrib, sum_filter]

omit [Fintype V] [DecidableEq E] in
private theorem incOne (t h : E → V) (v : V) :
    inc t h (fun _ => 1) v = 2 * ((tails t v).card : ℤ) - degree t h v := by
  rw [incTails]
  simp [degree]
  ring

omit [Fintype V] [DecidableEq E] in
private theorem tailsPositive (t h : E → V) (r : E → ℤ) (v : V)
    (hr : ∀ e, 1 ≤ r e) (hb : inc t h r v = 0) (hd : degree t h v = 3) :
    inc t h (fun _ => 1) v = 1 ∨ inc t h (fun _ => 1) v = -1 := by
  have lower (u : E → V) : ((tails u v).card : ℤ) ≤ ∑ e ∈ tails u v, r e := by
    calc
      _ = ∑ _e ∈ tails u v, (1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum (fun e _ => hr e)
  have empty (u : E → V) (he : (tails u v).card = 0) :
      (∑ e ∈ tails u v, r e) = 0 := by
    rw [card_eq_zero.mp he, sum_empty]
  rw [incTails, sub_eq_zero] at hb
  have ht := lower t
  have hh := lower h
  have ht' : (tails t v).card ≠ 0 := fun he => by
    rw [empty t he] at hb
    unfold degree at hd
    omega
  have hh' : (tails h v).card ≠ 0 := fun he => by
    rw [empty h he] at hb
    unfold degree at hd
    omega
  rw [incOne, hd]
  unfold degree at hd
  omega

private def swapped (t h : E → V) (P : E → Prop) [DecidablePred P] (e : E) : V :=
  if P e then h e else t e

omit [Fintype V] [DecidableEq E] in
private theorem swapDegree (t h : E → V) (P : E → Prop) [DecidablePred P] (v : V) :
    degree (swapped t h P) (swapped h t P) v = degree t h v := by
  have form (u : E → V) : ((tails u v).card : ℤ) =
      ∑ e, (if u e = v then 1 else 0) := by simp [tails]
  simp only [degree, form, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : P e
  · simp [swapped, he, add_comm]
  · simp [swapped, he]

omit [Fintype V] [DecidableEq E] in
private theorem swapCut (t h : E → V) (P : E → Prop) [DecidablePred P] (S : Finset V) :
    cutCard (swapped t h P) (swapped h t P) S = cutCard t h S := by
  simp only [cutCard_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : P e
  · simp [swapped, he, iff_comm]
  · simp [swapped, he]

omit [Fintype V] [DecidableEq E] in
private theorem swapInc (t h : E → V) (P : E → Prop) [DecidablePred P]
    (r : E → ℤ) (v : V) :
    inc (swapped t h P) (swapped h t P) r v =
      inc t h (fun e => if P e then -r e else r e) v := by
  unfold inc
  apply sum_congr rfl
  intro e _
  by_cases he : P e
  · by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [swapped, he, ht, hh]
  · simp [swapped, he]

omit [Fintype V] [DecidableEq E] in
private theorem swapOne (t h : E → V) (j : E → ℤ) (hj : ∀ e, 0 ≤ j e ∧ j e ≤ 1)
    (v : V) :
    inc (swapped t h (fun e => j e = 1)) (swapped h t (fun e => j e = 1))
        (fun _ => 1) v =
      inc t h (fun _ => 1) v - 2 * inc t h j v := by
  rw [swapInc]
  unfold inc
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  obtain ⟨lo, hi⟩ := hj e
  have h01 : j e = 0 ∨ j e = 1 := by omega
  rcases h01 with he | he <;>
    by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [he, ht, hh]

private def sign (A : Finset V) (v : V) : ℤ := if v ∈ A then 1 else -1

omit [Fintype V] [DecidableEq E] in
private theorem castFlow (t h : E → V) (r : E → ℤ)
    (hr : ∀ e, 1 ≤ |r e| ∧ |r e| ≤ 4) (hb : ∀ v, inc t h r v = 0) :
    ∃ f : E → ZMod 5, (∀ v, modInc t h f v = 0) ∧ ∀ e, f e ≠ 0 := by
  refine ⟨fun e => (r e : ZMod 5), ?_, ?_⟩
  · intro v
    have he : modInc t h (fun e => (r e : ZMod 5)) v = (inc t h r v : ZMod 5) := by
      simp only [modInc, inc, Int.cast_sum, Int.cast_sub, apply_ite Int.cast, Int.cast_zero]
    simp [he, hb v]
  · intro e he
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (r e) 5).mp he
    obtain ⟨lo, hi⟩ := hr e
    by_cases hp : 0 ≤ r e
    · rw [abs_of_nonneg hp] at lo hi
      omega
    · rw [abs_of_neg (lt_of_not_ge hp)] at lo hi
      omega

private theorem sufficient (t h : E → V) (A : Finset V)
    (hd : ∀ v, degree t h v = 3)
    (hA : ∀ X : Finset V, 5 * |∑ v ∈ X, sign A v| ≤ 3 * cutCard t h X) :
    ∃ r : E → ℤ, (∀ e, 1 ≤ |r e| ∧ |r e| ≤ 4) ∧ ∀ v, inc t h r v = 0 := by
  have hbounds (X : Finset V) :
      5 * (∑ v ∈ X, sign A v) ≤ 3 * cutCard t h X ∧
      -(5 * (∑ v ∈ X, sign A v)) ≤ 3 * cutCard t h X := by
    have hh := hA X
    by_cases hx : 0 ≤ ∑ v ∈ X, sign A v
    · rw [abs_of_nonneg hx] at hh
      omega
    · rw [abs_of_neg (lt_of_not_ge hx)] at hh
      omega
  have htot : (∑ v, sign A v) = 0 := by
    have hu : cutCard t h univ = 0 := by simp [cutCard_sum]
    obtain ⟨hp, hn⟩ := hbounds univ
    omega
  -- Reversing one outgoing edge lowers the imbalance at its tail by two.
  let target (v : V) : ℤ := ((tails t v).card : ℤ) - (if v ∈ A then 2 else 1)
  have ht (v : V) : 2 * target v = inc t h (fun _ => 1) v - sign A v := by
    rw [incOne, hd]
    by_cases hm : v ∈ A <;> simp [target, sign, hm] <;> omega
  have hts (X : Finset V) : 2 * (∑ v ∈ X, target v) =
      (∑ v ∈ X, inc t h (fun _ => 1) v) - (∑ v ∈ X, sign A v) := by
    simp only [mul_sum, ht, sum_sub_distrib]
  have ht0 : (∑ v, target v) = 0 := by
    have he := hts univ
    rw [totalInc, htot] at he
    omega
  have htc (X : Finset V) : (∑ v ∈ X, target v) ≤ 1 * outCut t h X := by
    obtain ⟨hcard, hbal⟩ := cutParts t h X
    have he := hts X
    have hn := (hbounds X).2
    have hp := (hbounds X).1
    omega
  obtain ⟨j, hj, hjb⟩ := feasible t h target 1 (by decide) ht0 htc
  let P (e : E) := j e = 1
  let u := swapped t h P
  let w := swapped h t P
  have hsign (v : V) : inc u w (fun _ => 1) v = sign A v := by
    change inc (swapped t h (fun e => j e = 1)) (swapped h t (fun e => j e = 1))
      (fun _ => 1) v = _
    rw [swapOne t h j hj, hjb]
    have he := ht v
    omega
  have hn0 : (∑ v, -sign A v) = 0 := by simp [sum_neg_distrib, htot]
  have hnc (X : Finset V) : (∑ v ∈ X, -sign A v) ≤ 3 * outCut u w X := by
    obtain ⟨hcard, hbal⟩ := cutParts u w X
    have hswap : cutCard u w X = cutCard t h X := swapCut t h P X
    have hn := (hbounds X).2
    simp only [hsign] at hbal
    rw [sum_neg_distrib]
    omega
  -- Add a unit on each edge after solving for the remaining capacity of three.
  obtain ⟨z, hz, hzb⟩ := feasible u w (fun v => -sign A v) 3 (by decide) hn0 hnc
  let a (e : E) := 1 + z e
  refine ⟨fun e => if P e then -a e else a e, ?_, ?_⟩
  · intro e
    obtain ⟨lo, hi⟩ := hz e
    have ha : 0 ≤ a e := by dsimp [a]; omega
    by_cases he : P e <;> simp [he, abs_of_nonneg ha] <;> dsimp [a] <;> omega
  · intro v
    rw [← swapInc t h P a]
    change inc u w (fun e => 1 + z e) v = 0
    rw [incPlus, hsign, hzb, add_neg_cancel]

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

private def coloredDegree (t h : E → V) (P : E → Prop) [DecidablePred P] (v : V) : ℕ :=
  (univ.filter fun e => P e ∧ t e = v).card +
    (univ.filter fun e => P e ∧ h e = v).card

omit [Fintype V] [DecidableEq E] in
private theorem coloredDegree_sum {R : Type} [AddCommMonoidWithOne R]
    (t h : E → V) (P : E → Prop) [DecidablePred P] (v : V) :
    ((coloredDegree t h P v : ℕ) : R) =
    ∑ e : E, ((if t e = v then (if P e then 1 else 0) else 0) +
      (if h e = v then (if P e then 1 else 0) else 0)) := by
  simp only [coloredDegree, Nat.cast_add, Finset.sum_add_distrib, ← Finset.sum_boole]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;>
    split_ifs <;> simp_all

omit [Fintype V] [DecidableEq E] in
private theorem coloredDegree_card (t h : E → V)
    (cubic : ∀ v, coloredDegree t h (fun _ => True) v = 3) (U : Finset V) :
    3 * U.card = 2 * (inside t h U).card + (cut t h U).card := by
  calc
    3 * U.card = ∑ v ∈ U, coloredDegree t h (fun _ => True) v := by
      simp [cubic, Nat.mul_comm]
    _ = ∑ e : E, ((if t e ∈ U then 1 else 0) + (if h e ∈ U then 1 else 0)) := by
      rw [← incidence t h U (fun _ _ => (1 : ℕ))]
      exact Finset.sum_congr rfl (fun v _ => by
        simpa using coloredDegree_sum (R := ℕ) t h (fun _ => True) v)
    _ = 2 * (inside t h U).card + (cut t h U).card := by
      rw [show (inside t h U).card = ∑ e : E, if t e ∈ U ∧ h e ∈ U then 1 else 0 by
        simp [inside], show (cut t h U).card = ∑ e : E, if ¬ (t e ∈ U ↔ h e ∈ U) then 1 else 0 by
        exact Finset.natCast_card_filter _ _, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases ht : t e ∈ U <;> by_cases hh : h e ∈ U <;> simp [ht, hh]

omit [Fintype V] [DecidableEq E] in
private theorem balance (t h : E → V) (P : E → Prop) [DecidablePred P]
    (A U : Finset V) (cross : ∀ e, P e → ¬ (t e ∈ A ↔ h e ∈ A)) :
    |∑ v ∈ U, sign A v * (coloredDegree t h P v : ℤ)| ≤
      ((cut t h U).filter P).card := by
  classical
  let term (e : E) : ℤ :=
    (if t e ∈ U then (if P e then sign A (t e) else 0) else 0) +
    (if h e ∈ U then (if P e then sign A (h e) else 0) else 0)
  have eq : (∑ v ∈ U, sign A v * (coloredDegree t h P v : ℤ)) = ∑ e : E, term e := by
    rw [← incidence t h U (fun v e => if P e then sign A v else 0)]
    apply Finset.sum_congr rfl
    intro v _
    rw [coloredDegree_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases ht : t e = v <;> by_cases hh : h e = v <;>
      by_cases hp : P e <;> simp [ht, hh, hp, mul_two]
  have terms (e : E) : |term e| =
      if e ∈ (cut t h U).filter P then 1 else 0 := by
    by_cases hp : P e
    · have opp : sign A (t e) + sign A (h e) = 0 := by
        have hc := cross e hp
        by_cases ht : t e ∈ A <;> by_cases hh : h e ∈ A <;>
          simp_all [sign]
      have mag (v : V) : |sign A v| = 1 := by
        by_cases hv : v ∈ A <;> simp [sign, hv]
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
private theorem coloredDegree_mono (t h : E → V) (P Q : E → Prop)
    [DecidablePred P] [DecidablePred Q] (hpq : ∀ e, P e → Q e) (v : V) :
    coloredDegree t h P v ≤ coloredDegree t h Q v := by
  unfold coloredDegree
  have mono (u : E → V) :
      (univ.filter fun e => P e ∧ u e = v).card ≤
        (univ.filter fun e => Q e ∧ u e = v).card := by
    apply card_le_card
    intro e he
    obtain ⟨_, hp, hu⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, hpq e hp, hu⟩
  have ht := mono t
  have hh := mono h
  omega

private def boundaryTwo (t h : E → V) (g : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, ((if t e = v then g e else 0) + (if h e = v then g e else 0))

-- Record the parity of the traversals of each edge and the two endpoints of the walk.
omit [Fintype V] in
private theorem walkParity (t h : E → V) (P : E → Prop) (G : SimpleGraph V)
    (lift : ∀ {x y}, G.Adj x y →
      ∃ e, P e ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)))
    {x y : V} (w : G.Walk x y) :
    ∃ g : E → ZMod 2, (∀ e, g e ≠ 0 → P e) ∧
      (∑ e, g e) = (w.length : ZMod 2) ∧
      ∀ v, boundaryTwo t h g v = (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  classical
  have twice (a : ZMod 2) : a + a = 0 := by
    rw [← two_mul]
    exact zero_mul a
  induction w with
  | nil =>
    exact ⟨fun _ => 0, by simp, by simp, fun v => by simp [boundaryTwo, twice]⟩
  | @cons a b d hab w ih =>
    obtain ⟨g, hg, hlen, hbd⟩ := ih
    obtain ⟨e, he, hend⟩ := lift hab
    let step (f : E) : ZMod 2 := if f = e then 1 else 0
    refine ⟨fun f => step f + g f, ?_, ?_, ?_⟩
    · intro f hf
      by_cases hfe : f = e
      · simpa [hfe] using he
      · exact hg f (by simpa [step, hfe] using hf)
    · rw [sum_add_distrib, hlen, SimpleGraph.Walk.length_cons, Nat.cast_add]
      simp [step, add_comm]
    · intro v
      have hstep : boundaryTwo t h step v =
          (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
        have pick (u : E → V) :
            (∑ f, if u f = v then step f else 0) = if u e = v then 1 else 0 := by
          rw [sum_eq_single e]
          · simp [step]
          · intro f _ hf
            simp [step, hf]
          · simp
        rw [boundaryTwo, sum_add_distrib, pick t, pick h]
        rcases hend with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [ht, hh, add_comm]
      have hadd : boundaryTwo t h (fun f => step f + g f) v =
          boundaryTwo t h step v + boundaryTwo t h g v := by
        unfold boundaryTwo
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro f _
        by_cases ht : t f = v <;> by_cases hh : h f = v <;> simp [ht, hh]; abel
      rw [hadd, hstep, hbd]
      rw [add_assoc, ← add_assoc (if b = v then (1 : ZMod 2) else 0), twice, zero_add]

omit [DecidableEq E] in
private theorem totalColoredDegree (t h : E → V) (P : E → Prop) [DecidablePred P] :
    (∑ v, coloredDegree t h P v) = 2 * (univ.filter P).card := by
  calc
    _ = ∑ v : V, ∑ e : E, ((if t e = v then (if P e then 1 else 0) else 0) +
        (if h e = v then (if P e then 1 else 0) else 0)) :=
      sum_congr rfl fun v _ => coloredDegree_sum (R := ℕ) t h P v
    _ = _ := by
      rw [incidence t h univ (fun _ e => if P e then (1 : ℕ) else 0)]
      simp only [mem_univ, ite_true, sum_add_distrib, sum_boole, Nat.cast_id, two_mul]

-- A trace of boundary zero uses an equal number of edges of each matching with odd parity.
omit [DecidableEq E] in
private theorem evenTrace (t h : E → V) (c : E → Fin 4)
    (hd : ∀ i : Fin 4, (i = 1 ∨ i = 2) → ∀ v, coloredDegree t h (fun e => c e = i) v ≤ 1)
    (g : E → ZMod 2) (hg : ∀ e, g e ≠ 0 → c e = 1 ∨ c e = 2)
    (hb : ∀ v, boundaryTwo t h g v = 0) : (∑ e, g e) = 0 := by
  classical
  let P (i : Fin 4) (e : E) := g e ≠ 0 ∧ c e = i
  have split (e : E) : g e =
      (if P 1 e then 1 else 0) + (if P 2 e then 1 else 0) := by
    by_cases hz : g e = 0
    · simp [P, hz]
    · have ho : g e = 1 := by
        have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        exact (h01 _).resolve_left hz
      rcases hg e hz with hc | hc
      · simp [P, ho, hc]
      · simp [P, ho, hc]
  have deg (v : V) : coloredDegree t h (P 1) v = coloredDegree t h (P 2) v := by
    have modSum : ((coloredDegree t h (P 1) v : ℕ) : ZMod 2) +
        ((coloredDegree t h (P 2) v : ℕ) : ZMod 2) = 0 := by
      calc
        _ = boundaryTwo t h g v := by
          rw [coloredDegree_sum, coloredDegree_sum, ← sum_add_distrib, boundaryTwo]
          apply sum_congr rfl
          intro e _
          conv_rhs => rw [split e]
          by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh]; abel
        _ = 0 := hb v
    have h₁ := (coloredDegree_mono t h (P 1) _ (fun _ he => he.2) v).trans
      (hd 1 (Or.inl rfl) v)
    have h₂ := (coloredDegree_mono t h (P 2) _ (fun _ he => he.2) v).trans
      (hd 2 (Or.inr rfl) v)
    have hm := (ZMod.natCast_eq_zero_iff
      (coloredDegree t h (P 1) v + coloredDegree t h (P 2) v) 2).mp
      (by simpa only [Nat.cast_add] using modSum)
    omega
  have eq : (∑ v, coloredDegree t h (P 1) v) = ∑ v, coloredDegree t h (P 2) v :=
    sum_congr rfl (fun v _ => deg v)
  rw [totalColoredDegree, totalColoredDegree] at eq
  have hcard : (univ.filter (P 1)).card = (univ.filter (P 2)).card := by omega
  calc
    (∑ e, g e) = ∑ e, ((if P 1 e then 1 else 0) + (if P 2 e then 1 else 0)) :=
      sum_congr rfl (fun e _ => split e)
    _ = 0 := by
      rw [sum_add_distrib, sum_boole, sum_boole, hcard, ← two_mul]
      exact zero_mul _

private theorem partition (t h : E → V) (c : E → Fin 4)
    (hd : ∀ i : Fin 4, (i = 1 ∨ i = 2) → ∀ v, coloredDegree t h (fun e => c e = i) v ≤ 1) :
    ∃ A : Finset V, ∀ e, (c e = 1 ∨ c e = 2) → ¬ (t e ∈ A ↔ h e ∈ A) := by
  classical
  let P (e : E) := c e = 1 ∨ c e = 2
  have loopless (e : E) (he : P e) : t e ≠ h e := by
    intro eq
    have hle := hd (c e) he (t e)
    unfold coloredDegree at hle
    have ht : e ∈ univ.filter (fun f => c f = c e ∧ t f = t e) := by simp
    have hh : e ∈ univ.filter (fun f => c f = c e ∧ h f = t e) := by simp [eq]
    have h₁ := card_pos.mpr ⟨e, ht⟩
    have h₂ := card_pos.mpr ⟨e, hh⟩
    change (univ.filter (fun f => c f = c e ∧ t f = t e)).card +
      (univ.filter (fun f => c f = c e ∧ h f = t e)).card ≤ 1 at hle
    omega
  let G : SimpleGraph V := {
    Adj := fun x y => ∃ e, P e ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    symm := by
      constructor
      rintro x y ⟨e, he, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩
      · exact ⟨e, he, Or.inr ⟨hh, ht⟩⟩
      · exact ⟨e, he, Or.inl ⟨ht, hh⟩⟩
    loopless := by
      constructor
      rintro x ⟨e, he, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩ <;> exact loopless e he (ht.trans hh.symm) }
  have hb : G.IsBipartite := by
    apply SimpleGraph.isBipartite_iff_forall_walk_even_length.mpr
    intro x w
    obtain ⟨g, hg, hlen, hb⟩ := walkParity t h P G (fun hxy => hxy) w
    have hz (v : V) : boundaryTwo t h g v = 0 := by
      rw [hb, ← two_mul]
      exact zero_mul _
    exact ZMod.natCast_eq_zero_iff_even.mp (hlen.symm.trans (evenTrace t h c hd g hg hz))
  obtain ⟨f⟩ := hb
  refine ⟨univ.filter (fun v => f v = 0), ?_⟩
  intro e he
  have hne := f.valid (show G.Adj (t e) (h e) from ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
  simp only [mem_filter, mem_univ, true_and]
  have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases h01 (f (t e)) with ha | ha <;> rcases h01 (f (h e)) with hb | hb <;>
    simp_all
omit [Fintype V] in
private theorem signCount (A X : Finset V) :
    (∑ v ∈ X, sign A v) = ((X ∩ A).card : ℤ) - ((X \ A).card : ℤ) := by
  have he (v : V) : sign A v = (if v ∈ A then 1 else 0) -
      (if v ∉ A then 1 else 0) := by
    by_cases hv : v ∈ A <;> simp [sign, hv]
  simp only [he, sum_sub_distrib, ← sum_filter]
  have h₁ : X.filter (fun v => v ∈ A) = X ∩ A := by ext v; simp
  have h₂ : X.filter (fun v => v ∉ A) = X \ A := by ext v; simp
  simp [h₁, h₂]

end FiveFlowValuationProof

open FiveFlowValuationProof Finset in
theorem Conjectures.FiveFlow.JaegerOddnessTwoElimination : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Full : Prop := ∃ f : E → K, (∀ v : V, BI f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
    let Cut : Finset V → Finset E := fun S =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
    let Closed : Prop := ∀ S : Finset V, (Cut S).card ≠ 1
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let DegC : (E → Fin 4) → Fin 4 → V → ℕ := fun c col v =>
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
    let AdjF2 : (E → Fin 4) → V → V → Prop := fun c x y =>
      ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    let CanonColor : (E → Fin 4) → Finset V → Prop := fun c Z =>
      (∀ v : V, DegC c (1 : Fin 4) v = 1) ∧
      (∀ v : V, v ∉ Z → DegC c (2 : Fin 4) v = 1 ∧ DegC c (0 : Fin 4) v + DegC c (3 : Fin 4) v = 1) ∧
      (∀ z ∈ Z, DegC c (2 : Fin 4) z = 0 ∧ DegC c (0 : Fin 4) z = 1 ∧ DegC c (3 : Fin 4) z = 1) ∧
      (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 c) z₁ z₂ → z₁ = z₂)
    Closed → (∀ v : V, Deg v = 3) → (∃ (c : E → Fin 4) (Z : Finset V), CanonColor c Z ∧ Z.card ≤ 2) → Full) := by
  classical
  intro V E _ _ _ _ t h K BI Full Cut Closed Deg DegC AdjF2 CanonColor hclosed hc hex
  obtain ⟨c, Z, ⟨h₁, h₂, hz, _, _⟩, hZ⟩ := hex
  let P₁ (e : E) := c e = 1
  let P₂ (e : E) := c e = 2
  have deg₁ (v : V) : coloredDegree t h P₁ v = 1 := h₁ v
  have deg₂ (v : V) : coloredDegree t h P₂ v = if v ∈ Z then 0 else 1 := by
    by_cases hv : v ∈ Z
    · rw [ite_eq_left hv]
      exact (hz v hv).1
    · rw [ite_eq_right hv]
      exact (h₂ v hv).1
  obtain ⟨A, cross⟩ := partition t h c (by
    intro i hi v
    rcases hi with rfl | rfl
    · exact (deg₁ v).le
    · change coloredDegree t h P₂ v ≤ 1
      rw [deg₂]
      split <;> decide)
  let W (S : Finset V) : ℤ := ∑ v ∈ S, sign A v
  have b₁ (S : Finset V) : |W S| ≤ ((cut t h S).filter P₁).card := by
    simpa only [deg₁, Nat.cast_one, mul_one] using
      balance t h P₁ A S (fun e he => cross e (Or.inl he))
  have b₂ (S : Finset V) : |W S - W (S ∩ Z)| ≤ ((cut t h S).filter P₂).card := by
    have eq : (∑ v ∈ S, sign A v * (coloredDegree t h P₂ v : ℤ)) = W S - W (S ∩ Z) := by
      unfold W
      rw [← filter_mem_eq_inter, sum_filter, ← sum_sub_distrib]
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ Z <;> simp [deg₂, hv]
    simpa only [eq] using balance t h P₂ A S (fun e he => cross e (Or.inr he))
  have hu : cut t h (univ : Finset V) = ∅ := by
    ext e
    simp [cut]
  -- Apply the two matching bounds to the whole vertex set.
  have hz0 : W Z = 0 := by
    have ha := b₁ univ
    have hb := b₂ univ
    simp only [hu, filter_empty, card_empty, Nat.cast_zero, univ_inter] at ha hb
    have hwa := abs_le.mp ha
    have hwb := abs_le.mp hb
    omega
  have qBound (S : Finset V) : |W (S ∩ Z)| ≤ 1 := by
    have hzsplit := card_sdiff_add_card_inter Z A
    change (∑ v ∈ Z, sign A v) = 0 at hz0
    rw [signCount] at hz0
    have hpa : ((S ∩ Z) ∩ A).card ≤ (Z ∩ A).card :=
      card_le_card (inter_subset_inter (inter_subset_right) (Subset.refl A))
    have hma : ((S ∩ Z) \ A).card ≤ (Z \ A).card :=
      card_le_card (sdiff_subset_sdiff (inter_subset_right) (Subset.refl A))
    change |∑ v ∈ S ∩ Z, sign A v| ≤ 1
    rw [signCount]
    apply abs_le.mpr
    omega
  have hdN (v : V) : coloredDegree t h (fun _ => True) v = 3 := by
    simpa only [coloredDegree, true_and] using hc v
  have hd (v : V) : degree t h v = 3 := by
    have hv : Deg v = 3 := hc v
    change (tails t v).card + (tails h v).card = 3 at hv
    rw [degree, ← Int.natCast_add]
    exact congrArg (fun n : ℕ => (n : ℤ)) hv
  have cuts (S : Finset V) : 5 * |∑ v ∈ S, sign A v| ≤ 3 * cutCard t h S := by
    let d := (cut t h S).card
    let a := ((cut t h S).filter P₁).card
    let b := ((cut t h S).filter P₂).card
    have hab : a + b ≤ d := by
      have hdj : Disjoint ((cut t h S).filter P₁) ((cut t h S).filter P₂) := by
        refine disjoint_left.mpr fun e he hf => ?_
        have he₁ : c e = 1 := (mem_filter.mp he).2
        have he₂ : c e = 2 := (mem_filter.mp hf).2
        exact (by decide : (1 : Fin 4) ≠ 2) (he₁.symm.trans he₂)
      rw [← card_union_of_disjoint hdj]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have ha : |W S| ≤ (a : ℤ) := b₁ S
    have hb : |W S - W (S ∩ Z)| ≤ (b : ℤ) := b₂ S
    have hq := qBound S
    have htri : |W S| ≤ |W S - W (S ∩ Z)| + |W (S ∩ Z)| := by
      simpa only [sub_add_cancel] using (abs_add_le (W S - W (S ∩ Z)) (W (S ∩ Z)))
    have hn : d ≠ 1 := hclosed S
    have hdeg : 3 * S.card = 2 * (inside t h S).card + d := coloredDegree_card t h hdN S
    have hcards := card_sdiff_add_card_inter S A
    have hs : W S = ((S ∩ A).card : ℤ) - ((S \ A).card : ℤ) := signCount A S
    -- The cubic incidence identity rules out a cut of size three when the imbalance is two.
    have want : 5 * |W S| ≤ 3 * (d : ℤ) := by
      rcases abs_choice (W S) with hp | hp <;> omega
    exact want
  obtain ⟨r, hr, hb⟩ := sufficient t h A hd cuts
  exact castFlow t h r hr hb
