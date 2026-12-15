import Conjectures.FiveFlow.KocholFiveCutReduction
import Conjectures.FiveFlow.MazzuoccoloSteffenOddnessFour
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation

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

private theorem liftMod (t h : E → V) (f : E → ZMod 5)
    (hf : ∀ v, modInc t h f v = 0) (hn : ∀ e, f e ≠ 0) :
    ∃ r : E → ℤ, (∀ e, 1 ≤ |r e| ∧ |r e| ≤ 4) ∧ ∀ v, inc t h r v = 0 := by
  classical
  let K := ZMod 5
  have red (r : E → ℤ) (v : V) :
      modInc t h (fun e => (r e : K)) v = ((inc t h r v : ℤ) : K) := by
    simp only [modInc, inc, Int.cast_sum, Int.cast_sub, apply_ite Int.cast, Int.cast_zero]
  let Good (r : E → ℤ) := ∀ e, (1 ≤ |r e| ∧ |r e| ≤ 4) ∧ (r e : K) = f e
  let Cost (r : E → ℤ) := ∑ v, (inc t h r v).toNat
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
  have hd (v : V) : (5 : ℤ) ∣ inc t h r v := by
    have hred : (fun e => (r e : K)) = f := funext fun e => (hr e).2
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    rw [← red, hred]
    exact hf v
  have le (x : V) : inc t h r x ≤ 0 := by
    by_contra! hx
    let p (e : E) := 0 < r e
    let q (e : E) := r e < 0
    let S := Finset.univ.filter (reach t h p q x)
    have hs : (∑ v ∈ S, inc t h r v) ≤ 0 :=
      cutNonpos t h r p q x (fun _ a => a) (fun _ a => a)
    have hxs : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hex : ∃ y ∈ S, inc t h r y < 0 := by
      by_contra! h
      exact hs.not_gt (Finset.sum_pos' h ⟨x, hxs, hx⟩)
    obtain ⟨y, hy, hneg⟩ := hex
    have hxy : x ≠ y := fun e => hx.not_ge ((e.symm ▸ hneg).le)
    obtain ⟨w, ⟨hw, hwc⟩, _⟩ := getPath t h p q x y (Finset.mem_filter.mp hy).2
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
    have hchg (v : V) : inc t h z v = inc t h r v - 5 * inc t h w v := by
      unfold inc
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
  have ht : (∑ v, inc t h r v) = 0 := by
    simpa using cutSum t h r Finset.univ
  intro v
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun v _ => le v)).mp ht v (Finset.mem_univ _)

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

private def swapped (t h : E → V) (P : E → Prop) [DecidablePred P] (e : E) : V :=
  if P e then h e else t e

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

omit [Fintype V] in
private theorem signSum (A X : Finset V) :
    (∑ v ∈ X, sign A v) = ((X ∩ A).card : ℤ) - ((X \ A).card : ℤ) := by
  have he (v : V) : sign A v = (if v ∈ A then 1 else 0) -
      (if v ∉ A then 1 else 0) := by
    by_cases hv : v ∈ A <;> simp [sign, hv]
  simp only [he, sum_sub_distrib, ← sum_filter]
  have h₁ : X.filter (fun v => v ∈ A) = X ∩ A := by ext v; simp
  have h₂ : X.filter (fun v => v ∉ A) = X \ A := by ext v; simp
  simp [h₁, h₂]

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

end FiveFlowValuationProof

open FiveFlowValuationProof in
private theorem six_balanced_valuation : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Full : Prop := ∃ f : E → K, (∀ v : V, BI f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
    let Cut : Finset V → Finset E := fun S =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let Cubic : Prop := ∀ v : V, Deg v = 3
    Cubic → ((∃ A : Finset V, ∀ X : Finset V,
      (5 : ℤ) * |((X ∩ A).card : ℤ) - ((X \ A).card : ℤ)| ≤ (3 : ℤ) * ((Cut X).card : ℤ)) → Full)) := by
  classical
  intro V E _ _ _ _ t h K BI Full Cut Deg Cubic hc
  change (∃ A : Finset V, ∀ X : Finset V,
    5 * |((X ∩ A).card : ℤ) - ((X \ A).card : ℤ)| ≤ 3 * cutCard t h X) →
    ∃ f : E → ZMod 5, (∀ v, modInc t h f v = 0) ∧ ∀ e, f e ≠ 0
  have hd (v : V) : degree t h v = 3 := by
    have hv : Deg v = 3 := hc v
    change (tails t v).card + (tails h v).card = 3 at hv
    rw [degree, ← Int.natCast_add]
    exact congrArg (fun n : ℕ => (n : ℤ)) hv
  rintro ⟨A, hA⟩
  have hs (X : Finset V) : 5 * |∑ v ∈ X, sign A v| ≤ 3 * cutCard t h X := by
    simpa only [signSum] using hA X
  obtain ⟨r, hr, hb⟩ := sufficient t h A hd hs
  exact castFlow t h r hr hb

open Finset
open scoped BigOperators

namespace FivePartitionProof

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

private def inc {R : Type} [AddCommMonoid R] (t h : E → V) (g : E → R) (v : V) : R :=
  ∑ e, ((if t e = v then g e else 0) + (if h e = v then g e else 0))

private def hit {R : Type} [Zero R] [One R] (x v : V) : R :=
  if x = v then 1 else 0

omit [DecidableEq E] in
private theorem inc_add {R : Type} [AddCommMonoid R] (t h : E → V)
    (f g : E → R) (v : V) :
    inc t h (fun e => f e + g e) v = inc t h f v + inc t h g v := by
  unfold inc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs
  · change (f e + g e) + (f e + g e) = (f e + f e) + (g e + g e)
    ac_rfl
  · simp
  · simp
  · simp

private theorem inc_single {R : Type} [AddCommMonoidWithOne R]
    (t h : E → V) (e : E) (v : V) :
    inc t h (fun j => if j = e then (1 : R) else 0) v =
      hit (t e) v + hit (h e) v := by
  unfold inc hit
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [DecidableEq E] in
private theorem inc_zero {R : Type} [AddCommMonoid R] (t h : E → V) (v : V) :
    inc t h (fun _ => (0 : R)) v = 0 := by simp [inc]

omit [DecidableEq E] in
private theorem sum_inc {R : Type} [AddCommMonoid R] (t h : E → V)
    (g : E → R) (S : Finset V) :
    ∑ v ∈ S, inc t h g v =
      ∑ e, ((if t e ∈ S then g e else 0) + (if h e ∈ S then g e else 0)) := by
  unfold inc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [Finset.sum_add_distrib]

private def degOn (t h : E → V) (D : Finset E) (v : V) : ℕ :=
  (D.filter (fun e => t e = v)).card + (D.filter (fun e => h e = v)).card

private theorem sum_one_cast {I R : Type} [AddCommMonoidWithOne R] (S : Finset I) :
    (∑ _ ∈ S, (1 : R)) = (S.card : R) := by simp

private theorem filter_univ_mem {I : Type} [Fintype I] (S : Finset I) [DecidablePred (· ∈ S)] :
    Finset.univ.filter (· ∈ S) = S := by ext i; simp

private theorem inc_ones {R : Type} [AddCommMonoidWithOne R] (t h : E → V)
    (D : Finset E) (v : V) :
    inc t h (fun e => if e ∈ D then (1 : R) else 0) v = (degOn t h D v : R) := by
  classical
  unfold inc degOn
  rw [Finset.sum_add_distrib, Nat.cast_add]
  congr 1 <;> rw [← sum_one_cast, ← filter_univ_mem D, Finset.filter_filter, Finset.sum_filter] <;>
    apply Finset.sum_congr rfl <;> intro e _ <;> simp only [Finset.mem_filter] <;>
    split_ifs <;> simp_all

private theorem inc_empty {R : Type} [AddCommMonoid R] (t h : E → V)
    (D : Finset E) (g : E → R) (v : V) (hv : degOn t h D v = 0) :
    inc t h (fun e => if e ∈ D then g e else 0) v = 0 := by
  simp only [degOn, Nat.add_eq_zero_iff, Finset.card_eq_zero] at hv
  have ht (e : E) (he : e ∈ D) : t e ≠ v := by
    intro eq
    have : e ∈ D.filter (fun j => t j = v) := mem_filter.mpr ⟨he, eq⟩
    simp [hv.1] at this
  have hh (e : E) (he : e ∈ D) : h e ≠ v := by
    intro eq
    have : e ∈ D.filter (fun j => h j = v) := mem_filter.mpr ⟨he, eq⟩
    simp [hv.2] at this
  unfold inc
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e ∈ D <;> simp [he, ht, hh]

private theorem inc_one {R : Type} [AddCommMonoid R] (t h : E → V)
    (D : Finset E) (v : V) (hv : degOn t h D v = 1) :
    ∃ e ∈ D, (t e = v ∨ h e = v) ∧
      ∀ g : E → R, inc t h (fun j => if j ∈ D then g j else 0) v = g e := by
  classical
  let T := D.filter (fun e => t e = v)
  let H := D.filter (fun e => h e = v)
  change T.card + H.card = 1 at hv
  have aux (f : E → V) (g : E → R) :
      (∑ j : E, if f j = v then (if j ∈ D then g j else 0) else 0) =
        ∑ j ∈ D.filter (fun e => f e = v), g j := by
    rw [← filter_univ_mem D, Finset.filter_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mem_filter]
    split_ifs <;> simp_all
  have alt : T.card = 1 ∧ H.card = 0 ∨ T.card = 0 ∧ H.card = 1 := by omega
  rcases alt with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp ht
    have em : e ∈ T := by simp [he]
    obtain ⟨ed, ev⟩ := mem_filter.mp em
    refine ⟨e, ed, Or.inl ev, fun g => ?_⟩
    unfold inc
    rw [Finset.sum_add_distrib, aux, aux]
    change (∑ j ∈ T, g j) + (∑ j ∈ H, g j) = _
    rw [he, Finset.card_eq_zero.mp hh]
    simp
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hh
    have em : e ∈ H := by simp [he]
    obtain ⟨ed, ev⟩ := mem_filter.mp em
    refine ⟨e, ed, Or.inr ev, fun g => ?_⟩
    unfold inc
    rw [Finset.sum_add_distrib, aux, aux]
    change (∑ j ∈ T, g j) + (∑ j ∈ H, g j) = _
    rw [he, Finset.card_eq_zero.mp ht]
    simp

private theorem inc_identify {R : Type} [AddCommMonoid R] (t h : E → V)
    (D : Finset E) (v : V) (hv : degOn t h D v = 1)
    (e : E) (he : e ∈ D) (ev : t e = v ∨ h e = v) (g : E → R) :
    inc t h (fun j => if j ∈ D then g j else 0) v = g e := by
  classical
  obtain ⟨j, hj, jv, H⟩ := inc_one (R := ℕ) t h D v hv
  obtain ⟨k, hk, kv, K⟩ := inc_one (R := R) t h D v hv
  have unique (a : E) (ha : a ∈ D) (av : t a = v ∨ h a = v) : a = j := by
    have test : (fun i => if i ∈ D then (if i = a then (1 : ℕ) else 0) else 0) =
        (fun i => if i = a then 1 else 0) := by
      funext i
      by_cases hi : i = a
      · subst i
        simp [ha]
      · simp [hi]
    have := H (fun i => if i = a then 1 else 0)
    rw [test, inc_single] at this
    by_contra neq
    simp only [Ne.symm neq, ite_false] at this
    rcases av with av | av <;> simp [hit, av] at this
  rw [K, unique k hk kv, unique e he ev]

private abbrev F := ZMod 2

private theorem charTwo (x : F) : x + x = 0 := by
  have hh : (1 : F) + 1 = 0 := by decide
  calc x + x = (1 + 1) * x := by simp [add_mul]
       _ = 0 := by rw [hh, zero_mul]

private theorem zmod_cases (x : F) : x = 0 ∨ x = 1 := by
  revert x
  decide

private def Adj (t h : E → V) (D : Finset E) (x y : V) : Prop :=
  ∃ e ∈ D, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
private theorem adj_symm (t h : E → V) (D : Finset E) {x y : V} :
    Adj t h D x y → Adj t h D y x := by
  rintro ⟨e, he, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩
  · exact ⟨e, he, Or.inr ⟨hh, ht⟩⟩
  · exact ⟨e, he, Or.inl ⟨ht, hh⟩⟩

private theorem edge_chain (t h : E → V) (D : Finset E)
    {x y : V} (p : Relation.ReflTransGen (Adj t h D) x y) :
    ∃ g : E → F, (∀ e, g e ≠ 0 → e ∈ D) ∧
      ∀ v, inc t h g v = hit x v + hit y v := by
  induction p with
  | refl =>
    exact ⟨fun _ => 0, by simp, fun v => by rw [inc_zero, charTwo]⟩
  | @tail y z p step ih =>
    obtain ⟨g, hg, hi⟩ := ih
    obtain ⟨e, he, ee⟩ := step
    refine ⟨fun j => g j + if j = e then 1 else 0, ?_, fun v => ?_⟩
    · intro j hj
      by_contra nd
      have jn : j ≠ e := fun eq => nd (eq.symm ▸ he)
      have gz : g j = 0 := by by_contra nz; exact nd (hg j nz)
      simp [jn, gz] at hj
    · rw [inc_add, hi]
      have hv : inc t h (fun j => if j = e then (1 : F) else 0) v =
          hit y v + hit z v := by
        rw [inc_single]
        rcases ee with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, add_comm]
      rw [hv]
      rw [← add_assoc, add_assoc (hit x v), charTwo, add_zero]

end FivePartitionProof

namespace FivePartitionProof

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
variable (t h : E → V)

private def cut (S : Finset V) (D : Finset E) : Finset E :=
  D.filter (fun e => ¬ (t e ∈ S ↔ h e ∈ S))

private def inside (S : Finset V) (D : Finset E) : Finset E :=
  D.filter (fun e => t e ∈ S ∧ h e ∈ S)

private theorem count_inside (S : Finset V) (D : Finset E) :
    ∑ v ∈ S, (degOn t h D v : ℤ) =
      2 * ((inside t h S D).card : ℤ) + ((cut t h S D).card : ℤ) := by
  classical
  simp_rw [← inc_ones (R := ℤ)]
  rw [sum_inc]
  unfold inside cut
  conv_rhs => rw [← filter_univ_mem D, Finset.filter_filter, Finset.filter_filter]
  simp only [← sum_one_cast, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : t e ∈ S <;> by_cases b : h e ∈ S <;> by_cases de : e ∈ D <;>
    simp [a, b, de]

private theorem count_signed (S A : Finset V) (D : Finset E)
    (part : ∀ e ∈ D, ¬ (t e ∈ A ↔ h e ∈ A)) :
    ∃ p n : ℤ, 0 ≤ p ∧ 0 ≤ n ∧
      p + n = ((cut t h S D).card : ℤ) ∧
      (∑ v ∈ S ∩ A, (degOn t h D v : ℤ)) -
        (∑ v ∈ S \ A, (degOn t h D v : ℤ)) = p - n := by
  classical
  let P := (cut t h S D).filter (fun e => (t e ∈ S ∧ t e ∈ A) ∨ (h e ∈ S ∧ h e ∈ A))
  let N := (cut t h S D).filter (fun e => ¬ ((t e ∈ S ∧ t e ∈ A) ∨ (h e ∈ S ∧ h e ∈ A)))
  refine ⟨P.card, N.card, by positivity, by positivity, ?_, ?_⟩
  · exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := cut t h S D) (p := fun e => (t e ∈ S ∧ t e ∈ A) ∨ (h e ∈ S ∧ h e ∈ A))
  · simp_rw [← inc_ones (R := ℤ)]
    rw [sum_inc, sum_inc]
    dsimp only [P, N, cut]
    conv_rhs => rw [← filter_univ_mem D]
    simp only [Finset.filter_filter, ← sum_one_cast, Finset.sum_filter,
      ← Finset.sum_sub_distrib, mem_inter, mem_sdiff]
    apply Finset.sum_congr rfl
    intro e _
    by_cases de : e ∈ D
    · have hp := part e de
      by_cases a : t e ∈ A <;> by_cases b : h e ∈ A <;> simp [a,b] at hp <;>
        by_cases s : t e ∈ S <;> by_cases u : h e ∈ S <;>
        simp [a,b,s,u,de]
    · simp [de]

private theorem sum_away (Z S : Finset V) (f : V → ℕ)
    (hf : ∀ v, f v = if v ∈ Z then 0 else 1) :
    ∑ v ∈ S, (f v : ℤ) = (S.card : ℤ) - ((S ∩ Z).card : ℤ) := by
  classical
  have aux : (∑ v ∈ S, (f v : ℤ)) = ((S.filter fun v => v ∉ Z).card : ℤ) := by
    rw [← sum_one_cast, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hz : v ∈ Z <;> simp [hf, hz]
  rw [aux]
  have hh : S.filter (fun v => v ∈ Z) = S ∩ Z := by ext v; simp
  have hc := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => v ∈ Z)
  rw [hh] at hc
  omega

private theorem degree_support (D : Finset E) (g : E → F) (v : V)
    :
    (degOn t h (D.filter fun e => g e ≠ 0) v : F) =
      inc t h (fun e => if e ∈ D then g e else 0) v := by
  rw [← inc_ones]
  congr 1
  funext e
  simp only [mem_filter]
  rcases zmod_cases (g e) with hh | hh <;> simp [hh]

omit [Fintype E] [DecidableEq E] in
private theorem deg_mono (D B : Finset E) (sub : D ⊆ B) (v : V) :
    degOn t h D v ≤ degOn t h B v := by
  unfold degOn
  have ht := Finset.card_le_card (Finset.filter_subset_filter (p := fun e => t e = v) sub)
  have hh := Finset.card_le_card (Finset.filter_subset_filter (p := fun e => h e = v) sub)
  omega

private theorem inc_union {R : Type} [AddCommMonoid R] (D B : Finset E) (g : E → R)
    (dis : Disjoint D B) (v : V) :
    inc t h (fun e => if e ∈ D ∪ B then g e else 0) v =
      inc t h (fun e => if e ∈ D then g e else 0) v +
      inc t h (fun e => if e ∈ B then g e else 0) v := by
  rw [← inc_add]
  congr 1
  funext e
  by_cases hd : e ∈ D
  · have hb : e ∉ B := fun hb => Finset.disjoint_left.mp dis hd hb
    simp [hd, hb]
  · by_cases hb : e ∈ B <;> simp [hd, hb]

private theorem even_circ [Fintype V] (D B : Finset E) (dis : Disjoint D B)
    (hd : ∀ v, degOn t h D v ≤ 1) (hb : ∀ v, degOn t h B v ≤ 1)
    (g : E → F) (hg : ∀ e, g e ≠ 0 → e ∈ D ∪ B)
    (zero : ∀ v, inc t h g v = 0) : ∑ e, g e = 0 := by
  classical
  let D' := D.filter fun e => g e ≠ 0
  let B' := B.filter fun e => g e ≠ 0
  have eqdeg (v : V) : degOn t h D' v = degOn t h B' v := by
    have hu : (fun e => if e ∈ D ∪ B then g e else 0) = g := by
      funext e
      by_cases he : e ∈ D ∪ B
      · simp [he]
      · have gz : g e = 0 := by by_contra nz; exact he (hg e nz)
        simp [he, gz]
    have he := inc_union t h D B g dis v
    rw [hu, zero, ← degree_support t h D g v,
      ← degree_support t h B g v] at he
    have l := deg_mono t h D' D (Finset.filter_subset _ _) v
    have r := deg_mono t h B' B (Finset.filter_subset _ _) v
    have ld := hd v
    have rb := hb v
    change (0 : F) = (degOn t h D' v : F) + (degOn t h B' v : F) at he
    have sides (n : ℕ) (hn : n ≤ 1) : n = 0 ∨ n = 1 := by omega
    rcases sides _ (by omega : degOn t h D' v ≤ 1) with dl | dl <;>
      rcases sides _ (by omega : degOn t h B' v ≤ 1) with br | br
    · omega
    · simp only [dl, br, Nat.cast_zero, Nat.cast_one, zero_add] at he
      exact False.elim ((by decide : (0 : F) ≠ 1) he)
    · simp only [dl, br, Nat.cast_zero, Nat.cast_one, add_zero] at he
      exact False.elim ((by decide : (0 : F) ≠ 1) he)
    · omega
  have total (C : Finset E) : ∑ v : V, (degOn t h C v : ℤ) = 2 * (C.card : ℤ) := by
    simpa [inside, cut] using count_inside t h (Finset.univ : Finset V) C
  have eqsum : (∑ v : V, (degOn t h D' v : ℤ)) = ∑ v : V, (degOn t h B' v : ℤ) :=
    Finset.sum_congr rfl fun v _ => by rw [eqdeg]
  rw [total, total] at eqsum
  have ceq : D'.card = B'.card := by omega
  have rep : ∀ e, g e = (if e ∈ D' then 1 else 0) + (if e ∈ B' then 1 else 0) := by
    intro e
    rcases zmod_cases (g e) with gz | go
    · simp [D', B', gz]
    · have gn : g e ≠ 0 := by rw [go]; decide
      rcases mem_union.mp (hg e gn) with de | be
      · have bn : e ∉ B := fun be => Finset.disjoint_left.mp dis de be
        simp [D', B', go, de, bn]
      · have dn : e ∉ D := fun de => Finset.disjoint_left.mp dis de be
        simp [D', B', go, dn, be]
  simp_rw [rep]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp [ceq, charTwo]

end FivePartitionProof

namespace FivePartitionProof

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V)

private abbrev Reach (D : Finset E) := Relation.ReflTransGen (Adj t h D)

private noncomputable def component (D : Finset E) (x : V) : Finset V := by
  classical
  exact univ.filter (Reach t h D x)

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem mem_component (D : Finset E) (x v : V) :
    v ∈ component t h D x ↔ Reach t h D x v := by
  classical
  simp [component]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem reach_edge (D : Finset E) (x : V) (e : E) (he : e ∈ D) :
    Reach t h D x (t e) ↔ Reach t h D x (h e) := by
  have p : Adj t h D (t e) (h e) := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨fun r => r.tail p, fun r => r.tail (adj_symm t h D p)⟩

private def Lift (D : Finset E) (a b : V × F) : Prop :=
  Adj t h D a.1 b.1 ∧ b.2 = a.2 + 1

private theorem flipParity (x : F) : x + 1 + 1 = x := by rw [add_assoc, charTwo, add_zero]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem lift_swap (D : Finset E) {a b : V × F} (p : Lift t h D a b) :
    Lift t h D b a := by
  refine ⟨adj_symm t h D p.1, ?_⟩
  rw [p.2, flipParity]

omit [Fintype V] [DecidableEq E] in
private theorem lift_chain (D : Finset E)
    {x y : V × F} (p : Relation.ReflTransGen (Lift t h D) x y) :
    ∃ g : E → F, (∀ e, g e ≠ 0 → e ∈ D) ∧
      (∀ v, inc t h g v = hit x.1 v + hit y.1 v) ∧
      (∑ e, g e) + x.2 = y.2 := by
  classical
  induction p with
  | refl =>
    exact ⟨fun _ => 0, by simp, fun v => by rw [inc_zero, charTwo], by simp⟩
  | @tail y z _ step ih =>
    obtain ⟨g, hg, hi, hp⟩ := ih
    obtain ⟨⟨e, he, ee⟩, ep⟩ := step
    refine ⟨fun j => g j + if j = e then 1 else 0, ?_, fun v => ?_, ?_⟩
    · intro j hj
      by_contra nd
      have jn : j ≠ e := fun eq => nd (eq.symm ▸ he)
      have gz : g j = 0 := by by_contra nz; exact nd (hg j nz)
      simp [jn, gz] at hj
    · have hv : inc t h (fun j => if j = e then (1 : F) else 0) v =
          hit y.1 v + hit z.1 v := by
        rw [inc_single]
        rcases ee with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, add_comm]
      rw [inc_add, hi, hv, ← add_assoc, add_assoc (hit x.1 v), charTwo, add_zero]
    · rw [Finset.sum_add_distrib]
      have one : (∑ j : E, if j = e then (1 : F) else 0) = 1 := by simp
      rw [one, add_right_comm, hp, ep]

private theorem partition_exists (D B : Finset E) (dis : Disjoint D B)
    (hd : ∀ v, degOn t h D v ≤ 1) (hb : ∀ v, degOn t h B v ≤ 1) :
    ∃ A : Finset V, ∀ e ∈ D ∪ B, ¬ (t e ∈ A ↔ h e ∈ A) := by
  classical
  let L := Lift t h (D ∪ B)
  let R := Relation.ReflTransGen L
  have symm {a b : V × F} (p : R a b) : R b a := by
    change Relation.ReflTransGen L a b at p
    induction p with
    | refl => exact .refl
    | tail _ st ih =>
      exact (Relation.ReflTransGen.single (lift_swap t h _ st)).trans ih
  let Q : Setoid (V × F) := ⟨R, ⟨fun _ => .refl, symm, fun a b => a.trans b⟩⟩
  let : Fintype (Quotient Q) := Fintype.ofFinite _
  let rank := Fintype.equivFin (Quotient Q)
  let side (v : V) (i : F) := rank (Quotient.mk Q (v, i))
  have diff (v : V) : side v 0 ≠ side v 1 := by
    intro eq
    have walk : R (v, 0) (v, 1) := Quotient.exact (rank.injective eq)
    obtain ⟨g, hg, hi, hp⟩ := lift_chain t h (D ∪ B) walk
    have zero (u : V) : inc t h g u = 0 := by rw [hi, charTwo]
    have hs := even_circ t h D B dis hd hb g hg zero
    rw [hs] at hp
    exact (by decide : (0 : F) + 0 ≠ 1) hp
  let A : Finset V := univ.filter fun v => side v 0 < side v 1
  refine ⟨A, fun e he => ?_⟩
  have ee : Adj t h (D ∪ B) (t e) (h e) := ⟨e, he, Or.inl ⟨rfl,rfl⟩⟩
  have eq01 : side (t e) 0 = side (h e) 1 :=
    congrArg rank (Quotient.sound (s := Q) (Relation.ReflTransGen.single
      (show L (t e, 0) (h e, 1) from ⟨ee, by change (1 : F) = 0 + 1; decide⟩)))
  have eq10 : side (t e) 1 = side (h e) 0 :=
    congrArg rank (Quotient.sound (s := Q) (Relation.ReflTransGen.single
      (show L (t e, 1) (h e, 0) from ⟨ee, by change (0 : F) = 1 + 1; decide⟩)))
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, eq01, eq10]
  intro equiv
  rcases lt_or_gt_of_ne (diff (h e)) with lt | gt
  · exact (not_lt_of_ge lt.le) (equiv.mpr lt)
  · exact (not_lt_of_ge gt.le) (equiv.mp gt)

omit [Fintype V] in
private theorem unique_ends (D B : Finset E) (Z : Finset V) (dis : Disjoint D B)
    (hd : ∀ v, degOn t h D v = 1) (hb : ∀ v, degOn t h B v = if v ∈ Z then 0 else 1)
    {x y : V} (hx : x ∈ Z) (hy : y ∈ Z) (xy : x ≠ y)
    (p : Reach t h (D ∪ B) x y) :
    ∀ u ∈ Z, Reach t h (D ∪ B) x u → u = x ∨ u = y := by
  classical
  obtain ⟨g, hg, hi⟩ := edge_chain t h (D ∪ B) p
  let full (v : V) : Prop := ∀ e ∈ D ∪ B, (t e = v ∨ h e = v) → g e = 1
  have hu : (fun e => if e ∈ D ∪ B then g e else 0) = g := by
    funext e
    by_cases he : e ∈ D ∪ B
    · simp [he]
    · have gz : g e = 0 := by by_contra nz; exact he (hg e nz)
      simp [he, gz]
  have incSplit (v : V) := inc_union t h D B g dis v
  simp only [hu, hi] at incSplit
  have atEnd (v : V) (vz : v ∈ Z) (e : E) (ed : e ∈ D ∪ B)
      (ev : t e = v ∨ h e = v) : g e = hit (R := F) x v + hit y v := by
    have Bzero : degOn t h B v = 0 := by simp [hb, vz]
    have noB : e ∉ B := by
      intro eb
      unfold degOn at Bzero
      rcases ev with ev | ev
      · have pos : 0 < (B.filter (fun j => t j = v)).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨eb, ev⟩⟩
        omega
      · have pos : 0 < (B.filter (fun j => h j = v)).card :=
          card_pos.mpr ⟨e, mem_filter.mpr ⟨eb, ev⟩⟩
        omega
    have de := (mem_union.mp ed).resolve_right noB
    have eq := incSplit v
    rw [inc_empty t h B g v Bzero, inc_identify t h D v (hd v) e de ev, add_zero] at eq
    exact eq.symm
  have ends (v : V) (ev : v = x ∨ v = y) : full v := by
    intro e ed ee
    rcases ev with ev | ev
    · subst v
      rw [atEnd x hx e ed ee]
      simp [hit, Ne.symm xy]
    · subst v
      rw [atEnd y hy e ed ee]
      simp [hit, xy]
  have propg (v : V) (nvx : v ≠ x) (nvy : v ≠ y)
      (e : E) (ed : e ∈ D ∪ B) (ev : t e = v ∨ h e = v) (one : g e = 1) :
      full v := by
    have notZ : v ∉ Z := by
      intro vz
      rw [atEnd v vz e ed ev, hit, hit, ite_eq_right (Ne.symm nvx), ite_eq_right (Ne.symm nvy)] at one
      exact zero_ne_one (by simpa only [zero_add] using one)
    have BOne : degOn t h B v = 1 := by simp [hb, notZ]
    have eq := incSplit v
    rw [hit, hit, ite_eq_right (Ne.symm nvx), ite_eq_right (Ne.symm nvy), zero_add] at eq
    have two {a b : F} (ab : a + b = 0) : a = b := by
      calc a = a + (b + b) := by rw [charTwo, add_zero]
           _ = b := by rw [← add_assoc, ab, zero_add]
    have same := two eq.symm
    have both := mem_union.mp ed
    have lev : inc t h (fun j => if j ∈ D then g j else 0) v = 1 := by
      rcases both with de | be
      · rw [inc_identify t h D v (hd v) e de ev, one]
      · rw [same, inc_identify t h B v BOne e be ev, one]
    intro f fd fv
    rcases mem_union.mp fd with de | be
    · rwa [inc_identify t h D v (hd v) f de fv] at lev
    · rwa [same, inc_identify t h B v BOne f be fv] at lev
  have load {u : V} (r : Reach t h (D ∪ B) x u) : full u := by
    induction r with
    | refl => exact ends x (Or.inl rfl)
    | @tail v u _ st ih =>
      by_cases ee : u = x ∨ u = y
      · exact ends u ee
      · obtain ⟨e, ed, ⟨et, eh⟩ | ⟨eh, et⟩⟩ := st
        · exact propg u (fun a => ee (Or.inl a)) (fun a => ee (Or.inr a)) e ed
            (Or.inr eh) (ih e ed (Or.inl et))
        · exact propg u (fun a => ee (Or.inl a)) (fun a => ee (Or.inr a)) e ed
            (Or.inl et) (ih e ed (Or.inr eh))
  intro u uz r
  by_contra ee
  obtain ⟨e, ed, ev, _⟩ := inc_one (R := F) t h D u (hd u)
  have em : e ∈ D ∪ B := mem_union.mpr (Or.inl ed)
  have one := load r e em ev
  rw [atEnd u uz e em ev, hit, hit, ite_eq_right (fun a => ee (Or.inl a.symm)),
    ite_eq_right (fun a => ee (Or.inr a.symm))] at one
  exact zero_ne_one (by simpa only [zero_add] using one)

end FivePartitionProof

namespace FivePartitionProof

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V)

private theorem forest_bound (S Z : Finset V) (D : Finset E)
    (sep : ∀ z ∈ Z, ∀ u ∈ Z, Reach t h D z u → z = u)
    (acyclic : ∀ g : E → F, (∀ e, g e ≠ 0 → t e ∈ S ∧ h e ∈ S) →
      (∀ v, inc t h g v = 0) → ∀ e, g e = 0) :
    (inside t h S D).card ≤ (S \ Z).card := by
  classical
  let I := inside t h S D
  let W := S \ Z
  let extend (f : I → F) (e : E) : F := if he : e ∈ I then f ⟨e, he⟩ else 0
  let map (f : I → F) (v : W) : F := inc t h (extend f) v
  have inj : Function.Injective map := by
    intro f k eq
    let g (e : E) := extend f e + extend k e
    have hg (e : E) (nz : g e ≠ 0) : e ∈ I := by
      by_contra hn
      simp [g, extend, hn] at nz
    have zeroElse (v : V) (vz : v ∉ Z) : inc t h g v = 0 := by
      by_cases vs : v ∈ S
      · have he := congrFun eq (⟨v, mem_sdiff.mpr ⟨vs, vz⟩⟩ : W)
        change inc t h (extend f) v = inc t h (extend k) v at he
        dsimp [g]
        rw [inc_add, he, charTwo]
      · unfold inc
        apply Finset.sum_eq_zero
        intro e _
        by_cases gz : g e = 0
        · simp [gz]
        · have es := (mem_filter.mp (hg e gz)).2
          have ht : t e ≠ v := fun a => vs (a ▸ es.1)
          have hh : h e ≠ v := fun a => vs (a ▸ es.2)
          simp [ht, hh]
    have allZero (v : V) : inc t h g v = 0 := by
      by_cases vz : v ∈ Z
      · let C := component t h D v
        have cv : v ∈ C := (mem_component t h D v v).mpr .refl
        have subtotal : ∑ u ∈ C, inc t h g u = 0 := by
          rw [sum_inc]
          apply Finset.sum_eq_zero
          intro e _
          by_cases gz : g e = 0
          · simp [gz]
          · have eb : e ∈ D := (mem_filter.mp (hg e gz)).1
            have ij : t e ∈ C ↔ h e ∈ C :=
              (mem_component t h D v _).trans ((reach_edge t h D v e eb).trans
                (mem_component t h D v _).symm)
            by_cases et : t e ∈ C
            · simp [et, ij.mp et, charTwo]
            · have eh : h e ∉ C := fun a => et (ij.mpr a)
              simp [et, eh]
        rw [Finset.sum_eq_single v] at subtotal
        · exact subtotal
        · intro u uc ne
          apply zeroElse u
          intro uz
          exact ne (sep v vz u uz ((mem_component t h D v u).mp uc)).symm
        · intro vn
          exact False.elim (vn cv)
      · exact zeroElse v vz
    have gz := acyclic g (fun e nz => (mem_filter.mp (hg e nz)).2) allZero
    funext e
    have ge := gz e
    change extend f e + extend k e = 0 at ge
    have he := e.property
    simp only [extend, dite_eq_left he, Subtype.eta] at ge
    calc f e = f e + (k e + k e) := by rw [charTwo, add_zero]
         _ = k e := by rw [← add_assoc, ge, zero_add]
  have sz := Fintype.card_le_of_injective map inj
  have power (J : Finset E) : Fintype.card (J → F) = 2 ^ J.card := by
    rw [Fintype.card_pi]
    simp [ZMod.card]
  have powerV (J : Finset V) : Fintype.card (J → F) = 2 ^ J.card := by
    rw [Fintype.card_pi]
    simp [ZMod.card]
  rw [power, powerV] at sz
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp sz

omit [Fintype V] in
private theorem deg_union (D B : Finset E) (dis : Disjoint D B) (v : V) :
    degOn t h (D ∪ B) v = degOn t h D v + degOn t h B v := by
  simpa only [inc_ones, Nat.cast_id] using inc_union t h D B (fun _ => (1 : ℕ)) dis v

omit [Fintype V] [Fintype E] in
private theorem cut_union (S : Finset V) (D B : Finset E) (dis : Disjoint D B) :
    (cut t h S (D ∪ B)).card = (cut t h S D).card + (cut t h S B).card := by
  classical
  unfold cut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem forest_ineq (S Z : Finset V) (D B G : Finset E)
    (hd : Disjoint D G) (hu : D ∪ G = univ) (sub : B ⊆ G)
    (deg : ∀ v, degOn t h G v = 2)
    (sep : ∀ z ∈ Z, ∀ u ∈ Z, Reach t h G z u → z = u)
    (acyclic : ∀ g : E → F, (∀ e, g e ≠ 0 → t e ∈ S ∧ h e ∈ S) →
      (∀ v, inc t h g v = 0) → ∀ e, g e = 0)
    (k q : ℤ)
    (k1 : k ≤ ((cut t h S D).card : ℤ))
    (k2 : k ≤ ((cut t h S B).card : ℤ) + q)
    (qz : q ≤ ((S ∩ Z).card : ℤ)) :
    5 * k ≤ 3 * ((cut t h S (univ : Finset E)).card : ℤ) := by
  have hb := forest_bound t h S Z G sep acyclic
  have hi := count_inside t h S G
  simp only [deg, Nat.cast_ofNat, Finset.sum_const, nsmul_eq_mul] at hi
  have hs := Finset.card_inter_add_card_sdiff S Z
  have split := cut_union t h S D G hd
  rw [hu] at split
  have mn : (cut t h S B).card ≤ (cut t h S G).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ sub)
  omega

end FivePartitionProof

namespace FivePartitionProof

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V)

private def imb (S A : Finset V) : ℤ := ((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)

private def FlowOn (D : Finset E) (A : Finset V) : Prop :=
  ∀ e ∈ D, ¬ (t e ∈ A ↔ h e ∈ A)

private def Cyclic (S : Finset V) : Prop :=
  ∃ g : E → F, (∃ e, g e ≠ 0) ∧
    (∀ e, g e ≠ 0 → t e ∈ S ∧ h e ∈ S) ∧ ∀ v, inc t h g v = 0

omit [Fintype V] in
private theorem signed_one (D : Finset E) (hf : ∀ v, degOn t h D v = 1)
    (S A : Finset V) (p : FlowOn t h D A) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧
      a + b = ((cut t h S D).card : ℤ) ∧ imb S A = a - b := by
  simpa [hf, imb] using count_signed t h S A D p

omit [Fintype V] in
private theorem signed_two (B : Finset E) (Z : Finset V)
    (hf : ∀ v, degOn t h B v = if v ∈ Z then 0 else 1)
    (S A : Finset V) (p : FlowOn t h B A) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧
      a + b = ((cut t h S B).card : ℤ) ∧ imb S A - imb (S ∩ Z) A = a - b := by
  obtain ⟨a,b,ha,hb,hc,he⟩ := count_signed t h S A B p
  rw [sum_away Z (S ∩ A) _ hf, sum_away Z (S \ A) _ hf] at he
  have i : (S ∩ A) ∩ Z = (S ∩ Z) ∩ A := by ext v; simp only [mem_inter]; tauto
  have j : (S \ A) ∩ Z = (S ∩ Z) \ A := by ext v; simp only [mem_inter, mem_sdiff]; tauto
  rw [i, j] at he
  exact ⟨a,b,ha,hb,hc,by unfold imb; omega⟩

omit [Fintype E] [DecidableEq E] in
private theorem component_cut_empty (D B : Finset E) (sub : B ⊆ D) (z : V) :
    cut t h (component t h D z) B = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨ed, hn⟩ := mem_filter.mp he
  exact hn ((mem_component t h D z _).trans
    ((reach_edge t h D z e (sub ed)).trans (mem_component t h D z _).symm))

omit [DecidableEq E] in
private theorem imb_compl (S A : Finset V) (bal : imb (univ : Finset V) A = 0) :
    imb (univ \ S) A = -imb S A := by
  have partition (B : Finset V) :
      (S ∩ B).card + ((univ \ S) ∩ B).card = B.card := by
    have i : B ∩ S = S ∩ B := inter_comm _ _
    have j : B \ S = (univ \ S) ∩ B := by ext v; simp [and_comm]
    simpa only [i, j] using card_inter_add_card_sdiff B S
  have a := partition A
  have b := partition (univ \ A)
  have sub (T : Finset V) : T ∩ (univ \ A) = T \ A := by ext v; simp
  rw [sub, sub] at b
  unfold imb at *
  rw [univ_inter] at bal
  omega

private theorem cut_laws (D B G : Finset E) (Z A : Finset V)
    (hd : ∀ v, degOn t h D v = 1)
    (hb : ∀ v, degOn t h B v = if v ∈ Z then 0 else 1)
    (deg : ∀ v, degOn t h (univ : Finset E) v = 3)
    (dg : Disjoint D G) (union : D ∪ G = univ) (sub : B ⊆ G)
    (sep : ∀ z ∈ Z, ∀ u ∈ Z, Reach t h G z u → z = u)
    (pD : FlowOn t h D A) (pB : FlowOn t h B A) :
    imb (univ : Finset V) A = 0 ∧
    ∀ S : Finset V,
      let d : ℤ := (cut t h S (univ : Finset E)).card
      let k := |imb S A|
      let q := |imb (S ∩ Z) A|
      let c1 : ℤ := (cut t h S D).card
      let c2 : ℤ := (cut t h S B).card
      d % 2 = k % 2 ∧ k ≤ c1 ∧ c1 % 2 = k % 2 ∧ k ≤ c2 + q ∧
      (c2 + q) % 2 = k % 2 ∧
      (3 * d < 5 * k → Cyclic t h S ∧ Cyclic t h (univ \ S)) := by
  have bal : imb (univ : Finset V) A = 0 := by
    obtain ⟨a,b,ha,hb,hc,he⟩ := signed_one t h D hd univ A pD
    simp [cut] at hc
    omega
  have dg2 (v : V) : degOn t h G v = 2 := by
    have he := deg_union t h D G dg v
    rw [union, deg, hd] at he
    omega
  have acyclic (S : Finset V) (nc : ¬ Cyclic t h S)
      (g : E → F) (sp : ∀ e, g e ≠ 0 → t e ∈ S ∧ h e ∈ S)
      (ig : ∀ v, inc t h g v = 0) (e : E) : g e = 0 := by
    by_contra nz
    exact nc ⟨g,⟨e,nz⟩,sp,ig⟩
  have bounds (S : Finset V) :
      |imb S A| ≤ ((cut t h S D).card : ℤ) ∧
      ((cut t h S D).card : ℤ) % 2 = |imb S A| % 2 ∧
      |imb S A| ≤ ((cut t h S B).card : ℤ) + |imb (S ∩ Z) A| ∧
      (((cut t h S B).card : ℤ) + |imb (S ∩ Z) A|) % 2 = |imb S A| % 2 := by
    obtain ⟨a,b,ha,hb',hc,he⟩ := signed_one t h D hd S A pD
    obtain ⟨u,v,hu,hv,hc',he'⟩ := signed_two t h B Z hb S A pB
    rcases le_or_gt 0 (imb S A) with sg | sg
    · rcases le_or_gt 0 (imb (S ∩ Z) A) with sz | sz
      · rw [abs_of_nonneg sg, abs_of_nonneg sz]
        omega
      · rw [abs_of_nonneg sg, abs_of_neg sz]
        omega
    · rcases le_or_gt 0 (imb (S ∩ Z) A) with sz | sz
      · rw [abs_of_neg sg, abs_of_nonneg sz]
        omega
      · rw [abs_of_neg sg, abs_of_neg sz]
        omega
  have one_side (S : Finset V) (strict : 3 * ((cut t h S (univ : Finset E)).card : ℤ) <
      5 * |imb S A|) : Cyclic t h S := by
    by_contra nc
    obtain ⟨k1,_,k2,_⟩ := bounds S
    have H := card_inter_add_card_sdiff (S ∩ Z) A
    have qz : |imb (S ∩ Z) A| ≤ ((S ∩ Z).card : ℤ) := by
      unfold imb
      rw [abs_le]
      omega
    have big := forest_ineq t h S Z D B G dg union sub dg2 sep
      (acyclic S nc) |imb S A| |imb (S ∩ Z) A| k1 k2 qz
    omega
  refine ⟨bal, fun S => ?_⟩
  dsimp only
  obtain ⟨k1,p1,k2,p2⟩ := bounds S
  refine ⟨?_,k1,p1,k2,p2,fun strict => ⟨one_side S strict, one_side (univ \ S) ?_⟩⟩
  · have hi := count_inside t h S (univ : Finset E)
    simp only [deg, Nat.cast_ofNat, Finset.sum_const, nsmul_eq_mul] at hi
    have hs := card_inter_add_card_sdiff S A
    unfold imb
    rcases le_or_gt 0 (((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)) with sg | sg
    · rw [abs_of_nonneg sg]
      omega
    · rw [abs_of_neg sg]
      omega
  · have same : cut t h (univ \ S) (univ : Finset E) = cut t h S univ := by
      ext e
      simp only [cut, mem_filter, mem_univ, true_and, mem_sdiff]
      tauto
    rw [same, imb_compl S A bal, abs_neg]
    exact strict

end FivePartitionProof

open FivePartitionProof

private theorem frontierOddnessSix : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (t h : E → V) (c : E → Fin 4) (Z : Finset V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Full : Prop := ∃ f : E → K, (∀ v : V, BI f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
    let Cut : Finset V → Finset E := fun S =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let Circ2 : (E → ZMod 2) → Prop := fun g =>
      ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
    let HasCycle : Finset V → Prop := fun S =>
      ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
        (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 g
    let CycConn : ℕ → Prop := fun k => ∀ S : Finset V, HasCycle S →
      HasCycle ((Finset.univ : Finset V) \ S) → k ≤ (Cut S).card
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
    (∀ v : V, Deg v = 3) → CanonColor → Z.card ≤ 6 → CycConn 12 → Full) := by
  classical
  intro V E _ _ _ _ t h c Z
  dsimp only
  intro deg canon hz conn12
  let D : Finset E := univ.filter fun e => c e = (1 : Fin 4)
  let B : Finset E := univ.filter fun e => c e = (2 : Fin 4)
  let G : Finset E := univ.filter fun e => c e ≠ (1 : Fin 4)
  have dMem (e : E) : e ∈ D ↔ c e = 1 := by simp [D]
  have bMem (e : E) : e ∈ B ↔ c e = 2 := by simp [B]
  have gMem (e : E) : e ∈ G ↔ c e ≠ 1 := by simp [G]
  have hMem (e : E) : e ∈ D ∪ B ↔ c e = 1 ∨ c e = 2 := by
    simp only [mem_union, dMem, bMem]
  have hd (v : V) : degOn t h D v = 1 := by
    simpa only [degOn, D, filter_filter, and_comm] using canon.1 v
  have hb (v : V) : degOn t h B v = if v ∈ Z then 0 else 1 := by
    by_cases vz : v ∈ Z
    · simpa only [degOn, B, filter_filter, and_comm, ite_eq_left vz] using (canon.2.2.1 v vz).1
    · simpa only [degOn, B, filter_filter, and_comm, ite_eq_right vz] using (canon.2.1 v vz).1
  have hD : Disjoint D B := by
    refine disjoint_left.mpr fun e d b => ?_
    exact (by decide : (1 : Fin 4) ≠ 2) ((dMem e).mp d |>.symm.trans ((bMem e).mp b))
  have hG : Disjoint D G := disjoint_left.mpr fun e d g =>
    (gMem e).mp g ((dMem e).mp d)
  have sub : B ⊆ G := fun e b => (gMem e).mpr fun eq =>
    (by decide : (2 : Fin 4) ≠ 1) (((bMem e).mp b).symm.trans eq)
  have union : D ∪ G = univ := by
    ext e
    simp [dMem, gMem, em]
  have sep : ∀ z ∈ Z, ∀ u ∈ Z, Reach t h G z u → z = u := by
    intro z hz u uz reach
    apply canon.2.2.2.2 z hz u uz
    refine Relation.ReflTransGen.mono ?_ z u reach
    rintro x y ⟨e, he, ep⟩
    exact ⟨e, (gMem e).mp he, ep⟩
  let Good (A : Finset V) : Prop :=
    ∀ e, (c e = (1 : Fin 4) ∨ c e = (2 : Fin 4)) → ¬ (t e ∈ A ↔ h e ∈ A)
  let C (S : Finset V) := cut t h S (univ : Finset E)
  have cut_partition (S : Finset V) : (cut t h S D).card + (cut t h S B).card ≤ (C S).card := by
    rw [← cut_union t h S D B hD]
    exact card_le_card (Finset.filter_subset_filter _ (subset_univ _))
  obtain ⟨A, ha⟩ := partition_exists t h D B hD (fun v => by rw [hd])
    (fun v => by rw [hb]; split <;> omega)
  have ha' : Good A := fun e he => ha e ((hMem e).mpr he)
  apply six_balanced_valuation V E t h deg
  refine ⟨A, fun S => ?_⟩
  by_contra hNot
  have bad : (3 : ℤ) * ((C S).card : ℤ) < 5 * |imb S A| := lt_of_not_ge hNot
  have paD : FlowOn t h D A := fun e he => ha' e (Or.inl ((dMem e).mp he))
  have paB : FlowOn t h B A := fun e he => ha' e (Or.inr ((bMem e).mp he))
  obtain ⟨bal, laws⟩ := cut_laws t h D B G Z A hd hb deg hG union sub sep paD paB
  have law := laws S
  dsimp only at law
  obtain ⟨dp, ka, ap, kb, bp, cyc⟩ := law
  have hcy := cyc bad
  have hzbal : imb Z A = 0 := by
    obtain ⟨u, v, hu, hv, huv, he⟩ := signed_two t h B Z hb univ A paB
    simp [cut] at huv
    rw [univ_inter, bal] at he
    omega
  have hq : |imb (S ∩ Z) A| ≤ 3 := by
    have hcard := Finset.card_sdiff_add_card_inter Z A
    have hpos : (S ∩ Z) ∩ A ⊆ Z ∩ A := by
      intro v hv
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2, (mem_inter.mp hv).2⟩
    have hneg : (S ∩ Z) \ A ⊆ Z \ A := by
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
    have hp := card_le_card hpos
    have hn := card_le_card hneg
    unfold imb at hzbal ⊢
    rw [abs_le]
    omega
  have hcut : (12 : ℤ) ≤ (C S).card := by
    exact_mod_cast conn12 S hcy.1 hcy.2
  have hcolors : ((cut t h S D).card : ℤ) + (cut t h S B).card ≤ (C S).card := by
    exact_mod_cast cut_partition S
  dsimp only [C] at bad hcut hcolors
  omega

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

private theorem frontierCubicSplitting : (by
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

private noncomputable def FrontierBI {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ZMod 5) (x : V) : ZMod 5 :=
    ∑ e : E, ((if t e = x then f e else (0 : ZMod 5)) - (if h e = x then f e else (0 : ZMod 5)))
private noncomputable def FrontierFull {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → ZMod 5, (∀ v : V, FrontierBI t h f v = (0 : ZMod 5)) ∧ ∀ e : E, f e ≠ (0 : ZMod 5)
private noncomputable def FrontierCut {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
private noncomputable def FrontierClosed {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, (FrontierCut t h S).card ≠ 1
private noncomputable def FrontierDeg {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
private noncomputable def FrontierCubic {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, FrontierDeg t h v = 3
private noncomputable def FrontierCirc2 {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
private noncomputable def FrontierHasCycle {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Prop :=
    ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ FrontierCirc2 t h g
private noncomputable def FrontierCycConn {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, FrontierHasCycle t h S →
      FrontierHasCycle t h ((Finset.univ : Finset V) \ S) → k ≤ (FrontierCut t h S).card
private noncomputable def FrontierGirthGe {V E : Type} [Fintype E] [DecidableEq V] (k : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, FrontierCirc2 t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      k ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
private noncomputable def FrontierDegC {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (col : Fin 4) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
private noncomputable def FrontierAdjF2 {V E : Type} (t h : E → V) (c : E → Fin 4) (x y : V) : Prop :=
    ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
private noncomputable def FrontierCanonColor {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (Z : Finset V) : Prop :=
    (∀ v : V, FrontierDegC t h c (1 : Fin 4) v = 1) ∧
    (∀ v : V, v ∉ Z → FrontierDegC t h c (2 : Fin 4) v = 1 ∧
      FrontierDegC t h c (0 : Fin 4) v + FrontierDegC t h c (3 : Fin 4) v = 1) ∧
    (∀ z ∈ Z, FrontierDegC t h c (2 : Fin 4) z = 0 ∧
      FrontierDegC t h c (0 : Fin 4) z = 1 ∧ FrontierDegC t h c (3 : Fin 4) z = 1) ∧
    (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (FrontierAdjF2 t h c) z₁ z₂ → z₁ = z₂)
private def FrontierColorBound {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (n : ℕ) : Prop :=
  ∃ (c : E → Fin 4) (Z : Finset V), FrontierCanonColor t h c Z ∧ Z.card ≤ n

open FiveFlowValuationProof in
theorem oddnessSixFrontierOfReductions :
  (∀ (n m : ℕ) (t h : Fin m → Fin n),
    FrontierClosed t h → FrontierCubic t h → ¬ FrontierFull t h →
    (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'), n' < n →
      FrontierClosed t' h' → FrontierCubic t' h' → FrontierFull t' h') →
    FrontierCycConn 6 t h ∧ FrontierGirthGe 6 t h) →
  (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    FrontierClosed t h → FrontierCubic t h → FrontierCycConn 6 t h → FrontierGirthGe 6 t h →
    FrontierColorBound t h 4 → FrontierFull t h) →
  (by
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
  let DegC (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (col : Fin 4) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
  let AdjF2 (V E : Type) (t h : E → V) (c : E → Fin 4) (x y : V) : Prop :=
    ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
  let CanonColor (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (Z : Finset V) : Prop :=
    (∀ v : V, DegC V E t h c (1 : Fin 4) v = 1) ∧
    (∀ v : V, v ∉ Z → DegC V E t h c (2 : Fin 4) v = 1 ∧
      DegC V E t h c (0 : Fin 4) v + DegC V E t h c (3 : Fin 4) v = 1) ∧
    (∀ z ∈ Z, DegC V E t h c (2 : Fin 4) z = 0 ∧
      DegC V E t h c (0 : Fin 4) z = 1 ∧ DegC V E t h c (3 : Fin 4) z = 1) ∧
    (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 V E t h c) z₁ z₂ → z₁ = z₂)
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  exact (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → CycConn V E 6 t h → GirthGe V E 6 t h →
      (¬ ∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 4) →
      (¬ CycConn V E 12 t h ∨ ¬ ∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) →
      Full V E t h) →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r)) := by
  classical
  intro kochol oddFour
  dsimp only
  intro frontier V E _ _ _ _ t h alt
  by_cases hf : ∃ f : E → ZMod 5, (∀ v, modInc t h f v = 0) ∧ ∀ e, f e ≠ 0
  · obtain ⟨f, hb, hn⟩ := hf
    exact liftMod t h f hb hn
  · obtain ⟨n, m, t', h', closed, cubic, bad⟩ := frontierCubicSplitting V E t h alt hf
    let P (n : ℕ) := ∃ (m : ℕ) (t h : Fin m → Fin n),
      FrontierClosed t h ∧ FrontierCubic t h ∧ ¬ FrontierFull t h
    have ex : ∃ n, P n := ⟨n, m, t', h', closed, cubic, bad⟩
    obtain ⟨m₀, t₀, h₀, hc, hd, hn⟩ := Nat.find_spec ex
    have smaller (n' m' : ℕ) (t' h' : Fin m' → Fin n') (hn' : n' < Nat.find ex)
        (hc' : FrontierClosed t' h') (hd' : FrontierCubic t' h') : FrontierFull t' h' := by
      by_contra bad'
      exact (Nat.find_min ex hn') ⟨m', t', h', hc', hd', bad'⟩
    obtain ⟨conn, girth⟩ := kochol (Nat.find ex) m₀ t₀ h₀ hc hd hn smaller
    exfalso
    apply hn
    by_cases four : FrontierColorBound t₀ h₀ 4
    · exact oddFour _ _ t₀ h₀ hc hd conn girth four
    · by_cases conn12 : FrontierCycConn 12 t₀ h₀
      · by_cases six : FrontierColorBound t₀ h₀ 6
        · obtain ⟨c, Z, hcan, hcard⟩ := six
          exact frontierOddnessSix _ _ t₀ h₀ c Z hd hcan hcard conn12
        · exact frontier _ _ t₀ h₀ hc hd conn girth four (Or.inr six)
      · exact frontier _ _ t₀ h₀ hc hd conn girth four (Or.inl conn12)

theorem Conjectures.FiveFlow.OddnessSixFrontierEndpoint : (by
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
  let DegC (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (col : Fin 4) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
  let AdjF2 (V E : Type) (t h : E → V) (c : E → Fin 4) (x y : V) : Prop :=
    ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
  let CanonColor (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (Z : Finset V) : Prop :=
    (∀ v : V, DegC V E t h c (1 : Fin 4) v = 1) ∧
    (∀ v : V, v ∉ Z → DegC V E t h c (2 : Fin 4) v = 1 ∧
      DegC V E t h c (0 : Fin 4) v + DegC V E t h c (3 : Fin 4) v = 1) ∧
    (∀ z ∈ Z, DegC V E t h c (2 : Fin 4) z = 0 ∧
      DegC V E t h c (0 : Fin 4) z = 1 ∧ DegC V E t h c (3 : Fin 4) z = 1) ∧
    (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 V E t h c) z₁ z₂ → z₁ = z₂)
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  exact (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → CycConn V E 6 t h → GirthGe V E 6 t h →
      (¬ ∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 4) →
      (¬ CycConn V E 12 t h ∨ ¬ ∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) →
      Full V E t h) →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r)) := by
  exact oddnessSixFrontierOfReductions Conjectures.FiveFlow.KocholFiveCutReduction Conjectures.FiveFlow.MazzuoccoloSteffenOddnessFour
