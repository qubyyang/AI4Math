import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin

namespace Conjectures.MolsTen.S3FarTraceProof

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label
private abbrev Index := Point → Label

private def saturated (L : Levels) : Prop :=
  ∀ p : Point, ((((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
    (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
    (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3))

private abbrev blockPoint (L : Levels) (p : Point) : Prop :=
  (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3

private abbrev farPoint (L : Levels) (p : Point) : Prop :=
  3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val

private def block (L : Levels) : Finset Point :=
  Finset.univ.filter (blockPoint L)

private def far (L : Levels) : Finset Point :=
  Finset.univ.filter (farPoint L)

private def trace (L : Levels) (index : Index) (i : Label) : ℕ :=
  ((block L).filter (fun p => index p = i)).card

private def indexed (L : Levels) (index : Index) : Prop :=
  ∀ a : Axis, Function.Bijective (fun p => (index p, L a p))

-- Each fibre has ten points and three marks of each of the three kinds.
private theorem fibre (L : Levels) (hBlock : saturated L)
    (index : Index) (hIndex : indexed L index) (i : Label) :
    trace L index i ≤ 3 ∧
      ((far L).filter (fun p => index p = i)).card = 2 * trace L index i + 1 := by
  classical
  unfold trace block far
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
  have markedSize (a : Fin 3) : (S.filter (fun p => (L a p).val < 3)).card = 3 := by
    simpa [Finset.mem_Iio, Fin.lt_def] using cardOn a (Finset.Iio (3 : Fin 10))
  have pointCount (p : Point) :
      (if farPoint L p then 1 else 0) +
        (if (L 0 p).val < 3 then 1 else 0) +
        (if (L 1 p).val < 3 then 1 else 0) +
        (if (L 2 p).val < 3 then 1 else 0) =
        1 + 2 * (if blockPoint L p then 1 else 0 : ℕ) := by
    have saturated := hBlock p
    simp only [farPoint, blockPoint, ← Nat.not_lt]
    by_cases h0 : (L 0 p).val < 3 <;>
      by_cases h1 : (L 1 p).val < 3 <;>
      by_cases h2 : (L 2 p).val < 3 <;>
      simp [h0, h1, h2] at saturated ⊢
  have summed :=
    Finset.sum_congr (s₁ := S) rfl (fun p _ => pointCount p)
  have count :
      (S.filter (farPoint L)).card + (S.filter (fun p => (L 0 p).val < 3)).card +
        (S.filter (fun p => (L 1 p).val < 3)).card +
        (S.filter (fun p => (L 2 p).val < 3)).card =
      S.card + 2 * (S.filter (blockPoint L)).card := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using summed
  have upper : (S.filter (blockPoint L)).card ≤ 3 := by
    calc
      (S.filter (blockPoint L)).card ≤ (S.filter (fun p => (L 0 p).val < 3)).card :=
        Finset.card_le_card (fun p hp =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
      _ = 3 := markedSize 0
  rw [size, markedSize 0, markedSize 1, markedSize 2] at count
  rw [Finset.filter_comm Finset.univ (p := (blockPoint L)) (q := fun p => index p = i),
    Finset.filter_comm Finset.univ (p := (farPoint L)) (q := fun p => index p = i)]
  change (S.filter (blockPoint L)).card ≤ 3 ∧
    (S.filter (farPoint L)).card = 2 * (S.filter (blockPoint L)).card + 1
  omega

private abbrev Profile := ℕ × ℕ × ℕ × ℕ

private def count (t : Label → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => t i = n)).card

private theorem histogram (t : Label → ℕ) (ht : ∀ i, t i ≤ 3) (g : ℕ → ℕ) :
    (∑ i : Label, g (t i)) =
      g 0 * count t 0 + g 1 * count t 1 + g 2 * count t 2 + g 3 * count t 3 := by
  have pointwise (i : Label) : g (t i) =
      (if t i = 0 then g 0 else 0) + (if t i = 1 then g 1 else 0) + (if t i = 2 then g 2 else 0) +
      (if t i = 3 then g 3 else 0) := by
    have := ht i
    have h : t i = 0 ∨ t i = 1 ∨ t i = 2 ∨ t i = 3 := by omega
    rcases h with h | h | h | h <;> simp [h]
  calc
    _ = ∑ i : Label, ((if t i = 0 then g 0 else 0) + (if t i = 1 then g 1 else 0) + (if t i = 2 then g 2 else 0) +
        (if t i = 3 then g 3 else 0)) :=
      Finset.sum_congr rfl (fun i _ => pointwise i)
    _ = _ := by
      simp only [Finset.sum_add_distrib, count, Finset.card_filter, Finset.mul_sum,
        mul_ite, mul_one, mul_zero]

private def profile (t : Label → ℕ) : Profile :=
  (count t 0, count t 1, count t 2, count t 3)

private def q3 : Profile := (6, 0, 3, 1)
private def q4 : Profile := (5, 2, 2, 1)
private def q5 : Profile := (4, 4, 1, 1)
private def q6 : Profile := (3, 6, 0, 1)
private def q7 : Profile := (5, 1, 4, 0)
private def q8 : Profile := (4, 3, 3, 0)
private def q9 : Profile := (3, 5, 2, 0)
private def q10 : Profile := (2, 7, 1, 0)
private def q11 : Profile := (1, 9, 0, 0)

private def survivorList : List (Profile × Profile) := [(q3,q6), (q6,q3), (q3,q9), (q9,q3), (q3,q10), (q10,q3),
      (q3,q11), (q11,q3), (q4,q6), (q6,q4), (q4,q9), (q9,q4),
      (q4,q10), (q10,q4), (q4,q11), (q11,q4), (q5,q6), (q6,q5),
      (q5,q9), (q9,q5), (q5,q10), (q10,q5), (q5,q11), (q11,q5),
      (q6,q6), (q6,q7), (q7,q6), (q6,q8), (q8,q6), (q6,q9),
      (q9,q6), (q6,q10), (q10,q6), (q6,q11), (q11,q6), (q7,q9),
      (q9,q7), (q7,q10), (q10,q7), (q7,q11), (q11,q7), (q8,q8),
      (q8,q9), (q9,q8), (q8,q10), (q10,q8), (q8,q11), (q11,q8),
      (q9,q9), (q9,q10), (q10,q9), (q9,q11), (q11,q9), (q10,q10),
      (q10,q11), (q11,q10), (q11,q11)]

private def survivors : Finset (Profile × Profile) := {(q3,q6), (q6,q3), (q3,q9), (q9,q3), (q3,q10), (q10,q3),
      (q3,q11), (q11,q3), (q4,q6), (q6,q4), (q4,q9), (q9,q4),
      (q4,q10), (q10,q4), (q4,q11), (q11,q4), (q5,q6), (q6,q5),
      (q5,q9), (q9,q5), (q5,q10), (q10,q5), (q5,q11), (q11,q5),
      (q6,q6), (q6,q7), (q7,q6), (q6,q8), (q8,q6), (q6,q9),
      (q9,q6), (q6,q10), (q10,q6), (q6,q11), (q11,q6), (q7,q9),
      (q9,q7), (q7,q10), (q10,q7), (q7,q11), (q11,q7), (q8,q8),
      (q8,q9), (q9,q8), (q8,q10), (q10,q8), (q8,q11), (q11,q8),
      (q9,q9), (q9,q10), (q10,q9), (q9,q11), (q11,q9), (q10,q10),
      (q10,q11), (q11,q10), (q11,q11)}

private theorem survivorList_toFinset : survivorList.toFinset = survivors := by
  simp only [survivorList, survivors, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]

private theorem sum_fibres (S : Finset Point) (index : Index) :
    (∑ i : Label, (S.filter (fun p => index p = i)).card) = S.card := by
  simpa using Finset.sum_card_fiberwise_eq_card_filter S Finset.univ index

private theorem trace_sum (L : Levels) (index : Index) (hCard : (block L).card = 9) :
    (∑ i : Label, trace L index i) = 9 :=
  (sum_fibres (block L) index).trans hCard

private theorem union_degree (L : Levels) (hBlock : saturated L)
    (index : Index) (hIndex : indexed L index) (i : Label) :
    ((block L ∪ far L).filter (fun p => index p = i)).card =
      3 * trace L index i + 1 := by
  have disjoint : Disjoint (block L) (far L) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hb := (Finset.mem_filter.mp hp).2
    have hf := (Finset.mem_filter.mp hq).2
    exact (Nat.not_lt.mpr hf.1) hb.1
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have h := (fibre L hBlock index hIndex i).2
  change trace L index i + ((far L).filter (fun p => index p = i)).card = _
  omega

-- Count the selected points by the opposite coordinate. Each opposite fibre
-- contributes at most its degree and at most one point per selected label.
private theorem subset_bound (S : Finset Point) (index other : Index)
    (hPair : Function.Injective (fun p => (index p, other p)))
    (R : Finset Label) :
    (∑ i ∈ R, (S.filter (fun p => index p = i)).card) ≤
      ∑ j : Label, min R.card (S.filter (fun p => other p = j)).card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter, ← sum_fibres _ other]
  refine Finset.sum_le_sum (fun j _ => le_min ?_ ?_)
  · refine Finset.card_le_card_of_injOn index ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    · intro p hp q hq he
      exact hPair (Prod.ext he ((Finset.mem_filter.mp hp).2.trans
        (Finset.mem_filter.mp hq).2.symm))
  · exact Finset.card_le_card (fun p hp => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩)

private theorem degree_bound (L : Levels) (hBlock : saturated L) (index other : Index)
    (hIndex : indexed L index) (hOther : indexed L other)
    (hPair : Function.Injective (fun p => (index p, other p))) (R : Finset Label) :
    (∑ i ∈ R, (3 * trace L index i + 1)) ≤
      ∑ j : Label, min R.card (3 * trace L other j + 1) := by
  simpa only [union_degree L hBlock index hIndex, union_degree L hBlock other hOther]
    using subset_bound (block L ∪ far L) index other hPair R

-- Two degree-ten fibres would contribute twenty points, but an opposite
-- fibre can meet both only if its trace is positive.
private theorem at_most_one (L : Levels) (hBlock : saturated L) (hCard : (block L).card = 9)
    (index other : Index) (hIndex : indexed L index) (hOther : indexed L other)
    (hPair : Function.Injective (fun p => (index p, other p))) :
    count (trace L index) 3 ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hb := degree_bound L hBlock index other hIndex hOther hPair {i, j}
  have hTwo : ({i, j} : Finset Label).card = 2 := by simp [hne]
  rw [hTwo, Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hi', hj'] at hb
  have hCap : (∑ j : Label, min 2 (3 * trace L other j + 1)) ≤
      ∑ j : Label, (1 + trace L other j) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    by_cases hk : trace L other k = 0
    · simp [hk]
    · have h := min_le_left (2 : ℕ) (3 * trace L other k + 1)
      omega
  rw [Finset.sum_add_distrib, trace_sum L other hCard] at hCap
  simp at hCap
  omega

private def profiles : Finset Profile := {q3, q4, q5, q6, q7, q8, q9, q10, q11}

private theorem profile_mem (t : Label → ℕ) (ht : ∀ i, t i ≤ 3)
    (hSum : (∑ i : Label, t i) = 9) (hThree : count t 3 ≤ 1) :
    profile t ∈ profiles := by
  have hCount : count t 0 + count t 1 + count t 2 + count t 3 = 10 := by
    simpa using (histogram t ht (fun _ => 1)).symm
  have hWeight : count t 1 + 2 * count t 2 + 3 * count t 3 = 9 := by
    simpa using (histogram t ht id).symm.trans hSum
  have hTwo : count t 2 = 0 ∨ count t 2 = 1 ∨ count t 2 = 2 ∨
      count t 2 = 3 ∨ count t 2 = 4 := by omega
  have hd : count t 3 = 0 ∨ count t 3 = 1 := by omega
  simp only [profiles, profile, q3, q4, q5, q6, q7, q8, q9, q10, q11,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases hTwo with hc | hc | hc | hc | hc <;> rcases hd with hd | hd <;>
    simp [hc, hd] <;> omega

private def profileSum (p : Profile) (g : ℕ → ℕ) : ℕ :=
  g 0 * p.1 + g 1 * p.2.1 + g 2 * p.2.2.1 + g 3 * p.2.2.2

private def thresholdBound (p q : Profile) (k : ℕ) : Prop :=
  profileSum p (fun n => if k ≤ n then 3 * n + 1 else 0) ≤
    profileSum q (fun n => min (profileSum p (fun m => if k ≤ m then 1 else 0)) (3 * n + 1))

private def permits (p q : Profile) : Prop :=
  thresholdBound p q 1 ∧ thresholdBound p q 2 ∧ thresholdBound p q 3

private instance (p q : Profile) (k : ℕ) : Decidable (thresholdBound p q k) := by
  unfold thresholdBound
  infer_instance

private instance (p q : Profile) : Decidable (permits p q) := by
  unfold permits
  infer_instance

private theorem permits_of_degrees (L : Levels) (hBlock : saturated L)
    (index other : Index) (hIndex : indexed L index) (hOther : indexed L other)
    (hPair : Function.Injective (fun p => (index p, other p))) :
    permits (profile (trace L index)) (profile (trace L other)) := by
  let t := trace L index
  let u := trace L other
  have ht (i) : t i ≤ 3 := (fibre L hBlock index hIndex i).1
  have hu (j) : u j ≤ 3 := (fibre L hBlock other hOther j).1
  have bound (k : ℕ) : thresholdBound (profile t) (profile u) k := by
    let R := Finset.univ.filter (fun i => k ≤ t i)
    have h := degree_bound L hBlock index other hIndex hOther hPair R
    change (∑ i ∈ R, (3 * t i + 1)) ≤ ∑ j : Label, min R.card (3 * u j + 1) at h
    have size : R.card = profileSum (profile t) (fun n => if k ≤ n then 1 else 0) := by
      rw [Finset.card_filter]
      exact histogram t ht (fun n => if k ≤ n then 1 else 0)
    unfold R at h
    rw [Finset.sum_filter] at h
    change (∑ i : Label, (if k ≤ t i then 3 * t i + 1 else 0)) ≤
      ∑ j : Label, min R.card (3 * u j + 1) at h
    rw [histogram t ht (fun n => if k ≤ n then 3 * n + 1 else 0), size,
      histogram u hu (fun n => min
        (profileSum (profile t) (fun m => if k ≤ m then 1 else 0)) (3 * n + 1))] at h
    exact h
  exact ⟨bound 1, bound 2, bound 3⟩

private theorem screen (p q : Profile) (hp : p ∈ profiles) (hq : q ∈ profiles)
    (hpq : permits p q) : (p, q) ∈ survivors := by
  rw [← survivorList_toFinset, List.mem_toFinset]
  simp only [profiles, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact False.elim ((show ¬ _ from by decide) hpq)
    | decide

end Conjectures.MolsTen.S3FarTraceProof

open Conjectures.MolsTen.S3FarTraceProof in
theorem Conjectures.MolsTen.S3FarTraceAndGaleRyser : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock3 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
      (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
      (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3))
  let Blk3 : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3)
  let tB3 : Levels → Label → ℕ := fun L b =>
    ((Blk3 L).filter (fun p : Point => p.1 = b)).card
  let tC3 : Levels → Label → ℕ := fun L c =>
    ((Blk3 L).filter (fun p : Point => p.2 = c)).card
  let Prof3 : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 0)).card,
     (Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card)
  let Far3 : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => 3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val)
  let q3 : ℕ × ℕ × ℕ × ℕ := (6, 0, 3, 1)
  let q4 : ℕ × ℕ × ℕ × ℕ := (5, 2, 2, 1)
  let q5 : ℕ × ℕ × ℕ × ℕ := (4, 4, 1, 1)
  let q6 : ℕ × ℕ × ℕ × ℕ := (3, 6, 0, 1)
  let q7 : ℕ × ℕ × ℕ × ℕ := (5, 1, 4, 0)
  let q8 : ℕ × ℕ × ℕ × ℕ := (4, 3, 3, 0)
  let q9 : ℕ × ℕ × ℕ × ℕ := (3, 5, 2, 0)
  let q10 : ℕ × ℕ × ℕ × ℕ := (2, 7, 1, 0)
  let q11 : ℕ × ℕ × ℕ × ℕ := (1, 9, 0, 0)
  let Surv3GR : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) := ({(q3,q6), (q6,q3), (q3,q9), (q9,q3), (q3,q10), (q10,q3),
      (q3,q11), (q11,q3), (q4,q6), (q6,q4), (q4,q9), (q9,q4),
      (q4,q10), (q10,q4), (q4,q11), (q11,q4), (q5,q6), (q6,q5),
      (q5,q9), (q9,q5), (q5,q10), (q10,q5), (q5,q11), (q11,q5),
      (q6,q6), (q6,q7), (q7,q6), (q6,q8), (q8,q6), (q6,q9),
      (q9,q6), (q6,q10), (q10,q6), (q6,q11), (q11,q6), (q7,q9),
      (q9,q7), (q7,q10), (q10,q7), (q7,q11), (q11,q7), (q8,q8),
      (q8,q9), (q9,q8), (q8,q10), (q10,q8), (q8,q11), (q11,q8),
      (q9,q9), (q9,q10), (q10,q9), (q9,q11), (q11,q9), (q10,q10),
      (q10,q11), (q11,q10), (q11,q11)} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
  exact (∀ L : Levels, IsArray L → HasBlock3 L → (Blk3 L).card = 9 →
    (Far3 L).card = 28 ∧
    (∀ b : Label, tB3 L b ≤ 3 ∧ ((Far3 L).filter (fun p : Point => p.1 = b)).card = 2 * tB3 L b + 1) ∧
    (∀ c : Label, tC3 L c ≤ 3 ∧ ((Far3 L).filter (fun p : Point => p.2 = c)).card = 2 * tC3 L c + 1) ∧
    (Finset.univ.filter (fun b : Label => tB3 L b = 3)).card ≤ 1 ∧
    (Finset.univ.filter (fun c : Label => tC3 L c = 3)).card ≤ 1 ∧
    (Prof3 (tB3 L), Prof3 (tC3 L)) ∈ Surv3GR)) := by
  classical
  dsimp only
  intro L hArray hBlock hCard
  have hIndexedB : indexed L Prod.fst := hArray.1
  have hIndexedC : indexed L Prod.snd := hArray.2.1
  have hSize : (block L).card = 9 := hCard
  have hBC : Function.Injective (fun p : Point => (p.1, p.2)) := fun _ _ h => h
  have hCB : Function.Injective (fun p : Point => (p.2, p.1)) := fun _ _ h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hB := fibre L hBlock Prod.fst hIndexedB
  have hC := fibre L hBlock Prod.snd hIndexedC
  have hFar : (far L).card = 28 := by
    rw [← sum_fibres (far L) Prod.fst]
    simp only [fun i => (hB i).2, Finset.sum_add_distrib, ← Finset.mul_sum,
      trace_sum L Prod.fst hSize]
    simp
  have hThreeB := at_most_one L hBlock hSize _ _ hIndexedB hIndexedC hBC
  have hThreeC := at_most_one L hBlock hSize _ _ hIndexedC hIndexedB hCB
  refine ⟨hFar, hB, hC, hThreeB, hThreeC, ?_⟩
  change (profile (trace L Prod.fst), profile (trace L Prod.snd)) ∈ survivors
  exact screen _ _
    (profile_mem _ (fun i => (hB i).1) (trace_sum L _ hSize) hThreeB)
    (profile_mem _ (fun i => (hC i).1) (trace_sum L _ hSize) hThreeC)
    (permits_of_degrees L hBlock _ _ hIndexedB hIndexedC hBC)
