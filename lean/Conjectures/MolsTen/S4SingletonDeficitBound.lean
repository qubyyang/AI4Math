import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin

theorem Conjectures.MolsTen.S4SingletonDeficitBound : (by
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
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let qMult : (Label → ℕ) → ℕ := fun t =>
    (Finset.univ.filter (fun x : Label => 2 ≤ t x)).card
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    (∑ b ∈ Finset.univ.filter (fun b : Label => 2 ≤ tB L b), ((3 * tB L b - 2) - qMult (tC L)) ≤ 10 - qMult (tC L)) ∧
    (∑ c ∈ Finset.univ.filter (fun c : Label => 2 ≤ tC L c), ((3 * tC L c - 2) - qMult (tB L)) ≤ 10 - qMult (tB L)))) := by
  classical
  dsimp only
  intro L hArray hBlock _
  let BlockPoint (p : Fin 10 × Fin 10) :=
    (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4
  let FarPoint (p : Fin 10 × Fin 10) :=
    4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val
  have fibre (index : Fin 10 × Fin 10 → Fin 10)
      (hIndex : ∀ a : Fin 3, Function.Bijective (fun p => (index p, L a p)))
      (i : Fin 10) :
      1 ≤ ((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card ∧
      ((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card ≤ 4 ∧
      ((Finset.univ.filter FarPoint).filter (fun p => index p = i)).card =
        2 * (((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card - 1) := by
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
        (if FarPoint p then 1 else 0) +
          (if (L 0 p).val < 4 then 1 else 0) +
          (if (L 1 p).val < 4 then 1 else 0) +
          (if (L 2 p).val < 4 then 1 else 0) =
          1 + 2 * (if BlockPoint p then 1 else 0 : ℕ) := by
      have saturated := hBlock p
      simp only [FarPoint, BlockPoint, ← Nat.not_lt]
      by_cases h0 : (L 0 p).val < 4 <;>
        by_cases h1 : (L 1 p).val < 4 <;>
        by_cases h2 : (L 2 p).val < 4 <;>
        simp [h0, h1, h2] at saturated ⊢
    have summed :=
      Finset.sum_congr (s₁ := S) rfl (fun p _ => pointCount p)
    have count :
        (S.filter FarPoint).card + (S.filter (fun p => (L 0 p).val < 4)).card +
          (S.filter (fun p => (L 1 p).val < 4)).card +
          (S.filter (fun p => (L 2 p).val < 4)).card =
        S.card + 2 * (S.filter BlockPoint).card := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using summed
    have upper : (S.filter BlockPoint).card ≤ 4 := by
      calc
        (S.filter BlockPoint).card ≤ (S.filter (fun p => (L 0 p).val < 4)).card :=
          Finset.card_le_card (fun p hp =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
        _ = 4 := markedSize 0
    rw [size, markedSize 0, markedSize 1, markedSize 2] at count
    rw [Finset.filter_comm Finset.univ (p := BlockPoint) (q := fun p => index p = i),
      Finset.filter_comm Finset.univ (p := FarPoint) (q := fun p => index p = i)]
    change 1 ≤ (S.filter BlockPoint).card ∧ (S.filter BlockPoint).card ≤ 4 ∧
      (S.filter FarPoint).card = 2 * ((S.filter BlockPoint).card - 1)
    omega
  let Block := Finset.univ.filter BlockPoint
  let Far := Finset.univ.filter FarPoint
  let t (index : Fin 10 × Fin 10 → Fin 10) (i : Fin 10) :=
    (Block.filter (fun p => index p = i)).card
  have bound (index other : Fin 10 × Fin 10 → Fin 10)
      (hIndex : ∀ a : Fin 3, Function.Bijective (fun p => (index p, L a p)))
      (hOther : ∀ a : Fin 3, Function.Bijective (fun p => (other p, L a p)))
      (hPair : Function.Injective (fun p => (index p, other p))) :
      (∑ i ∈ Finset.univ.filter (fun i => 2 ≤ t index i),
        ((3 * t index i - 2) - (Finset.univ.filter (fun j => 2 ≤ t other j)).card)) ≤
        10 - (Finset.univ.filter (fun j => 2 ≤ t other j)).card := by
    let M := Finset.univ.filter (fun j => 2 ≤ t other j)
    let S := Block.filter (fun p => other p ∉ M)
    change (∑ i ∈ Finset.univ.filter (fun i => 2 ≤ t index i),
      ((3 * t index i - 2) - M.card)) ≤ 10 - M.card
    have farMulti (p : Fin 10 × Fin 10) (hp : p ∈ Far) : other p ∈ M := by
      have positive : 0 < (Far.filter (fun q => other q = other p)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have count := (fibre other hOther (other p)).2.2
      change (Far.filter (fun q => other q = other p)).card = 2 * (t other (other p) - 1) at count
      have ht : 2 ≤ t other (other p) := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have localBound (i : Fin 10) :
        (3 * t index i - 2) - M.card ≤ (S.filter (fun p => index p = i)).card := by
      let R := Block.filter (fun p => index p = i)
      let F := Far.filter (fun p => index p = i)
      let U := R.filter (fun p => other p ∈ M)
      have disjoint : Disjoint U F := by
        refine Finset.disjoint_left.mpr ?_
        intro p hp hfar
        have hpB : p ∈ Block := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hpF : p ∈ Far := (Finset.mem_filter.mp hfar).1
        exact (Nat.not_lt.mpr (Finset.mem_filter.mp hpF).2.1)
          (Finset.mem_filter.mp hpB).2.1
      have capacity : (U ∪ F).card ≤ M.card := by
        refine Finset.card_le_card_of_injOn other ?_ ?_
        · intro p hp
          rcases Finset.mem_union.mp hp with h | h
          · exact (Finset.mem_filter.mp h).2
          · exact farMulti p (Finset.mem_filter.mp h).1
        · have onIndex (p : Fin 10 × Fin 10) (hp : p ∈ U ∪ F) : index p = i := by
            rcases Finset.mem_union.mp hp with h | h
            · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
            · exact (Finset.mem_filter.mp h).2
          intro p hp q hq he
          exact hPair (Prod.ext ((onIndex p hp).trans (onIndex q hq).symm) he)
      rw [Finset.card_union_of_disjoint disjoint] at capacity
      have count := (fibre index hIndex i).2.2
      change F.card = 2 * (t index i - 1) at count
      have partition := Finset.card_filter_add_card_filter_not
        (s := R) (p := fun p => other p ∈ M)
      change U.card + (R.filter (fun p => other p ∉ M)).card = t index i at partition
      change (3 * t index i - 2) - M.card ≤
        ((Block.filter (fun p => other p ∉ M)).filter (fun p => index p = i)).card
      rw [Finset.filter_comm Block (p := fun p => other p ∉ M) (q := fun p => index p = i)]
      change (3 * t index i - 2) - M.card ≤ (R.filter (fun p => other p ∉ M)).card
      omega
    have singleCapacity : S.card ≤ 10 - M.card := by
      let N := (Finset.univ : Finset (Fin 10)) \ M
      have cardN : N.card = 10 - M.card := by
        change ((Finset.univ : Finset (Fin 10)) \ M).card = 10 - M.card
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ M)]
        simp
      rw [← cardN]
      refine Finset.card_le_card_of_injOn other ?_ ?_
      · intro p hp
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p hp q hq he
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        have ht : t other (other p) ≤ 1 := by
          have hlt : ¬ 2 ≤ t other (other p) :=
            fun h => hp'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        exact Finset.card_le_one.mp ht p (Finset.mem_filter.mpr ⟨hp'.1, rfl⟩)
          q (Finset.mem_filter.mpr ⟨hq'.1, he.symm⟩)
    calc
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => 2 ≤ t index i),
          (S.filter (fun p => index p = i)).card :=
        Finset.sum_le_sum (fun i _ => localBound i)
      _ ≤ S.card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 10 - M.card := singleCapacity
  constructor
  · exact bound Prod.fst Prod.snd hArray.1 hArray.2.1 (fun _ _ h => h)
  · exact bound Prod.snd Prod.fst hArray.2.1 hArray.1 (fun _ _ h =>
      Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
