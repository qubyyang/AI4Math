import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin

theorem Conjectures.MolsTen.S4UuForcedFarStructure : (by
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
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    ProfOf (tB L) = (6, 2, 2, 0) → ProfOf (tC L) = (6, 2, 2, 0) →
    (∀ p ∈ Blk L, ((tB L p.1 = 3) → tC L p.2 = 1) ∧ ((tC L p.2 = 3) → tB L p.1 = 1) ∧
      ((tB L p.1 = 2) ↔ (tC L p.2 = 2))) ∧
    (∀ p : Point, ((p ∈ Far L) ↔ ((tB L p.1 = 3 ∧ 2 ≤ tC L p.2) ∨ (tB L p.1 = 2 ∧ tC L p.2 = 3)))))) := by
  classical
  dsimp only
  intro L hArray hBlock _ hProfileB hProfileC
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
  let B := Finset.univ.filter BlockPoint
  let F := Finset.univ.filter FarPoint
  let t (i : Fin 10 × Fin 10 → Fin 10) (x : Fin 10) :=
    (B.filter (fun p => i p = x)).card
  let labels (P : Fin 10 → Prop) [DecidablePred P] := Finset.univ.filter P
  have memLabels (P : Fin 10 → Prop) [DecidablePred P] (x : Fin 10) : x ∈ labels P ↔ P x := by
    simp [labels]
  let singles (i : Fin 10 × Fin 10 → Fin 10) := labels (fun x => t i x = 1)
  let multis (i : Fin 10 × Fin 10 → Fin 10) := labels (fun x => 2 ≤ t i x)
  let triples (i : Fin 10 × Fin 10 → Fin 10) := labels (fun x => t i x = 3)
  have degreeB := fibre Prod.fst hArray.1
  have degreeC := fibre Prod.snd hArray.2.1
  have profile (i : Fin 10 × Fin 10 → Fin 10)
      (bounds : ∀ x, 1 ≤ t i x ∧ t i x ≤ 4)
      (hProf : ((singles i).card, (labels (fun x => t i x = 2)).card,
        (triples i).card, (labels (fun x => t i x = 4)).card) = (6, 2, 2, 0)) :
      (∀ x, t i x = 1 ∨ t i x = 2 ∨ t i x = 3) ∧
        (singles i).card = 6 ∧ (multis i).card = 4 ∧ (triples i).card = 2 := by
    have one : (singles i).card = 6 := congrArg Prod.fst hProf
    have three : (triples i).card = 2 := congrArg (fun p => p.2.2.1) hProf
    have four : (labels (fun x => t i x = 4)).card = 0 :=
      congrArg (fun p => p.2.2.2) hProf
    have values (x : Fin 10) : t i x = 1 ∨ t i x = 2 ∨ t i x = 3 := by
      have hx : t i x ≠ 4 := by
        intro he
        have hp : 0 < (labels (fun y => t i y = 4)).card :=
          Finset.card_pos.mpr ⟨x, (memLabels _ _).2 he⟩
        omega
      have hb := bounds x
      omega
    have complement : labels (fun x => ¬ t i x = 1) = multis i := by
      ext x
      change x ∈ labels _ ↔ x ∈ labels _
      rw [memLabels, memLabels]
      have hb := bounds x
      omega
    have partition : (singles i).card + (labels (fun x => ¬ t i x = 1)).card = 10 := by
      simpa only [singles, labels, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10)))
          (fun x => t i x = 1)
    rw [complement] at partition
    exact ⟨values, one, by omega, three⟩
  obtain ⟨valuesB, singlesB, multisB, triplesB⟩ :=
    profile Prod.fst (fun x => ⟨(degreeB x).1, (degreeB x).2.1⟩) hProfileB
  obtain ⟨valuesC, singlesC, multisC, triplesC⟩ :=
    profile Prod.snd (fun x => ⟨(degreeC x).1, (degreeC x).2.1⟩) hProfileC
  let farFibre (i : Fin 10 × Fin 10 → Fin 10) (x : Fin 10) :=
    F.filter (fun p => i p = x)
  have farMulti (i : Fin 10 × Fin 10 → Fin 10)
      (degree : ∀ x, (farFibre i x).card = 2 * (t i x - 1))
      (p : Fin 10 × Fin 10) (hp : p ∈ F) : 2 ≤ t i (i p) := by
    have hmem : p ∈ farFibre i (i p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
    have hdeg := degree (i p)
    omega
  have farMultiB := farMulti Prod.fst (fun x => (degreeB x).2.2)
  have farMultiC := farMulti Prod.snd (fun x => (degreeC x).2.2)
  have farThree (i j : Fin 10 × Fin 10 → Fin 10)
      (joint : Function.Injective (fun p => (i p, j p)))
      (degree : ∀ x, (farFibre i x).card = 2 * (t i x - 1))
      (multi : ∀ p ∈ F, 2 ≤ t j (j p))
      (size : (multis j).card = 4)
      (p : Fin 10 × Fin 10) (hp : t i (i p) = 3) (hq : 2 ≤ t j (j p)) : p ∈ F := by
    let S := farFibre i (i p)
    have hinj : Set.InjOn j S := by
      intro a ha b hb he
      exact joint (Prod.ext
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he)
    have image : S.image j = multis j := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hx
        exact (memLabels _ _).2 (multi q (Finset.mem_filter.mp hqS).1)
      · rw [Finset.card_image_of_injOn hinj, size]
        change 4 ≤ (farFibre i (i p)).card
        rw [degree, hp]
    have hjp : j p ∈ S.image j := by
      rw [image]
      exact (memLabels _ _).2 hq
    obtain ⟨q, hqS, hjq⟩ := Finset.mem_image.mp hjp
    obtain ⟨hqF, hiq⟩ := Finset.mem_filter.mp hqS
    have he : q = p := joint (Prod.ext hiq hjq)
    exact he ▸ hqF
  have jointBC : Function.Injective (fun p : Fin 10 × Fin 10 => (p.1, p.2)) :=
    fun _ _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have jointCB : Function.Injective (fun p : Fin 10 × Fin 10 => (p.2, p.1)) :=
    fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have farThreeB :=
    farThree Prod.fst Prod.snd jointBC (fun x => (degreeB x).2.2) farMultiC multisC
  have farThreeC :=
    farThree Prod.snd Prod.fst jointCB (fun x => (degreeC x).2.2) farMultiB multisB
  have blockSingle (i j : Fin 10 × Fin 10 → Fin 10)
      (values : ∀ x, t j x = 1 ∨ t j x = 2 ∨ t j x = 3)
      (force : ∀ p, t i (i p) = 3 → 2 ≤ t j (j p) → p ∈ F)
      (p : Fin 10 × Fin 10) (hp : p ∈ B) (hi : t i (i p) = 3) : t j (j p) = 1 := by
    have hno : ¬ 2 ≤ t j (j p) := by
      intro hj
      have hFar : FarPoint p := (Finset.mem_filter.mp (force p hi hj)).2
      have hBlk : BlockPoint p := (Finset.mem_filter.mp hp).2
      exact (Nat.not_lt_of_ge hFar.1) hBlk.1
    rcases values (j p) with h | h | h <;> omega
  have blockSingleB := blockSingle Prod.fst Prod.snd valuesC farThreeB
  have blockSingleC := blockSingle Prod.snd Prod.fst valuesB farThreeC
  have singleOccupied (i j : Fin 10 × Fin 10 → Fin 10)
      (size3 : (triples i).card = 2) (size1 : (singles j).card = 6)
      (support : ∀ p ∈ B, t i (i p) = 3 → t j (j p) = 1)
      (p : Fin 10 × Fin 10) (hp : p ∈ B) (hj : t j (j p) = 1) : t i (i p) = 3 := by
    let S := B.filter (fun q => t i (i q) = 3)
    have unique (q r : Fin 10 × Fin 10) (hq : q ∈ B) (hr : r ∈ B)
        (he : j q = j r) (hsize : t j (j q) = 1) : q = r := by
      have hle : (B.filter (fun a => j a = j q)).card ≤ 1 := hsize.le
      exact Finset.card_le_one.mp hle q (Finset.mem_filter.mpr ⟨hq, rfl⟩)
        r (Finset.mem_filter.mpr ⟨hr, he.symm⟩)
    have hinj : Set.InjOn j S := by
      intro q hq r hr he
      obtain ⟨hqB, hq3⟩ := Finset.mem_filter.mp hq
      exact unique q r hqB (Finset.mem_filter.mp hr).1 he (support q hqB hq3)
    have hcard : S.card = 6 := by
      have hsum := Finset.sum_card_fiberwise_eq_card_filter B (triples i) i
      have hfilter : B.filter (fun q => i q ∈ triples i) = S := by
        ext q
        simp only [S, Finset.mem_filter, triples, memLabels]
      rw [hfilter] at hsum
      rw [← hsum]
      calc
        (∑ x ∈ triples i, (B.filter (fun q => i q = x)).card) =
            ∑ _x ∈ triples i, (3 : ℕ) :=
          Finset.sum_congr rfl (fun x hx => (memLabels _ _).1 hx)
        _ = 6 := by simp [size3]
    have image : S.image j = singles j := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hqB, hq3⟩ := Finset.mem_filter.mp hqS
        exact (memLabels _ _).2 (support q hqB hq3)
      · rw [Finset.card_image_of_injOn hinj, size1, hcard]
    have hjp : j p ∈ S.image j := by
      rw [image]
      exact (memLabels _ _).2 hj
    obtain ⟨q, hqS, he⟩ := Finset.mem_image.mp hjp
    obtain ⟨hqB, hq3⟩ := Finset.mem_filter.mp hqS
    have hpq : p = q := unique p q hp hqB he.symm hj
    exact hpq.symm ▸ hq3
  have occupiedC := singleOccupied Prod.fst Prod.snd triplesB singlesC blockSingleB
  have occupiedB := singleOccupied Prod.snd Prod.fst triplesC singlesB blockSingleC
  change (∀ p ∈ B, (t Prod.fst p.1 = 3 → t Prod.snd p.2 = 1) ∧
    (t Prod.snd p.2 = 3 → t Prod.fst p.1 = 1) ∧
    (t Prod.fst p.1 = 2 ↔ t Prod.snd p.2 = 2)) ∧
    (∀ p, p ∈ F ↔ (t Prod.fst p.1 = 3 ∧ 2 ≤ t Prod.snd p.2) ∨
      (t Prod.fst p.1 = 2 ∧ t Prod.snd p.2 = 3))
  constructor
  · intro p hp
    refine ⟨blockSingleB p hp, blockSingleC p hp, ?_, ?_⟩
    · intro hb
      rcases valuesC p.2 with hc | hc | hc
      · have := occupiedC p hp hc
        omega
      · exact hc
      · have := blockSingleC p hp hc
        omega
    · intro hc
      rcases valuesB p.1 with hb | hb | hb
      · have := occupiedB p hp hb
        omega
      · exact hb
      · have := blockSingleB p hp hb
        omega
  · have farTwoRow (b : Fin 10) (hb : t Prod.fst b = 2) :
        (farFibre Prod.fst b).image Prod.snd = triples Prod.snd := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro c hc
        have hc3 : t Prod.snd c = 3 := (memLabels _ _).1 hc
        have hp : (b, c) ∈ F := farThreeC (b, c) hc3 (show 2 ≤ t Prod.fst b by omega)
        exact Finset.mem_image.mpr ⟨(b, c), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
      · calc
          ((farFibre Prod.fst b).image Prod.snd).card ≤ (farFibre Prod.fst b).card :=
            Finset.card_image_le
          _ = 2 := by
            have hd := (degreeB b).2.2
            change (farFibre Prod.fst b).card = 2 * (t Prod.fst b - 1) at hd
            rw [hd, hb]
              _ = (triples Prod.snd).card := triplesC.symm
    intro p
    constructor
    · intro hp
      have hb := farMultiB p hp
      have hc := farMultiC p hp
      rcases valuesB p.1 with h | h | h
      · change 2 ≤ t Prod.fst p.1 at hb
        omega
      · right
        refine ⟨h, (memLabels (fun x => t Prod.snd x = 3) p.2).1 ?_⟩
        change p.2 ∈ triples Prod.snd
        rw [← farTwoRow p.1 h]
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
      · exact Or.inl ⟨h, hc⟩
    · rintro (⟨hb, hc⟩ | ⟨hb, hc⟩)
      · exact farThreeB p hb hc
      · exact farThreeC p hc (show 2 ≤ t Prod.fst p.1 by omega)
