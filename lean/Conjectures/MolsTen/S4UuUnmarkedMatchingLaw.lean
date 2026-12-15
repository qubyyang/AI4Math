import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

private theorem unmarkedLevelTwoFar : (by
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
  let Far : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
  exact (∀ L : Levels, IsArray L → HasBlock4 L →
    ∀ (a : Axis) (u : Label), 4 ≤ u.val →
      ((Far L).filter (fun p : Point => L a p = u)).card = 2 ∧
      ∀ p q : Point, p ∈ Far L → q ∈ Far L → L a p = u → L a q = u → p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)) := by
  classical
  dsimp only
  intro L hArray hBlock a u hu
  obtain ⟨b, c, hba, hca, hAxes, hBlockPair⟩ :
      ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧
        (∀ i : Fin 3, i = a ∨ i = b ∨ i = c) ∧
        (∀ p, (L b p).val < 4 → (L c p).val < 4 → (L a p).val < 4) := by
    fin_cases a
    · exact ⟨1, 2, by decide, by decide, by decide, fun p hb hc => (hBlock p).2.2 ⟨hb, hc⟩⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun p hb hc => (hBlock p).2.1 ⟨hb, hc⟩⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun p hb hc => (hBlock p).1 ⟨hb, hc⟩⟩
  let layer : Finset (Fin 10 × Fin 10) := Finset.univ.filter (fun p => L a p = u)
  have count (f : Fin 10 × Fin 10 → Fin 10) (k : ℕ) (hk : k ≤ 10)
      (hf : Function.Bijective (fun p => (f p, L a p))) :
      (layer.filter (fun p => (f p).val < k)).card = k := by
    suffices h : (layer.filter (fun p => (f p).val < k)).card = (Finset.range k).card by
      simpa only [Finset.card_range] using h
    refine Finset.card_bij (fun p _ => (f p).val) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro p hp q hq heq
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      exact hf.1 (Prod.ext (Fin.ext heq) (hp'.trans hq'.symm))
    · intro n hn
      have hn' := Finset.mem_range.mp hn
      obtain ⟨p, hp⟩ := hf.2 (⟨n, by omega⟩, u)
      have hp₁ : (f p).val = n := congrArg (fun t => t.1.val) hp
      have hp₂ : L a p = u := congrArg Prod.snd hp
      exact ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩, by simpa only [hp₁] using hn'⟩, hp₁⟩
  have hLayer : layer.card = 10 := by
    have hFilter : (layer.filter (fun p => p.1.val < 10)) = layer :=
      Finset.filter_true_of_mem (fun p _ => p.1.isLt)
    simpa only [hFilter] using count Prod.fst 10 (by decide) (hArray.1 a)
  let s := layer.filter (fun p => (L b p).val < 4)
  let t := layer.filter (fun p => (L c p).val < 4)
  have hs : s.card = 4 := count (L b) 4 (by decide) (hArray.2.2 b a hba)
  have ht : t.card = 4 := count (L c) 4 (by decide) (hArray.2.2 c a hca)
  have hd : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hb : (L b p).val < 4 := (Finset.mem_filter.mp hp).2
    have hc : (L c p).val < 4 := (Finset.mem_filter.mp hq).2
    have ha : L a p = u := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hh := hBlockPair p hb hc
    rw [ha] at hh
    omega
  have hSub : s ∪ t ⊆ layer := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  constructor
  · have hFar :
        ((Finset.univ.filter (fun p => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧
          4 ≤ (L 2 p).val)).filter (fun p => L a p = u)) = layer \ (s ∪ t) := by
      ext p
      simp only [s, t, layer, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h0, h1, h2⟩, ha⟩
        have hAll (i : Fin 3) : 4 ≤ (L i p).val := by
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        exact ⟨ha, fun h => h.elim (fun hb => (Nat.not_lt.mpr (hAll b)) hb.2)
          (fun hc => (Nat.not_lt.mpr (hAll c)) hc.2)⟩
      · rintro ⟨ha, hn⟩
        have hAll (i : Fin 3) : 4 ≤ (L i p).val := by
          rcases hAxes i with rfl | rfl | rfl
          · simpa only [ha] using hu
          · exact Nat.le_of_not_gt (fun hb => hn (Or.inl ⟨ha, hb⟩))
          · exact Nat.le_of_not_gt (fun hc => hn (Or.inr ⟨ha, hc⟩))
        exact ⟨⟨hAll 0, hAll 1, hAll 2⟩, ha⟩
    change ((Finset.univ.filter (fun p => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧
      4 ≤ (L 2 p).val)).filter (fun p => L a p = u)).card = 2
    rw [hFar, Finset.card_sdiff_of_subset hSub, Finset.card_union_of_disjoint hd,
      hLayer, hs, ht]
  · intro p q _ _ hp hq hne
    exact ⟨fun h => hne ((hArray.1 a).1 (Prod.ext h (hp.trans hq.symm))),
      fun h => hne ((hArray.2.1 a).1 (Prod.ext h (hp.trans hq.symm)))⟩

theorem Conjectures.MolsTen.S4UuUnmarkedMatchingLaw : (by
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
  let Unm : Finset Label := Finset.univ.filter (fun u : Label => 4 ≤ u.val)
  let FarAt : Levels → Axis → Label → Finset Point := fun L a u =>
    (Far L).filter (fun p : Point => L a p = u)
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    ProfOf (tB L) = (6, 2, 2, 0) → ProfOf (tC L) = (6, 2, 2, 0) →
    (∀ (a e : Axis) (u v : Label), a ≠ e → u ∈ Unm → v ∈ Unm → (FarAt L a u ∩ FarAt L e v).card ≤ 1) ∧
    (∀ a : Axis, 2 ≤ (Unm.filter (fun u : Label => ∀ p ∈ FarAt L a u, tB L p.1 = 3)).card ∧
      2 ≤ (Unm.filter (fun u : Label => ∀ p ∈ FarAt L a u, tC L p.2 = 3)).card) ∧
    (∀ (a : Axis) (u : Label), u ∈ Unm →
      (Finset.univ.filter (fun p : Point => L a p = u ∧ p ∉ Far L ∧ tB L p.1 = 1 ∧ tC L p.2 = 1)).card = 4))) := by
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
  have blockPairRow (b : Fin 10) (hb : t Prod.fst b = 2) :
      (B.filter (fun p => p.1 = b)).image Prod.snd = labels (fun c => t Prod.snd c = 2) := by
    have size : (labels (fun c => t Prod.snd c = 2)).card = 2 :=
      congrArg (fun p => p.2.1) hProfileC
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hpB, hpb⟩ := Finset.mem_filter.mp hp
      apply (memLabels _ _).2
      have hb' : t Prod.fst p.1 = 2 := hpb.symm ▸ hb
      rcases valuesC p.2 with h | h | h
      · have := occupiedC p hpB h
        omega
      · exact h
      · have := blockSingleC p hpB h
        omega
    · have hinj : Set.InjOn Prod.snd (↑(B.filter (fun p => p.1 = b)) : Set (Fin 10 × Fin 10)) := by
        intro p hp q hq he
        exact jointBC (Prod.ext
          ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he)
      rw [size, Finset.card_image_of_injOn hinj]
      exact hb.ge
  have multiSupport (p : Fin 10 × Fin 10)
      (hb : 2 ≤ t Prod.fst p.1) (hc : 2 ≤ t Prod.snd p.2) : p ∈ B ∨ p ∈ F := by
    by_cases hb3 : t Prod.fst p.1 = 3
    · exact Or.inr (farThreeB p hb3 hc)
    by_cases hc3 : t Prod.snd p.2 = 3
    · exact Or.inr (farThreeC p hc3 hb)
    have vb := valuesB p.1
    have vc := valuesC p.2
    have hb2 : t Prod.fst p.1 = 2 := by omega
    have hc2 : t Prod.snd p.2 = 2 := by omega
    have hm := (memLabels (fun c => t Prod.snd c = 2) p.2).2 hc2
    rw [← blockPairRow p.1 hb2] at hm
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hm
    obtain ⟨hqB, hqp⟩ := Finset.mem_filter.mp hq
    exact Or.inl ((jointBC (Prod.ext hqp he)) ▸ hqB)
  let U := Finset.univ.filter (fun u : Fin 10 => 4 ≤ u.val)
  let layer (a : Fin 3) (u : Fin 10) := Finset.univ.filter (fun p => L a p = u)
  let farLayer (a : Fin 3) (u : Fin 10) := F.filter (fun p => L a p = u)
  have sizeU : U.card = 6 := by decide
  have levelUnmarked (p : Fin 10 × Fin 10) (hp : p ∈ F) (a : Fin 3) :
      L a p ∈ U := by
    have h := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    fin_cases a
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have sizeFar (a : Fin 3) (u : Fin 10) (hu : u ∈ U) : (farLayer a u).card = 2 :=
    (unmarkedLevelTwoFar L hArray hBlock a u (Finset.mem_filter.mp hu).2).1
  have matching (i : Fin 10 × Fin 10 → Fin 10)
      (size3 : (triples i).card = 2)
      (degree : ∀ x, (farFibre i x).card = 2 * (t i x - 1))
      (a : Fin 3) :
      2 ≤ (U.filter (fun u => ∀ p ∈ farLayer a u, t i (i p) = 3)).card := by
    let S := F.filter (fun p => t i (i p) = 3)
    let good (u : Fin 10) := ∀ p ∈ farLayer a u, t i (i p) = 3
    have sizeS : S.card = 8 := by
      have hsum := Finset.sum_card_fiberwise_eq_card_filter F (triples i) i
      have hfilter : F.filter (fun p => i p ∈ triples i) = S := by
        ext p
        simp only [S, Finset.mem_filter, triples, memLabels]
      rw [hfilter] at hsum
      rw [← hsum]
      calc
        (∑ x ∈ triples i, (F.filter (fun p => i p = x)).card) =
            ∑ _x ∈ triples i, (4 : ℕ) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx3 : t i x = 3 := (memLabels _ _).1 hx
          change (farFibre i x).card = 4
          rw [degree, hx3]
        _ = 8 := by simp [size3]
    have cover : S.filter (fun p => L a p ∈ U) = S :=
      Finset.filter_true_of_mem (fun p hp => levelUnmarked p (Finset.mem_filter.mp hp).1 a)
    have summed := Finset.sum_card_fiberwise_eq_card_filter S U (L a)
    rw [cover, sizeS] at summed
    have bound (u : Fin 10) (hu : u ∈ U) :
        (S.filter (fun p => L a p = u)).card ≤ 1 + (if good u then 1 else 0) := by
      let R := S.filter (fun p => L a p = u)
      have sub : R ⊆ farLayer a u := by
        intro p hp
        obtain ⟨hpS, ha⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpS).1, ha⟩
      change R.card ≤ _
      by_cases hg : good u
      · simpa only [hg, ite_true, sizeFar a u hu] using Finset.card_le_card sub
      · rw [ite_eq_right hg]
        have hlt : R.card < (farLayer a u).card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨sub, ?_⟩
          intro he
          apply hg
          intro p hp
          have hpR : p ∈ R := he.symm ▸ hp
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1).2
        rw [sizeFar a u hu] at hlt
        omega
    have hle := Finset.sum_le_sum bound
    rw [summed, Finset.sum_add_distrib] at hle
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Finset.sum_boole,
      Nat.cast_id, sizeU] at hle
    have hcount : 8 ≤ 6 + (U.filter good).card := hle
    exact (show 2 ≤ (U.filter good).card by omega)
  have layerIndex (i : Fin 10 × Fin 10 → Fin 10) (a : Fin 3) (u : Fin 10)
      (hi : Function.Bijective (fun p => (i p, L a p))) (T : Finset (Fin 10)) :
      ((layer a u).filter (fun p => i p ∈ T)).card = T.card := by
    refine Finset.card_bij (fun p _ => i p) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      exact hi.1 (Prod.ext he (hp'.trans hq'.symm))
    · intro x hx
      obtain ⟨p, hp⟩ := hi.2 (x, u)
      have hp₁ : i p = x := congrArg Prod.fst hp
      have hp₂ : L a p = u := congrArg Prod.snd hp
      exact ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩, hp₁.symm ▸ hx⟩, hp₁⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a e u v hae _ _
    change (farLayer a u ∩ farLayer e v).card ≤ 1
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpa, hpe⟩ := Finset.mem_inter.mp hp
    obtain ⟨hqa, hqe⟩ := Finset.mem_inter.mp hq
    exact (hArray.2.2 a e hae).1
      (Prod.ext ((Finset.mem_filter.mp hpa).2.trans (Finset.mem_filter.mp hqa).2.symm)
        ((Finset.mem_filter.mp hpe).2.trans (Finset.mem_filter.mp hqe).2.symm))
  · intro a
    exact ⟨matching Prod.fst triplesB (fun x => (degreeB x).2.2) a,
      matching Prod.snd triplesC (fun x => (degreeC x).2.2) a⟩
  · intro a u hu
    change u ∈ U at hu
    let S := layer a u
    let doubleSingle (p : Fin 10 × Fin 10) :=
      p ∉ F ∧ t Prod.fst p.1 = 1 ∧ t Prod.snd p.2 = 1
    let multiB (p : Fin 10 × Fin 10) := 2 ≤ t Prod.fst p.1
    let multiC (p : Fin 10 × Fin 10) := 2 ≤ t Prod.snd p.2
    have sizeLayer : S.card = 10 := by
      simpa [S] using layerIndex Prod.fst a u (hArray.1 a) Finset.univ
    have sizeB : (S.filter multiB).card = 4 := by
      simpa only [S, multiB, multis, memLabels, multisB] using
        layerIndex Prod.fst a u (hArray.1 a) (multis Prod.fst)
    have sizeC : (S.filter multiC).card = 4 := by
      simpa only [S, multiC, multis, memLabels, multisC] using
        layerIndex Prod.snd a u (hArray.2.1 a) (multis Prod.snd)
    have sizeSF : (S.filter (fun p => p ∈ F)).card = 2 := by
      change ((Finset.univ.filter (fun p => L a p = u)).filter (fun p => p ∈ F)).card = 2
      rw [Finset.filter_comm]
      simpa only [farLayer, Finset.mem_filter, Finset.mem_univ, true_and, F] using sizeFar a u hu
    have noBlock (p : Fin 10 × Fin 10) (hp : p ∈ S) : p ∉ B := by
      intro hpB
      have he : L a p = u := (Finset.mem_filter.mp hp).2
      have hu' := (Finset.mem_filter.mp hu).2
      have h := (Finset.mem_filter.mp hpB).2
      have hlt : (L a p).val < 4 := by
        fin_cases a
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      rw [he] at hlt
      omega
    have pointCount (p : Fin 10 × Fin 10) (hp : p ∈ S) :
        (if doubleSingle p then 1 else 0) + (if multiB p then 1 else 0) +
          (if multiC p then 1 else 0) = 1 + (if p ∈ F then 1 else 0 : ℕ) := by
      by_cases hf : p ∈ F
      · have hb : multiB p := farMultiB p hf
        have hc : multiC p := farMultiC p hf
        simp [doubleSingle, hf, hb, hc]
      · have vb := (degreeB p.1).1
        have vc := (degreeC p.2).1
        change 1 ≤ t Prod.fst p.1 at vb
        change 1 ≤ t Prod.snd p.2 at vc
        have hb : t Prod.fst p.1 = 1 ↔ ¬ multiB p := by
          change _ ↔ ¬ 2 ≤ t Prod.fst p.1
          omega
        have hc : t Prod.snd p.2 = 1 ↔ ¬ multiC p := by
          change _ ↔ ¬ 2 ≤ t Prod.snd p.2
          omega
        by_cases hb' : multiB p <;> by_cases hc' : multiC p
        · exact False.elim ((multiSupport p hb' hc').elim (noBlock p hp) hf)
        all_goals simp [doubleSingle, hf, hb, hc, hb', hc']
    have summed := Finset.sum_congr (s₁ := S) rfl pointCount
    have counted : (S.filter doubleSingle).card + (S.filter multiB).card +
        (S.filter multiC).card = S.card + (S.filter (fun p => p ∈ F)).card := by
      simpa only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
        Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using summed
    rw [sizeLayer, sizeB, sizeC, sizeSF] at counted
    have hcard : (S.filter doubleSingle).card = 4 := by omega
    have hfilter :
        S.filter doubleSingle = Finset.univ.filter
          (fun p => L a p = u ∧ p ∉ F ∧ t Prod.fst p.1 = 1 ∧ t Prod.snd p.2 = 1) := by
      ext p
      simp [S, layer, doubleSingle]
    rw [hfilter] at hcard
    exact hcard
