import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label

private def IsArray (L : Levels) : Prop :=
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private def HasBlock4 (L : Levels) : Prop :=
  ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
    (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
    (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))

private def block (L : Levels) : Finset Point :=
  Finset.univ.filter fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4

private theorem allMarked {L : Levels} {p : Point} (hp : p ∈ block L) (a : Axis) :
    (L a p).val < 4 := by
  obtain ⟨h0, h1, h2⟩ := (Finset.mem_filter.mp hp).2
  fin_cases a <;> assumption

private theorem markedPair {L : Levels} (hBlock : HasBlock4 L) (p : Point)
    (a e : Axis) (hae : a ≠ e) (ha : (L a p).val < 4) (he : (L e p).val < 4) :
    p ∈ block L := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨h01, h02, h12⟩ := hBlock p
  fin_cases a <;> fin_cases e <;> first | contradiction | tauto

private theorem tripleObstruction (L : Levels) (b c₀ c₁ : Label)
    (hArray : IsArray L) (hBlock : HasBlock4 L)
    (hCell : (b, c₁) ∈ block L)
    (hSingle : ((block L).filter fun p => p.1 = b).card = 1)
    (hCols : c₀ ≠ c₁) (hTriple : ((block L).filter fun p => p.2 = c₀).card = 3)
    (hAvoid : ∀ p ∈ block L, p.2 = c₀ →
      L 0 p ≠ L 0 (b, c₁) ∧ L 1 p ≠ L 1 (b, c₁) ∧ L 2 p ≠ L 2 (b, c₁)) :
    False := by
  classical
  let remaining (a : Axis) := (Finset.Iio (4 : Label)).erase (L a (b, c₁))
  have memRemaining (a : Axis) (v : Label) :
      v ∈ remaining a ↔ v ≠ L a (b, c₁) ∧ v.val < 4 := by
    simp [remaining, Fin.lt_def]
  have remainingCard (a : Axis) : (remaining a).card = 3 := by
    have hm : L a (b, c₁) ∈ Finset.Iio (4 : Label) :=
      Finset.mem_Iio.mpr (allMarked hCell a)
    dsimp only [remaining]
    rw [Finset.card_erase_of_mem hm, Fin.card_Iio]
    decide
  let triple := (block L).filter fun p => p.2 = c₀
  have tripleImage (a : Axis) : triple.image (L a) = remaining a := by
    have hSubset : triple.image (L a) ⊆ remaining a := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hpBlock, hpCol⟩ := Finset.mem_filter.mp hp
      have ⟨h0, h1, h2⟩ := hAvoid p hpBlock hpCol
      refine (memRemaining a _).mpr ⟨?_, allMarked hpBlock a⟩
      fin_cases a <;> assumption
    apply Finset.eq_of_subset_of_card_le hSubset
    rw [remainingCard, Finset.card_image_of_injOn]
    · exact hTriple.ge
    · intro p hp q hq he
      exact (hArray.2.1 a).injective (Prod.ext
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he)
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hSingle
  have singleton {p : Point} (hp : p ∈ block L) (hb : p.1 = b) : p = (b, c₁) := by
    have eqPoint (q : Point) (hq : q ∈ block L) (hbq : q.1 = b) : q = p₀ := by
      have hmem : q ∈ (block L).filter (fun p => p.1 = b) := Finset.mem_filter.mpr ⟨hq, hbq⟩
      rw [hp₀] at hmem
      exact Finset.mem_singleton.mp hmem
    exact (eqPoint p hp hb).trans (eqPoint (b, c₁) hCell rfl).symm
  let demands := (Finset.univ : Finset Axis).sigma remaining
  have demandCard : demands.card = 9 := by
    change (Finset.univ.sigma remaining).card = 9
    rw [Finset.card_sigma]
    simp [remainingCard]
  have existsSlot (d : Sigma fun _ : Axis => Label) : ∃ c : Label, L d.1 (b, c) = d.2 := by
    obtain ⟨⟨y, c⟩, hp⟩ := (hArray.1 d.1).surjective (b, d.2)
    have hy : y = b := congrArg Prod.fst hp
    subst y
    exact ⟨c, congrArg Prod.snd hp⟩
  let slot (d : Sigma fun _ : Axis => Label) := Classical.choose (existsSlot d)
  have slotLevel (d : Sigma fun _ : Axis => Label) : L d.1 (b, slot d) = d.2 :=
    Classical.choose_spec (existsSlot d)
  let forbidden : Finset Label := {c₀, c₁}
  have maps : Set.MapsTo slot (demands : Set _) (↑(forbiddenᶜ) : Set Label) := by
    intro d hd
    change d ∈ demands at hd
    have hd' := (Finset.mem_sigma.mp hd).2
    change slot d ∈ forbiddenᶜ
    rw [Finset.mem_compl]
    simp only [forbidden, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · rw [← tripleImage] at hd'
      obtain ⟨p, hp, hpLevel⟩ := Finset.mem_image.mp hd'
      have hpCol : p.2 = c₀ := (Finset.mem_filter.mp hp).2
      have he := (hArray.2.1 d.1).injective
        (Prod.ext (hpCol.trans h.symm) (hpLevel.trans (slotLevel d).symm))
      have hpRow : p.1 = b := congrArg Prod.fst he
      have hpEq := singleton (Finset.mem_filter.mp hp).1 hpRow
      exact hCols (hpCol.symm.trans (congrArg Prod.snd hpEq))
    · exact (memRemaining _ _ |>.mp hd').1 (h ▸ (slotLevel d).symm)
  have inj : (demands : Set _).InjOn slot := by
    intro d hd e he hSlot
    change d ∈ demands at hd
    change e ∈ demands at he
    have hd' := (memRemaining _ _).mp (Finset.mem_sigma.mp hd).2
    have he' := (memRemaining _ _).mp (Finset.mem_sigma.mp he).2
    have heLevel : L e.1 (b, slot d) = e.2 := hSlot.symm ▸ slotLevel e
    by_cases hAxis : d.1 = e.1
    · obtain ⟨a, v⟩ := d
      obtain ⟨a', v'⟩ := e
      change a = a' at hAxis
      subst a'
      have hv : v = v' := (slotLevel ⟨a, v⟩).symm.trans heLevel
      subst v'
      rfl
    · have hdMarked : (L d.1 (b, slot d)).val < 4 := by rw [slotLevel]; exact hd'.2
      have heMarked : (L e.1 (b, slot d)).val < 4 := by rw [heLevel]; exact he'.2
      have hp := markedPair hBlock (b, slot d) d.1 e.1 hAxis hdMarked heMarked
      have hpEq := singleton hp rfl
      exact (hd'.1 ((slotLevel d).symm.trans (congrArg (L d.1) hpEq))).elim
  have bound := Finset.card_le_card_of_injOn slot maps inj
  have forbiddenCard : forbidden.card = 2 := by simp [forbidden, hCols]
  have total : (forbiddenᶜ).card + forbidden.card = 10 := by
    simpa only [Fintype.card_fin] using Finset.card_compl_add_card forbidden
  omega

private def kleinVal : Fin 16 → Axis → Label := fun x =>
  ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
    ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def klein2 : Fin 16 → Point :=
  ![(4,1),(1,4),(2,2),(0,5),(2,3),(0,6),(5,0),(6,1),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(9,1),(3,3)]

private def klein5 : Fin 16 → Point :=
  ![(4,0),(2,2),(1,4),(0,5),(5,1),(0,6),(2,3),(6,0),(0,7),(7,1),(3,2),(1,8),(1,9),(3,3),(8,0),(9,1)]

private theorem kleinPair :
    ∀ (a e : Axis), a ≠ e → ∀ i j : Fin 4,
      ∃ x : Fin 16, (kleinVal x a).val = i.val ∧ (kleinVal x e).val = j.val := by
  decide

private theorem kleinMarked : ∀ (x : Fin 16) (a : Axis), (kleinVal x a).val < 4 := by
  decide

private def table (pts : Fin 16 → Point) : Finset Point := Finset.univ.image pts

private theorem klein2Certificate :
    klein2 0 = (4, 1) ∧ ((table klein2).filter fun p => p.1 = 4).card = 1 ∧
    ((table klein2).filter fun p => p.2 = 0).card = 3 ∧
    ∀ (x : Fin 16), (klein2 x).2 = 0 → ∀ a, kleinVal x a ≠ kleinVal 0 a := by
  decide

private theorem klein5Certificate :
    klein5 9 = (7, 1) ∧ ((table klein5).filter fun p => p.1 = 7).card = 1 ∧
    ((table klein5).filter fun p => p.2 = 0).card = 3 ∧
    ∀ (x : Fin 16), (klein5 x).2 = 0 → ∀ a, kleinVal x a ≠ kleinVal 9 a := by
  decide

private theorem excludeKlein (pts : Fin 16 → Point) (i : Fin 16) (b c₀ c₁ : Label)
    (hCols : c₀ ≠ c₁)
    (cert : pts i = (b, c₁) ∧ ((table pts).filter fun p => p.1 = b).card = 1 ∧
      ((table pts).filter fun p => p.2 = c₀).card = 3 ∧
      ∀ (x : Fin 16), (pts x).2 = c₀ → ∀ a, kleinVal x a ≠ kleinVal i a) :
    ¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (pts x) = kleinVal x a := by
  classical
  rintro ⟨L, hArray, hValues⟩
  obtain ⟨hCell, hSingle, hTriple, hAvoid⟩ := cert
  have pointMarked (x : Fin 16) (a : Axis) : (L a (pts x)).val < 4 := by
    rw [hValues]
    exact kleinMarked x a
  have findEntry (p : Point) (a e : Axis) (hae : a ≠ e)
      (ha : (L a p).val < 4) (he : (L e p).val < 4) : ∃ x : Fin 16, pts x = p := by
    obtain ⟨x, hx, hy⟩ := kleinPair a e hae ⟨_, ha⟩ ⟨_, he⟩
    refine ⟨x, (hArray.2.2 a e hae).injective (Prod.ext ?_ ?_)⟩
    · exact (hValues x a).trans (Fin.ext hx)
    · exact (hValues x e).trans (Fin.ext hy)
  have hBlock : HasBlock4 L := by
    intro p
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨x, rfl⟩ := findEntry p 0 1 (by decide) h0 h1
      exact pointMarked x 2
    · rintro ⟨h0, h2⟩
      obtain ⟨x, rfl⟩ := findEntry p 0 2 (by decide) h0 h2
      exact pointMarked x 1
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := findEntry p 1 2 (by decide) h1 h2
      exact pointMarked x 0
  have blockEq : block L = table pts := by
    ext p
    constructor
    · intro hp
      obtain ⟨x, hx⟩ := findEntry p 0 1 (by decide) (allMarked hp 0) (allMarked hp 1)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
    · intro hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pointMarked x 0, pointMarked x 1, pointMarked x 2⟩
  apply tripleObstruction L b c₀ c₁ hArray hBlock
  · rw [blockEq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hCell⟩
  · simpa only [blockEq] using hSingle
  · exact hCols
  · simpa only [blockEq] using hTriple
  · intro p hp hpCol
    rw [blockEq] at hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    rw [← hCell]
    simpa only [hValues] using ⟨hAvoid x hpCol 0, hAvoid x hpCol 1, hAvoid x hpCol 2⟩

private theorem forcedStructure : (by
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
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    ProfOf (tB L) = (6, 2, 2, 0) → ProfOf (tC L) = (6, 2, 2, 0) →
    (∀ x, tB L x = 1 ∨ tB L x = 2 ∨ tB L x = 3) ∧
    (∀ x, tC L x = 1 ∨ tC L x = 2 ∨ tC L x = 3) ∧
    (∀ p ∈ Blk L, ((tB L p.1 = 3) → tC L p.2 = 1) ∧ ((tC L p.2 = 3) → tB L p.1 = 1) ∧
      ((tB L p.1 = 2) ↔ (tC L p.2 = 2))))) := by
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
  refine ⟨valuesB, valuesC, ?_⟩
  change (∀ p ∈ B, (t Prod.fst p.1 = 3 → t Prod.snd p.2 = 1) ∧
    (t Prod.snd p.2 = 3 → t Prod.fst p.1 = 1) ∧
    (t Prod.fst p.1 = 2 ↔ t Prod.snd p.2 = 2))
  intro p hp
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

private abbrev Cell := Fin 16

private def colour (x : Cell) (a : Axis) : Fin 4 :=
  ⟨(kleinVal x a).val, kleinMarked x a⟩

private def xor4 (i j : Fin 4) : Fin 4 :=
  ⟨(i.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩

private def pack (i j : Fin 4) : Cell :=
  ⟨4 * i.val + j.val, by omega⟩

private def axisPerm (q : Fin 6) : Axis → Axis :=
  (![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]] : Fin 6 → Axis → Axis) q

private def twist (s : Fin 6) (k : Fin 4) : Fin 4 :=
  if h : k = 0 then 0 else
    ⟨(axisPerm s ⟨k.val - 1, by have := k.isLt; omega⟩).val + 1, by
      have := (axisPerm s ⟨k.val - 1, by have := k.isLt; omega⟩).isLt
      omega⟩

-- A block symmetry permutes the three axes, applies a common linear map,
-- and translates the first two colours. The third colour is their XOR.
private structure Move where
  axes : Fin 6
  linear : Fin 6
  rowShift : Fin 4
  colShift : Fin 4

private def Move.axis (m : Move) : Axis → Axis := axisPerm m.axes

private def Move.cell (m : Move) (x : Cell) : Cell :=
  pack (xor4 (twist m.linear (colour x (m.axis 0))) m.rowShift)
    (xor4 (twist m.linear (colour x (m.axis 1))) m.colShift)

private theorem axis_bijective (q : Fin 6) : Function.Bijective (axisPerm q) := by
  rw [← Finite.injective_iff_bijective]
  change ∀ (a b : Axis), axisPerm q a = axisPerm q b → a = b
  fin_cases q <;> decide

private theorem twist_inj (s : Fin 6) : Function.Injective (twist s) := by
  change ∀ (a b : Fin 4), twist s a = twist s b → a = b
  fin_cases s <;> decide

private theorem xor4_inj (j : Fin 4) : Function.Injective (fun i => xor4 i j) := by
  change ∀ (a b : Fin 4), xor4 a j = xor4 b j → a = b
  fin_cases j <;> decide

private theorem twist_xor : ∀ (s : Fin 6) (i j : Fin 4),
    twist s (xor4 i j) = xor4 (twist s i) (twist s j) := by decide

private theorem xor4_shuffle : ∀ (i j u v : Fin 4),
    xor4 (xor4 i u) (xor4 j v) = xor4 (xor4 i j) (xor4 u v) := by decide

private theorem colour_pack : ∀ (i j : Fin 4),
    colour (pack i j) 0 = i ∧ colour (pack i j) 1 = j ∧
    colour (pack i j) 2 = xor4 i j := by decide

private theorem colour_axis : ∀ (q : Fin 6) (x : Cell),
    xor4 (colour x (axisPerm q 0)) (colour x (axisPerm q 1)) = colour x (axisPerm q 2) := by
  decide

private theorem cell_ext : ∀ (x y : Cell),
    colour x 0 = colour y 0 → colour x 1 = colour y 1 → x = y := by decide

private def SameFibres {α β γ : Type} (f : α → β) (g : α → γ) : Prop :=
  ∀ x y, f x = f y ↔ g x = g y

private theorem move_colour (m : Move) (a : Axis) :
    SameFibres (fun x => colour (m.cell x) a) (fun x => colour x (m.axis a)) := by
  intro x y
  have formula (z : Cell) :
      colour (m.cell z) a =
        xor4 (twist m.linear (colour z (m.axis a)))
          (![m.rowShift, m.colShift, xor4 m.rowShift m.colShift] a) := by
    unfold Move.cell
    fin_cases a
    · exact (colour_pack _ _).1
    · exact (colour_pack _ _).2.1
    · change colour (pack _ _) 2 = xor4 (twist m.linear (colour z (m.axis 2))) _
      rw [(colour_pack _ _).2.2, xor4_shuffle, ← twist_xor, show xor4 (colour z (m.axis 0)) (colour z (m.axis 1)) =
        colour z (m.axis 2) from colour_axis m.axes z]
      rfl
  change colour (m.cell x) a = colour (m.cell y) a ↔ _
  rw [formula, formula]
  exact ⟨fun h => twist_inj _ (xor4_inj _ h), fun h => by rw [show colour x (m.axis a) = colour y (m.axis a) from h]⟩

private theorem move_bijective (m : Move) : Function.Bijective m.cell := by
  rw [← Finite.injective_iff_bijective]
  intro x y h
  have he (b : Axis) : colour x b = colour y b := by
    obtain ⟨a, ha⟩ := (axis_bijective m.axes).surjective b
    change m.axis a = b at ha
    rw [← ha]
    exact (move_colour m a x y).mp (congrArg (fun z => colour z a) h)
  exact cell_ext x y (he 0) (he 1)

private def compatible (x y : Cell) : Bool :=
  (List.finRange 3).all fun a => colour x a != colour y a

private theorem compatible_iff (x y : Cell) :
    compatible x y = true ↔ ∀ a, colour x a ≠ colour y a := by
  simp [compatible]

private def normalizer (x y : Cell) : Move :=
  let u := colour x 0
  let v := colour x 1
  let s := ((List.finRange 6).find? fun t =>
    xor4 (twist t 1) u == colour y 0 && xor4 (twist t 2) v == colour y 1).getD 0
  ⟨0, s, u, v⟩

private theorem normalize (x : Cell) : ∀ y : Cell, compatible x y = true →
    (normalizer x y).cell 0 = x ∧ (normalizer x y).cell 6 = y := by
  fin_cases x <;> decide

private theorem value_extension {ι : Type} [Finite ι] (f g : ι → Label)
    (h : SameFibres f g) : ∃ σ : Equiv.Perm Label, ∀ x, σ (f x) = g x := by
  classical
  let z (v : Set.range f) : ι := Classical.choose v.property
  have hz (v : Set.range f) : f (z v) = v.val := Classical.choose_spec v.property
  have hinj : Function.Injective (g ∘ z) := by
    intro a b hab
    apply Subtype.ext
    rw [← hz a, ← hz b]
    exact (h _ _).mpr hab
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val (g ∘ z)
    Subtype.val_injective hinj
  refine ⟨σ, fun x => (hσ ⟨f x, x, rfl⟩).trans ?_⟩
  exact (h _ _).mp (hz ⟨f x, x, rfl⟩)

private theorem transport (L : Levels) (hL : IsArray L) (P Q : Cell → Point)
    (q : Axis ≃ Axis) (V : Cell → Axis → Label)
    (hr : SameFibres (fun x => (P x).1) (fun x => (Q x).1))
    (hc : SameFibres (fun x => (P x).2) (fun x => (Q x).2))
    (hv : ∀ a, SameFibres (fun x => L (q a) (P x)) (fun x => V x a)) :
    ∃ L' : Levels, IsArray L' ∧ ∀ x a, L' a (Q x) = V x a := by
  classical
  obtain ⟨r, hr⟩ := value_extension _ _ hr
  obtain ⟨c, hc⟩ := value_extension _ _ hc
  choose σ hσ using fun a => value_extension _ _ (hv a)
  let τ := r.symm.prodCongr c.symm
  let L' : Levels := fun a p => σ a (L (q a) (τ p))
  refine ⟨L', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    convert ((r.prodCongr (σ a)).bijective.comp ((hL.1 (q a)).comp τ.bijective)) using 1
    ext p <;> simp [L', τ, Function.comp_def]
  · intro a
    convert ((c.prodCongr (σ a)).bijective.comp ((hL.2.1 (q a)).comp τ.bijective)) using 1
    ext p <;> simp [L', τ, Function.comp_def]
  · intro a b hab
    exact ((σ a).prodCongr (σ b)).bijective.comp
      ((hL.2.2 (q a) (q b) (fun he => hab (q.injective he))).comp τ.bijective)
  · intro x a
    have hτ : τ (Q x) = P x := by
      apply Prod.ext
      · change r.symm (Q x).1 = (P x).1
        rw [← hr x, Equiv.symm_apply_apply]
      · change c.symm (Q x).2 = (P x).2
        rw [← hc x, Equiv.symm_apply_apply]
    rw [show L' a (Q x) = σ a (L (q a) (τ (Q x))) from rfl, hτ, hσ]

private theorem swap_array (L : Levels) (hL : IsArray L) :
    IsArray (fun a p => L a p.swap) :=
  ⟨fun a => (hL.2.1 a).comp (Equiv.prodComm Label Label).bijective,
   fun a => (hL.1 a).comp (Equiv.prodComm Label Label).bijective,
   fun a b hab => (hL.2.2 a b hab).comp (Equiv.prodComm Label Label).bijective⟩

private def klein0 : Cell → Point :=
  ![(4,0),(5,1),(1,4),(0,5),(1,6),(0,7),(6,1),(7,0),(0,8),(1,9),(2,3),(3,2),(2,2),(3,3),(8,0),(9,1)]

private def klein1 : Cell → Point :=
  ![(4,0),(5,1),(1,4),(0,5),(1,6),(0,7),(6,1),(7,0),(0,8),(1,9),(3,2),(2,3),(2,2),(3,3),(8,0),(9,1)]

private def klein3 : Cell → Point :=
  ![(2,2),(1,4),(4,1),(0,5),(5,1),(0,6),(6,0),(2,3),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(3,3),(9,1)]

private def klein4 : Cell → Point :=
  ![(2,3),(1,4),(4,1),(0,5),(5,1),(0,6),(6,0),(2,2),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(3,3),(9,1)]

private def targets : Fin 6 → Cell → Point :=
  ![klein0, klein1, klein2, klein3, klein4, klein5]

private structure Pattern where
  r₀ : List Cell
  r₁ : List Cell
  c₀ : List Cell
  c₁ : List Cell

private def cells := List.finRange 16

private def triples : List (List Cell) :=
  [[7, 10, 12],
   [7, 9, 14],
   [6, 11, 13],
   [6, 8, 15],
   [5, 11, 12],
   [5, 8, 14],
   [4, 10, 13],
   [4, 9, 15],
   [3, 10, 13],
   [3, 8, 14],
   [3, 5, 14],
   [3, 5, 8],
   [3, 4, 13],
   [3, 4, 10],
   [2, 11, 12],
   [2, 9, 15],
   [2, 5, 12],
   [2, 5, 11],
   [2, 4, 15],
   [2, 4, 9],
   [1, 10, 12],
   [1, 8, 15],
   [1, 7, 12],
   [1, 7, 10],
   [1, 6, 15],
   [1, 6, 8],
   [0, 11, 13],
   [0, 9, 14],
   [0, 7, 14],
   [0, 7, 9],
   [0, 6, 13],
   [0, 6, 11]]

private theorem triples_eq : triples =
    (cells.sublistsLen 3).filter (fun t => decide (t.Pairwise (fun x y => compatible x y = true))) := by
  decide +kernel

private def available (used : List Cell) : List (List Cell) :=
  triples.filter (fun t => t.all (fun x => !used.contains x))

private def ordered (a b : List Cell) : Bool := decide (a.headD 0 < b.headD 0)

private def centreOK (y z : Cell) : Bool :=
  decide ([0, 6, y, z] : List Cell).Nodup && compatible 0 y && compatible 6 z && compatible y z

-- The four double-fibre intersections are arranged as (0, 6) and (y, z).
-- Each remaining triple uses three new cells, and its first cell orders the two triples on its side.
private def patterns (y z : Cell) : List Pattern :=
  if centreOK y z then
    let used := [0, 6, y, z]
    (available used).flatMap fun a =>
    ((available (a ++ used)).filter (ordered a)).flatMap fun b =>
    (available (b ++ (a ++ used))).flatMap fun c =>
    ((available (c ++ (b ++ (a ++ used)))).filter (ordered c)).map fun d =>
      ⟨a, b, c, d⟩
  else []

private def tag (a b c d : List Cell) (x : Cell) : ℕ :=
  if x ∈ a then 0 else if x ∈ b then 1 else if x ∈ c then 2
  else if x ∈ d then 3 else 4 + x.val

-- Record the first index in each fibre so relabellings have the same signature.
private def canon {α : Type} [DecidableEq α] (f : Cell → α) : List ℕ :=
  let values := cells.map f
  cells.map (fun x => values.idxOf (f x))

private theorem canon_fibres {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : Cell → α) (g : Cell → β) (h : canon f = canon g) :
    SameFibres f g := by
  have idx {γ : Type} [DecidableEq γ] (k : Cell → γ) (x y : Cell) :
      (cells.map k).idxOf (k x) = (cells.map k).idxOf (k y) ↔ k x = k y := by
    have hm (z : Cell) : k z ∈ cells.map k := List.mem_map.mpr ⟨z, by simp [cells], rfl⟩
    constructor
    · intro he
      have hx := List.getElem?_idxOf (hm x)
      have hy := List.getElem?_idxOf (hm y)
      rw [he, hy] at hx
      exact Option.some.inj hx.symm
    · intro he
      rw [he]
  have atCell (x : Cell) : (cells.map f).idxOf (f x) = (cells.map g).idxOf (g x) := by
    have e := congrArg (fun l : List ℕ => l[x.val]?) h
    have hb : x.val < cells.length := by simp [cells]
    have hx : cells[x.val]? = some x := by
      rw [List.getElem?_eq_getElem hb]
      simp [cells]
    simpa only [canon, List.getElem?_map, hx, Option.map_some, Option.some.injEq] using e
  intro x y
  rw [← idx f, ← idx g, atCell x, atCell y]

private structure Witness where
  target : Fin 6
  move : Move
  swap : Bool

private def Witness.point (w : Witness) (x : Cell) : Point := targets w.target (w.move.cell x)

private def Witness.oriented (w : Witness) (x : Cell) : Point :=
  if w.swap then (w.point x).swap else w.point x

private def fits (y z : Cell) (p : Pattern) (w : Witness) : Bool :=
  canon (tag [0, 6] [y, z] p.r₀ p.r₁) == canon (fun x => (w.oriented x).1) &&
  canon (tag [0, y] [6, z] p.c₀ p.c₁) == canon (fun x => (w.oriented x).2)

private def check (y z : Cell) : List Pattern → List Witness → Bool
  | [], [] => true
  | p :: ps, w :: ws => fits y z p w && check y z ps ws
  | _, _ => false

private theorem checked (y z : Cell) (ps : List Pattern) (ws : List Witness)
    (h : check y z ps ws = true) (p : Pattern) (hp : p ∈ ps) :
    ∃ w, fits y z p w = true := by
  induction ps generalizing ws with
  | nil => simp at hp
  | cons p' ps ih =>
    cases ws with
    | nil => simp [check] at h
    | cons w ws =>
      obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨w, hf⟩
      · exact ih ws ht hp

-- One representative, block symmetry, and optional coordinate swap per enumerated pattern.
private def certificates (y z : Cell) : List Witness :=
  match y, z with
  | 7, 1 =>
    [⟨1, ⟨1, 1, 2, 3⟩, true⟩,
     ⟨0, ⟨1, 1, 3, 1⟩, false⟩,
     ⟨5, ⟨4, 5, 0, 1⟩, false⟩,
     ⟨5, ⟨4, 4, 1, 2⟩, true⟩,
     ⟨5, ⟨4, 5, 1, 2⟩, false⟩,
     ⟨5, ⟨4, 4, 0, 1⟩, true⟩,
     ⟨5, ⟨4, 4, 2, 2⟩, true⟩,
     ⟨5, ⟨4, 5, 3, 1⟩, false⟩,
     ⟨1, ⟨1, 1, 3, 1⟩, true⟩,
     ⟨5, ⟨4, 4, 3, 1⟩, true⟩,
     ⟨5, ⟨4, 5, 2, 2⟩, false⟩,
     ⟨0, ⟨1, 1, 2, 3⟩, false⟩]
  | 9, 15 =>
    [⟨5, ⟨3, 0, 1, 2⟩, true⟩,
     ⟨5, ⟨3, 2, 2, 2⟩, false⟩,
     ⟨5, ⟨3, 0, 3, 1⟩, true⟩,
     ⟨1, ⟨5, 5, 2, 3⟩, true⟩,
     ⟨1, ⟨5, 5, 3, 1⟩, true⟩,
     ⟨5, ⟨3, 2, 3, 1⟩, false⟩,
     ⟨5, ⟨3, 2, 0, 1⟩, false⟩,
     ⟨0, ⟨5, 5, 3, 1⟩, false⟩,
     ⟨5, ⟨3, 0, 2, 2⟩, true⟩,
     ⟨0, ⟨5, 5, 2, 3⟩, false⟩,
     ⟨5, ⟨3, 0, 0, 1⟩, true⟩,
     ⟨5, ⟨3, 2, 1, 2⟩, false⟩]
  | 11, 13 =>
    [⟨2, ⟨3, 4, 0, 2⟩, false⟩,
     ⟨2, ⟨0, 0, 3, 3⟩, false⟩,
     ⟨2, ⟨2, 5, 2, 1⟩, true⟩,
     ⟨4, ⟨5, 0, 2, 1⟩, true⟩,
     ⟨2, ⟨2, 5, 1, 0⟩, true⟩,
     ⟨2, ⟨3, 4, 1, 0⟩, false⟩,
     ⟨2, ⟨5, 1, 1, 0⟩, true⟩,
     ⟨3, ⟨5, 3, 3, 2⟩, false⟩,
     ⟨2, ⟨5, 1, 3, 3⟩, true⟩,
     ⟨2, ⟨2, 5, 3, 3⟩, true⟩,
     ⟨3, ⟨4, 1, 3, 2⟩, true⟩,
     ⟨2, ⟨5, 1, 2, 1⟩, true⟩,
     ⟨2, ⟨3, 4, 2, 1⟩, false⟩,
     ⟨2, ⟨4, 3, 3, 3⟩, false⟩,
     ⟨2, ⟨3, 4, 3, 3⟩, false⟩,
     ⟨2, ⟨1, 2, 2, 1⟩, true⟩,
     ⟨2, ⟨0, 0, 2, 1⟩, false⟩,
     ⟨2, ⟨4, 3, 2, 1⟩, false⟩,
     ⟨2, ⟨1, 2, 0, 2⟩, true⟩,
     ⟨3, ⟨4, 1, 2, 1⟩, true⟩,
     ⟨2, ⟨2, 5, 0, 2⟩, true⟩,
     ⟨3, ⟨5, 3, 2, 1⟩, false⟩,
     ⟨4, ⟨5, 0, 3, 2⟩, true⟩,
     ⟨2, ⟨5, 1, 0, 2⟩, true⟩,
     ⟨2, ⟨0, 0, 1, 0⟩, false⟩,
     ⟨2, ⟨1, 2, 1, 0⟩, true⟩,
     ⟨2, ⟨4, 3, 1, 0⟩, false⟩,
     ⟨2, ⟨4, 3, 0, 2⟩, false⟩,
     ⟨2, ⟨0, 0, 0, 2⟩, false⟩,
     ⟨2, ⟨1, 2, 3, 3⟩, true⟩]
  | 13, 11 =>
    [⟨2, ⟨5, 5, 1, 0⟩, false⟩,
     ⟨2, ⟨2, 2, 3, 3⟩, false⟩,
     ⟨2, ⟨3, 0, 2, 1⟩, true⟩,
     ⟨3, ⟨4, 5, 3, 2⟩, false⟩,
     ⟨2, ⟨3, 0, 3, 3⟩, true⟩,
     ⟨2, ⟨5, 5, 0, 2⟩, false⟩,
     ⟨2, ⟨4, 4, 3, 3⟩, true⟩,
     ⟨4, ⟨5, 3, 3, 2⟩, false⟩,
     ⟨2, ⟨4, 4, 1, 0⟩, true⟩,
     ⟨2, ⟨3, 0, 1, 0⟩, true⟩,
     ⟨3, ⟨5, 4, 3, 2⟩, true⟩,
     ⟨2, ⟨4, 4, 2, 1⟩, true⟩,
     ⟨2, ⟨5, 5, 2, 1⟩, false⟩,
     ⟨2, ⟨1, 1, 3, 3⟩, false⟩,
     ⟨2, ⟨5, 5, 3, 3⟩, false⟩,
     ⟨2, ⟨0, 3, 2, 1⟩, true⟩,
     ⟨2, ⟨2, 2, 2, 1⟩, false⟩,
     ⟨2, ⟨1, 1, 2, 1⟩, false⟩,
     ⟨2, ⟨0, 3, 0, 2⟩, true⟩,
     ⟨3, ⟨5, 4, 2, 1⟩, true⟩,
     ⟨2, ⟨3, 0, 0, 2⟩, true⟩,
     ⟨4, ⟨5, 3, 2, 1⟩, false⟩,
     ⟨3, ⟨4, 5, 2, 1⟩, false⟩,
     ⟨2, ⟨4, 4, 0, 2⟩, true⟩,
     ⟨2, ⟨2, 2, 0, 2⟩, false⟩,
     ⟨2, ⟨0, 3, 3, 3⟩, true⟩,
     ⟨2, ⟨1, 1, 0, 2⟩, false⟩,
     ⟨2, ⟨1, 1, 1, 0⟩, false⟩,
     ⟨2, ⟨2, 2, 1, 0⟩, false⟩,
     ⟨2, ⟨0, 3, 1, 0⟩, true⟩]
  | 14, 8 =>
    [⟨5, ⟨5, 1, 3, 1⟩, true⟩,
     ⟨1, ⟨3, 4, 3, 1⟩, true⟩,
     ⟨5, ⟨5, 1, 1, 2⟩, true⟩,
     ⟨5, ⟨5, 3, 3, 1⟩, false⟩,
     ⟨5, ⟨5, 3, 2, 2⟩, false⟩,
     ⟨1, ⟨3, 4, 2, 3⟩, true⟩,
     ⟨0, ⟨3, 4, 2, 3⟩, false⟩,
     ⟨5, ⟨5, 3, 1, 2⟩, false⟩,
     ⟨5, ⟨5, 1, 0, 1⟩, true⟩,
     ⟨5, ⟨5, 3, 0, 1⟩, false⟩,
     ⟨5, ⟨5, 1, 2, 2⟩, true⟩,
     ⟨0, ⟨3, 4, 3, 1⟩, false⟩]
  | _, _ => []

private theorem certificates_correct (y : Cell) : ∀ z : Cell,
    check y z (patterns y z) (certificates y z) = true := by
  fin_cases y <;> (intro z; fin_cases z <;> decide +kernel)

private theorem pattern_fits (y z : Cell) (p : Pattern) (hp : p ∈ patterns y z) :
    ∃ w : Witness, SameFibres (tag [0, 6] [y, z] p.r₀ p.r₁) (fun x => (w.oriented x).1) ∧
      SameFibres (tag [0, y] [6, z] p.c₀ p.c₁) (fun x => (w.oriented x).2) := by
  obtain ⟨w, hw⟩ := checked y z _ _ (certificates_correct y z) p hp
  obtain ⟨hr, hc⟩ := Bool.and_eq_true_iff.mp hw
  exact ⟨w, canon_fibres _ _ (beq_iff_eq.mp hr), canon_fibres _ _ (beq_iff_eq.mp hc)⟩

private def fibre (f : Cell → Label) (v : Label) : Finset Cell :=
  Finset.univ.filter (fun x => f x = v)

private def degree (f : Cell → Label) (v : Label) : ℕ := (fibre f v).card

private def labelsOf (f : Cell → Label) (n : ℕ) : Finset Label :=
  Finset.univ.filter (fun v => degree f v = n)

private theorem mem_fibre (f : Cell → Label) (v : Label) (x : Cell) :
    x ∈ fibre f v ↔ f x = v := by simp [fibre]

private theorem mem_labelsOf (f : Cell → Label) (n : ℕ) (v : Label) :
    v ∈ labelsOf f n ↔ degree f v = n := by simp [labelsOf]

private theorem only_two {α : Type} [DecidableEq α] (S : Finset α)
    (hS : S.card = 2) (x y : α) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    S = {x, y} :=
  (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    (by simp [hS, hne])).symm

private theorem through_double (f g : Cell → Label)
    (hinj : Function.Injective (fun x => (f x, g x)))
    (r c₀ c₁ : Label) (hr : degree f r = 2)
    (h : ∀ x, f x = r → g x = c₀ ∨ g x = c₁) :
    ∃ x y, f x = r ∧ f y = r ∧ g x = c₀ ∧ g y = c₁ := by
  obtain ⟨x, y, hxy, hf⟩ := Finset.card_eq_two.mp hr
  have hx : f x = r := (mem_fibre _ _ _).mp (by rw [hf]; simp)
  have hy : f y = r := (mem_fibre _ _ _).mp (by rw [hf]; simp)
  have hg : g x ≠ g y := fun e => hxy (hinj (Prod.ext (hx.trans hy.symm) e))
  rcases h x hx with h₀ | h₁ <;> rcases h y hy with h₂ | h₃
  · exact (hg (h₀.trans h₂.symm)).elim
  · exact ⟨x, y, hx, hy, h₀, h₃⟩
  · exact ⟨y, x, hy, hx, h₂, h₁⟩
  · exact (hg (h₁.trans h₃.symm)).elim

private def fibreList (f : Cell → Label) (v : Label) : List Cell :=
  cells.filter (fun x => f x == v)

private theorem mem_fibreList (f : Cell → Label) (v : Label) (x : Cell) :
    x ∈ fibreList f v ↔ f x = v := by simp [fibreList, cells]

private theorem fibreList_length (f : Cell → Label) (v : Label) :
    (fibreList f v).length = degree f v := by
  have he : (fibreList f v).toFinset = fibre f v := by
    ext x
    rw [List.mem_toFinset, mem_fibreList, mem_fibre]
  rw [degree, ← he, List.toFinset_card_of_nodup]
  exact (List.nodup_finRange 16).filter _

private theorem fibreList_triples (f : Cell → Label) (v : Label) (hv : degree f v = 3)
    (hcompat : ∀ x y, x ≠ y → f x = f y → compatible x y = true) :
    fibreList f v ∈ triples := by
  have hsub : List.Sublist (fibreList f v) cells := List.filter_sublist
  have hn : (fibreList f v).Nodup := (List.nodup_finRange 16).sublist hsub
  rw [triples_eq]
  refine List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨hsub, (fibreList_length f v).trans hv⟩, ?_⟩
  apply decide_eq_true
  simp only [List.Nodup] at hn
  exact hn.imp_of_mem
    (fun hx hy hne => hcompat _ _ hne
      (((mem_fibreList _ _ _).mp hx).trans ((mem_fibreList _ _ _).mp hy).symm))

private theorem ordered_triples (f : Cell → Label) (h : (labelsOf f 3).card = 2) :
    ∃ u v, u ≠ v ∧ labelsOf f 3 = {u, v} ∧
      degree f u = 3 ∧ degree f v = 3 ∧ ordered (fibreList f u) (fibreList f v) = true := by
  obtain ⟨u, v, hne, he⟩ := Finset.card_eq_two.mp h
  have hu : degree f u = 3 := (mem_labelsOf _ _ _).mp (by rw [he]; simp)
  have hv : degree f v = 3 := (mem_labelsOf _ _ _).mp (by rw [he]; simp)
  have head (j : Label) (hj : degree f j = 3) : f ((fibreList f j).headD 0) = j := by
    apply (mem_fibreList _ _ _).mp
    cases hjs : fibreList f j with
    | nil => have hz := fibreList_length f j; simp [hjs, hj] at hz
    | cons x xs => simp
  have hh : (fibreList f u).headD 0 ≠ (fibreList f v).headD 0 := by
    intro hxy
    exact hne ((head u hu).symm.trans ((congrArg f hxy).trans (head v hv)))
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · exact ⟨u, v, hne, he, hu, hv, decide_eq_true hlt⟩
  · exact ⟨v, u, hne.symm, he.trans (Finset.pair_comm _ _), hv, hu, decide_eq_true hgt⟩

private theorem tag_fibres (f : Cell → Label) (a b c d : List Cell)
    (u v j k : Label)
    (ha : ∀ x, x ∈ a ↔ f x = u) (hb : ∀ x, x ∈ b ↔ f x = v)
    (hc : ∀ x, x ∈ c ↔ f x = j) (hd : ∀ x, x ∈ d ↔ f x = k)
    (hs : ∀ x, f x ≠ u → f x ≠ v → f x ≠ j → f x ≠ k → degree f (f x) = 1) :
    SameFibres f (tag a b c d) := by
  intro x y
  unfold tag
  simp only [ha, hb, hc, hd]
  constructor
  · intro he
    rw [he]
    split_ifs with h₀ h₁ h₂ h₃
    · rfl
    · rfl
    · rfl
    · rfl
    · have hs' := hs y h₀ h₁ h₂ h₃
      have hxy : x = y := Finset.card_le_one.mp hs'.le x ((mem_fibre _ _ _).mpr he)
        y ((mem_fibre _ _ _).mpr rfl)
      rw [hxy]
  · intro he
    split_ifs at he <;> try omega
    · grind
    · grind
    · grind
    · grind
    · exact congrArg f (Fin.ext (by omega))

private theorem double_list (f : Cell → Label) (v : Label) (hv : degree f v = 2)
    (x y : Cell) (hx : f x = v) (hy : f y = v) (hne : x ≠ y) (z : Cell) :
    z ∈ [x, y] ↔ f z = v := by
  rw [← mem_fibre f v z, only_two _ hv x y ((mem_fibre _ _ _).mpr hx)
    ((mem_fibre _ _ _).mpr hy) hne]
  simp

private theorem outside_single (f : Cell → Label) (u v j k : Label)
    (hd : labelsOf f 2 = {u, v}) (ht : labelsOf f 3 = {j, k})
    (hval : ∀ x, degree f x = 1 ∨ degree f x = 2 ∨ degree f x = 3)
    (x : Cell) (hx : f x ≠ u) (hy : f x ≠ v) (hj : f x ≠ j) (hk : f x ≠ k) :
    degree f (f x) = 1 := by
  rcases hval (f x) with h | h | h
  · exact h
  · have he := (mem_labelsOf _ _ _).mpr h
    simp [hd, hx, hy] at he
  · have he := (mem_labelsOf _ _ _).mpr h
    simp [ht, hj, hk] at he

private theorem mem_available (f : Cell → Label) (v : Label) (used : List Cell)
    (h : fibreList f v ∈ triples) (hu : ∀ x ∈ used, f x ≠ v) :
    fibreList f v ∈ available used := by
  refine List.mem_filter.mpr ⟨h, List.all_eq_true.mpr ?_⟩
  intro x hx
  have he := (mem_fibreList _ _ _).mp hx
  simpa using fun hin : x ∈ used => hu x hin he

private theorem pattern_of_grid (P : Cell → Point)
    (y z : Cell) (r₀ r₁ c₀ c₁ : Label)
    (grid : P 0 = (r₀, c₀) ∧ P 6 = (r₀, c₁) ∧ P y = (r₁, c₀) ∧ P z = (r₁, c₁))
    (hcent : centreOK y z = true)
    (hR : labelsOf (fun x => (P x).1) 2 = {r₀, r₁})
    (hC : labelsOf (fun x => (P x).2) 2 = {c₀, c₁})
    (hR3 : (labelsOf (fun x => (P x).1) 3).card = 2)
    (hC3 : (labelsOf (fun x => (P x).2) 3).card = 2)
    (hvr : ∀ v, degree (fun x => (P x).1) v = 1 ∨ degree (fun x => (P x).1) v = 2 ∨
      degree (fun x => (P x).1) v = 3)
    (hvc : ∀ v, degree (fun x => (P x).2) v = 1 ∨ degree (fun x => (P x).2) v = 2 ∨
      degree (fun x => (P x).2) v = 3)
    (hforce : ∀ x, degree (fun x => (P x).1) (P x).1 = 3 →
      degree (fun x => (P x).2) (P x).2 = 1)
    (hrow : ∀ x x', x ≠ x' → (P x).1 = (P x').1 → compatible x x' = true)
    (hcol : ∀ x x', x ≠ x' → (P x).2 = (P x').2 → compatible x x' = true) :
    ∃ p ∈ patterns y z,
      SameFibres (fun x => (P x).1) (tag [0, 6] [y, z] p.r₀ p.r₁) ∧
      SameFibres (fun x => (P x).2) (tag [0, y] [6, z] p.c₀ p.c₁) := by
  let R (x : Cell) := (P x).1
  let C (x : Cell) := (P x).2
  obtain ⟨a, b, hab, hRab, ha, hb, horderR⟩ := ordered_triples R hR3
  obtain ⟨c, d, hcd, hCcd, hc, hd, horderC⟩ := ordered_triples C hC3
  let A := fibreList R a
  let B := fibreList R b
  let U := fibreList C c
  let V := fibreList C d
  let centre : List Cell := [0, 6, y, z]
  have hr₀ : degree R r₀ = 2 := (mem_labelsOf _ _ _).mp (by rw [hR]; simp)
  have hr₁ : degree R r₁ = 2 := (mem_labelsOf _ _ _).mp (by rw [hR]; simp)
  have hc₀ : degree C c₀ = 2 := (mem_labelsOf _ _ _).mp (by rw [hC]; simp)
  have hc₁ : degree C c₁ = 2 := (mem_labelsOf _ _ _).mp (by rw [hC]; simp)
  have centreR (x : Cell) (hx : x ∈ centre) : degree R (R x) = 2 := by
    simp only [centre, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [R, grid, hr₀, hr₁]
  have centreC (x : Cell) (hx : x ∈ centre) : degree C (C x) = 2 := by
    simp only [centre, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [C, grid, hc₀, hc₁]
  have hRowExclude (v : Label) (hv : degree R v = 3) (x : Cell) (hx : x ∈ centre) :
      R x ≠ v := by
    intro he
    have e := centreR x hx
    rw [he, hv] at e
    contradiction
  have hColExclude (v : Label) (hv : degree C v = 3) (x : Cell) (hx : x ∈ B ++ (A ++ centre)) :
      C x ≠ v := by
    have notAt (hx : degree R (R x) = 3) : C x ≠ v := by
      have e := hforce x hx
      change degree C (C x) = 1 at e
      intro he
      rw [he, hv] at e
      contradiction
    simp only [List.mem_append] at hx
    rcases hx with h | h | h
    · apply notAt
      rw [(mem_fibreList _ _ _).mp h, hb]
    · apply notAt
      rw [(mem_fibreList _ _ _).mp h, ha]
    · intro he
      have e := centreC x h
      rw [he, hv] at e
      contradiction
  have hA := mem_available R a centre (fibreList_triples R a ha hrow) (hRowExclude a ha)
  have hB : B ∈ available (A ++ centre) := by
    apply mem_available R b _ (fibreList_triples R b hb hrow)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [(mem_fibreList _ _ _).mp hx]
      exact hab
    · exact hRowExclude b hb x hx
  have hU := mem_available C c (B ++ (A ++ centre)) (fibreList_triples C c hc hcol) (hColExclude c hc)
  have hV : V ∈ available (U ++ (B ++ (A ++ centre))) := by
    apply mem_available C d _ (fibreList_triples C d hd hcol)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [(mem_fibreList _ _ _).mp hx]
      exact hcd
    · exact hColExclude d hd x hx
  refine ⟨⟨A, B, U, V⟩, ?_, ?_, ?_⟩
  · unfold patterns
    rw [ite_eq_left hcent]
    exact List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr
      ⟨B, List.mem_filter.mpr ⟨hB, horderR⟩, List.mem_flatMap.mpr
        ⟨U, hU, List.mem_map.mpr ⟨V, List.mem_filter.mpr ⟨hV, horderC⟩, rfl⟩⟩⟩⟩
  · apply tag_fibres R _ _ A B r₀ r₁ a b
    · exact double_list R r₀ hr₀ 0 6 (congrArg Prod.fst grid.1) (congrArg Prod.fst grid.2.1) (by decide)
    · apply double_list R r₁ hr₁ y z (congrArg Prod.fst grid.2.2.1) (congrArg Prod.fst grid.2.2.2)
      have he := (Bool.and_eq_true_iff.mp hcent).2
      intro heq
      exact (compatible_iff _ _).mp he 0 (congrArg (fun x => colour x 0) heq)
    · exact mem_fibreList _ _
    · exact mem_fibreList _ _
    · exact outside_single R _ _ _ _ hR hRab hvr
  · have hn : ([0,6,y,z] : List Cell).Nodup :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcent).1).1).1
    have hn₁ : (0 : Cell) ≠ y := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
    have hn₂ : (6 : Cell) ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [e])
    apply tag_fibres C _ _ U V c₀ c₁ c d
    · exact double_list C c₀ hc₀ 0 y (congrArg Prod.snd grid.1) (congrArg Prod.snd grid.2.2.1) hn₁
    · exact double_list C c₁ hc₁ 6 z (congrArg Prod.snd grid.2.1) (congrArg Prod.snd grid.2.2.2) hn₂
    · exact mem_fibreList _ _
    · exact mem_fibreList _ _
    · exact outside_single C _ _ _ _ hC hCcd hvc

private theorem colour_eq_iff (x y : Cell) (a : Axis) :
    colour x a = colour y a ↔ kleinVal x a = kleinVal y a :=
  ⟨fun h => Fin.ext (congrArg (fun k : Fin 4 => k.val) h),
   fun h => Fin.ext (congrArg (fun k : Label => k.val) h)⟩

private theorem chart (L : Levels) (hL : IsArray L) (hB : HasBlock4 L)
    (hk : ∀ p ∈ block L, (L 2 p).val = ((L 0 p).val ^^^ (L 1 p).val) % 4) :
    ∃ P : Cell → Point, Function.Injective P ∧ table P = block L ∧
      ∀ x a, L a (P x) = kleinVal x a := by
  classical
  choose P hP using fun x : Cell => (hL.2.2 0 1 (by decide)).surjective (kleinVal x 0, kleinVal x 1)
  have hv₀ (x : Cell) : L 0 (P x) = kleinVal x 0 := congrArg Prod.fst (hP x)
  have hv₁ (x : Cell) : L 1 (P x) = kleinVal x 1 := congrArg Prod.snd (hP x)
  have hm (x : Cell) : P x ∈ block L := markedPair hB _ 0 1 (by decide)
    (by rw [hv₀]; exact kleinMarked _ _) (by rw [hv₁]; exact kleinMarked _ _)
  have hv₂ (x : Cell) : L 2 (P x) = kleinVal x 2 := by
    apply Fin.ext
    rw [hk _ (hm x), hv₀, hv₁]
    rfl
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x y he
    apply cell_ext x y
    · apply (colour_eq_iff _ _ _).mpr
      rw [← hv₀, ← hv₀, he]
    · apply (colour_eq_iff _ _ _).mpr
      rw [← hv₁, ← hv₁, he]
  · ext p
    constructor
    · intro hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      exact hm x
    · intro hp
      obtain ⟨x, h₀, h₁⟩ := kleinPair 0 1 (by decide)
        ⟨(L 0 p).val, allMarked hp 0⟩ ⟨(L 1 p).val, allMarked hp 1⟩
      apply Finset.mem_image.mpr
      exact ⟨x, Finset.mem_univ _, (hL.2.2 0 1 (by decide)).injective
        (Prod.ext ((hv₀ x).trans (Fin.ext h₀)) ((hv₁ x).trans (Fin.ext h₁)))⟩
  · intro x a
    fin_cases a
    · exact hv₀ x
    · exact hv₁ x
    · exact hv₂ x

private theorem degree_chart (P : Cell → Point) (hP : Function.Injective P)
    (L : Levels) (hTable : table P = block L) (f : Point → Label) (v : Label) :
    degree (f ∘ P) v = ((block L).filter (fun p => f p = v)).card := by
  rw [degree, ← hTable]
  apply Finset.card_bij (fun x _ => P x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
      (mem_fibre _ _ _).mp hx⟩
  · intro x _ y _ he
    exact hP he
  · intro p hp
    obtain ⟨hpTable, hpLabel⟩ := Finset.mem_filter.mp hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hpTable
    exact ⟨x, (mem_fibre _ _ _).mpr hpLabel, rfl⟩

private theorem degree_move (P : Cell → Point) (m : Move) (f : Point → Label) (v : Label) :
    degree (fun x => f (P (m.cell x))) v = degree (fun x => f (P x)) v :=
  Finset.card_bijective m.cell (move_bijective m) (fun x => by simp only [mem_fibre])

private theorem chart_compatible (P : Cell → Point) (hP : Function.Injective P)
    (L : Levels) (hv : ∀ x a, L a (P x) = kleinVal x a)
    (f : Point → Label)
    (hf : ∀ a, Function.Injective (fun p => (f p, L a p))) (x y : Cell)
    (hne : x ≠ y) (he : f (P x) = f (P y)) :
    compatible x y = true := by
  apply (compatible_iff _ _).mpr
  intro a ha
  apply hne
  apply hP
  apply hf a
  exact Prod.ext he ((hv x a).trans (((colour_eq_iff _ _ _).mp ha).trans (hv y a).symm))

private theorem compatible_move (m : Move) (x y : Cell) (h : compatible (m.cell x) (m.cell y) = true) :
    compatible x y = true := by
  apply (compatible_iff _ _).mpr
  intro a he
  obtain ⟨b, hb⟩ := (axis_bijective m.axes).surjective a
  have he' : colour x (m.axis b) = colour y (m.axis b) := by
    change axisPerm m.axes b = a at hb
    simpa only [Move.axis, hb] using he
  exact (compatible_iff _ _).mp h b ((move_colour m b x y).mpr he')

private theorem realize_pattern (L : Levels) (hL : IsArray L) (P : Cell → Point)
    (hv : ∀ x a, L a (P x) = kleinVal x a) (m : Move) (w : Witness)
    (hr : SameFibres (fun x => (P (m.cell x)).1) (fun x => (w.oriented x).1))
    (hc : SameFibres (fun x => (P (m.cell x)).2) (fun x => (w.oriented x).2)) :
    ∃ L' : Levels, IsArray L' ∧ ∀ x a, L' a (targets w.target x) = kleinVal x a := by
  classical
  let em := Equiv.ofBijective m.axis (axis_bijective m.axes)
  let ew := Equiv.ofBijective w.move.axis (axis_bijective w.move.axes)
  let q := ew.trans em.symm
  have hq (a : Axis) : m.axis (q a) = w.move.axis a := em.apply_symm_apply (ew a)
  have hvalues (a : Axis) :
      SameFibres (fun x => L (q a) (P (m.cell x))) (fun x => kleinVal (w.move.cell x) a) := by
    intro x y
    change L (q a) (P (m.cell x)) = L (q a) (P (m.cell y)) ↔
      kleinVal (w.move.cell x) a = kleinVal (w.move.cell y) a
    rw [hv, hv, ← colour_eq_iff, ← colour_eq_iff]
    exact ((move_colour m (q a) x y).trans (by rw [hq])).trans (move_colour w.move a x y).symm
  have result : ∃ L' : Levels, IsArray L' ∧
      ∀ x a, L' a (w.point x) = kleinVal (w.move.cell x) a := by
    cases hs : w.swap
    · apply transport L hL (fun x => P (m.cell x)) w.point q
        (fun x => kleinVal (w.move.cell x))
      · simpa [Witness.oriented, hs] using hr
      · simpa [Witness.oriented, hs] using hc
      · exact hvalues
    · apply transport (fun a p => L a p.swap) (swap_array L hL)
        (fun x => (P (m.cell x)).swap) w.point q (fun x => kleinVal (w.move.cell x))
      · simpa [Witness.oriented, hs] using hc
      · simpa [Witness.oriented, hs] using hr
      · exact hvalues
  obtain ⟨L', hL', hvals⟩ := result
  refine ⟨L', hL', fun x a => ?_⟩
  obtain ⟨y, rfl⟩ := (move_bijective w.move).surjective x
  exact hvals y a

theorem Conjectures.MolsTen.UuKleinOrbitReduction : (by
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
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  let IsKleinBlock : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk L → (L 2 p).val = ((L 0 p).val ^^^ (L 1 p).val) % 4
  let kleinVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let klein0 : Fin 16 → Point := ![(4,0),(5,1),(1,4),(0,5),(1,6),(0,7),(6,1),(7,0),(0,8),(1,9),(2,3),(3,2),(2,2),(3,3),(8,0),(9,1)]
  let klein1 : Fin 16 → Point := ![(4,0),(5,1),(1,4),(0,5),(1,6),(0,7),(6,1),(7,0),(0,8),(1,9),(3,2),(2,3),(2,2),(3,3),(8,0),(9,1)]
  let klein3 : Fin 16 → Point := ![(2,2),(1,4),(4,1),(0,5),(5,1),(0,6),(6,0),(2,3),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(3,3),(9,1)]
  let klein4 : Fin 16 → Point := ![(2,3),(1,4),(4,1),(0,5),(5,1),(0,6),(6,0),(2,2),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(3,3),(9,1)]
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    IsKleinBlock L → ProfOf (tB L) = (6, 2, 2, 0) → ProfOf (tC L) = (6, 2, 2, 0) →
    ∃ L' : Levels, IsArray L' ∧
      ((∀ x : Fin 16, ∀ a : Axis, L' a (klein0 x) = kleinVal x a) ∨
       (∀ x : Fin 16, ∀ a : Axis, L' a (klein1 x) = kleinVal x a) ∨
       (∀ x : Fin 16, ∀ a : Axis, L' a (klein3 x) = kleinVal x a) ∨
       (∀ x : Fin 16, ∀ a : Axis, L' a (klein4 x) = kleinVal x a)))) := by
  classical
  dsimp only
  intro L hL hB hcard hk hpR hpC
  obtain ⟨hvr, hvc, hforced⟩ := forcedStructure L hL hB hcard hpR hpC
  obtain ⟨P, hP, hTable, hValues⟩ := chart L hL hB hk
  let R (x : Cell) := (P x).1
  let C (x : Cell) := (P x).2
  have dR (v : Label) : degree R v = ((block L).filter (fun p => p.1 = v)).card :=
    degree_chart P hP L hTable Prod.fst v
  have dC (v : Label) : degree C v = ((block L).filter (fun p => p.2 = v)).card :=
    degree_chart P hP L hTable Prod.snd v
  have hR2 : (labelsOf R 2).card = 2 := by
    simpa only [labelsOf, dR, block] using congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) hpR
  have hC2 : (labelsOf C 2).card = 2 := by
    simpa only [labelsOf, dC, block] using congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) hpC
  have hR3 : (labelsOf R 3).card = 2 := by
    simpa only [labelsOf, dR, block] using congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) hpR
  have hC3 : (labelsOf C 3).card = 2 := by
    simpa only [labelsOf, dC, block] using congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) hpC
  obtain ⟨r₀, r₁, hrne, hR⟩ := Finset.card_eq_two.mp hR2
  obtain ⟨c₀, c₁, hcne, hC⟩ := Finset.card_eq_two.mp hC2
  have hr₀ : degree R r₀ = 2 := (mem_labelsOf _ _ _).mp (by rw [hR]; simp)
  have hr₁ : degree R r₁ = 2 := (mem_labelsOf _ _ _).mp (by rw [hR]; simp)
  have point_mem (x : Cell) : P x ∈ block L := by
    rw [← hTable]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have support (r : Label) (hr : degree R r = 2) (x : Cell) (hx : R x = r) :
      C x = c₀ ∨ C x = c₁ := by
    have hh : degree R (R x) = 2 ↔ degree C (C x) = 2 := by
      simpa only [dR, dC, R, C, block] using (hforced (P x) (point_mem x)).2.2
    have hm : C x ∈ labelsOf C 2 := (mem_labelsOf _ _ _).mpr (hh.mp (hx.symm ▸ hr))
    simpa only [hC, Finset.mem_insert, Finset.mem_singleton] using hm
  obtain ⟨x₀, x₁, hx₀R, hx₁R, hx₀C, hx₁C⟩ := through_double R C hP _ _ _ hr₀ (support _ hr₀)
  obtain ⟨x₂, x₃, hx₂R, hx₃R, hx₂C, hx₃C⟩ := through_double R C hP _ _ _ hr₁ (support _ hr₁)
  have hRow (x y : Cell) (hne : x ≠ y) (he : R x = R y) : compatible x y = true :=
    chart_compatible P hP L hValues Prod.fst (fun a => (hL.1 a).injective) x y hne he
  have hCol (x y : Cell) (hne : x ≠ y) (he : C x = C y) : compatible x y = true :=
    chart_compatible P hP L hValues Prod.snd (fun a => (hL.2.1 a).injective) x y hne he
  let m := normalizer x₀ x₁
  have hmove := normalize x₀ x₁ (hRow x₀ x₁
    (fun he => hcne (hx₀C.symm.trans ((congrArg C he).trans hx₁C))) (hx₀R.trans hx₁R.symm))
  obtain ⟨y, hy⟩ := (move_bijective m).surjective x₂
  obtain ⟨z, hz⟩ := (move_bijective m).surjective x₃
  let Q (x : Cell) := P (m.cell x)
  let R' (x : Cell) := (Q x).1
  let C' (x : Cell) := (Q x).2
  have eR (v : Label) : degree R' v = degree R v := degree_move P m Prod.fst v
  have eC (v : Label) : degree C' v = degree C v := degree_move P m Prod.snd v
  have grid : Q 0 = (r₀, c₀) ∧ Q 6 = (r₀, c₁) ∧ Q y = (r₁, c₀) ∧ Q z = (r₁, c₁) := by
    change m.cell 0 = x₀ ∧ m.cell 6 = x₁ at hmove
    dsimp only [Q]
    rw [hmove.1, hmove.2, hy, hz]
    exact ⟨Prod.ext hx₀R hx₀C, Prod.ext hx₁R hx₁C, Prod.ext hx₂R hx₂C, Prod.ext hx₃R hx₃C⟩
  have hQR (x x' : Cell) (hne : x ≠ x') (he : R' x = R' x') : compatible x x' = true :=
    compatible_move m x x' (hRow _ _ (fun e => hne ((move_bijective m).injective e)) he)
  have hQC (x x' : Cell) (hne : x ≠ x') (he : C' x = C' x') : compatible x x' = true :=
    compatible_move m x x' (hCol _ _ (fun e => hne ((move_bijective m).injective e)) he)
  have hNodup : ([0,6,y,z] : List Cell).Nodup := by
    have h : ([Q 0, Q 6, Q y, Q z] : List Point).Nodup := by
      simp [grid, hrne, hcne]
    exact List.Nodup.of_map (f := Q) h
  have h0y : (0 : Cell) ≠ y := fun e => (List.nodup_cons.mp hNodup).1 (by simp [e])
  have h6z : (6 : Cell) ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp hNodup).2).1 (by simp [e])
  have hyz : y ≠ z := fun e =>
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hNodup).2).2).1 (by simp [e])
  have hcent : centreOK y z = true := by
    have he0 : C' 0 = C' y := (congrArg Prod.snd grid.1).trans (congrArg Prod.snd grid.2.2.1).symm
    have he6 : C' 6 = C' z := (congrArg Prod.snd grid.2.1).trans (congrArg Prod.snd grid.2.2.2).symm
    have hey : R' y = R' z := (congrArg Prod.fst grid.2.2.1).trans (congrArg Prod.fst grid.2.2.2).symm
    simp [centreOK, hNodup, hQC _ _ h0y he0, hQC _ _ h6z he6, hQR _ _ hyz hey]
  have hQforce (x : Cell) : degree R' (Q x).1 = 3 → degree C' (Q x).2 = 1 := by
    simpa only [eR, eC, dR, dC, block] using (hforced (Q x) (point_mem (m.cell x))).1
  obtain ⟨p, hp, hpRow, hpCol⟩ := pattern_of_grid Q y z r₀ r₁ c₀ c₁ grid hcent
    (by
      change labelsOf R' 2 = _
      simpa only [labelsOf, eR] using hR)
    (by
      change labelsOf C' 2 = _
      simpa only [labelsOf, eC] using hC)
    (by
      change (labelsOf R' 3).card = 2
      simpa only [labelsOf, eR] using hR3)
    (by
      change (labelsOf C' 3).card = 2
      simpa only [labelsOf, eC] using hC3)
    (by
      intro v
      change degree R' v = 1 ∨ degree R' v = 2 ∨ degree R' v = 3
      rw [eR, dR]
      exact hvr v)
    (by
      intro v
      change degree C' v = 1 ∨ degree C' v = 2 ∨ degree C' v = 3
      rw [eC, dC]
      exact hvc v)
    hQforce hQR hQC
  obtain ⟨w, wr, wc⟩ := pattern_fits y z p hp
  have hResult := realize_pattern L hL P hValues m w
    (fun x y => (hpRow x y).trans (wr x y))
    (fun x y => (hpCol x y).trans (wc x y))
  generalize w.target = i at hResult
  obtain ⟨L', hL', hvals⟩ := hResult
  refine ⟨L', hL', ?_⟩
  fin_cases i
  · exact Or.inl hvals
  · exact Or.inr (Or.inl hvals)
  · exact (excludeKlein klein2 0 4 0 1 (by decide) klein2Certificate ⟨L', hL', hvals⟩).elim
  · exact Or.inr (Or.inr (Or.inl hvals))
  · exact Or.inr (Or.inr (Or.inr hvals))
  · exact (excludeKlein klein5 9 7 0 1 (by decide) klein5Certificate ⟨L', hL', hvals⟩).elim
