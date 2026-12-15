import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

namespace MolsTenConfinement

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label
private abbrev Index := Point → Label

private abbrev Indexed (L : Levels) (index : Index) :=
  ∀ a : Axis, Function.Bijective (fun p => (index p, L a p))

private abbrev Array (L : Levels) :=
  Indexed L Prod.fst ∧ Indexed L Prod.snd ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private abbrev Closed (L : Levels) :=
  ∀ p : Point, ((((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
    (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
    (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3))

private abbrev BlockPoint (L : Levels) (p : Point) :=
  (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3

private abbrev FarPoint (L : Levels) (p : Point) :=
  3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val

private abbrev block (L : Levels) : Finset Point := Finset.univ.filter (BlockPoint L)
private abbrev far (L : Levels) : Finset Point := Finset.univ.filter (FarPoint L)

private abbrev fibre {α β : Type} [DecidableEq β]
    (S : Finset α) (f : α → β) (b : β) := S.filter (fun p => f p = b)

private abbrev trace (S : Finset Point) (index : Index) (i : Label) :=
  (fibre S index i).card

private abbrev heavy (t : Label → ℕ) := Finset.univ.filter (fun i => 2 ≤ t i)
private abbrev count (t : Label → ℕ) (n : ℕ) :=
  (Finset.univ.filter (fun i => t i = n)).card
private abbrev profile (t : Label → ℕ) := (count t 0, count t 1, count t 2, count t 3)

private abbrev Cyclic (L : Levels) :=
  ∀ p : Point, p ∈ block L → (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 3

private abbrev extend (π : Equiv.Perm (Fin 3)) (v : Label) : Label :=
  if h : v.val < 3 then ⟨(π ⟨v.val, h⟩).val, Nat.lt_trans (π ⟨v.val, h⟩).isLt (by decide)⟩ else v

private abbrev relabel (L : Levels) (πR πD πA : Equiv.Perm (Fin 3)) : Levels :=
  fun a p => if a = 0 then extend πR (L 0 p) else if a = 1 then extend πD (L 1 p)
    else extend πA (L 2 p)

private theorem extend_lt (π : Equiv.Perm (Fin 3)) (v : Label) :
    (extend π v).val < 3 ↔ v.val < 3 := by
  by_cases hv : v.val < 3
  · simp only [extend, dite_eq_left hv]
    exact iff_of_true (π ⟨v.val, hv⟩).isLt hv
  · simp only [extend, dite_eq_right hv]

private theorem extend_val (π : Equiv.Perm (Fin 3)) (v : Label) (hv : v.val < 3) :
    (extend π v).val = (π ⟨v.val, hv⟩).val := by
  simp only [extend, dite_eq_left hv]

private theorem extend_inv (π : Equiv.Perm (Fin 3)) (v : Label) :
    extend π.symm (extend π v) = v := by
  by_cases hv : v.val < 3
  · have hπ := (π ⟨v.val, hv⟩).isLt
    apply Fin.ext
    simp only [extend, dite_eq_left hv, dite_eq_left hπ, Fin.eta, Equiv.symm_apply_apply]
  · simp only [extend, dite_eq_right hv]

private theorem invariance (L : Levels) (hA : Array L) (hC : Closed L)
    (πR πD πA : Equiv.Perm (Fin 3)) :
    Array (relabel L πR πD πA) ∧ Closed (relabel L πR πD πA) ∧
    block (relabel L πR πD πA) = block L := by
  let perm (π : Equiv.Perm (Fin 3)) : Equiv.Perm Label :=
    ⟨extend π, extend π.symm, extend_inv π, extend_inv π.symm⟩
  let σ (a : Axis) : Equiv.Perm Label :=
    if a = 0 then perm πR else if a = 1 then perm πD else perm πA
  have hRel (a : Axis) (p : Point) :
      relabel L πR πD πA a p = σ a (L a p) := by
    fin_cases a <;> rfl
  have hMarked (a : Axis) (p : Point) :
      (relabel L πR πD πA a p).val < 3 ↔ (L a p).val < 3 := by
    fin_cases a <;> exact extend_lt _ _
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a
    simp only [hRel]
    exact ((Equiv.refl Label).prodCongr (σ a)).bijective.comp (hA.1 a)
  · intro a
    simp only [hRel]
    exact ((Equiv.refl Label).prodCongr (σ a)).bijective.comp (hA.2.1 a)
  · intro a e hae
    simp only [hRel]
    exact ((σ a).prodCongr (σ e)).bijective.comp (hA.2.2 a e hae)
  · simpa only [Closed, hMarked] using hC
  · ext p
    simp only [block, BlockPoint, Finset.mem_filter, hMarked]

private theorem reducedSquare (f : Fin 3 → Fin 3 → Fin 3)
    (hr : ∀ i, Function.Injective (f i)) (hc : ∀ j, Function.Injective (fun i => f i j))
    (hrow : ∀ j, f 0 j = j) (hcol : ∀ i, f i 0 = i) (i j : Fin 3) :
    (f i j).val = (i.val + j.val) % 3 := by
  have entries : ∀ a b c d : Fin 3,
      a ≠ 1 → b ≠ 1 → c ≠ 2 → d ≠ 2 →
      a ≠ 1 → c ≠ 1 → b ≠ 2 → d ≠ 2 →
      a ≠ b → c ≠ d → a ≠ c → b ≠ d →
      a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by decide
  have rowNe (x y z : Fin 3) (h : y ≠ z) : f x y ≠ f x z :=
    fun he => h (hr x he)
  have colNe (x y z : Fin 3) (h : y ≠ z) : f y x ≠ f z x :=
    fun he => h (hc x he)
  obtain ⟨ha, hb, hc', hd⟩ := entries (f 1 1) (f 1 2) (f 2 1) (f 2 2)
    (by simpa only [hcol] using rowNe 1 1 0 (by decide)) (by simpa only [hcol] using rowNe 1 2 0 (by decide))
    (by simpa only [hcol] using rowNe 2 1 0 (by decide)) (by simpa only [hcol] using rowNe 2 2 0 (by decide))
    (by simpa only [hrow] using colNe 1 1 0 (by decide)) (by simpa only [hrow] using colNe 1 2 0 (by decide))
    (by simpa only [hrow] using colNe 2 1 0 (by decide)) (by simpa only [hrow] using colNe 2 2 0 (by decide))
    (rowNe 1 1 2 (by decide)) (rowNe 2 1 2 (by decide))
    (colNe 1 1 2 (by decide)) (colNe 2 1 2 (by decide))
  have cases3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl <;> first
    | rw [hrow]; rfl
    | rw [hcol]; rfl
    | rw [ha]; rfl
    | rw [hb]; rfl
    | rw [hc']; rfl
    | rw [hd]; rfl

private theorem normalize (L : Levels) (hA : Array L) (hC : Closed L) :
    ∃ πR πD πA : Equiv.Perm (Fin 3), Cyclic (relabel L πR πD πA) := by
  classical
  let emb (i : Fin 3) : Label := ⟨i.val, by omega⟩
  have emb_inj : Function.Injective emb := fun _ _ h => Fin.ext (congrArg (fun x => x.val) h)
  let e := Equiv.ofBijective (fun p : Point => (L 0 p, L 1 p)) (hA.2.2 0 1 (by decide))
  let cell (i j : Fin 3) := e.symm (emb i, emb j)
  have coords (i j : Fin 3) : L 0 (cell i j) = emb i ∧ L 1 (cell i j) = emb j := by
    have eq := e.apply_symm_apply (emb i, emb j)
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  let f (i j : Fin 3) : Fin 3 := ⟨(L 2 (cell i j)).val, (hC (cell i j)).1
    ⟨(coords i j).1 ▸ i.isLt, (coords i j).2 ▸ j.isLt⟩⟩
  have hr (i) : Function.Injective (f i) := by
    intro j k h
    have hp : cell i j = cell i k := (hA.2.2 0 2 (by decide)).1
      (Prod.ext ((coords i j).1.trans (coords i k).1.symm) (Fin.ext (congrArg (fun x => x.val) h)))
    exact emb_inj ((coords i j).2.symm.trans ((congrArg (L 1) hp).trans (coords i k).2))
  have hc (j) : Function.Injective (fun i => f i j) := by
    intro i k h
    have hp : cell i j = cell k j := (hA.2.2 1 2 (by decide)).1
      (Prod.ext ((coords i j).2.trans (coords k j).2.symm) (Fin.ext (congrArg (fun x => x.val) h)))
    exact emb_inj ((coords i j).1.symm.trans ((congrArg (L 0) hp).trans (coords k j).1))
  let πA : Equiv.Perm (Fin 3) :=
    (Equiv.ofBijective (f 0) ⟨hr 0, Finite.surjective_of_injective (hr 0)⟩).symm
  have hπA (j : Fin 3) : πA (f 0 j) = j := Equiv.symm_apply_apply _ _
  let πR : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective _ ⟨πA.injective.comp (hc 0),
      Finite.surjective_of_injective (πA.injective.comp (hc 0))⟩
  have hπR (i : Fin 3) : πR i = πA (f i 0) := rfl
  have hzero : πR.symm 0 = 0 := by
    apply πR.injective
    rw [Equiv.apply_symm_apply, hπR, hπA]
  let g (i j : Fin 3) := πA (f (πR.symm i) j)
  have hg := reducedSquare g
    (fun i => πA.injective.comp (hr (πR.symm i)))
    (fun j => (πA.injective.comp (hc j)).comp πR.symm.injective)
    (fun j => by simp only [g, hzero, hπA])
    (fun i => by
      change πA (f (πR.symm i) 0) = i
      rw [← hπR, Equiv.apply_symm_apply])
  refine ⟨πR, Equiv.refl _, πA, ?_⟩
  intro p hp
  have hmem : p ∈ block L := by
    rwa [(invariance L hA hC πR (Equiv.refl _) πA).2.2] at hp
  obtain ⟨h0, h1, h2⟩ := (Finset.mem_filter.mp hmem).2
  let i : Fin 3 := ⟨(L 0 p).val, h0⟩
  let j : Fin 3 := ⟨(L 1 p).val, h1⟩
  have hp' : cell i j = p := by
    apply e.injective
    exact e.apply_symm_apply _
  change (extend πA (L 2 p)).val =
    ((extend πR (L 0 p)).val + (extend (Equiv.refl _) (L 1 p)).val) % 3
  rw [extend_val _ _ h2, extend_val _ _ h0, extend_val _ _ h1]
  have hf : f i j = ⟨(L 2 p).val, h2⟩ := Fin.ext (congrArg (fun q => (L 2 q).val) hp')
  rw [← hf]
  simpa only [g, Equiv.symm_apply_apply, Equiv.refl_apply] using hg (πR i) j

private theorem cyclicKey (a b c d : ℕ) (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (hd : d < 3) (h1 : a ≠ c) (h2 : b ≠ d) (h3 : (a + b) % 3 ≠ (c + d) % 3) :
    (a + 2 * b) % 3 = (c + 2 * d) % 3 := by
  have check : ∀ a b c d : Fin 3, a.val ≠ c.val → b.val ≠ d.val →
      (a.val + b.val) % 3 ≠ (c.val + d.val) % 3 →
      (a.val + 2 * b.val) % 3 = (c.val + 2 * d.val) % 3 := by decide
  exact check ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ h1 h2 h3

private theorem sameKey (L : Levels) (hz : Cyclic L) (p q : Point)
    (hp : p ∈ block L) (hq : q ∈ block L)
    (h0 : L 0 p ≠ L 0 q) (h1 : L 1 p ≠ L 1 q) (h2 : L 2 p ≠ L 2 q) :
    ((L 0 p).val + 2 * (L 1 p).val) % 3 = ((L 0 q).val + 2 * (L 1 q).val) % 3 := by
  obtain ⟨hp0, hp1, _⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨hq0, hq1, _⟩ := (Finset.mem_filter.mp hq).2
  apply cyclicKey _ _ _ _ hp0 hp1 hq0 hq1 (fun h => h0 (Fin.ext h)) (fun h => h1 (Fin.ext h))
  rw [← hz p hp, ← hz q hq]
  exact fun h => h2 (Fin.ext h)

-- Two disjoint fibres of size at least two cannot occupy the same three-cell transversal.
private theorem confinement (S : Finset Point) (key : Point → Fin 3)
    (capacity : ∀ k, (fibre S key k).card ≤ 3)
    (index other : Index) (pair : Function.Injective (fun p => (index p, other p)))
    (hi : ∀ p ∈ S, ∀ q ∈ S, index p = index q → key p = key q)
    (ho : ∀ p ∈ S, ∀ q ∈ S, other p = other q → key p = key q) :
    (heavy (trace S index)).card ≤ 3 ∧
      ((∃ i, trace S index i = 3) → (heavy (trace S other)).card ≤ 2) := by
  classical
  have hits (f : Index) (i : Label) (h : 2 ≤ trace S f i) :
      (fibre S f i).Nonempty := by
    apply Finset.card_pos.mp
    change 0 < trace S f i
    omega
  have placement (f : Index)
      (hf : ∀ p ∈ S, ∀ q ∈ S, f p = f q → key p = key q) :
      ∃ dest : Label → Fin 3, ∀ i, 2 ≤ trace S f i →
        fibre S f i ⊆ fibre S key (dest i) := by
    let dest (i : Label) : Fin 3 := if h : 2 ≤ trace S f i then key (hits f i h).choose else 0
    refine ⟨dest, ?_⟩
    intro i h p hp
    have hq := Finset.mem_filter.mp (hits f i h).choose_spec
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp'.1, by
      simp only [dest, dite_eq_left h]
      exact hf p hp'.1 _ hq.1 (hp'.2.trans hq.2.symm)⟩
  have distinctDest (f : Index) (dest : Label → Fin 3)
      (hd : ∀ i, 2 ≤ trace S f i → fibre S f i ⊆ fibre S key (dest i)) :
      Set.InjOn dest (↑(heavy (trace S f)) : Set Label) := by
    intro i hi' j hj' eq
    by_contra hne
    have hti : 2 ≤ trace S f i := (Finset.mem_filter.mp hi').2
    have htj : 2 ≤ trace S f j := (Finset.mem_filter.mp hj').2
    have disj : Disjoint (fibre S f i) (fibre S f j) :=
      Finset.disjoint_left.mpr (fun p hp hq =>
        hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2))
    have bound := (Finset.card_le_card
      (Finset.union_subset (hd i hti) (eq.symm ▸ hd j htj))).trans (capacity (dest i))
    rw [Finset.card_union_of_disjoint disj] at bound
    change trace S f i + trace S f j ≤ 3 at bound
    omega
  obtain ⟨di, hdi⟩ := placement index hi
  obtain ⟨dj, hdj⟩ := placement other ho
  refine ⟨?_, ?_⟩
  · simpa using Finset.card_le_card_of_injOn di
      (fun _ _ => Finset.mem_univ _) (distinctDest index di hdi)
  · rintro ⟨i, hsize⟩
    have full : fibre S index i = fibre S key (di i) :=
      Finset.eq_of_subset_of_card_le (hdi i (by omega)) (by
        change (fibre S key (di i)).card ≤ trace S index i
        rw [hsize]
        exact capacity (di i))
    have exclude (j : Label) (hj : j ∈ heavy (trace S other)) : dj j ≠ di i := by
      intro eq
      have htj : 2 ≤ trace S other j := (Finset.mem_filter.mp hj).2
      have sub : fibre S other j ⊆ fibre S index i := by
        rw [full, ← eq]
        exact hdj j htj
      have bound : (fibre S other j).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro p hp q hq
        exact pair (Prod.ext
          ((Finset.mem_filter.mp (sub hp)).2.trans (Finset.mem_filter.mp (sub hq)).2.symm)
          ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))
      change trace S other j ≤ 1 at bound
      omega
    have cardErase : ((Finset.univ : Finset (Fin 3)).erase (di i)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      decide
    rw [← cardErase]
    exact Finset.card_le_card_of_injOn dj
      (fun j hj => Finset.mem_erase.mpr ⟨exclude j hj, Finset.mem_univ _⟩)
      (distinctDest other dj hdj)

private theorem cyclicConfinement (L : Levels) (hA : Array L) (hz : Cyclic L)
    (index other : Index) (hi : Indexed L index) (ho : Indexed L other)
    (pair : Function.Injective (fun p => (index p, other p))) :
    (heavy (trace (block L) index)).card ≤ 3 ∧
      ((∃ i, trace (block L) index i = 3) → (heavy (trace (block L) other)).card ≤ 2) := by
  let key (p : Point) : Fin 3 :=
    ⟨((L 0 p).val + 2 * (L 1 p).val) % 3, Nat.mod_lt _ (by decide)⟩
  have line (f : Index) (hf : Indexed L f) :
      ∀ p ∈ block L, ∀ q ∈ block L, f p = f q → key p = key q := by
    intro p hp q hq he
    by_cases eq : p = q
    · exact congrArg key eq
    · have diff (a : Axis) : L a p ≠ L a q := fun h => eq ((hf a).1 (Prod.ext he h))
      exact Fin.ext (sameKey L hz p q hp hq (diff 0) (diff 1) (diff 2))
  refine confinement (block L) key ?_ index other pair (line index hi) (line other ho)
  intro k
  have bound : (fibre (block L) key k).card ≤ (Finset.Iio (3 : Label)).card := by
    refine Finset.card_le_card_of_injOn (L 0) ?_ ?_
    · intro p hp
      exact (Finset.mem_Iio).mpr ((Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1)
    · intro p hp q hq h0
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hkey := congrArg Fin.val (hp'.2.trans hq'.2.symm)
      change ((L 0 p).val + 2 * (L 1 p).val) % 3 =
        ((L 0 q).val + 2 * (L 1 q).val) % 3 at hkey
      have hb := (Finset.mem_filter.mp hp'.1).2.2.1
      have hd := (Finset.mem_filter.mp hq'.1).2.2.1
      rw [← h0] at hkey
      have check : ∀ a b d : Fin 3,
          (a.val + 2 * b.val) % 3 = (a.val + 2 * d.val) % 3 → b.val = d.val := by decide
      have ha := (Finset.mem_filter.mp hp'.1).2.1
      have h1 : L 1 p = L 1 q := Fin.ext
        (check ⟨(L 0 p).val, ha⟩ ⟨(L 1 p).val, hb⟩ ⟨(L 1 q).val, hd⟩ hkey)
      exact (hA.2.2 0 1 (by decide)).1 (Prod.ext h0 h1)
  simpa using bound

-- The union of block cells and far cells has degree three times the trace plus one.
private theorem fibreCounts (L : Levels) (hBlock : Closed L)
    (index : Index) (hIndex : Indexed L index) (i : Label) :
    trace (block L) index i ≤ 3 ∧
      trace (far L) index i = 2 * trace (block L) index i + 1 := by
  classical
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
  have pointCount (p : Fin 10 × Fin 10) :
      (if FarPoint L p then 1 else 0) +
        (if (L 0 p).val < 3 then 1 else 0) +
        (if (L 1 p).val < 3 then 1 else 0) +
        (if (L 2 p).val < 3 then 1 else 0) =
        1 + 2 * (if BlockPoint L p then 1 else 0 : ℕ) := by
    have saturated := hBlock p
    simp only [FarPoint, BlockPoint, ← Nat.not_lt]
    by_cases h0 : (L 0 p).val < 3 <;>
      by_cases h1 : (L 1 p).val < 3 <;>
      by_cases h2 : (L 2 p).val < 3 <;>
      simp [h0, h1, h2] at saturated ⊢
  have summed :=
    Finset.sum_congr (s₁ := S) rfl (fun p _ => pointCount p)
  have count :
      (S.filter (FarPoint L)).card + (S.filter (fun p => (L 0 p).val < 3)).card +
        (S.filter (fun p => (L 1 p).val < 3)).card +
        (S.filter (fun p => (L 2 p).val < 3)).card =
      S.card + 2 * (S.filter (BlockPoint L)).card := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using summed
  have upper : (S.filter (BlockPoint L)).card ≤ 3 := by
    calc
      (S.filter (BlockPoint L)).card ≤ (S.filter (fun p => (L 0 p).val < 3)).card :=
        Finset.card_le_card (fun p hp =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
      _ = 3 := markedSize 0
  rw [size, markedSize 0, markedSize 1, markedSize 2] at count
  change ((Finset.univ.filter (BlockPoint L)).filter (fun p => index p = i)).card ≤ 3 ∧
    ((Finset.univ.filter (FarPoint L)).filter (fun p => index p = i)).card =
      2 * ((Finset.univ.filter (BlockPoint L)).filter (fun p => index p = i)).card + 1
  rw [Finset.filter_comm Finset.univ (p := (BlockPoint L)) (q := fun p => index p = i),
    Finset.filter_comm Finset.univ (p := (FarPoint L)) (q := fun p => index p = i)]
  change (S.filter (FarPoint L)).card + 3 + 3 + 3 =
    10 + 2 * (S.filter (BlockPoint L)).card at count
  change (S.filter (BlockPoint L)).card ≤ 3 ∧
    (S.filter (FarPoint L)).card = 2 * (S.filter (BlockPoint L)).card + 1
  exact ⟨upper, by omega⟩

private theorem unionDegree (L : Levels) (hC : Closed L) (index : Index)
    (hi : Indexed L index) (i : Label) :
    trace (block L ∪ far L) index i = 3 * trace (block L) index i + 1 := by
  have disj : Disjoint (fibre (block L) index i) (fibre (far L) index i) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact (Nat.not_lt.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  change ((block L ∪ far L).filter (fun p => index p = i)).card = _
  rw [Finset.filter_union, Finset.card_union_of_disjoint disj]
  have h := (fibreCounts L hC index hi i).2
  change trace (block L) index i + trace (far L) index i = _
  omega

-- Two selected fibres meet each opposite fibre at most twice, and a zero-trace
-- opposite fibre has only one cell in the union of the block and the far cells.
private theorem twoFibreBound (L : Levels) (hC : Closed L)
    (index other : Index) (hi : Indexed L index) (ho : Indexed L other)
    (hp : Function.Injective (fun p => (index p, other p)))
    (i j : Label) (hne : i ≠ j) :
    3 * (trace (block L) index i + trace (block L) index j) +
      count (trace (block L) other) 0 ≤ 18 := by
  let E := block L ∪ far L
  let U := fibre E index i ∪ fibre E index j
  let t := trace (block L) other
  have disj : Disjoint (fibre E index i) (fibre E index j) :=
    Finset.disjoint_left.mpr (fun p h₁ h₂ =>
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))
  have ucard : U.card = 3 * trace (block L) index i + 1 +
      (3 * trace (block L) index j + 1) := by
    change (fibre E index i ∪ fibre E index j).card = _
    rw [Finset.card_union_of_disjoint disj]
    change trace (block L ∪ far L) index i + trace (block L ∪ far L) index j = _
    rw [unionDegree L hC index hi i,
      unionDegree L hC index hi j]
  have pointwise (k : Label) :
      (fibre U other k).card + (if t k = 0 then 1 else 0) ≤ 2 := by
    by_cases hk : t k = 0
    · have hb : (fibre U other k).card ≤ (fibre E other k).card := by
        apply Finset.card_le_card
        intro p hm
        obtain ⟨hu, he⟩ := Finset.mem_filter.mp hm
        rcases Finset.mem_union.mp hu with h | h
        all_goals exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, he⟩
      have hd := unionDegree L hC other ho k
      change (fibre E other k).card = 3 * t k + 1 at hd
      rw [ite_eq_left hk]
      omega
    · rw [ite_eq_right hk, Nat.add_zero]
      have hb : (fibre U other k).card ≤ ({i, j} : Finset Label).card := by
        refine Finset.card_le_card_of_injOn index ?_ ?_
        · intro p hm
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hm).1 with h | h
          · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_filter.mp h).2)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2))
        · intro p h₁ q h₂ he
          exact hp (Prod.ext he ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
      simpa [hne] using hb
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun k _ => pointwise k)
  have sumFibre (S : Finset Point) (f : Index) :
      (∑ k : Label, (fibre S f k).card) = S.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  simp only [Finset.sum_add_distrib, sumFibre, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at summed
  change U.card + count t 0 ≤ 20 at summed
  rw [ucard] at summed
  change 3 * (trace (block L) index i + trace (block L) index j) + count t 0 ≤ 18
  omega

private theorem histogram (t : Label → ℕ) (ht : ∀ i, t i ≤ 3) (g : ℕ → ℕ) :
    (∑ i : Label, g (t i)) =
      g 0 * count t 0 + g 1 * count t 1 + g 2 * count t 2 + g 3 * count t 3 := by
  have pointwise (i : Label) : g (t i) =
      (if t i = 0 then g 0 else 0) + (if t i = 1 then g 1 else 0) +
      (if t i = 2 then g 2 else 0) + (if t i = 3 then g 3 else 0) := by
    have := ht i
    have h : t i = 0 ∨ t i = 1 ∨ t i = 2 ∨ t i = 3 := by omega
    rcases h with h | h | h | h <;> simp [h]
  simpa only [Finset.sum_add_distrib, count, Finset.card_filter, Finset.mul_sum,
    mul_ite, mul_one, mul_zero] using Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => pointwise i)

private theorem profileCounts (S : Finset Point) (hS : S.card = 9) (f : Index)
    (ht : ∀ i, trace S f i ≤ 3) :
    let t := trace S f
    count t 0 + count t 1 + count t 2 + count t 3 = 10 ∧
      count t 1 + 2 * count t 2 + 3 * count t 3 = 9 ∧
      (heavy t).card = count t 2 + count t 3 := by
  have total := histogram (trace S f) ht (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
    Nat.mul_one, Nat.one_mul] at total
  have weight := histogram (trace S f) ht id
  simp only [id, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at weight
  have sumTrace : (∑ i : Label, trace S f i) = S.card := by
    simp [trace, fibre, Finset.sum_card_fiberwise_eq_card_filter]
  have many := histogram (trace S f) ht (fun n => if 2 ≤ n then 1 else 0)
  simp only [Finset.sum_boole] at many
  exact ⟨total.symm, weight.symm.trans (sumTrace.trans hS), by simpa using many⟩

private theorem countPositive (t : Label → ℕ) (n : ℕ) (h : 0 < count t n) :
    ∃ i, t i = n := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private theorem profileRestrictions (L : Levels) (hc : Closed L)
    (index other : Index) (hi : Indexed L index) (ho : Indexed L other)
    (hp : Function.Injective (fun p => (index p, other p)))
    (hz : 0 < count (trace (block L) other) 0) :
    let t := trace (block L) index
    count t 3 ≤ 1 ∧
      (0 < count t 2 → 0 < count t 3 → count (trace (block L) other) 0 ≤ 3) := by
  let t := trace (block L) index
  refine ⟨?_, ?_⟩
  · by_contra h
    have hn : ¬ ((Finset.univ : Finset Label).filter (fun i => t i = 3)).card ≤ 1 := h
    rw [Finset.card_le_one] at hn
    push Not at hn
    obtain ⟨i, hi', j, hj', hne⟩ := hn
    have hb := twoFibreBound L hc index other hi ho hp i j hne
    have hti : trace (block L) index i = 3 := (Finset.mem_filter.mp hi').2
    have htj : trace (block L) index j = 3 := (Finset.mem_filter.mp hj').2
    omega
  · intro h₂ h₃
    obtain ⟨i, hti⟩ := countPositive t 2 h₂
    obtain ⟨j, htj⟩ := countPositive t 3 h₃
    have hne : i ≠ j := fun h => by rw [h, htj] at hti; contradiction
    have hb := twoFibreBound L hc index other hi ho hp i j hne
    change 3 * (t i + t j) + count (trace (block L) other) 0 ≤ 18 at hb
    omega

private abbrev Profile := ℕ × ℕ × ℕ × ℕ
private abbrev q4 : Profile := (5, 2, 2, 1)
private abbrev q5 : Profile := (4, 4, 1, 1)
private abbrev q6 : Profile := (3, 6, 0, 1)
private abbrev q8 : Profile := (4, 3, 3, 0)
private abbrev q9 : Profile := (3, 5, 2, 0)
private abbrev q10 : Profile := (2, 7, 1, 0)
private abbrev q11 : Profile := (1, 9, 0, 0)

private def survivors : Finset (Profile × Profile) :=
  {(q4,q9), (q9,q4), (q4,q10), (q10,q4), (q4,q11), (q11,q4),
   (q5,q6), (q6,q5), (q5,q9), (q9,q5), (q5,q10), (q10,q5),
   (q5,q11), (q11,q5), (q6,q6), (q6,q9), (q9,q6), (q6,q10),
   (q10,q6), (q6,q11), (q11,q6), (q8,q8), (q8,q9), (q9,q8),
   (q8,q10), (q10,q8), (q8,q11), (q11,q8), (q9,q9), (q9,q10),
   (q10,q9), (q9,q11), (q11,q9), (q10,q10), (q10,q11), (q11,q10),
   (q11,q11)}

private def candidates (i : Fin 7) : Profile := [q4, q5, q6, q8, q9, q10, q11].get i

private theorem profileCandidate (n₀ n₁ n₂ n₃ : ℕ)
    (total : n₀ + n₁ + n₂ + n₃ = 10) (weight : n₁ + 2 * n₂ + 3 * n₃ = 9)
    (many : n₂ + n₃ ≤ 3) (full : n₃ ≤ 1) :
    ∃ i : Fin 7, (n₀, n₁, n₂, n₃) = candidates i := by
  have h : (n₂ = 2 ∧ n₃ = 1) ∨ (n₂ = 1 ∧ n₃ = 1) ∨ (n₂ = 0 ∧ n₃ = 1) ∨
      (n₂ = 3 ∧ n₃ = 0) ∨ (n₂ = 2 ∧ n₃ = 0) ∨ (n₂ = 1 ∧ n₃ = 0) ∨
      (n₂ = 0 ∧ n₃ = 0) := by omega
  rcases h with h | h | h | h | h | h | h
  · exact ⟨0, by change (n₀,n₁,n₂,n₃) = (5,2,2,1); congr 4 <;> omega⟩
  · exact ⟨1, by change (n₀,n₁,n₂,n₃) = (4,4,1,1); congr 4 <;> omega⟩
  · exact ⟨2, by change (n₀,n₁,n₂,n₃) = (3,6,0,1); congr 4 <;> omega⟩
  · exact ⟨3, by change (n₀,n₁,n₂,n₃) = (4,3,3,0); congr 4 <;> omega⟩
  · exact ⟨4, by change (n₀,n₁,n₂,n₃) = (3,5,2,0); congr 4 <;> omega⟩
  · exact ⟨5, by change (n₀,n₁,n₂,n₃) = (2,7,1,0); congr 4 <;> omega⟩
  · exact ⟨6, by change (n₀,n₁,n₂,n₃) = (1,9,0,0); congr 4 <;> omega⟩

private def compatible (p q : Profile) : Prop :=
  (0 < p.2.2.2 → q.2.2.1 + q.2.2.2 ≤ 2) ∧
  (0 < q.2.2.2 → p.2.2.1 + p.2.2.2 ≤ 2) ∧
  (0 < p.2.2.1 → 0 < p.2.2.2 → q.1 ≤ 3) ∧
  (0 < q.2.2.1 → 0 < q.2.2.2 → p.1 ≤ 3)

private theorem checkProfiles : ∀ i j : Fin 7,
    compatible (candidates i) (candidates j) → (candidates i, candidates j) ∈ survivors := by
  intro i j
  unfold compatible
  fin_cases i <;> fin_cases j <;> decide

private theorem survivingProfiles (L : Levels) (hA : Array L) (hc : Closed L)
    (hcard : (block L).card = 9)
    (hB : (heavy (trace (block L) Prod.fst)).card ≤ 3)
    (hC : (heavy (trace (block L) Prod.snd)).card ≤ 3)
    (hBC : (∃ i, trace (block L) Prod.fst i = 3) →
      (heavy (trace (block L) Prod.snd)).card ≤ 2)
    (hCB : (∃ i, trace (block L) Prod.snd i = 3) →
      (heavy (trace (block L) Prod.fst)).card ≤ 2) :
    (profile (trace (block L) Prod.fst), profile (trace (block L) Prod.snd)) ∈ survivors := by
  let b := trace (block L) Prod.fst
  let c := trace (block L) Prod.snd
  have bijB : Function.Injective (fun p : Point => (p.1, p.2)) := fun _ _ h => h
  have bijC : Function.Injective (fun p : Point => (p.2, p.1)) :=
    (Equiv.prodComm Label Label).injective
  obtain ⟨bTotal, bWeight, bMany⟩ := profileCounts (block L) hcard Prod.fst
    (fun i => (fibreCounts L hc Prod.fst hA.1 i).1)
  obtain ⟨cTotal, cWeight, cMany⟩ := profileCounts (block L) hcard Prod.snd
    (fun i => (fibreCounts L hc Prod.snd hA.2.1 i).1)
  obtain ⟨bFull, bMix⟩ := profileRestrictions L hc Prod.fst Prod.snd hA.1 hA.2.1 bijB
    (by omega)
  obtain ⟨cFull, cMix⟩ := profileRestrictions L hc Prod.snd Prod.fst hA.2.1 hA.1 bijC
    (by omega)
  have hComp : compatible (profile b) (profile c) := by
    refine ⟨?_, ?_, bMix, cMix⟩
    · intro h
      rw [← cMany]
      exact hBC (countPositive b 3 h)
    · intro h
      rw [← bMany]
      exact hCB (countPositive c 3 h)
  obtain ⟨i, hi⟩ : ∃ i, profile b = candidates i :=
    profileCandidate _ _ _ _ bTotal bWeight (bMany ▸ hB) bFull
  obtain ⟨j, hj⟩ : ∃ j, profile c = candidates j :=
    profileCandidate _ _ _ _ cTotal cWeight (cMany ▸ hC) cFull
  change (profile b, profile c) ∈ survivors
  rw [hi, hj] at hComp ⊢
  exact checkProfiles i j hComp

end MolsTenConfinement

open MolsTenConfinement in
theorem Conjectures.MolsTen.S3Z3TransversalConfinement : (by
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
  let ext3 : Equiv.Perm (Fin 3) → Label → Label := fun π v =>
    if h : v.val < 3 then ⟨(π ⟨v.val, h⟩).val, Nat.lt_trans (π ⟨v.val, h⟩).isLt (by decide)⟩ else v
  let relabel3 : Levels → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Levels :=
    fun L πR πD πA a p => if a = 0 then ext3 πR (L 0 p) else if a = 1 then ext3 πD (L 1 p) else ext3 πA (L 2 p)
  let IsZ3Block : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk3 L → (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 3
  let q4 : ℕ × ℕ × ℕ × ℕ := (5, 2, 2, 1)
  let q5 : ℕ × ℕ × ℕ × ℕ := (4, 4, 1, 1)
  let q6 : ℕ × ℕ × ℕ × ℕ := (3, 6, 0, 1)
  let q8 : ℕ × ℕ × ℕ × ℕ := (4, 3, 3, 0)
  let q9 : ℕ × ℕ × ℕ × ℕ := (3, 5, 2, 0)
  let q10 : ℕ × ℕ × ℕ × ℕ := (2, 7, 1, 0)
  let q11 : ℕ × ℕ × ℕ × ℕ := (1, 9, 0, 0)
  let Surv3TwentyOne : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) := ({(q4,q9), (q9,q4), (q4,q10), (q10,q4), (q4,q11), (q11,q4),
      (q5,q6), (q6,q5), (q5,q9), (q9,q5), (q5,q10), (q10,q5),
      (q5,q11), (q11,q5), (q6,q6), (q6,q9), (q9,q6), (q6,q10),
      (q10,q6), (q6,q11), (q11,q6), (q8,q8), (q8,q9), (q9,q8),
      (q8,q10), (q10,q8), (q8,q11), (q11,q8), (q9,q9), (q9,q10),
      (q10,q9), (q9,q11), (q11,q9), (q10,q10), (q10,q11), (q11,q10),
      (q11,q11)} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
  exact ((∀ (L : Levels) (p q : Point), IsZ3Block L → p ∈ Blk3 L → q ∈ Blk3 L →
      L 0 p ≠ L 0 q → L 1 p ≠ L 1 q → L 2 p ≠ L 2 q →
      ((L 0 p).val + 2 * (L 1 p).val) % 3 = ((L 0 q).val + 2 * (L 1 q).val) % 3) ∧
    (∀ L : Levels, IsArray L → HasBlock3 L → (Blk3 L).card = 9 →
      (∃ πR πD πA : Equiv.Perm (Fin 3),
        IsArray (relabel3 L πR πD πA) ∧ HasBlock3 (relabel3 L πR πD πA) ∧
        (Blk3 (relabel3 L πR πD πA)).card = 9 ∧ IsZ3Block (relabel3 L πR πD πA) ∧
        tB3 (relabel3 L πR πD πA) = tB3 L ∧ tC3 (relabel3 L πR πD πA) = tC3 L) ∧
      (Finset.univ.filter (fun b : Label => 2 ≤ tB3 L b)).card ≤ 3 ∧
      (Finset.univ.filter (fun c : Label => 2 ≤ tC3 L c)).card ≤ 3 ∧
      ((∃ b : Label, tB3 L b = 3) → (Finset.univ.filter (fun c : Label => 2 ≤ tC3 L c)).card ≤ 2) ∧
      ((∃ c : Label, tC3 L c = 3) → (Finset.univ.filter (fun b : Label => 2 ≤ tB3 L b)).card ≤ 2) ∧
      (Prof3 (tB3 L), Prof3 (tC3 L)) ∈ Surv3TwentyOne))) := by
  classical
  dsimp only
  refine ⟨fun L p q hz => sameKey L hz p q, ?_⟩
  intro L hA hc hcard
  obtain ⟨πR, πD, πA, hz⟩ := normalize L hA hc
  let M := relabel L πR πD πA
  obtain ⟨hMA, hMC, hblock⟩ := invariance L hA hc πR πD πA
  change MolsTenConfinement.Array M at hMA
  change Closed M at hMC
  change block M = block L at hblock
  change Cyclic M at hz
  obtain ⟨hB, hBC⟩ := cyclicConfinement M hMA hz Prod.fst Prod.snd hMA.1 hMA.2.1
    (fun _ _ h => h)
  obtain ⟨hC, hCB⟩ := cyclicConfinement M hMA hz Prod.snd Prod.fst hMA.2.1 hMA.1
    (Equiv.prodComm Label Label).injective
  rw [hblock] at hB hBC hC hCB
  have hMcard : (block M).card = 9 := by rwa [hblock]
  refine ⟨⟨πR, πD, πA, hMA, hMC, hMcard, hz, ?_, ?_⟩,
    hB, hC, hBC, hCB, survivingProfiles L hA hc hcard hB hC hBC hCB⟩
  · change trace (block M) Prod.fst = trace (block L) Prod.fst
    rw [hblock]
  · change trace (block M) Prod.snd = trace (block L) Prod.snd
    rw [hblock]
