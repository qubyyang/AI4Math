import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

namespace MolsTenS3

private abbrev Label := Fin 10
private abbrev Grid : Type := Label × Label
private abbrev Net : Type := Fin 5 → Grid → Label
private abbrev Joint : (Grid → Label) → (Grid → Label) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
private abbrev Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
private abbrev Sub3 : Net → Prop := fun P =>
    (Finset.univ.filter (fun x : Grid => (P 0 x).val < 3 ∧ (P 1 x).val < 3 ∧ (P 2 x).val < 3)).card = 9
private abbrev Axis : Type := Fin 3
private abbrev Point : Type := Label × Label
private abbrev Levels : Type := Axis → Point → Label
private abbrev IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
private abbrev HasBlock3 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
      (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
      (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3))
private abbrev Blk : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3)
private abbrev tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
private abbrev tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
private abbrev ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 0)).card,
     (Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card)
private abbrev ext3 : Equiv.Perm (Fin 3) → Label → Label := fun π v =>
    if h : v.val < 3 then ⟨(π ⟨v.val, h⟩).val, Nat.lt_trans (π ⟨v.val, h⟩).isLt (by decide)⟩ else v
private abbrev IsZ3Block : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk L → (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 3

private abbrev q4 : ℕ × ℕ × ℕ × ℕ := (5, 2, 2, 1)
private abbrev q5 : ℕ × ℕ × ℕ × ℕ := (4, 4, 1, 1)
private abbrev q6 : ℕ × ℕ × ℕ × ℕ := (3, 6, 0, 1)
private abbrev q8 : ℕ × ℕ × ℕ × ℕ := (4, 3, 3, 0)
private abbrev q9 : ℕ × ℕ × ℕ × ℕ := (3, 5, 2, 0)
private abbrev q10 : ℕ × ℕ × ℕ × ℕ := (2, 7, 1, 0)
private abbrev q11 : ℕ × ℕ × ℕ × ℕ := (1, 9, 0, 0)
private abbrev Surv : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) := ({(q4,q9), (q9,q4), (q4,q10), (q10,q4), (q4,q11), (q11,q4),
      (q5,q6), (q6,q5), (q5,q9), (q9,q5), (q5,q10), (q10,q5),
      (q5,q11), (q11,q5), (q6,q6), (q6,q9), (q9,q6), (q6,q10),
      (q10,q6), (q6,q11), (q11,q6), (q8,q8), (q8,q9), (q9,q8),
      (q8,q10), (q10,q8), (q8,q11), (q11,q8), (q9,q9), (q9,q10),
      (q10,q9), (q9,q11), (q11,q9), (q10,q10), (q10,q11), (q11,q10),
      (q11,q11)} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))

private abbrev Far : Levels → Finset Point := fun L =>
  Finset.univ.filter (fun p : Point => 3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val)

private abbrev relabel (L : Levels) (πR πD πA : Equiv.Perm (Fin 3)) : Levels :=
  fun a p => if a = 0 then ext3 πR (L 0 p) else if a = 1 then ext3 πD (L 1 p) else ext3 πA (L 2 p)



-- The last two coordinates index the points. Each marked coordinate pair fills a 3-by-3 grid.
private theorem bcReindexingBridge :
    ∀ P : Net, Five P → Sub3 P → ∃ L : Levels,
      (∀ (x : Grid) (a : Axis), L a (P 3 x, P 4 x) = P a.castSucc.castSucc x) ∧
      IsArray L ∧ HasBlock3 L ∧ (Blk L).card = 9 := by
  classical
  intro P hP hB
  let E : (Fin 10 × Fin 10) ≃ (Fin 10 × Fin 10) :=
    Equiv.ofBijective (fun x => (P 3 x, P 4 x)) (hP 3 4 (by decide))
  have hE (x : Fin 10 × Fin 10) : E x = (P 3 x, P 4 x) := rfl
  have hE₁ (p : Fin 10 × Fin 10) : P 3 (E.symm p) = p.1 :=
    congrArg Prod.fst (E.apply_symm_apply p)
  have hE₂ (p : Fin 10 × Fin 10) : P 4 (E.symm p) = p.2 :=
    congrArg Prod.snd (E.apply_symm_apply p)
  let idx (a : Fin 3) : Fin 5 := a.castSucc.castSucc
  have hidx : Function.Injective idx :=
    (Fin.castSucc_injective 4).comp (Fin.castSucc_injective 3)
  have hidx₃ (a : Fin 3) : (3 : Fin 5) ≠ idx a := by
    intro h
    have hv : 3 = a.val := congrArg Fin.val h
    exact (Nat.ne_of_lt a.isLt) hv.symm
  have hidx₄ (a : Fin 3) : (4 : Fin 5) ≠ idx a := by
    intro h
    have hv : 4 = a.val := congrArg Fin.val h
    exact (Nat.ne_of_lt (Nat.lt_trans a.isLt (by decide : 3 < 4))) hv.symm
  let L (a : Fin 3) (p : Fin 10 × Fin 10) := P (idx a) (E.symm p)
  let B : Finset (Fin 10 × Fin 10) := Finset.univ.filter fun x =>
    (P 0 x).val < 3 ∧ (P 1 x).val < 3 ∧ (P 2 x).val < 3
  have hcard : B.card = 9 := hB
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x a
    change P (idx a) (E.symm (P 3 x, P 4 x)) = P (idx a) x
    rw [← hE, E.symm_apply_apply]
  · refine ⟨?_, ?_, ?_⟩
    · intro a
      change Function.Bijective (fun p => (p.1, P (idx a) (E.symm p)))
      have h : Function.Bijective (fun x => (P 3 x, P (idx a) x)) :=
        hP 3 (idx a) (hidx₃ a)
      have hcomp : Function.Bijective (fun p => (P 3 (E.symm p), P (idx a) (E.symm p))) :=
        h.comp E.symm.bijective
      simpa only [hE₁] using hcomp
    · intro a
      change Function.Bijective (fun p => (p.2, P (idx a) (E.symm p)))
      have h : Function.Bijective (fun x => (P 4 x, P (idx a) x)) :=
        hP 4 (idx a) (hidx₄ a)
      have hcomp : Function.Bijective (fun p => (P 4 (E.symm p), P (idx a) (E.symm p))) :=
        h.comp E.symm.bijective
      simpa only [hE₂] using hcomp
    · intro a e hae
      have h : Function.Bijective (fun x => (P (idx a) x, P (idx e) x)) :=
        hP (idx a) (idx e) (fun h => hae (hidx h))
      exact h.comp E.symm.bijective
  · have filled (i j : Fin 5) (hij : i ≠ j)
        (hi : ∀ x ∈ B, (P i x).val < 3) (hj : ∀ x ∈ B, (P j x).val < 3)
        (x : Fin 10 × Fin 10) (hxᵢ : (P i x).val < 3) (hxⱼ : (P j x).val < 3) :
        x ∈ B := by
      let f : (Fin 10 × Fin 10) ↪ (Fin 10 × Fin 10) :=
        ⟨fun y => (P i y, P j y), (hP i j hij).injective⟩
      let S := Finset.Iio (3 : Fin 10)
      have hS : S.card = 3 := Fin.card_Iio _
      have hsub : B.map f ⊆ S ×ˢ S := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Iio.mpr (hi y hy), Finset.mem_Iio.mpr (hj y hy)⟩
      have heq : B.map f = S ×ˢ S :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_product, hS, Finset.card_map, hcard])
      apply (Finset.mem_map' f).mp
      rw [heq]
      exact Finset.mem_product.mpr ⟨Finset.mem_Iio.mpr hxᵢ, Finset.mem_Iio.mpr hxⱼ⟩
    have marked {x : Fin 10 × Fin 10} (hx : x ∈ B) :
        (P 0 x).val < 3 ∧ (P 1 x).val < 3 ∧ (P 2 x).val < 3 :=
      (Finset.mem_filter.mp hx).2
    have h₀ x (hx : x ∈ B) := (marked hx).1
    have h₁ x (hx : x ∈ B) := (marked hx).2.1
    have h₂ x (hx : x ∈ B) := (marked hx).2.2
    intro p
    refine ⟨?_, ?_, ?_⟩
    · exact fun ⟨h₀p, h₁p⟩ =>
        (marked (filled 0 1 (by decide) h₀ h₁ (E.symm p) h₀p h₁p)).2.2
    · exact fun ⟨h₀p, h₂p⟩ =>
        (marked (filled 0 2 (by decide) h₀ h₂ (E.symm p) h₀p h₂p)).2.1
    · exact fun ⟨h₁p, h₂p⟩ =>
        (marked (filled 1 2 (by decide) h₁ h₂ (E.symm p) h₁p h₂p)).1
  · have hmap : (Finset.univ.filter fun p =>
        (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3) =
        B.map E.toEmbedding := by
      ext p
      simp only [Finset.mem_map_equiv, B, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    change (Finset.univ.filter _).card = 9
    rw [hmap, Finset.card_map, hcard]



private theorem ext3_lt (π : Equiv.Perm (Fin 3)) (v : Label) :
    (ext3 π v).val < 3 ↔ v.val < 3 := by
  by_cases hv : v.val < 3
  · simp only [ext3, dite_eq_left hv]
    exact iff_of_true (π ⟨v.val, hv⟩).isLt hv
  · simp only [ext3, dite_eq_right hv]

private theorem relabel_invariance (L : Levels) (πR πD πA : Equiv.Perm (Fin 3))
    (hArray : IsArray L) (hBlock : HasBlock3 L) (hCard : (Blk L).card = 9) :
    IsArray (relabel L πR πD πA) ∧ HasBlock3 (relabel L πR πD πA) ∧
    Blk (relabel L πR πD πA) = Blk L ∧ (Blk (relabel L πR πD πA)).card = 9 := by
  classical
  have ext3_inv (π : Equiv.Perm (Fin 3)) (v : Label) :
      ext3 π.symm (ext3 π v) = v := by
    by_cases hv : v.val < 3
    · have hπ := (π ⟨v.val, hv⟩).isLt
      apply Fin.ext
      simp only [ext3, dite_eq_left hv, dite_eq_left hπ, Fin.eta, Equiv.symm_apply_apply]
    · simp only [ext3, dite_eq_right hv]
  let extend (π : Equiv.Perm (Fin 3)) : Equiv.Perm Label :=
    ⟨ext3 π, ext3 π.symm, ext3_inv π, ext3_inv π.symm⟩
  let σ (a : Axis) : Equiv.Perm Label :=
    if a = 0 then extend πR else if a = 1 then extend πD else extend πA
  have hRel (a : Axis) (p : Point) :
      relabel L πR πD πA a p = σ a (L a p) := by
    fin_cases a <;> rfl
  have hMarked (a : Axis) (p : Point) :
      (relabel L πR πD πA a p).val < 3 ↔ (L a p).val < 3 := by
    fin_cases a <;> exact ext3_lt _ _
  have hArray' : IsArray (relabel L πR πD πA) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      simp only [hRel]
      exact ((Equiv.refl Label).prodCongr (σ a)).bijective.comp (hArray.1 a)
    · intro a
      simp only [hRel]
      exact ((Equiv.refl Label).prodCongr (σ a)).bijective.comp (hArray.2.1 a)
    · intro a e hae
      simp only [hRel]
      exact ((σ a).prodCongr (σ e)).bijective.comp (hArray.2.2 a e hae)
  have hBlock' : HasBlock3 (relabel L πR πD πA) := by
    simpa only [HasBlock3, hMarked] using hBlock
  have hBlk : Blk (relabel L πR πD πA) = Blk L := by
    ext p
    simp only [Blk, Finset.mem_filter, hMarked]
  exact ⟨hArray', hBlock', hBlk, hBlk ▸ hCard⟩



-- On an outer fibre, a point has zero, one, or three marked levels. Sum their contributions.
private theorem indexedFarTraceLaw (L : Levels) (hArray : IsArray L)
    (hBlock : HasBlock3 L) :
    (∀ b : Label, tB L b ≤ 3 ∧
      ((Far L).filter (fun p => p.1 = b)).card = 2 * tB L b + 1) ∧
    (∀ c : Label, tC L c ≤ 3 ∧
      ((Far L).filter (fun p => p.2 = c)).card = 2 * tC L c + 1) := by
  classical
  let BlockPoint (p : Fin 10 × Fin 10) :=
    (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3
  let FarPoint (p : Fin 10 × Fin 10) :=
    3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val
  have fibre (index : Fin 10 × Fin 10 → Fin 10)
      (hIndex : ∀ a : Fin 3, Function.Bijective (fun p => (index p, L a p)))
      (i : Fin 10) :
      ((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card ≤ 3 ∧
      ((Finset.univ.filter FarPoint).filter (fun p => index p = i)).card =
        2 * ((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card + 1 := by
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
        (if FarPoint p then 1 else 0) +
          (if (L 0 p).val < 3 then 1 else 0) +
          (if (L 1 p).val < 3 then 1 else 0) +
          (if (L 2 p).val < 3 then 1 else 0) =
          1 + 2 * (if BlockPoint p then 1 else 0 : ℕ) := by
      have saturated := hBlock p
      simp only [FarPoint, BlockPoint, ← Nat.not_lt]
      by_cases h0 : (L 0 p).val < 3 <;>
        by_cases h1 : (L 1 p).val < 3 <;>
        by_cases h2 : (L 2 p).val < 3 <;>
        simp [h0, h1, h2] at saturated ⊢
    have summed :=
      Finset.sum_congr (s₁ := S) rfl (fun p _ => pointCount p)
    have count :
        (S.filter FarPoint).card + (S.filter (fun p => (L 0 p).val < 3)).card +
          (S.filter (fun p => (L 1 p).val < 3)).card +
          (S.filter (fun p => (L 2 p).val < 3)).card =
        S.card + 2 * (S.filter BlockPoint).card := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using summed
    have upper : (S.filter BlockPoint).card ≤ 3 := by
      calc
        (S.filter BlockPoint).card ≤ (S.filter (fun p => (L 0 p).val < 3)).card :=
          Finset.card_le_card (fun p hp =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
        _ = 3 := markedSize 0
    rw [size, markedSize 0, markedSize 1, markedSize 2] at count
    rw [Finset.filter_comm Finset.univ (p := BlockPoint) (q := fun p => index p = i),
      Finset.filter_comm Finset.univ (p := FarPoint) (q := fun p => index p = i)]
    change (S.filter BlockPoint).card ≤ 3 ∧
      (S.filter FarPoint).card = 2 * (S.filter BlockPoint).card + 1
    omega
  exact ⟨fibre Prod.fst hArray.1, fibre Prod.snd hArray.2.1⟩


private def cyclicTable (r d : Fin 3) : Fin 3 :=
  ⟨(r.val + d.val) % 3, Nat.mod_lt _ (by decide)⟩

-- A reduced Latin square of order three has a uniquely determined interior.
private theorem reducedLatin (g : Fin 3 → Fin 3 → Fin 3)
    (hr : ∀ r, Function.Injective (g r))
    (hc : ∀ d, Function.Injective (fun r => g r d))
    (h0 : ∀ d, g 0 d = d) (h1 : ∀ r, g r 0 = r) :
    ∀ r d, g r d = cyclicTable r d := by
  have different {a b : Fin 3} (h : a ≠ b) {f : Fin 3 → Fin 3}
      (inj : Function.Injective f) : f a ≠ f b := fun he => h (inj he)
  have h11ne : g 1 1 ≠ 1 := by
    simpa only [h1] using different (by decide : (1 : Fin 3) ≠ 0) (hr 1)
  have h12ne : g 1 2 ≠ 1 := by
    simpa only [h1] using different (by decide : (2 : Fin 3) ≠ 0) (hr 1)
  have h12ne' : g 1 2 ≠ 2 := by
    simpa only [h0] using different (by decide : (1 : Fin 3) ≠ 0) (hc 2)
  have force (a b c d : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d)
      (hcd : c ≠ d) (hbc : b ≠ c) : a = d := by
    revert a b c d
    decide
  have h12 : g 1 2 = 0 := force _ _ _ _ h12ne h12ne' (by decide) (by decide) (by decide)
  have h11ne' : g 1 1 ≠ 0 := by
    simpa only [h12] using different (by decide : (1 : Fin 3) ≠ 2) (hr 1)
  have h11 : g 1 1 = 2 := force _ _ _ _ h11ne h11ne' (by decide) (by decide) (by decide)
  have h21ne : g 2 1 ≠ 1 := by
    simpa only [h0] using different (by decide : (2 : Fin 3) ≠ 0) (hc 1)
  have h21ne' : g 2 1 ≠ 2 := by
    simpa only [h1] using different (by decide : (1 : Fin 3) ≠ 0) (hr 2)
  have h21 : g 2 1 = 0 := force _ _ _ _ h21ne h21ne' (by decide) (by decide) (by decide)
  have h22ne : g 2 2 ≠ 2 := by
    simpa only [h0] using different (by decide : (2 : Fin 3) ≠ 0) (hc 2)
  have h22ne' : g 2 2 ≠ 0 := by
    simpa only [h21] using different (by decide : (2 : Fin 3) ≠ 1) (hr 2)
  have h22 : g 2 2 = 1 := force _ _ _ _ h22ne h22ne' (by decide) (by decide) (by decide)
  intro r d
  fin_cases r <;> fin_cases d <;>
    first | exact h0 _ | exact h1 _ | exact h11 | exact h12 | exact h21 | exact h22

private theorem order3Latin (f : Fin 3 → Fin 3 → Fin 3)
    (h : (∀ r, Function.Bijective (f r)) ∧
      (∀ d, Function.Bijective (fun r => f r d))) :
    ∃ α β γ : Equiv.Perm (Fin 3), ∀ r d, γ (f (α r) (β d)) = cyclicTable r d := by
  let β := Equiv.refl (Fin 3)
  let γ := (β.trans (Equiv.ofBijective (f 0) (h.1 0))).symm
  have γrow (d : Fin 3) : γ (f 0 (β d)) = d := γ.apply_symm_apply d
  let col := Equiv.ofBijective (fun r => f r (β 0)) (h.2 (β 0))
  let α := γ.symm.trans col.symm
  have γcol (r : Fin 3) : γ (f (α r) (β 0)) = r := by
    change γ (col (col.symm (γ.symm r))) = r
    rw [col.apply_symm_apply, γ.apply_symm_apply]
  have hα : α 0 = 0 := by
    apply col.injective
    apply γ.injective
    exact (γcol 0).trans (γrow 0).symm
  refine ⟨α, β, γ, reducedLatin _ ?_ ?_ ?_ γcol⟩
  · intro r
    exact γ.injective.comp ((h.1 (α r)).1.comp β.injective)
  · intro d
    exact γ.injective.comp ((h.2 (β d)).1.comp α.injective)
  · intro d
    rw [hα, γrow]

private def widen (r : Fin 3) : Label :=
  ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩

private theorem ext3_widen (π : Equiv.Perm (Fin 3)) (r : Fin 3) :
    ext3 π (widen r) = widen (π r) := by
  have h : (widen r).val < 3 := r.isLt
  simp only [ext3, dite_eq_left h]
  rfl

private theorem normalize_block (L : Levels) (hArray : IsArray L) (hBlock : HasBlock3 L) :
    ∃ πR πD πA : Equiv.Perm (Fin 3),
      IsZ3Block (relabel L πR πD πA) := by
  classical
  let coords := Equiv.ofBijective (fun p : Point => (L 0 p, L 1 p))
    (hArray.2.2 0 1 (by decide))
  let point (r d : Fin 3) := coords.symm (widen r, widen d)
  have coord (r d : Fin 3) : (L 0 (point r d), L 1 (point r d)) = (widen r, widen d) :=
    coords.apply_symm_apply _
  have marked (r d : Fin 3) : (L 2 (point r d)).val < 3 := by
    apply (hBlock _).1
    constructor
    · rw [show L 0 (point r d) = widen r from congrArg Prod.fst (coord r d)]
      exact r.isLt
    · rw [show L 1 (point r d) = widen d from congrArg Prod.snd (coord r d)]
      exact d.isLt
  let f (r d : Fin 3) : Fin 3 := ⟨(L 2 (point r d)).val, marked r d⟩
  have fRow (r : Fin 3) : Function.Injective (f r) := by
    intro d e h
    have hp : point r d = point r e := (hArray.2.2 0 2 (by decide)).1
      (Prod.ext ((congrArg Prod.fst (coord r d)).trans (congrArg Prod.fst (coord r e)).symm)
        (Fin.ext (congrArg (Fin.val (n := 3)) h)))
    have hd : widen d = widen e := (congrArg Prod.snd (coord r d)).symm.trans
      ((congrArg (L 1) hp).trans (congrArg Prod.snd (coord r e)))
    exact Fin.ext (congrArg (Fin.val (n := 10)) hd)
  have fCol (d : Fin 3) : Function.Injective (fun r => f r d) := by
    intro r s h
    have hp : point r d = point s d := (hArray.2.2 1 2 (by decide)).1
      (Prod.ext ((congrArg Prod.snd (coord r d)).trans (congrArg Prod.snd (coord s d)).symm)
        (Fin.ext (congrArg (Fin.val (n := 3)) h)))
    have hr : widen r = widen s := (congrArg Prod.fst (coord r d)).symm.trans
      ((congrArg (L 0) hp).trans (congrArg Prod.fst (coord s d)))
    exact Fin.ext (congrArg (Fin.val (n := 10)) hr)
  obtain ⟨α, β, γ, hshape⟩ := order3Latin f
    ⟨fun r => Finite.injective_iff_bijective.mp (fRow r),
     fun d => Finite.injective_iff_bijective.mp (fCol d)⟩
  let L' := relabel L α.symm β.symm γ
  refine ⟨α.symm, β.symm, γ, ?_⟩
  have transfer (p : Point) (hp : p ∈ Blk L') :
      ∃ r d : Fin 3, L' 0 p = widen r ∧ L' 1 p = widen d ∧
        L' 2 p = widen (γ (f (α r) (β d))) := by
    have hBlk : Blk L' = Blk L := by
      ext q
      change (q ∈ Blk (relabel L α.symm β.symm γ)) ↔ q ∈ Blk L
      simp only [Blk, Finset.mem_filter, Finset.mem_univ, true_and]
      change ((ext3 α.symm (L 0 q)).val < 3 ∧ (ext3 β.symm (L 1 q)).val < 3 ∧
        (ext3 γ (L 2 q)).val < 3) ↔ _
      rw [ext3_lt, ext3_lt, ext3_lt]
    have h := (Finset.mem_filter.mp (hBlk ▸ hp)).2
    let r₀ : Fin 3 := ⟨(L 0 p).val, h.1⟩
    let d₀ : Fin 3 := ⟨(L 1 p).val, h.2.1⟩
    have hp' : point r₀ d₀ = p := coords.injective (coord r₀ d₀)
    refine ⟨α.symm r₀, β.symm d₀, ?_, ?_, ?_⟩
    · exact ext3_widen α.symm r₀
    · exact ext3_widen β.symm d₀
    · change ext3 γ (L 2 p) = widen (γ (f (α (α.symm r₀)) (β (β.symm d₀))))
      rw [α.apply_symm_apply, β.apply_symm_apply]
      rw [← hp']
      exact ext3_widen γ (f r₀ d₀)
  intro p hp
  obtain ⟨r, d, hr, hd, ha⟩ := transfer p hp
  change (L' 2 p).val = ((L' 0 p).val + (L' 1 p).val) % 3
  rw [ha, hr, hd, hshape]
  rfl


private def diagonal (L : Levels) (p : Point) : Fin 3 :=
  ⟨((L 0 p).val + 2 * (L 1 p).val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem diagonal_unique :
    ∀ a b c d : Fin 3, a = c →
      (a.val + 2 * b.val) % 3 = (c.val + 2 * d.val) % 3 → b = d := by
  decide

private theorem diagonal_agrees :
    ∀ a b c d : Fin 3, a ≠ c → b ≠ d →
      (a.val + b.val) % 3 ≠ (c.val + d.val) % 3 →
      (a.val + 2 * b.val) % 3 = (c.val + 2 * d.val) % 3 := by
  decide

private theorem diagonal_card (L : Levels) (hA : IsArray L) (d : Fin 3) :
    ((Blk L).filter fun p => diagonal L p = d).card ≤ 3 := by
  classical
  let S := (Blk L).filter fun p => diagonal L p = d
  let all : Finset (Fin 3) := Finset.univ
  change S.card ≤ 3
  rw [show 3 = all.card by decide]
  let f (p : S) : all := ⟨
    ⟨(L 0 p).val, (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2.1⟩,
    Finset.mem_univ _⟩
  refine Finset.card_le_card_of_injective (f := f) ?_
  rintro ⟨p, hp⟩ ⟨q, hq⟩ he
  have h₀ : (L 0 p).val = (L 0 q).val := congrArg (fun z : all => z.val.val) he
  have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
  have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.1
  have hd := congrArg Fin.val ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  let a : Fin 3 := (f ⟨p, hp⟩).val
  let b : Fin 3 := ⟨(L 1 p).val, h₁⟩
  let c : Fin 3 := (f ⟨q, hq⟩).val
  let d' : Fin 3 := ⟨(L 1 q).val, h₂⟩
  have hbd := diagonal_unique a b c d' (Fin.ext h₀) hd
  exact Subtype.ext ((hA.2.2 0 1 (by decide)).1
    (Prod.ext (Fin.ext h₀) (Fin.ext (congrArg (Fin.val (n := 3)) hbd))))

private theorem shared_diagonal (L : Levels) (hZ : IsZ3Block L)
    {p q : Point} (hp : p ∈ Blk L) (hq : q ∈ Blk L)
    (hne : ∀ a : Axis, L a p ≠ L a q) : diagonal L p = diagonal L q := by
  have h₀ := (Finset.mem_filter.mp hp).2
  have h₁ := (Finset.mem_filter.mp hq).2
  have diff (a : Axis) : (L a p).val ≠ (L a q).val := fun h => hne a (Fin.ext h)
  have d₀ := diff 0
  have d₁ := diff 1
  have d₂ := diff 2
  have e₀ := hZ p hp
  have e₁ := hZ q hq
  apply Fin.ext
  exact diagonal_agrees ⟨_, h₀.1⟩ ⟨_, h₀.2.1⟩ ⟨_, h₁.1⟩ ⟨_, h₁.2.1⟩
    (fun he => d₀ (congrArg (Fin.val (n := 3)) he)) (fun he => d₁ (congrArg (Fin.val (n := 3)) he))
    (fun he => d₂ (e₀.trans (he.trans e₁.symm)))

private abbrev traceAt (B : Finset Point) (x : Point → Label) (b : Label) :=
  (B.filter fun p => x p = b).card

private abbrev heavy (t : Label → ℕ) := Finset.univ.filter (fun b => 2 ≤ t b)

-- A fibre with at least two block points determines a diagonal of the cyclic square.
private theorem confinement (L : Levels) (hA : IsArray L) (hZ : IsZ3Block L)
    (x y : Point → Label) (hxy : Function.Injective (fun p => (x p, y p)))
    (hx : ∀ a : Axis, Function.Injective (fun p => (x p, L a p)))
    (hy : ∀ a : Axis, Function.Injective (fun p => (y p, L a p))) :
    (heavy (traceAt (Blk L) x)).card ≤ 3 ∧
    ((∃ b, traceAt (Blk L) y b = 3) → (heavy (traceAt (Blk L) x)).card ≤ 2) := by
  classical
  let X (b : Label) := (Blk L).filter fun p => x p = b
  let Y (c : Label) := (Blk L).filter fun p => y p = c
  let D (d : Fin 3) := (Blk L).filter fun p => diagonal L p = d
  let H := heavy (traceAt (Blk L) x)
  have same (z : Point → Label) (hz : ∀ a : Axis, Function.Injective (fun p => (z p, L a p)))
      {p q : Point} (hp : p ∈ Blk L) (hq : q ∈ Blk L) (he : z p = z q) :
      diagonal L p = diagonal L q := by
    by_cases pq : p = q
    · rw [pq]
    exact shared_diagonal L hZ hp hq (fun a ha => pq (hz a (Prod.ext he ha)))
  have cardX {b : Label} (hb : b ∈ H) : 2 ≤ (X b).card := (Finset.mem_filter.mp hb).2
  have tag (b : Label) (hb : b ∈ H) : ∃ d : Fin 3, X b ⊆ D d := by
    have hc := cardX hb
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (X b).card by omega)
    refine ⟨diagonal L q, fun p hp => ?_⟩
    obtain ⟨hpB, hpX⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqB, hqX⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hpB, same x hx hpB hqB (hpX.trans hqX.symm)⟩
  choose f hf using tag
  have inj {b c : Label} (hb : b ∈ H) (hc : c ∈ H) (he : f b hb = f c hc) : b = c := by
    by_contra hne
    have disj : Disjoint (X b) (X c) := Finset.disjoint_left.mpr
      (fun _ hp hq => hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2))
    have hsub : X b ∪ X c ⊆ D (f b hb) :=
      Finset.union_subset (hf b hb) (he.symm ▸ hf c hc)
    have bound := (Finset.card_le_card hsub).trans (diagonal_card L hA (f b hb))
    rw [Finset.card_union_of_disjoint disj] at bound
    have := cardX hb
    have := cardX hc
    omega
  constructor
  · change H.card ≤ 3
    let all : Finset (Fin 3) := Finset.univ
    rw [show 3 = all.card by decide]
    refine Finset.card_le_card_of_injective
      (f := fun b : H => (⟨f b.val b.property, Finset.mem_univ _⟩ : all)) ?_
    intro b c he
    exact Subtype.ext (inj b.property c.property (congrArg Subtype.val he))
  · rintro ⟨c, hc⟩
    change (Y c).card = 3 at hc
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (Y c).card by omega)
    let d := diagonal L q
    have hY : Y c = D d := by
      refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
      · obtain ⟨hpB, hpY⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqB, hqY⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hpB, same y hy hpB hqB (hpY.trans hqY.symm)⟩
      · rw [hc]
        exact diagonal_card L hA d
    have small : ((Finset.univ : Finset (Fin 3)).erase d).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ d)]
      decide
    have avoids (b : Label) (hb : b ∈ H) : f b hb ≠ d := by
      intro he
      have sub : X b ⊆ Y c := by rw [hY, ← he]; exact hf b hb
      have atMost : (X b).card ≤ ({c} : Finset Label).card := by
        refine Finset.card_le_card_of_injOn y ?_ ?_
        · intro p hp
          exact Finset.mem_singleton.mpr (Finset.mem_filter.mp (sub hp)).2
        · intro p hp z hz hyz
          exact hxy (Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hz).2.symm) hyz)
      rw [Finset.card_singleton] at atMost
      have := cardX hb
      omega
    rw [← small]
    refine Finset.card_le_card_of_injective
      (f := fun b : H => ⟨f b.val b.property, Finset.mem_erase.mpr
        ⟨avoids b.val b.property, Finset.mem_univ _⟩⟩) ?_
    intro b c he
    exact Subtype.ext (inj b.property c.property (congrArg Subtype.val he))

private abbrev Profile := ℕ × ℕ × ℕ × ℕ

private theorem profile_sum (t : Label → ℕ) (ht : ∀ b, t b ≤ 3) (w : ℕ → ℕ) :
    (∑ b, w (t b)) = (ProfOf t).1 * w 0 + (ProfOf t).2.1 * w 1 +
      (ProfOf t).2.2.1 * w 2 + (ProfOf t).2.2.2 * w 3 := by
  classical
  have h (b : Label) : w (t b) =
      (if t b = 0 then w 0 else 0) + (if t b = 1 then w 1 else 0) +
        (if t b = 2 then w 2 else 0) + (if t b = 3 then w 3 else 0) := by
    have hb := ht b
    have cases : t b = 0 ∨ t b = 1 ∨ t b = 2 ∨ t b = 3 := by omega
    rcases cases with he | he | he | he <;> simp [he]
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, Nat.nsmul_eq_mul]

private def profiles : Fin 7 → Profile := ![q4, q5, q6, q8, q9, q10, q11]

private theorem profile_complete (p : Profile)
    (hcount : 10 = p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
    (hweight : 9 = p.2.1 + 2 * p.2.2.1 + 3 * p.2.2.2)
    (hmulti : p.2.2.1 + p.2.2.2 ≤ 3) (hthree : p.2.2.2 ≤ 1) :
    ∃ i, p = profiles i := by
  rcases p with ⟨z, o, t, th⟩
  change 10 = z + o + t + th at hcount
  change 9 = o + 2 * t + 3 * th at hweight
  change t + th ≤ 3 at hmulti
  change th ≤ 1 at hthree
  have make (i : Fin 7) (ht : t = (profiles i).2.2.1)
      (hth : th = (profiles i).2.2.2)
      (hc : 10 = (profiles i).1 + (profiles i).2.1 + (profiles i).2.2.1 + (profiles i).2.2.2)
      (hw : 9 = (profiles i).2.1 + 2 * (profiles i).2.2.1 + 3 * (profiles i).2.2.2) :
      ∃ i, (z, o, t, th) = profiles i := by
    refine ⟨i, Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (Prod.ext ht hth))⟩
  have cases : (t = 2 ∧ th = 1) ∨ (t = 1 ∧ th = 1) ∨ (t = 0 ∧ th = 1) ∨
      (t = 3 ∧ th = 0) ∨ (t = 2 ∧ th = 0) ∨ (t = 1 ∧ th = 0) ∨ (t = 0 ∧ th = 0) := by
    omega
  rcases cases with h | h | h | h | h | h | h
  exacts [make 0 h.1 h.2 (by decide) (by decide), make 1 h.1 h.2 (by decide) (by decide),
    make 2 h.1 h.2 (by decide) (by decide), make 3 h.1 h.2 (by decide) (by decide),
    make 4 h.1 h.2 (by decide) (by decide), make 5 h.1 h.2 (by decide) (by decide),
    make 6 h.1 h.2 (by decide) (by decide)]

-- The union of two fibres meets each opposite fibre at most twice, or once if its trace is zero.
private theorem two_fibre_bound (D : Finset Point) (x y : Point → Label)
    (hxy : Function.Injective (fun p => (x p, y p))) (t u : Label → ℕ)
    (hx : ∀ b, traceAt D x b = 3 * t b + 1)
    (hy : ∀ c, traceAt D y c = 3 * u c + 1)
    (hu : ∀ c, u c ≤ 3) {b b' : Label} (hne : b ≠ b') :
    3 * t b + 1 + (3 * t b' + 1) + (ProfOf u).1 ≤ 20 := by
  classical
  let X (i : Label) := D.filter fun p => x p = i
  let R := X b ∪ X b'
  have disj : Disjoint (X b) (X b') := Finset.disjoint_left.mpr
    (fun _ hp hq => hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2))
  have hR : R.card = 3 * t b + 1 + (3 * t b' + 1) := by
    rw [Finset.card_union_of_disjoint disj]
    exact congrArg₂ Nat.add (hx b) (hx b')
  have cap (c : Label) : traceAt R y c ≤ (if u c = 0 then 1 else 2) := by
    by_cases hc : u c = 0
    · rw [ite_eq_left hc, ← show traceAt D y c = 1 by rw [hy, hc]]
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpR, hpy⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_union.mp hpR with hpD | hpD <;>
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpD).1, hpy⟩
    · rw [ite_eq_right hc]
      have hpair : ({b, b'} : Finset Label).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
      rw [← hpair]
      apply Finset.card_le_card_of_injOn x
      · intro p hp
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hp).1 with h | h
        · rw [(Finset.mem_filter.mp h).2]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2)
      · intro p hp q hq he
        exact hxy (Prod.ext he ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun c _ => cap c)
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), hR,
    profile_sum u hu (fun n => if n = 0 then 1 else 2)] at sum
  have count := profile_sum u hu (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one] at count
  change 10 = (ProfOf u).1 + (ProfOf u).2.1 + (ProfOf u).2.2.1 + (ProfOf u).2.2.2 at count
  simp only [ite_true, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 0 by decide, ite_false, Nat.mul_one] at sum
  change 3 * t b + 1 + (3 * t b' + 1) ≤ (ProfOf u).1 +
    (ProfOf u).2.1 * 2 + (ProfOf u).2.2.1 * 2 + (ProfOf u).2.2.2 * 2 at sum
  omega

private theorem profile_constraints (L : Levels) (x y : Point → Label)
    (hxy : Function.Injective (fun p => (x p, y p))) (hCard : (Blk L).card = 9)
    (hx : ∀ b, traceAt (Blk L) x b ≤ 3 ∧
      traceAt (Far L) x b = 2 * traceAt (Blk L) x b + 1)
    (hy : ∀ c, traceAt (Blk L) y c ≤ 3 ∧
      traceAt (Far L) y c = 2 * traceAt (Blk L) y c + 1)
    (hHeavy : (heavy (traceAt (Blk L) x)).card ≤ 3)
    (hRestrict : (∃ c, traceAt (Blk L) y c = 3) → (heavy (traceAt (Blk L) x)).card ≤ 2) :
    let p := ProfOf (traceAt (Blk L) x)
    let q := ProfOf (traceAt (Blk L) y)
    (∃ i, p = profiles i) ∧
    (q.2.2.2 > 0 → p.2.2.1 + p.2.2.2 ≤ 2) ∧
    (p.2.2.1 > 0 → p.2.2.2 > 0 → 17 + q.1 ≤ 20) := by
  classical
  let t := traceAt (Blk L) x
  let u := traceAt (Blk L) y
  let p := ProfOf t
  let q := ProfOf u
  have rangeT (b : Label) : t b ≤ 3 := (hx b).1
  have rangeU (c : Label) : u c ≤ 3 := (hy c).1
  have degree (z : Point → Label) (v : Label → ℕ)
      (ht : ∀ i, traceAt (Blk L) z i = v i)
      (hf : ∀ i, traceAt (Far L) z i = 2 * v i + 1) (i : Label) :
      traceAt (Blk L ∪ Far L) z i = 3 * v i + 1 := by
    have disj : Disjoint (Blk L) (Far L) := Finset.disjoint_left.mpr
      (fun _ hp hq => (Nat.not_lt_of_ge (Finset.mem_filter.mp hq).2.1) (Finset.mem_filter.mp hp).2.1)
    rw [traceAt, Finset.filter_union, Finset.card_union_of_disjoint
      (disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    change traceAt (Blk L) z i + traceAt (Far L) z i = _
    rw [ht, hf]
    omega
  have bound {b b' : Label} (hne : b ≠ b') :=
    two_fibre_bound (Blk L ∪ Far L) x y hxy t u
      (degree x t (fun _ => rfl) (fun i => (hx i).2))
      (degree y u (fun _ => rfl) (fun i => (hy i).2)) rangeU hne
  have triple : p.2.2.2 ≤ 1 := by
    by_contra hn
    let T := Finset.univ.filter (fun b => t b = 3)
    have hT : 1 < T.card := by exact Nat.lt_of_not_ge hn
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have hErase := Finset.card_erase_of_mem hb
    obtain ⟨b', hb'⟩ := Finset.card_pos.mp (show 0 < (T.erase b).card by omega)
    have ht := (Finset.mem_filter.mp hb).2
    have ht' := (Finset.mem_filter.mp (Finset.mem_erase.mp hb').2).2
    have hc := bound (Finset.mem_erase.mp hb').1.symm
    rw [ht, ht'] at hc
    change 20 + q.1 ≤ 20 at hc
    have hz : q.1 > 0 := by
      have c := profile_sum u rangeU (fun _ => 1)
      have w := profile_sum u rangeU id
      have sum : (∑ i, u i) = 9 :=
        (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm.trans hCard
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one] at c
      simp only [id, sum, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at w
      change 10 = q.1 + q.2.1 + q.2.2.1 + q.2.2.2 at c
      change 9 = q.2.1 + q.2.2.1 * 2 + q.2.2.2 * 3 at w
      omega
    omega
  have c := profile_sum t rangeT (fun _ => 1)
  have w := profile_sum t rangeT id
  have sum : (∑ i, t i) = 9 :=
    (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm.trans hCard
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one] at c
  simp only [id, sum, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at w
  have hw : 9 = p.2.1 + 2 * p.2.2.1 + 3 * p.2.2.2 := by
    change 9 = p.2.1 + p.2.2.1 * 2 + p.2.2.2 * 3 at w
    omega
  have hm : (heavy t).card = p.2.2.1 + p.2.2.2 := by
    have h := profile_sum t rangeT (fun n => if 2 ≤ n then (1 : ℕ) else 0)
    rw [Finset.sum_boole] at h
    change (heavy t).card = p.1 * 0 + p.2.1 * 0 + p.2.2.1 * 1 + p.2.2.2 * 1 at h
    simpa only [Nat.mul_zero, Nat.mul_one, Nat.zero_add] using h
  refine ⟨profile_complete p c hw (hm ▸ hHeavy) triple, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := (Finset.card_pos (s := Finset.univ.filter (fun i => u i = 3))).mp h
    exact hm ▸ hRestrict ⟨i, (Finset.mem_filter.mp hi).2⟩
  · intro h₂ h₃
    obtain ⟨b, hb⟩ := (Finset.card_pos (s := Finset.univ.filter (fun i => t i = 2))).mp h₂
    obtain ⟨b', hb'⟩ := (Finset.card_pos (s := Finset.univ.filter (fun i => t i = 3))).mp h₃
    have hb₂ : t b = 2 := (Finset.mem_filter.mp hb).2
    have hb₃ : t b' = 3 := (Finset.mem_filter.mp hb').2
    have ne : b ≠ b' := by
      intro he
      rw [he, hb₃] at hb₂
      contradiction
    have result := bound ne
    rw [hb₂, hb₃] at result
    exact result

private def fits (p q : Profile) : Prop :=
  (q.2.2.2 > 0 → p.2.2.1 + p.2.2.2 ≤ 2) ∧
  (p.2.2.1 > 0 → p.2.2.2 > 0 → 17 + q.1 ≤ 20)

private instance (p q : Profile) : Decidable (fits p q) := by
  unfold fits
  infer_instance

private theorem profile_certificate : ∀ i j : Fin 7,
    fits (profiles i) (profiles j) → fits (profiles j) (profiles i) →
      (profiles i, profiles j) ∈ Surv := by
  decide

private theorem profile_screen (L : Levels) (hA : IsArray L) (hB : HasBlock3 L)
    (hC : (Blk L).card = 9) (hZ : IsZ3Block L) :
    (ProfOf (tB L), ProfOf (tC L)) ∈ Surv := by
  have inj₁ : Function.Injective (fun p : Point => (p.1, p.2)) := fun _ _ h => h
  have inj₂ : Function.Injective (fun p : Point => (p.2, p.1)) := fun _ _ h => congrArg Prod.swap h
  have bx (a : Axis) := (hA.1 a).1
  have cx (a : Axis) := (hA.2.1 a).1
  obtain ⟨hxb, hxc⟩ := confinement L hA hZ Prod.fst Prod.snd inj₁ bx cx
  obtain ⟨hyb, hyc⟩ := confinement L hA hZ Prod.snd Prod.fst inj₂ cx bx
  obtain ⟨hx, hy⟩ := indexedFarTraceLaw L hA hB
  obtain ⟨⟨i, hi⟩, hxi, hxi'⟩ := profile_constraints L Prod.fst Prod.snd inj₁ hC hx hy hxb hxc
  obtain ⟨⟨j, hj⟩, hyj, hyj'⟩ := profile_constraints L Prod.snd Prod.fst inj₂ hC hy hx hyb hyc
  have xFit : fits (ProfOf (tB L)) (ProfOf (tC L)) := ⟨hxi, hxi'⟩
  have yFit : fits (ProfOf (tC L)) (ProfOf (tB L)) := ⟨hyj, hyj'⟩
  change ProfOf (tB L) = profiles i at hi
  change ProfOf (tC L) = profiles j at hj
  rw [hi, hj] at xFit yFit ⊢
  exact profile_certificate i j xFit yFit


-- On each fibre of the omitted axis, the four marked sets have twelve incidences among ten points.
private theorem noSubTD (P : Net) (hP : Five P) (e : Fin 4 ↪ Fin 5)
    (U : Finset Grid) (hU : U.card = 9 ∧ ∀ i, (U.image (P (e i))).card = 3) : False := by
  classical
  let A (i : Fin 4) := U.image (P (e i))
  let Hit (i : Fin 4) (p : Grid) := P (e i) p ∈ A i
  have inU {i j : Fin 4} (hij : i ≠ j) {p : Grid} (hi : Hit i p) (hj : Hit j p) :
      p ∈ U := by
    let f : Grid ↪ Label × Label :=
      ⟨fun q => (P (e i) q, P (e j) q), (hP _ _ (fun h => hij (e.injective h))).1⟩
    have sub : U.map f ⊆ A i ×ˢ A j := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_product, Finset.card_map, hU.1]
      change (U.image (P (e i))).card * (U.image (P (e j))).card ≤ 9
      rw [hU.2, hU.2])
    exact (Finset.mem_map' f).mp (eq ▸ Finset.mem_product.mpr ⟨hi, hj⟩)
  have notFull : (Finset.univ.map e : Finset (Fin 5)) ≠ Finset.univ := by
    intro he
    have hc := congrArg Finset.card he
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have notSubset : ¬ Finset.univ ⊆ Finset.univ.map e :=
    fun h => notFull (Finset.Subset.antisymm (Finset.subset_univ _) h)
  obtain ⟨j, _, hj⟩ := Finset.not_subset.mp notSubset
  have hj' (i : Fin 4) : j ≠ e i := by
    intro he
    exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, he.symm⟩)
  let S (b : Label) := Finset.univ.filter (fun p : Grid => P j p = b)
  have cardOn (b : Label) (i : Fin 4) (T : Finset Label) :
      ((S b).filter (fun p => P (e i) p ∈ T)).card = T.card := by
    have J := hP j (e i) (hj' i)
    refine Finset.card_bij (fun p _ => P (e i) p) (fun p hp => (Finset.mem_filter.mp hp).2) ?_ ?_
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      exact J.1 (Prod.ext (hp'.trans hq'.symm) he)
    · intro v hv
      obtain ⟨p, hp⟩ := J.2 (b, v)
      have hv' : P (e i) p = v := congrArg Prod.snd hp
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, congrArg Prod.fst hp⟩, hv'.symm ▸ hv⟩, hv'⟩
  have size (b : Label) : (S b).card = 10 := by simpa using cardOn b 0 Finset.univ
  have marked (b : Label) (i : Fin 4) : ((S b).filter (Hit i)).card = 3 :=
    (cardOn b i (A i)).trans (hU.2 i)
  have every (b : Label) : 1 ≤ (U.filter (fun p => P j p = b)).card := by
    have pointwise (p : Grid) :
        (if Hit 0 p then 1 else 0 : ℕ) + (if Hit 1 p then 1 else 0) +
          (if Hit 2 p then 1 else 0) + (if Hit 3 p then 1 else 0) ≤
          1 + 3 * (if p ∈ U then 1 else 0) := by
      by_cases hp : p ∈ U
      · have hm (i : Fin 4) : Hit i p := Finset.mem_image_of_mem _ hp
        simp [hp, hm]
      have excl {i j : Fin 4} (hne : i ≠ j) (hi : Hit i p) : ¬ Hit j p :=
        fun hh => hp (inU hne hi hh)
      by_cases h0 : Hit 0 p
      · simp [hp, h0, excl (by decide : (0 : Fin 4) ≠ 1) h0,
            excl (by decide : (0 : Fin 4) ≠ 2) h0, excl (by decide : (0 : Fin 4) ≠ 3) h0]
      by_cases h1 : Hit 1 p
      · simp [hp, h0, h1, excl (by decide : (1 : Fin 4) ≠ 2) h1,
            excl (by decide : (1 : Fin 4) ≠ 3) h1]
      by_cases h2 : Hit 2 p
      · simp [hp, h0, h1, h2, excl (by decide : (2 : Fin 4) ≠ 3) h2]
      · by_cases h3 : Hit 3 p <;> simp [hp, h0, h1, h2, h3]
    have count : ((S b).filter (Hit 0)).card + ((S b).filter (Hit 1)).card +
        ((S b).filter (Hit 2)).card + ((S b).filter (Hit 3)).card ≤
        (S b).card + 3 * ((S b).filter (fun p => p ∈ U)).card := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
        Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using
        (Finset.sum_le_sum (s := S b) (fun p _ => pointwise p))
    rw [marked, marked, marked, marked, size] at count
    have eq : (S b).filter (fun p => p ∈ U) = U.filter (fun p => P j p = b) := by
      ext p
      simp [S, and_comm]
    rw [eq] at count
    omega
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun b _ => every b)
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), hU.1] at sum
  simp at sum

private theorem classification (P : Net) (hP : Five P) (hSub : Sub3 P) :
    (∀ (e : Fin 4 ↪ Fin 5) (U : Finset Grid), ¬ (U.card = 9 ∧
      ∀ i : Fin 4, (U.image (P (e i))).card = 3)) ∧
    ∃ (L : Levels) (πR πD πA : Equiv.Perm (Fin 3)),
      (∀ x : Grid, L 0 (P 3 x, P 4 x) = ext3 πR (P 0 x) ∧
        L 1 (P 3 x, P 4 x) = ext3 πD (P 1 x) ∧
        L 2 (P 3 x, P 4 x) = ext3 πA (P 2 x)) ∧
      IsArray L ∧ HasBlock3 L ∧ (Blk L).card = 9 ∧ IsZ3Block L ∧
      (ProfOf (tB L), ProfOf (tC L)) ∈ Surv := by
  refine ⟨noSubTD P hP, ?_⟩
  obtain ⟨L, hL, hA, hB, hC⟩ := bcReindexingBridge P hP hSub
  obtain ⟨r, d, a, hZ⟩ := normalize_block L hA hB
  obtain ⟨hA', hB', _, hC'⟩ := relabel_invariance L r d a hA hB hC
  refine ⟨relabel L r d a, r, d, a, ?_, hA', hB', hC', hZ, ?_⟩
  · intro x
    have h0 : L 0 (P 3 x, P 4 x) = P 0 x := hL x 0
    have h1 : L 1 (P 3 x, P 4 x) = P 1 x := hL x 1
    have h2 : L 2 (P 3 x, P 4 x) = P 2 x := hL x 2
    simp [relabel, h0, h1, h2]
  · exact profile_screen _ hA' hB' hC' hZ
end MolsTenS3

theorem Conjectures.MolsTen.S3TwentyoneRegimeClassification : (by
  classical
  let Label : Type := Fin 10
  let Grid : Type := Label × Label
  let Line : Type := Finset Grid
  let Base : Type := Fin 4 → Grid → Label
  let Net : Type := Fin 5 → Grid → Label
  let Joint : (Grid → Label) → (Grid → Label) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
  let Sub3 : Net → Prop := fun P =>
    (Finset.univ.filter (fun x : Grid => (P 0 x).val < 3 ∧ (P 1 x).val < 3 ∧ (P 2 x).val < 3)).card = 9
  let SubTD43 : Base → Line → Prop := fun F U => U.card = 9 ∧ ∀ i : Fin 4, (U.image (F i)).card = 3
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
  exact (∀ P : Net, Five P → Sub3 P →
    (∀ (e : Fin 4 ↪ Fin 5) (U : Line), ¬ SubTD43 (fun i => P (e i)) U) ∧
    ∃ (L : Levels) (πR πD πA : Equiv.Perm (Fin 3)),
      (∀ x : Grid, L 0 (P 3 x, P 4 x) = ext3 πR (P 0 x) ∧
        L 1 (P 3 x, P 4 x) = ext3 πD (P 1 x) ∧
        L 2 (P 3 x, P 4 x) = ext3 πA (P 2 x)) ∧
      IsArray L ∧ HasBlock3 L ∧ (Blk3 L).card = 9 ∧ IsZ3Block L ∧
      (Prof3 (tB3 L), Prof3 (tC3 L)) ∈ Surv3TwentyOne)) := by
  exact MolsTenS3.classification
