import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin

theorem Conjectures.MolsTen.S4BcReindexingBridge : (by
  classical
  let Label : Type := Fin 10
  let Grid : Type := Label × Label
  let Net : Type := Fin 5 → Grid → Label
  let Joint : (Grid → Label) → (Grid → Label) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
  let Sub4 : Net → Prop := fun P =>
    (Finset.univ.filter (fun x : Grid => (P 0 x).val < 4 ∧ (P 1 x).val < 4 ∧ (P 2 x).val < 4)).card = 16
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
  exact (∀ P : Net, Five P → Sub4 P → ∃ L : Levels,
    (∀ (x : Grid) (a : Axis), L a (P 3 x, P 4 x) = P a.castSucc.castSucc x) ∧
    IsArray L ∧ HasBlock4 L ∧ (Blk L).card = 16)) := by
  classical
  dsimp only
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
    (P 0 x).val < 4 ∧ (P 1 x).val < 4 ∧ (P 2 x).val < 4
  have hcard : B.card = 16 := hB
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
        (hi : ∀ x ∈ B, (P i x).val < 4) (hj : ∀ x ∈ B, (P j x).val < 4)
        (x : Fin 10 × Fin 10) (hxᵢ : (P i x).val < 4) (hxⱼ : (P j x).val < 4) :
        x ∈ B := by
      let f : (Fin 10 × Fin 10) ↪ (Fin 10 × Fin 10) :=
        ⟨fun y => (P i y, P j y), (hP i j hij).injective⟩
      let S := Finset.Iio (4 : Fin 10)
      have hS : S.card = 4 := Fin.card_Iio _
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
        (P 0 x).val < 4 ∧ (P 1 x).val < 4 ∧ (P 2 x).val < 4 :=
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
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) =
        B.map E.toEmbedding := by
      ext p
      simp only [Finset.mem_map_equiv, B, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hmap, Finset.card_map, hcard]
