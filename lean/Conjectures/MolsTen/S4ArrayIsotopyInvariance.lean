import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FinCases

theorem Conjectures.MolsTen.S4ArrayIsotopyInvariance : (by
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
  let ext4 : Equiv.Perm (Fin 4) → Label → Label := fun π v =>
    if h : v.val < 4 then ⟨(π ⟨v.val, h⟩).val, Nat.lt_trans (π ⟨v.val, h⟩).isLt (by decide)⟩ else v
  let relabel : Levels → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Levels :=
    fun L πR πD πA a p => if a = 0 then ext4 πR (L 0 p) else if a = 1 then ext4 πD (L 1 p) else ext4 πA (L 2 p)
  let swapBC : Levels → Levels := fun L a p => L a (p.2, p.1)
  exact ((∀ (L : Levels) (πR πD πA : Equiv.Perm (Fin 4)),
    IsArray L → HasBlock4 L → (Blk L).card = 16 →
    IsArray (relabel L πR πD πA) ∧ HasBlock4 (relabel L πR πD πA) ∧
    Blk (relabel L πR πD πA) = Blk L ∧ (Blk (relabel L πR πD πA)).card = 16 ∧
    tB (relabel L πR πD πA) = tB L ∧ tC (relabel L πR πD πA) = tC L ∧
    ProfOf (tB (relabel L πR πD πA)) = ProfOf (tB L) ∧
    ProfOf (tC (relabel L πR πD πA)) = ProfOf (tC L)) ∧
    (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    IsArray (swapBC L) ∧ HasBlock4 (swapBC L) ∧ (Blk (swapBC L)).card = 16 ∧
    tB (swapBC L) = tC L ∧ tC (swapBC L) = tB L))) := by
  classical
  intro Label Axis Point Levels IsArray HasBlock4 Blk tB tC ProfOf ext4 relabel swapBC
  have ext4_lt (π : Equiv.Perm (Fin 4)) (v : Label) :
      (ext4 π v).val < 4 ↔ v.val < 4 := by
    by_cases hv : v.val < 4
    · simp only [ext4, dite_eq_left hv]
      exact iff_of_true (π ⟨v.val, hv⟩).isLt hv
    · simp only [ext4, dite_eq_right hv]
  have ext4_inv (π : Equiv.Perm (Fin 4)) (v : Label) :
      ext4 π.symm (ext4 π v) = v := by
    by_cases hv : v.val < 4
    · have hπ := (π ⟨v.val, hv⟩).isLt
      apply Fin.ext
      simp only [ext4, dite_eq_left hv, dite_eq_left hπ, Fin.eta, Equiv.symm_apply_apply]
    · simp only [ext4, dite_eq_right hv]
  let extend (π : Equiv.Perm (Fin 4)) : Equiv.Perm Label :=
    ⟨ext4 π, ext4 π.symm, ext4_inv π, ext4_inv π.symm⟩
  constructor
  · intro L πR πD πA hArray hBlock hCard
    let σ (a : Axis) : Equiv.Perm Label :=
      if a = 0 then extend πR else if a = 1 then extend πD else extend πA
    have hRel (a : Axis) (p : Point) :
        relabel L πR πD πA a p = σ a (L a p) := by
      fin_cases a <;> rfl
    have hMarked (a : Axis) (p : Point) :
        (relabel L πR πD πA a p).val < 4 ↔ (L a p).val < 4 := by
      fin_cases a <;> exact ext4_lt _ _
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
    have hBlock' : HasBlock4 (relabel L πR πD πA) := by
      simpa only [HasBlock4, hMarked] using hBlock
    have hBlk : Blk (relabel L πR πD πA) = Blk L := by
      ext p
      simp only [Blk, Finset.mem_filter, hMarked]
    have hB : tB (relabel L πR πD πA) = tB L := by
      simp only [tB, hBlk]
    have hC : tC (relabel L πR πD πA) = tC L := by
      simp only [tC, hBlk]
    exact ⟨hArray', hBlock', hBlk, hBlk ▸ hCard, hB, hC,
      congrArg ProfOf hB, congrArg ProfOf hC⟩
  · intro L hArray hBlock hCard
    let swap : Point ≃ Point := Equiv.prodComm Label Label
    have hArray' : IsArray (swapBC L) := by
      refine ⟨?_, ?_, ?_⟩
      · intro a
        exact (hArray.2.1 a).comp swap.bijective
      · intro a
        exact (hArray.1 a).comp swap.bijective
      · intro a e hae
        exact (hArray.2.2 a e hae).comp swap.bijective
    have hBlock' : HasBlock4 (swapBC L) := fun p => hBlock (swap p)
    have hMem (p : Point) : p ∈ Blk (swapBC L) ↔ swap p ∈ Blk L := by
      simp only [Blk, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hCard' : (Blk (swapBC L)).card = (Blk L).card :=
      Finset.card_bijective swap swap.bijective hMem
    refine ⟨hArray', hBlock', hCard'.trans hCard, ?_, ?_⟩
    · funext b
      apply Finset.card_bijective swap swap.bijective
      intro p
      simp only [Finset.mem_filter, hMem]
      rfl
    · funext c
      apply Finset.card_bijective swap swap.bijective
      intro p
      simp only [Finset.mem_filter, hMem]
      rfl
