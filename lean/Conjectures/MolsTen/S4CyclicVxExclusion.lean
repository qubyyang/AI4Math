import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

open scoped BigOperators

private theorem marked_sum {α : Type} (s : Finset α) (hs : s.card = 4)
    (f : α → Fin 10) (hinj : Set.InjOn f (↑s : Set α))
    (hsmall : ∀ p ∈ s, (f p).val < 4) :
    (∑ p ∈ s, (f p).val) = 6 := by
  let marked := Finset.univ.filter (fun x : Fin 10 => x.val < 4)
  have hcard : marked.card = 4 := by decide
  have hsum : (∑ x ∈ marked, x.val) = 6 := by decide
  have himage : s.image f = marked := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsmall p hp⟩
    · rw [Finset.card_image_of_injOn hinj, hcard, hs]
  rw [← hsum, ← himage, Finset.sum_image hinj]

private theorem cyclic_four_impossible {α : Type} (s : Finset α) (hs : s.card = 4)
    (f g h : α → Fin 10)
    (hf : Set.InjOn f (↑s : Set α)) (hg : Set.InjOn g (↑s : Set α))
    (hh : Set.InjOn h (↑s : Set α))
    (hsmall : ∀ p ∈ s, (f p).val < 4 ∧ (g p).val < 4 ∧ (h p).val < 4)
    (hcyclic : ∀ p ∈ s, (h p).val = ((f p).val + (g p).val) % 4) : False := by
  have hfs := marked_sum s hs f hf (fun p hp => (hsmall p hp).1)
  have hgs := marked_sum s hs g hg (fun p hp => (hsmall p hp).2.1)
  have hhs := marked_sum s hs h hh (fun p hp => (hsmall p hp).2.2)
  let q : α → ℕ := fun p => ((f p).val + (g p).val) / 4
  have hsplit : (∑ p ∈ s, ((h p).val + 4 * q p)) =
      ∑ p ∈ s, ((f p).val + (g p).val) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hcyclic p hp]
    exact Nat.mod_add_div _ 4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hhs,
    Finset.sum_add_distrib, hfs, hgs] at hsplit
  omega

private theorem no_profile_four (t : Fin 10 → ℕ) (ht : ∀ x, t x ≠ 4) :
    ((Finset.univ.filter (fun x => t x = 1)).card,
     (Finset.univ.filter (fun x => t x = 2)).card,
     (Finset.univ.filter (fun x => t x = 3)).card,
     (Finset.univ.filter (fun x => t x = 4)).card) ≠ (6, 3, 0, 1) := by
  intro h
  have hlast := congrArg (fun v : ℕ × ℕ × ℕ × ℕ => v.2.2.2) h
  change (Finset.univ.filter (fun x => t x = 4)).card = 1 at hlast
  have hempty : Finset.univ.filter (fun x => t x = 4) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact ht x (Finset.mem_filter.mp hx).2
  simp [hempty] at hlast

theorem Conjectures.MolsTen.S4CyclicVxExclusion : (by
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
  let IsCyclicBlock : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk L → (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 4
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 → IsCyclicBlock L →
    (∀ b : Label, tB L b ≠ 4) ∧ (∀ c : Label, tC L c ≠ 4) ∧
    ProfOf (tB L) ≠ (6, 3, 0, 1) ∧ ProfOf (tC L) ≠ (6, 3, 0, 1))) := by
  classical
  dsimp only
  intro L hArray _hBlock _hCard hCyclic
  let block : Finset (Fin 10 × Fin 10) :=
    Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  have noFour (coord : Fin 10 × Fin 10 → Fin 10)
      (hcoord : ∀ a : Fin 3, Function.Injective (fun p => (coord p, L a p)))
      (x : Fin 10) : (block.filter (fun p => coord p = x)).card ≠ 4 := by
    let fibre := block.filter (fun p => coord p = x)
    intro hsize
    have hmem {p : Fin 10 × Fin 10} (hp : p ∈ fibre) :
        p ∈ block ∧ coord p = x := Finset.mem_filter.mp hp
    have hinj (a : Fin 3) : Set.InjOn (L a) (↑fibre : Set (Fin 10 × Fin 10)) := by
      intro p hp r hr heq
      exact hcoord a (Prod.ext ((hmem hp).2.trans (hmem hr).2.symm) heq)
    exact cyclic_four_impossible fibre hsize (L 0) (L 1) (L 2)
      (hinj 0) (hinj 1) (hinj 2)
      (fun p hp => (Finset.mem_filter.mp (hmem hp).1).2)
      (fun p hp => hCyclic p (hmem hp).1)
  have hB := noFour Prod.fst (fun a => (hArray.1 a).1)
  have hC := noFour Prod.snd (fun a => (hArray.2.1 a).1)
  exact ⟨hB, hC, no_profile_four _ hB, no_profile_four _ hC⟩
