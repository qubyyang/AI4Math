import Mathlib

open Finset

theorem Conjectures.Erdos.Hgt2CrossUnionPolynomial : (∀ (V : Type) [DecidableEq V] (W : Finset V) (H : Finset (Finset V))
  (t : V → ℝ), (∀ E ∈ H, E ⊆ W ∧ E.card = 2) →
  let D := W.powerset.filter (fun X => ∀ E ∈ H, ¬ E ⊆ X)
  let I := W.filter (fun i => ∀ E ∈ H, i ∉ E)
  let proper := W.powerset.filter (fun X => ∀ E ∈ H, (E ∩ X).card = 1)
  let uncut := W.powerset.filter (fun X => ∀ E ∈ H, (E ∩ X).card ≠ 1)
  (2:ℝ)^I.card * (∑ X ∈ D, ∑ Y ∈ D with X ∪ Y = W, ∏ i ∈ X ∩ Y, t i) =
    (if proper.Nonempty then (uncut.card : ℝ) else 0) * ∏ i ∈ I, (2+t i)) := by
  intro V inst W H t hH D I proper uncut
  have hIW : I ⊆ W := filter_subset _ _
  have off : ∀ E ∈ H, ∀ i ∈ E, i ∉ I := by
    intro E hE i hi h
    exact (mem_filter.mp h).2 E hE hi
  have pair (a b : V) (hab : a ≠ b) (X : Finset V) :
      (({a, b} : Finset V) ∩ X).card = 1 ↔ (a ∈ X ↔ b ∉ X) := by
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;>
      simp [ha, hb, card_pair hab, singleton_inter_of_mem, singleton_inter_of_notMem]
  have sub : proper ⊆ D := by
    intro X hx
    obtain ⟨hw, hp⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hw, ?_⟩
    intro E hE he
    have h := hp E hE
    rw [Finset.inter_eq_left.mpr he, (hH E hE).2] at h
    contradiction
  have cover (X Y : Finset V) (hx : X ∈ D) (hy : Y ∈ D) (hu : X ∪ Y = W) :
      X ∈ proper ∧ X ∩ Y ⊆ I := by
    have edge : ∀ E ∈ H, (E ∩ X).card = 1 ∧ ∀ i ∈ E, i ∈ X → i ∉ Y := by
      intro E hE
      obtain ⟨hw, hc⟩ := hH E hE
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
      have ex := (mem_filter.mp hx).2 _ hE
      have ey := (mem_filter.mp hy).2 _ hE
      simp only [insert_subset_iff, singleton_subset_iff] at hw ex ey
      rw [← hu, mem_union, mem_union] at hw
      rw [pair a b hab]
      constructor
      · grind only
      · intro i hi
        simp only [mem_insert, mem_singleton] at hi
        grind only
    refine ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1, fun E hE => (edge E hE).1⟩, ?_⟩
    intro i hi
    obtain ⟨hix, hiy⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨mem_powerset.mp (mem_filter.mp hx).1 hix,
      fun E hE hie => (edge E hE).2 i hie hix hiy⟩
  -- For fixed X, the overlap uniquely determines the second independent set.
  have inner (X : Finset V) (hx : X ∈ proper) :
      (∑ Y ∈ D with X ∪ Y = W, ∏ i ∈ X ∩ Y, t i) =
        ∏ i ∈ X ∩ I, (1 + t i) := by
    have xw := mem_powerset.mp (mem_filter.mp hx).1
    rw [Finset.prod_one_add]
    refine Finset.sum_bij' (fun Y _ => X ∩ Y) (fun S _ => (W \ X) ∪ S)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro Y hy
      obtain ⟨hyD, hu⟩ := mem_filter.mp hy
      exact mem_powerset.mpr fun i hi =>
        mem_inter.mpr ⟨(mem_inter.mp hi).1, (cover X Y (sub hx) hyD hu).2 hi⟩
    · intro S hs
      have ss := mem_powerset.mp hs
      have sx : S ⊆ X := ss.trans inter_subset_left
      have si : S ⊆ I := ss.trans inter_subset_right
      have sw := sx.trans xw
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset sdiff_subset sw), ?_⟩, ?_⟩
      · intro E hE he
        have hp := (mem_filter.mp hx).2 E hE
        obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (E ∩ X).card by rw [hp]; decide)
        obtain ⟨hie, hix⟩ := mem_inter.mp hi
        rcases mem_union.mp (he hie) with h | h
        · exact (mem_sdiff.mp h).2 hix
        · exact off E hE i hie (si h)
      · rw [← Finset.union_assoc, union_sdiff_of_subset xw, Finset.union_eq_left.mpr sw]
    · intro Y hy
      have hu := (mem_filter.mp hy).2
      rw [← hu]
      ext i
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    · intro S hs
      have sx : S ⊆ X := (mem_powerset.mp hs).trans inter_subset_left
      ext i
      have h : i ∈ S → i ∈ X := fun hi => sx hi
      simp only [mem_inter, mem_union, mem_sdiff]
      tauto
  have reduceSum :
      (∑ X ∈ D, ∑ Y ∈ D with X ∪ Y = W, ∏ i ∈ X ∩ Y, t i) =
        ∑ X ∈ proper, ∏ i ∈ X ∩ I, (1 + t i) := by
    refine Eq.trans (Finset.sum_subset sub ?_).symm (Finset.sum_congr rfl inner)
    intro X hx hn
    apply Finset.sum_eq_zero
    intro Y hy
    obtain ⟨hyD, hu⟩ := mem_filter.mp hy
    exact (hn (cover X Y hx hyD hu).1).elim
  -- A proper cut consists of its nonisolated part and a free subset of I.
  let B := proper.filter (fun A => ∀ i ∈ A, i ∉ I)
  have keep (X Y : Finset V) (hx : X ∈ proper) (yw : Y ⊆ W)
      (agree : ∀ i, i ∉ I → (i ∈ Y ↔ i ∈ X)) : Y ∈ proper := by
    refine mem_filter.mpr ⟨mem_powerset.mpr yw, ?_⟩
    intro E he
    have eq : E ∩ Y = E ∩ X := by
      ext i
      by_cases hi : i ∈ E
      · simp only [mem_inter, agree i (off E he i hi)]
      · simp [hi]
    rw [eq]
    exact (mem_filter.mp hx).2 E he
  have weighted (f : V → ℝ) :
      (∑ X ∈ proper, ∏ i ∈ X ∩ I, f i) = (B.card : ℝ) * ∏ i ∈ I, (1 + f i) := by
    calc
      _ = ∑ p ∈ B ×ˢ I.powerset, ∏ i ∈ p.2, f i := by
        refine Finset.sum_bij' (fun X _ => (X \ I, X ∩ I)) (fun p _ => p.1 ∪ p.2)
          ?_ ?_ (fun X _ => sdiff_union_inter X I) ?_ (fun _ _ => rfl)
        · intro X hx
          have xw := mem_powerset.mp (mem_filter.mp hx).1
          refine mem_product.mpr ⟨mem_filter.mpr ⟨keep X (X \ I) hx
            (sdiff_subset.trans xw) ?_, fun _ hi => (mem_sdiff.mp hi).2⟩,
            mem_powerset.mpr inter_subset_right⟩
          intro i hi
          simp [hi]
        · rintro ⟨A, S⟩ hp
          obtain ⟨ha, hs⟩ := mem_product.mp hp
          have haP := (mem_filter.mp ha).1
          have si : S ⊆ I := mem_powerset.mp hs
          refine keep A (A ∪ S) haP (union_subset
            (mem_powerset.mp (mem_filter.mp haP).1) (si.trans hIW)) ?_
          intro i hi
          have hn : i ∉ S := fun h => hi (si h)
          simp [hn]
        · rintro ⟨A, S⟩ hp
          obtain ⟨ha, hs⟩ := mem_product.mp hp
          have ai : ∀ i ∈ A, i ∉ I := (mem_filter.mp ha).2
          have si : S ⊆ I := mem_powerset.mp hs
          apply Prod.ext <;> change _ = (_ : Finset V) <;> ext i <;>
            have h₁ := ai i <;> have h₂ : i ∈ S → i ∈ I := fun h => si h <;>
            simp only [mem_sdiff, mem_union, mem_inter] <;> tauto
      _ = _ := by
        rw [Finset.sum_product, Finset.prod_one_add]
        simp only [sum_const, nsmul_eq_mul]
  have count : (proper.card : ℝ) = (B.card : ℝ) * 2 ^ I.card := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using weighted (fun _ => 1)
  -- Toggling a fixed proper cut exchanges crossing and noncrossing edges.
  have cuts : (if proper.Nonempty then (uncut.card : ℝ) else 0) = (proper.card : ℝ) := by
    by_cases hp : proper.Nonempty
    · rw [if_pos hp]
      obtain ⟨P, hP⟩ := hp
      have pw := mem_powerset.mp (mem_filter.mp hP).1
      let flip := fun X : Finset V => (X \ P) ∪ (P \ X)
      have fw (X : Finset V) (hw : X ∈ W.powerset) : flip X ∈ W.powerset :=
        mem_powerset.mpr (union_subset (sdiff_subset.trans (mem_powerset.mp hw))
          (sdiff_subset.trans pw))
      have inv (X : Finset V) : flip (flip X) = X := by
        ext i
        simp only [flip, mem_union, mem_sdiff]
        tauto
      have toggle (X E : Finset V) (he : E ∈ H) :
          (E ∩ flip X).card = 1 ↔ (E ∩ X).card ≠ 1 := by
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hH E he).2
        have h := (pair a b hab P).mp ((mem_filter.mp hP).2 _ he)
        simp only [pair a b hab, ne_eq, flip, mem_union, mem_sdiff]
        tauto
      apply congrArg (fun n : ℕ => (n : ℝ))
      refine Finset.card_bij' (fun X _ => flip X) (fun X _ => flip X)
        ?_ ?_ (fun X _ => inv X) (fun X _ => inv X)
      · intro X hx
        obtain ⟨hw, hu⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨fw X hw, fun E he => (toggle X E he).mpr (hu E he)⟩
      · intro X hx
        obtain ⟨hw, hc⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨fw X hw, fun E he h => (toggle X E he).mp h (hc E he)⟩
    · simp [hp, Finset.not_nonempty_iff_eq_empty.mp hp]
  rw [reduceSum, weighted (fun i => 1 + t i), cuts, count]
  simp only [← add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
  ring
