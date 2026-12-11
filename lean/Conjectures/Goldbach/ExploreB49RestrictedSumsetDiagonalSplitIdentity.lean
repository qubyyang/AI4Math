import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.Goldbach.ExploreB49RestrictedSumsetDiagonalSplitIdentity : (letI := Classical.propDecidable;
∀ (A : Finset ℤ),
  let S : Finset ℤ := A.biUnion (fun a => A.image (fun b => a + b));
  let r_all (s : ℤ) : ℕ := ((A.product A).filter (fun p => p.1 + p.2 = s)).card;
  let r_neq (s : ℤ) : ℕ := ((A.product A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = s)).card;
  let r_diag (s : ℤ) : ℕ := (A.filter (fun a => a + a = s)).card;
  (∀ s : ℤ, r_all s = r_neq s + r_diag s ∧ r_diag s ≤ 1) ∧
  (Finset.sum S (fun s => r_neq s) = A.card * (A.card - 1)) ∧
  (∀ s : ℤ, 2 ≤ r_all s → 1 ≤ r_neq s)) := by
  intro A S r_all r_neq r_diag
  have hpart1 : ∀ s : ℤ, r_all s = r_neq s + r_diag s ∧ r_diag s ≤ 1 := by
    intro s
    have hsplit :
        ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card =
        (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).filter (fun p => p.1 ≠ p.2)).card +
        (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).filter (fun p => ¬ p.1 ≠ p.2)).card := by
      have h := Finset.sum_filter_add_sum_filter_not
        ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) (fun p => p.1 ≠ p.2) (fun _ => (1 : ℕ))
      simp at h
      simpa only [not_not] using h.symm
    have h1 :
        (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).filter (fun p => p.1 ≠ p.2)).card =
        r_neq s := by
      have hset :
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).filter (fun p => p.1 ≠ p.2) =
          (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = s) := by
        ext p
        simp only [Finset.mem_filter]
        tauto
      rw [hset]
      simp only [r_neq, Finset.product_eq_sprod]
      convert rfl
    have h2 :
        (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).filter (fun p => ¬ p.1 ≠ p.2)).card =
        r_diag s := by
      have hbij :
          (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).filter (fun p => ¬ p.1 ≠ p.2)).card =
          (A.filter (fun a => a + a = s)).card := by
        symm
        refine Finset.card_bij (fun a _ => (a, a)) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_product] at ha ⊢
          exact ⟨⟨⟨ha.1, ha.1⟩, ha.2⟩, not_not.mpr rfl⟩
        · intro a₁ _ a₂ _ heq
          exact (Prod.mk.inj heq).1
        · rintro ⟨a, b⟩ hab
          simp only [Finset.mem_filter, Finset.mem_product, not_not] at hab
          rcases hab with ⟨⟨⟨ha, _⟩, hsum⟩, rfl⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨ha, hsum⟩, rfl⟩
      rw [hbij]
      simp only [r_diag]
      convert rfl
    have hall : ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card = r_all s := by
      simp only [r_all, Finset.product_eq_sprod]
      congr 1
      ext p
      simp only [Finset.mem_filter]
    have hdiag_le : r_diag s ≤ 1 := by
      have hle : (A.filter (fun a => a + a = s)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have heq : r_diag s = (A.filter (fun a => a + a = s)).card := by
        simp only [r_diag]
        convert rfl
      rw [heq]
      exact hle
    refine ⟨?_, hdiag_le⟩
    omega
  refine ⟨hpart1, ?_, fun s hs => by have := hpart1 s; omega⟩
  have hSmem : ∀ p ∈ A ×ˢ A, p.1 + p.2 ∈ S := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hmem : p.1 + p.2 ∈ A.biUnion (fun a => A.image (fun b => a + b)) :=
      Finset.mem_biUnion.mpr ⟨p.1, h1, Finset.mem_image_of_mem _ h2⟩
    convert hmem
  have hsum_all : Finset.sum S r_all = A.card * A.card := by
    have hfib : (A ×ˢ A).card =
        ∑ s ∈ S, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 + p.2)
        (s := A ×ˢ A) (t := S)
        (fun p hp => by
          rw [Finset.mem_coe] at hp ⊢
          exact hSmem p hp)
    have hfib' : Finset.sum S r_all = (A ×ˢ A).card := by
      simp only [r_all, Finset.product_eq_sprod]
      convert hfib.symm
    rw [hfib', Finset.card_product]
  have hsum_diag : Finset.sum S r_diag = A.card := by
    have hfib : A.card = ∑ s ∈ S, (A.filter (fun a => a + a = s)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun a : ℤ => a + a)
        (s := A) (t := S)
        (fun a ha => by
          rw [Finset.mem_coe] at ha ⊢
          exact hSmem (a, a) (Finset.mem_product.mpr ⟨ha, ha⟩))
    have hfib' : Finset.sum S r_diag = A.card := by
      simp only [r_diag]
      convert hfib.symm
    exact hfib'
  have hsum_split : Finset.sum S r_all = Finset.sum S r_neq + Finset.sum S r_diag := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => (hpart1 s).1
  rw [hsum_all, hsum_diag] at hsum_split
  change A.card * A.card = Finset.sum S (fun s => r_neq s) + A.card at hsum_split
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0] at hsum_split ⊢
    omega
  · have hmul : A.card * (A.card - 1) + A.card = A.card * A.card := by
      calc A.card * (A.card - 1) + A.card
          = A.card * (A.card - 1) + A.card * 1 := by rw [Nat.mul_one]
        _ = A.card * (A.card - 1 + 1) := (Nat.mul_add _ _ _).symm
        _ = A.card * A.card := by rw [Nat.sub_add_cancel hpos]
    omega
