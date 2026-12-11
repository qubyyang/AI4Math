import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

namespace B47SumVsDiffEnergy

private lemma sum_sq_fiber_eq_diag_card {α β : Type*} [DecidableEq β]
    (P : Finset α) (T : Finset β) (f : α → β) (hf : ∀ p ∈ P, f p ∈ T) :
    ∑ t ∈ T, ((P.filter (fun p => f p = t)).card) ^ 2 =
    ((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (P ×ˢ P).filter (fun q => f q.1 = f q.2))
    (t := T) (f := fun q => f q.1)
    (fun q hq => by
      rw [Finset.mem_coe] at hq ⊢
      exact hf q.1 (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
  rw [hfib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨p₁, p₂⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hp₁, h1⟩, ⟨hp₂, h2⟩⟩
    exact ⟨⟨⟨hp₁, hp₂⟩, h1.trans h2.symm⟩, h1⟩
  · rintro ⟨⟨⟨hp₁, hp₂⟩, h12⟩, h1⟩
    exact ⟨⟨hp₁, h1⟩, ⟨hp₂, h12.symm.trans h1⟩⟩

end B47SumVsDiffEnergy

theorem Conjectures.Goldbach.ExploreB47SumVsDifferenceEnergyExactIdentity : (letI := Classical.propDecidable;
∀ (A : Finset ℤ),
  A.Nonempty →
  let S : Finset ℤ := A.biUnion (fun a => A.image (fun b => a + b));
  let D : Finset ℤ := A.biUnion (fun a => A.image (fun b => a - b));
  let rp (s : ℤ) : ℕ := ((A.product A).filter (fun p => p.1 + p.2 = s)).card;
  let rm (d : ℤ) : ℕ := ((A.product A).filter (fun p => p.1 - p.2 = d)).card;
  (Finset.sum S (fun s => (rp s) ^ 2) = Finset.sum D (fun d => (rm d) ^ 2)) ∧
  ((A.card : ℝ) ^ 4 ≤ (S.card : ℝ) * (Finset.sum D (fun d => ((rm d : ℝ) ^ 2))))) := by
  intro A _hA S D rp rm
  have hSmem : ∀ p ∈ A.product A, p.1 + p.2 ∈ S := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hmem : p.1 + p.2 ∈ A.biUnion (fun a => A.image (fun b => a + b)) :=
      Finset.mem_biUnion.mpr ⟨p.1, h1, Finset.mem_image_of_mem _ h2⟩
    convert hmem
  have hDmem : ∀ p ∈ A.product A, p.1 - p.2 ∈ D := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hmem : p.1 - p.2 ∈ A.biUnion (fun a => A.image (fun b => a - b)) :=
      Finset.mem_biUnion.mpr ⟨p.1, h1, Finset.mem_image_of_mem _ h2⟩
    convert hmem
  have hEp : Finset.sum S (fun s => (rp s) ^ 2) =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    have h := B47SumVsDiffEnergy.sum_sq_fiber_eq_diag_card (A ×ˢ A) S
      (fun p => p.1 + p.2) (by simpa only [Finset.product_eq_sprod] using hSmem)
    simp only [rp, Finset.product_eq_sprod]
    convert h
  have hEm : Finset.sum D (fun d => (rm d) ^ 2) =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)).card := by
    have h := B47SumVsDiffEnergy.sum_sq_fiber_eq_diag_card (A ×ˢ A) D
      (fun p => p.1 - p.2) (by simpa only [Finset.product_eq_sprod] using hDmem)
    simp only [rm, Finset.product_eq_sprod]
    convert h
  have hEeq : Finset.sum S (fun s => (rp s) ^ 2) = Finset.sum D (fun d => (rm d) ^ 2) := by
    rw [hEp, hEm]
    refine Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_
    · rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.2.2, hq.1.1.2⟩⟩, by omega⟩
    · rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ _ ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · rintro ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨((b₁, b₄), (b₂, b₃)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.1.2, hq.1.2.1⟩⟩, by omega⟩
  refine ⟨hEeq, ?_⟩
  have hEeqR : Finset.sum S (fun s => (rp s : ℝ) ^ 2) =
      Finset.sum D (fun d => (rm d : ℝ) ^ 2) := by
    exact_mod_cast hEeq
  rw [← hEeqR]
  have hsum : Finset.sum S rp = A.card ^ 2 := by
    have hfib : (A.product A).card =
        ∑ s ∈ S, ((A.product A).filter (fun p => p.1 + p.2 = s)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 + p.2)
        (s := A.product A) (t := S)
        (fun p hp => by
          rw [Finset.mem_coe] at hp ⊢
          exact hSmem p hp)
    have hfib' : Finset.sum S rp = (A ×ˢ A).card := by
      simp only [rp, Finset.product_eq_sprod]
      simp only [Finset.product_eq_sprod] at hfib
      convert hfib.symm
    rw [hfib', Finset.card_product, sq]
  have hsumR : ∑ s ∈ S, (rp s : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast hsum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (rp s : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsumR] at hcs
  calc (A.card : ℝ) ^ 4
      = ((A.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (S.card : ℝ) * ∑ s ∈ S, (rp s : ℝ) ^ 2 := hcs
