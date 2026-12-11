import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.SynthB47PrimeGapEnergyToPositiveDensityGoldbach : (letI := Classical.propDecidable;
∀ (A : Finset ℤ) (X c1 C2 : ℝ),
  A.Nonempty → 1 < X → 0 < c1 → 0 < C2 →
  let S : Finset ℤ := A.biUnion (fun a => A.image (fun b => a + b));
  let D : Finset ℤ := A.biUnion (fun a => A.image (fun b => a - b));
  let rm (d : ℤ) : ℕ := ((A.product A).filter (fun p => p.1 - p.2 = d)).card;
  (c1 * X / Real.log X ≤ (A.card : ℝ)) →
  (Finset.sum D (fun d => ((rm d : ℝ) ^ 2)) ≤ C2 * X ^ 3 / (Real.log X) ^ 4) →
  (c1 ^ 4 / C2) * X ≤ (S.card : ℝ)) := by
  intro A X c1 C2 _hA hX hc1 hC2 S D rm hA_lb hE_ub
  have hXpos : 0 < X := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos hX
  let P : Finset (ℤ × ℤ) := A ×ˢ A
  let rp : ℤ → ℕ := fun s => (P.filter (fun p => p.1 + p.2 = s)).card
  let rm' : ℤ → ℕ := fun d => (P.filter (fun p => p.1 - p.2 = d)).card
  have hrm_eq : ∀ d : ℤ, rm d = rm' d := by
    intro d
    dsimp only [rm, rm', P]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
  have hS_eq : S = P.image (fun p : ℤ × ℤ => p.1 + p.2) := by
    ext s
    simp only [S, P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨a, b, ⟨ha, hb⟩, h⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
      exact ⟨a, ha, b, hb, h⟩
  have hD_eq : D = P.image (fun p : ℤ × ℤ => p.1 - p.2) := by
    ext d
    simp only [D, P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨a, b, ⟨ha, hb⟩, h⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
      exact ⟨a, ha, b, hb, h⟩
  let Qadd : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (P ×ˢ P).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let Qsub : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (P ×ˢ P).filter (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)
  have hQ_eq : Qadd.card = Qsub.card := by
    refine Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_
    · intro q hq
      simp only [Qadd, Qsub, P, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.2.2, hq.1.1.2⟩⟩, by linarith⟩
    · intro q₁ _ q₂ _ heq
      rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · intro q hq
      simp only [Qsub, P, Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨((q.1.1, q.2.2), (q.1.2, q.2.1)), ?_, by rfl⟩
      simp only [Qadd, P, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.1.2, hq.1.2.1⟩⟩, by linarith⟩
  have hQadd_card : Qadd.card = ∑ s ∈ S, rp s ^ 2 := by
    have hfib : ∑ s ∈ S, (Qadd.filter (fun q => q.1.1 + q.1.2 = s)).card = Qadd.card :=
      (Finset.sum_card_fiberwise_eq_card_filter Qadd S (fun q => q.1.1 + q.1.2)).trans (by
        rw [Finset.filter_true_of_mem]
        intro q hq
        simp only [Qadd, Finset.mem_filter, Finset.mem_product] at hq
        rw [hS_eq]
        exact Finset.mem_image_of_mem _ hq.1.1)
    rw [← hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hset : Qadd.filter (fun q => q.1.1 + q.1.2 = s) =
        (P.filter (fun p => p.1 + p.2 = s)) ×ˢ (P.filter (fun p => p.1 + p.2 = s)) := by
      ext q
      simp only [Qadd, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hs⟩
        exact ⟨⟨h1, hs⟩, ⟨h2, heq.symm.trans hs⟩⟩
      · rintro ⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩
        exact ⟨⟨⟨h1, h2⟩, hs1.trans hs2.symm⟩, hs1⟩
    rw [hset, Finset.card_product, pow_two]
  have hQsub_card : Qsub.card = ∑ d ∈ D, rm' d ^ 2 := by
    have hfib : ∑ d ∈ D, (Qsub.filter (fun q => q.1.1 - q.1.2 = d)).card = Qsub.card :=
      (Finset.sum_card_fiberwise_eq_card_filter Qsub D (fun q => q.1.1 - q.1.2)).trans (by
        rw [Finset.filter_true_of_mem]
        intro q hq
        simp only [Qsub, Finset.mem_filter, Finset.mem_product] at hq
        rw [hD_eq]
        exact Finset.mem_image_of_mem _ hq.1.1)
    rw [← hfib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hset : Qsub.filter (fun q => q.1.1 - q.1.2 = d) =
        (P.filter (fun p => p.1 - p.2 = d)) ×ˢ (P.filter (fun p => p.1 - p.2 = d)) := by
      ext q
      simp only [Qsub, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hd⟩
        exact ⟨⟨h1, hd⟩, ⟨h2, heq.symm.trans hd⟩⟩
      · rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
        exact ⟨⟨⟨h1, h2⟩, hd1.trans hd2.symm⟩, hd1⟩
    rw [hset, Finset.card_product, pow_two]
  have hE_eq_nat : ∑ s ∈ S, rp s ^ 2 = ∑ d ∈ D, rm d ^ 2 := by
    rw [← hQadd_card, hQ_eq, hQsub_card]
    exact Finset.sum_congr rfl fun d _ => by rw [hrm_eq d]
  have hE_eq : ∑ s ∈ S, (rp s : ℝ) ^ 2 = ∑ d ∈ D, (rm d : ℝ) ^ 2 := by
    have hcast : ((∑ s ∈ S, rp s ^ 2 : ℕ) : ℝ) = ((∑ d ∈ D, rm d ^ 2 : ℕ) : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ) hE_eq_nat
    simpa using hcast
  have hsum_rp_nat : ∑ s ∈ S, rp s = A.card * A.card := by
    have hfib : ∑ s ∈ S, rp s = P.card :=
      (Finset.sum_card_fiberwise_eq_card_filter P S (fun p => p.1 + p.2)).trans (by
        rw [Finset.filter_true_of_mem]
        intro p hp
        rw [hS_eq]
        exact Finset.mem_image_of_mem _ hp)
    rw [hfib]
    exact Finset.card_product A A
  have hsum_rp : ∑ s ∈ S, (rp s : ℝ) = (A.card : ℝ) ^ 2 := by
    have hcast : ((∑ s ∈ S, rp s : ℕ) : ℝ) = ((A.card * A.card : ℕ) : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ) hsum_rp_nat
    simpa [pow_two] using hcast
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (rp s : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum_rp, hE_eq] at hcs
  have hA4 : (c1 * X / Real.log X) ^ 4 ≤ (A.card : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hA_lb 4
  have hA4_le : (A.card : ℝ) ^ 4 ≤ (S.card : ℝ) * (C2 * X ^ 3 / (Real.log X) ^ 4) := by
    have hsq : ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ 4 := by ring
    rw [← hsq]
    exact hcs.trans (mul_le_mul_of_nonneg_left hE_ub (Nat.cast_nonneg _))
  have hstep : (c1 * X / Real.log X) ^ 4 ≤ (S.card : ℝ) * (C2 * X ^ 3 / (Real.log X) ^ 4) :=
    hA4.trans hA4_le
  have hfac : 0 < C2 * X ^ 3 / (Real.log X) ^ 4 := by positivity
  have hrew : (c1 * X / Real.log X) ^ 4 =
      (c1 ^ 4 / C2) * X * (C2 * X ^ 3 / (Real.log X) ^ 4) := by
    field_simp
  rw [hrew] at hstep
  exact le_of_mul_le_mul_right hstep hfac
