import Mathlib
import Conjectures.Bsd.ClosureHwLegalSpanKernelSupport

open MeasureTheory
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

private lemma step_eq_of_fields {J : Type} (a b : Step J)
    (hq : a.q = b.q) (hl : a.low = b.low) (hh : a.high = b.high) : a = b := by
  cases a
  cases b
  congr

private lemma step_endpoint_bound {J E : Type} [Fintype J]
    (slot : J → Strip) (T : Finset E) (M : E → Set ℝ)
    (hd : Set.PairwiseDisjoint (↑T : Set E) M)
    (hm : ∀ a, MeasurableSet (M a)) (hf : ∀ a, volume (M a) ≠ ⊤)
    (g : E → J) (d : ℝ) (hsub : ∀ a ∈ T, ∀ x ∈ M a, x + d ∈ (slot (g a)).band)
    (c : J → ℝ) :
    (∑ a ∈ T, c (g a) ^ 2 * (volume (M a)).toReal) ≤
      ∑ j, c j ^ 2 * (slot j).ℓ := by
  classical
  rw [← Finset.sum_fiberwise T g (fun a => c (g a) ^ 2 * (volume (M a)).toReal)]
  refine Finset.sum_le_sum fun j _ => ?_
  let F := T.filter (fun a => g a = j)
  have hdis : Set.PairwiseDisjoint (↑F : Set E) M := by
    intro a ha b hb hab
    exact hd (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hu := measureReal_biUnion_finset (μ := volume) hdis
    (fun a _ => hm a) (fun a _ => hf a)
  simp only [measureReal_def] at hu
  have hinc : (⋃ a ∈ F, M a) ⊆ (fun x : ℝ => x + d) ⁻¹' (slot j).band := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hat, haj⟩ := Finset.mem_filter.mp ha
    rw [← haj]
    exact hsub a hat x hxa
  have hv := measure_mono (μ := volume) hinc
  rw [measure_preimage_add_right] at hv
  have hfin : volume (slot j).band ≠ ⊤ := by
    rw [Strip.band, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  calc
    _ = c j ^ 2 * ∑ a ∈ F, (volume (M a)).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ ≤ c j ^ 2 * (slot j).ℓ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← hu, ← ClosureHwLegalSpanKernelSupportAux.band_volume_toReal]
      exact ENNReal.toReal_mono hfin hv

theorem Conjectures.Bsd.ClosureHwStepAggregationCauchy : ((∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (S : Set Nat.Primes), L.Legal S → ∀ q0 : Conjectures.Bsd.SeedTests.Window.PPIdx, (∑ a ∈ Finset.univ.filter (fun a => (L.step a).q = q0), Conjectures.Bsd.SeedTests.Window.weight q0 * MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot (L.step a).low).bankAt x * (L.slot (L.step a).high).bankAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q)))) ≤ Conjectures.Bsd.SeedTests.Window.weight q0 * (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ) ∧ (∑ a ∈ Finset.univ.filter (fun a => (L.step a).q = q0), Conjectures.Bsd.SeedTests.Window.weight q0 * MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))) ≤ Conjectures.Bsd.SeedTests.Window.weight q0 * (∑ j, (L.slot j).m ^ 2 * (L.slot j).ℓ) ∧ (∑ a ∈ Finset.univ.filter (fun a => (L.step a).q = q0), ((L.slot (L.step a).low).m * (L.slot (L.step a).low).b) * ((L.slot (L.step a).high).m * (L.slot (L.step a).high).b) * (MeasureTheory.volume ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)).toReal) ≤ (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ))) := by
  intro I E _ _ L S hL q0
  classical
  let T := Finset.univ.filter (fun a => (L.step a).q = q0)
  let lo := fun a => (L.step a).low
  let hi := fun a => (L.step a).high
  let M := fun a => (L.slot (lo a)).meet (L.slot (hi a)) (L.step a).q
  have hq : ∀ a ∈ T, (L.step a).q = q0 := fun _ ha => (Finset.mem_filter.mp ha).2
  have hhi : ∀ a ∈ T, ∀ x ∈ M a, x + shift q0 ∈ (L.slot (hi a)).band := by
    intro a ha x hx
    rw [← hq a ha]
    exact hx.2
  have hlo : ∀ a ∈ T, ∀ x ∈ M a, x + 0 ∈ (L.slot (lo a)).band := by
    intro a _ x hx
    rw [add_zero]
    exact hx.1
  have hd : Set.PairwiseDisjoint (↑T : Set E) M := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    apply hab
    apply hL.injective
    exact step_eq_of_fields _ _ ((hq a ha).trans (hq b hb).symm)
      (hL.separate (lo a) (lo b) x hxa.1 hxb.1)
      (hL.separate (hi a) (hi b) _ (hhi a ha x hxa) (hhi b hb x hxb))
  have hm : ∀ a, MeasurableSet (M a) := by
    intro a
    unfold M
    rw [ClosureHwMeetKernelExactAux.meet_eq_Ioc]
    exact measurableSet_Ioc
  have hf : ∀ a, volume (M a) ≠ ⊤ := by
    intro a
    unfold M
    rw [ClosureHwMeetKernelExactAux.meet_eq_Ioc, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have bound (c : I × Bool → ℝ) :
      (∑ a ∈ T, c (lo a) * c (hi a) * (volume (M a)).toReal) ≤
        ∑ j, c j ^ 2 * (L.slot j).ℓ := by
    have hl := step_endpoint_bound L.slot T M hd hm hf lo 0 hlo c
    have hh := step_endpoint_bound L.slot T M hd hm hf hi (shift q0) hhi c
    have hsum := add_le_add hl hh
    rw [← Finset.sum_add_distrib] at hsum
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
    rw [Finset.mul_sum, two_mul (∑ j, c j ^ 2 * (L.slot j).ℓ)]
    refine le_trans (Finset.sum_le_sum ?_) hsum
    intro a _
    rw [← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    nlinarith only [sq_nonneg (c (lo a) - c (hi a))]
  have bank := bound (fun j => (L.slot j).m * (L.slot j).b)
  have plain := bound (fun j => (L.slot j).m)
  have hw := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.2 q0).1.le
  have kernel := Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1
  refine ⟨?_, ?_, bank⟩
  · rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hw
    refine le_trans (Finset.sum_le_sum ?_) bank
    intro a _
    have hk := (kernel (L.slot (lo a)) (L.slot (hi a)) (L.step a).q).1
    rw [mul_assoc ((L.slot (lo a)).m * (L.slot (lo a)).b)
      (L.slot (hi a)).m (L.slot (hi a)).b] at hk
    exact hk
  · rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hw
    refine le_trans (Finset.sum_le_sum ?_) plain
    intro a _
    exact (kernel (L.slot (lo a)) (L.slot (hi a)) (L.step a).q).2.1
