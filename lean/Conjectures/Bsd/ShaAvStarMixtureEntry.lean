import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory

theorem Conjectures.Bsd.ShaAvStarMixtureEntry : (((∀ {S X : Type} [Fintype S] (k : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k L t → ∀ x, |t x| ≤ ((2 : ℚ) ^ k) ^ Fintype.card S) ∧ (∀ {S X : Type} [Fintype S] (k : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k L t → ∀ x, ∃ a : ℤ, t x * ((2 : ℚ) ^ k) ^ Fintype.card S = a) ∧ (∀ {S X : Type} [Fintype S] (k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L t → ∀ x, |t x| ≤ (2 : ℚ) ^ r * ((2 : ℚ) ^ k) ^ Fintype.card S) ∧ (∀ {S X : Type} [Fintype S] (k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L t → ∀ x, ∃ a : ℤ, t x * ((2 : ℚ) ^ k) ^ Fintype.card S = a) ∧ (∀ {S X Y : Type} [Fintype S] (b k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L t N u → ∃ f : X × Y → ℚ, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r (L.prod N) f ∧ (∀ x, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error b (t x - Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.applyK f u x)) ∧ ∀ p, |f p| ≤ (2 : ℚ) ^ r * ((2 : ℚ) ^ k) ^ Fintype.card S ∧ ∃ a : ℤ, f p * ((2 : ℚ) ^ k) ^ Fintype.card S = a))) := by
  classical
  have pureEntry {S X : Type} [Fintype S] (k : ℕ)
      (L : Transcendence.Tensor.Layout S X) (t : X → ℚ)
      (ht : RankCircuits.Modular.Pure k L t) (x : X) :
      |t x| ≤ ((2 : ℚ) ^ k) ^ Fintype.card S ∧
      ∃ a : ℤ, t x * ((2 : ℚ) ^ k) ^ Fintype.card S = a := by
    obtain ⟨f, _, hs, heq⟩ := ht
    rw [heq x, finprod_eq_prod_of_fintype]
    constructor
    · rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _s : S, (2 : ℚ) ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun s _ => (hs s x).1)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    · choose a ha using fun s : S => (hs s x).2
      refine ⟨∏ s, a s, ?_⟩
      rw [Int.cast_prod]
      calc
        _ = ∏ s, f s x * (2 : ℚ) ^ k := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        _ = _ := Finset.prod_congr rfl (fun s _ => ha s)
  have mixtureEntry {S X : Type} [Fintype S] (k r : ℕ)
      (L : Transcendence.Tensor.Layout S X) (t : X → ℚ)
      (ht : RankCircuits.Modular.Mixture k r L t) (x : X) :
      |t x| ≤ (2 : ℚ) ^ r * ((2 : ℚ) ^ k) ^ Fintype.card S ∧
      ∃ a : ℤ, t x * ((2 : ℚ) ^ k) ^ Fintype.card S = a := by
    obtain ⟨I, instI, z, hcard, hz, heq⟩ := ht
    have entries := fun i : I => pureEntry k L (z i) (hz i) x
    rw [heq x]
    constructor
    · have hc : (Fintype.card I : ℚ) ≤ (2 : ℚ) ^ r := by exact_mod_cast hcard
      calc
        _ ≤ ∑ i, |z i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : I, ((2 : ℚ) ^ k) ^ Fintype.card S :=
          Finset.sum_le_sum (fun i _ => (entries i).1)
        _ = (Fintype.card I : ℚ) * ((2 : ℚ) ^ k) ^ Fintype.card S := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    · choose a ha using fun i : I => (entries i).2
      refine ⟨∑ i, a i, ?_⟩
      rw [Finset.sum_mul, Int.cast_sum]
      exact Finset.sum_congr rfl (fun i _ => ha i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S X instS k L t ht x
    exact (pureEntry k L t ht x).1
  · intro S X instS k L t ht x
    exact (pureEntry k L t ht x).2
  · intro S X instS k r L t ht x
    exact (mixtureEntry k r L t ht x).1
  · intro S X instS k r L t ht x
    exact (mixtureEntry k r L t ht x).2
  · intro S X Y instS b k r L t N u h
    obtain ⟨f, hf, herr⟩ := h
    exact ⟨f, hf, herr, mixtureEntry k r (L.prod N) f hf⟩
