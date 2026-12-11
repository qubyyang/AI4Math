import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma ruzsa_core (A B C : Finset ℤ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (htri : (((A.biUnion (fun x => C.image (fun y => x - y))).card : ℝ) * (B.card : ℝ) ≤
      ((A.biUnion (fun x => B.image (fun y => x - y))).card : ℝ) *
      ((B.biUnion (fun x => C.image (fun y => x - y))).card : ℝ))) :
    let diff (X Y : Finset ℤ) : Finset ℤ := X.biUnion (fun x => Y.image (fun y => x - y));
    let dR (X Y : Finset ℤ) : ℝ :=
      Real.log (((diff X Y).card : ℝ) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)));
    dR A B = dR B A ∧ 0 ≤ dR A B ∧ dR A C ≤ dR A B + dR B C := by
  intro diff dR
  have hcard_symm : (diff A B).card = (diff B A).card := by
    have heq : diff B A = (diff A B).image Neg.neg := by
      ext z
      simp only [diff, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨b, hb, a, ha, rfl⟩
        exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
      · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, a, ha, by ring⟩
    rw [heq]
    exact (Finset.card_image_of_injective _ neg_injective).symm
  have hcard_ge_left : ∀ X Y : Finset ℤ, Y.Nonempty → X.card ≤ (diff X Y).card := by
    intro X Y ⟨y, hy⟩
    have hsub : X.image (fun x => x - y) ⊆ diff X Y := by
      intro z hz
      simp only [Finset.mem_image, diff, Finset.mem_biUnion] at hz ⊢
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, hx, y, hy, rfl⟩
    have hinj : Function.Injective (fun x : ℤ => x - y) := fun x₁ x₂ h => by linarith
    calc X.card = (X.image (fun x => x - y)).card := (Finset.card_image_of_injective X hinj).symm
      _ ≤ (diff X Y).card := Finset.card_le_card hsub
  have hcard_ge_right : ∀ X Y : Finset ℤ, X.Nonempty → Y.card ≤ (diff X Y).card := by
    intro X Y ⟨x, hx⟩
    have hsub : Y.image (fun y => x - y) ⊆ diff X Y := by
      intro z hz
      simp only [Finset.mem_image, diff, Finset.mem_biUnion] at hz ⊢
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨x, hx, y, hy, rfl⟩
    have hinj : Function.Injective (fun y : ℤ => x - y) := fun y₁ y₂ h => by linarith
    calc Y.card = (Y.image (fun y => x - y)).card := (Finset.card_image_of_injective Y hinj).symm
      _ ≤ (diff X Y).card := Finset.card_le_card hsub
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.2 hB.card_pos
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.2 hC.card_pos
  have hAB_pos : (0 : ℝ) < ((diff A B).card : ℝ) :=
    lt_of_lt_of_le hA_pos (Nat.cast_le.2 (hcard_ge_left A B hB))
  have hBC_pos : (0 : ℝ) < ((diff B C).card : ℝ) :=
    lt_of_lt_of_le hB_pos (Nat.cast_le.2 (hcard_ge_left B C hC))
  have hAC_pos : (0 : ℝ) < ((diff A C).card : ℝ) :=
    lt_of_lt_of_le hA_pos (Nat.cast_le.2 (hcard_ge_left A C hC))
  have hsymm : dR A B = dR B A := by
    dsimp only [dR]
    rw [hcard_symm, mul_comm (A.card : ℝ) (B.card : ℝ)]
  have hnonneg : 0 ≤ dR A B := by
    dsimp only [dR]
    apply Real.log_nonneg
    rw [one_le_div (Real.sqrt_pos.2 (mul_pos hA_pos hB_pos))]
    have h1 : (A.card : ℝ) ≤ ((diff A B).card : ℝ) := Nat.cast_le.2 (hcard_ge_left A B hB)
    have h2 : (B.card : ℝ) ≤ ((diff A B).card : ℝ) := Nat.cast_le.2 (hcard_ge_right A B hA)
    have hsq : (A.card : ℝ) * (B.card : ℝ) ≤ ((diff A B).card : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt ((A.card : ℝ) * (B.card : ℝ))
        ≤ Real.sqrt (((diff A B).card : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ((diff A B).card : ℝ) := Real.sqrt_sq hAB_pos.le
  refine ⟨hsymm, hnonneg, ?_⟩
  dsimp only [dR]
  have hsAB : 0 < Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := Real.sqrt_pos.2 (mul_pos hA_pos hB_pos)
  have hsBC : 0 < Real.sqrt ((B.card : ℝ) * (C.card : ℝ)) := Real.sqrt_pos.2 (mul_pos hB_pos hC_pos)
  have hsAC : 0 < Real.sqrt ((A.card : ℝ) * (C.card : ℝ)) := Real.sqrt_pos.2 (mul_pos hA_pos hC_pos)
  rw [← Real.log_mul (div_pos hAB_pos hsAB).ne' (div_pos hBC_pos hsBC).ne']
  refine Real.log_le_log (div_pos hAC_pos hsAC) ?_
  have hsqrt_prod :
      Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) * Real.sqrt ((B.card : ℝ) * (C.card : ℝ)) =
      (B.card : ℝ) * Real.sqrt ((A.card : ℝ) * (C.card : ℝ)) := by
    rw [← Real.sqrt_mul (mul_pos hA_pos hB_pos).le]
    have hEq : (A.card : ℝ) * (B.card : ℝ) * ((B.card : ℝ) * (C.card : ℝ)) =
        (B.card : ℝ) ^ 2 * ((A.card : ℝ) * (C.card : ℝ)) := by ring
    rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB_pos.le]
  have hrhs :
      (((diff A B).card : ℝ) / Real.sqrt ((A.card : ℝ) * (B.card : ℝ))) *
      (((diff B C).card : ℝ) / Real.sqrt ((B.card : ℝ) * (C.card : ℝ))) =
      (((diff A B).card : ℝ) * ((diff B C).card : ℝ)) /
        ((B.card : ℝ) * Real.sqrt ((A.card : ℝ) * (C.card : ℝ))) := by
    rw [div_mul_div_comm, hsqrt_prod]
  rw [hrhs, div_le_div_iff₀ hsAC (mul_pos hB_pos hsAC)]
  nlinarith

theorem Conjectures.Goldbach.SynthB47RuzsaDistanceSymmetryAndTriangle : (letI := Classical.propDecidable;
∀ (A B C : Finset ℤ),
  A.Nonempty → B.Nonempty → C.Nonempty →
  let diff (X Y : Finset ℤ) : Finset ℤ := X.biUnion (fun x => Y.image (fun y => x - y));
  let dR (X Y : Finset ℤ) : ℝ := Real.log (((diff X Y).card : ℝ) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)));
  (((diff A C).card : ℝ) * (B.card : ℝ) ≤ ((diff A B).card : ℝ) * ((diff B C).card : ℝ)) →
  dR A B = dR B A ∧ 0 ≤ dR A B ∧ dR A C ≤ dR A B + dR B C) := by
  intro A B C hA hB hC diff dR htri
  have hdiff_eq : ∀ X Y : Finset ℤ,
      diff X Y = X.biUnion (fun x => Y.image (fun y => x - y)) := by
    intro X Y; ext z; simp [diff]
  have hdR_eq : ∀ X Y : Finset ℤ,
      dR X Y = Real.log (((X.biUnion (fun x => Y.image (fun y => x - y))).card : ℝ) /
        Real.sqrt ((X.card : ℝ) * (Y.card : ℝ))) := by
    intro X Y; dsimp only [dR]; rw [hdiff_eq]
  rw [hdiff_eq A C, hdiff_eq A B, hdiff_eq B C] at htri
  rw [hdR_eq A B, hdR_eq B A, hdR_eq A C, hdR_eq B C]
  exact ruzsa_core A B C hA hB hC htri
