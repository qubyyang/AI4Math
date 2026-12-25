import Mathlib
import Conjectures.Bsd.ClosureShaFaithfulV3

open Conjectures.Bsd.ShaFaithfulV3

theorem Conjectures.Cuts.Refute692898810d69e8d2783c6428 : ¬ (Conjectures.Bsd.ShaFaithfulV3.PadsTheory ∧ Conjectures.Bsd.ShaFaithfulV3.Seed.ApproxTheory ∧ Conjectures.Bsd.ShaFaithfulV3.Spec.WideTheory) := by
  intro h
  letI : PadsTheory := h.1
  letI : Pads := PadsTheory.pads
  letI : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ (⊥ : Amb)
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hu : Unram (⊥ : Amb) p := by
    unfold Unram
    rw [NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℂ),
      Rat.numberField_discr]
    norm_num [p]
  obtain ⟨e⟩ := Pads.nonempty_pad p
  have hz := Pads.local_unram (⊥ : Amb) p e hu
  change Real.log (p.val : ℝ) = 0 at hz
  exact (Real.log_pos (show 1 < (p.val : ℝ) by norm_num [p])).ne' hz
