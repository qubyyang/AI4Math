import Mathlib
import Conjectures.Bsd.ClosureShaFaithfulV3

open Conjectures.Bsd.ShaFaithfulV3

theorem Conjectures.Bsd.ShaV3DescentAndReduceToSeed : ([Conjectures.Bsd.ShaFaithfulV3.PadsTheory] → [Conjectures.Bsd.ShaFaithfulV3.Spec.WideTheory] → Conjectures.Bsd.ShaFaithfulV3.Descent.ReduceToUnboundedTheory ∧ Conjectures.Bsd.ShaFaithfulV3.Spec.ReduceToSeedTheory) := by
  intro _ _
  letI : Pads := PadsTheory.pads
  letI : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ (⊥ : Amb)
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hu : Unram (⊥ : Amb) p := by
    change ¬ (2 : ℤ) ∣ NumberField.discr (⊥ : Amb)
    rw [NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℂ),
      Rat.numberField_discr]
    norm_num
  obtain ⟨e⟩ := Pads.nonempty_pad p
  exact False.elim (p.property.log_ne_zero (Pads.local_unram (⊥ : Amb) p e hu))
