import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

theorem Conjectures.Bsd.UpperAsmCoreAirportV1 : (Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreAirportProp) := by
  intro P _ r charge hcharge
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have scale (x : ℝ) (hx : 0 ≤ x) : x ≤ (2 : ℝ) ^ r * x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hx
  exact ⟨hpow, fun p => scale (charge p) (hcharge p),
    scale (∑ p : P, charge p) (Finset.sum_nonneg fun p _ => hcharge p)⟩
