import Mathlib.NumberTheory.Zsqrtd.Basic

theorem Conjectures.Goldbach.AntParamZsqrtdEvenDParityLaw : (by
  classical
  exact ∀ (k : ℤ) (z w : Zsqrtd (2 * k)),
    (z.norm % 2 = 0 ↔ z.re % 2 = 0) ∧
    (z.norm % 2 ≠ 0 → w.norm % 2 ≠ 0 → (z + w).re % 2 = 0)) := by
  intro k z w
  have norm_mod_two (x : Zsqrtd (2 * k)) : x.norm % 2 = x.re % 2 := by
    rw [Zsqrtd.norm_def, ← pow_two, mul_assoc 2 k x.im, mul_assoc 2 (k * x.im) x.im,
      Int.sub_emod, Int.sq_emod_two]
    omega
  rw [norm_mod_two z, norm_mod_two w, Zsqrtd.re_add]
  refine ⟨Iff.rfl, ?_⟩
  intro hz hw
  exact Classical.byContradiction (by omega)
