import Mathlib

/-- Conditional coefficient reduction for C3 generic temperedness in
`04-temperedness/paper.md` of the function-field Ramanujan and reciprocity
manuscript (revision `9eae387a1d9a97f76bf88f0f92381f17e39277b2`, line 319).
The hypothesis supplies a determinant defect from a failure of `MemLp`.
The inverse Frobenius powers then give unbounded compressed determinants,
contradicting compactness of the closure of the Weil image. -/
theorem Conjectures.GeneralizedRamanujan.LocalCoefficientCriterion : (by
  classical
  exact ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (W : Type) [Group W] (ρ : W →* H) (A J : Type) [MeasurableSpace A] (μ : MeasureTheory.Measure A) (c : J → A → ℂ) , (∀ k (ε : ℝ), 0 < ε → ¬ MeasureTheory.MemLp (c k) (ENNReal.ofReal (2 + ε)) μ → ∃ (F : W) (n r : ℕ) (A : H →* Matrix (Fin n) (Fin n) ℂ) (i : Matrix (Fin n) (Fin r) ℂ) (p : Matrix (Fin r) (Fin n) ℂ) (D : Multiplicative ℤ →* Matrix (Fin r) (Fin r) ℂ), Continuous A ∧ p * i = 1 ∧ A (ρ F) * i = i * D (Multiplicative.ofAdd 1) ∧ (D (Multiplicative.ofAdd 1)).det ≠ 0 ∧ ‖(D (Multiplicative.ofAdd 1)).det‖ < 1) → IsCompact (closure (Set.range ρ)) → ∀ k (ε : ℝ), 0 < ε → MeasureTheory.MemLp (c k) (ENNReal.ofReal (2 + ε)) μ) := by
  classical
  intro H _ _ _ _ W _ ρ A J _ μ c hdefect hcompact k ε hε
  by_contra hfail
  obtain ⟨F, n, r, B, i, p, D, hB, hpi, hinter, _hne, hsmall⟩ :=
    hdefect k ε hε hfail
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  let M : W →* Matrix (Fin n) (Fin n) ℂ := B.comp ρ
  have hinter' : M F * i = i * D g := hinter
  have hM : M (F⁻¹) * M F = 1 := by
    rw [← M.map_mul, inv_mul_cancel, M.map_one]
  have hD : D g * D (g⁻¹) = 1 := by
    rw [← D.map_mul, mul_inv_cancel, D.map_one]
  have hinv : M (F⁻¹) * i = i * D (g⁻¹) := by
    calc
      M (F⁻¹) * i = M (F⁻¹) * (i * (D g * D (g⁻¹))) := by
        rw [hD, Matrix.mul_one]
      _ = M (F⁻¹) * ((i * D g) * D (g⁻¹)) := by
        rw [Matrix.mul_assoc i]
      _ = M (F⁻¹) * ((M F * i) * D (g⁻¹)) := by rw [← hinter']
      _ = ((M (F⁻¹) * M F) * i) * D (g⁻¹) := by
        rw [Matrix.mul_assoc (M (F⁻¹)) (M F), Matrix.mul_assoc (M (F⁻¹)) (M F * i)]
      _ = i * D (g⁻¹) := by rw [hM, Matrix.one_mul]
  have hpowers (m : ℕ) : M ((F⁻¹) ^ m) * i = i * (D (g⁻¹)) ^ m := by
    induction m with
    | zero => simp only [pow_zero, map_one, Matrix.one_mul, Matrix.mul_one]
    | succ m ih =>
      simp only [pow_succ', map_mul]
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hinv, Matrix.mul_assoc]
  have hnorm : ‖(D g).det‖ * ‖(D (g⁻¹)).det‖ = 1 := by
    rw [← Complex.norm_mul, ← Matrix.det_mul, hD, Matrix.det_one, norm_one]
  have hlarge : 1 < ‖(D (g⁻¹)).det‖ :=
    one_lt_of_lt_mul_left₀ (norm_nonneg _) (hnorm.symm ▸ hsmall)
  let f : H → ℝ := fun x => ‖(p * (B x * i)).det‖
  have hf : Continuous f :=
    (continuous_const.matrix_mul (hB.matrix_mul continuous_const)).matrix_det.norm
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image hf.continuousOn
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hlarge
  have hmem : f (ρ ((F⁻¹) ^ m)) ∈ f '' closure (Set.range ρ) :=
    ⟨ρ ((F⁻¹) ^ m), subset_closure ⟨(F⁻¹) ^ m, rfl⟩, rfl⟩
  have hcompression : p * (M ((F⁻¹) ^ m) * i) = (D (g⁻¹)) ^ m := by
    rw [hpowers, ← Matrix.mul_assoc, hpi, Matrix.one_mul]
  have hvalue : f (ρ ((F⁻¹) ^ m)) = ‖(D (g⁻¹)).det‖ ^ m := by
    change ‖(p * (M ((F⁻¹) ^ m) * i)).det‖ = _
    rw [hcompression, Matrix.det_pow, Complex.norm_pow]
  exact (not_lt_of_ge (hC hmem)) (hvalue.symm ▸ hm)
