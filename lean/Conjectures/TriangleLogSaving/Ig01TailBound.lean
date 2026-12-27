import Mathlib

theorem Conjectures.TriangleLogSaving.Ig01TailBound : (let d : (ℕ → Bool) → ℕ → ℕ := fun P n => if n = 0 then 0 else ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f => (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧ ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let law := fun (P : ℕ → Bool) (θ C : ℝ) => 0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ
∀ (P : ℕ → Bool) (θ C β : ℝ) (m : ℕ), law P θ C → 1/2 < β → β < 1 → 2 ≤ m → MeasureTheory.IntegrableOn (fun x => (A P x-x)*x^(-β-1)) (Set.Ici (m:ℝ)) ∧ |∫ x in Set.Ici (m:ℝ), (A P x-x)*x^(-β-1)| ≤ C*(m:ℝ)^(θ-β)/(β-θ)) := by
  intro d A law P θ C β m hlaw hβ1 hβ2 hm
  rcases hlaw with ⟨hθ1, hθ2, hC, hbound⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hθβ : θ - β < 0 := by linarith
  have hexp : θ - β - 1 < -1 := by linarith
  have hA_mono : Monotone (A P) := by
    intro x y hxy
    dsimp [A]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)
    · intro n _ _
      positivity
  have hf_meas : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => (A P x - x) * x ^ (-β - 1))
      (MeasureTheory.volume.restrict (Set.Ici (m : ℝ))) := by
    refine ((hA_mono.measurable.sub measurable_id).mul ?_).aestronglyMeasurable
    exact measurable_id.pow_const (-β - 1)
  have h_rpow_int : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (θ - β - 1)) (Set.Ici (m : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hexp hm_pos).congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  have hg_int : MeasureTheory.IntegrableOn (fun x : ℝ => C * x ^ (θ - β - 1)) (Set.Ici (m : ℝ)) :=
    h_rpow_int.const_mul C
  have h_le : ∀ x ∈ Set.Ici (m : ℝ), ‖(A P x - x) * x ^ (-β - 1)‖ ≤ C * x ^ (θ - β - 1) := by
    intro x hx
    have hx_ge1 : 1 ≤ x := le_trans hm_ge1 hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    calc |A P x - x| * x ^ (-β - 1)
        ≤ (C * x ^ θ) * x ^ (-β - 1) := mul_le_mul_of_nonneg_right (hbound x hx_ge1) (Real.rpow_nonneg hx_pos.le _)
      _ = C * (x ^ θ * x ^ (-β - 1)) := by ring
      _ = C * x ^ (θ + (-β - 1)) := by rw [← Real.rpow_add hx_pos]
      _ = C * x ^ (θ - β - 1) := by ring_nf
  have hf_int : MeasureTheory.IntegrableOn (fun x : ℝ => (A P x - x) * x ^ (-β - 1)) (Set.Ici (m : ℝ)) := by
    refine hg_int.mono' hf_meas ?_
    exact (MeasureTheory.ae_restrict_mem measurableSet_Ici).mono h_le
  refine ⟨hf_int, ?_⟩
  calc |∫ x in Set.Ici (m : ℝ), (A P x - x) * x ^ (-β - 1)|
      ≤ ∫ x in Set.Ici (m : ℝ), |(A P x - x) * x ^ (-β - 1)| := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.Ici (m : ℝ), C * x ^ (θ - β - 1) := by
        refine MeasureTheory.setIntegral_mono_on hf_int.abs hg_int measurableSet_Ici ?_
        intro x hx
        simpa [Real.norm_eq_abs] using h_le x hx
    _ = C * ∫ x in Set.Ici (m : ℝ), x ^ (θ - β - 1) := MeasureTheory.integral_const_mul C _
    _ = C * ∫ x in Set.Ioi (m : ℝ), x ^ (θ - β - 1) := by
        rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    _ = C * (-(m : ℝ) ^ (θ - β - 1 + 1) / (θ - β - 1 + 1)) := by
        rw [integral_Ioi_rpow_of_lt hexp hm_pos]
    _ = C * (m : ℝ) ^ (θ - β) / (β - θ) := by
        have h1 : θ - β - 1 + 1 = θ - β := by ring
        rw [h1]
        have hne : θ - β ≠ 0 := ne_of_lt hθβ
        have hne' : β - θ ≠ 0 := by linarith
        field_simp
        ring
