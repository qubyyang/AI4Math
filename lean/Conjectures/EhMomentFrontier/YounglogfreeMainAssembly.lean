import Mathlib

open MeasureTheory

theorem Conjectures.EhMomentFrontier.YounglogfreeMainAssembly : (∀ (n k : ℕ) (y w : Fin n → ℝ) (Q T N K A C Δ : ℝ) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ),
  0 < T → 0 < Q → 0 < A → 0 < K → 0 < N → 0 ≤ C →
  MeasureTheory.Integrable f →
  (Δ ≤ 8 * Real.pi * (k.totient : ℝ) * (T ^ 2 * (∫ z, f z))) →
  (∀ z : ℝ,
    let D : ℝ := N / (8 * A ^ 2 * K * T)
    let b : ℝ := 1 / (8 * D)
    let win : ℝ := ∑ i : Fin n, if |y i - z| ≤ 1 / (2 * T) then w i else 0
    MeasureTheory.IntegrableOn (g z) (Set.Icc (-b) b) ∧
    (∀ t ∈ Set.Icc (-b) b, (f z / Q) / 4 ≤ g z t) ∧
    ((∫ t in Set.Icc (-b) b, g z t) ≤ b * C * (Q + A ^ 2 / (Q * b)) * win)) →
  Δ ≤ 16 * Real.pi * C * (k.totient : ℝ) * (Q ^ 2 * T + N / K) * (∑ i : Fin n, w i)) := by
  intro n k y w Q T N K A C Δ f g hT hQ hA hK hN hC hf hΔ hlocal
  let b : ℝ := 1 / (8 * (N / (8 * A ^ 2 * K * T)))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbform : b = A ^ 2 * K * T / N := by
    dsimp [b]
    field_simp [hA.ne', hK.ne', hT.ne', hN.ne'] <;> ring
  have hscale : Q * (Q + A ^ 2 / (Q * b)) = Q ^ 2 + N / (K * T) := by
    rw [hbform]
    field_simp [hQ.ne', hA.ne', hK.ne', hT.ne', hN.ne'] <;> ring
  let r : ℝ := 1 / (2 * T)
  have hr : 0 < r := by dsimp [r]; positivity
  let s (i : Fin n) := Set.Icc (y i - r) (y i + r)
  let u (i : Fin n) : ℝ → ℝ := (s i).indicator (fun _ => w i)
  let W (z : ℝ) : ℝ := ∑ i : Fin n, u i z
  have hw (z : ℝ) : W z = ∑ i : Fin n, if |y i - z| ≤ r then w i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have he : z ∈ s i ↔ |y i - z| ≤ r := by
      change (y i - r ≤ z ∧ z ≤ y i + r) ↔ _
      rw [abs_le]
      constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
    simp only [u, Set.indicator_apply, he]
  let L : ℝ := 2 * C * (Q ^ 2 + N / (K * T))
  have hpoint (z : ℝ) : f z ≤ L * W z := by
    obtain ⟨hgi, hlo, hhi⟩ := hlocal z
    have hlower :
        (b - (-b)) * ((f z / Q) / 4) ≤ ∫ t in Set.Icc (-b) b, g z t := by
      have hmon := setIntegral_mono_on
        (f := fun _ : ℝ => (f z / Q) / 4)
        (integrableOn_const (s := Set.Icc (-b) b) measure_Icc_lt_top.ne)
        hgi measurableSet_Icc hlo
      simpa only [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -b ≤ b),
        smul_eq_mul] using hmon
    have hupper :
        (∫ t in Set.Icc (-b) b, g z t) ≤ b * C * (Q + A ^ 2 / (Q * b)) * W z := by
      rw [hw]
      exact hhi
    refine le_of_mul_le_mul_left ?_ hb
    calc
      b * f z = (2 * Q) * ((b - (-b)) * ((f z / Q) / 4)) := by
        field_simp [hQ.ne'] <;> ring
      _ ≤ (2 * Q) * (b * C * (Q + A ^ 2 / (Q * b)) * W z) :=
        mul_le_mul_of_nonneg_left (hlower.trans hupper) (by positivity)
      _ = b * (L * W z) := by
        dsimp only [L]
        rw [← hscale]
        ring
  have hui (i : Fin n) : Integrable (u i) := by
    exact (integrable_indicator_iff (show MeasurableSet (s i) from measurableSet_Icc)).2
      (integrableOn_const (show volume (s i) ≠ ⊤ from measure_Icc_lt_top.ne))
  have hWi : Integrable W := integrable_finsetSum Finset.univ (fun i _ => hui i)
  have hu (i : Fin n) : (∫ z, u i z) = (1 / T) * w i := by
    have hs : y i - r ≤ y i + r := by linarith
    change (∫ z, (s i).indicator (fun _ => w i) z) = _
    rw [integral_indicator_const (w i) (show MeasurableSet (s i) from measurableSet_Icc)]
    rw [smul_eq_mul, Real.volume_real_Icc_of_le hs]
    have hlength : y i + r - (y i - r) = 1 / T := by
      dsimp [r]
      field_simp [hT.ne'] <;> ring
    rw [hlength]
  have hW : (∫ z, W z) = (1 / T) * ∑ i : Fin n, w i := by
    change (∫ z, ∑ i : Fin n, u i z) = _
    rw [integral_finsetSum Finset.univ (fun i _ => hui i), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hu i)
  have hint : (∫ z, f z) ≤ L * ((1 / T) * ∑ i : Fin n, w i) := by
    simpa only [integral_const_mul, hW] using integral_mono hf (hWi.const_mul L) hpoint
  calc
    Δ ≤ 8 * Real.pi * (k.totient : ℝ) * (T ^ 2 * (∫ z, f z)) := hΔ
    _ ≤ 8 * Real.pi * (k.totient : ℝ) *
        (T ^ 2 * (L * ((1 / T) * ∑ i : Fin n, w i))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hint (sq_nonneg T)) (by positivity)
    _ = _ := by
      dsimp only [L]
      field_simp [hT.ne', hK.ne'] <;> ring
