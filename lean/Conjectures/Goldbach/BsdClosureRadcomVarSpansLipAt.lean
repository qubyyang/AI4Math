import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomVarSpansLipAt : (by classical exact ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [PseudoMetricSpace F] {D : Set E} {x : E}, (∀ (y : E) (t : ℝ), y ∈ D → 0 ≤ t → t • y ∈ D) → Submodule.span ℝ D = ⊤ → ∀ {f : E → F} {s : Set E}, s ∈ nhds x → ∀ {c : ℝ}, 0 ≤ c → (∀ y ∈ s, ∀ z ∈ s, z - y ∈ D → dist (f z) (f y) ≤ c * dist z y) → ∃ t ∈ nhds x, ∃ K : NNReal, LipschitzOnWith K f t) := by
  classical
  intro E F _ _ _ _ D x hcone hspan f s hs c hc hstep
  obtain ⟨B, hBD, hspanB, hliB⟩ := exists_linearIndependent ℝ D
  let b : Module.Basis B ℝ E := Module.Basis.mk hliB (by
    rw [Subtype.range_coe, hspanB, hspan])
  have hbD : ∀ i : B, b i ∈ D := fun i => by
    rw [Module.Basis.mk_apply]
    exact hBD i.property
  have hBfin : Finite B := Module.Finite.finite_basis b
  letI : Fintype B := Fintype.ofFinite B
  let L : E ≃L[ℝ] (B → ℝ) := b.equivFun.toContinuousLinearEquiv
  let M : ℝ := ∑ i : B, ‖b i‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  let K0 : ℝ := c * (‖(L : E →L[ℝ] (B → ℝ))‖ * M)
  have hK0_nonneg : 0 ≤ K0 := mul_nonneg hc (mul_nonneg (norm_nonneg _) hM_nonneg)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
  let S : ℝ := 1 + 2 * ‖(L : E →L[ℝ] (B → ℝ))‖ * M
  have hS_pos : 0 < S := by
    have h1 : 0 ≤ 2 * ‖(L : E →L[ℝ] (B → ℝ))‖ * M := by positivity
    linarith
  let δ : ℝ := r / (2 * S)
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  refine ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ_pos, Real.toNNReal K0, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  have hy_norm : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hz_norm : ‖z - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  let a : B → ℝ := L (z - y)
  have ha_le : ∀ i : B, |a i| ≤ ‖(L : E →L[ℝ] (B → ℝ))‖ * dist z y := fun i => by
    calc |a i| = ‖L (z - y) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L (z - y)‖ := norm_le_pi_norm (L (z - y)) i
      _ ≤ ‖(L : E →L[ℝ] (B → ℝ))‖ * ‖z - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(L : E →L[ℝ] (B → ℝ))‖ * dist z y := by rw [dist_eq_norm]
  have hdist_zy : dist z y ≤ 2 * δ := by
    calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ = ‖z - x‖ + ‖y - x‖ := by rw [dist_eq_norm, dist_comm x y, dist_eq_norm]
      _ ≤ δ + δ := by linarith
      _ = 2 * δ := by ring
  have hstep_coord : ∀ (w : E) (i : B), w ∈ s → w + a i • b i ∈ s →
      dist (f (w + a i • b i)) (f w) ≤ c * |a i| * ‖b i‖ := by
    intro w i hw hw'
    by_cases hsign : 0 ≤ a i
    · have hmem : (w + a i • b i) - w ∈ D := by
        have heq : (w + a i • b i) - w = a i • b i := by abel
        rw [heq]
        exact hcone (b i) (a i) (hbD i) hsign
      have h1 := hstep w hw (w + a i • b i) hw' hmem
      have hdn : dist (w + a i • b i) w = |a i| * ‖b i‖ := by
        rw [dist_eq_norm]
        have heq : (w + a i • b i) - w = a i • b i := by abel
        rw [heq, norm_smul, Real.norm_eq_abs]
      rw [hdn] at h1
      linarith
    · have hneg : 0 ≤ -a i := by linarith
      have hmem : w - (w + a i • b i) ∈ D := by
        have heq : w - (w + a i • b i) = (-a i) • b i := by
          rw [neg_smul]
          abel
        rw [heq]
        exact hcone (b i) (-a i) (hbD i) hneg
      have h1 := hstep (w + a i • b i) hw' w hw hmem
      have hdn : dist w (w + a i • b i) = |a i| * ‖b i‖ := by
        rw [dist_comm, dist_eq_norm]
        have heq : (w + a i • b i) - w = a i • b i := by abel
        rw [heq, norm_smul, Real.norm_eq_abs]
      rw [dist_comm, hdn] at h1
      linarith
  have hwalk : ∀ (l : List B) (w : E),
      ‖w - x‖ + (l.map fun i => |a i| * ‖b i‖).sum < r →
      dist (f (w + (l.map fun i => a i • b i).sum)) (f w) ≤
        (l.map fun i => c * |a i| * ‖b i‖).sum := by
    intro l
    induction l with
    | nil =>
      intro w _
      simp
    | cons i rest ih =>
      intro w hbound
      simp only [List.map_cons, List.sum_cons] at hbound ⊢
      have hterm_nonneg : 0 ≤ |a i| * ‖b i‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      have hrest_nonneg : 0 ≤ (rest.map fun j => |a j| * ‖b j‖).sum :=
        List.sum_nonneg (by
          intro t ht
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
          exact mul_nonneg (abs_nonneg _) (norm_nonneg _))
      have hw_s : w ∈ s := hr_sub (by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith)
      let w' : E := w + a i • b i
      have hw'_bound : ‖w' - x‖ ≤ ‖w - x‖ + |a i| * ‖b i‖ := by
        have heq : w' - x = (w - x) + a i • b i := by
          show w + a i • b i - x = (w - x) + a i • b i
          abel
        rw [heq]
        calc ‖(w - x) + a i • b i‖ ≤ ‖w - x‖ + ‖a i • b i‖ := norm_add_le _ _
          _ = ‖w - x‖ + |a i| * ‖b i‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hw'_s : w' ∈ s := hr_sub (by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith)
      have h1 : dist (f w') (f w) ≤ c * |a i| * ‖b i‖ := hstep_coord w i hw_s hw'_s
      have h2 : dist (f (w' + (rest.map fun j => a j • b j).sum)) (f w') ≤
          (rest.map fun j => c * |a j| * ‖b j‖).sum :=
        ih w' (by linarith)
      have hsum_eq : w + (a i • b i + (rest.map fun j => a j • b j).sum) =
          w' + (rest.map fun j => a j • b j).sum := by
        show w + (a i • b i + _) = (w + a i • b i) + _
        abel
      rw [hsum_eq]
      have htri := dist_triangle (f (w' + (rest.map fun j => a j • b j).sum)) (f w') (f w)
      linarith
  let l0 : List B := Finset.univ.toList
  have hl0_sum : (l0.map fun i => a i • b i).sum = z - y := by
    have h1 : (l0.map fun i => a i • b i).sum = ∑ i ∈ Finset.univ, a i • b i := by
      simp [l0]
    rw [h1]
    have hrepr : ∑ i : B, a i • b i = z - y := by
      simpa [a, L] using b.sum_repr (z - y)
    exact hrepr
  have hl0_norm_sum : (l0.map fun i => |a i| * ‖b i‖).sum = ∑ i ∈ Finset.univ, |a i| * ‖b i‖ := by
    simp [l0]
  have hl0_c_sum : (l0.map fun i => c * |a i| * ‖b i‖).sum = ∑ i ∈ Finset.univ, c * |a i| * ‖b i‖ := by
    simp [l0]
  have hsum_le : ∑ i : B, |a i| * ‖b i‖ ≤ ‖(L : E →L[ℝ] (B → ℝ))‖ * dist z y * M := by
    calc ∑ i : B, |a i| * ‖b i‖
        ≤ ∑ i : B, (‖(L : E →L[ℝ] (B → ℝ))‖ * dist z y) * ‖b i‖ :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (ha_le i) (norm_nonneg _))
      _ = ‖(L : E →L[ℝ] (B → ℝ))‖ * dist z y * M := by
          rw [← Finset.mul_sum]
  have htotal_bound : ‖y - x‖ + (l0.map fun i => |a i| * ‖b i‖).sum < r := by
    rw [hl0_norm_sum]
    have hprod_le : ‖(L : E →L[ℝ] (B → ℝ))‖ * dist z y * M ≤
        2 * ‖(L : E →L[ℝ] (B → ℝ))‖ * M * δ := by
      have hnonneg : 0 ≤ ‖(L : E →L[ℝ] (B → ℝ))‖ * M := mul_nonneg (norm_nonneg _) hM_nonneg
      nlinarith
    have hSδ : S * δ = r / 2 := by
      dsimp [δ]
      field_simp [hS_pos.ne']
    have h1 : ‖y - x‖ + 2 * ‖(L : E →L[ℝ] (B → ℝ))‖ * M * δ < S * δ := by
      dsimp [S]
      linarith
    linarith
  have hmain := hwalk l0 y htotal_bound
  have hend : y + (l0.map fun i => a i • b i).sum = z := by
    rw [hl0_sum]
    abel
  rw [hend, hl0_c_sum] at hmain
  have hfinal_sum : ∑ i : B, c * |a i| * ‖b i‖ ≤ K0 * dist z y := by
    have heq : ∑ i : B, c * |a i| * ‖b i‖ = c * ∑ i : B, |a i| * ‖b i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [heq]
    calc c * ∑ i : B, |a i| * ‖b i‖
        ≤ c * (‖(L : E →L[ℝ] (B → ℝ))‖ * dist z y * M) :=
          mul_le_mul_of_nonneg_left hsum_le hc
      _ = K0 * dist z y := by dsimp [K0]; ring
  have hKeq : ((Real.toNNReal K0 : NNReal) : ℝ) = K0 := Real.coe_toNNReal K0 hK0_nonneg
  rw [dist_comm (f y) (f z), dist_comm y z, hKeq]
  linarith
