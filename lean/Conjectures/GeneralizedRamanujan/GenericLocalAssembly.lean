import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Order.Compact

/-- The conditional assembly for C3 generic temperedness in §4 of the Function Field
Ramanujan and Reciprocity manuscript. Purity gives a norm-preserving retwist, and
the open orbits transport compactness to the range of the actual parameter. The
assumed defect implication produces a block whose determinant grows along inverse
powers, contradicting compactness. -/
theorem Conjectures.GeneralizedRamanujan.GenericLocalAssembly : (by
  classical
  exact ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (W : Type) [Group W] (I : Type) (E : H → I → ℂ) (b : W → H) (a : I → W → ℂ) (z u : I → ℂ) (d : I → ℕ) (n : I → W → ℤ), Topology.IsClosedEmbedding E → (∀ i, IsCompact (closure (Set.range (a i)))) → (∀ i, 0 < d i ∧ ‖u i‖ = 1 ∧ ‖z i ^ d i * u i‖ = 1) → (∀ w i, E (b w) i = z i ^ (n i w) * a i w) → ∀ (G X : Type) [Group G] [TopologicalSpace X] [IrreducibleSpace X] [MulAction G X] (j : G →* H) (B : X → W → H) (x y : X), (∀ g t w, B (g • t) w = j g * B t w * (j g)⁻¹) → IsOpen (MulAction.orbit G x) → IsOpen (MulAction.orbit G y) → b = B x → ∀ (ρ : W →* H) (A J : Type) [MeasurableSpace A] (μ : MeasureTheory.Measure A) (c : J → A → ℂ) , (∀ k (ε : ℝ), 0 < ε → ¬ MeasureTheory.MemLp (c k) (ENNReal.ofReal (2 + ε)) μ → ∃ (F : W) (n r : ℕ) (A : H →* Matrix (Fin n) (Fin n) ℂ) (i : Matrix (Fin n) (Fin r) ℂ) (p : Matrix (Fin r) (Fin n) ℂ) (D : Multiplicative ℤ →* Matrix (Fin r) (Fin r) ℂ), Continuous A ∧ p * i = 1 ∧ A (ρ F) * i = i * D (Multiplicative.ofAdd 1) ∧ (D (Multiplicative.ofAdd 1)).det ≠ 0 ∧ ‖(D (Multiplicative.ofAdd 1)).det‖ < 1) → (∀ w, ρ w = B y w) → ((∃ g : G, g • x = y ∧ ∀ w, B y w = j g * B x w * (j g)⁻¹) ∧ IsCompact (closure (Set.range (B y)))) ∧ (∀ k (ε : ℝ), 0 < ε → MeasureTheory.MemLp (c k) (ENNReal.ofReal (2 + ε)) μ)) := by
  classical
  intro H _ _ _ _ W _ I E b a z u d n hE ha hpurity htwist
  intro G X _ _ _ _ j B x y hB hx hy hb
  intro ρ A J _ μ c hdefect hρ
  have hunit (i : I) : ‖z i‖ = 1 := by
    obtain ⟨hd, hu, hp⟩ := hpurity i
    rw [Complex.norm_mul, Complex.norm_pow, hu, mul_one] at hp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hd)).mp hp
  have hbounds (i : I) : ∃ R : ℝ, ∀ w, ‖a i w‖ ≤ R := by
    obtain ⟨R, hR⟩ := (ha i).bddAbove_image
      (continuous_norm : Continuous (fun t : ℂ => ‖t‖)).continuousOn
    exact ⟨R, fun w => hR ⟨a i w, subset_closure (Set.mem_range_self w), rfl⟩⟩
  let K (i : I) : Set ℂ := Metric.closedBall 0 (Classical.choose (hbounds i))
  have hK : IsCompact (Set.pi Set.univ K) :=
    isCompact_univ_pi fun i => isCompact_closedBall _ _
  have hEb : E '' Set.range b ⊆ Set.pi Set.univ K := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine Set.mem_pi.mpr fun i _ => ?_
    change E (b w) i ∈ Metric.closedBall 0 (Classical.choose (hbounds i))
    rw [Metric.mem_closedBall, dist_zero_right, htwist, Complex.norm_mul,
      Complex.norm_zpow, hunit, one_zpow, one_mul]
    exact Classical.choose_spec (hbounds i) w
  have hEc := hK.closure_of_subset hEb
  rw [hE.closure_image_eq] at hEc
  have hbc : IsCompact (closure (Set.range b)) := hE.isEmbedding.isCompact_iff.mpr hEc
  obtain ⟨t, htx, hty⟩ := nonempty_preirreducible_inter hx hy
    (MulAction.nonempty_orbit (M := G) x) (MulAction.nonempty_orbit (M := G) y)
  obtain ⟨g₁, hg₁⟩ := MulAction.mem_orbit_iff.mp htx
  obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp hty
  let g : G := g₂⁻¹ * g₁
  have hg : g • x = y := by
    change (g₂⁻¹ * g₁) • x = y
    rw [mul_smul, hg₁, ← hg₂, inv_smul_smul]
  have hconj (w : W) : B y w = j g * B x w * (j g)⁻¹ := by
    rw [← hg, hB]
  let f : H → H := fun h => j g * h * (j g)⁻¹
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have heq : B y = f ∘ b := by
    funext w
    exact (hconj w).trans (congrArg f (congrFun hb.symm w))
  have hyc : IsCompact (closure (Set.range (B y))) := by
    rw [heq, Set.range_comp]
    exact (hbc.image hf).closure_of_subset (Set.image_mono subset_closure)
  have hρc : IsCompact (closure (Set.range (ρ : W → H))) := by
    have he : (ρ : W → H) = B y := funext hρ
    rw [he]
    exact hyc
  refine ⟨⟨⟨g, hg, hconj⟩, hyc⟩, ?_⟩
  intro k ε hε
  by_contra hbad
  obtain ⟨F, m, r, L, i, p, D, hL, hpi, hblock, _hdet, hsmall⟩ := hdefect k ε hε hbad
  let U := L (ρ F)
  let V := L (ρ F⁻¹)
  let S := D (Multiplicative.ofAdd 1)
  let T := D (Multiplicative.ofAdd (-1))
  change U * i = i * S at hblock
  change ‖S.det‖ < 1 at hsmall
  have hVU : V * U = 1 := by
    change L (ρ F⁻¹) * L (ρ F) = 1
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  have hST : S * T = 1 := by
    change D (Multiplicative.ofAdd 1) * D (Multiplicative.ofAdd (-1)) = 1
    rw [← map_mul]
    have harg : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1) = 1 := by
      change Multiplicative.ofAdd ((1 : ℤ) + (-1)) = Multiplicative.ofAdd 0
      exact congrArg (Multiplicative.ofAdd : ℤ → Multiplicative ℤ) (by decide)
    rw [harg, map_one]
  have hneg : V * i = i * T := calc
    V * i = V * (i * (S * T)) := by rw [hST, Matrix.mul_one]
    _ = V * ((i * S) * T) := by rw [Matrix.mul_assoc i S T]
    _ = V * ((U * i) * T) := by rw [hblock]
    _ = ((V * U) * i) * T := by simp only [Matrix.mul_assoc]
    _ = i * T := by rw [hVU, Matrix.one_mul]
  have hpow (q : ℕ) : V ^ q * i = i * T ^ q := by
    induction q with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ q ih =>
      rw [pow_succ' V, pow_succ' T, Matrix.mul_assoc V (V ^ q) i, ih,
        ← Matrix.mul_assoc V i (T ^ q), hneg, Matrix.mul_assoc i T (T ^ q)]
  have hSTnorm : ‖S.det‖ * ‖T.det‖ = 1 := by
    rw [← Complex.norm_mul, ← Matrix.det_mul, hST, Matrix.det_one, norm_one]
  have hlarge : 1 < ‖T.det‖ := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (norm_nonneg S.det)
    rw [hSTnorm, mul_one] at hh
    exact (not_lt_of_ge hh) hsmall
  let Fnorm : H → ℝ := fun h => ‖((p * L h) * i).det‖
  have hFnorm : Continuous Fnorm :=
    ((continuous_const.matrix_mul hL).matrix_mul continuous_const).matrix_det.norm
  obtain ⟨M, hM⟩ := hρc.bddAbove_image hFnorm.continuousOn
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt M hlarge
  have hle : Fnorm (ρ (F⁻¹ ^ q)) ≤ M :=
    hM ⟨ρ (F⁻¹ ^ q), subset_closure (Set.mem_range_self _), rfl⟩
  have hvalue : Fnorm (ρ (F⁻¹ ^ q)) = ‖T.det‖ ^ q := by
    change ‖((p * L (ρ (F⁻¹ ^ q))) * i).det‖ = _
    rw [map_pow, map_pow]
    change ‖((p * V ^ q) * i).det‖ = _
    rw [Matrix.mul_assoc p (V ^ q) i, hpow, ← Matrix.mul_assoc p i (T ^ q),
      hpi, Matrix.one_mul, Matrix.det_pow, Complex.norm_pow]
  rw [hvalue] at hle
  exact (not_lt_of_ge hle) hq
