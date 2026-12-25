import Mathlib
import Conjectures.Bsd.ClosureExportNsaShaMega

open Conjectures.Bsd.NsaShaMega.EC

private theorem arch_phase_exists :
    ∃ v ∈ Set.Ioo (0 : ℝ) 1,
      Transcendental ℚ (Complex.exp (↑(v * Real.pi) * Complex.I)) := by
  let f (v : ℝ) := Complex.exp (↑(v * Real.pi) * Complex.I)
  have hi : Set.InjOn f (Set.Ioo 0 1) := by
    intro x hx y hy h
    have hx' : 0 < x * Real.pi := mul_pos hx.1 Real.pi_pos
    have hy' : 0 < y * Real.pi := mul_pos hy.1 Real.pi_pos
    have hx'' : x * Real.pi < Real.pi := mul_lt_of_lt_one_left Real.pi_pos hx.2
    have hy'' : y * Real.pi < Real.pi := mul_lt_of_lt_one_left Real.pi_pos hy.2
    have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (x := (↑(x * Real.pi) : ℂ) * Complex.I)
      (y := (↑(y * Real.pi) : ℂ) * Complex.I)
      (by simp [Complex.mul_im]; linarith)
      (by simpa [Complex.mul_im] using hx''.le)
      (by simp [Complex.mul_im]; linarith)
      (by simpa [Complex.mul_im] using hy''.le) h
    apply mul_right_cancel₀ Real.pi_pos.ne'
    simpa [Complex.mul_im] using congrArg Complex.im he
  by_contra hn
  have hm : Set.MapsTo f (Set.Ioo 0 1) {z : ℂ | IsAlgebraic ℚ z} := by
    intro x hx
    exact Classical.byContradiction fun h => hn ⟨x, hx, h⟩
  have hc := hm.countable_of_injOn hi (Algebraic.countable ℚ ℂ)
  have hz := hc.measure_zero MeasureTheory.volume
  simp [Real.volume_Ioo] at hz

private theorem arch_move_phase (z : ℂ) (hz : Transcendental ℚ z) :
    ∃ g : ℂ ≃+* ℂ, g z = 3 - z := by
  classical
  have hs : AlgebraicIndepOn ℚ id ({z} : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff
      (⟨z, Set.mem_singleton z⟩ : ↥({z} : Set ℂ))]
    exact hz
  obtain ⟨s, hsub, hb⟩ := exists_isTranscendenceBasis_superset hs
  let i : s := ⟨z, hsub (Set.mem_singleton z)⟩
  let f : MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial s ℚ :=
    MvPolynomial.aeval (fun j => 3 - MvPolynomial.X j)
  have hX (j : s) : f (MvPolynomial.X j) = 3 - MvPolynomial.X j :=
    MvPolynomial.aeval_X (fun k : s => 3 - (MvPolynomial.X k : MvPolynomial s ℚ)) j
  have hf : f.comp f = AlgHom.id ℚ (MvPolynomial s ℚ) := by
    apply MvPolynomial.algHom_ext
    intro j
    change f (f (MvPolynomial.X j)) = MvPolynomial.X j
    rw [hX, map_sub, map_ofNat f 3, hX, sub_sub_cancel]
  let p := AlgEquiv.ofAlgHom f f hf hf
  let a := hb.1.aevalEquiv
  let e := ((a.symm.trans p).trans a).toRingEquiv
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hb
  let b := a (MvPolynomial.X i)
  have hbz : algebraMap (Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ))) ℂ b = z := by
    exact (hb.1.algebraMap_aevalEquiv (MvPolynomial.X i)).trans
      (MvPolynomial.aeval_X _ i)
  have heb : e b = 3 - b := by
    change a (f (a.symm (a (MvPolynomial.X i)))) = 3 - a (MvPolynomial.X i)
    rw [AlgEquiv.symm_apply_apply, hX, map_sub, map_ofNat a 3]
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e b
  rw [heb, map_sub, map_ofNat, hbz] at h
  exact h

private theorem arch_theta_period (t z : ℂ) : thetaFn t (z + 1) = -thetaFn t z := by
  have h₁ : exQ (-((z + 1) / 2)) = -exQ (-(z / 2)) := by
    unfold exQ tatePeriod
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (-((z + 1) / 2)) =
      2 * (Real.pi : ℂ) * Complex.I * (-(z / 2)) - Real.pi * Complex.I by ring,
      Complex.exp_sub_pi_mul_I]
  have h₂ (w : ℂ) : exQ (w + 1) = exQ w := by
    unfold exQ tatePeriod
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h₃ : exQ (t - (z + 1)) = exQ (t - z) := by
    exact (h₂ (t - (z + 1))).symm.trans (congrArg exQ (by ring))
  unfold thetaFn
  rw [h₁, h₂ z, h₃]
  ring

private theorem arch_sigma_period (T : Theta) (v : ℝ)
    (hp : pr (Z.mk 1 v) = pr (Z.mk 0 v)) :
    T.sigma (Z.mk 1 v) =
      -(Complex.exp (↑(v * Real.pi) * Complex.I) * T.sigma (Z.mk 0 v)) := by
  have hc : T.coord (Z.mk 1 v) = T.coord (Z.mk 0 v) + 1 := by
    simp [Theta.coord, Z.mk, Z.u, Z.v]
  have he (w : ℂ) :
      Complex.exp (((v : ℂ) * (w + 1) - 0) * (Real.pi * Complex.I)) =
        Complex.exp (↑(v * Real.pi) * Complex.I) *
          Complex.exp (((v : ℂ) * w - 0) * (Real.pi * Complex.I)) := by
    rw [← Complex.exp_add, Complex.ofReal_mul]
    congr 1
    ring
  simp only [Theta.sigma, hc, hp, arch_theta_period, Complex.ofReal_zero]
  change T.s * (-thetaFn T.tau (T.coord (Z.mk 0 v))) *
    (Complex.exp (((v : ℂ) * (T.coord (Z.mk 0 v) + 1) - 0) * (Real.pi * Complex.I)) *
      T.gauge (pr (Z.mk 0 v)) (pr (Z.mk 0 v))) = _
  rw [he]
  change T.s * (-thetaFn T.tau (T.coord (Z.mk 0 v))) *
    (Complex.exp (↑(v * Real.pi) * Complex.I) *
      Complex.exp (((v : ℂ) * T.coord (Z.mk 0 v) - 0) * (Real.pi * Complex.I)) *
      T.gauge (pr (Z.mk 0 v)) (pr (Z.mk 0 v))) =
    -(Complex.exp (↑(v * Real.pi) * Complex.I) *
      (T.s * thetaFn T.tau (T.coord (Z.mk 0 v)) *
        (Complex.exp (((v : ℂ) * T.coord (Z.mk 0 v) - 0) * (Real.pi * Complex.I)) *
          T.gauge (pr (Z.mk 0 v)) (pr (Z.mk 0 v)))))
  ring

private theorem arch_geo_impossible (E : Geo) : False := by
  obtain ⟨v, hv, ht⟩ := arch_phase_exists
  let z := Complex.exp (↑(v * Real.pi) * Complex.I)
  obtain ⟨g, hg⟩ := arch_move_phase z ht
  have hp : pr (Z.mk 1 v) = pr (Z.mk 0 v) := by
    change ((↑(1 : ℝ) : UnitAddCircle), (↑v : UnitAddCircle)) =
      ((↑(0 : ℝ) : UnitAddCircle), (↑v : UnitAddCircle))
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  have hne : pr (Z.mk 0 v) ≠ 0 := by
    intro h
    have hv0 : (↑v : UnitAddCircle) = 0 := congrArg (fun p : Pt => p.2) h
    exact hv.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico
      (show v ∈ Set.Ico (0 : ℝ) 1 from ⟨hv.1.le, hv.2⟩)).mp hv0)
  have ha : E.auto g (pr (Z.mk 0 v)) ≠ 0 :=
    fun h => hne ((E.auto g).injective (h.trans (map_zero (E.auto g)).symm))
  have hd : 0 < E.delta (.inf g) (pr (Z.mk 0 v)) :=
    pos_of_mul_pos_right ((norm_pos_iff.mpr ha).trans_le (E.arch_lower g _))
      (Nat.cast_nonneg _)
  have h₀ := E.metric (.inf g) (Z.mk 0 v)
  have h₁ := E.metric (.inf g) (Z.mk 1 v)
  rw [hp, arch_sigma_period E.T v hp] at h₁
  have hm : ‖g (-(z * E.T.sigma (Z.mk 0 v)))‖ = ‖g (E.T.sigma (Z.mk 0 v))‖ :=
    h₁.trans h₀.symm
  have hn : 0 < ‖g (E.T.sigma (Z.mk 0 v))‖ :=
    (mul_pos hd (Real.exp_pos _)).trans_eq h₀.symm
  rw [map_neg, map_mul, norm_neg, norm_mul, hg] at hm
  have he : ‖3 - z‖ = 1 := mul_right_cancel₀ hn.ne' (hm.trans (one_mul _).symm)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hb := norm_add_le (3 - z) z
  rw [sub_add_cancel, he, hz, Complex.norm_ofNat] at hb
  norm_num at hb

theorem Conjectures.Bsd.ClosureShaArchTheory : (∀ [Conjectures.Bsd.SeedC03.ShaFiniteness.FlagTheory.{1}], Conjectures.Bsd.NsaShaMega.ArchTheory) := by
  intro h
  constructor
  intro E
  exact (arch_geo_impossible E).elim
