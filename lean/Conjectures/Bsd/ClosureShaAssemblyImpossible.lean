import Mathlib
import Conjectures.Bsd.ClosureExportNsaShaMega

open Conjectures.Bsd.NsaShaMega Conjectures.Bsd.NsaShaMega.EC

private theorem theta_period_two (t z : ℂ) : thetaFn t (z + 2) = thetaFn t z := by
  have plus (a : ℂ) : exQ (a + 1) = exQ a := by
    unfold exQ tatePeriod
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have minus (a : ℂ) : exQ (a - 1) = exQ a := by
    simpa only [sub_add_cancel] using (plus (a - 1)).symm
  have h₁ : exQ (-((z + 2) / 2)) = exQ (-(z / 2)) := by
    rw [show -((z + 2) / 2) = -(z / 2) - 1 by ring, minus]
  have h₂ : exQ (z + 2) = exQ z := by
    rw [show z + 2 = z + 1 + 1 by ring, plus, plus]
  have h₃ : exQ (t - (z + 2)) = exQ (t - z) := by
    rw [show t - (z + 2) = t - z - 1 - 1 by ring, minus, minus]
  unfold thetaFn
  rw [h₁, h₂, h₃]

private theorem metric_phase (E : Geo) (w : ECWorld) (t : ℝ) :
    w.v (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
  let v := t / (2 * Real.pi)
  let x := Z.mk (1 / 2) v
  let y := Z.mk (1 / 2 + 1 + 1) v
  have hp : pr y = pr x := by
    change (((1 / 2 + 1 + 1 : ℝ) : UnitAddCircle), (v : UnitAddCircle)) =
      (((1 / 2 : ℝ) : UnitAddCircle), (v : UnitAddCircle))
    rw [AddCircle.coe_add_period, AddCircle.coe_add_period]
  have hx : pr x ≠ 0 := by
    intro h
    have he : ((1 / 2 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) :=
      congrArg (fun P : Pt => P.1) h
    have hz : (1 / 2 : ℝ) = 0 :=
      AddCircle.injOn_coe_Ico (1 : ℝ) 0 (by norm_num [Set.mem_Ico])
        (by norm_num [Set.mem_Ico]) he
    norm_num at hz
  have hd : E.delta w (pr x) ≠ 0 := by
    have hc : (0 : ℝ) < E.Cgeo := Nat.cast_pos.mpr E.Cgeo_pos
    have h := lt_of_lt_of_le (div_pos one_pos hc) (E.x_metric w (pr x) hx).1
    intro he
    simp [he] at h
  have hn : w.v (E.T.sigma x) ≠ 0 := by
    rw [E.metric]
    exact mul_ne_zero hd (Real.exp_pos _).ne'
  have hc : E.T.coord y = E.T.coord x + 2 := by
    simp only [Theta.coord, x, y, Z.mk, Z.u, Z.v, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hv : (v : ℂ) * (2 * (Real.pi : ℂ)) = (t : ℂ) := by
    have h : v * (2 * Real.pi) = t := div_mul_cancel₀ _ (by positivity)
    exact_mod_cast h
  have ha :
      ((Z.v y : ℂ) * E.T.coord y - ((0 : ℝ) : ℂ)) * (Real.pi * Complex.I) =
      ((Z.v x : ℂ) * E.T.coord x - ((0 : ℝ) : ℂ)) * (Real.pi * Complex.I) +
        (t : ℂ) * Complex.I := by
    rw [hc, show Z.v y = v from rfl, show Z.v x = v from rfl, ← hv]
    ring
  have hs : E.T.sigma y = E.T.sigma x * Complex.exp ((t : ℂ) * Complex.I) := by
    dsimp only [Theta.sigma]
    rw [ha, Complex.exp_add, hc, theta_period_two, hp]
    ring
  have h := E.metric w y
  rw [hp, ← E.metric w x, hs, w.v.map_mul] at h
  exact mul_left_cancel₀ hn (h.trans (mul_one _).symm)

private theorem norm_prime_complex (p : ℕ) [Fact p.Prime] :
    ‖(p : PadicComplex p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicComplex.coe_natCast p p, PadicComplex.norm_extends,
    ← map_natCast (algebraMap (Padic p) (PadicAlgCl p)) p]
  exact (PadicAlgCl.norm_extends p (p : Padic p)).trans Padic.norm_p

private theorem finite_phase_contradiction (E : Geo) (p : Nat.Primes)
    (hp : 5 ≤ p.val) (g : ℂ ≃+* Cp p) : False := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hu (t : ℝ) : ‖g (Complex.exp ((t : ℂ) * Complex.I))‖ = 1 :=
    metric_phase E (.fin g) t
  have hn : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ := norm_prime_complex p.val
  have hp' : (5 : ℝ) ≤ p.val := by exact_mod_cast hp
  let t := Real.arccos (1 / (2 * (p.val : ℝ)))
  have ht : Real.cos t = 1 / (2 * (p.val : ℝ)) := by
    apply Real.cos_arccos
    · exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
    · exact (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * p.val)).mpr (by linarith)
  have hc : Complex.cos (t : ℂ) = 1 / (2 * (p.val : ℂ)) := by
    rw [← Complex.ofReal_cos, ht]
    push_cast
    rfl
  rw [Complex.cos, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), one_div, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_one] at hc
  have hb := norm_add_le (g (Complex.exp ((t : ℂ) * Complex.I)))
    (g (Complex.exp (-(t : ℂ) * Complex.I)))
  rw [← map_add, hc, map_inv₀, map_natCast, norm_inv, hn, inv_inv, hu,
    ← Complex.ofReal_neg, hu] at hb
  linarith

private theorem prepared_impossible {E : Geo} {u : Param} {K : Amb}
    [NumberField K] [IsGalois ℚ K] (B : Arena E u K) (q : B.Offsets)
    (hq : B.Prepared q) : False := by
  letI : Fact B.p.val.Prime := ⟨B.p.property⟩
  haveI : Nonempty (FinEmb K B.p) :=
    ⟨(IsAlgClosed.lift : K →ₐ[ℚ] Cp B.p).toRingHom⟩
  have he : IsEdge (u := u) (fun _ => 1) := by
    refine ⟨fun _ => by norm_num, fun h => ?_⟩
    exact one_ne_zero (congrFun h (0 : Fin u.d))
  obtain ⟨S, hS⟩ := hq _ he 0 Unit (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
  obtain ⟨ev, hreal⟩ := hS false
  have hm := hreal.mass
  have hpos : (0 : ℝ) < Nat.card (FinEmb K B.p) := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨w, hw⟩ : ev.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, zero_mul] at hm
    exact (not_lt_of_ge hm) hpos
  obtain ⟨A, hA, hshift⟩ := hreal.branches w hw
  have hx : 1 < u.X := by
    have ht : (0 : ℝ) < u.t := lt_of_lt_of_le (Real.exp_pos _) u.t_big
    have ht' : 0 < u.t := by exact_mod_cast ht
    have hr : 1 < u.r := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) ht'.ne'
    change (1 : ℝ) < (u.r : ℝ)
    exact_mod_cast hr
  have hg : (0 : ℝ) < Nat.card (K ≃ₐ[ℚ] K) := Nat.cast_pos.mpr Nat.card_pos
  have ha : 0 < (A.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr (div_lt_self one_pos hx)) hg) hA
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ha)
  obtain ⟨_, ⟨g, _, _⟩, _⟩ := hshift σ hσ
  exact finite_phase_contradiction E B.p B.p_good.1 g

theorem Conjectures.Bsd.ClosureShaAssemblyImpossible : (∀ [Conjectures.Bsd.NsaShaMega.TapeTheory] [Conjectures.Bsd.SeedC03.ShaFiniteness.FlagTheory.{1}] [Conjectures.Bsd.NsaShaMega.InitialTheory] [Conjectures.Bsd.NsaShaMega.OpsTheory] [Conjectures.Bsd.NsaShaMega.Tensorization.{3}] [Conjectures.Bsd.NsaShaMega.EdgeCollision] [Conjectures.Bsd.NsaShaMega.Assembly.Access], Conjectures.Bsd.NsaShaMega.Assembly.ImpossibleTheory) := by
  intro _ _ _ _ _ _ _
  constructor
  intro E
  apply Filter.Eventually.of_forall
  rintro u ⟨K, nf, gal, B, q, hq⟩
  letI := nf
  letI := gal
  exact prepared_impossible B q hq
