import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

open MeasureTheory Filter Polynomial
open scoped BigOperators Topology

namespace GeoSectionMomentProof

noncomputable section

private abbrev Vec := Fin 3 → ℝ
private abbrev Param := ℝ × ℝ

private def sphere (x : Vec) : Prop := (∑ i, x i * x i) = 1

private def chord (x y : Vec) : ℝ := Real.sqrt (∑ i, (x i - y i)^2)

private def xyz (z t : ℝ) (i : Fin 3) : ℝ :=
  if i.val = 0 then Real.sqrt (1-z^2) * Real.cos t
  else if i.val = 1 then Real.sqrt (1-z^2) * Real.sin t else z

private def amp {n : ℕ} (x : Fin n → Vec) (z : Vec) : ℝ :=
  ∏ i, chord z (x i)

private def innerMoment (f : Param → ℝ) (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), f (z, t)

private def rawMoment (f : Param → ℝ) : ℝ :=
  (∫ z in (-1 : ℝ)..1, innerMoment f z) / (4 * Real.pi)

private lemma continuous_inner (f : C(Param, ℝ)) : Continuous (innerMoment f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t : ℝ => f (z, t)) f.continuous 0 (2 * Real.pi)

private def moment : C(Param, ℝ) →ₗ[ℝ] ℝ where
  toFun f := rawMoment f
  map_add' f g := by
    change rawMoment (fun w => f w + g w) = rawMoment f + rawMoment g
    have h (z : ℝ) : innerMoment (fun w => f w + g w) z =
        innerMoment f z + innerMoment g z := by
      have hc : Continuous (fun t : ℝ => (z, t)) := continuous_const.prodMk continuous_id
      exact intervalIntegral.integral_add ((f.continuous.comp hc).intervalIntegrable _ _)
        ((g.continuous.comp hc).intervalIntegrable _ _)
    simp_rw [rawMoment, h]
    rw [intervalIntegral.integral_add ((continuous_inner f).intervalIntegrable _ _)
      ((continuous_inner g).intervalIntegrable _ _), add_div]
  map_smul' r f := by
    change rawMoment (fun w => r * f w) = r * rawMoment f
    simp only [rawMoment, innerMoment, intervalIntegral.integral_const_mul, mul_div_assoc]

private lemma moment_nonneg {f : C(Param, ℝ)} (h : ∀ w, 0 ≤ f w) : 0 ≤ moment f := by
  change 0 ≤ rawMoment f
  unfold rawMoment
  refine div_nonneg (intervalIntegral.integral_nonneg_of_forall (by norm_num) fun z => ?_)
    (by positivity)
  exact intervalIntegral.integral_nonneg_of_forall (by positivity) fun t => h (z, t)

private lemma moment_congr {f g : C(Param, ℝ)}
    (h : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ t, f (z, t) = g (z, t)) : moment f = moment g := by
  change rawMoment f = rawMoment g
  unfold rawMoment
  apply congrArg (fun r : ℝ => r / (4 * Real.pi))
  apply intervalIntegral.integral_congr
  intro z hz
  have hz' : z ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
  unfold innerMoment
  exact intervalIntegral.integral_congr (fun t _ => h z hz' t)

private def mass {n : ℕ} (x : Fin n → Vec) : C(Param, ℝ) :=
  ⟨fun w => amp x (xyz w.1 w.2)^2, by
    have hxyz : Continuous (fun w : Param => xyz w.1 w.2) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [xyz] <;> fun_prop
    have hamp : Continuous (fun z : Vec => amp x z) := by
      unfold amp chord
      fun_prop
    exact (hamp.comp hxyz).pow 2⟩

private def beta {n : ℕ} (x : Fin n → Vec) : ℝ :=
  rawMoment (fun w => amp x (xyz w.1 w.2)^4) / (moment (mass x))^2

private lemma beta_eq {n : ℕ} (x : Fin n → Vec) :
    beta x = moment (mass x ^ 2) / (moment (mass x))^2 := by
  have h : (fun w : Param => amp x (xyz w.1 w.2)^4) = ⇑(mass x ^ 2) := by
    funext w
    change amp x (xyz w.1 w.2)^4 = (amp x (xyz w.1 w.2)^2)^2
    ring
  exact congrArg (fun f => rawMoment f / (moment (mass x))^2) h

private def spin (a : ℝ) (b : ℂ) : Vec :=
  ![2 * a * b.re, 2 * a * b.im, a^2 - Complex.normSq b]

private lemma sphere_spin {a : ℝ} {b : ℂ} (h : a^2 + Complex.normSq b = 1) :
    sphere (spin a b) := by
  unfold sphere
  calc
    _ = (a^2 + Complex.normSq b)^2 := by
      simp [Fin.sum_univ_three, spin, Complex.normSq_apply]
      ring
    _ = 1 := by simp [h]

private lemma chord_spin {a c : ℝ} {b d : ℂ}
    (ha : a^2 + Complex.normSq b = 1) (hc : c^2 + Complex.normSq d = 1) :
    chord (spin a b) (spin c d)^2 =
      Complex.normSq ((c : ℂ) * (b + b) - ((a + a : ℝ) : ℂ) * d) := by
  unfold chord
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  calc
    _ = Complex.normSq ((c : ℂ) * (b + b) - ((a + a : ℝ) : ℂ) * d) +
        (a^2 + Complex.normSq b - (c^2 + Complex.normSq d))^2 := by
      simp [Fin.sum_univ_three, spin, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      ring
    _ = _ := by simp [ha, hc]

private lemma spin_cover {x : Vec} (hx : sphere x) :
    ∃ (a : ℝ) (b : ℂ), a^2 + Complex.normSq b = 1 ∧ x = spin a b := by
  have hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    simpa [sphere, Fin.sum_univ_three, pow_two, add_assoc] using hx
  have habs : |x 2| ≤ (1 : ℝ) := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    nlinarith only [hs, sq_nonneg (x 0), sq_nonneg (x 1)]
  by_cases hz : x 2 = -1
  · have hs' : x 0 ^ 2 + x 1 ^ 2 = 0 := by rw [hz] at hs; nlinarith only [hs]
    have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hs', sq_nonneg (x 1)])
    have h1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hs', sq_nonneg (x 0)])
    refine ⟨0, 1, by simp, ?_⟩
    funext i
    fin_cases i <;> simp [spin, h0, h1, hz]
  · let a := Real.sqrt ((1 + x 2) / 2)
    have hl := (abs_le.mp habs).1
    have ha : 0 < a := Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne hl (Ne.symm hz)])
    have ha2 : a ^ 2 = (1 + x 2) / 2 := Real.sq_sqrt (by linarith)
    have hd : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha.ne'
    let b : ℂ := ⟨x 0 / (2 * a), x 1 / (2 * a)⟩
    have hb : Complex.normSq b = (1 - x 2) / 2 := by
      calc
        Complex.normSq b = (x 0 ^ 2 + x 1 ^ 2) / (2 * a)^2 := by
          change (x 0 / (2 * a)) * (x 0 / (2 * a)) +
            (x 1 / (2 * a)) * (x 1 / (2 * a)) = _
          field_simp [ha.ne']
        _ = (1 - x 2) / 2 := by
          apply (div_eq_iff (pow_ne_zero 2 hd)).mpr
          calc
            x 0 ^ 2 + x 1 ^ 2 = 1 - x 2 ^ 2 := by linarith only [hs]
            _ = (1 - x 2) / 2 * (2 * a)^2 := by rw [mul_pow, ha2]; ring
    refine ⟨a, b, by rw [ha2, hb]; ring, ?_⟩
    funext i
    fin_cases i
    · change x 0 = (2 * a) * (x 0 / (2 * a))
      rw [mul_comm, div_mul_cancel₀ _ hd]
    · change x 1 = (2 * a) * (x 1 / (2 * a))
      rw [mul_comm, div_mul_cancel₀ _ hd]
    · change x 2 = a^2 - Complex.normSq b
      rw [ha2, hb]
      ring

private def chartA (w : Param) : ℝ := Real.sqrt ((1 + w.1) / 2)

private def chartB (w : Param) : ℂ :=
  ⟨Real.sqrt ((1 - w.1) / 2) * Real.cos w.2, Real.sqrt ((1 - w.1) / 2) * Real.sin w.2⟩

private lemma chart_data {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    chartA (z, t)^2 + Complex.normSq (chartB (z, t)) = 1 ∧
      xyz z t = spin (chartA (z, t)) (chartB (z, t)) := by
  let b := Real.sqrt ((1 - z) / 2)
  have hz₁ : -1 ≤ z := hz.1
  have hz₂ : z ≤ 1 := hz.2
  have ha2 : chartA (z, t)^2 = (1 + z) / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b^2 = (1 - z) / 2 := Real.sq_sqrt (by linarith)
  have hB : Complex.normSq (chartB (z, t)) = b^2 := by
    change (b * Real.cos t) * (b * Real.cos t) + (b * Real.sin t) * (b * Real.sin t) = b^2
    linear_combination b^2 * Real.sin_sq_add_cos_sq t
  have hs : 2 * chartA (z, t) * b = Real.sqrt (1 - z^2) := by
    have hpos : 0 ≤ 1 - z^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1+z by linarith) (show 0 ≤ 1-z by linarith)]
    apply (sq_eq_sq₀ (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hpos]
    calc
      (2 * chartA (z, t) * b)^2 = 4 * chartA (z, t)^2 * b^2 := by ring
      _ = 1 - z^2 := by rw [ha2, hb2]; ring
  refine ⟨by rw [ha2, hB, hb2]; ring, ?_⟩
  funext i
  fin_cases i
  · change Real.sqrt (1-z^2) * Real.cos t = 2 * chartA (z, t) * (b * Real.cos t)
    rw [← hs]
    ring
  · change Real.sqrt (1-z^2) * Real.sin t = 2 * chartA (z, t) * (b * Real.sin t)
    rw [← hs]
    ring
  · change z = chartA (z, t)^2 - Complex.normSq (chartB (z, t))
    rw [ha2, hB, hb2]
    ring

private def sectionValue (n : ℕ) (p : ℂ[X]) (w : Param) : ℂ :=
  MvPolynomial.eval ![chartB w + chartB w, ((chartA w + chartA w : ℝ) : ℂ)] (p.homogenize n)

private def line (a : ℝ) (b : ℂ) : ℂ[X] := C (a : ℂ) * X + C (-b)

private lemma line_degree (a : ℝ) (b : ℂ) : (line a b).natDegree ≤ 1 := by
  unfold line
  exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp)

private lemma line_chart {a : ℝ} {b : ℂ} (h : a^2 + Complex.normSq b = 1)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    Complex.normSq (sectionValue 1 (line a b) (z, t)) = chord (xyz z t) (spin a b)^2 := by
  obtain ⟨hu, he⟩ := chart_data hz t
  rw [he, chord_spin hu h]
  apply congrArg (fun v : ℂ => Complex.normSq v)
  simp only [sectionValue, line, Polynomial.homogenize_add, Polynomial.homogenize_C_mul,
    Polynomial.homogenize_C, Polynomial.homogenize_X (by decide : (1 : ℕ) ≠ 0),
    Nat.sub_self, pow_zero, pow_one, mul_one, map_add, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma section_C_mul (n : ℕ) (k : ℂ) (p : ℂ[X]) (w : Param) :
    sectionValue n (C k * p) w = k * sectionValue n p w := by
  simp [sectionValue]

private lemma section_mul {m n : ℕ} {p q : ℂ[X]} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (w : Param) : sectionValue (m + n) (p * q) w = sectionValue m p w * sectionValue n q w := by
  simp [sectionValue, Polynomial.homogenize_mul p q hp hq]

private lemma normalized_line (r : ℂ) :
    ∃ (a : ℝ) (b k : ℂ), a^2 + Complex.normSq b = 1 ∧ k ≠ 0 ∧
      X - C r = C k * line a b := by
  let s := Real.sqrt (1 + Complex.normSq r)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg r])
  have hs2 : s^2 = 1 + Complex.normSq r := Real.sq_sqrt (by linarith [Complex.normSq_nonneg r])
  let a := s⁻¹
  let b := (a : ℂ) * r
  have hsa : s * a = 1 := mul_inv_cancel₀ hs.ne'
  have hk : (s : ℂ) * (a : ℂ) = 1 := by exact_mod_cast hsa
  refine ⟨a, b, (s : ℂ), ?_, by exact_mod_cast hs.ne', ?_⟩
  · change a^2 + Complex.normSq ((a : ℂ) * r) = 1
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    calc
      _ = (s * a)^2 := by rw [mul_pow, hs2]; ring
      _ = 1 := by simp [hsa]
  · have hb : (s : ℂ) * -b = -r := by
      rw [mul_neg]
      change -((s : ℂ) * ((a : ℂ) * r)) = -r
      rw [← mul_assoc, hk, one_mul]
    unfold line
    rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, hk, map_one, one_mul,
      ← Polynomial.C_mul, hb, map_neg, sub_eq_add_neg]

private lemma config_polynomial {n : ℕ} {x : Fin n → Vec} (hx : ∀ i, sphere (x i)) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ t,
      Complex.normSq (sectionValue n p (z, t)) = amp x (xyz z t)^2 := by
  choose a b hu he using fun i => spin_cover (hx i)
  let p : ℂ[X] := ∏ i : Fin n, line (a i) (b i)
  refine ⟨p, ?_, ?_⟩
  · calc
      p.natDegree ≤ ∑ i : Fin n, (line (a i) (b i)).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => line_degree (a i) (b i))
      _ = n := by simp
  · have hp : p.homogenize n = ∏ i : Fin n, (line (a i) (b i)).homogenize 1 := by
      simpa [p] using (Polynomial.homogenize_finsetProd
        (s := (Finset.univ : Finset (Fin n))) (p := fun i => line (a i) (b i))
        (n := fun _ => 1) (fun i _ => line_degree (a i) (b i)))
    intro z hz t
    rw [sectionValue, hp, map_prod, map_prod, amp, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    change Complex.normSq (sectionValue 1 (line (a i) (b i)) (z, t)) =
      chord (xyz z t) (x i)^2
    rw [he i]
    exact line_chart (hu i) hz t

private lemma polynomial_config {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (hp₀ : p ≠ 0) :
    ∃ (x : Fin n → Vec) (c : ℝ), (∀ i, sphere (x i)) ∧ 0 < c ∧
      ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ t,
        amp x (xyz z t)^2 = c * Complex.normSq (sectionValue n p (z, t)) := by
  classical
  induction n generalizing p with
  | zero =>
    have he : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    have hc : p.coeff 0 ≠ 0 := by
      intro h
      exact hp₀ (he.trans (by simp [h]))
    have hc' := Complex.normSq_pos.mpr hc
    refine ⟨Fin.elim0, (Complex.normSq (p.coeff 0))⁻¹, (fun i => Fin.elim0 i), inv_pos.mpr hc', ?_⟩
    have hv (w : Param) : sectionValue 0 p w = p.coeff 0 := by
      conv_lhs => rw [he]
      simp [sectionValue]
    intro z _ t
    simp [amp, hv, inv_mul_cancel₀ hc'.ne']
  | succ n ih =>
    obtain ⟨q, a, b, k, hqd, hq₀, hu, hk₀, he⟩ :
        ∃ (q : ℂ[X]) (a : ℝ) (b k : ℂ), q.natDegree ≤ n ∧ q ≠ 0 ∧
          a^2 + Complex.normSq b = 1 ∧ k ≠ 0 ∧ p = C k * (line a b * q) := by
      by_cases hd : p.natDegree ≤ n
      · refine ⟨p, 0, -1, 1, hd, hp₀, ?_, one_ne_zero, ?_⟩
        · simp [Complex.normSq_neg]
        · simp [line]
      · have hpos : 0 < p.natDegree := by omega
        obtain ⟨r, hr⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hpos)
        obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
        have hq₀ : q ≠ 0 := by intro h; exact hp₀ (hq.trans (by simp [h]))
        have hqd : q.natDegree ≤ n := by
          rw [hq, natDegree_mul (X_sub_C_ne_zero r) hq₀, natDegree_X_sub_C] at hp
          omega
        obtain ⟨a, b, k, hu, hk, hl⟩ := normalized_line r
        exact ⟨q, a, b, k, hqd, hq₀, hu, hk, by rw [hq, hl, mul_assoc]⟩
    obtain ⟨x, c, hx, hc, hv⟩ := @ih q hqd hq₀
    let y : Fin (n + 1) → Vec := Fin.cons (spin a b) x
    have hk := Complex.normSq_pos.mpr hk₀
    refine ⟨y, c / Complex.normSq k, ?_, div_pos hc hk, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [y] using sphere_spin hu
      · simpa [y] using hx j
    · intro z hz t
      have ha : amp y (xyz z t) = chord (xyz z t) (spin a b) * amp x (xyz z t) := by
        simp [amp, y, Fin.prod_univ_succ]
      have hpv : sectionValue (n + 1) p (z, t) =
          k * (sectionValue 1 (line a b) (z, t) * sectionValue n q (z, t)) := by
        rw [he, section_C_mul]
        exact congrArg (fun u : ℂ => k * u)
          (by simpa only [Nat.add_comm 1 n] using section_mul (line_degree a b) hqd (z, t))
      rw [ha, mul_pow, ← line_chart hu hz t, hv z hz t, hpv]
      simp only [Complex.normSq_mul]
      field_simp [hk.ne']

private def density (n : ℕ) (p : ℂ[X]) : C(Param, ℝ) :=
  ⟨fun w => Complex.normSq (sectionValue n p w), by
    have ha : Continuous chartA := by unfold chartA; fun_prop
    have hb : Continuous chartB := by
      have hmk : Continuous (fun v : Param => (⟨v.1, v.2⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous
      refine hmk.comp (show Continuous (fun w : Param =>
        (Real.sqrt ((1 - w.1) / 2) * Real.cos w.2,
         Real.sqrt ((1 - w.1) / 2) * Real.sin w.2)) by fun_prop)
    apply Complex.continuous_normSq.comp
    apply (MvPolynomial.continuous_eval (p.homogenize n)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact hb.add hb
    · exact Complex.continuous_ofReal.comp (ha.add ha)⟩

private lemma density_add_C_mul (n : ℕ) (p q : ℂ[X]) (c : ℂ) (w : Param) :
    density n (p + C c * q) w =
      Complex.normSq (sectionValue n p w + c * sectionValue n q w) := by
  simp [density, sectionValue]

private lemma moment_stationary {n : ℕ} {p q : ℂ[X]} {B : ℝ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hB : 0 ≤ B)
    (hmin : ∀ r : ℂ[X], r.natDegree ≤ n → B * (moment (density n r))^2 ≤ moment (density n r ^ 2))
    (he : moment (density n p ^ 2) = B * (moment (density n p))^2) :
    B * moment (density n p) * moment (density n q) ≤
      2 * moment (density n p * density n q) := by
  let f := density n p
  let g := density n q
  let D := 16 * moment (f * g) - 8 * B * moment f * moment g
  let E := 4 * moment (g ^ 2) - 4 * B * (moment g)^2
  have hcurve (c : ℂ) := hmin (p + C c * q)
    (natDegree_add_le_of_degree_le hp ((natDegree_C_mul_le c q).trans hq))
  have hquad (t : ℝ) : 0 ≤ t^2 * (D + t^2 * E) := by
    let a := density n (p + C (t : ℂ) * q)
    let b := density n (p + C ((-t : ℝ) : ℂ) * q)
    let c := density n (p + C ((t : ℂ) * Complex.I) * q)
    let d := density n (p + C (((-t : ℝ) : ℂ) * Complex.I) * q)
    let u := moment f + t^2 * moment g
    have h₁ : a + b + c + d = (4 : ℝ) • (f + (t^2) • g) := by
      ext w
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        a, b, c, d, f, g, density_add_C_mul]
      simp [density, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
      ring
    have h₂ : a^2 + b^2 + c^2 + d^2 =
        (4 : ℝ) • (f^2) + (16 * t^2) • (f * g) + (4 * t^4) • (g^2) := by
      ext w
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
        ContinuousMap.mul_apply, smul_eq_mul, a, b, c, d, f, g, density_add_C_mul]
      simp [density, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
      ring
    have hm₁ : moment a + moment b + moment c + moment d = 4 * u := by
      simpa only [map_add, map_smul, smul_eq_mul, u] using congrArg (fun F => moment F) h₁
    have hm₂ : moment (a^2) + moment (b^2) + moment (c^2) + moment (d^2) =
        4 * moment (f^2) + (16 * t^2) * moment (f * g) + (4 * t^4) * moment (g^2) := by
      simpa only [map_add, map_smul, smul_eq_mul] using congrArg (fun F => moment F) h₂
    have hcs : 4 * u^2 ≤ (moment a)^2 + (moment b)^2 + (moment c)^2 + (moment d)^2 := by
      have hh := congrArg (fun r : ℝ => u * r) hm₁
      nlinarith only [hh, sq_nonneg (moment a - u), sq_nonneg (moment b - u),
        sq_nonneg (moment c - u), sq_nonneg (moment d - u)]
    have hbound : B * (4 * u^2) ≤
        4 * moment (f^2) + (16 * t^2) * moment (f * g) + (4 * t^4) * moment (g^2) := by
      rw [← hm₂]
      refine (mul_le_mul_of_nonneg_left hcs hB).trans ?_
      have ha := hcurve (t : ℂ)
      have hb := hcurve ((-t : ℝ) : ℂ)
      have hc := hcurve ((t : ℂ) * Complex.I)
      have hd := hcurve (((-t : ℝ) : ℂ) * Complex.I)
      change B * (moment a)^2 ≤ moment (a^2) at ha
      change B * (moment b)^2 ≤ moment (b^2) at hb
      change B * (moment c)^2 ≤ moment (c^2) at hc
      change B * (moment d)^2 ≤ moment (d^2) at hd
      simpa only [mul_add] using add_le_add (add_le_add (add_le_add ha hb) hc) hd
    change moment (f^2) = B * (moment f)^2 at he
    rw [he] at hbound
    dsimp only [u] at hbound
    dsimp only [D, E]
    nlinarith only [hbound]
  have hD : 0 ≤ D := by
    have hcont : Continuous (fun t : ℝ => D + t^2 * E) := by fun_prop
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t :=
      self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ D + t^2 * E := by
      filter_upwards [hpos] with t ht
      exact nonneg_of_mul_nonneg_right (hquad t) (sq_pos_of_ne_zero (ne_of_gt ht))
    have hlim : ContinuousWithinAt (fun t : ℝ => D + t^2 * E) (Set.Ioi 0) 0 :=
      hcont.continuousWithinAt
    have hzero : 0 ≤ D + (0 : ℝ)^2 * E := ge_of_tendsto hlim ht
    simpa using hzero
  dsimp only [D] at hD
  change B * moment f * moment g ≤ 2 * moment (f * g)
  nlinarith only [hD]

private theorem conclude : ∀ (n : ℕ), 1 ≤ n → ∀ (x : Fin n → Vec),
    ((∀ i, sphere (x i)) ∧ ∀ y : Fin n → Vec, (∀ i, sphere (y i)) → beta x ≤ beta y) →
    ∀ (y : Fin n → Vec), (∀ i, sphere (y i)) →
      beta x * moment (mass x) * moment (mass y) ≤ 2 * moment (mass x * mass y) := by
  intro n _ x hx y hy
  by_cases hx₀ : moment (mass x) = 0
  · simp only [hx₀, mul_zero, zero_mul]
    exact mul_nonneg (by norm_num) (moment_nonneg (fun w => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hB : 0 ≤ beta x := by
    rw [beta_eq]
    exact div_nonneg (moment_nonneg (fun w => sq_nonneg (mass x w))) (sq_nonneg _)
  have hground (w : Fin n → Vec) (hw : ∀ i, sphere (w i)) :
      beta x * (moment (mass w))^2 ≤ moment (mass w ^ 2) := by
    by_cases hw₀ : moment (mass w) = 0
    · simpa [hw₀] using (moment_nonneg (fun a => sq_nonneg (mass w a)) : 0 ≤ moment (mass w ^ 2))
    · have h := hx.2 w hw
      rw [beta_eq w] at h
      exact (le_div_iff₀ (sq_pos_of_ne_zero hw₀)).mp h
  have hmin (r : ℂ[X]) (hr : r.natDegree ≤ n) :
      beta x * (moment (density n r))^2 ≤ moment (density n r ^ 2) := by
    by_cases hr₀ : r = 0
    · subst r
      have h : density n (0 : ℂ[X]) = 0 := by ext a; simp [density, sectionValue]
      simp [h]
    obtain ⟨w, c, hw, hc, he⟩ := polynomial_config hr hr₀
    have e₁ : moment (mass w) = c * moment (density n r) := by
      calc
        _ = moment (c • density n r) := moment_congr (fun z hz t => he z hz t)
        _ = _ := by simp [smul_eq_mul]
    have e₂ : moment (mass w ^ 2) = c^2 * moment (density n r ^ 2) := by
      calc
        _ = moment (c^2 • (density n r ^ 2)) := by
          apply moment_congr
          intro z hz t
          change (amp w (xyz z t)^2)^2 = c^2 * (Complex.normSq (sectionValue n r (z, t)))^2
          rw [he z hz t, mul_pow]
        _ = _ := by simp [smul_eq_mul]
    have h := hground w hw
    rw [e₁, e₂] at h
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hc.ne')
    calc
      _ = beta x * (c * moment (density n r))^2 := by ring
      _ ≤ _ := h
  obtain ⟨p, hp, hpx⟩ := config_polynomial hx.1
  obtain ⟨q, hq, hqy⟩ := config_polynomial hy
  have ep : moment (density n p) = moment (mass x) := moment_congr (fun z hz t => hpx z hz t)
  have eq : moment (density n q) = moment (mass y) := moment_congr (fun z hz t => hqy z hz t)
  have ep₂ : moment (density n p ^ 2) = moment (mass x ^ 2) :=
    moment_congr (fun z hz t => congrArg (fun a : ℝ => a^2) (hpx z hz t))
  have epq : moment (density n p * density n q) = moment (mass x * mass y) :=
    moment_congr (fun z hz t => congrArg₂ (· * ·) (hpx z hz t) (hqy z hz t))
  have he : moment (density n p ^ 2) = beta x * (moment (density n p))^2 := by
    rw [ep₂, ep, beta_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hx₀)]
  simpa only [ep, eq, epq] using moment_stationary hp hq hB hmin he

end

end GeoSectionMomentProof

theorem Conjectures.EdgePublic.GeoStationarySectionMoment : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

let xyz := fun (z t : ℝ) (i : Fin 3) => if i.val = 0 then Real.sqrt (1-z^2)*Real.cos t
 else if i.val = 1 then Real.sqrt (1-z^2)*Real.sin t else z
let avg := fun f : X → ℝ => (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), f (xyz z t))/(4*Real.pi)

let amp := fun {n : ℕ} (x : Fin n → X) z => ∏ i, chord z (x i)
let beta := fun {n : ℕ} (x : Fin n → X) =>
 avg (fun z => amp x z^4)/(avg (fun z => amp x z^2))^2
let config := fun (n : ℕ) (x : Fin n → X) => ∀ i, sphere (x i)
let ground := fun (n : ℕ) x => config n x ∧ ∀ y, config n y → beta x ≤ beta y

∀ n : ℕ, 1 ≤ n → ∀ x, ground n x → ∀ y, config n y →
 beta x*avg (fun z => amp x z^2)*avg (fun z => amp y z^2) ≤
  2*avg (fun z => amp x z^2*amp y z^2))) := by
  exact GeoSectionMomentProof.conclude
