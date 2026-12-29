import Mathlib

theorem Conjectures.EdgePublic.HcInseparableTailAndExtraFactor : (by
  classical
  exact (∀ (p h : ℕ) (q : ℝ), 5 ≤ p → p ≤ h → 1 < q →
    let d := (p:ℝ)-1
    let lam := 1/2 + 1/(h:ℝ)
    let κ := d-(p:ℝ)*lam
    let r := q^(-d)
    d/p > 1/2+1/(p:ℝ) ∧ 1/2+1/(p:ℝ) ≥ lam ∧ 0 < κ ∧
    (∀ (b : ℝ) (δ : ℕ → ℝ), (∀ j, |δ j| ≤ b) →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        let Y := fun j : ℕ => if t ≤ (p:ℝ)*j+δ j then (1-r)*r^j else 0
        Summable Y ∧ c*q^(-(d/p)*t) ≤ ∑' j, Y j ∧ (∑' j, Y j) ≤ C*q^(-(d/p)*t)) ∧
    (∀ (b M : ℝ) (a : ℕ), 0 ≤ b → 0 ≤ M →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℕ → ℝ) (H : ℝ → ℝ),
        (∀ j, |δ j| ≤ b) →
        (∀ x, 0 ≤ H x ∧ H x ≤ M*(1+max x 0)^a*q^(-lam*x)) →
        ∀ t : ℝ, 0 ≤ t →
          let f := fun j : ℕ => (1-r)*r^j*H (t-(p:ℝ)*j-δ j)
          Summable f ∧ (∑' j, f j) ≤ C*(1+t)^a*q^(-lam*t)) ∧
    (∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] (m : MeasureTheory.Measure X)
      [m.IsOpenPosMeasure] (U : Set X) (W V : X → ℂ) (D Y : X → ℝ) (C A : ℝ),
      IsOpen U → (∀ᵐ x ∂m, x ∈ U → W x=V x) →
      (∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, W y=W x ∧ V y=V x) →
      (∀ x ∈ U, 0 ≤ D x ∧ 0 ≤ Y x ∧ Y x ≤ A ∧ Real.sqrt (D x)*‖V x‖ ≤ C) →
      ∀ x ∈ U, W x=V x ∧ Real.sqrt (D x*Y x)*‖W x‖ ≤ Real.sqrt A*C) ∧
    ∀ (F : Type) [NontriviallyNormedField F] (π : F),
    0 < ‖π‖ → ‖π‖ < 1 →
    let E := Fin (p-1) → F
    ∀ (I : Type) [Fintype I] (z : I → E) (a : E → ℂ) (w : I → ℂ) (δ : I → ℤ),
    (∀ i, ‖z i‖=1) → IsLocallyConstant a →
    ∃ N : ℕ, (∀ j ≥ N, ∀ y : E, ‖y‖ ≤ 1 → a (π^j • y)=a 0) ∧
      ∀ T : ℂ, T ≠ 0 →
        let R := (r:ℂ)*T^p
        let A := fun j : ℕ => ∑ i, w i*a (π^j • z i)*T^(δ i)
        ‖R‖ < 1 →
        Summable (fun j : ℕ => R^j*A j) ∧
        (1-R)*(∑' j : ℕ, R^j*A j) =
          (1-R)*(∑ j ∈ Finset.range N, R^j*A j) + R^N*(∑ i, w i*a 0*T^(δ i)))) := by
  classical
  intro p h q hp ph hq d lam κ r
  have hp5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have ph' : (p:ℝ) ≤ h := by exact_mod_cast ph
  have P : 0 < (p:ℝ) := by linarith
  have Q : 0 < q := by linarith
  have D : 0 < d := by unfold d; linarith
  have L : 0 < lam := by unfold lam; positivity
  have u : d/p > 1/2+1/(p:ℝ) := by
    unfold d
    field_simp
    linarith
  have v : lam ≤ 1/2+1/(p:ℝ) := by
    unfold lam
    linarith [one_div_le_one_div_of_le P ph']
  have K : 0 < κ := by
    have e := (lt_div_iff₀ P).mp (lt_of_le_of_lt v u)
    unfold κ
    nlinarith
  have R0 : 0 < r := Real.rpow_pos_of_pos Q _
  have R1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos D)
  have B := sub_pos.mpr R1
  refine ⟨u,v,K,?_,?_,?_,?_⟩
  · intro b δ hb
    have b0 := (abs_nonneg _).trans (hb 0)
    refine ⟨q^(d*b/p), (1-r)*q^(-d*(b/p+1)), by positivity, by positivity, ?_⟩
    intro t ht Y
    have yn (j : ℕ) : 0 ≤ Y j := by unfold Y; split <;> positivity
    have yl (j : ℕ) : Y j ≤ (1-r)*r^j := by
      unfold Y
      split
      · exact le_rfl
      · positivity
    have gs := summable_geometric_of_lt_one R0.le R1
    have sy := Summable.of_nonneg_of_le yn yl (gs.mul_left (1-r))
    refine ⟨sy,?_,?_⟩
    · let n := ⌈(t+b)/(p:ℝ)⌉₊
      have hn : (t+b)/(p:ℝ) ≤ n := Nat.le_ceil _
      have hn' : (n:ℝ) < (t+b)/p+1 := Nat.ceil_lt_add_one (by positivity)
      have hit : t ≤ (p:ℝ)*n+δ n := by
        nlinarith [(div_le_iff₀ P).mp hn, (abs_le.mp (hb n)).1]
      refine le_trans ?_ (sy.le_tsum n (fun j _ => yn j))
      unfold Y
      rw [if_pos hit, mul_assoc, ← Real.rpow_add Q]
      apply mul_le_mul_of_nonneg_left _ B.le
      unfold r
      rw [← Real.rpow_mul_natCast Q.le]
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      calc
        _ = -d*((t+b)/p+1) := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonpos_left hn'.le (by linarith)
    · let n := ⌈(t-b)/(p:ℝ)⌉₊
      have zero : ∑ j ∈ Finset.range n, Y j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' : (j:ℝ) < (t-b)/p := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
        unfold Y
        exact if_neg (by nlinarith [(lt_div_iff₀ P).mp hj', (abs_le.mp (hb j)).2])
      rw [← sy.sum_add_tsum_nat_add n, zero, zero_add]
      calc
        _ ≤ ∑' j : ℕ, ((1-r)*r^n)*r^j := by
          refine ((summable_nat_add_iff n).mpr sy).tsum_le_tsum ?_ (gs.mul_left _)
          intro j
          exact (yl (j+n)).trans (le_of_eq (by rw [pow_add]; ring))
        _ = r^n := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one R0.le R1]
          have hr := B.ne'
          field_simp
        _ ≤ _ := by
          unfold r
          rw [← Real.rpow_mul_natCast Q.le, ← Real.rpow_add Q]
          apply Real.rpow_le_rpow_of_exponent_le hq.le
          calc
            _ ≤ -d*((t-b)/p) := mul_le_mul_of_nonpos_left (Nat.le_ceil _) (by linarith)
            _ = _ := by field_simp <;> ring
  · intro b M a hb hm
    let s := q^(-κ)
    have s0 : 0 < s := Real.rpow_pos_of_pos Q _
    have s1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos K)
    let G := (1-r)*M*(1+b)^a*q^(lam*b)
    have g0 : 0 ≤ G := by unfold G; positivity
    have hs := sub_pos.mpr s1
    refine ⟨G*(1-s)⁻¹, by positivity, ?_⟩
    intro δ H hδ hH t ht f
    let Z := G*(1+t)^a*q^(-lam*t)
    have fn (j : ℕ) : 0 ≤ f j := by
      unfold f
      exact mul_nonneg (by positivity) (hH _).1
    have bound (j : ℕ) : f j ≤ Z*s^j := by
      let x := t-(p:ℝ)*j-δ j
      have hx : 1+max x 0 ≤ (1+b)*(1+t) := by
        have hxt : x ≤ t+b := by
          unfold x
          linarith [(abs_le.mp (hδ j)).1, show 0 ≤ (p:ℝ)*j by positivity]
        nlinarith [max_le hxt (show 0 ≤ t+b by positivity)]
      have he : r^j*q^(-lam*x) ≤ q^(lam*b)*q^(-lam*t)*s^j := by
        unfold r s
        rw [← Real.rpow_mul_natCast Q.le, ← Real.rpow_mul_natCast Q.le,
          ← Real.rpow_add Q, ← Real.rpow_add Q, ← Real.rpow_add Q]
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        unfold κ x
        linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hδ j)).2 L.le]
      calc
        _ ≤ (1-r)*r^j*(M*(1+max x 0)^a*q^(-lam*x)) :=
          mul_le_mul_of_nonneg_left (hH x).2 (by positivity)
        _ = (1-r)*M*(1+max x 0)^a*(r^j*q^(-lam*x)) := by ring
        _ ≤ (1-r)*M*((1+b)*(1+t))^a*(q^(lam*b)*q^(-lam*t)*s^j) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hx a) (by positivity)) he
            (by positivity) (by positivity)
        _ = _ := by unfold Z G; rw [mul_pow]; ring
    have gs := (summable_geometric_of_lt_one s0.le s1).mul_left Z
    have sf := Summable.of_nonneg_of_le fn bound gs
    refine ⟨sf, (sf.tsum_le_tsum bound gs).trans ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one s0.le s1]
    unfold Z
    exact le_of_eq (by ring)
  · intro X _ _ m _ U W V D' Y C A hu ae loc bd x hx
    obtain ⟨O,ho,hxo,eq⟩ := loc x hx
    have e : W x = V x := by
      by_contra ne
      apply (hu.inter ho).measure_ne_zero m ⟨x,hx,hxo⟩
      refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.ae_iff.mp ae)
      intro y hy ey
      exact ne ((eq y hy.2).1.symm.trans ((ey hy.1).trans (eq y hy.2).2))
    obtain ⟨hd,hy0,ha,hc⟩ := bd x hx
    refine ⟨e,?_⟩
    rw [e, Real.sqrt_mul hd, mul_comm (Real.sqrt (D' x)), mul_assoc]
    exact mul_le_mul (Real.sqrt_le_sqrt ha) hc (by positivity) (by positivity)
  · intro F _ π hπ hπ1 E I _ z a w δ hz ha
    obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp (ha.isOpen_fiber (a 0)) 0 rfl
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hπ.le hπ1).eventually (gt_mem_nhds hε))
    have flat (j : ℕ) (hj : N ≤ j) (y : E) (hy : ‖y‖ ≤ 1) : a (π^j • y) = a 0 := by
      apply ball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hy) (hN j hj)
    refine ⟨N,flat,?_⟩
    intro T _ R A hR
    let S := ∑ i, w i*a 0*T^(δ i)
    have tail : (fun j : ℕ => R^(j+N)*A (j+N)) = fun j => R^j*(R^N*S) := by
      funext j
      have ea : A (j+N) = S := by
        unfold A S
        apply Finset.sum_congr rfl
        intro i _
        rw [flat (j+N) (by omega) (z i) (hz i).le]
      rw [ea,pow_add,mul_assoc]
    have sf : Summable (fun j : ℕ => R^j*A j) := by
      apply (summable_nat_add_iff N).mp
      change Summable (fun j : ℕ => R^(j+N)*A (j+N))
      rw [tail]
      exact (summable_geometric_of_norm_lt_one hR).mul_right _
    refine ⟨sf,?_⟩
    have hn : 1-R ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he, norm_one] at hR
      exact lt_irrefl _ hR
    rw [← sf.sum_add_tsum_nat_add N]
    change (1-R)*((∑ j ∈ Finset.range N, R^j*A j) +
      ∑' j : ℕ, R^(j+N)*A (j+N)) = _
    rw [tail, tsum_mul_right, tsum_geometric_of_norm_lt_one hR, mul_add,
      ← mul_assoc (1-R) (1-R)⁻¹, mul_inv_cancel₀ hn, one_mul]
