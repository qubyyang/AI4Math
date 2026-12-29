import Mathlib

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem hcMass (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
      (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
      (η : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure η]
      (v : X → WithTop ℤ) (d : ℕ)
      (q κ c b B : ℝ)
      (F : Option NNReal → X → ℂ)
      (A : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
      (g : Option NNReal → ℕ → ℕ → Y × X → ℂ) :
    1 < q → 0 < κ → 1 ≤ c → 0 < b → 0 < B →
    (∀ n : ℤ, MeasurableSet {x : X | v x ≤ (n : WithTop ℤ)}) →
    (∀ τ, Measurable (F τ)) →
    (∀ τ n a, Measurable (g τ n a)) →
    (∀ n : ℕ,
      μ {x : X | ((n : ℤ) : WithTop ℤ) ≤ v x} ≤
        ENNReal.ofReal (B * q ^ (-κ * (n : ℝ)))) →
    (∀ n : ℕ, ((A n).card : ℝ) ≤ B * (1 + (n : ℝ)) ^ d) →
    (∀ n a, a ∈ A n → 0 < w n a) →
    (∀ τ n a, a ∈ A n → ∀ y x,
      v x = ((n : ℤ) : WithTop ℤ) → ‖g τ n a (y,x)‖ ≤ B / w n a) →
    (∀ τ n a, a ∈ A n → ∀ y,
      μ {x : X | v x = ((n : ℤ) : WithTop ℤ) ∧ g τ n a (y,x) ≠ 0} ≤
        ENNReal.ofReal (B * q ^ (-κ * (n : ℝ)) * w n a)) →
    (∀ τ (n : ℕ) x, v x = ((n : ℤ) : WithTop ℤ) →
      ENNReal.ofReal ‖F τ x‖ ≤
        ∑ a ∈ A n, MeasureTheory.lintegral η (fun y => ENNReal.ofReal ‖g τ n a (y,x)‖)) →
    ∀ τ (n : ℕ), (∫⁻ x in {x | v x = ((n : ℤ) : WithTop ℤ)}, ENNReal.ofReal ‖F τ x‖ ∂μ) ≤
      ENNReal.ofReal (B^3 * (1 + (n : ℝ))^d * q^(-κ * (n : ℝ))) := by
  classical
  intro hq hk hc hb hB hv hf hg hm ha hw hbound hs hdom
  have qp : 0 < q := by linarith
  let S := fun n : ℕ => {x : X | v x = ((n : ℤ) : WithTop ℤ)}
  have sm (n : ℕ) : MeasurableSet (S n) := by
    have eq : S n = {x | v x ≤ ((n : ℤ) : WithTop ℤ)} \ {x | v x ≤ (↑((n : ℤ)-1) : WithTop ℤ)} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_sdiff]
      cases v x with
      | top => simp
      | coe z => simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe]; omega
    rw [eq]
    exact (hv _).diff (hv _)
  let f := fun τ x => ENNReal.ofReal ‖F τ x‖
  have shell (τ) (n : ℕ) :
      ∫⁻ x in S n, f τ x ∂μ ≤ ENNReal.ofReal (B^3 * (1 + (n : ℝ))^d * q^(-κ * (n : ℝ))) := by
    let G := fun a (p : Y × X) => ENNReal.ofReal ‖g τ n a p‖
    have mg (a) : Measurable (G a) := (hg τ n a).norm.ennreal_ofReal
    refine le_trans (b := ∫⁻ x in S n, ∑ a ∈ A n, ∫⁻ y, G a (y,x) ∂η ∂μ) ?_ ?_
    · exact setLIntegral_mono' (sm n) (fun x hx => hdom τ n x hx)
    rw [lintegral_finsetSum (A n) (f := fun a x => ∫⁻ y, G a (y,x) ∂η)
      (fun a _ => (mg a).lintegral_prod_left')]
    let R := q ^ (-κ * (n : ℝ))
    calc
      _ ≤ ∑ _a ∈ A n, ENNReal.ofReal (B^2 * R) := by
        apply Finset.sum_le_sum
        intro a ha'
        have wa := hw n a ha'
        rw [lintegral_lintegral_swap (f := fun x y => G a (y,x))
          ((mg a).comp measurable_swap).aemeasurable]
        refine le_trans (b := ∫⁻ _y, ENNReal.ofReal (B^2 * R) ∂η) (lintegral_mono ?_) (by simp)
        intro y
        let T := {x : X | g τ n a (y,x) ≠ 0}
        have mt : MeasurableSet T := (measurableSet_eq_fun
          (show Measurable (fun x => g τ n a (y,x)) from (hg τ n a).comp
            (measurable_const.prodMk measurable_id)) (show Measurable (fun _ : X => (0 : ℂ)) from measurable_const)).compl
        calc
          _ ≤ ∫⁻ x in S n, T.indicator (fun _ => ENNReal.ofReal (B / w n a)) x ∂μ := by
            apply setLIntegral_mono' (sm n)
            intro x hx
            by_cases ht : x ∈ T
            · rw [Set.indicator_of_mem ht]
              exact ENNReal.ofReal_le_ofReal (hbound τ n a ha' y x hx)
            · have hz : g τ n a (y,x) = 0 := by simpa [T] using ht
              simp [G, hz]
          _ ≤ _ := by
            rw [lintegral_indicator mt, setLIntegral_const, Measure.restrict_apply mt, Set.inter_comm]
            refine (mul_le_mul_of_nonneg_left (hs τ n a ha' y) bot_le).trans ?_
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B / w n a)]
            apply ENNReal.ofReal_le_ofReal
            dsimp [R]
            exact le_of_eq (by field_simp <;> ring)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        dsimp [R]
        exact (mul_le_mul_of_nonneg_right (ha n) (by positivity : 0 ≤ B^2 * q^(-κ * (n : ℝ)))).trans
          (le_of_eq (by ring))
  exact shell

private theorem hcScalar (q κ c B e t : ℝ) (d m : ℕ) (hq : 1 < q) (hB : 0 < B)
    (ep : 0 < e) (tm : t ≤ (m : ℝ)+1) :
    B^3 * (1+(m : ℝ))^d * q^(-κ*(m : ℝ)) * (B*q^(c*((m : ℝ)+1)))^e ≤
    B^3 * B^e * q^κ * ((1+(m : ℝ))^d * (q^((c+1)*e-κ))^(m+1)) * q^(-e*t) := by
  have qp : 0 < q := by linarith
  rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_mul qp.le (c*((m : ℝ)+1)) e,
    ← Real.rpow_mul_natCast qp.le ((c+1)*e-κ) (m+1), Nat.cast_add, Nat.cast_one]
  calc
    _ = B^3 * B^e * (1+(m : ℝ))^d * q^(-κ*(m : ℝ) + c*((m : ℝ)+1)*e) := by
      rw [Real.rpow_add qp]; ring
    _ ≤ B^3 * B^e * (1+(m : ℝ))^d * q^(κ + ((c+1)*e-κ)*((m : ℝ)+1) + -e*t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      linarith [mul_le_mul_of_nonneg_left tm ep.le]
    _ = _ := by rw [Real.rpow_add qp, Real.rpow_add qp]; ring

private theorem hcEstimate (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (v : X → WithTop ℤ) (d : ℕ) (q κ c B e : ℝ) (F : Option NNReal → X → ℂ)
    (hq : 1 < q) (hB : 0 < B) (ep : 0 < e) (ek : (c+1)*e < κ)
    (hv : ∀ n : ℤ, MeasurableSet {x | v x ≤ (n : WithTop ℤ)})
    (hf : ∀ τ, Measurable (F τ)) (hz : μ {x | v x = ⊤} = 0)
    (shell : ∀ τ (n : ℕ), (∫⁻ x in {x | v x = ((n : ℤ) : WithTop ℤ)}, ENNReal.ofReal ‖F τ x‖ ∂μ) ≤
      ENNReal.ofReal (B^3 * (1 + (n : ℝ))^d * q^(-κ * (n : ℝ))))
    (hsize : ∀ τ (n : ℕ) x, v x ≤ ((n : ℤ) : WithTop ℤ) →
      ‖F τ x‖ ≤ B * q ^ (c * ((n : ℝ) + 1))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ (s : Set X) (t : ℝ),
      (∀ x ∈ s, ∀ m : ℕ, v x ≤ ((m : ℤ) : WithTop ℤ) → t ≤ (m : ℝ)+1) →
      (∫⁻ x in s, (ENNReal.ofReal ‖F τ x‖)^(1+e) ∂μ) ≤ ENNReal.ofReal (K * q^(-e*t)) := by
  classical
  have qp : 0 < q := by linarith
  let S := fun n : ℕ => {x : X | v x = ((n : ℤ) : WithTop ℤ)}
  have sm (n : ℕ) : MeasurableSet (S n) := by
    have eq : S n = {x | v x ≤ ((n : ℤ) : WithTop ℤ)} \ {x | v x ≤ (↑((n : ℤ)-1) : WithTop ℤ)} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_sdiff]
      cases v x with
      | top => simp
      | coe z => simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe]; omega
    rw [eq]
    exact (hv _).diff (hv _)
  let f := fun τ x => ENNReal.ofReal ‖F τ x‖
  let p := 1+e
  have pp : 0 < p := by unfold p; positivity
  let r := q ^ ((c+1)*e-κ)
  have rp : 0 < r := by unfold r; positivity
  have rs : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg rp.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  let D := B^3 * B^e * q^κ
  let u := fun m : ℕ => D * ((1+(m : ℝ))^d * r^(m+1))
  have dp : 0 < D := by unfold D; positivity
  have up (m) : 0 ≤ u m := by unfold u; positivity
  have us : Summable u := by
    have h : Summable (fun m : ℕ => ((↑(m+1) : ℝ)^d * r^(m+1))) :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^d * r^n) 1).mpr
        (summable_pow_mul_geometric_of_norm_lt_one d rs)
    simpa only [u, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using h.mul_left D
  let L := {x : X | v x ≤ ((0 : ℤ) : WithTop ℤ)}
  let M := (B * q^c)^p * (μ L).toReal * q^e
  have mp : 0 ≤ M := by unfold M; positivity
  let K := M + ∑' m, u m
  have kp : 0 ≤ K := add_nonneg mp (tsum_nonneg up)
  have est (τ) (s : Set X) (t : ℝ)
      (ht : ∀ x ∈ s, ∀ m : ℕ, v x ≤ ((m : ℤ) : WithTop ℤ) → t ≤ (m : ℝ)+1) :
      ∫⁻ x in s, (f τ x)^p ∂μ ≤ ENNReal.ofReal (K * q^(-e*t)) := by
    let P := fun x => (f τ x)^p
    let Z := {x : X | v x = ⊤}
    have cover : s ⊆ ((s ∩ L) ∪ (⋃ m, s ∩ S m)) ∪ Z := by
      intro x hx
      by_cases h : v x = ⊤
      · exact Or.inr h
      left
      by_cases hl : x ∈ L
      · exact Or.inl ⟨hx, hl⟩
      right
      obtain ⟨z,hz'⟩ := WithTop.ne_top_iff_exists.mp h
      refine Set.mem_iUnion.mpr ⟨z.toNat,hx,?_⟩
      simp only [L, Set.mem_ofPred_eq, ← hz', WithTop.coe_le_coe] at hl
      simp only [S, Set.mem_ofPred_eq, ← hz', WithTop.coe_eq_coe]
      omega
    have low : ∫⁻ x in s ∩ L, P x ∂μ ≤ ENNReal.ofReal (M * q^(-e*t)) := by
      rcases (s ∩ L).eq_empty_or_nonempty with he|⟨x,hx⟩
      · simp [he]
      have tx : t ≤ 1 := by simpa using ht x hx.1 0 (by simpa using (show v x ≤ ((0 : ℤ) : WithTop ℤ) from hx.2))
      refine (lintegral_mono_set Set.inter_subset_right : ∫⁻ x in s ∩ L, P x ∂μ ≤ ∫⁻ x in L, P x ∂μ).trans ?_
      calc
        _ ≤ ∫⁻ _x in L, (ENNReal.ofReal (B*q^c))^p ∂μ := by
          apply setLIntegral_mono measurable_const
          intro y hy
          apply ENNReal.rpow_le_rpow _ pp.le
          apply ENNReal.ofReal_le_ofReal
          simpa using hsize τ 0 y (by simpa using (show v y ≤ ((0 : ℤ) : WithTop ℤ) from hy))
        _ ≤ _ := by
          rw [setLIntegral_const, ENNReal.ofReal_rpow_of_nonneg (by positivity) pp.le]
          have h1 : 1 ≤ q^e * q^(-e*t) := by
            rw [← Real.rpow_add qp]
            exact Real.one_le_rpow hq.le (by nlinarith)
          unfold M
          rw [mul_assoc _ (q^e), ENNReal.ofReal_mul (by positivity : 0 ≤ (B*q^c)^p * (μ L).toReal),
            ENNReal.ofReal_mul (by positivity : 0 ≤ (B*q^c)^p), ENNReal.ofReal_toReal (measure_ne_top μ L)]
          exact le_mul_of_one_le_right bot_le (by simpa using ENNReal.ofReal_le_ofReal h1)
    have high (m : ℕ) : ∫⁻ x in s ∩ S m, P x ∂μ ≤ ENNReal.ofReal (u m * q^(-e*t)) := by
      rcases (s ∩ S m).eq_empty_or_nonempty with he|⟨x,hx⟩
      · simp [he]
      have tm := ht x hx.1 m (le_of_eq (show v x = ((m : ℤ) : WithTop ℤ) from hx.2))
      let U := B * q^(c*((m : ℝ)+1))
      have U0 : 0 ≤ U := by unfold U; positivity
      refine (lintegral_mono_set Set.inter_subset_right : ∫⁻ x in s ∩ S m, P x ∂μ ≤ ∫⁻ x in S m, P x ∂μ).trans ?_
      calc
        _ ≤ ∫⁻ y in S m, f τ y * (ENNReal.ofReal U)^e ∂μ := by
          apply setLIntegral_mono' (sm m)
          intro y hy
          unfold P p
          rw [ENNReal.rpow_add_of_nonneg 1 e (by norm_num) ep.le, ENNReal.rpow_one]
          exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal (hsize τ m y (le_of_eq hy))) ep.le) bot_le
        _ ≤ _ := by
          rw [lintegral_mul_const (f := f τ) _ (hf τ).norm.ennreal_ofReal, ENNReal.ofReal_rpow_of_nonneg U0 ep.le]
          refine (mul_le_mul_of_nonneg_right (shell τ m) bot_le).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          exact hcScalar q κ c B e t d m hq hB ep tm
    refine (lintegral_mono_set cover).trans ((lintegral_union_le P _ _).trans ?_)
    have z0 : μ Z = 0 := hz
    rw [Measure.restrict_eq_zero.mpr z0, lintegral_zero_measure, add_zero]
    refine (lintegral_union_le P _ _).trans ?_
    unfold K
    rw [add_mul, ENNReal.ofReal_add (by positivity) (mul_nonneg (tsum_nonneg up) (by positivity)),
      ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (up i) (by positivity)) (us.mul_right _)]
    exact add_le_add low ((lintegral_iUnion_le _ P).trans (ENNReal.tsum_le_tsum high))
  exact ⟨K,kp,est⟩

theorem Conjectures.EdgePublic.HcShellIntegralsAndStrongTruncation : (by
  classical
  exact (∀ (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
      (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
      (η : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure η]
      (v : X → WithTop ℤ) (d : ℕ)
      (q κ c b B : ℝ)
      (F : Option NNReal → X → ℂ)
      (A : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
      (g : Option NNReal → ℕ → ℕ → Y × X → ℂ),
    1 < q → 0 < κ → 1 ≤ c → 0 < b → 0 < B →
    (∀ n : ℤ, MeasurableSet {x : X | v x ≤ (n : WithTop ℤ)}) →
    (∀ τ, Measurable (F τ)) →
    (∀ τ n a, Measurable (g τ n a)) →
    (∀ n : ℕ,
      μ {x : X | ((n : ℤ) : WithTop ℤ) ≤ v x} ≤
        ENNReal.ofReal (B * q ^ (-κ * (n : ℝ)))) →
    (∀ n : ℕ, ((A n).card : ℝ) ≤ B * (1 + (n : ℝ)) ^ d) →
    (∀ n a, a ∈ A n → 0 < w n a) →
    (∀ τ n a, a ∈ A n → ∀ y x,
      v x = ((n : ℤ) : WithTop ℤ) → ‖g τ n a (y,x)‖ ≤ B / w n a) →
    (∀ τ n a, a ∈ A n → ∀ y,
      μ {x : X | v x = ((n : ℤ) : WithTop ℤ) ∧ g τ n a (y,x) ≠ 0} ≤
        ENNReal.ofReal (B * q ^ (-κ * (n : ℝ)) * w n a)) →
    (∀ τ (n : ℕ) x, v x = ((n : ℤ) : WithTop ℤ) →
      ENNReal.ofReal ‖F τ x‖ ≤
        ∑ a ∈ A n, MeasureTheory.lintegral η (fun y => ENNReal.ofReal ‖g τ n a (y,x)‖)) →
    (∀ τ (n : ℕ) x, v x ≤ ((n : ℤ) : WithTop ℤ) →
      ‖F τ x‖ ≤ B * q ^ (c * ((n : ℝ) + 1))) →
    (∀ (H : NNReal) (n : ℕ), b * ((n : ℝ) + 1) ≤ (H : ℝ) →
      ∀ x, v x ≤ ((n : ℤ) : WithTop ℤ) → F (some H) x = F none x) →
    ∃ ε C : ℝ, 0 < ε ∧ (c+1)*ε < κ ∧ 0 < C ∧
      (∀ τ (n : ℕ),
        MeasureTheory.lintegral (μ.restrict {x : X | v x = ((n : ℤ) : WithTop ℤ)})
          (fun x => ENNReal.ofReal ‖F τ x‖) ≤
        ENNReal.ofReal (C * (1 + (n : ℝ)) ^ d * q ^ (-κ * (n : ℝ)))) ∧
      (μ {x : X | v x = ⊤} = 0 ∧
        (∀ (n : ℕ) (H : NNReal),
          MeasureTheory.lintegral (μ.restrict {x : X | ((n : ℤ) : WithTop ℤ) ≤ v x})
            (fun x => (ENNReal.ofReal ‖F (some H) x‖) ^ (1+ε)) +
          MeasureTheory.lintegral (μ.restrict {x : X | ((n : ℤ) : WithTop ℤ) ≤ v x})
            (fun x => (ENNReal.ofReal ‖F none x‖) ^ (1+ε)) ≤
          ENNReal.ofReal (C * q ^ (-ε * (n : ℝ)))) ∧
        (∀ τ, MeasureTheory.lintegral μ
          (fun x => (ENNReal.ofReal ‖F τ x‖) ^ (1+ε)) < ⊤)) ∧
      (∀ H : NNReal,
        MeasureTheory.lintegral μ
          (fun x => (ENNReal.ofReal ‖F (some H) x - F none x‖) ^ (1+ε)) ≤
        ENNReal.ofReal (C * q ^ (-(ε / (2*b)) * (H : ℝ)))))) := by
  classical
  intro X Y _ _ μ _ η _ v d q κ c b B F A w g hq hk hc hb hB hv hf hg hm ha hw hbound hs hdom hsize hstable
  have qp : 0 < q := by linarith
  let f := fun τ x => ENNReal.ofReal ‖F τ x‖
  have shell := hcMass X Y μ η v d q κ c b B F A w g hq hk hc hb hB hv hf hg hm ha hw hbound hs hdom
  have hz : μ {x | v x = ⊤} = 0 := by
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ q ^ (-κ)) (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hk))).const_mul B
    apply le_antisymm _ bot_le
    have lim' := (ENNReal.continuous_ofReal.tendsto _).comp lim
    simp only [mul_zero, ENNReal.ofReal_zero] at lim'
    apply ge_of_tendsto lim'
    filter_upwards with n
    refine (measure_mono (show {x | v x = ⊤} ⊆ {x | ((n : ℤ) : WithTop ℤ) ≤ v x} from
      fun x hx => by simp [show v x = ⊤ from hx])).trans ?_
    simpa only [Function.comp_apply, Real.rpow_mul_natCast qp.le] using hm n
  have cp : 0 < c+1 := by linarith
  let e := κ / (2 * (c+1))
  have ep : 0 < e := by unfold e; positivity
  have ek : (c+1)*e < κ := by
    have : (c+1)*e = κ/2 := by unfold e; field_simp
    linarith
  let p := 1+e
  have pp : 0 < p := by unfold p; positivity
  obtain ⟨K,kp,est⟩ := hcEstimate X μ v d q κ c B e F hq hB ep ek hv hf hz shell hsize
  let C := B^3 + 2*K + (2 : ℝ)^e * (2*K)
  have pair (s : Set X) (t : ℝ)
      (ht : ∀ x ∈ s, ∀ m : ℕ, v x ≤ ((m : ℤ) : WithTop ℤ) → t ≤ (m : ℝ)+1) (H : NNReal) :
      (∫⁻ x in s, (f (some H) x)^p ∂μ) + (∫⁻ x in s, (f none x)^p ∂μ) ≤
        ENNReal.ofReal (2*K * q^(-e*t)) := by
    refine (add_le_add (est (some H) s t ht) (est none s t ht)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  refine ⟨e,C,ep,ek,by unfold C; positivity,?_,⟨hz,?_,?_⟩,?_⟩
  · intro τ n
    refine (shell τ n).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold C
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · intro n H
    refine (pair {x | ((n : ℤ) : WithTop ℤ) ≤ v x} n ?_ H).trans (ENNReal.ofReal_le_ofReal ?_)
    · intro x hx m hm'
      have hnm : (n : ℤ) ≤ (m : ℤ) := WithTop.coe_le_coe.mp (le_trans hx hm')
      have hn : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold C
      exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  · intro τ
    have h := est τ Set.univ 0 (by intros; positivity)
    rw [Measure.restrict_univ] at h
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  · intro H
    let s := {x | F (some H) x ≠ F none x}
    have ms : MeasurableSet s := (measurableSet_eq_fun (hf (some H)) (hf none)).compl
    let t := (H : ℝ) / (2*b)
    have ht : ∀ x ∈ s, ∀ m : ℕ, v x ≤ ((m : ℤ) : WithTop ℤ) → t ≤ (m : ℝ)+1 := by
      intro x hx m hxm
      apply (div_le_iff₀ (by positivity : 0 < 2*b)).mpr
      have hlt : (H : ℝ) < b*((m : ℝ)+1) := lt_of_not_ge (fun h => hx (hstable H m h x hxm))
      nlinarith [show 0 ≤ (m : ℝ) by positivity]
    let P := fun x => (f (some H) x)^p + (f none x)^p
    have mf : Measurable (fun x => (f (some H) x)^p) := by
      have h : Measurable (f (some H)) := (hf _).norm.ennreal_ofReal
      fun_prop
    calc
      _ ≤ ∫⁻ x, s.indicator (fun y => (2 : ℝ≥0∞)^e * P y) x ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx]
          have hn : ENNReal.ofReal ‖F (some H) x - F none x‖ ≤ f (some H) x + f none x := by
            unfold f
            rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
          refine (ENNReal.rpow_le_rpow hn pp.le).trans ?_
          simpa only [show p - 1 = e by unfold p; ring, P] using
            ENNReal.rpow_add_le_mul_rpow_add_rpow (f (some H) x) (f none x) (show 1 ≤ p by unfold p; linarith)
        · have he : F (some H) x = F none x := by simpa [s] using hx
          change ENNReal.ofReal ‖F (some H) x - F none x‖ ^ p ≤ _
          rw [he, sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos pp]
          exact bot_le
      _ ≤ _ := by
        rw [lintegral_indicator ms, lintegral_const_mul' ((2 : ℝ≥0∞)^e) P (ENNReal.rpow_ne_top_of_nonneg ep.le (by norm_num))]
        unfold P
        rw [lintegral_add_left mf]
        refine (mul_le_mul_of_nonneg_left (pair s t ht H) bot_le).trans ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ENNReal.ofReal_rpow_of_nonneg (by norm_num) ep.le,
          ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
          show -(e / (2*b)) * (H : ℝ) = -e*t by unfold t; ring]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_add_of_nonneg_left (by positivity : 0 ≤ B^3 + 2*K)
