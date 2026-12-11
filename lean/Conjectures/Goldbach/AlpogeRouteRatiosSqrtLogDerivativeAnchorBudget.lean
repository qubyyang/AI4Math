import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient

namespace AnchorBudgetSeries

open MeasureTheory Set Finset

private theorem powerTail :
    Summable (fun n : ℕ => if 2 ≤ n then (n : ℝ) ^ (-27 / 16 : ℝ) else 0) ∧
      (∑' n : ℕ, if 2 ≤ n then (n : ℝ) ^ (-27 / 16 : ℝ) else 0) ≤ 16 / 11 := by
  let f (x : ℝ) := x ^ (-27 / 16 : ℝ)
  let g (n : ℕ) := if 2 ≤ n then f n else 0
  change Summable g ∧ (∑' n, g n) ≤ 16 / 11
  have hanti : AntitoneOn f (Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    have hx₁ : (1 : ℝ) ≤ x := by simpa using hx
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx₁) hxy (by norm_num)
  have hInt : IntegrableOn f (Ioi ((1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hnn : ∀ x ∈ Ioi ((1 : ℕ) : ℝ), 0 ≤ f x := by
    intro x hx
    have hx₁ : (1 : ℝ) < x := by simpa using hx
    exact Real.rpow_nonneg (zero_lt_one.trans hx₁).le _
  have hshift : (fun n : ℕ => g (n + 2)) = fun n : ℕ => f (n + 1 + 1 : ℕ) := by
    funext n
    dsimp [g]
  have hsF : Summable (fun n : ℕ => f n) := hanti.summable_of_integrableOn_Ioi hInt hnn
  have hsG : Summable g := by
    apply (summable_nat_add_iff 2).mp
    rw [hshift]
    exact (summable_nat_add_iff 2).mpr hsF
  refine ⟨hsG, ?_⟩
  have h0 : ∑ n ∈ range 2, g n = 0 := by
    simp [g, Finset.sum_range_succ]
  rw [← hsG.sum_add_tsum_nat_add 2, h0, zero_add]
  change (∑' n : ℕ, (fun k : ℕ => g (k + 2)) n) ≤ 16 / 11
  rw [hshift]
  refine (hanti.tsum_comp_add_le_integral 1 hInt hnn).trans_eq ?_
  unfold f
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℕ))]
  norm_num



noncomputable def anchored (N : ℕ) (η : ℝ) (m : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt m*(m:ℝ)^(-2+η)*Real.exp (-20*(m:ℝ)/N)

theorem anchored_nonneg (N : ℕ) (η : ℝ) (m : ℕ) : 0 ≤ anchored N η m :=
  mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.exp_nonneg _)

theorem anchored_sum (N : ℕ) {η : ℝ} (hη : η ≤ 1/16) :
    Summable (anchored N η) ∧ (∑' m, anchored N η m) ≤ 8 := by
  let g : ℕ → ℝ := fun m => if 2 ≤ m then (m:ℝ)^(-27/16:ℝ) else 0
  have h : ∀ m : ℕ, anchored N η m ≤ 4*g m := by
    intro m
    by_cases hm : 2 ≤ m
    · have hx : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hx0 := zero_lt_one.trans_le hx
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1/4:ℝ))
      rw [Real.log_rpow hx0] at hlog
      have hΛ : ArithmeticFunction.vonMangoldt m ≤ 4*(m:ℝ)^(1/4:ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (by linarith)
      have hp : (m:ℝ)^(-2+η) ≤ (m:ℝ)^(-31/16:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      have he : Real.exp (-20*(m:ℝ)/N) ≤ 1 := Real.exp_le_one_iff.mpr (by
        apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
        nlinarith)
      unfold anchored
      change _ ≤ 4*(if 2 ≤ m then (m:ℝ)^(-27/16:ℝ) else 0)
      rw [ite_eq_left hm]
      calc
        _ ≤ ArithmeticFunction.vonMangoldt m*(m:ℝ)^(-2+η) :=
          mul_le_of_le_one_right (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (Real.rpow_nonneg hx0.le _)) he
        _ ≤ (4*(m:ℝ)^(1/4:ℝ))*(m:ℝ)^(-31/16:ℝ) :=
          mul_le_mul hΛ hp (Real.rpow_nonneg hx0.le _) (by positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          norm_num
    · have hm' : m = 0 ∨ m = 1 := by omega
      rcases hm' with rfl | rfl <;> simp [anchored,g]
  have hg : Summable g := powerTail.1
  have hsum := Summable.of_nonneg_of_le (anchored_nonneg N η) h (hg.mul_left 4)
  refine ⟨hsum, (hsum.tsum_le_tsum h (hg.mul_left 4)).trans ?_⟩
  rw [tsum_mul_left]
  have hg' : (∑' m : ℕ, g m) ≤ 16/11 := powerTail.2
  linarith

end AnchorBudgetSeries

namespace AnchorBudgetProgression

private noncomputable def mass (N n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * ArithmeticFunction.vonMangoldt n * Real.exp (-20 * (n : ℝ) / (N : ℝ))

private theorem mass_nonneg (N n : ℕ) : 0 ≤ mass N n := by
  unfold mass
  positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

private theorem shape {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x * (1 + x) ≤ Real.exp (19 * x) := by
  have hS : Real.sqrt x ≤ 1 + x := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg x]⟩
  have hE : 1 + x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  calc
    _ ≤ (1 + x) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hS (by positivity)
    _ ≤ Real.exp x ^ 2 := pow_le_pow_left₀ (by positivity) hE 2
    _ = Real.exp (2 * x) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private theorem mass_le {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    mass N n ≤ Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) *
      Real.exp (-((n : ℝ) / (N : ℝ))) := by
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  by_cases hn : n = 0
  · subst n
    simp [mass]
    positivity
  · have hn₀ : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    let x : ℝ := (n : ℝ) / (N : ℝ)
    have hx : 0 < x := div_pos hn₀ hN₀
    have hlog : Real.log (n : ℝ) = Real.log (N : ℝ) + Real.log x := by
      unfold x
      rw [Real.log_div hn₀.ne' hN₀.ne']
      ring
    have hlogx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have hlog' : Real.log (n : ℝ) ≤ (1 + Real.log (N : ℝ)) * (1 + x) := by
      rw [hlog]
      nlinarith only [hlogx, mul_nonneg hL hx.le]
    have hsqrt : Real.sqrt (n : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt x := by
      rw [← Real.sqrt_mul hN₀.le]
      congr 1
      unfold x
      field_simp
    have hexp : -(20 : ℝ) * (n : ℝ) / (N : ℝ) = -20 * x := by unfold x; ring
    calc
      _ ≤ Real.sqrt (n : ℝ) * ((1 + Real.log (N : ℝ)) * (1 + x)) *
          Real.exp (-20 * (n : ℝ) / (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans hlog')
          (Real.sqrt_nonneg _)
      _ = (Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ))) *
          (Real.sqrt x * (1 + x)) * Real.exp (-20 * x) := by
        rw [hsqrt, hexp]
        ring
      _ ≤ (Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ))) *
          Real.exp (19 * x) * Real.exp (-20 * x) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shape hx.le) (by positivity))
        positivity
      _ = _ := by rw [mul_assoc, ← Real.exp_add, show 19 * x + -20 * x = -x by ring]

theorem row (N m d : ℕ) (hN : 2 ≤ N) (hd : 0 < d) (hdN : d ∣ N) :
    Summable (fun n : ℕ => if d ∣ m + n then
      Real.sqrt (n : ℝ) * ArithmeticFunction.vonMangoldt n * Real.exp (-20 * (n : ℝ) / (N : ℝ)) else 0) ∧
    (∑' n : ℕ, if d ∣ m + n then
      Real.sqrt (n : ℝ) * ArithmeticFunction.vonMangoldt n * Real.exp (-20 * (n : ℝ) / (N : ℝ)) else 0) ≤
      2 * (N : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log (N : ℝ)) / (d : ℝ) := by
  classical
  let S : Set ℕ := {n | d ∣ m + n}
  let ix : S → ℕ := fun n => n.val / d
  have hinj : Function.Injective ix := by
    intro n n' hn
    apply Subtype.ext
    have hm : m + n.val ≡ m + n'.val [MOD d] :=
      (Nat.modEq_zero_iff_dvd.mpr n.property).trans (Nat.modEq_zero_iff_dvd.mpr n'.property).symm
    have hmod : n.val % d = n'.val % d := hm.add_left_cancel' m
    have ha := Nat.mod_add_div n.val d
    have hb := Nat.mod_add_div n'.val d
    change n.val / d = n'.val / d at hn
    rw [hmod, hn] at ha
    exact ha.symm.trans hb
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have hd₁ : (d : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < N) hdN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  let r : ℝ := (d : ℝ) / (N : ℝ)
  let z := Real.exp (-r)
  let E := Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ))
  have hr : 0 < r := div_pos hd₀ hN₀
  have hr₁ : r ≤ 1 := (div_le_one hN₀).mpr hd₁
  have hz₀ : 0 < z := Real.exp_pos _
  have hz₁ : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hE : 0 ≤ E := by unfold E; positivity
  have hg : HasSum (fun k : ℕ => E * z ^ k) (E * (1 - z)⁻¹) :=
    (hasSum_geometric_of_lt_one hz₀.le hz₁).mul_left E
  have hle (n : S) : mass N n.val ≤ E * z ^ ix n := by
    refine (mass_le hN n.val).trans ?_
    apply mul_le_mul_of_nonneg_left _ hE
    rw [show z = Real.exp (-r) from rfl, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hdiv : ((d : ℝ) * ((n.val / d : ℕ) : ℝ)) ≤ (n.val : ℝ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n.val d : d * (n.val / d) ≤ n.val)
    have hdiv' := div_le_div_of_nonneg_right hdiv hN₀.le
    dsimp [ix, r]
    linarith only [hdiv', show ((n.val / d : ℕ) : ℝ) * -((d : ℝ) / (N : ℝ)) =
      -((d : ℝ) * ((n.val / d : ℕ) : ℝ) / (N : ℝ)) by ring]
  have hs : Summable (fun n : S => mass N n.val) :=
    (hg.summable.comp_injective hinj).of_nonneg_of_le (fun n => mass_nonneg N n.val) hle
  have hind : S.indicator (mass N) = (fun n => if d ∣ m + n then mass N n else 0) := by
    funext n
    by_cases h : d ∣ m + n <;> simp [S, h]
  change Summable (fun n => if d ∣ m + n then mass N n else 0) ∧
    (∑' n, if d ∣ m + n then mass N n else 0) ≤ _
  rw [← hind]
  refine ⟨summable_subtype_iff_indicator.mp hs, ?_⟩
  rw [← tsum_subtype]
  have hmult : z * (1 + r) ≤ 1 := by
    calc
      _ ≤ z * Real.exp r := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp r]) hz₀.le
      _ = 1 := by unfold z; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hInv : (1 - z)⁻¹ ≤ (1 + r) / r := by
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hz₁)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    nlinarith only [hmult]
  calc
    _ ≤ ∑' k : ℕ, E * z ^ k := hs.tsum_le_tsum_of_inj ix hinj
      (fun k _ => by positivity) hle hg.summable
    _ = E * (1 - z)⁻¹ := hg.tsum_eq
    _ ≤ E * (2 / r) := mul_le_mul_of_nonneg_left
      (hInv.trans (div_le_div_of_nonneg_right (by linarith) hr.le)) hE
    _ = _ := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hN₀,
        ← Real.sqrt_eq_rpow, Real.rpow_one]
      unfold E r
      field_simp

end AnchorBudgetProgression

namespace AnchorBudgetProjection

open scoped BigOperators Classical

/- The exact coefficient formula is adapted from the verified
AlpogeRoutePostGrhPrimitiveMixedProjection proof. -/

private lemma prim_char_sum_eq_K {q : ℕ} [NeZero q] (m n : ℕ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      χ (-1 : ZMod q) * χ (m : ZMod q) * (χ⁻¹) (n : ZMod q)) =
    if (m * n).Coprime q then
      ∑ d ∈ q.divisors.filter (fun d => d ∣ m + n),
        (d.totient : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
    else 0 := by
  classical
  split_ifs with hcop
  · have hm : m.Coprime q := (Nat.coprime_mul_iff_left.mp hcop).1
    have hn : n.Coprime q := (Nat.coprime_mul_iff_left.mp hcop).2
    let u : ∀ d : ℕ, d ∣ q → (ZMod d)ˣ := fun d hd =>
      (-1 : (ZMod d)ˣ) * ZMod.unitOfCoprime m (hm.coprime_dvd_right hd) *
        (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd))⁻¹
    have hu_map : ∀ {c d : ℕ} (hcd : c ∣ d) (hd : d ∣ q),
        ZMod.unitsMap hcd (u d hd) = u c (hcd.trans hd) := by
      intro c d hcd hd
      have h1 : ZMod.unitsMap hcd (-1 : (ZMod d)ˣ) = (-1 : (ZMod c)ˣ) := by
        apply Units.ext
        rw [ZMod.unitsMap_val, Units.val_neg, Units.val_one, Units.val_neg, Units.val_one]
        have hm1 := map_neg (ZMod.castHom hcd (ZMod c)) (1 : ZMod d)
        rw [map_one] at hm1
        simpa [ZMod.castHom_apply] using hm1
      have h2 : ZMod.unitsMap hcd (ZMod.unitOfCoprime m (hm.coprime_dvd_right hd)) =
          ZMod.unitOfCoprime m (hm.coprime_dvd_right (hcd.trans hd)) := by
        apply Units.ext
        rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hcd]
      have h3 : ZMod.unitsMap hcd (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd)) =
          ZMod.unitOfCoprime n (hn.coprime_dvd_right (hcd.trans hd)) := by
        apply Units.ext
        rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hcd]
      simp only [u, map_mul, map_inv, h1, h2, h3]
    have hu_eval : ∀ {d : ℕ} (hd : d ∣ q) (χ : DirichletCharacter ℂ d),
        χ (-1 : ZMod d) * χ (m : ZMod d) * (χ⁻¹) (n : ZMod d) = χ (u d hd : ZMod d) := by
      intro d hd χ
      have hn_unit : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr (hn.coprime_dvd_right hd)
      have hinv : (χ⁻¹) (n : ZMod d) =
          χ (((ZMod.unitOfCoprime n (hn.coprime_dvd_right hd))⁻¹ : (ZMod d)ˣ) : ZMod d) := by
        have hcoe : (n : ZMod d) = (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd) : ZMod d) := by
          rw [ZMod.coe_unitOfCoprime]
        rw [hcoe, MulChar.inv_apply, Ring.inverse_unit]
      rw [hinv, show (m : ZMod d) = (ZMod.unitOfCoprime m (hm.coprime_dvd_right hd) : ZMod d) from
        (ZMod.coe_unitOfCoprime _ _).symm,
        show (-1 : ZMod d) = ((-1 : (ZMod d)ˣ) : ZMod d) by simp,
        ← map_mul, ← map_mul]
      rfl
    have hu_one_iff : ∀ {d : ℕ} (hd : d ∣ q), ((u d hd : ZMod d) = 1) ↔ d ∣ m + n := by
      intro d hd
      set un : (ZMod d)ˣ := ZMod.unitOfCoprime n (hn.coprime_dvd_right hd)
      have hun_val : (un : ZMod d) = (n : ZMod d) := ZMod.coe_unitOfCoprime _ _
      have hu_val : (u d hd : ZMod d) = (-(m : ZMod d)) * (un⁻¹ : (ZMod d)ˣ) := by
        simp [u, un, ZMod.coe_unitOfCoprime]
      rw [hu_val]
      constructor
      · intro h
        have hmul := congrArg (fun x : ZMod d => x * (un : ZMod d)) h
        rw [mul_assoc, Units.inv_mul, mul_one, one_mul, hun_val] at hmul
        have hsum : ((m + n : ℕ) : ZMod d) = 0 := by
          rw [Nat.cast_add, ← hmul, add_neg_cancel]
        exact (ZMod.natCast_eq_zero_iff (m + n) d).mp hsum
      · intro hdvd
        have hsum : ((m + n : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (m + n) d).mpr hdvd
        have hmn : -(m : ZMod d) = (n : ZMod d) := by
          rw [Nat.cast_add] at hsum
          linear_combination -hsum
        rw [hmn, ← hun_val, Units.mul_inv]
    let f : ℕ → ℂ := fun d =>
      if hd : d ∣ q then
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
          χ (u d hd : ZMod d)
      else 0
    let g : ℕ → ℂ := fun d =>
      if hd : d ∣ q then
        ∑ χ : DirichletCharacter ℂ d, χ (u d hd : ZMod d)
      else 0
    have hsum_fg : ∀ d > 0, d ∈ {k : ℕ | k ∣ q} → ∑ c ∈ d.divisors, f c = g d := by
      intro d _ hd
      change d ∣ q at hd
      have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hd⟩
      simp only [g, dite_eq_left hd]
      have hpart :
          (∑ χ : DirichletCharacter ℂ d, χ (u d hd : ZMod d)) =
            ∑ c ∈ d.divisors, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = c),
              χ (u d hd : ZMod d) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun χ _ => Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, NeZero.ne d⟩) _
      rw [hpart]
      apply Finset.sum_congr rfl
      intro c hc_mem
      have hcd : c ∣ d := (Nat.mem_divisors.mp hc_mem).1
      have hc : c ∣ q := hcd.trans hd
      have : NeZero c := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne d) hcd⟩
      simp only [f, dite_eq_left hc]
      refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hcd ψ) ?_ ?_ ?_ ?_
      · intro ψ hψ
        have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [DirichletCharacter.conductor_changeLevel ψ hcd]
        exact hprim
      · intro ψ₁ _ ψ₂ _ heq
        exact DirichletCharacter.changeLevel_injective hcd heq
      · intro χ hχ
        have hcon : χ.conductor = c := (Finset.mem_filter.mp hχ).2
        have hcc : χ.conductor ∣ c := dvd_of_eq hcon
        let ψ : DirichletCharacter ℂ c := DirichletCharacter.changeLevel hcc χ.primitiveCharacter
        refine ⟨ψ, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          show ψ.conductor = c
          rw [DirichletCharacter.conductor_changeLevel χ.primitiveCharacter hcc]
          have hp := χ.primitiveCharacter_isPrimitive
          rw [DirichletCharacter.isPrimitive_def] at hp
          rw [hp, hcon]
        · dsimp only [ψ]
          rw [← DirichletCharacter.changeLevel_trans χ.primitiveCharacter hcc hcd]
          exact χ.changeLevel_primitiveCharacter
      · intro ψ _
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hcd (u d hd),
          ← ZMod.unitsMap_val hcd (u d hd), hu_map hcd hd]
    have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on {k : ℕ | k ∣ q}
      (fun _ _ h1 h2 => h1.trans h2)).mp hsum_fg q (Nat.pos_of_ne_zero (NeZero.ne q)) (dvd_refl q)
    have hfq : f q = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * χ (m : ZMod q) * (χ⁻¹) (n : ZMod q) := by
      simp only [f, dite_eq_left (dvd_refl q)]
      apply Finset.sum_congr rfl
      intro χ _
      exact (hu_eval (dvd_refl q) χ).symm
    rw [← hfq, ← hmob]
    have hanti :
        (∑ x ∈ q.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) * g x.2) =
          ∑ d ∈ q.divisors, g d * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · intro x hx
        have hmem := Nat.mem_divisorsAntidiagonal.mp hx
        exact Nat.mem_divisors.mpr ⟨⟨x.1, by rw [mul_comm]; exact hmem.1.symm⟩, hmem.2⟩
      · intro x hx y hy hxy
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hy' := Nat.mem_divisorsAntidiagonal.mp hy
        have hpos : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero]))
        have hfst : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right hpos (by rw [hx'.1, ← hy'.1, hxy])
        exact Prod.ext hfst hxy
      · intro d hd
        have hd' := Nat.mem_divisors.mp hd
        refine ⟨(q / d, d), ?_, rfl⟩
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hd'.1, hd'.2⟩
      · intro x hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hpos : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero]))
        have hdiv : q / x.2 = x.1 := by
          rw [← hx'.1, Nat.mul_div_cancel x.1 hpos]
        rw [hdiv, mul_comm]
    rw [hanti]
    have hg_eval : ∀ d ∈ q.divisors,
        g d * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) =
          if d ∣ m + n then (d.totient : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) else 0 := by
      intro d hd_mem
      have hd : d ∣ q := (Nat.mem_divisors.mp hd_mem).1
      have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hd⟩
      simp only [g, dite_eq_left hd, DirichletCharacter.sum_characters_eq ℂ (u d hd : ZMod d),
        hu_one_iff hd]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hg_eval, ← Finset.sum_filter]
  · apply Finset.sum_eq_zero
    intro χ _
    have hnot : ¬ (m.Coprime q ∧ n.Coprime q) := by
      rwa [← Nat.coprime_mul_iff_left]
    rw [not_and_or] at hnot
    rcases hnot with hm | hn
    · have hnu : ¬ IsUnit (m : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit χ hnu, mul_zero, zero_mul]
    · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit (χ⁻¹) hnu, mul_zero]


theorem bound {q : ℕ} [NeZero q] (m n : ℕ) :
    ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      χ (-1 : ZMod q) * χ (m : ZMod q) * (star χ) (n : ZMod q)‖ ≤
      ∑ d ∈ q.divisors, if d ∣ m + n then (d.totient : ℝ) else 0 := by
  classical
  simp_rw [MulChar.star_eq_inv]
  rw [prim_char_sum_eq_K]
  split_ifs with hcop
  · rw [Finset.sum_filter]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro d _
    split_ifs with hd
    · rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast]
      have hmo : |((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q / d))
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hmo
    · simp
  · rw [norm_zero]
    apply Finset.sum_nonneg
    intro d _
    split_ifs
    · exact Nat.cast_nonneg _
    · rfl

end AnchorBudgetProjection

noncomputable section
namespace AnchorBudgetWeight

def w (x : ℝ) : ℝ :=
  Real.exp (20*(1-x))*(if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1)))^2

def weight (N : ℕ) (α β : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.1=0 ∨ p.2=0 then 0
  else Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N))*w (((p.1:ℝ)+(p.2:ℝ))/N) *
    ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
    (p.1:ℝ)^(-α)*(p.2:ℝ)^(-β)

def B (N n : ℕ) : ℝ :=
  Real.sqrt (n:ℝ)*ArithmeticFunction.vonMangoldt n*Real.exp (-20*(n:ℝ)/N)

theorem B_nonneg (N n : ℕ) : 0 ≤ B N n :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) (Real.exp_nonneg _)

theorem weight_nonneg (N : ℕ) (α β : ℝ) (p : ℕ × ℕ) : 0 ≤ weight N α β p := by
  unfold weight
  split
  · exact le_rfl
  · unfold w
    positivity [ArithmeticFunction.vonMangoldt_nonneg (n := p.1),
      ArithmeticFunction.vonMangoldt_nonneg (n := p.2)]

private theorem w_bound (u : ℝ) : w u ≤ Real.exp (20*(1-u)) := by
  have hs : |if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))| ≤ 1 := by
    split_ifs with hu
    · norm_num
    · rw [abs_div]
      apply (div_le_one (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu)))).mpr
      exact Real.abs_sin_le_abs
  have hsq : (if u=1 then (1:ℝ) else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1)))^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  unfold w
  exact mul_le_of_le_one_right (Real.exp_nonneg _) hsq

theorem weight_swap (N : ℕ) (α β : ℝ) (p : ℕ × ℕ) :
    weight N α β (p.2,p.1) = weight N β α p := by
  unfold weight
  by_cases h : p.1=0 ∨ p.2=0
  · rw [ite_eq_left h, ite_eq_left (Or.symm h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Or.symm h'))]
    rw [mul_comm ((p.2:ℝ)/N) ((p.1:ℝ)/N), add_comm (p.2:ℝ) (p.1:ℝ)]
    ring

theorem weight_bound (N : ℕ) (hN : 0 < N) (η β : ℝ) (hβ : 0 ≤ β) (p : ℕ × ℕ) :
    weight N (5/2-η) β p ≤
      (Real.exp 20/(N:ℝ))*AnchorBudgetSeries.anchored N η p.1*B N p.2 := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  by_cases hp : p.1=0 ∨ p.2=0
  · rw [weight, ite_eq_left hp]
    exact mul_nonneg (mul_nonneg (by positivity) (AnchorBudgetSeries.anchored_nonneg _ _ _)) (B_nonneg _ _)
  obtain ⟨hm,hn⟩ := not_or.mp hp
  have hm0 : 0 < (p.1:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hn1 : 1 ≤ (p.2:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpow : (p.2:ℝ)^(-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  rw [weight, ite_eq_right hp]
  calc
    _ ≤ Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N))*w (((p.1:ℝ)+(p.2:ℝ))/N) *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        (p.1:ℝ)^(-(5/2-η)) := by
      apply mul_le_of_le_one_right _ hpow
      unfold w
      positivity [ArithmeticFunction.vonMangoldt_nonneg (n := p.1),
        ArithmeticFunction.vonMangoldt_nonneg (n := p.2)]
    _ ≤ Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N))*Real.exp (20*(1-((p.1:ℝ)+(p.2:ℝ))/N)) *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        (p.1:ℝ)^(-(5/2-η)) := by
      gcongr
      exact w_bound _
    _ = _ := by
      have hs : Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N)) =
          Real.sqrt (p.1:ℝ) * Real.sqrt (p.2:ℝ)/(N:ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_div (by positivity), div_mul_div_comm, Real.mul_self_sqrt hNR.le]
      have he : Real.exp (20*(1-((p.1:ℝ)+(p.2:ℝ))/N)) =
          Real.exp 20*Real.exp (-20*(p.1:ℝ)/N)*Real.exp (-20*(p.2:ℝ)/N) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have ht : Real.sqrt (p.1:ℝ)*(p.1:ℝ)^(-(5/2-η)) = (p.1:ℝ)^(-2+η) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm0]
        congr 1
        ring
      rw [hs, he]
      unfold AnchorBudgetSeries.anchored B
      rw [← ht]
      ring

end AnchorBudgetWeight
end

open scoped BigOperators

namespace AnchorBudgetSum

theorem bound (q : ℕ) (A B : ℕ → ℝ) (a b c : ℝ)
    (hA₀ : ∀ m, 0 ≤ A m) (hB₀ : ∀ n, 0 ≤ B n)
    (hA : Summable A) (hAa : (∑' m, A m) ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hRow : ∀ d ∈ q.divisors, ∀ m : ℕ,
      Summable (fun n : ℕ => if d ∣ m+n then B n else 0) ∧
      (∑' n : ℕ, if d ∣ m+n then B n else 0) ≤ b/(d:ℝ))
    (F : ℕ × ℕ → ℂ)
    (hF : ∀ p, ‖F p‖ ≤ c*A p.1*B p.2*
      (∑ d ∈ q.divisors, if d ∣ p.1+p.2 then (d.totient:ℝ) else 0)) :
    ‖∑' p, F p‖ ≤ c*a*b*q.divisors.card := by
  classical
  let R (d m n : ℕ) : ℝ := if d ∣ m+n then B n else 0
  let J (d : ℕ) (p : ℕ × ℕ) : ℝ := A p.1 * R d p.1 p.2
  have hR₀ (d m n : ℕ) : 0 ≤ R d m n := by
    dsimp only [R]
    split
    · exact hB₀ n
    · exact le_rfl
  have hJ₀ (d : ℕ) (p : ℕ × ℕ) : 0 ≤ J d p := mul_nonneg (hA₀ _) (hR₀ _ _ _)
  have hJ (d : ℕ) (hd : d ∈ q.divisors) : Summable (J d) := by
    apply (summable_prod_of_nonneg (hJ₀ d)).2
    refine ⟨fun m => (hRow d hd m).1.mul_left (A m), ?_⟩
    simp only [J, tsum_mul_left]
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hA₀ m) (tsum_nonneg (hR₀ d m)))
      (fun m => mul_le_mul_of_nonneg_left (hRow d hd m).2 (hA₀ m)) (hA.mul_right _)
  have hJsum (d : ℕ) (hd : d ∈ q.divisors) :
      (∑' p, J d p) ≤ a * (b/(d:ℝ)) := by
    rw [(hJ d hd).tsum_prod]
    simp only [J, tsum_mul_left]
    have hS : Summable (fun m => A m * ∑' n, R d m n) := by
      simpa only [J, tsum_mul_left] using ((summable_prod_of_nonneg (hJ₀ d)).1 (hJ d hd)).2
    calc
      _ ≤ ∑' m : ℕ, A m * (b/(d:ℝ)) :=
        hS.tsum_le_tsum
          (fun m => mul_le_mul_of_nonneg_left (hRow d hd m).2 (hA₀ m)) (hA.mul_right _)
      _ = (∑' m, A m)*(b/(d:ℝ)) := tsum_mul_right
      _ ≤ _ := mul_le_mul_of_nonneg_right hAa (div_nonneg hb (Nat.cast_nonneg _))
  have ha : 0 ≤ a := (tsum_nonneg hA₀).trans hAa
  have hterm (d : ℕ) (hd : d ∈ q.divisors) :
      c*(d.totient:ℝ)*(∑' p, J d p) ≤ c*a*b := by
    have ht : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have hd' : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    calc
      _ ≤ (c*(d.totient:ℝ))*(a*(b/(d:ℝ))) :=
        mul_le_mul_of_nonneg_left (hJsum d hd) (by positivity)
      _ ≤ (c*(d:ℝ))*(a*(b/(d:ℝ))) := by gcongr
      _ = _ := by field_simp
  have hmaj (p : ℕ × ℕ) :
      ‖F p‖ ≤ ∑ d ∈ q.divisors, c*(d.totient:ℝ)*J d p := by
    refine (hF p).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [J,R]
    split_ifs <;> ring
  have hSummable : Summable (fun p : ℕ × ℕ => ∑ d ∈ q.divisors, c*(d.totient:ℝ)*J d p) :=
    summable_sum fun d hd => (hJ d hd).mul_left _
  have hNorm := Summable.of_nonneg_of_le (fun p => norm_nonneg (F p)) hmaj hSummable
  calc
    _ ≤ ∑' p, ‖F p‖ := norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' p : ℕ × ℕ, ∑ d ∈ q.divisors, c*(d.totient:ℝ)*J d p :=
      hNorm.tsum_le_tsum hmaj hSummable
    _ = ∑ d ∈ q.divisors, c*(d.totient:ℝ)*(∑' p, J d p) := by
      rw [Summable.tsum_finsetSum (fun d hd => (hJ d hd).mul_left (c*(d.totient:ℝ)))]
      simp_rw [tsum_mul_left]
    _ ≤ ∑ d ∈ q.divisors, c*a*b := Finset.sum_le_sum hterm
    _ = _ := by simp [mul_comm]

end AnchorBudgetSum

noncomputable section
namespace AnchorBudgetRows

open AnchorBudgetWeight MeasureTheory

open scoped Classical

def coeff (q : ℕ) [NeZero q] (p : ℕ × ℕ) : ℂ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
    χ (-1 : ZMod q)*χ (p.1 : ZMod q)*(star χ) (p.2 : ZMod q)

private theorem first (N q : ℕ) (hN : 2 ≤ N) (hqd : q ∣ N)
    {η : ℝ} (hη : η ≤ 1/16) (β : ℝ) (hβ : 0 ≤ β)
    (k : ℕ × ℕ → ℂ)
    (hk : ∀ p, ‖k p‖ ≤ ∑ d ∈ q.divisors,
        if d ∣ p.1+p.2 then (d.totient:ℝ) else 0) :
    ‖∑' p : ℕ × ℕ, (weight N (5/2-η) β p : ℂ)*k p‖ ≤
      16*Real.exp 20*Real.sqrt (N:ℝ)*(1+Real.log (N:ℝ))*(q.divisors.card:ℝ) := by
  have hN₀ : 0 < N := by omega
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN₀
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hA := AnchorBudgetSeries.anchored_sum N hη
  let b : ℝ := 2*(N:ℝ)^(3/2 : ℝ)*(1+Real.log (N:ℝ))
  let c : ℝ := Real.exp 20/(N:ℝ)
  have hrows (d : ℕ) (hd : d ∈ q.divisors) (m : ℕ) :
      Summable (fun n : ℕ => if d ∣ m+n then B N n else 0) ∧
      (∑' n : ℕ, if d ∣ m+n then B N n else 0) ≤ b/(d:ℝ) :=
    AnchorBudgetProgression.row N m d hN (Nat.pos_of_mem_divisors hd)
      ((Nat.dvd_of_mem_divisors hd).trans hqd)
  have hterm (p : ℕ × ℕ) :
      ‖(weight N (5/2-η) β p : ℂ)*k p‖ ≤ c*AnchorBudgetSeries.anchored N η p.1*B N p.2*
        (∑ d ∈ q.divisors, if d ∣ p.1+p.2 then (d.totient:ℝ) else 0) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _ _ _)]
    exact mul_le_mul (weight_bound N hN₀ η β hβ p) (hk p) (norm_nonneg _)
      (by dsimp [c]; positivity [AnchorBudgetSeries.anchored_nonneg N η p.1, B_nonneg N p.2])
  refine (AnchorBudgetSum.bound q (AnchorBudgetSeries.anchored N η) (B N) 8 b c
    (AnchorBudgetSeries.anchored_nonneg N η) (B_nonneg N) hA.1 hA.2 (by dsimp [b]; positivity)
    (by dsimp [c]; positivity) hrows _ hterm).trans_eq ?_
  have he : (N:ℝ)^(3/2:ℝ) = Real.sqrt (N:ℝ)*(N:ℝ) := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add_one hNR.ne', ← Real.sqrt_eq_rpow]
  dsimp [b,c]
  rw [he]
  field_simp
  ring

theorem bound (N q : ℕ) [NeZero q] (hN : 2 ≤ N) (hqd : q ∣ N)
    {η : ℝ} (_hη₀ : 0 < η) (hη₁ : η ≤ 1/16) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α = 5/2-η ∨ β = 5/2-η) :
    ‖∑' p : ℕ×ℕ, (AnchorBudgetWeight.weight N α β p : ℂ)*coeff q p‖ ≤
      16*Real.exp 20*Real.sqrt (N:ℝ)*(1+Real.log (N:ℝ))*(q.divisors.card:ℝ) := by
  have hk (p : ℕ × ℕ) :
      ‖coeff q p‖ ≤ ∑ d ∈ q.divisors, if d ∣ p.1+p.2 then (d.totient:ℝ) else 0 :=
    AnchorBudgetProjection.bound (q := q) p.1 p.2
  rcases h with rfl | rfl
  · exact first N q hN hqd hη₁ β hβ (coeff q) hk
  · let e : ℕ × ℕ ≃ ℕ × ℕ := Equiv.prodComm _ _
    let k (p : ℕ × ℕ) := coeff q (e p)
    have hke (p : ℕ × ℕ) :
        ‖k p‖ ≤ ∑ d ∈ q.divisors, if d ∣ p.1+p.2 then (d.totient:ℝ) else 0 := by
      simpa only [k, e, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm] using hk (e p)
    have hs : (∑' p : ℕ × ℕ, (weight N α (5/2-η) p : ℂ)*coeff q p) =
        ∑' p : ℕ × ℕ, (weight N (5/2-η) α p : ℂ)*k p := by
      rw [← e.tsum_eq (fun p : ℕ × ℕ => (weight N α (5/2-η) p : ℂ)*coeff q p)]
      apply tsum_congr
      intro p
      change (weight N α (5/2-η) (p.2,p.1) : ℂ)*k p = _
      rw [weight_swap]
    rw [hs]
    exact first N q hN hqd hη₁ α hα k hke

end AnchorBudgetRows
end

namespace AnchorBudgetScalar

open Finset

private def coefficient (p : ℕ) : ℕ :=
  if p = 2 then 41 else if p = 3 then 10 else if p = 5 then 4 else
    if p = 7 then 3 else if p = 11 then 2 else if p = 13 then 2 else 1

private theorem coefficient_positive (p : ℕ) : 1 ≤ coefficient p := by
  unfold coefficient
  split_ifs <;> decide

private theorem coefficient_default {p : ℕ}
    (hp : p ∉ ({2, 3, 5, 7, 11, 13} : Finset ℕ)) : coefficient p = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp [coefficient, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]

private theorem growth {a : ℕ} (ha : 5 ≤ a) : (a + 2) ^ 4 ≤ 2 * (a + 1) ^ 4 := by
  have h := Nat.pow_le_pow_left (show 6 * (a + 2) ≤ 7 * (a + 1) by omega) 4
  simp only [mul_pow] at h
  norm_num at h
  omega

private theorem local_bound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ 4 ≤ coefficient p * p ^ a := by
  have hp₂ := hp.two_le
  induction a with
  | zero => simpa using coefficient_positive p
  | succ a ih =>
    change (a + 2) ^ 4 ≤ coefficient p * p ^ (a + 1)
    by_cases ha : a < 5
    · by_cases hp₁ : p < 16
      · interval_cases p <;> norm_num at hp
        all_goals interval_cases a <;> norm_num [coefficient]
      · have hp16 : 16 ≤ p := by omega
        have hc : coefficient p = 1 := by
          apply coefficient_default
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          omega
        have he : (a + 2) ^ 4 ≤ (16 : ℕ) ^ (a + 1) := by
          interval_cases a <;> norm_num
        rw [hc, one_mul]
        exact he.trans (Nat.pow_le_pow_left hp16 _)
    · calc
        _ ≤ 2 * (a + 1) ^ 4 := growth (by omega)
        _ ≤ 2 * (coefficient p * p ^ a) := Nat.mul_le_mul_left _ ih
        _ ≤ p * (coefficient p * p ^ a) := Nat.mul_le_mul_right _ hp₂
        _ = _ := by rw [pow_succ]; ring

private theorem coefficient_prod_bound (P : Finset ℕ) :
    ∏ p ∈ P, coefficient p ≤ 19680 := by
  let Q : Finset ℕ := {2, 3, 5, 7, 11, 13}
  calc
    _ ≤ ∏ p ∈ P ∪ Q, coefficient p :=
      Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left fun p _ _ =>
        coefficient_positive p
    _ = ∏ p ∈ Q, coefficient p :=
      (Finset.prod_subset Finset.subset_union_right fun _ _ hp => coefficient_default hp).symm
    _ = _ := by norm_num [Q, coefficient, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]

theorem tau_bound (N : ℕ) (hN : 0 < N) :
    (N.divisors.card : ℝ) ≤ 12 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hN0 := hN.ne'
  have hp : N.divisors.card ^ 4 ≤ 12 ^ 4 * N := calc
    _ = ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ 4 := by
      rw [Nat.card_divisors hN0, Finset.prod_pow]
    _ ≤ ∏ p ∈ N.primeFactors, coefficient p * p ^ N.factorization p :=
      Finset.prod_le_prod fun p hp => local_bound (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ N.primeFactors, coefficient p) * N := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hN0]
    _ ≤ _ := Nat.mul_le_mul_right N ((coefficient_prod_bound _).trans (by norm_num))
  have hpR : (N.divisors.card : ℝ) ^ (4 : ℕ) ≤ (12 : ℝ) ^ (4 : ℕ) * N := by
    exact_mod_cast hp
  have hr := Real.rpow_le_rpow (by positivity) hpR (by norm_num : 0 ≤ (1 / 4 : ℝ))
  have hleft : (((N.divisors.card : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ)) = (N.divisors.card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hright : (((12 : ℝ) ^ (4 : ℕ)) * (N : ℝ)) ^ (1 / 4 : ℝ) =
      12 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  simpa only [hleft, hright] using hr

theorem divisor_sum_le (N : ℕ) (hN : 0 < N) :
    (∑ q ∈ N.divisors, (q.divisors.card : ℝ)) ≤ 144 * Real.sqrt (N : ℝ) := by
  have hsum : (∑ q ∈ N.divisors, q.divisors.card) ≤ N.divisors.card ^ 2 := calc
    _ ≤ ∑ _q ∈ N.divisors, N.divisors.card :=
      Finset.sum_le_sum fun q hq =>
        Finset.card_le_card (Nat.divisors_subset_of_dvd hN.ne' (Nat.dvd_of_mem_divisors hq))
    _ = _ := by simp [pow_two]
  have hsumR : (∑ q ∈ N.divisors, (q.divisors.card : ℝ)) ≤ (N.divisors.card : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast hsum
  calc
    _ ≤ _ := hsumR
    _ ≤ (12 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_bound N hN) 2
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N), Real.sqrt_eq_rpow]
      norm_num

/- Base-point estimates from DirectDiagonalBound.scalar, Goldbach commit
   8b2c2e438dd17daad8315c7f57bbef9041d991e0. -/
private theorem scale {n φ : ℝ} (hn : 4000000000000000000 ≤ n) (hφ : 0 < φ)
    (hv : n / φ ≤ 8 * n ^ (1 / 160 : ℝ)) :
    48 * 144 * Real.exp 20 * (1 + Real.log n) / φ ≤ 1 / 2048 := by
  let M : ℝ := 4000000000000000000
  let z := n / M
  have hM : 0 < M := by norm_num [M]
  have hn0 : 0 < n := hM.trans_le hn
  have hz : 1 ≤ z := (le_div_iff₀ hM).2 (by simpa using hn)
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have he : n = M * z := by
    dsimp only [z]
    rw [mul_div_cancel₀ _ hM.ne']
  have hlogM : Real.log M ≤ 44 := by
    apply (Real.log_le_iff_le_exp hM).2
    calc
      M ≤ (27 / 10 : ℝ) ^ 44 := by norm_num [M]
      _ ≤ (Real.exp 1) ^ 44 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp 44 := by norm_num [← Real.exp_nat_mul]
  have hlog : 1 + Real.log n ≤ 45 * z ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz0 (1 / 4 : ℝ))
    rw [Real.log_rpow hz0] at h
    have h1 := Real.one_le_rpow hz (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [he, Real.log_mul hM.ne' hz0.ne']
    linarith
  have hn1 : 1 ≤ n := (show (1 : ℝ) ≤ M by norm_num [M]).trans hn
  have hlog0 : 0 ≤ 1 + Real.log n := add_nonneg zero_le_one (Real.log_nonneg hn1)
  have hroot : M ^ (1 / 160 : ℝ) ≤ 4 / 3 := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos hM.le (by norm_num) (by norm_num)]
    norm_num [M]
  have hv' : n / φ ≤ (32 / 3) * z ^ (1 / 160 : ℝ) := by
    calc
      _ ≤ 8 * n ^ (1 / 160 : ℝ) := hv
      _ = 8 * M ^ (1 / 160 : ℝ) * z ^ (1 / 160 : ℝ) := by
        rw [he, Real.mul_rpow hM.le hz0.le, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hroot]) (by positivity)
  have hexp : Real.exp 20 ≤ 500000000 := by
    calc
      _ = (Real.exp 1) ^ 20 := by norm_num [← Real.exp_nat_mul]
      _ ≤ (272 / 100 : ℝ) ^ 20 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  have hzpow : z ^ (1 / 4 : ℝ) * z ^ (1 / 160 : ℝ) ≤ z := by
    rw [← Real.rpow_add hz0]
    exact (Real.rpow_le_rpow_of_exponent_le hz
      (by norm_num : (1 / 4 : ℝ) + 1 / 160 ≤ 1)).trans_eq (Real.rpow_one z)
  calc
    _ = (48 * 144 * Real.exp 20 * (1 + Real.log n) * (n / φ)) / n := by
      field_simp
    _ ≤ (48 * 144 * 500000000 * (45 * z ^ (1 / 4 : ℝ)) * ((32 / 3) * z ^ (1 / 160 : ℝ))) / n := by
      gcongr
    _ = ((48 * 144 * 500000000 * 45 * (32 / 3)) *
        (z ^ (1 / 4 : ℝ) * z ^ (1 / 160 : ℝ))) / n := by ring
    _ ≤ ((48 * 144 * 500000000 * 45 * (32 / 3)) * z) / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzpow (by norm_num)) hn0.le
    _ = (48 * 144 * 500000000 * 45 * (32 / 3)) / M := by
      rw [he]
      field_simp
    _ ≤ _ := by norm_num [M]

theorem normalize (N : ℕ) (hN : 4000000000000000000 ≤ N)
    (hv : (N : ℝ) / (N.totient : ℝ) ≤ 8 * (N : ℝ) ^ (1 / 160 : ℝ)) :
    48 * Real.exp 20 * (1 + Real.log (N : ℝ)) *
      (∑ q ∈ N.divisors, (q.divisors.card : ℝ)) /
      (Real.sqrt (N : ℝ) * (N.totient : ℝ)) ≤ 1 / 2048 := by
  have hN0 : 0 < N := by omega
  have hNR : (4000000000000000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by linarith)
  calc
    _ ≤ 48 * Real.exp 20 * (1 + Real.log (N : ℝ)) * (144 * Real.sqrt (N : ℝ)) /
        (Real.sqrt (N : ℝ) * (N.totient : ℝ)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (divisor_sum_le N hN0) (by positivity)) (by positivity)
    _ = 48 * 144 * Real.exp 20 * (1 + Real.log (N : ℝ)) / (N.totient : ℝ) := by
      field_simp

    _ ≤ _ := scale hNR hφ hv

end AnchorBudgetScalar

open MeasureTheory
open scoped BigOperators Classical

set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) =>
      deriv χ.LFunction s/χ.LFunction s
    let pairs := fun (q : ℕ) [NeZero q] (α β : ℝ) (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q)*D q χ (s+α)*D q (star χ) (t+β)
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∀ N : ℕ, 4000000000000000000 ≤ N →
      let α := 5/2-η
      let f := fun (q : ℕ) [NeZero q] (p : ℝ × ℝ) =>
        let s := line η p.1
        let t := line η p.2
        (N : ℂ)^(s+t)*W s t *
          (pairs q α 0 s t+pairs q 0 α s t-pairs q α α s t)
      ‖(∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
        if hq : q = 0 then 0 else ∫ p : ℝ × ℝ, @f q ⟨hq⟩ p) /
        (((N : ℝ)*(N.totient : ℝ)*(2*Real.pi)^2 : ℝ) : ℂ)‖ ≤ 1/2048) := by
  classical
  intro _GRH _sinc _w _W _line _D _pairs hGRH η hη₀ hη₁ N hN α f
  have hN₂ : 2 ≤ N := by omega
  have hN₀ : 0 < N := by omega
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hα' : α ≤ 5 / 2 := by dsimp [α]; linarith
  let C : ℂ := (((2 * Real.pi)^2 : ℝ) : ℂ)
  let Q := N.divisors.filter (fun q => 25 ≤ q)
  let raw (q : ℕ) : ℂ :=
    if hq : q = 0 then 0 else ∫ p : ℝ × ℝ, @f q ⟨hq⟩ p
  let B (q : ℕ) : ℝ :=
    16 * Real.exp 20 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) * (q.divisors.card : ℝ)
  let F (q : ℕ) [NeZero q] (a b : ℝ) (p : ℝ × ℝ) : ℂ :=
    let s := _line η p.1
    let t := _line η p.2
    (N : ℂ)^(s + t) * _W s t * _pairs q a b s t
  let G (q : ℕ) [NeZero q] (a b : ℝ) (p : ℕ × ℕ) : ℂ :=
    (AnchorBudgetWeight.weight N a b p : ℂ) * AnchorBudgetRows.coeff q p
  have hinv (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ℝ)
      (ha : 0 ≤ a) (ha' : a ≤ 5 / 2) (hb : 0 ≤ b) (hb' : b ≤ 5 / 2) :
      MeasureTheory.Integrable (F q a b) ∧ Summable (G q a b) ∧
        (∫ p : ℝ × ℝ, F q a b p) / C = ∑' p : ℕ × ℕ, G q a b p := by
    simpa only [F, G, C, _line, _W, _w, _sinc, _pairs, _D, AnchorBudgetWeight.weight, AnchorBudgetWeight.w,
      AnchorBudgetRows.coeff, Complex.ofReal_re] using
      (Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin
        hGRH N q hN₂ hq η hη₀ hη₁ a b ha ha' hb hb')
  have hrow (q : ℕ) (hq : q ∈ Q) : ‖raw q / C‖ ≤ 3 * B q := by
    have hqd : q ∣ N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1
    have hq25 : 25 ≤ q := (Finset.mem_filter.mp hq).2
    have hq₀ : q ≠ 0 := by omega
    let inst : NeZero q := ⟨hq₀⟩
    have hq₃ : 3 ≤ q := by omega
    have hzero : (0 : ℝ) ≤ 5 / 2 := by norm_num
    obtain ⟨i₁, _, e₁⟩ := hinv q hq₃ α 0 hα hα' le_rfl hzero
    obtain ⟨i₂, _, e₂⟩ := hinv q hq₃ 0 α le_rfl hzero hα hα'
    obtain ⟨i₃, _, e₃⟩ := hinv q hq₃ α α hα hα' hα hα'
    have hf : @f q inst = F q α 0 + F q 0 α - F q α α := by
      funext p
      simp only [f, F, Pi.add_apply, Pi.sub_apply, mul_sub, mul_add]
    have hraw :
        raw q / C = (∑' p : ℕ × ℕ, G q α 0 p) +
          (∑' p : ℕ × ℕ, G q 0 α p) - (∑' p : ℕ × ℕ, G q α α p) := by
      simp only [raw, dite_eq_right hq₀]
      rw [hf, MeasureTheory.integral_sub' (i₁.add i₂) i₃, MeasureTheory.integral_add' i₁ i₂,
        sub_div, add_div, e₁, e₂, e₃]
    have b₁ : ‖∑' p : ℕ × ℕ, G q α 0 p‖ ≤ B q :=
      AnchorBudgetRows.bound N q hN₂ hqd hη₀ hη₁ α 0 hα le_rfl (Or.inl rfl)
    have b₂ : ‖∑' p : ℕ × ℕ, G q 0 α p‖ ≤ B q :=
      AnchorBudgetRows.bound N q hN₂ hqd hη₀ hη₁ 0 α le_rfl hα (Or.inr rfl)
    have b₃ : ‖∑' p : ℕ × ℕ, G q α α p‖ ≤ B q :=
      AnchorBudgetRows.bound N q hN₂ hqd hη₀ hη₁ α α hα hα (Or.inl rfl)
    rw [hraw]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith only [b₁, b₂, b₃]
  have hsum :
      ‖∑ q ∈ Q, raw q / C‖ ≤
        48 * Real.exp 20 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) *
          (∑ q ∈ N.divisors, (q.divisors.card : ℝ)) := by
    calc
      _ ≤ ∑ q ∈ Q, 3 * B q := (norm_sum_le _ _).trans (Finset.sum_le_sum hrow)
      _ ≤ ∑ q ∈ N.divisors, 3 * B q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun q _ _ => ?_)
        have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
        dsimp [B]
        positivity
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        dsimp [B]
        ring
  have hden :
      (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi)^2 : ℝ) : ℂ) =
        C * ((N : ℂ) * (N.totient : ℂ)) := by
    dsimp [C]
    push_cast
    ring
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN₀
  have hsqrt := Real.sqrt_pos.2 hNR
  have hcancel :
      Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * (N.totient : ℝ)) =
        (N : ℝ) * (N.totient : ℝ) := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt hNR.le]
  change ‖(∑ q ∈ Q, raw q) /
    (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi)^2 : ℝ) : ℂ)‖ ≤ 1 / 2048
  rw [hden, ← div_div, Finset.sum_div Q raw C, norm_div, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  calc
    _ = 48 * Real.exp 20 * (1 + Real.log (N : ℝ)) *
           (∑ q ∈ N.divisors, (q.divisors.card : ℝ)) /
             (Real.sqrt (N : ℝ) * (N.totient : ℝ)) := by
      rw [← hcancel]
      calc
        _ = Real.sqrt (N : ℝ) *
            (48 * Real.exp 20 * (1 + Real.log (N : ℝ)) *
              (∑ q ∈ N.divisors, (q.divisors.card : ℝ))) /
            (Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * (N.totient : ℝ))) := by congr 1; ring
        _ = _ := mul_div_mul_left _ _ hsqrt.ne'
    _ ≤ _ := AnchorBudgetScalar.normalize N hN (SqrtPrincipalEndpoint.totient_bound hN₀)
