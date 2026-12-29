import Mathlib

open MeasureTheory

theorem Conjectures.EdgePublic.TothLastTestsAndOrbitCount : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
∀ β : ℝ, 0 < β →
let X := (Fin d → ℤ)
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (π : Ω → Equiv.Perm X) (T : ℕ → Finset X) (R₀ : ℕ),
(∀ x y, MeasurableSet {ω | π ω x = y}) →

let walk := fun ω n (x : X) => Nat.iterate (π ω : X → X) n x
let free := fun ω x => ∀ n : ℕ, 0 < n → walk ω n x ≠ x
let separate := fun (ω : Ω) (k : ℕ) (z : Fin k → X) =>
  (∀ i, free ω (z i)) ∧
  (∀ i j, i ≠ j → ∀ m n : ℕ, walk ω m (z i) ≠ walk ω n (z j))

let same := fun ω x y => ∃ i j : ℕ, walk ω i x = walk ω j y
let lastPts := fun (ω : Ω) (S : Finset X) =>
  S.filter (fun x => ∀ n : ℕ, 0 < n → walk ω n x ∉ S)
let returned := fun R ω => (T R).card - (lastPts ω (T R)).card
(∀ R, R₀ ≤ R →
  (∀ x ∈ T R, ∀ i, |x i| ≤ (R : ℤ)) ∧
  a * β * (R : ℝ) ^ (d - 2) ≤ ((T R).card : ℝ) ∧
  MeasureTheory.integral μ (fun ω => (2 : ℝ) ^ (returned R ω)) ≤
    (9 / 8 : ℝ) ^ (T R).card) →
(∀ ω (S : Finset X),
  (∀ x ∈ lastPts ω S, free ω x) ∧
  (∀ y ∈ S, free ω y → ∃! x, x ∈ lastPts ω S ∧ same ω y x)) ∧
(∀ R, R₀ ≤ R →
  let mass := c * β * (R : ℝ) ^ (d - 2)
  (μ {ω | (T R).card ≤ 2 * returned R ω}).toReal ≤
    ((9 / 8 : ℝ) / Real.sqrt 2) ^ (T R).card ∧
  (μ {ω | ¬ (∃ k : ℕ, mass ≤ (k : ℝ) ∧ ∃ z : Fin k → X,
    (∀ i j, |z i j| ≤ (R : ℤ)) ∧ separate ω k z)}).toReal ≤ Real.exp (-mass)) ∧
μ {ω | ¬ (∀ k : ℕ, ∃ z : Fin k → X, separate ω k z)} = 0)) := by
  classical
  intro d hd a ha
  refine ⟨a / 8, by positivity, ?_⟩
  intro β hb X Ω inst μ prob π T R₀ hm walk free separate same lastPts returned H
  have cancel (ω : Ω) (x y : X) (i j : ℕ) (h : i ≤ j)
      (e : walk ω i x = walk ω j y) : x = walk ω (j-i) y := by
    apply (π ω).injective.iterate i
    change walk ω i x = walk ω i (walk ω (j-i) y)
    rw [e]
    unfold walk
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le h]
  have uniq (ω : Ω) (S : Finset X) (x y : X)
      (hx : x ∈ lastPts ω S) (hy : y ∈ lastPts ω S)
      (h : same ω x y) : x = y := by
    obtain ⟨i,j,e⟩ := h
    obtain ⟨xs,xl⟩ := Finset.mem_filter.mp hx
    obtain ⟨ys,yl⟩ := Finset.mem_filter.mp hy
    rcases lt_trichotomy i j with l|l|l
    · exact False.elim (yl (j-i) (by omega) ((cancel ω x y i j l.le e) ▸ xs))
    · subst j
      exact (π ω).injective.iterate i e
    · exact False.elim (xl (i-j) (by omega) ((cancel ω y x j i l.le e.symm) ▸ ys))
  have lf (ω : Ω) (S : Finset X) (x : X) (hx : x ∈ lastPts ω S) : free ω x := by
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hx
    intro n hn e
    exact hl n hn (e.symm ▸ hs)
  constructor
  · intro ω S
    refine ⟨lf ω S, ?_⟩
    intro y hy fy
    let f := fun n => walk ω n y
    have inj : Function.Injective f := by
      intro i j e
      rcases lt_trichotomy i j with l|l|l
      · exact (fy (j-i) (by omega) (cancel ω y y i j l.le e).symm).elim
      · exact l
      · exact (fy (i-j) (by omega) (cancel ω y y j i l.le e.symm).symm).elim
    have fin : (f ⁻¹' (↑S : Set X)).Finite := S.finite_toSet.preimage inj.injOn
    obtain ⟨m,hm',hmax⟩ := fin.exists_maximalFor id _ ⟨0,hy⟩
    have last : f m ∈ lastPts ω S := by
      refine Finset.mem_filter.mpr ⟨hm', ?_⟩
      intro n hn h
      have hmem : n+m ∈ f ⁻¹' (↑S : Set X) := by
        change f (n+m) ∈ S
        simpa only [f, walk, Function.iterate_add_apply] using h
      have he : n+m ≤ m := hmax hmem (show m ≤ n+m by omega)
      omega
    refine ⟨f m, ⟨last, m, 0, rfl⟩, ?_⟩
    rintro x ⟨hx,i,j,e⟩
    apply uniq ω S x (f m) hx last
    refine ⟨m+j,i,?_⟩
    unfold f
    unfold walk at e ⊢
    rw [Function.iterate_add_apply, ← e, ← Function.iterate_add_apply,
      Nat.add_comm m i, Function.iterate_add_apply]
  let mass := fun R : ℕ => a / 8 * β * (R : ℝ) ^ (d-2)
  let bad := fun R => {ω | (T R).card ≤ 2 * returned R ω}
  have bound (R : ℕ) (hr : R₀ ≤ R) :
      μ.real (bad R) ≤ ((9/8 : ℝ) / Real.sqrt 2) ^ (T R).card := by
    have mw (n : ℕ) (x y : X) : Measurable (fun ω => walk ω n x = y) := by
      induction n generalizing x with
      | zero => exact measurable_const (a := x = y)
      | succ n ih =>
        have eq : (fun ω => walk ω (n+1) x = y) =
            (fun ω => ∃ z : X, π ω x = z ∧ walk ω n z = y) := by
          funext ω
          simp [walk, Function.iterate_succ_apply]
        rw [eq]
        exact Measurable.exists fun z => (measurableSet_setOfPred.mp (hm x z)).and (ih z)
    have mp (x : X) : Measurable (fun ω => ∀ n : ℕ, 0 < n → walk ω n x ∉ T R) := by
      apply Measurable.forall
      intro n
      apply Measurable.imp measurable_const
      apply Measurable.not
      have eq : (fun ω => walk ω n x ∈ T R) =
          (fun ω => ∃ y : X, walk ω n x = y ∧ y ∈ T R) := by
        funext ω
        simp
      rw [eq]
      exact Measurable.exists fun y => (mw n x y).and measurable_const
    have mc : Measurable (fun ω => (lastPts ω (T R)).card) := by
      have eq : (fun ω => (lastPts ω (T R)).card) =
          (fun ω => ∑ x ∈ T R, if (∀ n : ℕ, 0 < n → walk ω n x ∉ T R) then (1 : ℕ) else 0) := by
        funext ω
        simp [Finset.sum_boole, lastPts]
      rw [eq]
      exact Finset.measurable_sum _ fun x _ => Measurable.ite (mp x).setOf measurable_const measurable_const
    have mf : Measurable (fun ω => (2 : ℝ) ^ returned R ω) :=
      (measurable_of_countable (fun k : ℕ => (2 : ℝ)^((T R).card-k))).comp mc
    have hi : Integrable (fun ω => (2 : ℝ) ^ returned R ω) μ := by
      refine Integrable.of_bound mf.aestronglyMeasurable ((2 : ℝ)^(T R).card) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => by change 0 ≤ (2:ℝ)^returned R ω; positivity) hi
      (Real.sqrt 2 ^ (T R).card)).trans (H R hr).2.2)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω h
    change Real.sqrt 2 ^ (T R).card ≤ (2:ℝ)^returned R ω
    calc
      _ ≤ Real.sqrt 2 ^ (2 * returned R ω) :=
        pow_le_pow_right₀ (by norm_num [Real.one_le_sqrt]) h
      _ = _ := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
  have tail (R : ℕ) (hr : R₀ ≤ R) : μ.real (bad R) ≤ Real.exp (-mass R) := by
    have hq : (9/8 : ℝ) / Real.sqrt 2 ≤ Real.exp (-(1/8 : ℝ)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_le_iff₀ (by positivity)]
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    refine (bound R hr).trans ((pow_le_pow_left₀ (by positivity) hq _).trans ?_)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    unfold mass
    linarith [(H R hr).2.1]
  have good (R : ℕ) (hr : R₀ ≤ R) (ω : Ω) (hw : ω ∉ bad R)
      (k : ℕ) (hk : k ≤ (lastPts ω (T R)).card) :
      ∃ z : Fin k → X, (∀ i j, |z i j| ≤ (R : ℤ)) ∧ separate ω k z := by
    let L := lastPts ω (T R)
    let e : Fin k ↪ L := (Fin.castLEEmb hk).trans (Finset.equivFin L).symm.toEmbedding
    refine ⟨fun i => (e i).val, fun i => (H R hr).1 _ (Finset.mem_filter.mp (e i).property).1,
      fun i => lf ω (T R) _ (e i).property, ?_⟩
    intro i j hij m n he
    exact hij (e.injective (Subtype.ext (uniq ω (T R) _ _ (e i).property (e j).property ⟨m,n,he⟩)))
  have size (R : ℕ) (hr : R₀ ≤ R) (ω : Ω) (hw : ω ∉ bad R) :
      mass R ≤ ((lastPts ω (T R)).card : ℝ) := by
    change ¬ (T R).card ≤ 2 * ((T R).card - (lastPts ω (T R)).card) at hw
    have hn : (T R).card ≤ 8 * (lastPts ω (T R)).card := by omega
    have hc : ((T R).card : ℝ) ≤ 8 * ((lastPts ω (T R)).card : ℝ) := by exact_mod_cast hn
    unfold mass
    linarith [(H R hr).2.1]
  constructor
  · intro R hr
    refine ⟨bound R hr, le_trans ?_ (tail R hr)⟩
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hw
    by_contra h
    exact hw ⟨_, size R hr ω h, good R hr ω h _ le_rfl⟩
  let fail := fun k : ℕ => {ω | ¬ ∃ z : Fin k → X, separate ω k z}
  have null (k : ℕ) : μ (fail k) = 0 := by
    by_contra hn
    have hp : 0 < μ.real (fail k) := ENNReal.toReal_pos hn (measure_ne_top _ _)
    obtain ⟨r,hr⟩ := exists_nat_gt (max (k : ℝ) (μ.real (fail k))⁻¹ / (a / 8 * β))
    let R := r + R₀ + 1
    have hR : R₀ ≤ R := by unfold R; omega
    have hpow : (R : ℝ) ≤ (R : ℝ)^(d-2) := by
      have h1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by unfold R; omega)
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ d-2 by omega)
    have hmR : max (k : ℝ) (μ.real (fail k))⁻¹ < mass R := by
      have hrr : (r : ℝ) ≤ R := by exact_mod_cast (show r ≤ R by unfold R; omega)
      rw [div_lt_iff₀ (by positivity), mul_comm (r : ℝ)] at hr
      exact hr.trans_le (mul_le_mul_of_nonneg_left (hrr.trans hpow) (by positivity))
    obtain ⟨hk,hi⟩ := max_lt_iff.mp hmR
    have sub : fail k ⊆ bad R := by
      intro ω hw
      by_contra h
      have hle := hk.le.trans (size R hR ω h)
      obtain ⟨z,_,hz⟩ := good R hR ω h k (by exact_mod_cast hle)
      exact hw ⟨z,hz⟩
    have hu := (measureReal_mono (μ := μ) sub).trans (tail R hR)
    rw [Real.exp_neg] at hu
    have hl : (μ.real (fail k))⁻¹ < Real.exp (mass R) :=
      hi.trans_le (by linarith [Real.add_one_le_exp (mass R)])
    exact (not_lt_of_ge hu) (by simpa [one_div] using one_div_lt_one_div_of_lt (by positivity : 0 < (μ.real (fail k))⁻¹) hl)
  refine measure_mono_null (t := ⋃ k, fail k) ?_ (measure_iUnion_null null)
  intro ω hw
  apply Set.mem_iUnion.mpr
  exact not_forall.mp hw
