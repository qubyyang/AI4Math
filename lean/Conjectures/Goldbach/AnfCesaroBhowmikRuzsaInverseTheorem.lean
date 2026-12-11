import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

open scoped BigOperators

private lemma rh_to_halfPlane (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hre hs1 hz
  have hnottriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have heq := hRH s hz hnottriv hs1
  linarith

private lemma bhowmik_core
    (hPsi : ∀ x : ℝ, (73.2 : ℝ) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    ∀ Θ : ℝ, (1 : ℝ) / 2 ≤ Θ → Θ < 1 →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℕ, 2 ≤ X →
          |((Finset.Icc 1 X).sum R) - (X : ℝ) ^ 2 / 2| ≤ C * (X : ℝ) ^ (1 + Θ + ε)) →
      (∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, 0 < C' ∧
        ∀ X : ℕ, 2 ≤ X →
          |((Finset.Icc 1 X).sum Λ) - (X : ℝ)| ≤ C' * (X : ℝ) ^ (Θ + ε))) := by
  classical
  dsimp only
  let mangoldt : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  have hmangoldt (m : ℕ) : mangoldt m = ArithmeticFunction.vonMangoldt m := by
    have hpow : (∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime) ↔
        IsPrimePow m := by
      constructor
      · rintro ⟨k, hk, heq, hp⟩
        exact (isPrimePow_nat_iff m).2 ⟨m.minFac, k, hp, (Finset.mem_Icc.1 hk).1, heq⟩
      · intro hm
        obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).1 hm
        rw [hp.pow_minFac hk.ne']
        have hkm : k ≤ p ^ k :=
          k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le k)
        exact ⟨k, Finset.mem_Icc.2 ⟨hk, hkm⟩, rfl, hp⟩
    simp only [mangoldt, ArithmeticFunction.vonMangoldt_apply, hpow]
  intro Θ hΘ _ _ ε hε
  let error : ℕ → ℝ := fun X =>
    |(∑ m ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt m) - (X : ℝ)|
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ X ∈ Finset.Icc (2 : ℕ) 73, error X ≤ M := by
    have hsmall : (Finset.Icc (2 : ℕ) 73).Nonempty := ⟨2, by decide⟩
    exact ⟨(Finset.Icc (2 : ℕ) 73).sup' hsmall error, fun _ hX => Finset.le_sup' error hX⟩
  let C : ℝ := max ((2 / ε) ^ 2) (max 1 M)
  have hC_upper : max 1 M ≤ C := le_max_right _ _
  have hC : 0 < C := zero_lt_one.trans_le ((le_max_left 1 M).trans hC_upper)
  refine ⟨C, hC, ?_⟩
  intro X hX
  change |(∑ m ∈ Finset.Icc 1 X, mangoldt m) - (X : ℝ)| ≤ _
  simp only [hmangoldt]
  change error X ≤ _
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxpos : (0 : ℝ) < X := zero_lt_one.trans_le hx
  by_cases hlarge : 74 ≤ X
  · have hx74 : (74 : ℝ) ≤ X := by exact_mod_cast hlarge
    have hsch := hPsi (X : ℝ) (by linarith)
    rw [Nat.floor_natCast] at hsch
    let y : ℝ := (X : ℝ) ^ (ε / 2)
    have hy : 0 < y := Real.rpow_pos_of_pos hxpos _
    have hlogy : Real.log y = (ε / 2) * Real.log (X : ℝ) :=
      Real.log_rpow hxpos _
    have hlog_mul : Real.log (X : ℝ) * (ε / 2) ≤ y := by
      linarith [Real.log_le_sub_one_of_pos hy]
    have hlog : Real.log (X : ℝ) ≤ (2 / ε) * y := by
      calc
        Real.log (X : ℝ) ≤ y / (ε / 2) :=
          (le_div_iff₀ (half_pos hε)).2 hlog_mul
        _ = (2 / ε) * y := by rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm y]
    have hy_sq : y ^ 2 = (X : ℝ) ^ ε := by
      dsimp [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      rw [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
    have hlog_sq : Real.log (X : ℝ) ^ 2 ≤ (2 / ε) ^ 2 * (X : ℝ) ^ ε := by
      calc
        Real.log (X : ℝ) ^ 2 ≤ ((2 / ε) * y) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg hx) hlog 2
        _ = _ := by rw [mul_pow, hy_sq]
    have hdenom : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    calc
      error X ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 / (8 * Real.pi) := hsch
      _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 :=
        div_le_self (by positivity) hdenom
      _ ≤ Real.sqrt (X : ℝ) * ((2 / ε) ^ 2 * (X : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg _)
      _ = (2 / ε) ^ 2 * (X : ℝ) ^ (1 / 2 + ε) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_add hxpos]
        ring
      _ ≤ (2 / ε) ^ 2 * (X : ℝ) ^ (Θ + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx (add_le_add_left hΘ ε)) (sq_nonneg _)
      _ ≤ C * (X : ℝ) ^ (Θ + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hxpos.le _)
  · have hmem : X ∈ Finset.Icc (2 : ℕ) 73 := Finset.mem_Icc.2 ⟨hX, by omega⟩
    have hpow : (1 : ℝ) ≤ (X : ℝ) ^ (Θ + ε) :=
      Real.one_le_rpow hx (by linarith)
    calc
      error X ≤ M := hM X hmem
      _ ≤ C := (le_max_right 1 M).trans hC_upper
      _ ≤ C * (X : ℝ) ^ (Θ + ε) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hC.le

theorem Conjectures.Goldbach.AnfCesaroBhowmikRuzsaInverseTheorem : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    ∀ Θ : ℝ, (1 : ℝ) / 2 ≤ Θ → Θ < 1 →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℕ, 2 ≤ X →
          |((Finset.Icc 1 X).sum R) - (X : ℝ) ^ 2 / 2| ≤ C * (X : ℝ) ^ (1 + Θ + ε)) →
      (∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, 0 < C' ∧
        ∀ X : ℕ, 2 ≤ X →
          |((Finset.Icc 1 X).sum Λ) - (X : ℝ)| ≤ C' * (X : ℝ) ^ (Θ + ε))) :=
  bhowmik_core (Conjectures.Goldbach.RhSchoenfeldPsi (rh_to_halfPlane riemannHypothesis))
