import Mathlib

namespace RoughBarrierAux

open Real

private theorem log_step {x : ℝ} (hx : 1 ≤ x) :
    1 / (x + 1) ≤ log (x + 1) - log x ∧ log (x + 1) - log x ≤ 1 / x := by
  have h : 0 < x := by linarith
  have h' : 0 < x + 1 := by positivity
  rw [← Real.log_div h'.ne' h.ne']
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos h' h))
    rw [inv_div]
    exact le_of_eq (by field_simp <;> ring)
  · refine (Real.log_le_sub_one_of_pos (div_pos h' h)).trans ?_
    exact le_of_eq (by field_simp <;> ring)

private theorem prefix_bounds (f : ℕ → ℝ) (hf : ∀ k, 1 ≤ k → |f k| ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    |∑ k ∈ Finset.Icc 1 n, f k / (k : ℝ)| ≤ 1 + log (n : ℝ) ∧
    |∑ k ∈ Finset.Icc 1 n, f k * log (k : ℝ) / (k : ℝ)| ≤
      log (n : ℝ) ^ 2 / 2 + log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [hf 1 le_rfl]
  | succ n hn ih =>
    have hx : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨hl, hu⟩ := log_step hx
    have hlog : 0 ≤ log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have ht : |f (n + 1) / ((n : ℝ) + 1)| ≤ log ((n : ℝ) + 1) - log (n : ℝ) := by
      rw [abs_div, abs_of_pos hp]
      exact (div_le_div_of_nonneg_right (hf _ (by omega)) hp.le).trans hl
    have hdiff : log ((n : ℝ) + 1) - log (n : ℝ) ≤ 1 :=
      hu.trans (by simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hx)
    have hzero : 0 ≤ log ((n : ℝ) + 1) - log (n : ℝ) :=
      le_trans (by positivity) hl
    constructor
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.cast_add, Nat.cast_one]
      refine (abs_add_le _ _).trans ((add_le_add ih.1 ht).trans ?_)
      linarith
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.cast_add, Nat.cast_one]
      have hw' : |f (n + 1) * log ((n : ℝ) + 1) / ((n : ℝ) + 1)| ≤
          (log ((n : ℝ) + 1) - log (n : ℝ)) * log ((n : ℝ) + 1) := by
        rw [← div_mul_eq_mul_div₀, abs_mul, abs_of_nonneg hlog]
        exact mul_le_mul_of_nonneg_right ht hlog
      refine (abs_add_le _ _).trans ((add_le_add ih.2 hw').trans ?_)
      nlinarith only [hzero, mul_le_mul_of_nonneg_left hdiff hzero]

private theorem abel (f w E : ℕ → ℝ) (X M : ℕ) (hM : X ≤ M)
    (hend : ∀ n, X ≤ n → |(∑ k ∈ Finset.Icc 1 n, f k) * w n| ≤ E n)
    (hstep : ∀ n, X ≤ n →
      |(∑ k ∈ Finset.Icc 1 n, f k) * (w n - w (n + 1))| ≤ E n - E (n + 1)) :
    |∑ k ∈ Finset.Icc 1 M, f k * w k| ≤
      |∑ k ∈ Finset.Icc 1 X, f k * w k| + |(∑ k ∈ Finset.Icc 1 X, f k) * w X| + E X := by
  let S (n : ℕ) := ∑ k ∈ Finset.Icc 1 n, f k
  let T (n : ℕ) := ∑ k ∈ Finset.Icc 1 n, f k * w k
  have aux (n : ℕ) (hn : X ≤ n) :
      |T n - S n * w n| + E n ≤ |T X| + |S X * w X| + E X := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [sub_eq_add_neg]
      have ht := abs_add_le (T X) (-(S X * w X))
      rw [abs_neg] at ht
      exact add_le_add ht le_rfl
    | succ n hn ih =>
      have hid : T (n + 1) - S (n + 1) * w (n + 1) =
          T n - S n * w n + S n * (w n - w (n + 1)) := by
        dsimp only [T, S]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        ring
      rw [hid]
      have hs : |S n * (w n - w (n + 1))| ≤ E n - E (n + 1) := hstep n hn
      linarith only [ih, hs, abs_add_le (T n - S n * w n) (S n * (w n - w (n + 1)))]
  calc
    |T M| = |T M - S M * w M + S M * w M| := by rw [sub_add_cancel]
    _ ≤ |T M - S M * w M| + |S M * w M| := abs_add_le _ _
    _ ≤ |T M - S M * w M| + E M := add_le_add le_rfl (hend M hM)
    _ ≤ _ := aux M hM

private theorem potential_step (p : ℕ) (r : ℝ → ℝ)
    (hr : ∀ a b : ℝ, 0 < a → a ≤ b → (b - a) / b ^ p ≤ r a - r b)
    {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ≤ 1) (ht' : t ≤ b - a) :
    1 / a ^ p * t ≤ (1 / a ^ p + r a) - (1 / b ^ p + r b) := by
  have hd := one_div_le_one_div_of_le (pow_pos ha p) (pow_le_pow_left₀ ha.le hab p)
  have h₁ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hd)
  have h₂ := div_le_div_of_nonneg_right ht' (pow_pos (ha.trans_le hab) p).le
  have h₃ : 1 / b ^ p * t ≤ r a - r b := by
    rw [div_mul_eq_mul_div₀, one_mul]
    exact h₂.trans (hr a b ha hab)
  linarith only [h₁, h₃]

private theorem weight_step (u : ℝ → ℝ)
    (hu : ∀ a b : ℝ, 1 ≤ a → a ≤ b → u a ≤ u b ∧ u b - u a ≤ (b - a) * u a)
    {x : ℝ} (hx : 1 ≤ x) (ha : 1 ≤ log x) (hpos : 0 ≤ u (log x)) :
    0 ≤ u (log x) / x - u (log (x + 1)) / (x + 1) ∧
    u (log x) / x - u (log (x + 1)) / (x + 1) ≤ u (log x) / x * (1 / (x + 1)) := by
  have hx' : 0 < x := by linarith
  have hy : 0 < x + 1 := by positivity
  obtain ⟨hl, hh⟩ := log_step hx
  have hab : log x ≤ log (x + 1) := sub_nonneg.mp (le_trans (by positivity) hl)
  obtain ⟨hu₁, hu₂⟩ := hu _ _ ha hab
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_div_iff₀ hy hx']
    have hd : (u (log (x + 1)) - u (log x)) * x ≤ u (log x) := by
      apply (le_div_iff₀ hx').mp
      exact hu₂.trans ((mul_le_mul_of_nonneg_right hh hpos).trans_eq (by ring))
    linarith only [hd]
  · calc
      _ ≤ u (log x) / x - u (log x) / (x + 1) :=
        sub_le_sub_left (div_le_div_of_nonneg_right hu₁ hy.le) _
      _ = _ := by field_simp <;> ring

private theorem log_abel (f : ℕ → ℝ) (X M : ℕ) (C : ℝ)
    (hX : 3 ≤ X) (hM : X ≤ M) (hC : 0 ≤ C)
    (hs : ∀ n, X ≤ n → |∑ k ∈ Finset.Icc 1 n, f k| ≤ C * (n : ℝ) / log (n : ℝ) ^ 3)
    (p : ℕ) (u r : ℝ → ℝ)
    (hu : ∀ a : ℝ, 1 ≤ a → 0 ≤ u a ∧ u a / a ^ 3 = 1 / a ^ p)
    (hd : ∀ a b : ℝ, 1 ≤ a → a ≤ b → u a ≤ u b ∧ u b - u a ≤ (b - a) * u a)
    (hr₀ : ∀ a : ℝ, 0 < a → 0 ≤ r a)
    (hr : ∀ a b : ℝ, 0 < a → a ≤ b → (b - a) / b ^ p ≤ r a - r b) :
    |∑ k ∈ Finset.Icc 1 M, f k * u (log (k : ℝ)) / (k : ℝ)| ≤
      |∑ k ∈ Finset.Icc 1 X, f k * u (log (k : ℝ)) / (k : ℝ)| +
        C * (2 / log (X : ℝ) ^ p + r (log (X : ℝ))) := by
  let w (n : ℕ) := u (log (n : ℝ)) / (n : ℝ)
  let E (n : ℕ) := C * (1 / log (n : ℝ) ^ p + r (log (n : ℝ)))
  have hx (n : ℕ) (hn : X ≤ n) : (3 : ℝ) ≤ n := by
    exact_mod_cast hX.trans hn
  have ha (n : ℕ) (hn : X ≤ n) : 1 ≤ log (n : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith [hx n hn] : 0 < (n : ℝ))).mpr
      (Real.exp_one_lt_three.le.trans (hx n hn))
  have hw (n : ℕ) (hn : X ≤ n) : 0 ≤ w n :=
    div_nonneg (hu _ (ha n hn)).1 (Nat.cast_nonneg n)
  have hb (n : ℕ) (hn : X ≤ n) :
      |∑ k ∈ Finset.Icc 1 n, f k| * w n ≤ C * (1 / log (n : ℝ) ^ p) := by
    have hn' : 0 < (n : ℝ) := by linarith [hx n hn]
    calc
      _ ≤ C * (n : ℝ) / log (n : ℝ) ^ 3 * w n :=
        mul_le_mul_of_nonneg_right (hs n hn) (hw n hn)
      _ = C * (u (log (n : ℝ)) / log (n : ℝ) ^ 3) := by
        dsimp only [w]
        rw [div_mul_div_comm, mul_right_comm C (n : ℝ) (u (log (n : ℝ))),
          mul_div_mul_right _ _ hn'.ne', mul_div_assoc]
      _ = _ := by rw [(hu _ (ha n hn)).2]
  have he (n : ℕ) (hn : X ≤ n) : |(∑ k ∈ Finset.Icc 1 n, f k) * w n| ≤ E n := by
    rw [abs_mul, abs_of_nonneg (hw n hn)]
    exact (hb n hn).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hr₀ _ (by linarith [ha n hn]))) hC)
  have hi (n : ℕ) (hn : X ≤ n) :
      |(∑ k ∈ Finset.Icc 1 n, f k) * (w n - w (n + 1))| ≤ E n - E (n + 1) := by
    have hx' : 1 ≤ (n : ℝ) := by linarith [hx n hn]
    have ha' : 0 < log (n : ℝ) := by linarith [ha n hn]
    have hwd : 0 ≤ w n - w (n + 1) ∧
        w n - w (n + 1) ≤ w n * (1 / ((n : ℝ) + 1)) := by
      simpa only [w, Nat.cast_add, Nat.cast_one] using
        weight_step u hd hx' (ha n hn) (hu _ (ha n hn)).1
    have hl := (log_step hx').1
    have hab : log (n : ℝ) ≤ log ((n : ℝ) + 1) :=
      sub_nonneg.mp (le_trans (by positivity) hl)
    have ht : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      linarith
    rw [abs_mul, abs_of_nonneg hwd.1]
    calc
      _ ≤ |∑ k ∈ Finset.Icc 1 n, f k| * (w n * (1 / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hwd.2 (abs_nonneg _)
      _ ≤ C * (1 / log (n : ℝ) ^ p) * (1 / ((n : ℝ) + 1)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb n hn) (by positivity)
      _ ≤ E n - E (n + 1) := by
        dsimp only [E]
        rw [Nat.cast_add, Nat.cast_one, ← mul_sub, mul_assoc]
        exact mul_le_mul_of_nonneg_left (potential_step p r hr ha' hab ht hl) hC
  have h := abel f w E X M hM he hi
  rw [abs_mul, abs_of_nonneg (hw X le_rfl)] at h
  have h' := h.trans (add_le_add (add_le_add le_rfl (hb X le_rfl)) le_rfl)
  simp only [w, E, ← mul_div_assoc] at h'
  exact h'.trans (le_of_eq (by ring))

private theorem remainder_three (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ^ 3 ≤ 1 / (2 * a ^ 2) - 1 / (2 * b ^ 2) := by
  have hb := ha.trans_le hab
  calc
    _ ≤ (b - a) / (a * b ^ 2) := by
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
      rw [pow_succ' b 2]
      exact mul_le_mul_of_nonneg_right hab (sq_nonneg _)
    _ ≤ _ := by
      field_simp
      nlinarith only [sq_nonneg (b - a)]

private theorem remainder_two (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ^ 2 ≤ 1 / a - 1 / b := by
  have hb := ha.trans_le hab
  calc
    _ ≤ (b - a) / (a * b) := by
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_right hab hb.le
    _ = _ := by field_simp <;> ring

private theorem collapse (H : ℕ) (hH : 1 ≤ H) :
    ∑ e ∈ H.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) *
      ∑ g ∈ (H / e).divisors, (1 : ℝ) / (g : ℝ) = 1 := by
  let A : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  let Z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
  let I : ArithmeticFunction ℝ := ArithmeticFunction.id
  have hAZ : A * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  calc
    _ = (A * (Z * I)) H / (H : ℝ) := by
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun i j => A i * (Z * I) j), Finset.sum_div]
      refine Finset.sum_congr rfl fun e he => ?_
      have he' : (e : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors he)).ne'
      have hZI : (Z * I) (H / e) = ∑ g ∈ (H / e).divisors, I g :=
        ArithmeticFunction.coe_zeta_mul_apply
      rw [hZI, ← Nat.sum_div_divisors (H / e) (fun d => I d),
        Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg' : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hg)).ne'
      change (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) * (1 / (g : ℝ)) =
        (ArithmeticFunction.moebius e : ℝ) * (↑((H / e) / g) : ℝ) / (H : ℝ)
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hg) hg',
        Nat.cast_div (Nat.dvd_of_mem_divisors he) he']
      field_simp <;> ring
    _ = 1 := by
      rw [← mul_assoc, hAZ, one_mul]
      exact div_self hH'

private theorem parseval (m s : ℕ) (chi : Fin m → Fin s → ℂ) (phi : ℝ)
    (h : ∀ a b : Fin s, ∑ i : Fin m, chi i a * star (chi i b) =
      if a = b then (phi : ℂ) else 0) (c : Fin s → ℂ) :
    ∑ i : Fin m, ‖∑ a : Fin s, c a * chi i a‖ ^ 2 = phi * ∑ a : Fin s, ‖c a‖ ^ 2 := by
  have hn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, hn, star_sum, star_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : Fin s, c a * star (c b) * (∑ i : Fin m, chi i a * star (chi i b)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring

end RoughBarrierAux

open RoughBarrierAux

theorem Conjectures.Goldbach.RoughEffectiveSiegelBarrierAndCharMoment : (by
  classical
  exact
    (∀ (f : ℕ → ℝ) (X0 M : ℕ) (C3 : ℝ),
      3 ≤ X0 → X0 ≤ M → 0 ≤ C3 →
      (∀ k, 1 ≤ k → |f k| ≤ 1) →
      (∀ n, X0 ≤ n → |∑ k ∈ Finset.Icc 1 n, f k| ≤ C3 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3) →
      |∑ k ∈ Finset.Icc 1 M, f k / (k : ℝ)| ≤
        1 + Real.log (X0 : ℝ) +
          C3 * (2 / (Real.log (X0 : ℝ)) ^ 3 + 1 / (2 * (Real.log (X0 : ℝ)) ^ 2)) ∧
      |∑ k ∈ Finset.Icc 1 M, f k * Real.log (k : ℝ) / (k : ℝ)| ≤
        (Real.log (X0 : ℝ)) ^ 2 / 2 + Real.log (X0 : ℝ) +
          C3 * (2 / (Real.log (X0 : ℝ)) ^ 2 + 1 / Real.log (X0 : ℝ))) ∧
    (∀ (q L1 dL beta K1 K2 c0 : ℝ),
      1 < q → 0 < L1 → 0 < K1 → 0 < K2 → 0 < c0 → 0 < beta → beta < 1 →
      L1 ≤ K1 * Real.log q →
      1 / L1 ≤ 2 * Real.log q →
      |dL / L1 ^ 2| ≤ K2 * (Real.log q) ^ 2 →
      c0 / (1 - beta) ≤ |dL / L1| →
      1 / (2 * Real.log q) ≤ L1 ∧ c0 / (K1 * K2 * (Real.log q) ^ 3) ≤ 1 - beta) ∧
    (∀ H : ℕ, 1 ≤ H →
      ∑ e ∈ H.divisors,
        ((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) *
          ∑ g0 ∈ (H / e).divisors, (1 : ℝ) / (g0 : ℝ) = 1) ∧
    ((∀ (m s : ℕ) (chi : Fin m → Fin s → ℂ) (phi : ℝ),
      (∀ a b : Fin s, ∑ i : Fin m, chi i a * star (chi i b) = if a = b then (phi : ℂ) else 0) →
      ∀ c : Fin s → ℂ,
        ∑ i : Fin m, ‖∑ a : Fin s, c a * chi i a‖ ^ 2 = phi * ∑ a : Fin s, ‖c a‖ ^ 2) ∧
      (∀ (m l : ℕ) (P : Fin m → ℂ) (tau : ℝ),
        1 ≤ l → 0 < tau →
        (((Finset.univ.filter (fun i : Fin m => tau < ‖P i‖)).card : ℝ) * tau ^ (2 * l)) ≤
          ∑ i : Fin m, ‖P i‖ ^ (2 * l)))) := by
  classical
  refine ⟨?_, ?_, RoughBarrierAux.collapse, RoughBarrierAux.parseval, ?_⟩
  · intro f X M C hX hM hC hf hs
    obtain ⟨h₁, h₂⟩ := prefix_bounds f hf X (by omega)
    constructor
    · have h := log_abel f X M C hX hM hC hs 3 (fun _ => 1) (fun a => 1 / (2 * a ^ 2))
        (fun _ _ => ⟨zero_le_one, rfl⟩)
        (by
          intro a b _ hab
          simp only [le_refl, sub_self, mul_one, true_and]
          exact sub_nonneg.mpr hab)
        (by intros; positivity) remainder_three
      simp only [mul_one] at h
      exact h.trans (add_le_add h₁ le_rfl)
    · have h := log_abel f X M C hX hM hC hs 2 (fun a => a) (fun a => 1 / a)
        (by
          intro a ha
          have ha' : 0 < a := by linarith
          exact ⟨ha'.le, by field_simp⟩)
        (by
          intro a b ha hab
          exact ⟨hab, le_mul_of_one_le_right (sub_nonneg.mpr hab) ha⟩)
        (by intros; positivity) remainder_two
      exact h.trans (add_le_add h₂ le_rfl)
  · intro q L d beta K₁ K₂ c hq hL hK₁ hK₂ _ _ hbeta hupper hlower hd hc
    have hlog := Real.log_pos hq
    refine ⟨(one_div_le (by positivity : 0 < 2 * Real.log q) hL).mpr hlower, ?_⟩
    have hbound : c / (1 - beta) ≤ K₁ * K₂ * Real.log q ^ 3 := by
      calc
        _ ≤ |d / L| := hc
        _ = |d / L ^ 2| * L := by
          have heq : d / L = d / L ^ 2 * L := by field_simp
          rw [heq, abs_mul, abs_of_pos hL]
        _ ≤ K₂ * Real.log q ^ 2 * (K₁ * Real.log q) :=
          mul_le_mul hd hupper hL.le (by positivity)
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity : 0 < K₁ * K₂ * Real.log q ^ 3), mul_comm (1 - beta)]
    exact (div_le_iff₀ (sub_pos.mpr hbeta)).mp hbound
  · intro m l P tau _ ht
    let S := Finset.univ.filter (fun i : Fin m => tau < ‖P i‖)
    calc
      _ = ∑ _i ∈ S, tau ^ (2 * l) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ‖P i‖ ^ (2 * l) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact pow_le_pow_left₀ ht.le (Finset.mem_filter.mp hi).2.le _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => by positivity)
