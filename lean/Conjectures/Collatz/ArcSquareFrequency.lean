import Mathlib

theorem Conjectures.Collatz.ArcSquareFrequency : (by
  classical
  exact (let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let arc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg (K - 1) x a ∧ Set.InjOn x (Set.Iio K);
    let E : ℕ → (ℕ → ℕ) → ℕ := fun K a => ∑ i ∈ Finset.range (K - 1), (a i - 2);
    let b : ℕ → (ℕ → ℕ) → ℕ := fun K a =>
      ((Finset.range (K - 1)).filter fun i => 3 ≤ a i).card;
    let M : ℕ → (ℕ → ℕ) → ℕ := fun K x => (Finset.range K).sup x;
    ∀ (K : ℕ) (x a : ℕ → ℕ) (m : ℕ) (C : ℝ),
      1 < K → arc K x a → 0 < m → (∀ i : ℕ, i < K → m ≤ x i) →
      M K x ≤ K ^ 2 → (M K x) ^ 200 ≤ m ^ 200 * K ^ 7 →
      0 < C → C < ((32 : ℝ) / 10000) * (K : ℝ) ^ ((57 : ℝ) / 200000) →
      (50 * E K a < K →
        (K : ℝ) - 89 / 100 * (Real.log (M K x : ℝ) / Real.log 2) * b K a ≤
        C * (M K x : ℝ) ^ ((49284 : ℝ) / 100000) *
          ((M K x : ℝ) / m) ^ ((401 : ℝ) / 1000)) →
      2 ^ (14 * K) < K ^ (25 * b K a))) := by
  intro seg arc E b M K x a m C hK harc hm hmin hsq hrange _hC hCmax hprem
  apply lt_of_not_ge
  intro hbad
  have hmax (i : ℕ) (hi : i < K) : x i ≤ M K x :=
    Finset.le_sup (f := x) (Finset.mem_range.mpr hi)
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast harc.1
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hMnat : 0 < M K x :=
    lt_of_lt_of_le hm ((hmin 0 harc.1).trans (hmax 0 harc.1))
  have hMpos : 0 < (M K x : ℝ) := by exact_mod_cast hMnat
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfreq : (K : ℝ) ^ (25 * b K a) ≤ (2 : ℝ) ^ (14 * K) := by
    exact_mod_cast hbad
  have hf := Real.log_le_log (by positivity) hfreq
  rw [Real.log_pow, Real.log_pow] at hf
  push_cast at hf
  have hr : (M K x : ℝ) ^ (200 : ℕ) ≤ (m : ℝ) ^ (200 : ℕ) * (K : ℝ) ^ (7 : ℕ) := by
    exact_mod_cast hrange
  have hcost := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hcost
  push_cast at hcost
  let S := (Finset.range (K - 1)).filter fun i => 3 ≤ a i
  have hE : E K a = ∑ i ∈ S, (a i - 2) := by
    unfold E S
    symm
    apply Finset.sum_filter_of_ne
    intro i _ hi
    omega
  have hsum : (E K a : ℝ) * (200 * Real.log 2) ≤
      (b K a : ℝ) * (7 * Real.log K) := by
    rw [hE, Nat.cast_sum, Finset.sum_mul]
    calc
      _ ≤ ∑ _i ∈ S, 7 * Real.log K := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hi', ha⟩ := Finset.mem_filter.mp hi
        have hiK := Finset.mem_range.mp hi'
        have hx := hmin i (by omega)
        have hx' := hmax i (by omega)
        have hstep := (harc.2.1.2 i hiK).2
        have heq : 4 * (2 ^ (a i - 2) * x (i + 1)) = 3 * x i + 1 := by
          rw [← Nat.mul_assoc, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add,
            Nat.add_sub_of_le (show 2 ≤ a i by omega)]
          exact hstep
        have hlocal : 2 ^ (a i - 2) * m ≤ M K x := by
          refine (Nat.mul_le_mul_left _ (hmin (i + 1) (by omega))).trans ?_
          omega
        have hreal : (2 : ℝ) ^ (a i - 2) * m ≤ (M K x : ℝ) := by
          exact_mod_cast hlocal
        have hl := Real.log_le_log (by positivity) hreal
        rw [Real.log_mul (by positivity) hmpos.ne', Real.log_pow] at hl
        linarith only [hl, hcost]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, S, b]
  have hsmall : 50 * E K a < K := by
    have hs : 50 * (E K a : ℝ) < (K : ℝ) := by
      by_contra! hn
      linarith only [hsum, hf, mul_le_mul_of_nonneg_right hn htwo.le,
        mul_pos hKpos htwo]
    exact_mod_cast hs
  have hsquare : (M K x : ℝ) ≤ (K : ℝ) ^ (2 : ℕ) := by exact_mod_cast hsq
  have hlogs := Real.log_le_log hMpos hsquare
  rw [Real.log_pow] at hlogs
  push_cast at hlogs
  have hlower : Real.log (M K x : ℝ) / Real.log 2 * (b K a : ℝ) ≤
      28 / 25 * (K : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ htwo]
    have hb : 0 ≤ (b K a : ℝ) := Nat.cast_nonneg _
    linarith only [hf, mul_le_mul_of_nonneg_right hlogs hb]
  have hpowers :
      (K : ℝ) ^ ((57 : ℝ) / 200000) * (M K x : ℝ) ^ ((49284 : ℝ) / 100000) *
        ((M K x : ℝ) / m) ^ ((401 : ℝ) / 1000) ≤ (K : ℝ) := by
    refine (Real.log_le_log_iff ?_ hKpos).mp ?_
    · positivity
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hKpos, Real.log_rpow hMpos,
      Real.log_rpow (div_pos hMpos hmpos), Real.log_div hMpos.ne' hmpos.ne']
    linarith only [hlogs, hcost]
  have hupper :
      C * (M K x : ℝ) ^ ((49284 : ℝ) / 100000) *
        ((M K x : ℝ) / m) ^ ((401 : ℝ) / 1000) < 32 / 10000 * (K : ℝ) := by
    calc
      _ < (32 / 10000 * (K : ℝ) ^ ((57 : ℝ) / 200000)) *
          (M K x : ℝ) ^ ((49284 : ℝ) / 100000) *
          ((M K x : ℝ) / m) ^ ((401 : ℝ) / 1000) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hCmax (by positivity))
          (by positivity)
      _ ≤ _ := by
        rw [mul_assoc (32 / 10000 : ℝ), mul_assoc (32 / 10000 : ℝ)]
        exact mul_le_mul_of_nonneg_left hpowers (by norm_num)
  linarith only [hprem hsmall, hlower, hupper]
