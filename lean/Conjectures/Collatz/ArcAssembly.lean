import Mathlib

theorem Conjectures.Collatz.ArcAssembly : (by
  classical
  exact ((let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let cyc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg K x a ∧ x K = x 0 ∧ Set.InjOn x (Set.Iio K) ∧
      (∀ i : ℕ, i < K → 1 < x i ∧ a i ≤ 2);
    let M : ℕ → (ℕ → ℕ) → ℕ := fun K x => (Finset.range K).sup x;
    ∀ (K : ℕ) (x a : ℕ → ℕ), cyc K x a → M K x ≤ K ^ 2) →
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let arc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg (K - 1) x a ∧ Set.InjOn x (Set.Iio K);
    let cyc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg K x a ∧ x K = x 0 ∧ Set.InjOn x (Set.Iio K) ∧
      (∀ i : ℕ, i < K → 1 < x i ∧ a i ≤ 2);
    let E : ℕ → (ℕ → ℕ) → ℕ := fun K a => ∑ i ∈ Finset.range (K - 1), (a i - 2);
    let M : ℕ → (ℕ → ℕ) → ℕ := fun K x => (Finset.range K).sup x;
    let bulk : ℕ → ℝ → Prop := fun N C =>
      ∀ (K : ℕ) (x a : ℕ → ℕ), N ≤ K → arc K x a → M K x ≤ K ^ 2 →
      100 * E K a ≤ K →
      (K : ℝ) ≤ C * (M K x : ℝ) ^
        ((49284 : ℝ) / 100000 + 16 * (888 / 1000) * (E K a : ℝ) / K);
    ∀ (N : ℕ) (C : ℝ),
      0 < N → 0 < C → bulk N C → C < (N : ℝ) ^ ((7 : ℝ) / 62500) →
      (∀ t n : ℕ, 2 < t → t ≤ 4 ^ N → 0 < n → n ≤ 2 * N → Tn n t ≠ t) →
      ¬ ∃ (K : ℕ) (x a : ℕ → ℕ), cyc K x a)) := by
  intro height T Tn seg arc cyc E M bulk N C hN hC hbulk hsmall htest
  rintro ⟨K, x, a, hcyc⟩
  have hM : M K x ≤ K ^ 2 := height K x a hcyc
  obtain ⟨hK, ⟨hodd, hedge⟩, hreturn, hinj, hbin⟩ := hcyc
  by_cases hNK : N ≤ K
  · have harc : arc K x a := by
      refine ⟨hK, ⟨?_, ?_⟩, hinj⟩
      · exact fun i hi => hodd i (hi.trans (Nat.sub_le K 1))
      · exact fun i hi => hedge i (lt_of_lt_of_le hi (Nat.sub_le K 1))
    have hE : E K a = 0 := by
      unfold E
      apply Finset.sum_eq_zero
      intro i hi
      have hiK := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.sub_le K 1)
      exact Nat.sub_eq_zero_of_le (hbin i hiK).2
    have hb := hbulk K x a hNK harc hM (by rw [hE, mul_zero]; exact Nat.zero_le _)
    simp only [hE, Nat.cast_zero, mul_zero, zero_div, add_zero] at hb
    have hk : 0 < (K : ℝ) := by exact_mod_cast hK
    have hk1 : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K from hK)
    have hm : (M K x : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hM
    have hc : C < (K : ℝ) ^ ((7 : ℝ) / 62500) :=
      hsmall.trans_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNK)
        (by norm_num))
    apply lt_irrefl (K : ℝ)
    calc
      (K : ℝ) ≤ C * (M K x : ℝ) ^ ((49284 : ℝ) / 100000) := hb
      _ ≤ C * ((K : ℝ) ^ 2) ^ ((49284 : ℝ) / 100000) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm (by norm_num)) hC.le
      _ < (K : ℝ) ^ ((7 : ℝ) / 62500) * ((K : ℝ) ^ 2) ^ ((49284 : ℝ) / 100000) :=
        mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos (pow_pos hk 2) _)
      _ = (K : ℝ) ^ ((7 : ℝ) / 62500 + (↑(2 : ℕ) : ℝ) * (49284 / 100000)) := by
        rw [Real.rpow_add hk, Real.rpow_natCast_mul hk.le]
      _ ≤ (K : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
      _ = (K : ℝ) := Real.rpow_one _
  · have hx : 2 < x 0 := by
      have ho := hodd 0 (Nat.zero_le K)
      have hx0 := (hbin 0 hK).1
      omega
    have hstart : x 0 ≤ 4 ^ N := by
      have hp : N < 2 ^ N := Nat.lt_pow_self (by decide : 1 < (2 : ℕ))
      calc
        x 0 ≤ M K x := Finset.le_sup (f := x) (Finset.mem_range.mpr hK)
        _ ≤ K ^ 2 := hM
        _ ≤ (2 ^ N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 ^ N := by rw [← pow_mul, Nat.mul_comm N 2, pow_mul]; rfl
    have hreach : ∀ i : ℕ, i ≤ K →
        ∃ n : ℕ, i ≤ n ∧ n ≤ 2 * i ∧ Tn n (x 0) = x i := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨0, le_rfl, le_rfl, rfl⟩
      | succ i ih =>
        intro hi
        have hiK : i < K := hi
        obtain ⟨n, hlo, hhi, hn⟩ := ih hiK.le
        obtain ⟨ha, heq⟩ := hedge i hiK
        have ha2 := (hbin i hiK).2
        have ht : T (x i) = (3 * x i + 1) / 2 := by
          simp [T, hodd i hiK.le]
        rcases (show a i = 1 ∨ a i = 2 by omega) with ha1 | ha2'
        · refine ⟨n + 1, by omega, by omega, ?_⟩
          change T (Tn n (x 0)) = x (i + 1)
          rw [hn, ht]
          norm_num [ha1] at heq
          omega
        · refine ⟨n + 1 + 1, by omega, by omega, ?_⟩
          norm_num [ha2'] at heq
          have hhalf : T (x i) = 2 * x (i + 1) := by rw [ht]; omega
          change T (T (Tn n (x 0))) = x (i + 1)
          rw [hn, hhalf]
          unfold T
          rw [if_pos (by omega)]
          omega
    obtain ⟨n, hlo, hhi, hn⟩ := hreach K le_rfl
    exact htest (x 0) n hx hstart (by omega) (by omega) (hn.trans hreturn)
