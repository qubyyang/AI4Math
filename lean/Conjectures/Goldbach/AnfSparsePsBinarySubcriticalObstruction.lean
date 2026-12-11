import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.AnfSparsePsBinarySubcriticalObstruction : (by
  classical
  exact
    ∀ c : ℝ, 2 < c →
      ∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℕ, 2 ≤ X₀ ∧
          ∀ X : ℕ, X₀ ≤ X →
            (((Finset.Icc 2 X).filter (fun n =>
              ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
                (⌊(m₁ : ℝ) ^ c⌋₊).Prime ∧ (⌊(m₂ : ℝ) ^ c⌋₊).Prime ∧
                2 * n = ⌊(m₁ : ℝ) ^ c⌋₊ + ⌊(m₂ : ℝ) ^ c⌋₊)).card : ℝ) ≤
              ε * (X : ℝ)) := by
  classical
  intro c hc ε hε
  have hc_pos : 0 < c := by linarith
  let a : ℝ := 2 / c
  have ha_lt : a < 1 := (div_lt_iff₀ hc_pos).2 (by simpa using hc)
  have hd : 0 < 1 - a := sub_pos.mpr ha_lt
  have hb : 0 < 3 / ε := div_pos (by norm_num) hε
  obtain ⟨N, hN⟩ := exists_nat_ge ((3 / ε) ^ (1 / (1 - a)))
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro X hX
  have hX_two : 2 ≤ X := (le_max_left 2 N).trans hX
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX_two
  have hx_pos : (0 : ℝ) < X := by linarith
  have hthree : (0 : ℝ) ≤ 3 * X := mul_nonneg (by norm_num) hx_pos.le
  let R : ℝ := (3 * (X : ℝ)) ^ (1 / c)
  have hR : 0 ≤ R := Real.rpow_nonneg hthree _
  let S := Finset.Icc 1 ⌊R⌋₊
  have mem_S (m : ℕ) (hm : 1 ≤ m) (hf : ⌊(m : ℝ) ^ c⌋₊ ≤ 2 * X) : m ∈ S := by
    have hf' : (↑⌊(m : ℝ) ^ c⌋₊ : ℝ) ≤ 2 * X := by exact_mod_cast hf
    have hp : (m : ℝ) ^ c ≤ 3 * X := by
      linarith [Nat.lt_floor_add_one ((m : ℝ) ^ c)]
    have hroot : R ^ c = 3 * X := by
      rw [show R ^ c = ((3 * (X : ℝ)) ^ (1 / c)) ^ c from rfl,
        ← Real.rpow_mul hthree, div_mul_cancel₀ _ hc_pos.ne', Real.rpow_one]
    rw [← hroot] at hp
    exact Finset.mem_Icc.mpr ⟨hm, Nat.le_floor
      ((Real.rpow_le_rpow_iff (Nat.cast_nonneg m) hR hc_pos).1 hp)⟩
  let halfSum (p : ℕ × ℕ) : ℕ := (⌊(p.1 : ℝ) ^ c⌋₊ + ⌊(p.2 : ℝ) ^ c⌋₊) / 2
  let T := (Finset.Icc 2 X).filter (fun n =>
    ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
      (⌊(m₁ : ℝ) ^ c⌋₊).Prime ∧ (⌊(m₂ : ℝ) ^ c⌋₊).Prime ∧
      2 * n = ⌊(m₁ : ℝ) ^ c⌋₊ + ⌊(m₂ : ℝ) ^ c⌋₊)
  change (T.card : ℝ) ≤ ε * (X : ℝ)
  have hcount : T.card ≤ (S ×ˢ S).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := halfSum))
    intro n hn
    obtain ⟨hn, m₁, m₂, hm₁, hm₂, _, _, hsum⟩ := Finset.mem_filter.mp hn
    have hnX := (Finset.mem_Icc.mp hn).2
    apply Finset.mem_image.mpr
    refine ⟨(m₁, m₂), Finset.mem_product.mpr ⟨mem_S m₁ hm₁ (by omega),
      mem_S m₂ hm₂ (by omega)⟩, ?_⟩
    dsimp [halfSum]
    omega
  have hS : (S.card : ℝ) ≤ R := by
    simpa [S, Nat.card_Icc] using Nat.floor_le hR
  have hpow : R * R = (3 * (X : ℝ)) ^ a := by
    dsimp [R, a]
    rw [← Real.rpow_add_of_nonneg hthree (by positivity) (by positivity)]
    congr 1
    ring
  have hNX : (N : ℝ) ≤ X := by exact_mod_cast (le_max_right 2 N).trans hX
  have hthreshold : 3 / ε ≤ (X : ℝ) ^ (1 - a) := by
    have h := Real.rpow_le_rpow
      (Real.rpow_nonneg hb.le (1 / (1 - a))) (hN.trans hNX) hd.le
    rwa [← Real.rpow_mul hb.le, div_mul_cancel₀ _ hd.ne', Real.rpow_one] at h
  have hεX : (3 : ℝ) ≤ ε * (X : ℝ) ^ (1 - a) := by
    simpa [mul_comm ε] using (div_le_iff₀ hε).mp hthreshold
  calc
    _ ≤ ((S ×ˢ S).card : ℝ) := by exact_mod_cast hcount
    _ = (S.card : ℝ) * (S.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ R * R := mul_le_mul hS hS (Nat.cast_nonneg _) hR
    _ = (3 * (X : ℝ)) ^ a := hpow
    _ = (3 : ℝ) ^ a * (X : ℝ) ^ a := Real.mul_rpow (by norm_num) hx_pos.le
    _ ≤ 3 * (X : ℝ) ^ a := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx_pos.le _)
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ha_lt.le)
    _ ≤ (ε * (X : ℝ) ^ (1 - a)) * (X : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hεX (Real.rpow_nonneg hx_pos.le _)
    _ = ε * (X : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
