import Mathlib

open Filter

private lemma sliceChooseBound (n : ℕ) :
    (256 / 27 : ℝ) ^ n ≤ (4 * (n : ℝ) + 1) * (Nat.choose (4*n) n : ℝ) := by
  let f := fun k : ℕ => 3 ^ (4*n-k) * Nat.choose (4*n) k
  have step (k : ℕ) (hk : k < 4*n) :
      f (k+1) * (3*(k+1)) = f k * (4*n-k) := by
    unfold f
    calc
      _ = 3 ^ (4*n-(k+1)) * 3 * (Nat.choose (4*n) (k+1) * (k+1)) := by ring
      _ = _ := by
        rw [Nat.choose_succ_right_eq, ← pow_succ,
          show 4*n-(k+1)+1 = 4*n-k by omega, mul_assoc]
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (4*n+1)) f
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  simp only [Finset.mem_range] at hk hmax
  have hp : 0 < f k := Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))
  have he : k = n := by
    rcases lt_trichotomy k n with h|h|h
    · have ha := Nat.mul_le_mul_right (3*(k+1)) (hmax (k+1) (by omega))
      rw [step k (by omega)] at ha
      exact False.elim ((Nat.mul_lt_mul_of_pos_left (show 3*(k+1) < 4*n-k by omega) hp).not_ge ha)
    · exact h
    · have ha := Nat.mul_le_mul_right (4*n-(k-1)) (hmax (k-1) (by omega))
      rw [← step (k-1) (by omega), show k-1+1 = k by omega] at ha
      exact False.elim ((Nat.mul_lt_mul_of_pos_left (show 4*n-(k-1) < 3*k by omega) hp).not_ge ha)
  subst k
  have hb : (256 : ℕ)^n ≤ (4*n+1) * (27^n * Nat.choose (4*n) n) := by
    calc
      _ = (1+3 : ℕ)^(4*n) := by rw [pow_mul]; norm_num
      _ = ∑ i ∈ Finset.range (4*n+1), f i := by
        rw [add_pow]
        simp only [one_pow, one_mul, Nat.cast_id, f]
      _ ≤ ∑ _i ∈ Finset.range (4*n+1), f n :=
        Finset.sum_le_sum fun i hi => hmax i (Finset.mem_range.mp hi)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, f,
          show 4*n-n = 3*n by omega, pow_mul]
        norm_num
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hc : (256 : ℝ)^n ≤ (4*(n : ℝ)+1) * (27^n * (Nat.choose (4*n) n : ℝ)) := by
    exact_mod_cast hb
  exact hc.trans_eq (by ring)

theorem Conjectures.LanglandsBridges.SliceSocleGrowthRate : (by
  classical
  exact
    ∀ (g b l₂ l₅ : ℕ) (D : ℕ → ℕ → ℕ → ℕ),
      1 < g → 0 < b → 3876 ≤ l₂ → 0 < l₅ →
      let w := 2 * g - 2
      let M := fun m c : ℕ => m - g - c - 5
      let p₀ := fun m c : ℕ => (M m c + 2) / 3
      let p₁ := fun m c : ℕ => (M m c - 1) / 2
      let H := fun m c j : ℕ =>
        (w * l₅ * 248 ^ g) *
          ∑ p ∈ Finset.Icc (p₀ m c + j) (p₁ m c),
            let u := M m c - 2 * p
            247 ^ (c + u) * (2 * l₂) ^ p *
              Nat.choose (c + u + p - 1) c * Nat.choose (c + u + p) p
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m c j : ℕ,
        m₀ ≤ m → 30 * w < m → c < m + 1 - g → 5 ≤ M m c →
        j ≤ p₁ m c - p₀ m c →
        (H m c j : ℝ) ≤ (D m c j : ℝ) / b + C * (1 + ε) ^ m) →
      let n := fun m : ℕ => (m - g - 6) / 5
      let c := fun m : ℕ => 3 * n m + (m - g - 6) % 5
      let j := fun m : ℕ => (n m - 1) / 3
      let Λ := Real.rpow ((247 : ℝ) ^ 3 * (2 * l₂) * ((256 : ℝ) / 27) ^ 2)
        ((1 : ℝ) / 5)
      (∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, g + 11 ≤ m →
        |(j m : ℝ) - (m : ℝ) / 15| ≤ A) ∧
      400 < Λ ∧ ∀ L : ℝ, L < Λ → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        L ≤ Real.rpow ((D m (c m) (j m) : ℝ) / b) ((1 : ℝ) / m)) := by
  classical
  intro g b l₂ l₅ D hg hb hl ht w M p₀ p₁ H estimate n c j Λ
  constructor
  · refine ⟨(g : ℝ) + 30, by positivity, fun m hm => ?_⟩
    have h₁ : 15 * (j m : ℝ) ≤ m := by
      exact_mod_cast (show 15 * j m ≤ m by unfold j n; omega)
    have h₂ : (m : ℝ) ≤ 15 * (j m : ℝ) + g + 30 := by
      exact_mod_cast (show m ≤ 15 * j m + g + 30 by unfold j n; omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) g]
  let B : ℝ := 247 ^ 3 * (2 * (l₂ : ℝ)) * (256 / 27) ^ 2
  have hB : (400 : ℝ)^5 < B := by
    have h : (3876 : ℝ) ≤ l₂ := by exact_mod_cast hl
    unfold B
    linarith
  have bp : 0 < B := lt_trans (by norm_num) hB
  have hΛ : Λ ^ 5 = B := by
    change (B ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = B
    simpa using Real.rpow_inv_natCast_pow bp.le (show (5 : ℕ) ≠ 0 by decide)
  have lp : 0 ≤ Λ := Real.rpow_nonneg bp.le _
  have big : 400 < Λ := by
    by_contra! h
    rw [← hΛ] at hB
    exact hB.not_ge (pow_le_pow_left₀ lp h 5)
  refine ⟨big, ?_⟩
  intro L hL
  let R := max L 2
  have hr : 2 ≤ R := le_max_right _ _
  have rp : 0 < R := by linarith
  have hrB : R ^ 5 < B := by
    rw [← hΛ]
    exact pow_lt_pow_left₀ (max_lt hL (by linarith)) rp.le (by decide)
  obtain ⟨C, hC, m₀, hm₀⟩ := estimate 1 (by norm_num)
  let K := (1+C) * R^(g+10) * 25
  have kp : 0 < K := by unfold K; positivity
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 2
    (show 1 < B / R^5 by rw [one_lt_div (by positivity)]; exact hrB)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lim.eventually
    (Iio_mem_nhds (show 0 < 1 / K by positivity)))
  refine ⟨m₀ + 30*w + g + 16 + 5*N, ?_⟩
  intro m hm
  have hn : 2 ≤ n m := by unfold n; omega
  have hnN : N ≤ n m := by unfold n; omega
  have hsize : m ≤ 5 * n m + (g+10) := by unfold n; omega
  have hc : 3 * n m ≤ c m := by unfold c; omega
  have hM : M m (c m) = 2 * n m + 1 := by unfold M c n; omega
  have hp₁ : p₁ m (c m) = n m := by unfold p₁; omega
  have hp₀ : p₀ m (c m) + j m = n m := by unfold p₀ j; omega
  have upper := hm₀ m (c m) (j m) (by omega) (by omega)
    (by unfold M at hM; omega) (by omega) (by omega)
  have lower : 247^(3*n m) * (2*l₂)^(n m) * Nat.choose (4*n m) (n m) *
      Nat.choose (4*n m) (n m) ≤ H m (c m) (j m) := by
    unfold H
    rw [hp₀, hp₁, Finset.Icc_self, Finset.sum_singleton]
    try dsimp only
    rw [show M m (c m) - 2*n m = 1 by omega,
      Nat.choose_symm_of_eq_add (show c m + 1 + n m - 1 = c m + n m by omega)]
    have hw : 0 < w := by unfold w; omega
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (show 0 < w*l₅*248^g by positivity))
    exact Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 247) (by omega)))
      (Nat.choose_le_choose _ (by omega))) (Nat.choose_le_choose _ (by omega))
  have lowerR : (247 : ℝ)^(3*n m) * (2*(l₂ : ℝ))^(n m) *
      (Nat.choose (4*n m) (n m) : ℝ) * (Nat.choose (4*n m) (n m) : ℝ) ≤
      (H m (c m) (j m) : ℝ) := by exact_mod_cast lower
  have hnR : (1 : ℝ) ≤ n m := by exact_mod_cast (show 1 ≤ n m by omega)
  have poly : B^(n m) ≤ (H m (c m) (j m) : ℝ) * (25 * (n m : ℝ)^2) := by
    have ch := (sliceChooseBound (n m)).trans
      (mul_le_mul_of_nonneg_right (show 4*(n m : ℝ)+1 ≤ 5*n m by linarith)
        (Nat.cast_nonneg _))
    calc
      _ = ((247 : ℝ)^3 * (2*l₂))^(n m) * ((256/27 : ℝ)^(n m))^2 := by
        unfold B
        rw [mul_pow, ← pow_mul (256/27 : ℝ) 2, ← pow_mul (256/27 : ℝ) (n m), Nat.mul_comm 2 (n m)]
      _ ≤ ((247 : ℝ)^3 * (2*l₂))^(n m) *
          (5*(n m : ℝ) * (Nat.choose (4*n m) (n m) : ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ch 2) (by positivity)
      _ = (247 : ℝ)^(3*n m) * (2*(l₂ : ℝ))^(n m) *
          (Nat.choose (4*n m) (n m) : ℝ) * (Nat.choose (4*n m) (n m) : ℝ) *
          (25 * (n m : ℝ)^2) := by
        rw [mul_pow, pow_mul (247 : ℝ) 3 (n m)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right lowerR (by positivity)
  have hlim : (n m : ℝ)^2 / (B / R^5)^(n m) < 1 / K := hN _ hnN
  rw [div_lt_div_iff₀ (by positivity) kp, one_mul, div_pow,
    lt_div_iff₀ (by positivity)] at hlim
  have re : R^m ≤ (R^5)^(n m) * R^(g+10) := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by linarith) hsize
  have growth : (1+C)*R^m ≤ (H m (c m) (j m) : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < 25 * (n m : ℝ)^2 by positivity)
    calc
      _ ≤ (1+C) * ((R^5)^(n m) * R^(g+10)) * (25 * (n m : ℝ)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left re (by positivity)) (by positivity)
      _ = (n m : ℝ)^2 * K * (R^5)^(n m) := by unfold K; ring
      _ ≤ _ := hlim.le.trans poly
  have err := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1+1) (show (1 : ℝ)+1 ≤ R by linarith) m) hC.le
  have hd : R^m ≤ (D m (c m) (j m) : ℝ) / b := by
    rw [add_mul, one_mul] at growth
    exact le_of_add_le_add_right ((add_le_add le_rfl err).trans (growth.trans upper))
  refine le_trans (le_max_left L 2) ?_
  change R ≤ ((D m (c m) (j m) : ℝ) / b) ^ ((1 : ℝ) / m)
  rw [one_div]
  exact (Real.pow_rpow_inv_natCast rp.le (show m ≠ 0 by omega)).symm.le.trans
    (Real.rpow_le_rpow (by positivity) hd (by positivity))
