import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace FixedEvenInversePhaseAux

private lemma norm_exp_two_pi_I_sub_one_ge (Δ : ℝ) :
    4 * min (Int.fract Δ) (1 - Int.fract Δ) ≤
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Δ : ℂ)) - 1‖ := by
  set r : ℝ := Int.fract Δ
  have hr0 : 0 ≤ r := Int.fract_nonneg Δ
  have hr1 : r < 1 := Int.fract_lt_one Δ
  have hshift : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Δ : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) := by
    have hΔ : (Δ : ℂ) = ((⌊Δ⌋ : ℤ) : ℂ) + (r : ℂ) := by
      have : Δ = (⌊Δ⌋ : ℤ) + r := (Int.floor_add_fract Δ).symm
      exact_mod_cast this
    rw [hΔ, mul_add, Complex.exp_add]
    have hper : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((⌊Δ⌋ : ℤ) : ℂ)) = 1 := by
      rw [mul_comm]
      exact Complex.exp_int_mul_two_pi_mul_I ⌊Δ⌋
    rw [hper, one_mul]
  rw [hshift]
  have hfac : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) - 1 =
      Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) *
        ((2 * (Real.sin (Real.pi * r) : ℂ)) * Complex.I) := by
    have hsin : ((Real.sin (Real.pi * r) : ℂ)) =
        (Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((Real.pi * r : ℝ) : ℂ) * Complex.I))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      push_cast
      have h1 : -(((Real.pi : ℂ) * (r : ℂ)) * Complex.I) = -((Real.pi : ℂ) * (r : ℂ)) * Complex.I := by ring
      rw [h1]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hsin]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    have hprod1 : Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hprod2 : Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((Real.pi * r : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) - 1
          = Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) -
                Complex.exp (-(((Real.pi * r : ℝ) : ℂ) * Complex.I))) := by
              rw [mul_sub, hprod1, hprod2]
      _ = Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) *
            ((2 * ((Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) -
              Complex.exp (-(((Real.pi * r : ℝ) : ℂ) * Complex.I))) / (2 * Complex.I))) * Complex.I) := by
              congr 1
              field_simp [h2I]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr0)
      (by nlinarith [Real.pi_pos])
  rw [abs_of_nonneg hsin_nn]
  have hjordan : 2 * min r (1 - r) ≤ Real.sin (Real.pi * r) := by
    by_cases hhalf : r ≤ 1 / 2
    · rw [min_eq_left (by linarith)]
      have h1 := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hr0) (by nlinarith [Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * r) = 2 * r := by field_simp [Real.pi_ne_zero]
      linarith
    · rw [min_eq_right (by linarith)]
      have hsin_eq : Real.sin (Real.pi * r) = Real.sin (Real.pi * (1 - r)) := by
        rw [show Real.pi * (1 - r) = Real.pi - Real.pi * r by ring, Real.sin_pi_sub]
      rw [hsin_eq]
      have h1 := Real.mul_le_sin (x := Real.pi * (1 - r))
        (mul_nonneg Real.pi_pos.le (by linarith)) (by nlinarith [Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * (1 - r)) = 2 * (1 - r) := by field_simp [Real.pi_ne_zero]
      linarith
  linarith

private lemma harmonic_le_one_add_log (m H : ℕ) (hmH : m ≤ H) (hH : 0 < H) :
    ∑ j ∈ Finset.range m, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log (H : ℝ) := by
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  cases m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ m' =>
    have hlogm : Real.log ((m' + 1 : ℕ) : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmH)
    suffices h : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) by
      linarith [h m']
    intro n
    induction n with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hstep : (((k + 1 : ℕ) : ℝ) + 1)⁻¹ ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have h1 : Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hk1_pos hk2_pos)
        rw [Real.log_div hk1_pos.ne' hk2_pos.ne'] at h1
        have h2 : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -((((k + 1 : ℕ) : ℝ) + 1)⁻¹) := by
          push_cast
          field_simp [show ((k : ℝ) + 1 + 1) ≠ 0 by positivity]
          ring
        linarith
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      linarith

private lemma max_ge_card_mul_of_separated {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ (S : Finset α) (f : α → ℝ) (d : ℝ),
      S.card = n → 0 < d →
      (∀ x ∈ S, d ≤ f x) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |f x - f y|) →
      S.Nonempty →
      ∃ m ∈ S, (∀ x ∈ S, f x ≤ f m) ∧ (S.card : ℝ) * d ≤ f m := by
  induction n with
  | zero =>
    intro S _ _ hcard _ _ _ hne
    exact absurd (Finset.card_eq_zero.mp hcard) hne.ne_empty
  | succ n ih =>
    intro S f d hcard hd hmin hsep hne
    obtain ⟨m, hmS, hmmax⟩ := Finset.exists_max_image S f hne
    refine ⟨m, hmS, hmmax, ?_⟩
    cases n with
    | zero =>
      rw [hcard]
      simpa using hmin m hmS
    | succ k =>
      let S' := S.erase m
      have hcard' : S'.card = k + 1 := by
        rw [Finset.card_erase_of_mem hmS, hcard]
        omega
      have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m', hm'S', _, hm'lb⟩ := ih S' f d hcard' hd
        (fun x hx => hmin x (Finset.mem_of_mem_erase hx))
        (fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        hne'
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'S'
      have hne_mm' : m ≠ m' := (Finset.ne_of_mem_erase hm'S').symm
      have hgap : d ≤ f m - f m' := by
        have h1 := hsep m hmS m' hm'S hne_mm'
        rwa [abs_of_nonneg (sub_nonneg.mpr (hmmax m' hm'S))] at h1
      rw [hcard'] at hm'lb
      rw [hcard]
      push_cast at hm'lb ⊢
      linarith

private lemma sum_inv_le_harmonic_of_separated {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ (S : Finset α) (f : α → ℝ) (d : ℝ),
      S.card = n → 0 < d →
      (∀ x ∈ S, d ≤ f x) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |f x - f y|) →
      ∑ x ∈ S, (f x)⁻¹ ≤ d⁻¹ * ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ := by
  induction n with
  | zero =>
    intro S _ _ hcard _ _ _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ n ih =>
    intro S f d hcard hd hmin hsep
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmS, _, hmlb⟩ := max_ge_card_mul_of_separated (n + 1) S f d hcard hd hmin hsep hne
    let S' := S.erase m
    have hcard' : S'.card = n := by
      rw [Finset.card_erase_of_mem hmS, hcard]
      omega
    have hih := ih S' f d hcard' hd
      (fun x hx => hmin x (Finset.mem_of_mem_erase hx))
      (fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
    have hm_inv : (f m)⁻¹ ≤ d⁻¹ * ((n : ℝ) + 1)⁻¹ := by
      rw [hcard] at hmlb
      push_cast at hmlb
      have h1 : (f m)⁻¹ ≤ (((n : ℝ) + 1) * d)⁻¹ :=
        inv_anti₀ (mul_pos (by positivity) hd) hmlb
      rw [mul_inv, mul_comm] at h1
      exact h1
    rw [← Finset.add_sum_erase S (fun x => (f x)⁻¹) hmS, Finset.sum_range_succ, mul_add]
    linarith

private lemma inverse_phase_sep (B s b1 b2 : ℕ)
    (hb1 : B < b1) (hb1' : b1 ≤ 2 * B) (hc1 : Nat.Coprime s b1)
    (hb2 : B < b2) (hb2' : b2 ≤ 2 * B) (hc2 : Nat.Coprime s b2)
    (hne : b1 ≠ b2) (m : ℤ) :
    (1 : ℝ) / (4 * (B : ℝ) ^ 2) ≤
      |(Int.gcdA (s : ℤ) (b1 : ℤ) : ℝ) / (b1 : ℝ) -
        (Int.gcdA (s : ℤ) (b2 : ℤ) : ℝ) / (b2 : ℝ) - (m : ℝ)| := by
  have hb1_pos : (0 : ℝ) < (b1 : ℝ) := by exact_mod_cast (by omega : 0 < b1)
  have hb2_pos : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast (by omega : 0 < b2)
  set a1 : ℤ := Int.gcdA (s : ℤ) (b1 : ℤ)
  set a2 : ℤ := Int.gcdA (s : ℤ) (b2 : ℤ)
  set N : ℤ := a1 * (b2 : ℤ) - a2 * (b1 : ℤ) - m * (b1 : ℤ) * (b2 : ℤ)
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hbez1 : (s : ℤ) * a1 + (b1 : ℤ) * Int.gcdB (s : ℤ) (b1 : ℤ) = 1 := by
      have h := (Int.gcd_eq_gcd_ab (s : ℤ) (b1 : ℤ)).symm
      have hg : Int.gcd (s : ℤ) (b1 : ℤ) = 1 := by
        simpa [Int.gcd_natCast_natCast] using hc1
      rw [hg] at h
      exact_mod_cast h
    have hbez2 : (s : ℤ) * a2 + (b2 : ℤ) * Int.gcdB (s : ℤ) (b2 : ℤ) = 1 := by
      have h := (Int.gcd_eq_gcd_ab (s : ℤ) (b2 : ℤ)).symm
      have hg : Int.gcd (s : ℤ) (b2 : ℤ) = 1 := by
        simpa [Int.gcd_natCast_natCast] using hc2
      rw [hg] at h
      exact_mod_cast h
    have hdvd12 : (b1 : ℤ) ∣ (b2 : ℤ) := by
      have hmul : (b1 : ℤ) ∣ a1 * (b2 : ℤ) := by
        refine ⟨a2 + m * (b2 : ℤ), ?_⟩
        linarith
      have h1 : (b2 : ℤ) = (s : ℤ) * (a1 * (b2 : ℤ)) +
          (b1 : ℤ) * (Int.gcdB (s : ℤ) (b1 : ℤ) * (b2 : ℤ)) := by
        calc
          (b2 : ℤ) = ((s : ℤ) * a1 + (b1 : ℤ) * Int.gcdB (s : ℤ) (b1 : ℤ)) * (b2 : ℤ) := by
            rw [hbez1, one_mul]
          _ = (s : ℤ) * (a1 * (b2 : ℤ)) + (b1 : ℤ) * (Int.gcdB (s : ℤ) (b1 : ℤ) * (b2 : ℤ)) := by
            ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_right hmul (s : ℤ)) (dvd_mul_right _ _)
    have hdvd21 : (b2 : ℤ) ∣ (b1 : ℤ) := by
      have hmul : (b2 : ℤ) ∣ a2 * (b1 : ℤ) := by
        refine ⟨a1 - m * (b1 : ℤ), ?_⟩
        linarith
      have h1 : (b1 : ℤ) = (s : ℤ) * (a2 * (b1 : ℤ)) +
          (b2 : ℤ) * (Int.gcdB (s : ℤ) (b2 : ℤ) * (b1 : ℤ)) := by
        calc
          (b1 : ℤ) = ((s : ℤ) * a2 + (b2 : ℤ) * Int.gcdB (s : ℤ) (b2 : ℤ)) * (b1 : ℤ) := by
            rw [hbez2, one_mul]
          _ = (s : ℤ) * (a2 * (b1 : ℤ)) + (b2 : ℤ) * (Int.gcdB (s : ℤ) (b2 : ℤ) * (b1 : ℤ)) := by
            ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_right hmul (s : ℤ)) (dvd_mul_right _ _)
    have hnat12 : b1 ∣ b2 := Int.ofNat_dvd.mp hdvd12
    have hnat21 : b2 ∣ b1 := Int.ofNat_dvd.mp hdvd21
    exact hne (Nat.dvd_antisymm hnat12 hnat21)
  have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast h1
  have hdiff : (a1 : ℝ) / (b1 : ℝ) - (a2 : ℝ) / (b2 : ℝ) - (m : ℝ) =
      (N : ℝ) / ((b1 : ℝ) * (b2 : ℝ)) := by
    dsimp only [N]
    push_cast
    field_simp [hb1_pos.ne', hb2_pos.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hb1_pos hb2_pos)]
  have hden : (b1 : ℝ) * (b2 : ℝ) ≤ 4 * (B : ℝ) ^ 2 := by
    have h1 : (b1 : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hb1'
    have h2 : (b2 : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hb2'
    nlinarith
  calc
    (1 : ℝ) / (4 * (B : ℝ) ^ 2)
        ≤ (1 : ℝ) / ((b1 : ℝ) * (b2 : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos hb1_pos hb2_pos) hden
    _ ≤ |(N : ℝ)| / ((b1 : ℝ) * (b2 : ℝ)) :=
          div_le_div_of_nonneg_right hN_abs (mul_pos hb1_pos hb2_pos).le

end FixedEvenInversePhaseAux

theorem Conjectures.Goldbach.FixedEvenInversePhaseSeparableCost : (by
  classical
  exact ∀ (B s H K R : ℕ) (q : ℤ) (b : Fin H → ℕ)
    (u : Fin R → Fin H → ℂ) (v : Fin R → Fin K → ℂ)
    (U V : Fin R → ℝ) (ε : ℝ),
    0 < B → 0 < H → 0 < K → 0 ≤ ε → ε < 1 →
    Function.Injective b →
    (∀ i, B < b i ∧ b i ≤ 2*B ∧ Nat.Coprime s (b i)) →
    (∀ r i, ‖u r i‖ ≤ U r) → (∀ r j, ‖v r j‖ ≤ V r) →
    let T := fun (i : Fin H) (j : Fin K) =>
      Complex.exp (2*(Real.pi : ℂ)*Complex.I*((q+(j.val : ℤ)) : ℂ)*
        (Int.gcdA (s : ℤ) (b i : ℤ) : ℂ)/(b i : ℂ))
    (∀ i j, ‖T i j - ∑ r : Fin R, u r i * v r j‖ ≤ ε) →
    (1-ε)*Real.sqrt (((H : ℝ)*(K : ℝ))/
      ((K : ℝ)+4*(B : ℝ)^2*(1+Real.log (H : ℝ)))) ≤
      ∑ r : Fin R, U r * V r) := by
  classical
  open FixedEvenInversePhaseAux in
  intro B s H K R q b u v U V ε hB hH hK hε0 hε1 hbinj hb hu hv T happrox
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  let θ : Fin H → ℝ := fun i => (Int.gcdA (s : ℤ) (b i : ℤ) : ℝ) / (b i : ℝ)
  have hT_eq (i : Fin H) (j : Fin K) :
      T i j = Complex.exp ((((2 * Real.pi * ((q : ℝ) + (j.val : ℝ)) * θ i : ℝ) : ℂ)) * Complex.I) := by
    dsimp only [T, θ]
    congr 1
    push_cast
    ring
  have hT_norm (i : Fin H) (j : Fin K) : ‖T i j‖ = 1 := by
    rw [hT_eq]
    exact Complex.norm_exp_ofReal_mul_I _
  have hT_conj_mul (i : Fin H) (j : Fin K) : starRingEnd ℂ (T i j) * T i j = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hT_norm, one_pow, Complex.ofReal_one]
  -- Define Gram matrix G i i' = ∑ j, conj(T i j) * T i' j
  let G : Fin H → Fin H → ℂ := fun i i' => ∑ j : Fin K, starRingEnd ℂ (T i j) * T i' j
  let M : ℝ := (K : ℝ) + 4 * (B : ℝ) ^ 2 * (1 + Real.log (H : ℝ))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  -- Row sum bound for Gram matrix
  have hG_row (i : Fin H) : ∑ i' : Fin H, ‖G i i'‖ ≤ M := by
    have hdiag : ‖G i i‖ = (K : ℝ) := by
      dsimp only [G]
      simp_rw [hT_conj_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
    have hsep_all (i1 i2 : Fin H) (hne : i1 ≠ i2) (m : ℤ) :
        (1 : ℝ) / (4 * (B : ℝ) ^ 2) ≤ |θ i1 - θ i2 - (m : ℝ)| :=
      inverse_phase_sep B s (b i1) (b i2) (hb i1).1 (hb i1).2.1 (hb i1).2.2
        (hb i2).1 (hb i2).2.1 (hb i2).2.2 (fun h => hne (hbinj h)) m
    have hoff (i' : Fin H) (hne : i' ≠ i) :
        ‖G i i'‖ ≤ (2 * min (Int.fract (θ i' - θ i)) (1 - Int.fract (θ i' - θ i)))⁻¹ := by
      set Δ : ℝ := θ i' - θ i
      set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Δ : ℂ))
      have hG_eq : G i i' =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) * (Δ : ℂ)) *
            ∑ j ∈ Finset.range K, ζ ^ j := by
        dsimp only [G]
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j =>
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) * (Δ : ℂ)) * ζ ^ j) K]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hT_eq i j, hT_eq i' j, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ ((((2 * Real.pi * ((q : ℝ) + (j.val : ℝ)) * θ i : ℝ) : ℂ)) * Complex.I) =
            -((((2 * Real.pi * ((q : ℝ) + (j.val : ℝ)) * θ i : ℝ) : ℂ)) * Complex.I) := by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        rw [hconj, ← Complex.exp_add]
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        dsimp only [Δ]
        push_cast
        ring
      have hδ_pos : 0 < min (Int.fract Δ) (1 - Int.fract Δ) := by
        refine lt_min ?_ ?_
        · have h1 := hsep_all i' i hne ⌊Δ⌋
          have h2 : Δ - (⌊Δ⌋ : ℝ) = Int.fract Δ := Int.self_sub_floor Δ
          have h3 : |Δ - (⌊Δ⌋ : ℝ)| = Int.fract Δ := by
            rw [h2, abs_of_nonneg (Int.fract_nonneg Δ)]
          have h4 : (1 : ℝ) / (4 * (B : ℝ) ^ 2) ≤ Int.fract Δ := by
            rwa [← h3]
          exact lt_of_lt_of_le (by positivity) h4
        · have h1 := hsep_all i' i hne (⌊Δ⌋ + 1)
          have h2 : Δ - ((⌊Δ⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract Δ) := by
            rw [← Int.self_sub_floor Δ]
            push_cast
            ring
          have h3 : |Δ - ((⌊Δ⌋ + 1 : ℤ) : ℝ)| = 1 - Int.fract Δ := by
            rw [h2, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one Δ])]
          have h4 : (1 : ℝ) / (4 * (B : ℝ) ^ 2) ≤ 1 - Int.fract Δ := by
            rwa [← h3]
          exact lt_of_lt_of_le (by positivity) h4
      have hζ_sub_lb : 4 * min (Int.fract Δ) (1 - Int.fract Δ) ≤ ‖ζ - 1‖ :=
        norm_exp_two_pi_I_sub_one_ge Δ
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [h1, sub_self, norm_zero] at hζ_sub_lb
        linarith
      rw [hG_eq, geom_sum_eq hζ_ne1, norm_mul]
      have hpre_norm : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) * (Δ : ℂ))‖ = 1 := by
        have : 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) * (Δ : ℂ) =
            (((2 * Real.pi * (q : ℝ) * Δ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [this]
        exact Complex.norm_exp_ofReal_mul_I _
      have hζ_norm : ‖ζ‖ = 1 := by
        have : 2 * (Real.pi : ℂ) * Complex.I * (Δ : ℂ) =
            (((2 * Real.pi * Δ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        dsimp only [ζ]
        rw [this]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hpre_norm, one_mul, norm_div]
      have hnum : ‖ζ ^ K - 1‖ ≤ 2 := by
        calc
          ‖ζ ^ K - 1‖ ≤ ‖ζ ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖ζ‖ ^ K + 1 := by rw [norm_pow, norm_one]
          _ = 2 := by rw [hζ_norm, one_pow]; norm_num
      calc
        ‖ζ ^ K - 1‖ / ‖ζ - 1‖
            ≤ 2 / (4 * min (Int.fract Δ) (1 - Int.fract Δ)) :=
              div_le_div₀ (by norm_num) hnum (by positivity) hζ_sub_lb
        _ = (2 * min (Int.fract Δ) (1 - Int.fract Δ))⁻¹ := by
              field_simp [hδ_pos.ne']
              ring
    -- Split off-diagonal sum into left half (y ≤ 1/2) and right half (y > 1/2)
    let y : Fin H → ℝ := fun i' => Int.fract (θ i' - θ i)
    let offSet : Finset (Fin H) := Finset.univ.erase i
    let Lset : Finset (Fin H) := offSet.filter (fun i' => y i' ≤ 1 / 2)
    let Rset : Finset (Fin H) := offSet.filter (fun i' => ¬ y i' ≤ 1 / 2)
    let d : ℝ := 1 / (4 * (B : ℝ) ^ 2)
    have hd_pos : 0 < d := by dsimp only [d]; positivity
    have hy_sep (i1 i2 : Fin H) (hne : i1 ≠ i2) : d ≤ |y i1 - y i2| := by
      have hm := hsep_all i1 i2 hne (⌊θ i1 - θ i⌋ - ⌊θ i2 - θ i⌋)
      have heq : y i1 - y i2 = θ i1 - θ i2 - ((⌊θ i1 - θ i⌋ - ⌊θ i2 - θ i⌋ : ℤ) : ℝ) := by
        dsimp only [y]
        simp only [Int.fract]
        push_cast
        ring
      rwa [heq]
    have hL_bound : ∑ i' ∈ Lset, ‖G i i'‖ ≤ 2 * (B : ℝ) ^ 2 * (1 + Real.log (H : ℝ)) := by
      have h1 : ∑ i' ∈ Lset, ‖G i i'‖ ≤ (1 / 2 : ℝ) * ∑ i' ∈ Lset, (y i')⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i' hi' => ?_
        have hmem := Finset.mem_filter.mp hi'
        have hne : i' ≠ i := Finset.ne_of_mem_erase hmem.1
        have hle := hoff i' hne
        rw [min_eq_left (by linarith [hmem.2]), mul_inv] at hle
        linarith
      have hminL : ∀ i' ∈ Lset, d ≤ y i' := by
        intro i' hi'
        have hne : i' ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hi').1
        have hm := hsep_all i' i hne ⌊θ i' - θ i⌋
        have heq : y i' = θ i' - θ i - (⌊θ i' - θ i⌋ : ℝ) := (Int.self_sub_floor (θ i' - θ i)).symm
        rwa [← heq, abs_of_nonneg (Int.fract_nonneg _)] at hm
      have hsumL := sum_inv_le_harmonic_of_separated Lset.card Lset y d rfl hd_pos hminL
        (fun x _ z _ hxz => hy_sep x z hxz)
      have hcardL : Lset.card ≤ H := by
        calc
          Lset.card ≤ Finset.univ.card := Finset.card_le_univ Lset
          _ = H := Fintype.card_fin H
      have hharmL := harmonic_le_one_add_log Lset.card H hcardL hH
      have hd_inv : (1 / 2 : ℝ) * d⁻¹ = 2 * (B : ℝ) ^ 2 := by
        dsimp only [d]; field_simp [hB_pos.ne']; ring
      calc
        ∑ i' ∈ Lset, ‖G i i'‖
            ≤ (1 / 2 : ℝ) * ∑ i' ∈ Lset, (y i')⁻¹ := h1
        _ ≤ (1 / 2 : ℝ) * (d⁻¹ * ∑ j ∈ Finset.range Lset.card, ((j : ℝ) + 1)⁻¹) :=
              mul_le_mul_of_nonneg_left hsumL (by norm_num)
        _ = (2 * (B : ℝ) ^ 2) * ∑ j ∈ Finset.range Lset.card, ((j : ℝ) + 1)⁻¹ := by
              rw [← mul_assoc, hd_inv]
        _ ≤ 2 * (B : ℝ) ^ 2 * (1 + Real.log (H : ℝ)) :=
              mul_le_mul_of_nonneg_left hharmL (by positivity)
    have hR_bound : ∑ i' ∈ Rset, ‖G i i'‖ ≤ 2 * (B : ℝ) ^ 2 * (1 + Real.log (H : ℝ)) := by
      let z : Fin H → ℝ := fun i' => 1 - y i'
      have h1 : ∑ i' ∈ Rset, ‖G i i'‖ ≤ (1 / 2 : ℝ) * ∑ i' ∈ Rset, (z i')⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i' hi' => ?_
        have hmem := Finset.mem_filter.mp hi'
        have hne : i' ≠ i := Finset.ne_of_mem_erase hmem.1
        have hle := hoff i' hne
        rw [min_eq_right (by linarith [hmem.2]), mul_inv] at hle
        linarith
      have hminR : ∀ i' ∈ Rset, d ≤ z i' := by
        intro i' hi'
        have hne : i' ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hi').1
        have hm := hsep_all i' i hne (⌊θ i' - θ i⌋ + 1)
        have heq : θ i' - θ i - ((⌊θ i' - θ i⌋ + 1 : ℤ) : ℝ) = -(z i') := by
          dsimp only [z, y]
          rw [← Int.self_sub_floor (θ i' - θ i)]
          push_cast
          ring
        rwa [heq, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one (θ i' - θ i)])] at hm
      have hsepR : ∀ x ∈ Rset, ∀ w ∈ Rset, x ≠ w → d ≤ |z x - z w| := by
        intro x _ w _ hxw
        have : |z x - z w| = |y x - y w| := by
          dsimp only [z]
          rw [show (1 - y x) - (1 - y w) = -(y x - y w) by ring, abs_neg]
        rw [this]
        exact hy_sep x w hxw
      have hsumR := sum_inv_le_harmonic_of_separated Rset.card Rset z d rfl hd_pos hminR hsepR
      have hcardR : Rset.card ≤ H := by
        calc
          Rset.card ≤ Finset.univ.card := Finset.card_le_univ Rset
          _ = H := Fintype.card_fin H
      have hharmR := harmonic_le_one_add_log Rset.card H hcardR hH
      have hd_inv : (1 / 2 : ℝ) * d⁻¹ = 2 * (B : ℝ) ^ 2 := by
        dsimp only [d]; field_simp [hB_pos.ne']; ring
      calc
        ∑ i' ∈ Rset, ‖G i i'‖
            ≤ (1 / 2 : ℝ) * ∑ i' ∈ Rset, (z i')⁻¹ := h1
        _ ≤ (1 / 2 : ℝ) * (d⁻¹ * ∑ j ∈ Finset.range Rset.card, ((j : ℝ) + 1)⁻¹) :=
              mul_le_mul_of_nonneg_left hsumR (by norm_num)
        _ = (2 * (B : ℝ) ^ 2) * ∑ j ∈ Finset.range Rset.card, ((j : ℝ) + 1)⁻¹ := by
              rw [← mul_assoc, hd_inv]
        _ ≤ 2 * (B : ℝ) ^ 2 * (1 + Real.log (H : ℝ)) :=
              mul_le_mul_of_nonneg_left hharmR (by positivity)
    have hsplit : ∑ i' : Fin H, ‖G i i'‖ = ‖G i i‖ + (∑ i' ∈ Lset, ‖G i i'‖ + ∑ i' ∈ Rset, ‖G i i'‖) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i' => ‖G i i'‖) (Finset.mem_univ i)]
      congr 1
      exact (Finset.sum_filter_add_sum_filter_not offSet (fun i' => y i' ≤ 1 / 2) _).symm
    rw [hsplit, hdiag]
    dsimp only [M]
    linarith
  -- Pair T with the separable approximation S
  let S : Fin H → Fin K → ℂ := fun i j => ∑ r : Fin R, u r i * v r j
  have hpair_lb : (1 - ε) * ((H : ℝ) * (K : ℝ)) ≤
      ‖∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * S i j‖ := by
    have hdiff : (((H : ℝ) * (K : ℝ) : ℝ) : ℂ) -
        ∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * S i j =
        ∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * (T i j - S i j) := by
      have hHK : (((H : ℝ) * (K : ℝ) : ℝ) : ℂ) =
          ∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * T i j := by
        simp_rw [hT_conj_mul]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hHK, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hdiff_norm : ‖(((H : ℝ) * (K : ℝ) : ℝ) : ℂ) -
        ∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * S i j‖ ≤ ε * ((H : ℝ) * (K : ℝ)) := by
      rw [hdiff]
      calc
        ‖∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * (T i j - S i j)‖
            ≤ ∑ i : Fin H, ‖∑ j : Fin K, starRingEnd ℂ (T i j) * (T i j - S i j)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i : Fin H, ∑ j : Fin K, ‖starRingEnd ℂ (T i j) * (T i j - S i j)‖ :=
              Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ _i : Fin H, ∑ _j : Fin K, ε := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, Complex.norm_conj, hT_norm, one_mul]
              exact happrox i j
        _ = ε * ((H : ℝ) * (K : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
              ring
    have hrev := norm_sub_norm_le (((H : ℝ) * (K : ℝ) : ℝ) : ℂ)
      (∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * S i j)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hH_pos hK_pos)] at hrev
    linarith
  -- Upper bound each rank-1 term using Cauchy-Schwarz + Gram row budget
  have hrank1 (r : Fin R) :
      ‖∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * (u r i * v r j)‖ ≤
        U r * V r * Real.sqrt ((H : ℝ) * (K : ℝ) * M) := by
    have hUr_nn : 0 ≤ U r := (norm_nonneg _).trans (hu r ⟨0, hH⟩)
    have hVr_nn : 0 ≤ V r := (norm_nonneg _).trans (hv r ⟨0, hK⟩)
    have hswap : ∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * (u r i * v r j) =
        ∑ j : Fin K, v r j * ∑ i : Fin H, starRingEnd ℂ (T i j) * u r i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hswap]
    have htri : ‖∑ j : Fin K, v r j * ∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖ ≤
        ∑ j : Fin K, ‖v r j‖ * ‖∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun j _ => norm_mul _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun j => ‖v r j‖) (fun j => ‖∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖)
    have hv2 : ∑ j : Fin K, ‖v r j‖ ^ 2 ≤ (K : ℝ) * (V r) ^ 2 := by
      calc
        ∑ j : Fin K, ‖v r j‖ ^ 2
            ≤ ∑ _j : Fin K, (V r) ^ 2 :=
              Finset.sum_le_sum fun j _ =>
                pow_le_pow_left₀ (norm_nonneg _) (hv r j) 2
        _ = (K : ℝ) * (V r) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have huG : ∑ j : Fin K, ‖∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖ ^ 2 ≤
        (U r) ^ 2 * ((H : ℝ) * M) := by
      have hexp : (((∑ j : Fin K, ‖∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖ ^ 2 : ℝ) : ℂ)) =
          ∑ i : Fin H, ∑ i' : Fin H, u r i * starRingEnd ℂ (u r i') * G i i' := by
        have hsq (j : Fin K) :
            ((‖∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖ ^ 2 : ℝ) : ℂ) =
              ∑ i : Fin H, ∑ i' : Fin H,
                u r i * starRingEnd ℂ (u r i') * (starRingEnd ℂ (T i j) * T i' j) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
            map_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => ?_
          simp only [map_mul, Complex.conj_conj]
          ring
        rw [Complex.ofReal_sum]
        simp_rw [hsq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => ?_
        dsimp only [G]
        rw [Finset.mul_sum]
      have hnn : 0 ≤ ∑ j : Fin K, ‖∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm_eq : ∑ j : Fin K, ‖∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖ ^ 2 =
          ‖∑ i : Fin H, ∑ i' : Fin H, u r i * starRingEnd ℂ (u r i') * G i i'‖ := by
        rw [← hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hnorm_eq]
      calc
        ‖∑ i : Fin H, ∑ i' : Fin H, u r i * starRingEnd ℂ (u r i') * G i i'‖
            ≤ ∑ i : Fin H, ‖∑ i' : Fin H, u r i * starRingEnd ℂ (u r i') * G i i'‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i : Fin H, ∑ i' : Fin H, ‖u r i * starRingEnd ℂ (u r i') * G i i'‖ :=
              Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ i : Fin H, ∑ i' : Fin H, (U r) ^ 2 * ‖G i i'‖ := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_conj]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have h1 := mul_le_mul (hu r i) (hu r i') (norm_nonneg _) hUr_nn
              rwa [← sq] at h1
        _ = (U r) ^ 2 * ∑ i : Fin H, ∑ i' : Fin H, ‖G i i'‖ := by
              simp_rw [← Finset.mul_sum]
        _ ≤ (U r) ^ 2 * ∑ _i : Fin H, M :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hG_row i) (sq_nonneg _)
        _ = (U r) ^ 2 * ((H : ℝ) * M) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq_bound :
        (∑ j : Fin K, ‖v r j‖ * ‖∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖) ^ 2 ≤
          (U r * V r * Real.sqrt ((H : ℝ) * (K : ℝ) * M)) ^ 2 := by
      have h1 : (∑ j : Fin K, ‖v r j‖ ^ 2) *
          (∑ j : Fin K, ‖∑ i : Fin H, starRingEnd ℂ (T i j) * u r i‖ ^ 2) ≤
          ((K : ℝ) * (V r) ^ 2) * ((U r) ^ 2 * ((H : ℝ) * M)) :=
        mul_le_mul hv2 huG (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h2 : ((K : ℝ) * (V r) ^ 2) * ((U r) ^ 2 * ((H : ℝ) * M)) =
          (U r * V r * Real.sqrt ((H : ℝ) * (K : ℝ) * M)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      linarith
    have hle_sqrt := Real.sqrt_le_sqrt hsq_bound
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_sq (by positivity)] at hle_sqrt
    exact htri.trans hle_sqrt
  -- Sum rank-1 bounds over r : Fin R
  have hpair_ub : ‖∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * S i j‖ ≤
      Real.sqrt ((H : ℝ) * (K : ℝ) * M) * ∑ r : Fin R, U r * V r := by
    have hrearr : ∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * S i j =
        ∑ r : Fin R, ∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * (u r i * v r j) := by
      dsimp only [S]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        ∑ j : Fin K, ∑ i : Fin H, ∑ r : Fin R, starRingEnd ℂ (T i j) * (u r i * v r j)
            = ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin H, starRingEnd ℂ (T i j) * (u r i * v r j) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ r : Fin R, ∑ j : Fin K, ∑ i : Fin H, starRingEnd ℂ (T i j) * (u r i * v r j) :=
              Finset.sum_comm
        _ = ∑ r : Fin R, ∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * (u r i * v r j) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    rw [hrearr]
    calc
      ‖∑ r : Fin R, ∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * (u r i * v r j)‖
          ≤ ∑ r : Fin R, ‖∑ i : Fin H, ∑ j : Fin K, starRingEnd ℂ (T i j) * (u r i * v r j)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ r : Fin R, U r * V r * Real.sqrt ((H : ℝ) * (K : ℝ) * M) :=
            Finset.sum_le_sum fun r _ => hrank1 r
      _ = Real.sqrt ((H : ℝ) * (K : ℝ) * M) * ∑ r : Fin R, U r * V r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  -- Divide by √(H * K * M)
  have hcomb : (1 - ε) * ((H : ℝ) * (K : ℝ)) ≤
      Real.sqrt ((H : ℝ) * (K : ℝ) * M) * ∑ r : Fin R, U r * V r :=
    hpair_lb.trans hpair_ub
  have hsqrt_pos : 0 < Real.sqrt ((H : ℝ) * (K : ℝ) * M) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : ((H : ℝ) * (K : ℝ)) / Real.sqrt ((H : ℝ) * (K : ℝ) * M) =
      Real.sqrt (((H : ℝ) * (K : ℝ)) / M) := by
    rw [Real.sqrt_mul (mul_nonneg hH_pos.le hK_pos.le) M,
      Real.sqrt_div (mul_nonneg hH_pos.le hK_pos.le) M]
    have hHK_sqrt : Real.sqrt ((H : ℝ) * (K : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hH_pos hK_pos)).ne'
    have hM_sqrt : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    have hsq : Real.sqrt ((H : ℝ) * (K : ℝ)) * Real.sqrt ((H : ℝ) * (K : ℝ)) = (H : ℝ) * (K : ℝ) :=
      Real.mul_self_sqrt (mul_nonneg hH_pos.le hK_pos.le)
    calc
      ((H : ℝ) * (K : ℝ)) / (Real.sqrt ((H : ℝ) * (K : ℝ)) * Real.sqrt M)
          = (Real.sqrt ((H : ℝ) * (K : ℝ)) * Real.sqrt ((H : ℝ) * (K : ℝ))) /
              (Real.sqrt ((H : ℝ) * (K : ℝ)) * Real.sqrt M) := by rw [hsq]
      _ = Real.sqrt ((H : ℝ) * (K : ℝ)) / Real.sqrt M := by field_simp [hHK_sqrt, hM_sqrt]
  rw [← hdiv]
  have h1 := (div_le_iff₀ hsqrt_pos).mpr (by linarith : (1 - ε) * ((H : ℝ) * (K : ℝ)) ≤
    (∑ r : Fin R, U r * V r) * Real.sqrt ((H : ℝ) * (K : ℝ) * M))
  linarith [show (1 - ε) * (((H : ℝ) * (K : ℝ)) / Real.sqrt ((H : ℝ) * (K : ℝ) * M)) =
    (1 - ε) * ((H : ℝ) * (K : ℝ)) / Real.sqrt ((H : ℝ) * (K : ℝ) * M) by ring]
