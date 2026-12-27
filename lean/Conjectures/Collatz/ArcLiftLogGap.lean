import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

theorem Conjectures.Collatz.ArcLiftLogGap : (by
  classical
  exact (let D : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun d x a =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧ (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1) ∧
      (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    let A : ℕ → (ℕ → ℕ) → ℕ := fun d a => ∑ i ∈ Finset.range d, a i;
    let Q : ℕ → ℕ → (ℕ → ℕ) → ℕ := fun s d x =>
      ∑ i ∈ Finset.Icc 1 d, s / (3 * x i);
    let Z : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℝ := fun s d x a =>
      (x d : ℝ) * (((A d a : ℝ) - 2) * Real.log 2 - (d : ℝ) * Real.log 3 -
        (Q s d x : ℝ) / (s : ℝ));
    ∀ (d : ℕ) (x a : ℕ → ℕ), D d x a →
      ∀ s : ℕ, 4 * d * x d ≤ s →
        (x 0 = 4 * x d + 1 → Z s d x a ≤ 1 / 4) ∧
        (x 0 ≠ 4 * x d + 1 → 2 / 3 < Z s d x a))) := by
  classical
  dsimp only
  intro d x a ⟨hd, hinj, hodd, hstep, hmin, hfour, _, ha⟩ s hs
  have xpos (i : ℕ) (hi : i ≤ d) : 0 < x i := by
    have := hodd i hi
    omega
  have hy : (1 : ℝ) ≤ x d := by exact_mod_cast (Nat.succ_le_of_lt (xpos d le_rfl))
  have yPos : (0 : ℝ) < x d := by linarith
  have sPosN : 0 < s :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) hd) (xpos d le_rfl)) hs
  have sPos : (0 : ℝ) < s := by exact_mod_cast sPosN
  have h8 : 8 ∣ 3 * x 0 + 1 := by
    rw [← (hstep 0 hd).2]
    have hp : (2 : ℕ) ^ 3 ∣ 2 ^ a 0 := pow_dvd_pow 2 ha
    exact hp.trans (dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := h8
  let v := x 0 / 4
  have hx0 : x 0 = 4 * v + 1 := by dsimp [v]; omega
  have hvodd : v % 2 = 1 := by dsimp [v]; omega
  have hyodd := hodd d le_rfl
  have hx0R : (x 0 : ℝ) = 4 * (v : ℝ) + 1 := by exact_mod_cast hx0
  let I := Finset.Icc 1 d
  let p (i : ℕ) : ℝ := 3 * (x i : ℝ) + 1
  let t (i : ℕ) : ℝ := 1 / (3 * (x i : ℝ))
  let ell (i : ℕ) : ℝ := Real.log (1 + t i)
  have hp (i : ℕ) : 0 < p i := by dsimp [p]; positivity
  have localLog (i : ℕ) (hi : i < d) :
      (a i : ℝ) * Real.log 2 - Real.log 3 =
        Real.log (p i) - Real.log (p (i + 1)) + ell (i + 1) := by
    have hxi : (0 : ℝ) < x (i + 1) := by
      exact_mod_cast xpos (i + 1) (by omega)
    have he : (2 : ℝ) ^ a i * (x (i + 1) : ℝ) = p i := by
      dsimp [p]
      exact_mod_cast (hstep i hi).2
    have hl := congrArg Real.log he
    rw [Real.log_mul (by positivity) hxi.ne', Real.log_pow] at hl
    have harg : 1 + t (i + 1) = p (i + 1) / (3 * (x (i + 1) : ℝ)) := by
      dsimp [t, p]
      field_simp <;> ring
    unfold ell
    rw [harg, Real.log_div (hp _).ne' (by positivity),
      Real.log_mul (by norm_num) hxi.ne']
    linarith
  have hshift : (∑ i ∈ Finset.range d, ell (i + 1)) = ∑ i ∈ I, ell i := by
    dsimp [I]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [show d + 1 - 1 = d by omega, Nat.add_comm]
  have hsum := Finset.sum_congr rfl
    (fun i hi => localLog i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_range_sub', hshift] at hsum
  let R : ℝ := (3 * (v : ℝ) + 1) / p d
  have hlog : Real.log (p 0) - Real.log (p d) - 2 * Real.log 2 = Real.log R := by
    have he : p 0 = (2 : ℝ) ^ 2 * (3 * (v : ℝ) + 1) := by
      dsimp [p]
      rw [hx0R]
      ring
    dsimp [R]
    rw [Real.log_div (by positivity) (hp d).ne', he,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    <;> ring
  have hmain :
      ((↑(∑ i ∈ Finset.range d, a i) : ℝ) - 2) * Real.log 2 -
        (d : ℝ) * Real.log 3 = Real.log R + ∑ i ∈ I, ell i := by
    push_cast
    linarith
  have indexLe {i : ℕ} (hi : i ∈ I) : i ≤ d := (Finset.mem_Icc.mp hi).2
  have valGe {i : ℕ} (hi : i ∈ I) : x d ≤ x i := by
    have := indexLe hi
    rcases eq_or_lt_of_le this with e | h
    · rw [e]
    · exact (hmin i h).le
  let g (j : ℕ) : ℝ := (1 / 9 : ℝ) *
    (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))
  have gnonneg (j : ℕ) (h : 0 < j) : 0 ≤ g j := by
    have hj : (0 : ℝ) < j := by exact_mod_cast h
    dsimp [g]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      (div_le_div_of_nonneg_left (by norm_num) hj (by linarith)))
  have bounds (i : ℕ) (hi : i ∈ I) : t i - g (x i) ≤ ell i ∧ ell i ≤ t i := by
    have hb : (1 : ℝ) ≤ x i := by exact_mod_cast (Nat.succ_le_of_lt (xpos i (indexLe hi)))
    have hb0 : (0 : ℝ) < x i := by linarith
    have ht : 0 < t i := by dsimp [t]; positivity
    refine ⟨?_, ?_⟩
    · have hl := Real.le_log_one_add_of_nonneg ht.le
      have he : 2 * t i / (t i + 2) = 2 / (6 * (x i : ℝ) + 1) := by
        dsimp [t]
        field_simp <;> ring
      rw [he] at hl
      have he₁ : t i - 2 / (6 * (x i : ℝ) + 1) =
          1 / (3 * (x i : ℝ) * (6 * (x i : ℝ) + 1)) := by
        dsimp [t]
        field_simp <;> ring
      have he₂ : g (x i) = 1 / (9 * (x i : ℝ) * ((x i : ℝ) + 1)) := by
        dsimp [g]
        field_simp <;> ring
      have hc : t i - 2 / (6 * (x i : ℝ) + 1) ≤ g (x i) := by
        rw [he₁, he₂]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith [mul_nonneg hb0.le (show 0 ≤ (x i : ℝ) - 1 by linarith)]
      change _ ≤ Real.log (1 + t i)
      linarith
    · have hu := Real.log_le_sub_one_of_pos (show 0 < 1 + t i by linarith)
      change Real.log (1 + t i) ≤ _
      linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, x d ≤ M ∧ ∀ i ∈ I, x i < M := by
    refine ⟨max (x d) (I.sup x + 1), le_max_left _ _, ?_⟩
    intro i hi
    exact (Nat.lt_succ_of_le (Finset.le_sup hi)).trans_le (le_max_right _ _)
  have hsub : I.image x ⊆ Finset.Ico (x d) M := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Ico.mpr ⟨valGe hi, hM.2 i hi⟩
  have hg : (∑ i ∈ I, g (x i)) ≤ 1 / (9 * (x d : ℝ)) := by
    calc
      (∑ i ∈ I, g (x i)) = ∑ j ∈ I.image x, g j := by
        symm
        apply Finset.sum_image
        intro i hi j hj hij
        exact hinj (indexLe hi) (indexLe hj) hij
      _ ≤ ∑ j ∈ Finset.Ico (x d) M, g j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ =>
          gnonneg j ((xpos d le_rfl).trans_le (Finset.mem_Ico.mp hj).1))
      _ ≤ 1 / (9 * (x d : ℝ)) := by
        let f (j : ℕ) : ℝ := -(1 / (j : ℝ))
        have htelescope :
            (∑ j ∈ Finset.Ico (x d) M, g j) =
              (1 / 9 : ℝ) * (f M - f (x d)) := by
          rw [← Finset.sum_Ico_sub (f := f) hM.1, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          simp [g, f, Nat.cast_add, Nat.cast_one, neg_sub_neg] <;> ring
        rw [htelescope]
        dsimp [f]
        have hm : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        have he : (1 : ℝ) / (9 * (x d : ℝ)) = (1 / 9 : ℝ) * (1 / (x d : ℝ)) := by
          field_simp <;> ring
        rw [he]
        linarith
  let q (i : ℕ) : ℝ := (↑(s / (3 * x i)) : ℝ) / (s : ℝ)
  have qbounds (i : ℕ) (hi : i ∈ I) : q i ≤ t i ∧ t i ≤ q i + 1 / (s : ℝ) := by
    have hn : 0 < 3 * x i := Nat.mul_pos (by decide) (xpos i (indexLe hi))
    have hb : (0 : ℝ) < 3 * (x i : ℝ) := by exact_mod_cast hn
    have hlo : (↑(s / (3 * x i)) : ℝ) * (3 * (x i : ℝ)) ≤ (s : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self s (3 * x i)
    have hhi : (s : ℝ) < ((↑(s / (3 * x i)) : ℝ) + 1) * (3 * (x i : ℝ)) := by
      exact_mod_cast (show s < (s / (3 * x i) + 1) * (3 * x i) by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.lt_div_mul_add hn)
    dsimp [q, t]
    constructor
    · rw [div_le_div_iff₀ sPos hb, one_mul]
      exact hlo
    · rw [← add_div, div_le_div_iff₀ hb sPos, one_mul]
      exact hhi.le
  have hlow : -(1 / (9 * (x d : ℝ))) ≤ (∑ i ∈ I, ell i) - ∑ i ∈ I, q i := by
    have hl := Finset.sum_le_sum (s := I) (fun i hi => (bounds i hi).1)
    have hq := Finset.sum_le_sum (s := I) (fun i hi => (qbounds i hi).1)
    rw [Finset.sum_sub_distrib] at hl
    linarith
  have hupp : (∑ i ∈ I, ell i) - ∑ i ∈ I, q i ≤ (d : ℝ) / (s : ℝ) := by
    have hl := Finset.sum_le_sum (s := I) (fun i hi => (bounds i hi).2)
    have hq := Finset.sum_le_sum (s := I) (fun i hi => (qbounds i hi).2)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hq
    have hc : I.card = d := by simp [I]
    rw [hc, mul_one_div] at hq
    linarith
  have hround : (x d : ℝ) * ((d : ℝ) / (s : ℝ)) ≤ 1 / 4 := by
    have hsR : 4 * (d : ℝ) * (x d : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    rw [← mul_div_assoc, div_le_div_iff₀ sPos (by norm_num : (0 : ℝ) < 4), one_mul]
    linarith
  have hQ : (↑(∑ i ∈ I, s / (3 * x i)) : ℝ) / (s : ℝ) = ∑ i ∈ I, q i := by
    push_cast
    simp only [q, div_eq_mul_inv, Finset.sum_mul]
  change
    (x 0 = 4 * x d + 1 → (x d : ℝ) *
      ((((↑(∑ i ∈ Finset.range d, a i) : ℝ) - 2) * Real.log 2 - (d : ℝ) * Real.log 3) -
        (↑(∑ i ∈ I, s / (3 * x i)) : ℝ) / (s : ℝ)) ≤ 1 / 4) ∧
    (x 0 ≠ 4 * x d + 1 → 2 / 3 < (x d : ℝ) *
      ((((↑(∑ i ∈ Finset.range d, a i) : ℝ) - 2) * Real.log 2 - (d : ℝ) * Real.log 3) -
        (↑(∑ i ∈ I, s / (3 * x i)) : ℝ) / (s : ℝ)))
  rw [hmain, hQ]
  constructor
  · intro he
    have hv : v = x d := by omega
    have hR : R = 1 := by
      dsimp [R, p]
      rw [hv, div_self (by positivity)]
    rw [hR, Real.log_one, zero_add]
    exact (mul_le_mul_of_nonneg_left hupp yPos.le).trans hround
  · intro he
    have hv : x d + 2 ≤ v := by omega
    have hfrac : (0 : ℝ) < 6 / p d := div_pos (by norm_num) (hp d)
    have hden : (0 : ℝ) < 3 * (x d : ℝ) + 4 := by positivity
    have hvR : (x d : ℝ) + 2 ≤ v := by exact_mod_cast hv
    have hR : Real.log (1 + 6 / p d) ≤ Real.log R := by
      apply Real.log_le_log (by linarith [hfrac])
      have harg : 1 + 6 / p d = (p d + 6) / p d := by
        apply (eq_div_iff (hp d).ne').2
        rw [add_mul, one_mul, div_mul_cancel₀ _ (hp d).ne']
      rw [harg]
      dsimp [R]
      apply div_le_div_of_nonneg_right _ (hp d).le
      dsimp [p]
      linarith
    have hlarge : (7 / 9 : ℝ) < (x d : ℝ) * Real.log R := by
      have hl := Real.le_log_one_add_of_nonneg hfrac.le
      have heq : 2 * (6 / p d) / (6 / p d + 2) = 6 / (3 * (x d : ℝ) + 4) := by
        have hadd : 0 < 6 / p d + 2 := by linarith [hfrac]
        apply (div_eq_div_iff hadd.ne' hden.ne').2
        field_simp [(hp d).ne'] <;> dsimp [p] <;> ring
      rw [heq] at hl
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (hl.trans hR) yPos.le)
      rw [← mul_div_assoc, lt_div_iff₀ hden]
      linarith
    have herr := mul_le_mul_of_nonneg_left hlow yPos.le
    have heq : (x d : ℝ) * -(1 / (9 * (x d : ℝ))) = -(1 / 9 : ℝ) := by
      field_simp [yPos.ne'] <;> ring
    rw [heq, mul_sub] at herr
    rw [add_sub_assoc, mul_add, mul_sub]
    linarith
