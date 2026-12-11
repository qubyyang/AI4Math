import Mathlib

private theorem carryFreeOr (a b : ℕ)
    (h : ∀ i, (a.testBit i && b.testBit i) = false) : a + b = a ||| b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain rfl | hb := Nat.eq_zero_or_pos b
    · simp
    have hd := ih hb (a := a / 2) (fun i => by simpa only [Nat.testBit_div_two] using h (i + 1))
    have hz := h 0
    rw [← Nat.mod_add_div (a ||| b) 2, Nat.or_mod_two, Nat.or_div_two, ← hd]
    obtain ha | ha := Nat.mod_two_eq_zero_or_one a <;>
      obtain hb | hb := Nat.mod_two_eq_zero_or_one b
    all_goals simp [Nat.testBit_zero, ha, hb] at hz ⊢
    all_goals omega

private theorem boolIte {α : Type*} (b : Bool) [Decidable (b = true)] (x y : α) :
    (if b then x else y) = (bif b then x else y) := by
  cases b <;> simp

private theorem carryFreeBit (a b : ℕ)
    (h : ∀ i, (bif a.testBit i then 1 else 0) + (bif b.testBit i then 1 else 0) ≤ 1)
    (i : ℕ) : (bif (a + b).testBit i then 1 else 0) =
      (bif a.testBit i then 1 else 0) + (bif b.testBit i then 1 else 0) := by
  rw [carryFreeOr a b (fun j => by
    have hj := h j
    cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all), Nat.testBit_or]
  have hi := h i
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem Conjectures.Goldbach.ExploreDyadic2kCubicGowers8vertexDifferenceLaw : (letI := Classical.propDecidable;
∀ (k n h₁ h₂ h₃ : ℕ) (b : ℕ → ℝ) (c : ℕ → ℕ → ℝ),
  1 ≤ k → n < 2 ^ k → h₁ < 2 ^ k → h₂ < 2 ^ k → h₃ < 2 ^ k →
  (∀ j : ℕ, j < k →
    (if n.testBit j then 1 else 0) + (if h₁.testBit j then 1 else 0) +
    (if h₂.testBit j then 1 else 0) + (if h₃.testBit j then 1 else 0) ≤ 1) →
  let bitR : ℕ → ℕ → ℝ := fun x i => if x.testBit i then 1 else 0;
  let phi : ℕ → ℝ := fun x =>
    (∑ i ∈ Finset.range k, b i * bitR x i) +
    (∑ i ∈ Finset.range k,
      ∑ j ∈ Finset.Ico (i + 1) k, c i j * bitR x i * bitR x j);
  (∑ e₁ ∈ Finset.range 2,
    ∑ e₂ ∈ Finset.range 2,
      ∑ e₃ ∈ Finset.range 2,
        ((-1 : ℝ) ^ (e₁ + e₂ + e₃)) *
          phi (n + e₁ * h₁ + e₂ * h₂ + e₃ * h₃)) = 0) := by
  dsimp only
  intro k n h₁ h₂ h₃ b c _ hn hh₁ hh₂ hh₃ h
  simp only [boolIte] at h ⊢
  let B := fun (x i : ℕ) => bif x.testBit i then (1 : ℕ) else 0
  have allBits (i : ℕ) : B n i + B h₁ i + B h₂ i + B h₃ i ≤ 1 := by
    by_cases hi : i < k
    · exact h i hi
    have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [B, Nat.testBit_lt_two_pow (hn.trans_le hp), Nat.testBit_lt_two_pow (hh₁.trans_le hp),
      Nat.testBit_lt_two_pow (hh₂.trans_le hp), Nat.testBit_lt_two_pow (hh₃.trans_le hp)]
  have mask (e x i : ℕ) (he : e < 2) : B (e * x) i = e * B x i := by
    have : e = 0 ∨ e = 1 := by omega
    rcases this with rfl | rfl <;> simp [B]
  have vertex (e₁ e₂ e₃ i : ℕ) (he₁ : e₁ < 2) (he₂ : e₂ < 2) (he₃ : e₃ < 2) :
      (bif (n + e₁ * h₁ + e₂ * h₂ + e₃ * h₃).testBit i then (1 : ℝ) else 0) =
      (bif n.testBit i then 1 else 0) + (e₁ : ℝ) * (bif h₁.testBit i then 1 else 0) +
      (e₂ : ℝ) * (bif h₂.testBit i then 1 else 0) + (e₃ : ℝ) * (bif h₃.testBit i then 1 else 0) := by
    have leMask (e x j : ℕ) (he : e < 2) : B (e * x) j ≤ B x j := by
      simpa only [mask e x j he, one_mul] using Nat.mul_le_mul_right (B x j) (show e ≤ 1 by omega)
    have scaled (j : ℕ) : B n j + B (e₁ * h₁) j + B (e₂ * h₂) j + B (e₃ * h₃) j ≤ 1 := by
      have := allBits j
      have := leMask e₁ h₁ j he₁
      have := leMask e₂ h₂ j he₂
      have := leMask e₃ h₃ j he₃
      omega
    have pair (a b : ℕ) (hp : ∀ j, B a j + B b j ≤ 1) (j : ℕ) :
        B (a + b) j = B a j + B b j := carryFreeBit a b hp j
    have H₁ (j) := pair n (e₁ * h₁) (fun t => by have := scaled t; omega) j
    have H₂ (j) := pair (n + e₁ * h₁) (e₂ * h₂) (fun t => by rw [H₁]; have := scaled t; omega) j
    have H₃ (j) := pair (n + e₁ * h₁ + e₂ * h₂) (e₃ * h₃) (fun t => by
      rw [H₂, H₁]
      exact scaled t) j
    have bits : B (n + e₁ * h₁ + e₂ * h₂ + e₃ * h₃) i =
        B n i + e₁ * B h₁ i + e₂ * B h₂ i + e₃ * B h₃ i := by
      rw [H₃, H₂, H₁, mask e₁ h₁ i he₁, mask e₂ h₂ i he₂, mask e₃ h₃ i he₃]
    have castBit (x : ℕ) : (B x i : ℝ) = (bif x.testBit i then 1 else 0) := by
      cases hx : x.testBit i <;> simp [B, hx]
    simpa only [Nat.cast_add, Nat.cast_mul, castBit] using congrArg (fun x : ℕ => (x : ℝ)) bits
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_comm (s := Finset.range 2) (t := Finset.range k),
    Finset.sum_comm (s := Finset.range 2) (t := Finset.Ico _ k)]
  refine (congrArg₂ (fun x y : ℝ => x + y) ?_ ?_).trans (zero_add 0)
  all_goals (apply Finset.sum_eq_zero; intro i _)
  swap
  apply Finset.sum_eq_zero
  intro j _
  all_goals
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp (disch := decide) only [vertex]
    ring
