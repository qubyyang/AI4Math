import Mathlib

theorem Conjectures.Goldbach.SurplusAffineSplit : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ∀ N : ℕ,
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
    let w : ℕ → ℝ := fun d => max (-t Z d) 0
    let H : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * w d
    let R := br (H U) (H C)
    br (T U) (T C) = br (T U) (S Z C) + br (S Z U) (T C) - br (S Z U) (S Z C) + R) := by
  intro δ hδ hδ' ε hε hε' N L c Z σ M lo X br μ A h C U t S T w H R
  have max_split (a : ℝ) : max a 0 - max (-a) 0 = a := by
    rcases le_total 0 a with ha | ha
    · simp only [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), sub_zero]
    · simp only [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_sub, neg_neg]
  have split (f : ℕ → ℝ) (n : ℕ) : T f n = S Z f n - H f n := by
    change (∑ d ∈ n.divisors, μ d * f d * t Z d) =
      (∑ d ∈ n.divisors, μ d * f d * max (t Z d) 0) -
        (∑ d ∈ n.divisors, μ d * f d * max (-t Z d) 0)
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← mul_sub, max_split]
  unfold R br
  simp only [← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply congrArg (fun a : ℝ => a / M)
  apply Finset.sum_congr rfl
  intro x hx
  rw [split U x, split C (N - x)]
  ring
