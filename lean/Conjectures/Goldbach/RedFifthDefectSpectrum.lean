import Conjectures.Goldbach.RoughFifthBridge

theorem Conjectures.Goldbach.RedFifthDefectSpectrum : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let C (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ 1 < n-x ∧ n < (n-x).minFac^5
  let M (n : ℕ) : ℝ := (C n).card
  let L (n : ℕ) := ∑ x ∈ C n, (ArithmeticFunction.liouville (n-x) : ℝ)
  let T (n k : ℕ) : ℝ := ((C n).filter fun x => ArithmeticFunction.cardFactors (n-x) = k).card
  let P (n : ℕ) := (C n).filter fun x => (n-x).Prime
  exact Ev fun n => ∀ a b : ℝ, (a ≤ L n + 2*T n 3 ∧ L n + 2*T n 3 ≤ b ↔ M n-b ≤ 2*((P n).card:ℝ) ∧ 2*((P n).card:ℝ) ≤ M n-a)) := by
  classical
  let C (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ 1 < n-x ∧ n < (n-x).minFac^5
  let M (n : ℕ) : ℝ := (C n).card
  let L (n : ℕ) : ℝ := ∑ x ∈ C n, (ArithmeticFunction.liouville (n-x) : ℝ)
  let T (n k : ℕ) : ℝ := ((C n).filter fun x => ArithmeticFunction.cardFactors (n-x) = k).card
  let P (n : ℕ) := (C n).filter fun x => (n-x).Prime
  change ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → ∀ a b : ℝ,
    (a ≤ L n + 2*T n 3 ∧ L n + 2*T n 3 ≤ b ↔
      M n - b ≤ 2*((P n).card : ℝ) ∧ 2*((P n).card : ℝ) ≤ M n - a)
  have hbridge : ∀ n : ℕ,
      (2 : ℝ) * ((P n).card : ℝ) = M n - L n - 2*T n 3 := by
    intro n
    simpa [C, M, L, T, P] using Conjectures.Goldbach.RoughFifthBridge n
  refine ⟨40003, le_rfl, ?_⟩
  intro n hn hEven a b
  have hb := hbridge n
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
