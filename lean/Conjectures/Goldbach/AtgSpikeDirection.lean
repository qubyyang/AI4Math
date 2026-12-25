import Mathlib

theorem Conjectures.Goldbach.AtgSpikeDirection : (by
  classical
  let l (n : ℕ) := Real.log n
  let Mat (k : ℕ) := Fin k → Fin k → ℝ
  let gram {k} (M : Mat k) (i j : Fin k) := ∑ r, M r i * M r j
  let cap (n : ℕ) (s h : ℝ) :=
    let η := h^2 * l n ^ 3 / (n*s)
    s / (2*h*Real.sqrt (1-η))
  let Scond (n : ℕ) (s h : ℝ) := 40003 ≤ n ∧ 0 < s ∧ 0 < h ∧
    4*h^2*l n^3 ≤ n*s
  exact ∀ (k n r : ℕ) (s h : ℝ) (M : Mat k) (v : Fin r → Fin k → ℝ) (c : Fin r → ℝ) (x : Fin k → ℝ), Scond n s h → let R : Mat k := fun i j => M i j - ∑ a, c a * v a i * v a j; (∑ i, ∑ j, (gram R i j)^2) ≤ (cap n s h / 2)^4 → (∑ a, |c a| * (∑ i, v a i * x i)^2) ≤ (cap n s h / 2) * ∑ i, (x i)^2 → |∑ i, ∑ j, x i * M i j * x j| ≤ cap n s h * ∑ i, (x i)^2) := by
  classical
  intro l Mat gram cap Scond
  intro k n r s h M v c x _hs R hG hS
  let G (i j : Fin k) := ∑ a, R a i * R a j
  let y (i : Fin k) := ∑ j, R i j * x j
  let X := ∑ i, (x i)^2
  let D := cap n s h / 2
  change (∑ i, ∑ j, (G i j)^2) ≤ D^4 at hG
  change (∑ a, |c a| * (∑ i, v a i * x i)^2) ≤ D * X at hS
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have expand (d : ℕ) (b : Fin d → ℝ) (w : Fin d → Fin k → ℝ) :
      (∑ i, ∑ j, (∑ a, b a * w a i * w a j) * (x i * x j)) =
        ∑ a, b a * (∑ i, w a i * x i)^2 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pow_two, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hGram : (∑ i, ∑ j, G i j * (x i * x j)) = ∑ i, (y i)^2 := by
    simpa only [G, y, one_mul] using expand k (fun _ => 1) R
  have hProd : (∑ i, ∑ j, (x i * x j)^2) = X^2 := by
    rw [pow_two X]
    unfold X
    rw [Finset.sum_mul_sum]
    simp only [mul_pow]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin k × Fin k => G p.1 p.2) (fun p => x p.1 * x p.2)
  simp only [Fintype.sum_prod_type] at hCS
  rw [hGram, hProd] at hCS
  have hy : (∑ i, (y i)^2) ≤ D^2 * X := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) hX)
    calc
      _ ≤ (∑ i, ∑ j, (G i j)^2) * X^2 := hCS
      _ ≤ D^4 * X^2 := mul_le_mul_of_nonneg_right hG (sq_nonneg X)
      _ = (D^2 * X)^2 := by ring
  have hpos : 0 ≤ D * X := by
    refine le_trans ?_ hS
    exact Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hR : |∑ i, x i * y i| ≤ D * X := by
    refine abs_le_of_sq_le_sq ?_ hpos
    calc
      _ ≤ X * ∑ i, (y i)^2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
      _ ≤ X * (D^2 * X) := mul_le_mul_of_nonneg_left hy hX
      _ = (D * X)^2 := by ring
  have hSpike : |∑ a, c a * (∑ i, v a i * x i)^2| ≤ D * X := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_sq]
    exact hS
  have hSplit : (∑ i, ∑ j, x i * M i j * x j) =
      (∑ i, x i * y i) + ∑ a, c a * (∑ i, v a i * x i)^2 := by
    rw [← expand r c v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold y
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [R]
    ring
  rw [hSplit]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ D * X + D * X := add_le_add hR hSpike
    _ = cap n s h * X := by unfold D; ring
