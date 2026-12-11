import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs

theorem Conjectures.Goldbach.AnfMinpUnboundedFactorialTheorem : (by
  classical
  exact
    ∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧
      ∀ p : ℕ, p.Prime → p < B → p ≤ 2 * n → ¬ (2 * n - p).Prime) := by
  intro B
  let n := (max B 2).factorial
  have hBn : B ≤ n := (le_max_left B 2).trans (Nat.self_le_factorial _)
  refine ⟨n, (le_max_right B 2).trans (Nat.self_le_factorial _), ?_⟩
  intro p hp hpB _
  rcases Classical.em (2 * n - p).Prime with hprime | hnotprime
  · have hpn : p < n := hpB.trans_le hBn
    have hpdvd : p ∣ n := Nat.dvd_factorial hp.pos (hpB.le.trans (le_max_left B 2))
    have hcomp : p ∣ 2 * n - p := Nat.dvd_sub (dvd_mul_of_dvd_right hpdvd 2) (dvd_refl p)
    have heq : p = 2 * n - p := (Nat.dvd_prime_two_le hprime hp.two_le).mp hcomp
    omega
  · exact hnotprime
