import Mathlib.Basic.ExistsUnique
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.InertMiddleUnipotentFibres : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (σ : R ≃+* R) (t : R),
      Function.Involutive σ → t + σ t = 1 →
      let J : Matrix (Fin 3) (Fin 3) R := !![0,0,1;0,-1,0;1,0,0]
      let U := fun x y z : R => (!![1,x,z;0,1,y;0,0,1] : Matrix (Fin 3) (Fin 3) R)
      let N := fun x c : R => U x (σ x) (t*x*σ x+c)
      (∀ x y z, Iff (((U x y z).map σ).transpose * J * U x y z = J)
        (∃! c : R, c + σ c = 0 ∧ U x y z = N x c)) ∧
      ∀ x y c d : R, c + σ c = 0 → d + σ d = 0 →
        let b := c + d + x*σ y - t*(x*σ y + y*σ x)
        b + σ b = 0 ∧ N x c * N y d = N (x+y) b ∧
        N x c * N y d = N y d * N x c * N 0 (x*σ y - y*σ x)) := by
  classical
  intro R instR σ t hσ ht J U N
  have hσ_apply (a : R) : σ (σ a) = a := hσ a
  have hform (x y z : R) :
      ((U x y z).map σ).transpose * J * U x y z =
        !![0, 0, 1; 0, -1, σ x - y; 1, x - σ y, z + σ z - σ y * y] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U, J, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hmul (x y z a b e : R) :
      U x y z * U a b e = U (x + a) (y + b) (z + e + x * b) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hnorm (x : R) : t * x * σ x + σ (t * x * σ x) = x * σ x := by
    calc
      _ = (t + σ t) * x * σ x := by
        simp only [map_mul, hσ_apply]
        ring
      _ = _ := by rw [ht, one_mul]
  constructor
  · intro x y z
    rw [hform]
    constructor
    · intro h
      have hy₀ : σ x - y = 0 := by
        simpa [J] using congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 1 2) h
      have hy : y = σ x := (sub_eq_zero.mp hy₀).symm
      have hz₀ : z + σ z - σ y * y = 0 := by
        simpa [J] using congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 2 2) h
      have hz : z + σ z = x * σ x := by
        rw [hy, hσ_apply x] at hz₀
        exact sub_eq_zero.mp hz₀
      refine ⟨z - t * x * σ x, ⟨?_, ?_⟩, ?_⟩
      · calc
          _ = (z + σ z) - (t * x * σ x + σ (t * x * σ x)) := by
            rw [map_sub]
            ring
          _ = 0 := by rw [hz, hnorm, sub_self]
      · have hcoordinate : t * x * σ x + (z - t * x * σ x) = z := by ring
        simp only [N, hy, hcoordinate]
      · intro c hc
        have hcoordinate : z = t * x * σ x + c := by
          simpa [U, N] using congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 0 2) hc.2
        rw [hcoordinate]
        ring
    · rintro ⟨c, ⟨hc, he⟩, _⟩
      have hy : y = σ x := by
        simpa [U, N] using congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 1 2) he
      have hz : z = t * x * σ x + c := by
        simpa [U, N] using congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 0 2) he
      have htrace : z + σ z = x * σ x := by
        rw [hz, map_add]
        calc
          _ = (t * x * σ x + σ (t * x * σ x)) + (c + σ c) := by ring
          _ = _ := by rw [hnorm, hc, add_zero]
      simp only [hy, hσ_apply, htrace, sub_self, J]
  · intro x y c d hc hd b
    refine ⟨?_, ?_, ?_⟩
    · calc
        b + σ b =
            (c + σ c) + (d + σ d) + (x * σ y + y * σ x) -
              (t + σ t) * (x * σ y + y * σ x) := by
          simp only [b, map_add, map_sub, map_mul, hσ_apply]
          ring
        _ = 0 := by simp only [hc, hd, ht, zero_add, one_mul, sub_self]
    · have hcoordinate :
          (t * x * σ x + c) + (t * y * σ y + d) + x * σ y =
            t * (x + y) * (σ x + σ y) + b := by
        dsimp only [b]
        ring
      simp only [N, hmul, map_add, hcoordinate]
    · have hcoordinate :
          (t * y * σ y + d) + (t * x * σ x + c) + y * σ x + (x * σ y - y * σ x) =
            (t * x * σ x + c) + (t * y * σ y + d) + x * σ y := by
        ring
      simp only [N, hmul, map_zero, mul_zero, zero_mul, add_zero, zero_add]
      rw [add_comm y x, add_comm (σ y) (σ x), hcoordinate]
