import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusInertMiddleRootGroup : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (σ : R ≃+* R),
      Function.Involutive σ →
      (∀ y, σ y = y → ∃ z, z + σ z = y) →
      let U := fun x z : R => !![1,x,z; 0,1,σ x; 0,0,1]
      let J : Matrix (Fin 3) (Fin 3) R := !![0,0,1; 0,-1,0; 1,0,0]
      let ok := fun x z => ((U x z).map σ).transpose * J * U x z = J
      (∀ x z, ok x z ↔ z + σ z = x * σ x) ∧
      (∀ x, ∃ z, ok x z) ∧
      ∀ x y z t, ok x z → ok y t →
        U x z * U y t = U (x+y) (z+t+x*σ y) ∧ ok (x+y) (z+t+x*σ y)) := by
  classical
  intro R _ σ hInv hTrace U J ok
  have invol (a : R) : σ (σ a) = a := hInv a
  have hForm (x z : R) :
      ((U x z).map σ).transpose * J * U x z =
        !![0, 0, 1; 0, -1, 0; 1, 0, z + σ z - x * σ x] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U, J, Matrix.mul_apply, Fin.sum_univ_three, invol] <;> ring
  have hOk (x z : R) : ok x z ↔ z + σ z = x * σ x := by
    change (((U x z).map σ).transpose * J * U x z = J) ↔ _
    rw [hForm x z]
    constructor
    · intro h
      have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) R => A 2 2) h
      change z + σ z - x * σ x = 0 at he
      exact sub_eq_zero.mp he
    · intro h
      rw [h, sub_self]
  refine ⟨hOk, ?_, ?_⟩
  · intro x
    have hFixed : σ (x * σ x) = x * σ x := by
      rw [map_mul, invol, mul_comm (σ x) x]
    obtain ⟨z, hz⟩ := hTrace (x * σ x) hFixed
    exact ⟨z, (hOk x z).2 hz⟩
  · intro x y z t hx hy
    have hz := (hOk x z).1 hx
    have ht := (hOk y t).1 hy
    refine ⟨?_, (hOk (x + y) (z + t + x * σ y)).2 ?_⟩
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_three, map_add] <;> ring
    · calc
        (z + t + x * σ y) + σ (z + t + x * σ y) =
            (z + σ z) + (t + σ t) + x * σ y + σ x * y := by
          simp only [map_add, map_mul, invol]
          ring
        _ = (x + y) * σ (x + y) := by
          rw [hz, ht, map_add]
          ring
