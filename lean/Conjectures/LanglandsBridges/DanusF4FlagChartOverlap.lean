import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusF4FlagChartOverlap : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2],
      let F := fun x y z : k => (![1,x,y,z,y^2,x*z+y^3,y*z,z^2] : Fin 8 → k)
      let G := fun a c u p : k => (![a,1,c,a*p+c*u,u,p,c*p+u^2,a*p^2+u^3] : Fin 8 → k)
      let S := {v : k × k × k × k // v.1 ≠ 0 ∧ v.2.1^2 = v.1*v.2.2.1}
      ∃ e : (kˣ × k × k) ≃ S,
        ∀ v, let x := v.1.val
             let w := (e v).val
             G w.1 w.2.1 w.2.2.1 w.2.2.2 = x⁻¹ • F x v.2.1 v.2.2) := by
  intro k _ _ F G S
  have two_zero : (2 : k) = 0 := CharP.ofNat_eq_zero k 2
  have addTwice (s t : k) : s + t + t = s := by
    rw [add_assoc, ← two_mul, two_zero, zero_mul, add_zero]
  let forward : kˣ × k × k → S := fun v => by
    let a : k := (v.1 : k)⁻¹
    let y := v.2.1
    let z := v.2.2
    refine ⟨(a, a * y, a * y ^ 2, z + y * (a * y ^ 2)), inv_ne_zero v.1.ne_zero, ?_⟩
    change (a * y) ^ 2 = a * (a * y ^ 2)
    ring
  let backward : S → kˣ × k × k := fun w =>
    let a := w.val.1
    let y := a⁻¹ * w.val.2.1
    ((Units.mk0 a w.property.1)⁻¹, y, w.val.2.2.2 + y * w.val.2.2.1)
  have leftInv : Function.LeftInverse backward forward := by
    rintro ⟨x, y, z⟩
    let a : k := (x : k)⁻¹
    have ha : a ≠ 0 := inv_ne_zero x.ne_zero
    have hy : a⁻¹ * (a * y) = y := by
      rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Units.ext
      change ((x : k)⁻¹)⁻¹ = (x : k)
      exact inv_inv _
    · exact hy
    · change z + y * (a * y ^ 2) + (a⁻¹ * (a * y)) * (a * y ^ 2) = z
      rw [hy, addTwice]
  have rightInv : Function.RightInverse backward forward := by
    rintro ⟨⟨a, c, u, p⟩, ha, hquad⟩
    change a ≠ 0 at ha
    change c ^ 2 = a * u at hquad
    let y := a⁻¹ * c
    have hc : a * y = c := by
      dsimp [y]
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    have hu : a * y ^ 2 = u := by
      calc
        a * y ^ 2 = (a * y) * y := by ring
        _ = c * y := by rw [hc]
        _ = a⁻¹ * c ^ 2 := by dsimp [y]; ring
        _ = u := by rw [hquad, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    apply Subtype.ext
    change ((a⁻¹)⁻¹, (a⁻¹)⁻¹ * y, (a⁻¹)⁻¹ * y ^ 2,
      p + y * u + y * ((a⁻¹)⁻¹ * y ^ 2)) = (a, c, u, p)
    simp only [inv_inv, hc, hu, addTwice]
  let e : (kˣ × k × k) ≃ S := ⟨forward, backward, leftInv, rightInv⟩
  refine ⟨e, ?_⟩
  rintro ⟨x, y, z⟩
  let a : k := (x : k)⁻¹
  have hx : a * (x : k) = 1 := inv_mul_cancel₀ x.ne_zero
  change G a (a * y) (a * y ^ 2) (z + y * (a * y ^ 2)) = a • F (x : k) y z
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ Fin.rec0))))))) i
  · change a = a * 1
    rw [mul_one]
  · exact hx.symm
  · rfl
  · change a * (z + y * (a * y ^ 2)) + (a * y) * (a * y ^ 2) = a * z
    calc
      _ = a * z + (2 : k) * (a ^ 2 * y ^ 3) := by ring
      _ = a * z := by rw [two_zero, zero_mul, add_zero]
  · rfl
  · change z + y * (a * y ^ 2) = a * ((x : k) * z + y ^ 3)
    calc
      _ = z + a * y ^ 3 := by ring
      _ = a * ((x : k) * z + y ^ 3) := by
        rw [mul_add, ← mul_assoc a (x : k) z, hx, one_mul]
  · change (a * y) * (z + y * (a * y ^ 2)) + (a * y ^ 2) ^ 2 = a * (y * z)
    calc
      _ = a * (y * z) + (2 : k) * (a ^ 2 * y ^ 4) := by ring
      _ = a * (y * z) := by rw [two_zero, zero_mul, add_zero]
  · change a * (z + y * (a * y ^ 2)) ^ 2 + (a * y ^ 2) ^ 3 = a * z ^ 2
    calc
      _ = a * z ^ 2 + (2 : k) * (a ^ 2 * y ^ 3 * z + a ^ 3 * y ^ 6) := by ring
      _ = a * z ^ 2 := by rw [two_zero, zero_mul, add_zero]
