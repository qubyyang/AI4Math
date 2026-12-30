import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusTrialityCorootFrames : (by
  classical
  exact
    ∀ (T : Type) [CommGroup T],
      ∃ e : (T × T) ≃* (T × T),
        (∀ u v : T, e (u,v) = (u^2 / v^3, v^2 / u)) ∧
        (∀ x y : T, e.symm (x,y) = (x^2 * y^3, x * y^2)) ∧
        (∀ (g : T →* T) (u v : T), e (g u, g v) = (g (e (u,v)).1, g (e (u,v)).2)) ∧
        (∀ (p : T × T) (m : ℕ), (e p)^m = 1 ↔ p^m = 1)) := by
  intro T _
  let e : (T × T) ≃* (T × T) :=
    { toFun := fun p => (p.1 ^ 2 / p.2 ^ 3, p.2 ^ 2 / p.1)
      invFun := fun p => (p.1 ^ 2 * p.2 ^ 3, p.1 * p.2 ^ 2)
      left_inv := by
        rintro ⟨u, v⟩
        change ((u ^ 2 / v ^ 3) ^ 2 * (v ^ 2 / u) ^ 3,
          (u ^ 2 / v ^ 3) * (v ^ 2 / u) ^ 2) = (u, v)
        apply Prod.ext <;> apply Additive.ofMul.injective <;>
          simp only [ofMul_mul, ofMul_div, ofMul_pow] <;> abel
      right_inv := by
        rintro ⟨x, y⟩
        change ((x ^ 2 * y ^ 3) ^ 2 / (x * y ^ 2) ^ 3,
          (x * y ^ 2) ^ 2 / (x ^ 2 * y ^ 3)) = (x, y)
        apply Prod.ext <;> apply Additive.ofMul.injective <;>
          simp only [ofMul_mul, ofMul_div, ofMul_pow] <;> abel
      map_mul' := by
        intro p q
        change ((p.1 * q.1) ^ 2 / (p.2 * q.2) ^ 3, (p.2 * q.2) ^ 2 / (p.1 * q.1)) =
          (p.1 ^ 2 / p.2 ^ 3 * (q.1 ^ 2 / q.2 ^ 3), p.2 ^ 2 / p.1 * (q.2 ^ 2 / q.1))
        simp only [mul_pow, div_mul_div_comm] }
  refine ⟨e, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro g u v
    change ((g u) ^ 2 / (g v) ^ 3, (g v) ^ 2 / g u) = (g (u ^ 2 / v ^ 3), g (v ^ 2 / u))
    simp only [map_div, map_pow]
  · intro p m
    rw [← map_pow e p m]
    exact map_eq_one_iff e e.injective
