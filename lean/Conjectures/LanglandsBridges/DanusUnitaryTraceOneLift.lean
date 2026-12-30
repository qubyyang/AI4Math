import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Star.BigOperators

theorem Conjectures.LanglandsBridges.DanusUnitaryTraceOneLift : (by
  classical
  exact
    ∀ (A : Type) [Ring A] [StarRing A] (t : A) (u : ℕ → A) (e : ℕ),
      t + star t = 1 → (∀ x, t*x = x*t) →
      let R := -(∑ a ∈ Finset.range (e+1), star (u a) * u (e-a))
      star R = R ∧
        (∀ x : A, (x + star x = R ↔ ∃ y : A, y + star y = 0 ∧ x = t*R + y))) := by
  intro A _ _ t u e ht hcentral
  let R : A := -(∑ a ∈ Finset.range (e + 1), star (u a) * u (e - a))
  change star R = R ∧
    (∀ x : A, x + star x = R ↔ ∃ y : A, y + star y = 0 ∧ x = t * R + y)
  have hsum :
      (∑ a ∈ Finset.range (e + 1), star (u (e - a)) * u a) =
        ∑ a ∈ Finset.range (e + 1), star (u a) * u (e - a) := by
    calc
      (∑ a ∈ Finset.range (e + 1), star (u (e - a)) * u a) =
          ∑ a ∈ Finset.range (e + 1),
            star (u ((e + 1) - 1 - a)) * u (e - ((e + 1) - 1 - a)) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hale : a ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        simp only [Nat.add_sub_cancel, tsub_tsub_cancel_of_le hale]
      _ = _ := Finset.sum_range_reflect (fun a => star (u a) * u (e - a)) (e + 1)
  have hR : star R = R := by
    simp only [R, star_neg, star_sum, star_mul, star_star, hsum]
  have hcomm : R * star t = star t * R := by
    simpa only [star_mul, hR] using congrArg star (hcentral R)
  have hlift : t * R + star (t * R) = R := by
    rw [star_mul, hR, hcomm, ← add_mul, ht, one_mul]
  refine ⟨hR, ?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨x - t * R, ?_, ?_⟩
    · rw [star_sub, sub_add_sub_comm, hx, hlift, sub_self]
    · rw [add_comm (t * R) (x - t * R), sub_add_cancel]
  · rintro ⟨y, hy, rfl⟩
    rw [star_add, add_add_add_comm, hlift, hy, add_zero]
