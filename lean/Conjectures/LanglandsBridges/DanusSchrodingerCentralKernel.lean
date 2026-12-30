import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusSchrodingerCentralKernel : (by
  classical
  exact
    ∀ (X Y T : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T]
      (B : Y →+ X →+ T) (ψ : T → ℂ),
      ψ 0 = 1 → (∀ x y, ψ (x+y) = ψ x * ψ y) →
      (∀ y, (∀ x, ψ (B y x) = 1) → y = 0) →
      let R := fun (x : X) (y : Y) (t : T) (f : X → ℂ) (u : X) =>
        ψ (t + B y (u+x)) * f (u+x)
      (∀ x y t a b c f, R x y t (R a b c f) = R (x+a) (y+b) (t+c-B y a) f) ∧
        (∀ x y t, ((∀ f, R x y t f = f) ↔ (x = 0 ∧ y = 0 ∧ ψ t = 1)))) := by
  classical
  intro X Y T _ _ _ B ψ _hψ_zero hψ_add hB
  dsimp only
  constructor
  · intro x y t a b c f
    funext u
    have hBadd : B (y + b) (u + x + a) = B y (u + x + a) + B b (u + x + a) :=
      congrArg (fun F : X →+ T => F (u + x + a)) (map_add B y b)
    have hphase :
        (t + B y (u + x)) + (c + B b (u + x + a)) =
          t + c - B y a + B (y + b) (u + x + a) := by
      rw [hBadd, map_add (B y) (u + x) a]
      abel
    change
      ψ (t + B y (u + x)) * (ψ (c + B b (u + x + a)) * f (u + x + a)) =
        ψ (t + c - B y a + B (y + b) (u + (x + a))) * f (u + (x + a))
    rw [← add_assoc u x a, ← mul_assoc, ← hψ_add, hphase]
  · intro x y t
    constructor
    · intro hker
      have hx : x = 0 := by
        by_contra hne
        have hzero := congrFun
          (hker (fun v : X => if v = 0 then (1 : ℂ) else 0)) (0 : X)
        have hbad : (0 : ℂ) = 1 := by
          simpa [hne] using hzero
        exact zero_ne_one hbad
      subst x
      have hphase (u : X) : ψ (t + B y u) = 1 := by
        simpa only [add_zero, mul_one] using congrFun (hker (fun _ : X => (1 : ℂ))) u
      have ht : ψ t = 1 := by
        simpa only [map_zero, add_zero] using hphase (0 : X)
      have hy : y = 0 := hB y fun u => by
        simpa only [hψ_add, ht, one_mul] using hphase u
      exact ⟨rfl, hy, ht⟩
    · rintro ⟨rfl, rfl, ht⟩ f
      funext u
      have hBzero : B (0 : Y) u = 0 :=
        congrArg (fun F : X →+ T => F u) (map_zero B)
      change ψ (t + B 0 (u + 0)) * f (u + 0) = f u
      simp only [add_zero, hBzero, ht, one_mul]
