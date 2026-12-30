import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusThirdOrderOrbitAlgebra : (by
  classical
  exact
    ∀ (k R : Type) [Field k] [CharP k 3] [CommRing R] [Algebra k R]
      (D : Derivation k R R) (e : R →ₐ[k] k),
      let t := fun f : R => Polynomial.C (e f) +
        Polynomial.C (e (D f)) * Polynomial.X +
        Polynomial.C (e (D (D f)) / 2) * Polynomial.X ^ 2
      (∀ f g, Polynomial.X ^ 3 ∣ t (f*g) - t f * t g) ∧
      (∀ f g, t (f+g) = t f + t g) ∧
      (∀ a : k, t (algebraMap k R a) = Polynomial.C a) ∧
      ∀ (p : Polynomial k) (f : R), D f = 0 → e f = 0 →
        Polynomial.X ^ 3 ∣ p - t f → p.natDegree < 3 → p = 0) := by
  intro k R _ _ _ _ D e
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g
    have htwo : (2 : k) ≠ 0 :=
      (CharP.cast_eq_zero_iff k 3 2).not.mpr (by decide)
    have leibniz_mul (a b : R) : D (a * b) = a * D b + b * D a := by
      simpa only [smul_eq_mul] using D.leibniz a b
    have hlinear : e (D (f * g)) = e f * e (D g) + e g * e (D f) := by
      simp only [leibniz_mul, map_add, map_mul]
    have hquadratic :
        e (D (D (f * g))) / 2 =
          e f * (e (D (D g)) / 2) + e g * (e (D (D f)) / 2) +
            e (D f) * e (D g) := by
      apply (div_eq_iff htwo).2
      have hcancel (x : k) : x / 2 * 2 = x := div_mul_cancel₀ x htwo
      simp only [leibniz_mul, map_add, map_mul, add_mul, mul_assoc, hcancel]
      ring
    refine ⟨-(Polynomial.C (e (D f)) * Polynomial.C (e (D (D g)) / 2) +
        Polynomial.C (e (D (D f)) / 2) * Polynomial.C (e (D g)) +
        Polynomial.C (e (D (D f)) / 2) * Polynomial.C (e (D (D g)) / 2) *
          Polynomial.X), ?_⟩
    simp only [hlinear, hquadratic, map_mul, Polynomial.C_add]
    ring
  · intro f g
    simp only [map_add, add_div]
    ring
  · intro a
    simp only [D.map_algebraMap, e.commutes, Algebra.algebraMap_self_apply, map_zero,
      zero_div, zero_mul, add_zero]
  · intro p f hf he hdvd hdegree
    have hp : (Polynomial.X : Polynomial k) ^ 3 ∣ p := by
      simpa only [hf, he, map_zero, zero_div, Polynomial.C_0, zero_mul, add_zero,
        sub_zero] using hdvd
    exact Polynomial.eq_zero_of_dvd_of_natDegree_lt hp (by
      simpa only [Polynomial.natDegree_X_pow] using hdegree)
