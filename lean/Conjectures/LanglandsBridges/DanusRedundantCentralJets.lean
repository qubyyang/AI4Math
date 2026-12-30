import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

open Polynomial

theorem Conjectures.LanglandsBridges.DanusRedundantCentralJets : (by
  classical
  exact
    ∀ (k : Type) [Field k] (P D : Polynomial k) (f : Polynomial k → Polynomial k),
      P.Monic → D.Monic → D ∣ P →
      ∀ a b : Polynomial k, ∃ u v w : Polynomial k,
        u.degree < P.degree ∧ v.degree < P.degree ∧ w.degree < P.degree ∧
        D ∣ u-a ∧ D^2 ∣ v+P*w+f u-b) := by
  intro k inst P D f hP _hD hDP a b
  let u := a %ₘ P
  let c := b - f u
  let q := c /ₘ P
  let v := c %ₘ P
  let w := q %ₘ P
  refine ⟨u, v, w, degree_modByMonic_lt a hP, degree_modByMonic_lt c hP,
    degree_modByMonic_lt q hP, dvd_trans hDP (dvd_modByMonic_sub a P), ?_⟩
  have hc : v + P * q = b - f u := modByMonic_add_div c P
  have hw : P ∣ w - q := dvd_modByMonic_sub q P
  obtain ⟨r, hr⟩ := hw
  refine dvd_trans (pow_dvd_pow_of_dvd hDP 2) ⟨r, ?_⟩
  calc
    v + P * w + f u - b = (v + P * w) - (b - f u) := by ring
    _ = (v + P * w) - (v + P * q) := congrArg (fun t => v + P * w - t) hc.symm
    _ = P * (w - q) := by ring
    _ = P ^ 2 * r := by rw [hr, pow_two, mul_assoc]
