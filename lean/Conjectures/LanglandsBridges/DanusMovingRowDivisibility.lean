import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Polynomial.Div

theorem Conjectures.LanglandsBridges.DanusMovingRowDivisibility : (by
  classical
  exact
    ∀ (R k X : Type) [CommRing R] [Field k] (ev : X → R →+* k)
      (D f : Polynomial R) (m : ℕ),
      (∀ a : R, (∀ x, ev x a = 0) → a = 0) → D.Monic →
      (∀ x, (D.map (ev x))^m ∣ f.map (ev x)) →
      ∃! g : Polynomial R, f = D^m * g) := by
  intro R k X _ _ ev D f m hdetect hD hdiv
  have hmonic : (D ^ m).Monic := hD.pow m
  have hmap (x : X) : (f %ₘ (D ^ m)).map (ev x) = 0 := by
    rw [Polynomial.map_modByMonic (ev x) hmonic]
    apply (Polynomial.modByMonic_eq_zero_iff_dvd (hmonic.map (ev x))).2
    simpa only [Polynomial.map_pow] using hdiv x
  have hrem : f %ₘ (D ^ m) = 0 := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    apply hdetect
    intro x
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun p : Polynomial k => p.coeff n) (hmap x)
  refine ⟨f /ₘ (D ^ m), ?_, ?_⟩
  · simpa only [hrem, zero_add] using (Polynomial.modByMonic_add_div f (D ^ m)).symm
  · intro g hg
    change f = D ^ m * g at hg
    rw [hg, Polynomial.mul_divByMonic_cancel_left g hmonic]
