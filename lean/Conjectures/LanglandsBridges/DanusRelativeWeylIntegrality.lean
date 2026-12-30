import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.Aut
import Mathlib.Data.Fintype.Card

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusRelativeWeylIntegrality : (by
  classical
  exact
    ∀ (W R : Type) [Group W] [Fintype W] [CommRing R] [Nontrivial R]
      (σ : W →* (R ≃+* R)) (t : R),
      let P := ∏ w : W, (Polynomial.X - Polynomial.C (σ w t))
      P.Monic ∧ P.natDegree = Fintype.card W ∧ P.eval t = 0 ∧
        (∀ i w, σ w (P.coeff i) = P.coeff i) ∧
        ∀ x : R, (∀ w, IsUnit (x - σ w t)) → IsUnit (P.eval x)) := by
  classical
  intro W R _ _ _ _ σ t
  dsimp only
  have evalProduct (x : R) :
      (∏ w : W, (Polynomial.X - Polynomial.C (σ w t))).eval x =
        ∏ w : W, (x - σ w t) := by
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨Polynomial.monic_prod_of_monic Finset.univ
      (fun w : W => Polynomial.X - Polynomial.C (σ w t))
      (fun w _ => Polynomial.monic_X_sub_C (σ w t)),
    Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ (fun w : W => σ w t),
    ?_, ?_, ?_⟩
  · rw [evalProduct]
    exact Finset.prod_eq_zero (f := fun w : W => t - σ w t) (Finset.mem_univ (1 : W))
      (by simp only [map_one, RingAut.one_apply, sub_self])
  · intro i w
    have hmap :
        (∏ v : W, (Polynomial.X - Polynomial.C (σ v t))).map (σ w).toRingHom =
          ∏ v : W, (Polynomial.X - Polynomial.C (σ v t)) := by
      rw [Polynomial.map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft w) _ _ ?_
      intro v
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change Polynomial.X - Polynomial.C (σ w (σ v t)) =
        Polynomial.X - Polynomial.C (σ (w * v) t)
      rw [map_mul, RingAut.mul_apply]
    simpa only [Polynomial.coeff_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using
      (congrArg (fun p : Polynomial R => p.coeff i) hmap)
  · intro x hx
    rw [evalProduct]
    exact IsUnit.prod_univ_iff.mpr hx
