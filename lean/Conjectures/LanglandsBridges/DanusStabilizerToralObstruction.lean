import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.LinearAlgebra.Basis.Defs

theorem Conjectures.LanglandsBridges.DanusStabilizerToralObstruction : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
      (A : Module.End k V) (x y : V) (c u : k),
      x ≠ 0 → A x = c • x → A y = c • y + u • x → u ≠ 0 →
      A^2 ≠ A ∧ ¬ ∃ (I : Type) (B : Module.Basis I k V) (d : I → k),
        ∀ i, A (B i) = d i • B i) := by
  classical
  intro k V _ _ _ _ A x y c u hx0 hx hy hu
  constructor
  · intro hA
    have hAA (z : V) : A (A z) = A z := by
      simpa only [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply] using
        LinearMap.congr_fun hA z
    have hc : c * c = c := by
      apply smul_left_injective k hx0
      simpa only [hx, map_smul, smul_smul] using hAA x
    have hAy : A (A y) = c • y := by
      calc
        A (A y) = (c * c) • y + ((c * u) • x + (u * c) • x) := by
          simp only [hy, hx, map_add, map_smul, smul_add, smul_smul, add_assoc]
        _ = c • y := by
          rw [hc, mul_comm u c, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
    have hsum : c • y = c • y + u • x := hAy.symm.trans ((hAA y).trans hy)
    have hzero : u • x = 0 := add_left_cancel (hsum.symm.trans (add_zero _).symm)
    exact smul_ne_zero hu hx0 hzero
  · rintro ⟨I, B, d, hB⟩
    have hex : ∃ i, B.coord i x ≠ 0 := by
      by_contra hnone
      refine hx0 (B.forall_coord_eq_zero_iff.mp ?_)
      intro i
      by_contra hi
      exact hnone ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have hcomp : (B.coord i).comp A = d i • B.coord i := by
      apply B.ext
      intro j
      simp only [LinearMap.comp_apply, hB, map_smul, LinearMap.smul_apply]
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases hji : j = i
      · simp only [hji]
      · simp only [Finsupp.single_apply, if_neg hji, smul_zero]
    have hcoord (z : V) : B.coord i (A z) = d i * B.coord i z := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] using
        LinearMap.congr_fun hcomp z
    have hd : d i = c := by
      apply smul_left_injective k hi
      simpa only [hcoord, map_smul, smul_eq_mul] using
        congrArg (fun z : V => B.coord i z) hx
    have hyc : c * B.coord i y = c * B.coord i y + u * B.coord i x := by
      simpa only [hcoord, hd, map_add, map_smul, smul_eq_mul] using
        congrArg (fun z : V => B.coord i z) hy
    have hzero : u * B.coord i x = 0 := add_left_cancel (hyc.symm.trans (add_zero _).symm)
    exact mul_ne_zero hu hi hzero
