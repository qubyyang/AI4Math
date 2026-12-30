import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

theorem Conjectures.LanglandsBridges.DanusCompactScalarImageFactor : (by
  classical
  exact
    ∀ (k H U V X Y : Type) [Field k] [AddCommGroup H] [Module k H]
      [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
      [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
      (d : U →ₗ[k] H) (p : H →ₗ[k] V) (a : X →ₗ[k] H) (b : H →ₗ[k] Y),
      LinearMap.range a ≤ LinearMap.range d → LinearMap.ker p ≤ LinearMap.ker b →
      ∃ l : X →ₗ[k] U, ∃ r : V →ₗ[k] Y, d.comp l = a ∧ r.comp p = b ∧
        b.comp a = r.comp ((p.comp d).comp l)) := by
  classical
  intro k H U V X Y hk hH mH hU mU hV mV hX mX hY mY d p a b hRange hKer
  obtain ⟨s, hs⟩ :=
    LinearMap.exists_rightInverse_of_surjective d.rangeRestrict d.range_rangeRestrict
  let aRange : X →ₗ[k] LinearMap.range d :=
    a.codRestrict (LinearMap.range d) (fun x => hRange (LinearMap.mem_range_self a x))
  let l : X →ₗ[k] U := s.comp aRange
  have hl : d.comp l = a := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun z : LinearMap.range d => (z : H))
      (LinearMap.congr_fun hs (aRange x))
  let bRange : LinearMap.range p →ₗ[k] Y :=
    (p.ker.liftQ b hKer).comp p.quotKerEquivRange.symm.toLinearMap
  obtain ⟨r, hr⟩ := LinearMap.exists_extend bRange
  have hrp : r.comp p = b := by
    apply LinearMap.ext
    intro x
    calc
      r (p x) = bRange (p.rangeRestrict x) := LinearMap.congr_fun hr (p.rangeRestrict x)
      _ = b x := by
        change p.ker.liftQ b hKer
          (p.quotKerEquivRange.symm ⟨p x, LinearMap.mem_range_self p x⟩) = b x
        simp only [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
          Submodule.liftQ_apply]
  refine ⟨l, r, hl, hrp, ?_⟩
  calc
    b.comp a = (r.comp p).comp (d.comp l) := by rw [hrp, hl]
    _ = r.comp ((p.comp d).comp l) := by simp only [LinearMap.comp_assoc]
