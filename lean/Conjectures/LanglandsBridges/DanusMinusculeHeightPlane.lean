import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.LinearAlgebra.Span.Defs

private def danusHeightRows {k : Type} [Add k] (x : Fin 16 → k) : Fin 15 → k :=
  ![x 1,x 2,x 3+x 4,x 5,x 5+x 6,x 7+x 8,x 8,x 9+x 10,x 9,
    x 11,x 11+x 12,x 13,x 13,x 14,x 15]

private def danusHeightVector {k : Type} [Zero k] (a b : k) : Fin 16 → k :=
  ![a,0,0,b,b,0,0,0,0,0,0,0,0,0,0,0]

private def danusHeightMap (k : Type) [Field k] : (k × k) →ₗ[k] (Fin 16 → k) where
  toFun p := danusHeightVector p.1 p.2
  map_add' p q := by
    change danusHeightVector (p.1 + q.1) (p.2 + q.2) =
      danusHeightVector p.1 p.2 + danusHeightVector q.1 q.2
    simp only [danusHeightVector, Matrix.cons_add_cons, Matrix.empty_add_empty, add_zero]
  map_smul' c p := by
    change danusHeightVector (c • p.1) (c • p.2) = c • danusHeightVector p.1 p.2
    simp only [danusHeightVector, Matrix.smul_cons, Matrix.smul_empty, smul_zero]

private theorem danusHeightRows_vector {k : Type} [Field k] [CharP k 2] (a b : k) :
    danusHeightRows (danusHeightVector a b) = 0 := by
  dsimp only [danusHeightRows, danusHeightVector, Matrix.cons_val]
  simp only [add_zero, CharTwo.add_self_eq_zero, ← Matrix.zero_empty, Matrix.cons_zero_zero]

private theorem danusHeightRecover {k : Type} [Field k] [CharP k 2]
    (x : Fin 16 → k) (hx : danusHeightRows x = 0) :
    danusHeightVector (x 0) (x 3) = x := by
  simp only [danusHeightRows, Matrix.cons_eq_zero_iff] at hx
  rcases hx with ⟨h1, h2, h34, h5, h56, h78, h8, h910, h9, h11, h1112, h13, _, h14,
    h15, _⟩
  have h4 : x 4 = x 3 := (CharTwo.add_eq_zero.mp h34).symm
  have h6 : x 6 = 0 := by simpa only [h5, zero_add] using h56
  have h7 : x 7 = 0 := by simpa only [h8, add_zero] using h78
  have h10 : x 10 = 0 := by simpa only [h9, zero_add] using h910
  have h12 : x 12 = 0 := by simpa only [h11, zero_add] using h1112
  calc
    danusHeightVector (x 0) (x 3) =
        ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 13,x 14,x 15] := by
      simp only [danusHeightVector, h1, h2, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        h14, h15]
    _ = x := FinVec.etaExpand_eq x

theorem Conjectures.LanglandsBridges.DanusMinusculeHeightPlane : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2],
      let T := fun x : Fin 16 → k =>
        ![x 1,x 2,x 3+x 4,x 5,x 5+x 6,x 7+x 8,x 8,x 9+x 10,x 9,
          x 11,x 11+x 12,x 13,x 13,x 14,x 15]
      ∃ e : (k × k) ≃ₗ[k] Submodule.span k {x | T x = 0},
        (∀ a b, (e (a,b)).val = ![a,0,0,b,b,0,0,0,0,0,0,0,0,0,0,0]) ∧
        (∀ x, x ∈ Submodule.span k {y | T y = 0} ↔ T x = 0)) := by
  classical
  intro k _ _
  change ∃ e : (k × k) ≃ₗ[k] Submodule.span k {x | danusHeightRows x = 0},
    (∀ a b, (e (a,b)).val = danusHeightVector a b) ∧
    (∀ x, x ∈ Submodule.span k {y | danusHeightRows y = 0} ↔ danusHeightRows x = 0)
  let f := danusHeightMap k
  have hf (p : k × k) : danusHeightRows (f p) = 0 := danusHeightRows_vector p.1 p.2
  have hle : Submodule.span k {x | danusHeightRows x = 0} ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    intro x hx
    exact LinearMap.mem_range.mpr ⟨(x 0, x 3), danusHeightRecover x hx⟩
  have hmem (x : Fin 16 → k) :
      x ∈ Submodule.span k {y | danusHeightRows y = 0} ↔ danusHeightRows x = 0 := by
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := LinearMap.mem_range.mp (hle hx)
      calc
        danusHeightRows x = danusHeightRows (f p) := congrArg danusHeightRows hp.symm
        _ = 0 := hf p
    · intro hx
      exact Submodule.subset_span hx
  let e : (k × k) ≃ₗ[k] Submodule.span k {x | danusHeightRows x = 0} :=
    { toFun := fun p => ⟨f p, Submodule.subset_span (hf p)⟩
      invFun := fun x => (x.val 0, x.val 3)
      left_inv := by
        intro p
        cases p
        rfl
      right_inv := fun x => Subtype.ext (danusHeightRecover x.val ((hmem x.val).mp x.property))
      map_add' := fun p q => Subtype.ext (f.map_add p q)
      map_smul' := fun c p => Subtype.ext (f.map_smul c p) }
  exact ⟨e, fun a b => rfl, hmem⟩
