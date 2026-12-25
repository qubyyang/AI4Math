import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC04

theorem Conjectures.Bsd.ClosureVmarkAxesClosed : (∀ (s : Finset ℕ) (rw : Bool), (Conjectures.Bsd.SeedC04.WallDom.axes s rw).Closed) := by
  intro s rw
  constructor
  · intro x hx
    cases rw
    · exact hx
    · exact True.intro
  · intro x y hx hy
    cases rw
    · exact RatReal.add hx hy
    · exact True.intro
  · intro x hx
    cases rw
    · exact RatReal.neg hx
    · exact True.intro
  · intro A v t hA hv ht
    have hOn : A.mat.On s := hA.1
    have hCols : v.Cols s := hv.1
    have entry (i j : ℕ) :
        (A + t • v.sq).mat i j = A.mat i j + t • (star (v () i) * v () j) := by
      rw [SeedC03.HMat.mat_add, SeedC03.HMat.mat_smul, SeedC03.HMat.mat_sq,
        SeedC03.QMat.add_apply, SeedC03.QMat.smul_apply, SeedC03.QMat.mul_apply,
        finsum_unique, SeedC03.QMat.adj_apply]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      by_contra hi
      apply hij
      rw [entry, hOn.1.eq_zero hi j, hCols.eq_zero hi (), star_zero, zero_mul,
        smul_zero, add_zero]
    · intro i j hij
      by_contra hj
      apply hij
      rw [entry, hOn.2.eq_zero hj i, hCols.eq_zero hj (), mul_zero, smul_zero, add_zero]
    · intro i j
      have ht' : (t : ℍ) ∈ WallDom.field rw := by
        cases rw
        · change RatReal t at ht
          obtain ⟨q, rfl⟩ := ht
          exact mem_qRat.mpr ⟨q, (Quaternion.coe_ratCast q).symm⟩
        · exact coe_mem_qReal t
      have hv' (k : ℕ) : v () k ∈ WallDom.field rw :=
        qRat_le (WallDom.field rw) (hv.2.1 () k)
      rw [entry, ← Quaternion.coe_mul_eq_smul]
      exact add_mem (hA.2 i j) (mul_mem ht' (mul_mem (star_mem (hv' i)) (hv' j)))
