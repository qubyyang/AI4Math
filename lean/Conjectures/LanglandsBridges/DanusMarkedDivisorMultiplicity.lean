import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Lemmas

theorem Conjectures.LanglandsBridges.DanusMarkedDivisorMultiplicity : (by
  classical
  exact
    ∀ (X J P : Type) [AddCommGroup P] (b : X) (a : X → P) (deg : P →+ ℤ)
      (m : X → J →₀ ℤ),
      (∀ x, deg (a x) = 1) →
      (∀ p : P, ∃ v : X →₀ ℤ, v.sum (fun x n => n • a x) = p) →
      (∀ v : X →₀ ℤ, v.sum (fun x n => n • a x) = 0 →
        v.sum (fun x n => n • m x) = 0) →
      (∀ p, deg p = 0 → ∀ n : ℕ, 0 < n → ∃ q : P, deg q = 0 ∧ n • q = p) →
      ∀ v : X →₀ ℤ, v.sum (fun x n => n • m x) =
        (deg (v.sum (fun x n => n • a x))) • m b) := by
  classical
  intro X J P inst b a deg m hdeg hsurj hrel hdiv v
  let pointSum : (X →₀ ℤ) →+ P :=
    Finsupp.liftAddHom fun x => zmultiplesHom P (a x)
  let multSum : (X →₀ ℤ) →+ (J →₀ ℤ) :=
    Finsupp.liftAddHom fun x => zmultiplesHom (J →₀ ℤ) (m x)
  change multSum v = (deg (pointSum v)) • m b
  let base : X →₀ ℤ := Finsupp.single b (deg (pointSum v))
  let residual : X →₀ ℤ := v - base
  have hpointBase : pointSum base = (deg (pointSum v)) • a b := by
    simp only [base, pointSum, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  have hmultBase : multSum base = (deg (pointSum v)) • m b := by
    simp only [base, multSum, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  have hdegResidual : deg (pointSum residual) = 0 := by
    change deg (pointSum (v - base)) = 0
    rw [map_sub pointSum, map_sub deg, hpointBase, map_zsmul, hdeg b,
      Int.zsmul_eq_mul, mul_one, sub_self]
  have hzero : multSum residual = 0 := by
    apply Finsupp.ext
    intro j
    change multSum residual j = 0
    let n : ℕ := (multSum residual j).natAbs.succ
    obtain ⟨q, _, hq⟩ := hdiv (pointSum residual) hdegResidual n (Nat.succ_pos _)
    obtain ⟨u, hu⟩ := hsurj q
    change pointSum u = q at hu
    have hpoint : pointSum (residual - n • u) = 0 := by
      rw [map_sub, map_nsmul, hu, hq, sub_self]
    have hmult : multSum (residual - n • u) = 0 := hrel _ hpoint
    rw [map_sub, map_nsmul] at hmult
    have hcoord := congrArg (Finsupp.applyAddHom j) (sub_eq_zero.mp hmult)
    rw [map_nsmul, Int.nsmul_eq_mul] at hcoord
    have hdvd : (n : ℤ) ∣ multSum residual j := ⟨multSum u j, hcoord⟩
    have hlt : (multSum residual j).natAbs < (n : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      exact Nat.lt_succ_self _
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
  change multSum (v - base) = 0 at hzero
  rw [map_sub, hmultBase] at hzero
  exact sub_eq_zero.mp hzero
