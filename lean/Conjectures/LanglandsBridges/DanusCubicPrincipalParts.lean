import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.RingTheory.PowerSeries.Inverse

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusCubicPrincipalParts : (by
  classical
  exact
    ∀ (k : Type) [Field k] (r : ℕ) (Y : PowerSeries k),
      0 < r → Y.order = r →
      let L := fun f : PowerSeries k => fun j : Fin 3 =>
        fun i : Fin ((j.val+1)*r) => PowerSeries.coeff i.val f
      (∀ f g : PowerSeries k, (L f = L g ↔ (Y^3 ∣ f-g))) ∧
      ∀ a : Fin (3*r) → k, ∃! p : Polynomial k,
        p.degree < (3*r : ℕ) ∧ L p 2 = a) := by
  classical
  intro k _ r Y _ hY L
  have hY0 : Y ≠ 0 := by
    intro h
    exact ENat.natCast_ne_top r (hY.symm.trans (PowerSeries.order_eq_top.mpr h))
  have hfactor : (PowerSeries.X : PowerSeries k) ^ r * Y.divXPowOrder = Y := by
    simpa only [hY, ENat.toNat_natCast] using
      (PowerSeries.X_pow_order_mul_divXPowOrder (f := Y))
  have hassoc : Associated ((PowerSeries.X : PowerSeries k) ^ r) Y := by
    obtain ⟨u, hu⟩ := PowerSeries.isUnit_divided_by_X_pow_order hY0
    exact ⟨u, by simpa only [hu] using hfactor⟩
  have hcube : Associated ((PowerSeries.X : PowerSeries k) ^ (3 * r)) (Y ^ 3) := by
    rw [Nat.mul_comm 3 r, pow_mul]
    exact hassoc.pow_pow
  constructor
  · intro f g
    rw [← hcube.dvd_iff_dvd_left, PowerSeries.X_pow_dvd_iff]
    constructor
    · intro h n hn
      have hcoeff : PowerSeries.coeff n f = PowerSeries.coeff n g :=
        congrFun (congrFun h (2 : Fin 3)) (⟨n, hn⟩ : Fin (3 * r))
      rw [map_sub, hcoeff, sub_self]
    · intro h
      funext j i
      change PowerSeries.coeff i.val f = PowerSeries.coeff i.val g
      have hj : j.val + 1 ≤ 3 := Nat.succ_le_of_lt j.isLt
      have hi : i.val < 3 * r :=
        lt_of_lt_of_le i.isLt (Nat.mul_le_mul_right r hj)
      simpa only [map_sub, sub_eq_zero] using h i.val hi
  · intro a
    let p : Polynomial k := ∑ i : Fin (3 * r), Polynomial.monomial i.val (a i)
    have hp (n : ℕ) :
        p.coeff n = ∑ i : Fin (3 * r), (Polynomial.monomial i.val (a i)).coeff n := by
      exact Polynomial.finsetSum_coeff Finset.univ
        (fun i : Fin (3 * r) => Polynomial.monomial i.val (a i)) n
    have hpdeg : p.degree < (3 * r : ℕ) := by
      apply (Polynomial.degree_lt_iff_coeff_zero p (3 * r)).mpr
      intro n hn
      rw [hp]
      apply Finset.sum_eq_zero
      intro i _
      exact Polynomial.coeff_monomial_of_ne _ (ne_of_gt (i.isLt.trans_le hn))
    have hpcoeff (i : Fin (3 * r)) : p.coeff i.val = a i := by
      rw [hp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact Polynomial.coeff_monomial_same _ _
      · intro j _ hji
        exact Polynomial.coeff_monomial_of_ne _ (fun h => hji (Fin.ext h.symm))
    refine ⟨p, ⟨hpdeg, ?_⟩, ?_⟩
    · funext i
      change PowerSeries.coeff i.val (p : PowerSeries k) = a i
      rw [Polynomial.coeff_coe]
      exact hpcoeff i
    · intro q hq
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro n
      by_cases hn : n < 3 * r
      · let i : Fin (3 * r) := ⟨n, hn⟩
        have hqi : PowerSeries.coeff i.val (q : PowerSeries k) = a i :=
          congrFun hq.2 i
        rw [Polynomial.coeff_coe] at hqi
        exact hqi.trans (hpcoeff i).symm
      · have hle : 3 * r ≤ n := le_of_not_gt hn
        rw [(Polynomial.degree_lt_iff_coeff_zero q (3 * r)).mp hq.1 n hle,
          (Polynomial.degree_lt_iff_coeff_zero p (3 * r)).mp hpdeg n hle]
