import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Basic.ExistsUnique
import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusOrderedMonicExpansion : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (p : Fin n → Polynomial R),
      (∀ i, (p i).Monic ∧ (p i).natDegree = i.val) →
      ∀ f : Polynomial R, f.degree < n →
        ∃! c : Fin n → R, f = ∑ i, Polynomial.C (c i) * p i) := by
  classical
  intro R _ _ n
  induction n with
  | zero =>
      intro p _ f hf
      have hzero : f = 0 := by
        apply Polynomial.ext_iff.mpr
        intro k
        rw [Polynomial.coeff_zero]
        exact (Polynomial.degree_lt_iff_coeff_zero f 0).mp hf k (Nat.zero_le k)
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simpa only [Fin.sum_univ_zero] using hzero
      · intro d hd
        funext i
        exact Fin.elim0 i
  | succ n ih =>
      intro p hp f hf
      have hlastDegree : (p (Fin.last n)).natDegree = n := (hp (Fin.last n)).2
      have hlastCoeff : (p (Fin.last n)).coeff n = 1 := by
        simpa only [hlastDegree] using (hp (Fin.last n)).1.coeff_natDegree
      have hprevCoeff (i : Fin n) : (p i.castSucc).coeff n = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [(hp i.castSucc).2]
        exact i.isLt
      let g := f - Polynomial.C (f.coeff n) * p (Fin.last n)
      have hg : g.degree < n := by
        apply (Polynomial.degree_lt_iff_coeff_zero g n).mpr
        intro k hk
        change (f - Polynomial.C (f.coeff n) * p (Fin.last n)).coeff k = 0
        rcases Nat.eq_or_lt_of_le hk with heq | hlt
        · subst k
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hlastCoeff, mul_one, sub_self]
        · have hfzero : f.coeff k = 0 :=
            (Polynomial.degree_lt_iff_coeff_zero f (n + 1)).mp hf k (Nat.succ_le_of_lt hlt)
          have hpzero : (p (Fin.last n)).coeff k = 0 := by
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            rwa [hlastDegree]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hfzero, hpzero, mul_zero, sub_zero]
      obtain ⟨a, ha, ha_unique⟩ :=
        ih (fun i : Fin n => p i.castSucc) (fun i => hp i.castSucc) g hg
      change f - Polynomial.C (f.coeff n) * p (Fin.last n) =
        ∑ i : Fin n, Polynomial.C (a i) * p i.castSucc at ha
      have hcoeff (d : Fin (n + 1) → R) :
          (∑ i, Polynomial.C (d i) * p i).coeff n = d (Fin.last n) := by
        rw [Fin.sum_univ_castSucc, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul, hprevCoeff, mul_zero, Finset.sum_const_zero,
          hlastCoeff, mul_one, zero_add]
      let c : Fin (n + 1) → R := Fin.snoc a (f.coeff n)
      refine ⟨c, ?_, ?_⟩
      · change f = ∑ i : Fin (n + 1), Polynomial.C (c i) * p i
        rw [Fin.sum_univ_castSucc]
        simpa only [c, Fin.snoc_castSucc, Fin.snoc_last] using (sub_eq_iff_eq_add.mp ha)
      · intro d hd
        change f = ∑ i : Fin (n + 1), Polynomial.C (d i) * p i at hd
        have hdlast : d (Fin.last n) = f.coeff n := by
          rw [hd, hcoeff]
        have hdprev : g = ∑ i : Fin n, Polynomial.C (d i.castSucc) * p i.castSucc := by
          change f - Polynomial.C (f.coeff n) * p (Fin.last n) = _
          apply sub_eq_iff_eq_add.mpr
          simpa only [Fin.sum_univ_castSucc, hdlast] using hd
        have hprev : (fun i : Fin n => d i.castSucc) = a := ha_unique _ hdprev
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [c, Fin.snoc_last] using hdlast
        · simpa only [c, Fin.snoc_castSucc] using congrFun hprev j
