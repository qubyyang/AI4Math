import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

theorem Conjectures.LanglandsBridges.DanusRibbonLeadingWeight : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Infinite k] [Fintype I] (w : I → ℕ) (x : I → k),
      x ≠ 0 →
      ∃! h : ℕ, ∃ p : I → Polynomial k,
        (∀ (t : k), t ≠ 0 → ∀ i, t^h * (p i).eval t = t^(w i) * x i) ∧
        (fun i => (p i).eval 0) ≠ 0 ∧
        ∀ i, (p i).eval 0 = if w i = h then x i else 0) := by
  classical
  intro k I _ _ _ w x hx
  have exists_nonzero (f : I → k) (hf : f ≠ 0) : ∃ i, f i ≠ 0 := by
    by_contra h
    apply hf
    funext i
    change f i = 0
    by_contra hi
    exact h ⟨i, hi⟩
  let s : Finset I := Finset.univ.filter (fun i => x i ≠ 0)
  have mem_s (i : I) : i ∈ s ↔ x i ≠ 0 := by
    simp [s]
  obtain ⟨i, hi⟩ := exists_nonzero x hx
  have hs : s.Nonempty := ⟨i, (mem_s i).2 hi⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s w hs
  have hxj : x j ≠ 0 := (mem_s j).1 hj
  have hle (i : I) (hi : x i ≠ 0) : w j ≤ w i := hmin i ((mem_s i).2 hi)
  let p : I → Polynomial k := fun i => Polynomial.monomial (w i - w j) (x i)
  have hpzero (i : I) : (p i).eval 0 = if w i = w j then x i else 0 := by
    change (Polynomial.monomial (w i - w j) (x i)).eval 0 = _
    rw [Polynomial.eval_monomial]
    by_cases hi : x i = 0
    · simp [hi]
    · by_cases he : w i = w j
      · simp [he]
      · have hlt : w j < w i := lt_of_le_of_ne (hle i hi) (fun he' => he he'.symm)
        have hpos : w i - w j ≠ 0 := ne_of_gt (Nat.sub_pos_of_lt hlt)
        rw [ite_eq_right he, zero_pow hpos, mul_zero]
  refine ⟨w j, ⟨p, ?_, ?_, hpzero⟩, ?_⟩
  · intro t _ i
    change t ^ w j * (Polynomial.monomial (w i - w j) (x i)).eval t = _
    rw [Polynomial.eval_monomial]
    by_cases hi : x i = 0
    · simp [hi]
    · calc
        t ^ w j * (x i * t ^ (w i - w j)) =
            (t ^ w j * t ^ (w i - w j)) * x i := by
              rw [mul_comm (x i) (t ^ (w i - w j)), ← mul_assoc]
        _ = t ^ w i * x i := by
          rw [← pow_add, Nat.add_sub_of_le (hle i hi)]
  · intro hp
    have h := congrFun hp j
    change (p j).eval 0 = 0 at h
    rw [hpzero j, ite_eq_left rfl] at h
    exact hxj h
  · rintro h ⟨q, hqeval, hqzero, hqconst⟩
    obtain ⟨l, hl⟩ := exists_nonzero (fun i => (q i).eval 0) hqzero
    have hwlh : w l = h := by
      by_contra hne
      exact hl ((hqconst l).trans (ite_eq_right hne))
    have hxl : x l ≠ 0 := by
      intro hz
      exact hl ((hqconst l).trans (by rw [ite_eq_left hwlh, hz]))
    have hjh : w j ≤ h := by
      rw [← hwlh]
      exact hle l hxl
    have hpoly : Polynomial.X ^ h * q j = Polynomial.monomial (w j) (x j) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.finite_singleton (0 : k)).infinite_compl.mono ?_
      intro t ht
      have ht0 : t ≠ 0 := by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
      change (Polynomial.X ^ h * q j).eval t =
        (Polynomial.monomial (w j) (x j)).eval t
      rw [Polynomial.eval_mul, Polynomial.eval_X_pow, Polynomial.eval_monomial,
        mul_comm (x j) (t ^ w j)]
      exact hqeval t ht0 j
    refine le_antisymm ?_ hjh
    apply le_of_not_gt
    intro hlt
    have hc := congrArg (fun r : Polynomial k => r.coeff (w j)) hpoly
    change (Polynomial.X ^ h * q j).coeff (w j) =
      (Polynomial.monomial (w j) (x j)).coeff (w j) at hc
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt),
      Polynomial.coeff_monomial_same] at hc
    exact hxj hc.symm
