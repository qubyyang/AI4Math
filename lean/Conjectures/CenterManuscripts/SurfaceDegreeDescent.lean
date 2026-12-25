import Conjectures.CenterManuscripts.SurfaceVietaStep

open Polynomial

theorem Conjectures.CenterManuscripts.SurfaceDegreeDescent : (by
  classical
  exact ∀ (K : Type) [Field K] [CharZero K] (k a b c u v w d : Polynomial K), u ≠ 0 → v ≠ 0 → w ≠ 0 → a.natDegree < k.natDegree → b.natDegree < k.natDegree → c.natDegree < k.natDegree → v.natDegree ≤ u.natDegree → w.natDegree ≤ u.natDegree → d.natDegree < k.natDegree + u.natDegree + v.natDegree + w.natDegree → u^2+v^2+w^2-k*u*v*w-a*u-b*v-c*w=d → u.natDegree = k.natDegree + v.natDegree + w.natDegree ∧ (k*v*w+a-u).natDegree < u.natDegree) := by
  intro K _ _ k a b c u v w d hu hv hw ha hb hc hvu hwu hd heq
  have hk : k ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at ha
    omega
  have hsum : (k*v*w+a).natDegree = k.natDegree + v.natDegree + w.natDegree := by
    have hmul : (k*v*w).natDegree = k.natDegree + v.natDegree + w.natDegree := by
      rw [natDegree_mul (mul_ne_zero hk hv) hw, natDegree_mul hk hv]
    exact (natDegree_add_eq_left_of_natDegree_lt (show a.natDegree < (k*v*w).natDegree by
      omega)).trans hmul
  have hprod := (Conjectures.CenterManuscripts.SurfaceVietaStep (Polynomial K)
    k a b c u v w).2.2
  change u * (k*v*w+a-u) = v^2+w^2-b*v-c*w-(u^2+v^2+w^2-k*u*v*w-a*u-b*v-c*w) at hprod
  rw [heq] at hprod
  have hbound : (u * (k*v*w+a-u)).natDegree < u.natDegree + (k*v*w+a).natDegree := by
    rw [hprod, hsum]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by omega))
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
        rw [natDegree_pow, natDegree_pow]
        omega
      · exact lt_of_le_of_lt natDegree_mul_le (by omega)
    · exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have hsmall : (k*v*w+a-u).natDegree < (k*v*w+a).natDegree := by
    by_cases hz : k*v*w+a-u = 0
    · rw [hz, natDegree_zero]
      omega
    · rw [natDegree_mul hu hz] at hbound
      omega
  have hequal : u.natDegree = (k*v*w+a).natDegree := by
    rcases lt_trichotomy u.natDegree (k*v*w+a).natDegree with h | h | h
    · rw [natDegree_sub_eq_left_of_natDegree_lt h] at hsmall
      omega
    · exact h
    · rw [natDegree_sub_eq_right_of_natDegree_lt h] at hsmall
      omega
  exact ⟨hequal.trans hsum, hsmall.trans_eq hequal.symm⟩
