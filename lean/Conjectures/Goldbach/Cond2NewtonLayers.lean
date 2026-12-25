import Mathlib

theorem Conjectures.Goldbach.Cond2NewtonLayers : (∀ (I : Type) (s : Finset I) (x : I → ℝ), (∀ i ∈ s, 0 ≤ x i) →
  ∀ k : ℕ, let e := fun j => ∑ t ∈ s.powersetCard j, ∏ i ∈ t, x i
  ((k+2 : ℕ) : ℝ) * ((s.card-k : ℕ) : ℝ) * e k * e (k+2) ≤
    ((k+1 : ℕ) : ℝ) * ((s.card-k-1 : ℕ) : ℝ) * (e (k+1))^2) := by
  classical
  intro I s x hx k
  clear hx
  let E (t : Finset I) (j : ℕ) := ∑ u ∈ t.powersetCard j, ∏ i ∈ u, x i
  have zero (t : Finset I) : E t 0 = 1 := by
    simp [E, Finset.powersetCard_zero]
  have vanish (t : Finset I) (j : ℕ) (h : t.card < j) : E t j = 0 := by
    simp [E, Finset.powersetCard_eq_empty.mpr h]
  have ins (t : Finset I) (a : I) (ha : a ∉ t) (j : ℕ) :
      E (insert a t) (j+1) = E t (j+1) + x a * E t j := by
    have hn (u : Finset I) (hu : u ∈ t.powersetCard j) : a ∉ u :=
      fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
    have hd : Disjoint (t.powersetCard (j+1)) ((t.powersetCard j).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro u hu hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact ha ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_insert_self _ _))
    have hinj : Set.InjOn (fun u : Finset I => insert a u)
        (↑(t.powersetCard j) : Set (Finset I)) := by
      intro u hu v hv
      exact (Finset.insert_right_inj (hn u hu) (hn v hv)).mp
    unfold E
    rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hd, Finset.sum_image hinj,
      Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
    intro u hu
    exact Finset.prod_insert (hn u hu)
  have del (t : Finset I) (a : I) (ha : a ∈ t) (j : ℕ) :
      E t (j+1) = E (t.erase a) (j+1) + x a * E (t.erase a) j := by
    simpa only [Finset.insert_erase ha] using ins (t.erase a) a (Finset.notMem_erase a t) j
  have weighted (t : Finset I) (j : ℕ) :
      (∑ i ∈ t, x i * E (t.erase i) j) = ((j+1 : ℕ) : ℝ) * E t (j+1) := by
    induction t using Finset.induction_on generalizing j with
    | empty =>
      rw [vanish ∅ (j+1) (by simp), Finset.sum_empty, mul_zero]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.erase_insert ha, ins t a ha j]
      cases j with
      | zero =>
        simp only [zero]
        have h := ih 0
        simp only [zero] at h
        rw [h]
        push_cast
        ring
      | succ m =>
        have hsum :
            (∑ i ∈ t, x i * E ((insert a t).erase i) (m+1)) =
            ∑ i ∈ t, (x i * E (t.erase i) (m+1) + x a * (x i * E (t.erase i) m)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hne : a ≠ i := fun h => ha (h.symm ▸ hi)
          rw [Finset.erase_insert_of_ne hne,
            ins (t.erase i) a (fun h => ha (Finset.mem_erase.mp h).2) m]
          ring
        rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ih (m+1), ih m]
        push_cast
        ring
  have plain (t : Finset I) (j : ℕ) (hj : j ≤ t.card) :
      (∑ i ∈ t, E (t.erase i) j) = ((t.card-j : ℕ) : ℝ) * E t j := by
    rw [Nat.cast_sub hj]
    cases j with
    | zero => simp [zero]
    | succ m =>
      have h : (∑ i ∈ t, E (t.erase i) (m+1)) + (∑ i ∈ t, x i * E (t.erase i) m) =
          (t.card : ℝ) * E t (m+1) := by
        rw [← Finset.sum_add_distrib]
        calc
          _ = ∑ _i ∈ t, E t (m+1) :=
            Finset.sum_congr rfl fun i hi => (del t i hi m).symm
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [weighted t m] at h
      rw [sub_mul]
      exact eq_sub_of_add_eq h
  change ((k+2 : ℕ) : ℝ) * ((s.card-k : ℕ) : ℝ) * E s k * E s (k+2) ≤
    ((k+1 : ℕ) : ℝ) * ((s.card-k-1 : ℕ) : ℝ) * (E s (k+1))^2
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hsize : s.card < k+2
    · rw [vanish s (k+2) hsize, show s.card-k-1 = 0 by omega]
      simp
    have weaker (m : ℕ) (hm : m < k) (u : Finset I) (hu : m < u.card) :
        E u m * E u (m+2) ≤ (E u (m+1))^2 := by
      have hp : 0 < ((m+2 : ℕ) : ℝ) * ((u.card-m : ℕ) : ℝ) := by
        have : 0 < u.card-m := by omega
        positivity
      apply (mul_le_mul_iff_right₀ hp).mp
      rw [← mul_assoc]
      refine (ih m hm u).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · exact Nat.cast_le.mpr (by omega)
      · exact Nat.cast_le.mpr (by omega)
    let A (i : I) := E (s.erase i) k
    let B (i : I) := E (s.erase i) (k+1)
    have pair (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) :
        0 ≤ (x i * A i * B j - x i * B i * A j) +
          (x j * A j * B i - x j * B j * A i) := by
      by_cases hij : i = j
      · subst j
        exact le_of_eq (by ring)
      have hji : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
      have hij' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      let u := (s.erase i).erase j
      have heq : (s.erase j).erase i = u := Finset.erase_right_comm
      have di (r : ℕ) : E (s.erase i) (r+1) = E u (r+1) + x j * E u r :=
        del _ _ hji r
      have dj (r : ℕ) : E (s.erase j) (r+1) = E u (r+1) + x i * E u r := by
        rw [del _ _ hij' r, heq]
      unfold A B
      cases k with
      | zero =>
        rw [di 0, dj 0]
        simp only [zero]
        linarith only [sq_nonneg (x i - x j)]
      | succ m =>
        have hu : m < u.card := by
          unfold u
          rw [Finset.card_erase_of_mem hji, Finset.card_erase_of_mem hi]
          omega
        have hpos := mul_nonneg (sq_nonneg (x i - x j))
          (sub_nonneg.mpr (weaker m (by omega) u hu))
        rw [di (m+1), dj (m+1), di m, dj m]
        linarith only [hpos]
    have total := Finset.sum_nonneg (s := s) fun i hi =>
      Finset.sum_nonneg (s := s) fun j hj => pair i hi j hj
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul] at total
    unfold A B at total
    rw [weighted s k, weighted s (k+1), plain s k (by omega), plain s (k+1) (by omega),
      show s.card - (k+1) = s.card-k-1 by omega] at total
    linarith only [total]
