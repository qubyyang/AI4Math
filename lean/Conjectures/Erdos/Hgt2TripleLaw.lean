import Mathlib

theorem Conjectures.Erdos.Hgt2TripleLaw : (∀ (V E : Type) [DecidableEq V] [Fintype V] (J : Finset E) (B : E → Finset V)
  (a : E → ℝ), (∀ i ∈ J, 0 ≤ a i ∧ 3 ≤ (B i).card) → (∑ i ∈ J, a i) = 1 →
  (∀ x, ∃ i ∈ J, x ∈ B i ∧ 0 < a i) →
  let r := fun i => ((B i).card : ℝ)
  let w := fun x => ∑ i ∈ J with x ∈ B i, a i / r i
  let P := fun x y => if x = y then (0:ℝ) else
    (∑ i ∈ J with x ∈ B i ∧ y ∈ B i, a i / (r i * (r i - 1))) / w x
  let L := fun x y z => if x = y ∨ x = z ∨ y = z then (0:ℝ) else
    (∑ i ∈ J with x ∈ B i ∧ y ∈ B i ∧ z ∈ B i,
      a i / (r i * (r i - 1) * (r i - 2))) / w x
  (∀ x, 0 < w x) ∧ (∑ x, w x) = 1 ∧ (∀ x, ∑ y, P x y = 1) ∧
  (∀ x y, w x * P x y = w y * P y x) ∧
  (∀ y z, ∑ x, w x * L x y z = w y * P y z)) := by
  intro V E _ _ J B a ha hsum hcover r w P L
  classical
  have hr (i : E) (hi : i ∈ J) : (3 : ℝ) ≤ r i := by
    dsimp [r]
    exact_mod_cast (ha i hi).2
  have hw (x : V) : 0 < w x := by
    obtain ⟨i, hi, hx, hp⟩ := hcover x
    refine lt_of_lt_of_le (div_pos hp (show 0 < r i by linarith [hr i hi])) ?_
    unfold w
    apply Finset.single_le_sum _ (Finset.mem_filter.mpr ⟨hi, hx⟩)
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).1
    exact div_nonneg (ha j hj').1 (by linarith [hr j hj'])
  have cancel (x : V) (t : ℝ) : w x * (t / w x) = t := by
    rw [mul_comm, div_mul_cancel₀ _ (hw x).ne']
  have count (K : Finset E) (C : E → Finset V) (f : E → ℝ) :
      (∑ x : V, ∑ i ∈ K with x ∈ C i, f i) = ∑ i ∈ K, ((C i).card : ℝ) * f i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_filter]
    simp
  have erase_card (S : Finset V) (x : V) (hx : x ∈ S) :
      ((S.erase x).card : ℝ) = (S.card : ℝ) - 1 := by
    have hs : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
    rw [Finset.card_erase_of_mem hx, Nat.cast_sub hs, Nat.cast_one]
  have pair (x y : V) : w x * P x y =
      ∑ i ∈ J.filter (fun i => x ∈ B i) with y ∈ (B i).erase x,
        a i / (r i * (r i - 1)) := by
    by_cases h : x = y
    · subst y
      simp [P]
    simp only [P, h, ite_false, cancel]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hi, hx, hy⟩
      exact ⟨⟨hi, hx⟩, Ne.symm h, hy⟩
    · rintro ⟨⟨hi, hx⟩, _, hy⟩
      exact ⟨hi, hx, hy⟩
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · unfold w
    rw [count, ← hsum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    change r i * (a i / r i) = a i
    have h0 : 0 < r i := by linarith [hr i hi]
    rw [mul_comm, div_mul_cancel₀ _ h0.ne']
  · intro x
    apply mul_left_cancel₀ (hw x).ne'
    rw [Finset.mul_sum, mul_one]
    simp_rw [pair]
    rw [count]
    unfold w
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨hiJ, hx⟩ := Finset.mem_filter.mp hi
    rw [erase_card (B i) x hx]
    change (r i - 1) * (a i / (r i * (r i - 1))) = a i / r i
    have h0 : 0 < r i := by linarith [hr i hiJ]
    have h1 : 0 < r i - 1 := by linarith [hr i hiJ]
    field_simp
  · intro x y
    by_cases h : x = y
    · subst y
      rfl
    simp only [P, h, Ne.symm h, ite_false, cancel, and_comm]
  · intro y z
    by_cases hyz : y = z
    · subst z
      simp [P, L]
    let K := J.filter (fun i => y ∈ B i ∧ z ∈ B i)
    let C := fun i => ((B i).erase y).erase z
    have triple (x : V) : w x * L x y z =
        ∑ i ∈ K with x ∈ C i, a i / (r i * (r i - 1) * (r i - 2)) := by
      by_cases hxy : x = y
      · subst x
        simp [L, C, Finset.mem_erase]
      by_cases hxz : x = z
      · subst x
        simp [L, C]
      simp only [L, hxy, hxz, hyz, false_or, ite_false, cancel]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [K, C, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hi, hx, hy, hz⟩
        exact ⟨⟨hi, hy, hz⟩, hxz, hxy, hx⟩
      · rintro ⟨⟨hi, hy, hz⟩, _, _, hx⟩
        exact ⟨hi, hx, hy, hz⟩
    simp_rw [triple]
    rw [count]
    simp only [P, hyz, ite_false, cancel]
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨hiJ, hy, hz⟩ := Finset.mem_filter.mp hi
    have hz' : z ∈ (B i).erase y := Finset.mem_erase.mpr ⟨Ne.symm hyz, hz⟩
    unfold C
    rw [erase_card _ z hz', erase_card _ y hy]
    change (r i - 1 - 1) * (a i / (r i * (r i - 1) * (r i - 2))) =
      a i / (r i * (r i - 1))
    rw [show r i - 1 - 1 = r i - 2 by ring]
    have h0 : 0 < r i := by linarith [hr i hiJ]
    have h1 : 0 < r i - 1 := by linarith [hr i hiJ]
    have h2 : 0 < r i - 2 := by linarith [hr i hiJ]
    field_simp
