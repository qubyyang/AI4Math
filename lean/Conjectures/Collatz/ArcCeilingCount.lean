import Mathlib

theorem Conjectures.Collatz.ArcCeilingCount : (by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (K m M : ℕ) (x a : ℕ → ℕ), 1 ≤ K →
      path K x a → (∀ i ≤ K, m ≤ x i ∧ x i ≤ M) →
      let b := ((Finset.range K).filter fun j => 3 ≤ a j).card;
      let E := ∑ i ∈ Finset.range K, (a i - 2);
      4 ^ b * 2 ^ E * (∏ j ∈ Finset.range b, (m + 2 * j)) ≤
        ∏ j ∈ Finset.range b, (3 * (M - 2 * j) + 1))) := by
  classical
  dsimp only
  intro K m M x a _ hp hband
  rcases hp with ⟨_, hinj, hodd, hedge⟩
  let s := (Finset.range K).filter fun i => 3 ≤ a i
  change 4 ^ s.card * 2 ^ (∑ i ∈ Finset.range K, (a i - 2)) *
      (∏ j ∈ Finset.range s.card, (m + 2 * j)) ≤
    ∏ j ∈ Finset.range s.card, (3 * (M - 2 * j) + 1)
  have lower (t : Finset ℕ) : ∀ (L : ℕ),
      (∀ v ∈ t, v % 2 = 1 ∧ L ≤ v) →
      (∏ j ∈ Finset.range t.card, (L + 2 * j)) ≤ ∏ v ∈ t, v := by
    refine Finset.induction_on_min (motive := fun t => ∀ (L : ℕ),
      (∀ v ∈ t, v % 2 = 1 ∧ L ≤ v) →
      (∏ j ∈ Finset.range t.card, (L + 2 * j)) ≤ ∏ v ∈ t, v) t ?_ ?_
    · simp
    · intro u r hlt ih L ht
      obtain ⟨huodd, hLu⟩ := ht u (Finset.mem_insert_self u r)
      have htail := ih (L + 2) (by
        intro v hv
        have huv := hlt v hv
        have hvodd := (ht v (Finset.mem_insert_of_mem hv)).1
        exact ⟨hvodd, by omega⟩)
      have hnot : u ∉ r := fun hu => (lt_irrefl u) (hlt u hu)
      have hshift :
          (∏ j ∈ Finset.range r.card, (L + 2 * (j + 1))) =
            ∏ j ∈ Finset.range r.card, (L + 2 + 2 * j) :=
        Finset.prod_congr rfl (fun j _ => by omega)
      rw [Finset.card_insert_of_notMem hnot,
        Finset.prod_range_succ' (fun j => L + 2 * j) r.card, Finset.prod_insert hnot]
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [hshift, Nat.mul_comm _ L]
      exact Nat.mul_le_mul hLu htail
  have upper (t : Finset ℕ) : ∀ (U : ℕ),
      (∀ v ∈ t, v % 2 = 1 ∧ v ≤ U) →
      (∏ v ∈ t, (3 * v + 1)) ≤ ∏ j ∈ Finset.range t.card, (3 * (U - 2 * j) + 1) := by
    refine Finset.induction_on_max (motive := fun t => ∀ (U : ℕ),
      (∀ v ∈ t, v % 2 = 1 ∧ v ≤ U) →
      (∏ v ∈ t, (3 * v + 1)) ≤
        ∏ j ∈ Finset.range t.card, (3 * (U - 2 * j) + 1)) t ?_ ?_
    · simp
    · intro u r hlt ih U ht
      obtain ⟨huodd, huU⟩ := ht u (Finset.mem_insert_self u r)
      have htail := ih (U - 2) (by
        intro v hv
        have hvu := hlt v hv
        have hvodd := (ht v (Finset.mem_insert_of_mem hv)).1
        exact ⟨hvodd, by omega⟩)
      have hnot : u ∉ r := fun hu => (lt_irrefl u) (hlt u hu)
      have hshift :
          (∏ j ∈ Finset.range r.card, (3 * (U - 2 * (j + 1)) + 1)) =
            ∏ j ∈ Finset.range r.card, (3 * (U - 2 - 2 * j) + 1) :=
        Finset.prod_congr rfl (fun j _ => by omega)
      rw [Finset.card_insert_of_notMem hnot,
        Finset.prod_range_succ' (fun j => 3 * (U - 2 * j) + 1) r.card,
        Finset.prod_insert hnot]
      simp only [Nat.mul_zero, Nat.sub_zero]
      rw [hshift, Nat.mul_comm _ (3 * U + 1)]
      exact Nat.mul_le_mul (show 3 * u + 1 ≤ 3 * U + 1 by omega) htail
  have hmem (i : ℕ) (hi : i ∈ s) : i < K ∧ 3 ≤ a i := by
    change i ∈ (Finset.range K).filter (fun j => 3 ≤ a j) at hi
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hin : Set.InjOn x (↑s : Set ℕ) := by
    intro i hi j hj hij
    exact hinj (Set.mem_Iic.mpr (hmem i hi).1.le) (Set.mem_Iic.mpr (hmem j hj).1.le) hij
  have hout : Set.InjOn (fun i => x (i + 1)) (↑s : Set ℕ) := by
    intro i hi j hj hij
    have heq : i + 1 = j + 1 :=
      hinj (Set.mem_Iic.mpr (hmem i hi).1) (Set.mem_Iic.mpr (hmem j hj).1) hij
    omega
  have hl := lower (s.image (fun i => x (i + 1))) m (by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hiK : i + 1 ≤ K := (hmem i hi).1
    exact ⟨hodd _ hiK, (hband _ hiK).1⟩)
  rw [Finset.card_image_of_injOn hout, Finset.prod_image (f := fun n : ℕ => n) hout] at hl
  have hu := upper (s.image x) M (by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hiK : i ≤ K := (hmem i hi).1.le
    exact ⟨hodd _ hiK, (hband _ hiK).2⟩)
  rw [Finset.card_image_of_injOn hin, Finset.prod_image (f := fun n : ℕ => 3 * n + 1) hin] at hu
  have hsum : (∑ i ∈ s, (a i - 2)) = ∑ i ∈ Finset.range K, (a i - 2) := by
    apply Finset.sum_filter_of_ne
    intro i _ hi
    omega
  have hprod :
      (∏ i ∈ s, ((4 : ℕ) * 2 ^ (a i - 2)) * x (i + 1)) =
        ∏ i ∈ s, (3 * x i + 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    have ha := (hmem i hi).2
    have hexp : 2 + (a i - 2) = a i := by omega
    calc
      _ = (2 : ℕ) ^ (2 + (a i - 2)) * x (i + 1) := by rw [pow_add] <;> norm_num
      _ = _ := by rw [hexp]; exact (hedge i (hmem i hi).1).2
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, hsum] at hprod
  exact (Nat.mul_le_mul_left _ hl).trans (hprod.le.trans hu)
