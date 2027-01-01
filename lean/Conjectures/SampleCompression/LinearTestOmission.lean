import Mathlib

theorem Conjectures.SampleCompression.LinearTestOmission : (by
  classical
  let valid (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) :=
    ∃ z ∈ R, E z = ∅
  let read (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (U : Finset X) (i : ℕ) :=
    i ∈ R ∧ Disjoint U (E i) ∧ ∀ j ∈ R, j < i → ¬ Disjoint U (E j)
  let win (X : Type) (R : Finset ℕ) (E : ℕ → Finset X) (K : Finset X) (strict : Bool) :=
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ read X R E (U i) (r i)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, let e := ∑ i, if x ∈ E (r i) then w i else 0
               if strict then e < 1/2 else e ≤ 1/2
  exact ∀ a : ℕ, 3 ≤ a → ∃ c : ℕ, 1 ≤ c ∧ ∀ (X : Type) [Fintype X] (R : Finset ℕ) (E : ℕ → Finset X),
    valid X R E → 
    (∀ x : X, ∃ i ∈ R, x ∈ E i) →
    (∀ x y : X, (∀ i ∈ R, x ∈ E i ↔ y ∈ E i) → x = y) →
    R.card^(2*a) ≤ 2^((a-2)*Fintype.card X) →
    ∃ K : Finset X, c*K.card + Fintype.card X ≤ c*Fintype.card X ∧ win X R E K false) := by
  classical
  dsimp only
  intro a ha
  refine ⟨2 * a, by omega, ?_⟩
  intro X inst R E hvalid _ _ hbound
  obtain ⟨z, hz, hEz⟩ := hvalid
  let A (U : Finset X) := R.filter (fun i => Disjoint U (E i))
  have hA (U : Finset X) : (A U).Nonempty :=
    ⟨z, Finset.mem_filter.mpr ⟨hz, by simp [hEz]⟩⟩
  let r (U : Finset X) : ℕ := (A U).min' (hA U)
  have hr (U : Finset X) : r U ∈ R ∧ Disjoint U (E (r U)) ∧
      ∀ j ∈ R, j < r U → ¬ Disjoint U (E j) := by
    have hm : r U ∈ A U := Finset.min'_mem _ _
    have hf : r U ∈ R ∧ Disjoint U (E (r U)) := Finset.mem_filter.mp hm
    refine ⟨hf.1, hf.2, ?_⟩
    intro j hj hjlt hdis
    have hj' : j ∈ A U := Finset.mem_filter.mpr ⟨hj, hdis⟩
    have hjle : r U ≤ j := Finset.min'_le (A U) j hj'
    exact (not_lt_of_ge hjle) hjlt
  let n := Fintype.card X
  change R.card ^ (2 * a) ≤ 2 ^ ((a - 2) * n) at hbound
  let C (U : Finset X) := Finset.univ \ U
  let K (U : Finset X) := U ∪ E (r U)
  have hC (U : Finset X) : (C U).card + U.card = n := by
    simpa only [C, n, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  suffices hex : ∃ U : Finset X, n ≤ (C (K U)).card * (2 * a) by
    obtain ⟨U, hU⟩ := hex
    let V : Bool → Finset X
      | false => U
      | true => E (r U)
    refine ⟨K U, ?_, Bool, inferInstance, (fun _ => (1 / 2 : ℝ)), V,
      (fun b => r (V b)), ?_, ?_, ?_, ?_⟩
    · have hm := congrArg (fun m : ℕ => m * (2 * a)) (hC (K U))
      change ((C (K U)).card + (K U).card) * (2 * a) = n * (2 * a) at hm
      rw [Nat.add_mul] at hm
      change (2 * a) * (K U).card + n ≤ (2 * a) * n
      rw [Nat.mul_comm (2 * a) (K U).card, Nat.mul_comm (2 * a) n]
      omega
    · intro b
      cases b
      · refine ⟨?_, hr U⟩
        intro x hx
        exact Finset.mem_union_left _ hx
      · refine ⟨?_, hr (E (r U))⟩
        intro x hx
        exact Finset.mem_union_right _ hx
    · intro b
      norm_num
    · norm_num [Fintype.sum_bool]
    · intro x
      change (∑ b : Bool, if x ∈ E (r (V b)) then (1 / 2 : ℝ) else 0) ≤ 1 / 2
      rw [Fintype.sum_bool]
      change (if x ∈ E (r (E (r U))) then (1 / 2 : ℝ) else 0) +
        (if x ∈ E (r U) then (1 / 2 : ℝ) else 0) ≤ 1 / 2
      by_cases hx : x ∈ E (r U)
      · have hy : x ∉ E (r (E (r U))) :=
          Finset.disjoint_left.mp (hr (E (r U))).2.1 hx
        norm_num [hx, hy]
      · by_cases hy : x ∈ E (r (E (r U))) <;> norm_num [hx, hy]
  by_contra hnone
  have hbad (U : Finset X) : (C (K U)).card * (2 * a) < n :=
    lt_of_not_ge (fun hU => hnone ⟨U, hU⟩)
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (hbad ∅)
  let d (U : Finset X) := (C (E (r U))).card
  have hd (U : Finset X) : d U = U.card + (C (K U)).card := by
    have h₁ := hC (E (r U))
    have h₂ := hC (K U)
    have h₃ : (K U).card = U.card + (E (r U)).card :=
      Finset.card_union_of_disjoint (hr U).2.1
    change (C (E (r U))).card = _
    omega
  have hsub (U : Finset X) : U ⊆ C (E (r U)) :=
    Finset.subset_sdiff.mpr ⟨Finset.subset_univ U, (hr U).2.1⟩
  have hall : (Finset.univ : Finset (Finset X)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_finset]
  have hscaled (m : ℕ) (hm : 2 ^ n ≤ R.card * 2 ^ m) :
      a * n + 2 * n ≤ m * (2 * a) := by
    have hp : (2 : ℕ) ^ (n * (2 * a)) ≤ 2 ^ ((a - 2) * n + m * (2 * a)) := calc
      _ = (2 ^ n) ^ (2 * a) := pow_mul _ _ _
      _ ≤ (R.card * 2 ^ m) ^ (2 * a) := Nat.pow_le_pow_left hm _
      _ = R.card ^ (2 * a) * 2 ^ (m * (2 * a)) := by
        rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ ((a - 2) * n) * 2 ^ (m * (2 * a)) := Nat.mul_le_mul_right _ hbound
      _ = _ := (pow_add _ _ _).symm
    have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
    have h₁ : n * (2 * a) = a * n + a * n := by ring
    have h₂ : (a - 2) * n + 2 * n = a * n := by
      rw [← Nat.add_mul, show a - 2 + 2 = a by omega]
    omega
  by_cases hsmall : n ≤ 2 * a
  · have hzero (U : Finset X) : (C (K U)).card = 0 := by
      by_contra hne
      have hpos : 1 ≤ (C (K U)).card := by omega
      have hm := Nat.mul_le_mul_right (2 * a) hpos
      simp only [one_mul] at hm
      exact (not_lt_of_ge (hsmall.trans hm)) (hbad U)
    have hEq (U : Finset X) : U = C (E (r U)) := by
      apply Finset.eq_of_subset_of_card_le (hsub U)
      change d U ≤ U.card
      simp only [hd U, hzero U, Nat.add_zero, le_refl]
    have hinj : Function.Injective r := by
      intro U W he
      calc
        U = C (E (r U)) := hEq U
        _ = C (E (r W)) := congrArg (fun i => C (E i)) he
        _ = W := (hEq W).symm
    have hmaps : (Finset.univ : Finset (Finset X)).image r ⊆ R := by
      intro i hi
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hi
      exact (hr U).1
    have hcount : 2 ^ n ≤ R.card := by
      rw [← hall, ← Finset.card_image_of_injective Finset.univ hinj]
      exact Finset.card_le_card hmaps
    have he := hscaled 0 (by simpa only [pow_zero, mul_one] using hcount)
    omega
  · let S := (Finset.univ : Finset (Finset X)).filter (fun U => 2 * U.card ≤ n)
    have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    have hcover : (Finset.univ : Finset (Finset X)) ⊆ S ∪ S.image C := by
      intro W _
      by_cases hW : 2 * W.card ≤ n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩)
      · have hWc : 2 * (C W).card ≤ n := by
          have := hC W
          omega
        have hmem : C W ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWc⟩
        have hinvol : C (C W) = W := by
          ext x
          simp [C]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C W, hmem, hinvol⟩)
    have hlower : 2 ^ n ≤ 2 * S.card := calc
      _ = (Finset.univ : Finset (Finset X)).card := hall.symm
      _ ≤ (S ∪ S.image C).card := Finset.card_le_card hcover
      _ ≤ S.card + (S.image C).card := Finset.card_union_le _ _
      _ ≤ 2 * S.card := by
        have := Finset.card_image_le (s := S) (f := C)
        omega
    obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image S d hS
    have huSmall : 2 * U.card ≤ n := (Finset.mem_filter.mp hU).2
    have himage : S.image r ⊆ R := by
      intro i hi
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hi
      exact (hr W).1
    have hcount : S.card ≤ 2 ^ d U * R.card := by
      have hcountImage : S.card ≤ 2 ^ d U * (S.image r).card := by
        refine Finset.card_le_mul_card_image (f := r) S _ ?_
        intro i hi
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hi
        have hfiber : S.filter (fun V => r V = r W) ⊆ (C (E (r W))).powerset := by
          intro V hV
          have he := (Finset.mem_filter.mp hV).2
          apply Finset.mem_powerset.mpr
          simpa only [he] using hsub V
        have hc := Finset.card_le_card hfiber
        rw [Finset.card_powerset] at hc
        have hp : 2 ^ d W ≤ 2 ^ d U :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (hmax W hW)
        exact hc.trans hp
      exact hcountImage.trans (Nat.mul_le_mul_left _ (Finset.card_le_card himage))
    have htotal : 2 ^ n ≤ R.card * 2 ^ (d U + 1) := calc
      _ ≤ 2 * S.card := hlower
      _ ≤ 2 * (2 ^ d U * R.card) := Nat.mul_le_mul_left 2 hcount
      _ = _ := by rw [pow_succ] <;> ac_rfl
    have hweight : U.card * (2 * a) ≤ a * n := calc
      _ = a * (2 * U.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left a huSmall
    have he := hscaled (d U + 1) htotal
    simp only [hd U, Nat.add_mul, one_mul] at he
    have := hbad U
    omega
