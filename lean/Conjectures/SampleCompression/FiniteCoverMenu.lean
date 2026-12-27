import Mathlib

open scoped BigOperators

theorem Conjectures.SampleCompression.FiniteCoverMenu : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let law (X : Type) [Fintype X] (H : Set (X → Bool)) (p : Bool)
      (q : Finset (X × Bool) → (X → Bool) → ℝ) : Prop :=
    (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1) ∧
    (p = true → ∀ T f, 0 < q T f → f ∈ H)
  let score (X : Type) [Fintype X] (q : Finset (X × Bool) → (X → Bool) → ℝ)
      (z : ℝ) (S : Finset (X × Bool)) : ℝ :=
    ∑ T ∈ S.powerset, z^T.card *
      (∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0)
  let menu (X : Type) [Fintype X] (H : Set (X → Bool)) (p : Bool) (a : ℝ) : Prop :=
    ∃ (m : ℕ) (C : ℝ) (q : Fin m → Finset (X × Bool) → (X → Bool) → ℝ),
      0 < m ∧ 1 < C ∧ (∀ j, law X H p (q j)) ∧
      ∀ z : ℝ, 0 < z → z ≤ 1 → ∃ j : Fin m, ∀ S, real X H S → S.Nonempty →
        C * z ^ a ≤ score X (q j) z S
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)), H.Nonempty →
    ∀ (p : Bool) (r a : ℝ), 0 ≤ r → r < a →
      (∀ z : ℝ, 0 < z → z < 1 → ∃ q, law X H p q ∧
        ∀ S, real X H S → z ^ r ≤ score X q z S) →
      menu X H p a) := by
  classical
  intro real law score menu X inst H hH p r a hr hra hlocal
  let A := Finset (X × Bool)
  let Q := A → (X → Bool) → ℝ
  have ha : 0 < a := hr.trans_lt hra
  obtain ⟨f₀, hf₀⟩ := hH
  let K : Finset (X → Bool) := Finset.univ.filter (fun f => f ∈ H)
  have hK (f : X → Bool) : f ∈ K ↔ f ∈ H := by simp [K]
  have hcard : 0 < (K.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨f₀, (hK f₀).mpr hf₀⟩ : 0 < K.card)
  let c : ℝ := (K.card : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr hcard
  let pick (T : A) : X → Bool :=
    if h : real X H T then Classical.choose h else f₀
  have hpick (T : A) : pick T ∈ H := by
    by_cases h : real X H T
    · simpa only [pick, dite_eq_left h] using (Classical.choose_spec h).1
    · simpa only [pick, dite_eq_right h] using hf₀
  have hfit (T : A) (h : real X H T) :
      ∀ x b, (x,b) ∈ T → pick T x = b := by
    simpa only [pick, dite_eq_left h] using (Classical.choose_spec h).2
  let q₀ : Q := fun T f =>
    if T = ∅ then (if f ∈ K then c else 0) else (if f = pick T then 1 else 0)
  have hqnon (T : A) (f : X → Bool) : 0 ≤ q₀ T f := by
    dsimp only [q₀]
    split_ifs <;> first | exact hc.le | norm_num
  have hq₀ : law X H p q₀ := by
    refine ⟨hqnon, ?_, ?_⟩
    · intro T
      by_cases he : T = ∅
      · simp only [q₀, ite_eq_left he]
        have hfilter : Finset.univ.filter (fun f : X → Bool => f ∈ K) = K := by
          ext f
          simp
        rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hcard.ne'
      · simp [q₀, he]
    · intro _ T f hf
      by_cases he : T = ∅
      · by_cases hk : f ∈ K
        · exact (hK f).mp hk
        · simp [q₀, he, hk] at hf
      · by_cases hp : f = pick T
        · exact hp.symm ▸ hpick T
        · simp [q₀, he, hp] at hf
  let mass (T S : A) : ℝ :=
    ∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q₀ T f else 0
  have hnon (T S : A) (f : X → Bool) :
      0 ≤ (if (∀ x b, (x,b) ∈ S → f x = b) then q₀ T f else 0) := by
    split_ifs
    · exact hqnon T f
    · exact le_rfl
  have hmass (T S : A) : 0 ≤ mass T S :=
    Finset.sum_nonneg (fun f _ => hnon T S f)
  have hsingle (T S : A) (f : X → Bool)
      (hf : ∀ x b, (x,b) ∈ S → f x = b) : q₀ T f ≤ mass T S := by
    have hle :
        (if (∀ x b, (x,b) ∈ S → f x = b) then q₀ T f else 0) ≤ mass T S :=
      Finset.single_le_sum (fun g _ => hnon T S g) (Finset.mem_univ f)
    simpa only [ite_eq_left hf] using hle
  have hempty (S : A) (hS : real X H S) : c ≤ mass ∅ S := by
    obtain ⟨f, hf, hfitf⟩ := hS
    have hval : q₀ ∅ f = c := by simp [q₀, (hK f).mpr hf]
    simpa only [hval] using hsingle ∅ S f hfitf
  have hself (S : A) (hS : real X H S) (hne : S.Nonempty) : 1 ≤ mass S S := by
    have hval : q₀ S (pick S) = 1 := by simp [q₀, hne.ne_empty]
    simpa only [hval] using hsingle S S (pick S) (hfit S hS)
  have hzero (S : A) (hS : real X H S) : c ≤ score X q₀ 0 S := by
    have hle : (0 : ℝ) ^ (∅ : A).card * mass ∅ S ≤ score X q₀ 0 S := by
      change _ ≤ ∑ T ∈ S.powerset, (0 : ℝ) ^ T.card * mass T S
      exact Finset.single_le_sum
        (fun T _ => mul_nonneg (pow_nonneg (by norm_num) _) (hmass T S))
        (Finset.empty_mem_powerset S)
    change (0 : ℝ) ^ (0 : ℕ) * mass ∅ S ≤ score X q₀ 0 S at hle
    rw [pow_zero, one_mul] at hle
    exact (hempty S hS).trans hle
  have hone (S : A) (hS : real X H S) (hne : S.Nonempty) :
      c + 1 ≤ score X q₀ 1 S := by
    have hpair : (∅ : A) ∉ ({S} : Finset A) := by
      simpa only [Finset.mem_singleton] using hne.ne_empty.symm
    have hsub : ({∅, S} : Finset A) ⊆ S.powerset := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with hT | hT
      · rw [hT]
        exact Finset.empty_mem_powerset S
      · rw [hT]
        exact Finset.mem_powerset_self S
    change c + 1 ≤ ∑ T ∈ S.powerset, (1 : ℝ) ^ T.card * mass T S
    simp only [one_pow, one_mul]
    calc
      c + 1 ≤ mass ∅ S + mass S S := add_le_add (hempty S hS) (hself S hS hne)
      _ = ∑ T ∈ ({∅, S} : Finset A), mass T S := by
        rw [Finset.sum_insert hpair, Finset.sum_singleton]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ => hmass T S)
  have hpoint (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
      ∃ (C : ℝ) (q : Q), 1 < C ∧ law X H p q ∧
        ∀ S : A, real X H S → S.Nonempty → C * z ^ a < score X q z S := by
    by_cases hz₀ : z = 0
    · subst z
      refine ⟨2, q₀, by norm_num, hq₀, ?_⟩
      intro S hS _
      rw [Real.zero_rpow ha.ne', mul_zero]
      exact hc.trans_le (hzero S hS)
    by_cases hz₁ : z = 1
    · subst z
      refine ⟨1 + c / 2, q₀, by linarith, hq₀, ?_⟩
      intro S hS hne
      rw [Real.one_rpow, mul_one]
      exact (show 1 + c / 2 < c + 1 by linarith).trans_le (hone S hS hne)
    have hzpos : 0 < z := lt_of_le_of_ne hz.1 (fun h => hz₀ h.symm)
    have hzlt : z < 1 := lt_of_le_of_ne hz.2 hz₁
    obtain ⟨q, hq, hscore⟩ := hlocal z hzpos hzlt
    have hpowa : 0 < z ^ a := Real.rpow_pos_of_pos hzpos a
    have hratio : 1 < z ^ r / z ^ a :=
      (one_lt_div₀ hpowa).mpr (Real.rpow_lt_rpow_of_exponent_gt hzpos hzlt hra)
    obtain ⟨C, hC, hCr⟩ := exists_between hratio
    exact ⟨C, q, hC, hq, fun S hS _ =>
      ((lt_div_iff₀ hpowa).mp hCr).trans_le (hscore S hS)⟩
  let Samples := {S : A // real X H S ∧ S.Nonempty}
  let I := {w : ℝ × Q // 1 < w.1 ∧ law X H p w.2}
  let U (i : I) : Set ℝ :=
    {z | ∀ S : Samples, i.val.1 * z ^ a < score X i.val.2 z S.val}
  have hcont (q : Q) (S : A) : Continuous (fun z : ℝ => score X q z S) := by
    change Continuous (fun z : ℝ => ∑ T ∈ S.powerset, z ^ T.card *
      (∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0))
    exact continuous_finsetSum _ (fun T _ => (continuous_id.pow T.card).mul continuous_const)
  have hU (i : I) : IsOpen (U i) := by
    have heq : U i =
        ⋂ S : Samples, {z : ℝ | i.val.1 * z ^ a < score X i.val.2 z S.val} := by
      ext z
      simp only [U, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact isOpen_iInter_of_finite (fun S =>
      isOpen_lt (continuous_const.mul (Real.continuous_rpow_const ha.le))
        (hcont i.val.2 S.val))
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i : I, U i := by
    intro z hz
    obtain ⟨C, q, hC, hq, hs⟩ := hpoint z hz
    exact Set.mem_iUnion.mpr ⟨⟨(C, q), hC, hq⟩,
      fun S => hs S.val S.prop.1 S.prop.2⟩
  obtain ⟨t, ht⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover U hU hcover
  have htne : t.Nonempty := by
    have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht hz)
    exact ⟨i, hi⟩
  obtain ⟨k, _, hmin⟩ := t.exists_min_image (fun i : I => i.val.1) htne
  let e : (↥t) ≃ Fin t.card := t.equivFin
  refine ⟨t.card, k.val.1, (fun j => (e.symm j).val.val.2),
    htne.card_pos, k.prop.1, (fun j => (e.symm j).val.prop.2), ?_⟩
  intro z hz hz₁
  obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (ht (show z ∈ Set.Icc (0 : ℝ) 1 from ⟨hz.le, hz₁⟩))
  refine ⟨e ⟨i, hi⟩, ?_⟩
  intro S hS hne
  have hs : i.val.1 * z ^ a < score X i.val.2 z S :=
    (show ∀ V : Samples, i.val.1 * z ^ a < score X i.val.2 z V.val from hzi)
      ⟨S, hS, hne⟩
  simpa only [Equiv.symm_apply_apply] using
    (mul_le_mul_of_nonneg_right (hmin i hi) (Real.rpow_nonneg hz.le a)).trans hs.le
