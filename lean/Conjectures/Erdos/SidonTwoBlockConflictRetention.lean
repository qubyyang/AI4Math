import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Sups

open scoped BigOperators

private theorem sidonRetainByDegree (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hsym : ∀ {v w}, R v w → R w v) (hirr : ∀ v, ¬ R v v) (S : Finset ℕ) :
    ∃ T ⊆ S, (∀ v ∈ T, ∀ w ∈ T, ¬ R v w) ∧
      (∑ v ∈ S, 1 / ((((S.filter (R v)).card : ℕ) : ℚ) + 1)) ≤ (T.card : ℚ) := by
  classical
  let N (U : Finset ℕ) (v : ℕ) := U.filter (R v)
  let weight (U : Finset ℕ) (v : ℕ) : ℚ := 1 / ((N U v).card + 1)
  change ∃ T ⊆ S, (∀ v ∈ T, ∀ w ∈ T, ¬ R v w) ∧
    (∑ v ∈ S, weight S v) ≤ (T.card : ℚ)
  have positive (U : Finset ℕ) (v : ℕ) : 0 < ((N U v).card : ℚ) + 1 :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, by simp⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S (fun w => (N S w).card) hS
    let C := insert v (N S v)
    let U := S \ C
    have hCS : C ⊆ S := Finset.insert_subset hv (Finset.filter_subset _ _)
    have hUS : U ⊆ S := Finset.sdiff_subset
    have hvC : v ∈ C := Finset.mem_insert_self _ _
    have hvU : v ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hvC
    have hlt : U ⊂ S := lt_of_le_of_ne hUS (fun h => hvU (h.symm ▸ hv))
    obtain ⟨T, hTU, hT, hsum⟩ := ih U hlt
    have hvT : v ∉ T := fun h => hvU (hTU h)
    have hno (w : ℕ) (hw : w ∈ T) : ¬ R v w := by
      intro h
      exact (Finset.mem_sdiff.mp (hTU hw)).2
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hUS (hTU hw), h⟩))
    have hcardC : C.card = (N S v).card + 1 :=
      Finset.card_insert_of_notMem (fun h => hirr v (Finset.mem_filter.mp h).2)
    have hC : (∑ w ∈ C, weight S w) ≤ 1 := by
      calc
        (∑ w ∈ C, weight S w) ≤ ∑ _w ∈ C, weight S v := by
          apply Finset.sum_le_sum
          intro w hw
          simp only [weight, one_div]
          apply inv_anti₀ (positive S v)
          have hcast : ((N S v).card : ℚ) ≤ (N S w).card :=
            Nat.cast_le.mpr (hmin w (hCS hw))
          gcongr
        _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardC]
          push_cast
          exact mul_one_div_cancel (ne_of_gt (positive S v))
    have hU : (∑ w ∈ U, weight S w) ≤ ∑ w ∈ U, weight U w := by
      apply Finset.sum_le_sum
      intro w _
      simp only [weight, one_div]
      apply inv_anti₀ (positive U w)
      gcongr
      exact fun x hx => Finset.mem_filter.mpr
        ⟨hUS (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    refine ⟨insert v T, Finset.insert_subset hv (hTU.trans hUS), ?_, ?_⟩
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxv | hx
      · subst x
        rcases Finset.mem_insert.mp hy with hyv | hy
        · subst y
          exact hirr v
        · exact hno y hy
      · rcases Finset.mem_insert.mp hy with hyv | hy
        · subst y
          exact fun h => hno x hx (hsym h)
        · exact hT x hx y hy
    · rw [Finset.card_insert_of_notMem hvT, Nat.cast_add, Nat.cast_one,
        ← Finset.sum_sdiff hCS (f := weight S)]
      calc
        _ ≤ (∑ w ∈ U, weight U w) + 1 := by gcongr
        _ ≤ _ := by gcongr

theorem Conjectures.Erdos.SidonTwoBlockConflictRetention : (by
  classical
  exact
    let sid := fun S : Finset ℕ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
        b - a = d - c → a = c ∧ b = d
    let D := fun S : Finset ℕ =>
      (S ×ˢ S).filter (fun p => p.1 < p.2) |>.image (fun p => p.2 - p.1)
    ∀ A B : Finset ℕ, sid A → sid B → (∀ a ∈ A, ∀ b ∈ B, a < b) →
    let mult := fun t : ℕ => ((A ×ˢ B).filter (fun p => p.2 - p.1 = t)).card
    let E := ∑ t ∈ Finset.range (B.sup id + 1), Nat.choose (mult t) 2
    (∀ a ∈ A, ∀ b ∈ B, ∀ t ∈ D A ∪ D B, t < b - a) →
    ∃ T : Finset ℕ, T ⊆ B ∧ sid (A ∪ T) ∧ B.card ^ 2 ≤ T.card * (B.card + 2 * E)) := by
  classical
  dsimp only
  intro A B hA hB hab hsep
  let F (t : ℕ) := (A ×ˢ B).filter (fun p => p.2 - p.1 = t)
  let R (v w : ℕ) : Prop :=
    v ≠ w ∧ ∃ a ∈ A, ∃ c ∈ A, v - a = w - c
  have hsym {v w : ℕ} (h : R v w) : R w v := by
    obtain ⟨hne, a, ha, c, hc, he⟩ := h
    exact ⟨hne.symm, c, hc, a, ha, he.symm⟩
  have hirr (v : ℕ) : ¬ R v v := fun h => h.1 rfl
  let N (v : ℕ) := B.filter (R v)
  let I := Finset.range (B.sup id + 1)
  let E := ∑ t ∈ I, Nat.choose (F t).card 2
  let collisions := I.sigma (fun t => (F t).offDiag)
  have hcount : (∑ v ∈ B, (N v).card) ≤ 2 * E := by
    rw [← Finset.card_sigma]
    calc
      (B.sigma N).card ≤ collisions.card := by
        apply Finset.card_le_card_of_surjOn (fun p : Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ) =>
          (⟨p.2.1.2, p.2.2.2⟩ : Σ _ : ℕ, ℕ))
        rintro ⟨v, w⟩ hp
        obtain ⟨hv, hwR⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hw, hne, a, ha, c, hc, he⟩ := Finset.mem_filter.mp hwR
        have ht : v - a ∈ I := by
          have hsup : v ≤ B.sup id := Finset.le_sup (f := id) hv
          exact Finset.mem_range.mpr (by omega)
        refine ⟨⟨v - a, (a, v), (c, w)⟩, ?_, rfl⟩
        apply Finset.mem_sigma.mpr
        exact ⟨ht, Finset.mem_offDiag.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hv⟩, rfl⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hw⟩, he.symm⟩,
           fun h => hne (congrArg Prod.snd h)⟩⟩
      _ = 2 * E := by
        rw [Finset.card_sigma, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.offDiag_card, Nat.choose_two_right, ← Nat.mul_sub_one]
        let n := (F t).card
        change n * (n - 1) = 2 * (n * (n - 1) / 2)
        exact (Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)).symm
  obtain ⟨T, hTB, hT, hweight⟩ := sidonRetainByDegree R hsym hirr B
  have hbound : B.card ^ 2 ≤ T.card * (B.card + 2 * E) := by
    rcases B.eq_empty_or_nonempty with h | h
    · simp [h]
    let g (v : ℕ) : ℚ := (N v).card + 1
    have hg (v : ℕ) (_ : v ∈ B) : 0 < g v :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hgSum : 0 < ∑ v ∈ B, g v := Finset.sum_pos hg h
    have hcs := Finset.sq_sum_div_le_sum_sq_div B (fun _ => (1 : ℚ)) hg
    have hw : (∑ v ∈ B, (1 : ℚ) / g v) ≤ (T.card : ℚ) := hweight
    have hfrac : (B.card : ℚ) ^ 2 / (∑ v ∈ B, g v) ≤ (T.card : ℚ) := by
      simpa using hcs.trans hw
    have hdSum : (∑ v ∈ B, g v) ≤ ((B.card + 2 * E : ℕ) : ℚ) := by
      have hd := (Nat.cast_le (α := ℚ)).2 hcount
      push_cast at hd ⊢
      simp only [g, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [add_comm (B.card : ℚ)]
      gcongr
    have hrat := ((div_le_iff₀ hgSum).mp hfrac).trans
      (mul_le_mul_of_nonneg_left hdSum (Nat.cast_nonneg T.card))
    exact_mod_cast hrat
  refine ⟨T, hTB, ?_, hbound⟩
  intro a ha b hb c hc d hd hab' hcd' he
  have splitPair {x y : ℕ} (hx : x ∈ A ∪ T) (hy : y ∈ A ∪ T) (hxy : x < y) :
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ T ∧ y ∈ T) ∨ (x ∈ A ∧ y ∈ T) := by
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · exact False.elim ((not_lt_of_ge (hab y hy x (hTB hx)).le) hxy)
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
  have memDiff {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) :
      y - x ∈ ((S ×ˢ S).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1) :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
  have sepA {x y u v : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y)
      (hu : u ∈ A) (hv : v ∈ T) : y - x < v - u :=
    hsep u hu v (hTB hv) (y - x) (Finset.mem_union_left _ (memDiff hx hy hxy))
  have sepB {x y u v : ℕ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y)
      (hu : u ∈ A) (hv : v ∈ T) : y - x < v - u :=
    hsep u hu v (hTB hv) (y - x) (Finset.mem_union_right _ (memDiff (hTB hx) (hTB hy) hxy))
  have crossInternal {x y u v : ℕ} (hx : x ∈ A) (hy : y ∈ A)
      (hu : u ∈ T) (hv : v ∈ T) (hxy : x < y) (huv : u < v)
      (heq : y - x = v - u) : False := by
    have hxu := hab x hx u (hTB hu)
    have hyv := hab y hy v (hTB hv)
    exact hT u hu v hv ⟨ne_of_lt huv, x, hx, y, hy, by omega⟩
  rcases splitPair ha hb hab' with ⟨haA, hbA⟩ | ⟨haT, hbT⟩ | ⟨haA, hbT⟩ <;>
    rcases splitPair hc hd hcd' with ⟨hcA, hdA⟩ | ⟨hcT, hdT⟩ | ⟨hcA, hdT⟩
  · exact hA a haA b hbA c hcA d hdA hab' hcd' he
  · exact (crossInternal haA hbA hcT hdT hab' hcd' he).elim
  · exact ((ne_of_lt (sepA haA hbA hab' hcA hdT)) he).elim
  · exact (crossInternal hcA hdA haT hbT hcd' hab' he.symm).elim
  · exact hB a (hTB haT) b (hTB hbT) c (hTB hcT) d (hTB hdT) hab' hcd' he
  · exact ((ne_of_lt (sepB haT hbT hab' hcA hdT)) he).elim
  · exact ((ne_of_lt (sepA hcA hdA hcd' haA hbT)) he.symm).elim
  · exact ((ne_of_lt (sepB hcT hdT hcd' haA hbT)) he.symm).elim
  · have hbd : b = d := Classical.byContradiction
      (fun hne => hT b hbT d hdT ⟨hne, a, haA, c, hcA, he⟩)
    have hab₀ := hab a haA b (hTB hbT)
    have hcd₀ := hab c hcA d (hTB hdT)
    exact ⟨by omega, hbd⟩
