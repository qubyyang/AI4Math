import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

private lemma tau3_bound (n u : ℕ) (hn : 1 ≤ n) (hnu : n ≤ u ^ 3) :
    (∑ d ∈ n.divisors, (d.divisors.card : ℕ)) ≤
      3 * ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ u), ((n / d).divisors.card : ℕ) := by
  have hn0 : n ≠ 0 := by omega
  let S : Finset ((ℕ × ℕ) × ℕ) :=
    ((n.divisors ×ˢ n.divisors) ×ˢ n.divisors).filter (fun t => t.1.1 * t.1.2 * t.2 = n)
  -- Step 1: LHS ≤ S.card via disjoint union over d ∈ n.divisors
  have hLHS : (∑ d ∈ n.divisors, d.divisors.card) ≤ S.card := by
    let g : ℕ → Finset ((ℕ × ℕ) × ℕ) := fun d => d.divisors.image (fun a => ((a, d / a), n / d))
    have hsub : n.divisors.biUnion g ⊆ S := by
      intro t ht
      rw [Finset.mem_biUnion] at ht
      obtain ⟨d, hd, htd⟩ := ht
      rw [Finset.mem_image] at htd
      obtain ⟨a, ha, rfl⟩ := htd
      have hd_dvd : d ∣ n := (Nat.mem_divisors.1 hd).1
      have hd0 : d ≠ 0 := fun h => hn0 (by rw [h, zero_dvd_iff] at hd_dvd; exact hd_dvd)
      have ha_dvd : a ∣ d := (Nat.mem_divisors.1 ha).1
      have hab : a * (d / a) = d := Nat.mul_div_cancel' ha_dvd
      have hmul : a * (d / a) * (n / d) = n := by rw [hab, Nat.mul_div_cancel' hd_dvd]
      have ha_n : a ∣ n := dvd_trans ha_dvd hd_dvd
      have hba_n : d / a ∣ n := dvd_trans (Nat.div_dvd_of_dvd ha_dvd) hd_dvd
      have hnd_n : n / d ∣ n := Nat.div_dvd_of_dvd hd_dvd
      exact Finset.mem_filter.2
        ⟨Finset.mem_product.2
          ⟨Finset.mem_product.2 ⟨Nat.mem_divisors.2 ⟨ha_n, hn0⟩, Nat.mem_divisors.2 ⟨hba_n, hn0⟩⟩,
           Nat.mem_divisors.2 ⟨hnd_n, hn0⟩⟩,
         hmul⟩
    have hdisj : Set.PairwiseDisjoint (↑n.divisors : Set ℕ) g := by
      intro d₁ hd₁ d₂ hd₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [Finset.mem_image] at ht₁ ht₂
      obtain ⟨a₁, ha₁, rfl⟩ := ht₁
      obtain ⟨a₂, ha₂, hEq⟩ := ht₂
      have ha_eq : a₂ = a₁ := congrArg (fun x => x.1.1) hEq
      have hdiv_eq : d₂ / a₂ = d₁ / a₁ := congrArg (fun x => x.1.2) hEq
      have hd1 : a₁ * (d₁ / a₁) = d₁ := Nat.mul_div_cancel' (Nat.mem_divisors.1 ha₁).1
      have hd2 : a₂ * (d₂ / a₂) = d₂ := Nat.mul_div_cancel' (Nat.mem_divisors.1 ha₂).1
      apply hne
      rw [← hd1, ← hd2, hdiv_eq, ha_eq]
    have hcard_g : ∀ d ∈ n.divisors, (g d).card = d.divisors.card := by
      intro d _
      refine Finset.card_image_of_injective _ fun a₁ a₂ hEq => congrArg (fun x => x.1.1) hEq
    calc ∑ d ∈ n.divisors, d.divisors.card
        = ∑ d ∈ n.divisors, (g d).card := (Finset.sum_congr rfl hcard_g).symm
      _ = (n.divisors.biUnion g).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  -- Step 2: Cover S by S₁ ∪ S₂ ∪ S₃
  let S₁ := S.filter (fun t => t.1.1 ≤ u)
  let S₂ := S.filter (fun t => t.1.2 ≤ u)
  let S₃ := S.filter (fun t => t.2 ≤ u)
  have hcover : S ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro t ht
    have hmul : t.1.1 * t.1.2 * t.2 = n := (Finset.mem_filter.1 ht).2
    by_cases h1 : t.1.1 ≤ u
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, h1⟩)
    · by_cases h2 : t.1.2 ≤ u
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, h2⟩))
      · by_cases h3 : t.2 ≤ u
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, h3⟩))
        · exfalso
          have ha : u + 1 ≤ t.1.1 := by omega
          have hb : u + 1 ≤ t.1.2 := by omega
          have hc : u + 1 ≤ t.2 := by omega
          have h12 : (u + 1) * (u + 1) ≤ t.1.1 * t.1.2 := Nat.mul_le_mul ha hb
          have h123 : (u + 1) * (u + 1) * (u + 1) ≤ t.1.1 * t.1.2 * t.2 := Nat.mul_le_mul h12 hc
          have hcube : u ^ 3 < (u + 1) * (u + 1) * (u + 1) := by nlinarith
          omega
  -- Step 3: S₂.card ≤ S₁.card and S₃.card ≤ S₁.card via cyclic shifts
  have hS2 : S₂.card ≤ S₁.card := by
    refine Finset.card_le_card_of_injOn (fun t => ((t.1.2, t.2), t.1.1)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
      obtain ⟨htS, h2⟩ := ht
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at htS ⊢
      exact ⟨⟨⟨⟨htS.1.1.2, htS.1.2⟩, htS.1.1.1⟩, by linarith [htS.2]⟩, h2⟩
    · intro t₁ _ t₂ _ hEq
      have e1 : t₁.1.2 = t₂.1.2 := congrArg (fun x => x.1.1) hEq
      have e2 : t₁.2 = t₂.2 := congrArg (fun x => x.1.2) hEq
      have e3 : t₁.1.1 = t₂.1.1 := congrArg (fun x => x.2) hEq
      ext <;> assumption
  have hS3 : S₃.card ≤ S₁.card := by
    refine Finset.card_le_card_of_injOn (fun t => ((t.2, t.1.1), t.1.2)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
      obtain ⟨htS, h3⟩ := ht
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at htS ⊢
      exact ⟨⟨⟨⟨htS.1.2, htS.1.1.1⟩, htS.1.1.2⟩, by linarith [htS.2]⟩, h3⟩
    · intro t₁ _ t₂ _ hEq
      have e1 : t₁.2 = t₂.2 := congrArg (fun x => x.1.1) hEq
      have e2 : t₁.1.1 = t₂.1.1 := congrArg (fun x => x.1.2) hEq
      have e3 : t₁.1.2 = t₂.1.2 := congrArg (fun x => x.2) hEq
      ext <;> assumption
  -- Step 4: S₁.card ≤ ∑ d ∈ n.divisors.filter (· ≤ u), (n / d).divisors.card
  have hS1 : S₁.card ≤ ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ u), (n / d).divisors.card := by
    let h : ℕ → Finset ((ℕ × ℕ) × ℕ) :=
      fun a => (n / a).divisors.image (fun b => ((a, b), (n / a) / b))
    have hsub1 : S₁ ⊆ (n.divisors.filter (fun d : ℕ => d ≤ u)).biUnion h := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨htS, hau⟩ := ht
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at htS
      obtain ⟨⟨⟨ha_div, _⟩, _⟩, hmul⟩ := htS
      have ha_dvd : t.1.1 ∣ n := (Nat.mem_divisors.1 ha_div).1
      have ha0 : 0 < t.1.1 := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
      have hbc : t.1.2 * t.2 = n / t.1.1 := by
        have h1 : t.1.1 * (t.1.2 * t.2) = n := by linarith
        exact Nat.eq_div_of_mul_eq_right ha0.ne' h1
      have hna0 : n / t.1.1 ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' ha_dvd
        rw [h0, mul_zero] at this
        exact hn0 this.symm
      have hb_dvd : t.1.2 ∣ n / t.1.1 := ⟨t.2, hbc.symm⟩
      have hb0 : 0 < t.1.2 := Nat.pos_of_dvd_of_pos hb_dvd (Nat.pos_of_ne_zero hna0)
      have hc_eq : (n / t.1.1) / t.1.2 = t.2 := by
        rw [← hbc, Nat.mul_div_cancel_left _ hb0]
      refine Finset.mem_biUnion.2 ⟨t.1.1, Finset.mem_filter.2 ⟨ha_div, hau⟩, ?_⟩
      refine Finset.mem_image.2 ⟨t.1.2, Nat.mem_divisors.2 ⟨hb_dvd, hna0⟩, ?_⟩
      ext <;> simp [hc_eq]
    calc S₁.card
        ≤ ((n.divisors.filter (fun d : ℕ => d ≤ u)).biUnion h).card := Finset.card_le_card hsub1
      _ ≤ ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ u), (h d).card := Finset.card_biUnion_le
      _ ≤ ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ u), (n / d).divisors.card :=
          Finset.sum_le_sum fun d _ => Finset.card_image_le
  -- Step 5: Combine
  have hS_le : S.card ≤ S₁.card + S₂.card + S₃.card := by
    calc S.card ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hcover
      _ ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
      _ ≤ S₁.card + (S₂.card + S₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S₁.card + S₂.card + S₃.card := by omega
  omega

theorem Conjectures.Goldbach.ExploreTau3ExactTripleFactorizationCount : (letI := Classical.propDecidable;
∀ (n u : ℕ), 1 ≤ n → 1 ≤ u → n ≤ u ^ 3 →
  (∑ d ∈ n.divisors, (d.divisors.card : ℕ)) ≤
    3 * ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ u), ((n / d).divisors.card : ℕ)) := by
  intro n u hn _ hnu
  have h := tau3_bound n u hn hnu
  have hcongr :
      ∑ d ∈ @Finset.filter ℕ (fun d : ℕ => d ≤ u) (fun _ => Classical.propDecidable _) n.divisors,
        (n / d).divisors.card =
      ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ u), (n / d).divisors.card :=
    Finset.sum_congr (by ext d; simp) (fun _ _ => rfl)
  rw [hcongr]
  exact h
