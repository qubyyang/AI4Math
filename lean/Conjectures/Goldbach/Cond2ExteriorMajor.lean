import Mathlib

open Finset

namespace Cond2ExteriorAux

private def elem {I : Type} (s : Finset I) (x : I → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

private def extend (a : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | k + 1 => f (k + 1) + a * f k

private theorem elem_insert {I : Type} [DecidableEq I] {s : Finset I} {i : I}
    (hi : i ∉ s) (x : I → ℝ) : elem (insert i s) x = extend (x i) (elem s x) := by
  funext k
  cases k with
  | zero => simp [extend, elem]
  | succ k =>
    have hout : ∀ t ∈ s.powersetCard k, i ∉ t :=
      fun _ ht => notMem_mono (mem_powersetCard.mp ht).1 hi
    have hd : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert i)) := by
      apply disjoint_left.mpr
      intro t ht hit
      obtain ⟨u, _, rfl⟩ := mem_image.mp hit
      exact hi ((mem_powersetCard.mp ht).1 (mem_insert_self i u))
    have hinj : Set.InjOn (insert i) (↑(s.powersetCard k) : Set (Finset I)) := by
      intro t ht u hu he
      exact (insert_right_inj (hout t ht) (hout u hu)).mp he
    simp only [extend, elem]
    rw [powersetCard_succ_insert hi, sum_union hd, sum_image hinj, mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun t ht => prod_insert (hout t ht))

private theorem elem_range (n : ℕ) (y : ℕ → ℝ) :
    elem (range (n + 1)) y = extend (y n) (elem (range n) y) := by
  rw [range_add_one, elem_insert notMem_range_self]

private theorem elem_nonneg (n : ℕ) {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (k : ℕ) :
    0 ≤ elem (range n) z k :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hz i

private theorem extend_le {a b : ℝ} {f g : ℕ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : ∀ k, 0 ≤ g k) (h : ∀ k, f k ≤ g k) (k : ℕ) :
    extend a f k ≤ extend b g k := by
  cases k with
  | zero => exact h 0
  | succ k =>
    simp only [extend]
    exact add_le_add (h _) ((mul_le_mul_of_nonneg_left (h k) ha).trans
      (mul_le_mul_of_nonneg_right hab (hg k)))

private theorem pair_le {a d b c : ℝ} {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hs : a + d ≤ b + c) (hp : a * d = b * c) (k : ℕ) :
    extend a (extend d f) k ≤ extend c (extend b f) k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    have h := mul_le_mul_of_nonneg_right hs (hf k)
    cases k with
    | zero =>
      simp only [extend]
      linarith only [h]
    | succ k =>
      have he : a * d * f k = b * c * f k := congrArg (· * f k) hp
      simp only [extend]
      linarith only [h, he]

-- Keep the first factor until a smaller factor allows us to extract a.
private theorem extract_factor (a : ℝ) (ha : 0 < a) (y : ℕ → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hfirst : a ≤ y 0) :
    ∃ z : ℕ → ℝ, (∀ i, 0 ≤ z i) ∧
      (∀ n, a ^ n ≤ ∏ j ∈ range n, z j ∨
        a * (∏ j ∈ range n, z j) = ∏ j ∈ range (n + 1), y j) ∧
      ∀ n k, extend a (elem (range n) z) k ≤ elem (range (n + 1)) y k := by
  classical
  let good (n : ℕ) := ∀ i : ℕ, i ≤ n → a ≤ y i
  let b (n : ℕ) := if good n then y 0 else a
  have hb (n : ℕ) : a ≤ b n := by
    unfold b
    split
    · exact hfirst
    · exact le_rfl
  have hbpos (n : ℕ) := ha.trans_le (hb n)
  have hb0 : b 0 = y 0 := by
    have h0 : good 0 := by
      intro i hi
      simpa [Nat.eq_zero_of_le_zero hi] using hfirst
    exact if_pos h0
  let z (n : ℕ) := b n * y (n + 1) / b (n + 1)
  have hz (n : ℕ) : 0 ≤ z n :=
    div_nonneg (mul_nonneg (hbpos n).le (hy _)) (hbpos _).le
  have hp (n : ℕ) : b (n + 1) * z n = b n * y (n + 1) :=
    mul_div_cancel₀ _ (hbpos _).ne'
  have stay (n : ℕ) (hc : a ≤ y (n + 1)) : b (n + 1) = b n ∧ z n = y (n + 1) := by
    have hg : good (n + 1) ↔ good n := by
      constructor
      · exact fun h i hi => h i (by omega)
      · intro h i hi
        by_cases he : i = n + 1
        · exact he.symm ▸ hc
        · exact h i (by omega)
    have he : b (n + 1) = b n := by simp only [b, hg]
    refine ⟨he, mul_left_cancel₀ (hbpos (n + 1)).ne' ?_⟩
    rw [hp, he]
  have hs (n : ℕ) : b (n + 1) + z n ≤ b n + y (n + 1) := by
    by_cases hc : a ≤ y (n + 1)
    · rw [(stay n hc).1, (stay n hc).2]
    have hn : ¬ good (n + 1) := fun h => hc (h _ le_rfl)
    have he : b (n + 1) = a := if_neg hn
    have hm := hp n
    rw [he] at hm ⊢
    apply le_of_mul_le_mul_of_pos_left _ ha
    linarith only [hm, mul_nonneg (sub_nonneg.mpr (hb n)) (sub_nonneg.mpr (le_of_not_ge hc))]
  have total (n : ℕ) : b n * (∏ j ∈ range n, z j) = ∏ j ∈ range (n + 1), y j := by
    induction n with
    | zero => simp [hb0]
    | succ n ih =>
      rw [prod_range_succ z n, prod_range_succ y (n + 1), ← ih]
      calc
        _ = (b (n + 1) * z n) * (∏ j ∈ range n, z j) := by ring
        _ = _ := by rw [hp]; ring
  refine ⟨z, hz, ?_, ?_⟩
  · intro n
    by_cases hn : good n
    · left
      calc
        a ^ n = ∏ _j ∈ range n, a := by simp
        _ ≤ ∏ j ∈ range n, z j := by
          apply prod_le_prod₀ (fun _ _ => ha.le)
          intro j hj
          have h := hn (j + 1) (mem_range.mp hj)
          rw [(stay j h).2]
          exact h
    · right
      have he : b n = a := if_neg hn
      rw [← he, total]
  · have aux (n k : ℕ) : extend (b n) (elem (range n) z) k ≤ elem (range (n + 1)) y k := by
      induction n generalizing k with
      | zero =>
        rw [hb0, elem_range 0 y]
        have he : elem (range 0) z = elem (range 0) y := by
          funext m
          cases m with
          | zero => simp [elem]
          | succ m =>
            have hem : (range 0).powersetCard (m + 1) = ∅ :=
              powersetCard_eq_empty.mpr (by simp)
            simp [elem, hem, -range_zero]
        rw [he]
      | succ n ih =>
        rw [elem_range n z, elem_range (n + 1) y]
        exact (pair_le (elem_nonneg n hz) (hs n) (hp n) k).trans
          (extend_le (hy _) le_rfl (elem_nonneg (n + 1) hy) ih k)
    intro n k
    exact (extend_le ha.le (hb n) (elem_nonneg n hz) (fun _ => le_rfl) k).trans (aux n k)

end Cond2ExteriorAux

open Cond2ExteriorAux

theorem Conjectures.Goldbach.Cond2ExteriorMajor : (∀ (I : Type) (s : Finset I) (x : I → ℝ) (y : ℕ → ℝ),
  (∀ i ∈ s, 0 < x i) → (∀ j, 0 ≤ y j) →
  (∀ u ⊆ s, ∏ i ∈ u, x i ≤ ∏ j ∈ Finset.range u.card, y j) →
  ∀ k : ℕ, (∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i) ≤
    ∑ t ∈ (Finset.range s.card).powersetCard k, ∏ j ∈ t, y j) := by
  classical
  intro I s x
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro y hx hy h k
    rcases s.eq_empty_or_nonempty with he | hne
    · subst s
      cases k with
      | zero => simp
      | succ k =>
        have hem (J : Type) : (∅ : Finset J).powersetCard (k + 1) = ∅ :=
          powersetCard_eq_empty.mpr (by simp)
        simp [hem]
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image x hne
    have ha := hx i hi
    have hfirst : x i ≤ y 0 := by
      simpa using h {i} (singleton_subset_iff.mpr hi)
    obtain ⟨z, hz, hprefix, hsum⟩ := extract_factor (x i) ha y hy hfirst
    have hsub : ∀ u ⊆ s.erase i, ∏ j ∈ u, x j ≤ ∏ j ∈ range u.card, z j := by
      intro u hu
      have hus : u ⊆ s := hu.trans (erase_subset _ _)
      rcases hprefix u.card with hlarge | heq
      · calc
          _ ≤ ∏ _j ∈ u, x i :=
            prod_le_prod₀ (fun j hj => (hx j (hus hj)).le) (fun j hj => hmax j (hus hj))
          _ = x i ^ u.card := prod_const _
          _ ≤ _ := hlarge
      · have hout : i ∉ u := notMem_mono hu (notMem_erase _ _)
        have hh := h (insert i u) (insert_subset_iff.mpr ⟨hi, hus⟩)
        rw [prod_insert hout, card_insert_of_notMem hout, ← heq] at hh
        exact le_of_mul_le_mul_of_pos_left hh ha
    have hrec : ∀ m, elem (s.erase i) x m ≤ elem (range (s.erase i).card) z m :=
      ih (s.erase i) (erase_ssubset hi) z (fun j hj => hx j (mem_of_mem_erase hj)) hz hsub
    have hins : elem s x = extend (x i) (elem (s.erase i) x) := by
      simpa only [insert_erase hi] using elem_insert (notMem_erase i s) x
    change elem s x k ≤ elem (range s.card) y k
    rw [hins, ← card_erase_add_one hi]
    exact (extend_le ha.le le_rfl (elem_nonneg _ hz) hrec k).trans (hsum _ k)
