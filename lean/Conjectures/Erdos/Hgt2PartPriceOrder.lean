import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Erdos.Hgt2PartPriceOrder : (∀ (V I : Type) [DecidableEq V] [DecidableEq I] (W : Finset V) (c : V → I)
  (q : V → ℝ) (b : ℝ), (∀ i ∈ W, 0 ≤ q i) → 0 < b →
  let J := W.image c
  let Q := fun j => ∑ i ∈ W with c i = j, q i
  let cost := fun S : Finset V =>
    b * (∑ i ∈ W \ S, q i) +
      (∑ i ∈ S, q i * ∑ j ∈ S with c j ≠ c i, q j)/2
  ∃ A ⊆ J, (∀ i ∈ A, ∀ j ∈ J \ A, Q j ≤ Q i) ∧
    (∀ i ∈ A, ∑ j ∈ A.erase i, Q j ≤ b) ∧
    (A ≠ J → b ≤ ∑ i ∈ A, Q i) ∧
    ∀ S ⊆ W, cost (W.filter fun i => c i ∈ A) ≤ cost S) := by
  intro V I _ _ W c q b hq _hb J Q cost
  let F := fun t u : ℝ => b * ((∑ i ∈ W, q i) - t) + (t ^ 2 - u) / 2
  let price := fun A : Finset I => F (∑ i ∈ A, Q i) (∑ i ∈ A, Q i ^ 2)
  have hQ (k : I) : 0 ≤ Q k :=
    sum_nonneg fun i hi => hq i (mem_filter.mp hi).1
  have shift (z t u : ℝ) : F (z + t) (z ^ 2 + u) = F t u + z * (t - b) := by
    dsimp only [F]
    ring
  have step (A : Finset I) (i : I) (hi : i ∉ A) :
      price (insert i A) = price A + Q i * ((∑ k ∈ A, Q k) - b) := by
    dsimp only [price]
    rw [sum_insert hi, sum_insert hi, shift]
  -- Group the ordered cross-class pairs by the class of the first vertex.
  have grouped (S : Finset V) (hS : S ⊆ W) (K : Finset I) (x : I → ℝ)
      (hm : ∀ i ∈ S, c i ∈ K)
      (hx : ∀ k ∈ K, (∑ i ∈ S with c i = k, q i) = x k) :
      cost S = F (∑ k ∈ K, x k) (∑ k ∈ K, x k ^ 2) := by
    have ht : (∑ k ∈ K, x k) = ∑ i ∈ S, q i := by
      rw [← sum_fiberwise_of_maps_to hm q]
      exact sum_congr rfl fun k hk => (hx k hk).symm
    have hc : (∑ i ∈ S, q i * ∑ j ∈ S with c j ≠ c i, q j) =
        (∑ i ∈ S, q i) ^ 2 - ∑ k ∈ K, x k ^ 2 := by
      rw [← sum_fiberwise_of_maps_to hm (fun i => q i * ∑ j ∈ S with c j ≠ c i, q j)]
      calc
        _ = ∑ k ∈ K, (x k * (∑ i ∈ S, q i) - x k ^ 2) := by
          refine sum_congr rfl ?_
          intro k hk
          have hd : (∑ j ∈ S with c j ≠ k, q j) = (∑ j ∈ S, q j) - x k := by
            have h := sum_filter_add_sum_filter_not S (fun j => c j = k) q
            rw [hx k hk] at h
            exact eq_sub_of_add_eq (by rw [add_comm]; exact h)
          calc
            _ = ∑ i ∈ S with c i = k, q i * ((∑ j ∈ S, q j) - x k) := by
              refine sum_congr rfl ?_
              intro i hi
              rw [(mem_filter.mp hi).2, hd]
            _ = _ := by rw [← sum_mul, hx k hk]; ring
        _ = _ := by rw [sum_sub_distrib, ← sum_mul, ht, pow_two]
    dsimp only [cost, F]
    rw [sum_sdiff_eq_sub hS, hc, ht]
  have whole (A : Finset I) : cost (W.filter fun i => c i ∈ A) = price A := by
    refine grouped _ (filter_subset _ _) A Q (fun i hi => (mem_filter.mp hi).2) ?_
    intro k hk
    have he : (W.filter fun i => c i ∈ A).filter (fun i => c i = k) =
        W.filter (fun i => c i = k) := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hk⟩, h.2⟩⟩
    rw [he]
  -- Keep the contributions of already fixed classes in r and v.
  have endpoints (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hxQ : ∀ i, x i ≤ Q i)
      (K : Finset I) (r v : ℝ) :
      ∃ A ⊆ K, F ((∑ i ∈ A, Q i) + r) ((∑ i ∈ A, Q i ^ 2) + v) ≤
        F ((∑ i ∈ K, x i) + r) ((∑ i ∈ K, x i ^ 2) + v) := by
    induction K using Finset.induction_on generalizing r v with
    | empty => exact ⟨∅, Subset.rfl, by simp⟩
    | @insert i K hi ih =>
      rw [sum_insert hi, sum_insert hi, add_assoc (x i), add_assoc (x i ^ 2), shift]
      by_cases h : b ≤ (∑ k ∈ K, x k) + r
      · obtain ⟨A, hA, ha⟩ := ih r v
        exact ⟨A, hA.trans (subset_insert _ _),
          ha.trans (le_add_of_nonneg_right (mul_nonneg (hx i) (sub_nonneg.mpr h)))⟩
      · obtain ⟨A, hA, ha⟩ := ih (Q i + r) (Q i ^ 2 + v)
        have hiA : i ∉ A := fun hmem => hi (hA hmem)
        refine ⟨insert i A, insert_subset_iff.mpr
          ⟨mem_insert_self _ _, hA.trans (subset_insert _ _)⟩, ?_⟩
        rw [sum_insert hiA, sum_insert hiA]
        refine le_trans (b := F (Q i + ((∑ k ∈ K, x k) + r))
          (Q i ^ 2 + ((∑ k ∈ K, x k ^ 2) + v))) ?_ ?_
        · simpa only [add_assoc, add_comm, add_left_comm] using ha
        · rw [shift]
          exact add_le_add_right (mul_le_mul_of_nonpos_right (hxQ i)
            (sub_nonpos.mpr (le_of_not_ge h))) _
  obtain ⟨B, hB, hbest⟩ := exists_min_image J.powerset price
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  let M := J.powerset.filter fun A => price A = price B
  obtain ⟨A, hM, hcard⟩ := exists_min_image M Finset.card
    ⟨B, mem_filter.mpr ⟨hB, rfl⟩⟩
  have hA : A ⊆ J := mem_powerset.mp (mem_filter.mp hM).1
  have hAB : price A = price B := (mem_filter.mp hM).2
  have hmin (D : Finset I) (hD : D ⊆ J) : price A ≤ price D :=
    hAB.trans_le (hbest D (mem_powerset.mpr hD))
  have optimal (S : Finset V) (hS : S ⊆ W) : price A ≤ cost S := by
    let x := fun k => ∑ i ∈ S with c i = k, q i
    have hx (k : I) : 0 ≤ x k :=
      sum_nonneg fun i hi => hq i (hS (mem_filter.mp hi).1)
    have hxQ (k : I) : x k ≤ Q k :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter (fun i => c i = k) hS)
        (fun i hi _ => hq i (mem_filter.mp hi).1)
    obtain ⟨D, hD, hd⟩ := endpoints x hx hxQ J 0 0
    rw [grouped S hS J x (fun i hi => mem_image_of_mem c (hS hi)) (fun _ _ => rfl)]
    simp only [add_zero] at hd
    exact (hmin D hD).trans hd
  -- Minimal cardinality makes every deletion strictly more expensive.
  have drop (i : I) (hi : i ∈ A) : (∑ k ∈ A.erase i, Q k) < b := by
    have hs := (erase_subset i A).trans hA
    have hp : price A < price (A.erase i) := by
      refine lt_of_le_of_ne (hmin _ hs) ?_
      intro he
      exact (card_erase_lt_of_mem hi).not_ge (hcard _ (mem_filter.mpr
        ⟨mem_powerset.mpr hs, he.symm.trans hAB⟩))
    have he := step (A.erase i) i (notMem_erase i A)
    rw [insert_erase hi] at he
    by_contra hn
    have hz := mul_nonneg (hQ i) (sub_nonneg.mpr (le_of_not_gt hn))
    linarith only [hp, he, hz]
  rcases le_or_gt b (∑ i ∈ A, Q i) with hquota | hshort
  · refine ⟨A, hA, ?_, fun i hi => (drop i hi).le, fun _ => hquota, ?_⟩
    · intro i hi j hj
      obtain ⟨hjJ, hjA⟩ := mem_sdiff.mp hj
      have hj' : j ∉ A.erase i := fun h => hjA (erase_subset i A h)
      have hm := hmin (insert j (A.erase i))
        (insert_subset_iff.mpr ⟨hjJ, (erase_subset i A).trans hA⟩)
      have he := step (A.erase i) i (notMem_erase i A)
      rw [insert_erase hi] at he
      rw [step _ _ hj', he] at hm
      by_contra hn
      have hl := mul_lt_mul_of_neg_right (lt_of_not_ge hn) (sub_neg.mpr (drop i hi))
      exact (not_lt_of_ge hm) (add_lt_add_right hl _)
    · intro S hS
      rw [whole]
      exact optimal S hS
  · have hz (j : I) (hj : j ∈ J) (hja : j ∉ A) : Q j = 0 := by
      have hm := hmin (insert j A) (insert_subset_iff.mpr ⟨hj, hA⟩)
      rw [step A j hja] at hm
      refine le_antisymm ?_ (hQ j)
      by_contra hn
      have hl := mul_neg_of_pos_of_neg (lt_of_not_ge hn) (sub_neg.mpr hshort)
      linarith only [hm, hl]
    have ht : (∑ i ∈ A, Q i) = ∑ i ∈ J, Q i := sum_subset hA hz
    have hu : (∑ i ∈ A, Q i ^ 2) = ∑ i ∈ J, Q i ^ 2 :=
      sum_subset hA fun i hi hia => by rw [hz i hi hia]; ring
    refine ⟨J, Subset.rfl, ?_, ?_, fun hn => (hn rfl).elim, ?_⟩
    · intro i _ j hj
      exact ((mem_sdiff.mp hj).2 (mem_sdiff.mp hj).1).elim
    · intro i _
      have hl : (∑ j ∈ J.erase i, Q j) ≤ ∑ j ∈ J, Q j :=
        sum_le_sum_of_subset_of_nonneg (erase_subset i J) (fun j _ _ => hQ j)
      exact hl.trans (ht.symm.trans_le hshort.le)
    · intro S hS
      rw [whole]
      have he : price J = price A := by
        dsimp only [price]
        rw [ht, hu]
      exact he.trans_le (optimal S hS)
