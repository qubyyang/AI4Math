import Mathlib

open Finset

theorem Conjectures.Erdos.Hgt2SharedCoordinates : (∀ (V : Type) [DecidableEq V] (U W : Finset V) (p : ℝ) (l m : ℕ),
  let bin := fun n k : ℕ => (n.choose k : ℝ) * p^k * (1-p)^(n-k)
  (∑ X ∈ (U ∪ W).powerset, ((∏ _v ∈ X, p) * ∏ _v ∈ (U ∪ W) \ X, (1-p)) *
    (if (X ∩ U).card = l ∧ (X ∩ W).card = m then 1 else 0)) =
    ∑ j ∈ Finset.range ((U ∩ W).card + 1),
      if j ≤ l ∧ j ≤ m then bin (U ∩ W).card j *
        bin (U \ W).card (l-j) * bin (W \ U).card (m-j) else 0) := by
  intro V inst U W p l m bin
  let wt := fun S X : Finset V => (∏ _v ∈ X, p) * ∏ _v ∈ S \ X, (1-p)
  have block (S : Finset V) (k : ℕ) :
      (∑ X ∈ S.powersetCard k, wt S X) = bin S.card k := by
    calc
      _ = ∑ _X ∈ S.powersetCard k, p^k * (1-p)^(S.card-k) := by
        refine sum_congr rfl ?_
        intro X hX
        obtain ⟨hs, hk⟩ := mem_powersetCard.mp hX
        simp only [wt, prod_const, card_sdiff_of_subset hs, hk]
      _ = _ := by simp only [sum_const, card_powersetCard, nsmul_eq_mul, bin, mul_assoc]
  have countWeight (S : Finset V) (k : ℕ) :
      (∑ X ∈ S.powerset, if X.card = k then wt S X else 0) = bin S.card k := by
    rw [← sum_filter, ← powersetCard_eq_filter, block]
  have expand (S T : Finset V) (hd : Disjoint S T) (f : Finset V → ℝ) :
      (∑ X ∈ (S ∪ T).powerset, wt (S ∪ T) X * f X) =
        ∑ X ∈ S.powerset, wt S X * ∑ Y ∈ T.powerset, wt T Y * f (X ∪ Y) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine sum_bij' (fun q _ => q.1 ∪ q.2) (fun Z _ => (Z ∩ S, Z ∩ T)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hx, hy⟩ := mem_product.mp hq
      exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hx) (mem_powerset.mp hy))
    · intro Z _
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩
    · rintro ⟨X, Y⟩ h
      simp only [mem_product, mem_powerset, subset_iff] at h
      have hd' := disjoint_left.mp hd
      apply Prod.ext <;> ext v <;> simp only [mem_inter, mem_union] <;> grind
    · intro Z hZ
      have hz := mem_powerset.mp hZ
      ext v
      have hv : v ∈ Z → v ∈ S ∨ v ∈ T := fun h => mem_union.mp (hz h)
      simp only [mem_union, mem_inter]
      tauto
    · rintro ⟨X, Y⟩ h
      simp only [mem_product, mem_powerset] at h
      have hxy : Disjoint X Y := hd.mono h.1 h.2
      have hx := card_le_card h.1
      have hy := card_le_card h.2
      have hsub := union_subset_union h.1 h.2
      have hdiff : S.card + T.card - (X.card + Y.card) =
          (S.card - X.card) + (T.card - Y.card) := by omega
      change wt S X * (wt T Y * f (X ∪ Y)) = wt (S ∪ T) (X ∪ Y) * f (X ∪ Y)
      simp only [wt, prod_const, card_sdiff_of_subset h.1, card_sdiff_of_subset h.2,
        card_sdiff_of_subset hsub, card_union_of_disjoint hd, card_union_of_disjoint hxy,
        hdiff, pow_add]
      ring
  let A := U ∩ W
  let B := U \ W
  let C := W \ U
  have cover : U ∪ W = A ∪ (B ∪ C) := by
    ext v
    simp only [A, B, C, mem_union, mem_inter, mem_sdiff]
    tauto
  have ha : Disjoint A (B ∪ C) := by
    simp only [A, B, C, disjoint_left, mem_inter, mem_union, mem_sdiff]
    grind
  have hbc : Disjoint B C := by
    simp only [B, C, disjoint_left, mem_sdiff]
    grind
  let test := fun X : Finset V =>
    if (X ∩ U).card = l ∧ (X ∩ W).card = m then (1 : ℝ) else 0
  change (∑ X ∈ (U ∪ W).powerset, wt (U ∪ W) X * test X) =
    ∑ j ∈ range (A.card + 1), if j ≤ l ∧ j ≤ m then
      bin A.card j * bin B.card (l-j) * bin C.card (m-j) else 0
  rw [cover, expand A (B ∪ C) ha, Finset.sum_powerset]
  refine sum_congr rfl ?_
  intro j _
  calc
    _ = ∑ X ∈ A.powersetCard j, wt A X *
        (if j ≤ l ∧ j ≤ m then bin B.card (l-j) * bin C.card (m-j) else 0) := by
      refine sum_congr rfl ?_
      intro X hX
      obtain ⟨hx, hj⟩ := mem_powersetCard.mp hX
      rw [expand B C hbc]
      apply congrArg (fun t : ℝ => wt A X * t)
      calc
        _ = ∑ Y ∈ B.powerset, wt B Y * ∑ Z ∈ C.powerset, wt C Z *
            (if j + Y.card = l ∧ j + Z.card = m then 1 else 0) := by
          refine sum_congr rfl ?_
          intro Y hY
          apply congrArg (fun t : ℝ => wt B Y * t)
          refine sum_congr rfl ?_
          intro Z hZ
          have hy := mem_powerset.mp hY
          have hz := mem_powerset.mp hZ
          have hxy : Disjoint X Y := (disjoint_union_right.mp ha).1.mono hx hy
          have hxz : Disjoint X Z := (disjoint_union_right.mp ha).2.mono hx hz
          simp only [A, B, C, subset_iff, mem_inter, mem_sdiff] at hx hy hz
          have hu : (X ∪ (Y ∪ Z)) ∩ U = X ∪ Y := by
            ext v
            simp only [mem_inter, mem_union]
            grind
          have hw : (X ∪ (Y ∪ Z)) ∩ W = X ∪ Z := by
            ext v
            simp only [mem_inter, mem_union]
            grind
          simp only [test, hu, hw, card_union_of_disjoint hxy, card_union_of_disjoint hxz, hj]
        _ = _ := by
          by_cases h : j ≤ l ∧ j ≤ m
          · rw [ite_eq_left h, ← countWeight B (l-j), ← countWeight C (m-j), Finset.sum_mul]
            refine sum_congr rfl ?_
            intro Y _
            rw [Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl ?_
            intro Z _
            have hl : j + Y.card = l ↔ Y.card = l-j := by omega
            have hm : j + Z.card = m ↔ Z.card = m-j := by omega
            simp only [hl, hm]
            by_cases hy : Y.card = l-j <;> by_cases hz : Z.card = m-j <;>
              simp [hy, hz]
          · have hn (Y Z : Finset V) : ¬ (j + Y.card = l ∧ j + Z.card = m) := by omega
            simp [h, hn]
    _ = _ := by
      rw [← Finset.sum_mul, block]
      by_cases h : j ≤ l ∧ j ≤ m <;> simp [h, mul_assoc]
