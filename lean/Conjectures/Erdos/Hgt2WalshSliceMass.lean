import Mathlib

open Finset

private theorem walshLayerCard {V : Type} [DecidableEq V]
    (S D : Finset V) (hD : D ⊆ S) (j i : ℕ) (hi : i ≤ j) :
    ((S.powersetCard j).filter (fun B => (B ∩ D).card = i)).card =
      D.card.choose i * (S.card - D.card).choose (j - i) := by
  have recover (A C : Finset V) (ha : A ⊆ D) (hc : C ⊆ S \ D) :
      (A ∪ C) ∩ D = A ∧ (A ∪ C) \ D = C := by
    constructor <;> ext x
    · by_cases hx : x ∈ D
      · have hn : x ∉ C := fun h => (mem_sdiff.mp (hc h)).2 hx
        simp [hx, hn]
      · have hn : x ∉ A := fun h => hx (ha h)
        simp [hx, hn]
    · by_cases hx : x ∈ D
      · have hn : x ∉ C := fun h => (mem_sdiff.mp (hc h)).2 hx
        simp [hx, hn]
      · have hn : x ∉ A := fun h => hx (ha h)
        simp [hx, hn]
  rw [← card_sdiff_of_subset hD, ← card_powersetCard, ← card_powersetCard,
    ← card_product]
  refine card_bij' (fun B _ => (B ∩ D, B \ D)) (fun p _ => p.1 ∪ p.2)
    ?_ ?_ ?_ ?_
  · intro B hb
    obtain ⟨hb, he⟩ := mem_filter.mp hb
    obtain ⟨hs, hj⟩ := mem_powersetCard.mp hb
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, he⟩,
      mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left D hs, ?_⟩⟩
    change (B \ D).card = j - i
    have := card_sdiff_add_card_inter B D
    omega
  · rintro ⟨A, C⟩ hp
    obtain ⟨ha, hc⟩ := mem_product.mp hp
    obtain ⟨ha, hai⟩ := mem_powersetCard.mp ha
    obtain ⟨hc, hcj⟩ := mem_powersetCard.mp hc
    change A ∪ C ∈ _
    have hd : Disjoint A C := disjoint_left.mpr fun _ h k =>
      (mem_sdiff.mp (hc k)).2 (ha h)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (ha.trans hD) (hc.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint hd, hai, hcj, Nat.add_sub_of_le hi]
    · rw [(recover A C ha hc).1, hai]
  · intro B _
    exact (union_comm _ _).trans (sdiff_union_inter B D)
  · rintro ⟨A, C⟩ hp
    obtain ⟨ha, hc⟩ := mem_product.mp hp
    have h := recover A C (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hc).1
    exact Prod.ext h.1 h.2

private theorem walshLayerSum {V : Type} [DecidableEq V]
    (S D : Finset V) (hD : D ⊆ S) (j : ℕ) :
    (∑ B ∈ S.powersetCard j, (-1 : ℝ) ^ (B ∩ D).card) =
      ∑ i ∈ range (j + 1), (-1 : ℝ)^i * D.card.choose i *
        (S.card - D.card).choose (j - i) := by
  have hm : ∀ B ∈ S.powersetCard j, (B ∩ D).card ∈ range (j + 1) := by
    intro B hb
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans
      (mem_powersetCard.mp hb).2.le)
  rw [← sum_fiberwise_of_maps_to' (g := fun B => (B ∩ D).card) hm
    (fun i => (-1 : ℝ)^i)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_const, nsmul_eq_mul, walshLayerCard S D hD j i
    (Nat.le_of_lt_succ (mem_range.mp hi)), Nat.cast_mul]
  ac_rfl

private theorem walshSignProduct {V : Type} [DecidableEq V] (X Y B : Finset V) :
    (-1 : ℝ)^(X ∩ B).card * (-1 : ℝ)^(Y ∩ B).card =
      (-1 : ℝ)^(B ∩ ((X \ Y) ∪ (Y \ X))).card := by
  let A := X ∩ B
  let C := Y ∩ B
  have hd : B ∩ ((X \ Y) ∪ (Y \ X)) = (A ∪ C) \ (A ∩ C) := by
    ext x
    simp only [A, C, mem_inter, mem_union, mem_sdiff]
    tauto
  have hs : A ∩ C ⊆ A ∪ C := inter_subset_left.trans subset_union_left
  have he : A.card + C.card = ((A ∪ C) \ (A ∩ C)).card + 2 * (A ∩ C).card := by
    have := card_sdiff_add_card_eq_card hs
    have := card_union_add_card_inter A C
    omega
  rw [← pow_add, hd, he, pow_add, pow_mul]
  norm_num

theorem Conjectures.Erdos.Hgt2WalshSliceMass : (∀ (V : Type) [DecidableEq V] (W : Finset V) (f : Finset V → ℝ) (m j : ℕ),
  let kernel := fun d : ℕ => ∑ i ∈ Finset.range (j+1),
    (-1:ℝ)^i * d.choose i * (m-d).choose (j-i)
  (∑ S ∈ W.powersetCard m, ∑ B ∈ S.powersetCard j,
    (∑ X ∈ S.powerset, (-1:ℝ)^(X ∩ B).card*f X)^2) =
  ∑ X ∈ W.powerset, ∑ Y ∈ W.powerset,
    if (X ∪ Y).card ≤ m then
      f X*f Y*(W.card-(X ∪ Y).card).choose (m-(X ∪ Y).card) *
        kernel ((X \ Y) ∪ (Y \ X)).card
    else 0) := by
  intro V inst W f m j kernel
  let term := fun (B : Finset V) (p : Finset V × Finset V) =>
    ((-1 : ℝ)^(p.1 ∩ B).card * f p.1) * ((-1 : ℝ)^(p.2 ∩ B).card * f p.2)
  have swap : ∀ (S : Finset V) (p : Finset V × Finset V),
      S ∈ W.powersetCard m ∧ p ∈ S.powerset ×ˢ S.powerset ↔
      S ∈ (W.powersetCard m).filter (fun T => p.1 ∪ p.2 ⊆ T) ∧
        p ∈ W.powerset ×ˢ W.powerset := by
    intro S p
    simp only [mem_filter, mem_powersetCard, mem_product, mem_powerset, union_subset_iff]
    exact ⟨fun ⟨h, hx, hy⟩ => ⟨⟨h, hx, hy⟩, hx.trans h.1, hy.trans h.1⟩,
      fun ⟨⟨h, hp⟩, _⟩ => ⟨h, hp⟩⟩
  calc
    _ = ∑ S ∈ W.powersetCard m, ∑ p ∈ S.powerset ×ˢ S.powerset,
          ∑ B ∈ S.powersetCard j, term B p := by
      refine sum_congr rfl fun S _ => ?_
      rw [sum_comm (s := S.powerset ×ˢ S.powerset)]
      refine sum_congr rfl fun B _ => ?_
      rw [pow_two, sum_mul_sum, sum_product]
    _ = ∑ p ∈ W.powerset ×ˢ W.powerset,
          ∑ S ∈ (W.powersetCard m).filter (fun T => p.1 ∪ p.2 ⊆ T),
            ∑ B ∈ S.powersetCard j, term B p := sum_comm' swap
    _ = _ := by
      rw [← sum_product' W.powerset W.powerset]
      refine sum_congr rfl ?_
      rintro ⟨X, Y⟩ hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      have hw : X ∪ Y ⊆ W := union_subset (mem_powerset.mp hx) (mem_powerset.mp hy)
      dsimp only [term]
      by_cases h : (X ∪ Y).card ≤ m
      · rw [ite_eq_left h]
        let D := (X \ Y) ∪ (Y \ X)
        have hd : D ⊆ X ∪ Y := union_subset
          (sdiff_subset.trans subset_union_left) (sdiff_subset.trans subset_union_right)
        calc
          _ = ∑ _S ∈ (W.powersetCard m).filter (fun T => X ∪ Y ⊆ T),
                kernel D.card * (f X * f Y) := by
            refine sum_congr rfl fun S hs => ?_
            obtain ⟨hs, hu⟩ := mem_filter.mp hs
            have hk := walshLayerSum S D (hd.trans hu) j
            rw [(mem_powersetCard.mp hs).2] at hk
            have hk' : (∑ B ∈ S.powersetCard j, (-1 : ℝ)^(B ∩ D).card) =
                kernel D.card := hk
            rw [← hk', sum_mul]
            refine sum_congr rfl fun B _ => ?_
            rw [mul_mul_mul_comm, walshSignProduct]
          _ = _ := by
            rw [sum_const, nsmul_eq_mul, card_filter_powersetCard_subset _ _ _ hw h]
            ac_rfl
      · rw [ite_eq_right h]
        refine sum_eq_zero fun S hs => ?_
        obtain ⟨hs, hu⟩ := mem_filter.mp hs
        exact (h ((card_le_card hu).trans (mem_powersetCard.mp hs).2.le)).elim
