import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

theorem Conjectures.Erdos.Hgt2CrossEnergy : (∀ (V E : Type) [DecidableEq V] (W : Finset V) (J : Finset E)
  (H : E → Finset V) (w : E → ℝ), (∀ i ∈ J, (H i).Nonempty ∧ H i ⊆ W) →
  let mono := fun T : Finset V => 2 * (2:ℝ)^(W.card-T.card)
  let together := fun A B : Finset V =>
    (if Disjoint A B then (2:ℝ) else 1) * mono (A ∪ B)
  (∑ X ∈ W.powerset, (∑ i ∈ J, w i *
    (if (∃ v ∈ H i, v ∈ X) ∧ (∃ v ∈ H i, v ∉ X) then (1:ℝ) else 0))^2) =
    ∑ i ∈ J, ∑ j ∈ J, w i * w j *
      (2^W.card - mono (H i) - mono (H j) + together (H i) (H j))) := by
  intro V E inst W J H w hH mono together
  classical
  let pin := fun A B X : Finset V =>
    if A ⊆ X ∧ Disjoint B X then (1 : ℝ) else 0
  have count (A B : Finset V) (ha : A ⊆ W) (hb : B ⊆ W) :
      (∑ X ∈ W.powerset, pin A B X) =
        if Disjoint A B then (2 : ℝ) ^ (W.card - (A ∪ B).card) else 0 := by
    by_cases hd : Disjoint A B
    · rw [ite_eq_left hd]
      have hc : (W.powerset.filter (fun X => A ⊆ X ∧ Disjoint B X)).card =
          (W \ (A ∪ B)).powerset.card := by
        refine Finset.card_bij' (fun X _ => X \ A) (fun Y _ => A ∪ Y) ?_ ?_ ?_ ?_
        · intro X hx
          obtain ⟨hxw, _, hbx⟩ := Finset.mem_filter.mp hx
          apply Finset.mem_powerset.mpr
          intro v hv
          obtain ⟨hvx, hva⟩ := Finset.mem_sdiff.mp hv
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hxw hvx, ?_⟩
          intro hvu
          exact (Finset.mem_union.mp hvu).elim hva
            (fun hvb => Finset.disjoint_left.mp hbx hvb hvx)
        · intro Y hy
          have hyw := Finset.mem_powerset.mp hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset ha ?_),
            fun _ hv => Finset.mem_union_left Y hv, Finset.disjoint_union_right.mpr ⟨hd.symm, ?_⟩⟩
          · intro v hv
            exact (Finset.mem_sdiff.mp (hyw hv)).1
          · apply Finset.disjoint_left.mpr
            intro v hvb hvy
            exact (Finset.mem_sdiff.mp (hyw hvy)).2 (Finset.mem_union_right A hvb)
        · intro X hx
          exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hx).2.1
        · intro Y hy
          apply Finset.union_sdiff_cancel_left
          apply Finset.disjoint_left.mpr
          intro v hva hvy
          exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hy hvy)).2
            (Finset.mem_union_left B hva)
      unfold pin
      rw [Finset.sum_boole, hc, Finset.card_powerset,
        Finset.card_sdiff_of_subset (Finset.union_subset ha hb)]
      simp
    · rw [ite_eq_right hd]
      apply Finset.sum_eq_zero
      intro X _
      apply ite_eq_right
      rintro ⟨hax, hbx⟩
      exact hd (Finset.disjoint_left.mpr fun _ hva hvb =>
        Finset.disjoint_left.mp hbx hvb (hax hva))
  let M := fun A X : Finset V => pin A ∅ X + pin ∅ A X
  have single (A : Finset V) (ha : A ⊆ W) :
      (∑ X ∈ W.powerset, M A X) = mono A := by
    unfold M
    rw [Finset.sum_add_distrib, count A ∅ ha (Finset.empty_subset W),
      count ∅ A (Finset.empty_subset W) ha]
    simp [mono, two_mul]
  have combine (A B C D X : Finset V) :
      pin A B X * pin C D X = pin (A ∪ C) (B ∪ D) X := by
    by_cases h : A ⊆ X <;> by_cases k : Disjoint B X <;>
      simp [pin, Finset.union_subset_iff, h, k]
  have joint (A B : Finset V) (ha : A ⊆ W) (hb : B ⊆ W) :
      (∑ X ∈ W.powerset, M A X * M B X) = together A B := by
    have expand (X : Finset V) :
        M A X * M B X = M (A ∪ B) X + pin A B X + pin B A X := by
      simp only [M, add_mul, mul_add, combine, Finset.union_empty, Finset.empty_union]
      ring
    simp only [expand, Finset.sum_add_distrib, single (A ∪ B) (Finset.union_subset ha hb),
      count A B ha hb, count B A hb ha]
    by_cases hd : Disjoint A B
    · simp only [together, mono, ite_eq_left hd, ite_eq_left hd.symm, Finset.union_comm B A]
      ring
    · have hd' : ¬Disjoint B A := fun h => hd h.symm
      simp [together, hd, hd']
  let cut := fun A X : Finset V =>
    if (∃ v ∈ A, v ∈ X) ∧ (∃ v ∈ A, v ∉ X) then (1 : ℝ) else 0
  have complement (A X : Finset V) (hne : A.Nonempty) :
      cut A X = 1 - M A X := by
    obtain ⟨v, hv⟩ := hne
    by_cases ha : A ⊆ X
    · have hd : ¬Disjoint A X := fun h => Finset.disjoint_left.mp h hv (ha hv)
      simp [cut, M, pin, ← Finset.not_subset, ha, hd]
    · by_cases hd : Disjoint A X <;>
        simp [cut, M, pin, ← Finset.not_subset, ← Finset.not_disjoint_iff, ha, hd]
  change (∑ X ∈ W.powerset, (∑ i ∈ J, w i * cut (H i) X)^2) = _
  simp only [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  obtain ⟨hi₁, hi₂⟩ := hH i hi
  obtain ⟨hj₁, hj₂⟩ := hH j hj
  have term (X : Finset V) :
      w i * cut (H i) X * (w j * cut (H j) X) =
        w i * w j * (1 - M (H i) X - M (H j) X + M (H i) X * M (H j) X) := by
    rw [complement (H i) X hi₁, complement (H j) X hj₁]
    ring
  simp only [term]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, single (H i) hi₂, single (H j) hj₂,
    joint (H i) (H j) hi₂ hj₂]
  simp [Finset.card_powerset]
