import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic

theorem Conjectures.Goldbach.Cond2MarkedTail : (∀ (a : ℕ → ℝ) (s u : Finset ℕ) (k r : ℕ), (∀ i ∈ s, 0 ≤ a i) →
  (∑ t ∈ s.powersetCard (k + r) with r ≤ (t \ u).card, ∏ i ∈ t, a i) ≤
    ((∑ i ∈ s \ u, a i) ^ r / (r.factorial : ℝ)) *
    ((∑ i ∈ s, a i) ^ k / (k.factorial : ℝ))) := by
  intro a s u k r ha
  let w (t : Finset ℕ) := ∏ i ∈ t, a i
  have hw (t : Finset ℕ) (ht : t ⊆ s) : 0 ≤ w t :=
    Finset.prod_nonneg fun i hi => ha i (ht hi)
  have mass (v : Finset ℕ) : 0 ≤ ∑ i ∈ s \ v, a i :=
    Finset.sum_nonneg fun i hi => ha i (Finset.mem_sdiff.mp hi).1
  have bound (v : Finset ℕ) (m n : ℕ) :
      (∑ t ∈ s.powersetCard (m + n) with n ≤ (t \ v).card, w t) ≤
        ((∑ i ∈ s \ v, a i) ^ n / (n.factorial : ℝ)) *
          (∑ t ∈ s.powersetCard m, w t) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let F := (s.powersetCard (m + (n + 1))).filter fun t => n + 1 ≤ (t \ v).card
      let G := (s.powersetCard (m + n)).filter fun t => n ≤ (t \ v).card
      let M := ∑ i ∈ s \ v, a i
      have sub (t : Finset ℕ) (ht : t ∈ F) : t ⊆ s :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
      have hp : 0 < (↑(n + 1) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have scale : (↑(n + 1) : ℝ) * (M ^ (n + 1) / ((n + 1).factorial : ℝ)) =
          M * (M ^ n / (n.factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ', ← mul_div_assoc,
          mul_div_mul_left _ _ hp.ne', mul_div_assoc]
      apply (mul_le_mul_iff_right₀ hp).mp
      calc
        (↑(n + 1) : ℝ) * (∑ t ∈ F, w t)
            ≤ ∑ t ∈ F, ∑ _i ∈ t \ v, w t := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun t ht => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.mem_filter.mp ht).2) (hw t (sub t ht))
        _ = ∑ i ∈ s \ v, ∑ t ∈ F with i ∈ t, w t := by
              refine Finset.sum_comm' (s := F) (t := fun t => t \ v)
                (s' := fun i => F.filter fun t => i ∈ t) (t' := s \ v)
                (f := fun t _ => w t) ?_
              intro t i
              simp only [Finset.mem_sdiff, Finset.mem_filter]
              exact ⟨fun ⟨ht, hi, hv⟩ => ⟨⟨ht, hi⟩, sub t ht hi, hv⟩,
                fun ⟨⟨ht, hi⟩, _, hv⟩ => ⟨ht, hi, hv⟩⟩
        _ ≤ M * (∑ t ∈ G, w t) := by
              dsimp only [M]
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun i hi => ?_
              let D := F.filter fun t => i ∈ t
              have inj : Set.InjOn (fun t : Finset ℕ => t.erase i) ↑D := by
                intro t ht b hb he
                exact (Finset.insert_erase (Finset.mem_filter.mp ht).2).symm.trans
                  ((congrArg (fun z : Finset ℕ => insert i z) he).trans
                    (Finset.insert_erase (Finset.mem_filter.mp hb).2))
              have incl : D.image (fun t => t.erase i) ⊆ G := by
                intro b hb
                obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
                obtain ⟨htF, hit⟩ := Finset.mem_filter.mp ht
                obtain ⟨hts, hcount⟩ := Finset.mem_filter.mp htF
                obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hts
                refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨(Finset.erase_subset i t).trans hs, ?_⟩, ?_⟩
                · rw [Finset.card_erase_of_mem hit, hc, ← Nat.add_assoc, Nat.add_sub_cancel]
                · have hiv := Finset.mem_sdiff.mpr ⟨hit, (Finset.mem_sdiff.mp hi).2⟩
                  rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hiv]
                  exact Nat.le_sub_one_of_lt hcount
              calc
                (∑ t ∈ D, w t) = ∑ b ∈ D.image (fun t => t.erase i), a i * w b := by
                  rw [Finset.sum_image inj]
                  exact Finset.sum_congr rfl fun t ht =>
                    (Finset.mul_prod_erase t a (Finset.mem_filter.mp ht).2).symm
                _ ≤ ∑ b ∈ G, a i * w b := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg incl fun b hb _ => ?_
                  exact mul_nonneg (ha i (Finset.mem_sdiff.mp hi).1)
                    (hw b (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).1)
                _ = a i * ∑ b ∈ G, w b := (Finset.mul_sum _ _ _).symm
        _ ≤ M * ((M ^ n / (n.factorial : ℝ)) * ∑ t ∈ s.powersetCard m, w t) :=
              mul_le_mul_of_nonneg_left ih (mass v)
        _ = (↑(n + 1) : ℝ) * ((M ^ (n + 1) / ((n + 1).factorial : ℝ)) *
              ∑ t ∈ s.powersetCard m, w t) := by
              symm
              rw [← mul_assoc, scale, mul_assoc]
  have base := bound ∅ 0 k
  simp only [Nat.zero_add, Finset.sdiff_empty] at base
  rw [Finset.filter_true_of_mem (fun t ht =>
    le_of_eq (Finset.mem_powersetCard.mp ht).2.symm)] at base
  refine (bound u k r).trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (pow_nonneg (mass u) r) (Nat.cast_nonneg _)))
  simpa [w] using base
