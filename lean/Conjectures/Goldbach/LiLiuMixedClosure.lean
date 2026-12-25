import Mathlib

private def checkSmallPrime (n : ℕ) : Bool :=
  if n ≤ 38 then decide (Nat.Prime n)
  else decide (n ≤ 1456 ∧ Nat.gcd n (Nat.factorial 38) = 1)

private theorem checkSmallPrime_sound {n : ℕ} (h : checkSmallPrime n = true) :
    n.Prime := by
  unfold checkSmallPrime at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hn, hg⟩ := of_decide_eq_true h
    have hs : Nat.sqrt n < 39 := Nat.sqrt_lt.mpr (by omega)
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hds hdvd
    have hf : d ∣ Nat.factorial 38 := Nat.dvd_factorial (by omega) (by omega)
    exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < d) hdvd hf
      (Nat.coprime_iff_gcd_eq_one.mpr hg)

private def checkPairs (stop : ℕ) : List ℕ → ℕ → Bool
  | [], m => decide (m = stop)
  | p :: ps, m =>
      decide (p < 2 * m) && (checkSmallPrime p &&
        (checkSmallPrime (2 * m - p) && checkPairs stop ps (m + 1)))

private def pairsFrom (start : ℕ) : Prop :=
  ∀ m : ℕ, start ≤ m → m < 729 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m

private theorem extendPairs (start stop : ℕ) (ps : List ℕ)
    (h : checkPairs stop ps start = true) (tail : pairsFrom stop) :
    pairsFrom start := by
  induction ps generalizing start with
  | nil =>
    simp only [checkPairs, decide_eq_true_eq] at h
    subst start
    exact tail
  | cons p ps ih =>
    simp only [checkPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, h₁, h₂, rest⟩ := h
    intro m hm hlt
    by_cases he : m = start
    · subst m
      exact ⟨p, 2 * start - p, checkSmallPrime_sound h₁, checkSmallPrime_sound h₂,
        Nat.add_sub_of_le hp.le⟩
    · exact ih (start + 1) rest m (by omega) hlt

-- Each entry supplies the first summand for the next even target.
private theorem smallPairs : pairsFrom 2 := by
  refine extendPairs 2 34
    [2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3,
     5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5] (by decide +kernel) ?_
  refine extendPairs 34 66
    [7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19,
     3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3] (by decide +kernel) ?_
  refine extendPairs 66 98
    [5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5,
     7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3] (by decide +kernel) ?_
  refine extendPairs 98 130
    [3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3,
     5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7] (by decide +kernel) ?_
  refine extendPairs 130 162
    [3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7,
     11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5] (by decide +kernel) ?_
  refine extendPairs 162 194
    [7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5,
     3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3] (by decide +kernel) ?_
  refine extendPairs 194 226
    [5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17,
     11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7] (by decide +kernel) ?_
  refine extendPairs 226 258
    [3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3,
     5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5] (by decide +kernel) ?_
  refine extendPairs 258 290
    [7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5,
     7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7] (by decide +kernel) ?_
  refine extendPairs 290 322
    [3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3,
     5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11] (by decide +kernel) ?_
  refine extendPairs 322 354
    [3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13,
     3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5] (by decide +kernel) ?_
  refine extendPairs 354 386
    [7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5,
     7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13] (by decide +kernel) ?_
  refine extendPairs 386 418
    [3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5,
     7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5] (by decide +kernel) ?_
  refine extendPairs 418 450
    [7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3,
     5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11] (by decide +kernel) ?_
  refine extendPairs 450 482
    [13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11,
     3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43] (by decide +kernel) ?_
  refine extendPairs 482 514
    [11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3,
     5, 7, 3, 5, 7, 23, 11, 13, 3, 5, 3, 5, 7, 3, 3, 5] (by decide +kernel) ?_
  refine extendPairs 514 546
    [7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7,
     11, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3] (by decide +kernel) ?_
  refine extendPairs 546 578
    [5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5,
     7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 19, 41, 23, 3] (by decide +kernel) ?_
  refine extendPairs 578 610
    [3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5,
     7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 3, 5] (by decide +kernel) ?_
  refine extendPairs 610 642
    [3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13,
     3, 5, 7, 29, 11, 3, 5, 7, 19, 11, 13, 37, 17, 19, 3, 3] (by decide +kernel) ?_
  refine extendPairs 642 674
    [5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7,
     13, 11, 13, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19] (by decide +kernel) ?_
  refine extendPairs 674 706
    [29, 23, 31, 47, 29, 31, 41, 41, 3, 5, 7, 3, 5, 7, 3, 5,
     7, 61, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 7, 41, 11] (by decide +kernel) ?_
  refine extendPairs 706 729
    [3, 5, 7, 19, 11, 13, 43, 3, 5, 3, 3, 5, 3, 5, 7, 3,
     5, 7, 19, 3, 5, 3, 3] (by decide +kernel) ?_
  intro m hm hlt
  omega

theorem Conjectures.Goldbach.LiLiuMixedClosure : (by
  classical
  exact let D := fun (t m : ℕ) (i : Fin (t ^ 2)) =>
      let H := t ^ 4
      let p := fun j : ℕ => 2 * (i.val * H + j) + 1
      let a := fun j : ℕ => if (p j).Prime then (1 : ℝ) else 0
      let b := fun j : ℕ => if (2 * m - p j).Prime then (1 : ℝ) else 0
      let M := (∑ j ∈ Finset.range H, a j) * (∑ j ∈ Finset.range H, b j)
      let R := ∑ j ∈ Finset.range H, a j * b j
      if M = 0 then (1 : ℝ) else max 0 (1 - 4 * (H : ℝ) * R / M)
    let C := fun (t : ℕ) (i j : Fin (t ^ 2)) =>
      ∑ m ∈ Finset.Ico (t ^ 6) ((t + 1) ^ 6), (D t m i) ^ 2 * (D t m j) ^ 2
    (∀ t : ℕ, 3 ≤ t → ∃ σ : Equiv.Perm (Fin (t ^ 2)),
      (∑ i : Fin (t ^ 2), C t i (σ i)) < (t : ℝ) ^ 2) →
    ∀ N : ℕ, 4 ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) := by
  classical
  intro D C h N hN he
  obtain ⟨m, rfl⟩ := he
  rw [← two_mul] at hN ⊢
  by_cases small : m < 729
  · exact smallPairs m (by omega) small
  have hex : ∃ k : ℕ, m < (k + 1) ^ 6 :=
    ⟨m, (Nat.lt_succ_self m).trans_le (Nat.le_self_pow (by decide) (m + 1))⟩
  let t := Nat.find hex
  have hi : m < (t + 1) ^ 6 := Nat.find_spec hex
  have ht : 3 ≤ t := by
    by_contra hlt
    have hu : (t + 1) ^ 6 ≤ 3 ^ 6 := Nat.pow_le_pow_left (by omega) 6
    omega
  have hmin : ¬ m < (t - 1 + 1) ^ 6 :=
    Nat.find_min hex (show t - 1 < t by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hmin
  have lo : t ^ 6 ≤ m := le_of_not_gt hmin
  obtain ⟨σ, hσ⟩ := h t ht
  by_contra missing
  have hd (i : Fin (t ^ 2)) : D t m i = 1 := by
    let p := fun j : ℕ => 2 * (i.val * t ^ 4 + j) + 1
    have hr : (∑ j ∈ Finset.range (t ^ 4),
        (if (p j).Prime then (1 : ℝ) else 0) *
        (if (2 * m - p j).Prime then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hb : i.val * t ^ 4 + j < m := calc
        i.val * t ^ 4 + j < i.val * t ^ 4 + t ^ 4 := Nat.add_lt_add_left hj' _
        _ = (i.val + 1) * t ^ 4 := (Nat.succ_mul _ _).symm
        _ ≤ t ^ 2 * t ^ 4 := Nat.mul_le_mul_right _ i.isLt
        _ = t ^ 6 := (pow_add t 2 4).symm
        _ ≤ m := lo
      have hp : p j < 2 * m := by
        dsimp only [p]
        omega
      by_cases h₁ : (p j).Prime
      · have h₂ : ¬ (2 * m - p j).Prime := fun hq =>
          missing ⟨p j, 2 * m - p j, h₁, hq, Nat.add_sub_of_le hp.le⟩
        rw [if_neg h₂, mul_zero]
      · rw [if_neg h₁, zero_mul]
    dsimp only [p] at hr
    simp only [D, hr, mul_zero, zero_div, sub_zero, max_eq_right zero_le_one, ite_self]
  have hc (i : Fin (t ^ 2)) : 1 ≤ C t i (σ i) := by
    have hmem : m ∈ Finset.Ico (t ^ 6) ((t + 1) ^ 6) := Finset.mem_Ico.mpr ⟨lo, hi⟩
    calc
      (1 : ℝ) = (D t m i) ^ 2 * (D t m (σ i)) ^ 2 := by rw [hd, hd, one_pow, one_mul]
      _ ≤ C t i (σ i) :=
        Finset.single_le_sum (f := fun k => (D t k i) ^ 2 * (D t k (σ i)) ^ 2)
          (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hmem
  apply (not_le_of_gt hσ)
  calc
    (t : ℝ) ^ 2 = ∑ _i : Fin (t ^ 2), (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin (t ^ 2), C t i (σ i) := Finset.sum_le_sum fun i _ => hc i
