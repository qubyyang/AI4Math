import Mathlib

open Finset

theorem Conjectures.Goldbach.Cond2CollisionSecond : (∀ (I : Type) (s : Finset I) (x : I → ℝ), (∀ i ∈ s, 0 ≤ x i) →
  ∀ k : ℕ, let m := ∑ i ∈ s, x i
  let q := ∑ i ∈ s, (x i)^2
  let t := ∑ i ∈ s, (x i)^3
  let e := ∑ u ∈ s.powersetCard k, ∏ i ∈ u, x i
  let d := (k.factorial : ℝ)*e - m^k + (k.choose 2 : ℝ)*q*m^(k-2)
  0 ≤ d ∧ d ≤ 3*(k.choose 3 : ℝ)*t*m^(k-3) + 3*(k.choose 4 : ℝ)*q^2*m^(k-4)) := by
  classical
  intro I s x hx k
  let m := ∑ i ∈ s, x i
  let q := ∑ i ∈ s, (x i)^2
  let t := ∑ i ∈ s, (x i)^3
  have hm : 0 ≤ m := sum_nonneg hx
  let w := fun u : Finset I => ∏ i ∈ u, x i
  let A := fun (r : Finset I) (n : ℕ) =>
    (n.factorial : ℝ) * ∑ u ∈ r.powersetCard n, w u
  let B := fun (i : I) (n : ℕ) => A (s.erase i) n
  have hB (i : I) (n : ℕ) : 0 ≤ B i n := by
    apply mul_nonneg (Nat.cast_nonneg _)
    refine sum_nonneg fun u hu => prod_nonneg fun j hj => hx j ?_
    exact erase_subset i s ((mem_powersetCard.mp hu).1 hj)
  -- Mark one member of a subset, then remove it.
  have mark (i : I) (hi : i ∈ s) (n : ℕ) :
      x i * (∑ u ∈ (s.erase i).powersetCard n, w u) =
        ∑ u ∈ s.powersetCard (n+1) with i ∈ u, w u := by
    rw [mul_sum]
    refine sum_bij' (fun u _ => insert i u) (fun v _ => v.erase i) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
      obtain ⟨hs', hn⟩ := subset_erase.mp hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hi, hs'⟩, by rw [card_insert_of_notMem hn, hc]⟩,
        mem_insert_self _ _⟩
    · intro v hv
      obtain ⟨hv', hi'⟩ := mem_filter.mp hv
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hv'
      exact mem_powersetCard.mpr ⟨erase_subset_erase i hs, by
        rw [card_erase_of_mem hi', hc, Nat.add_sub_cancel]⟩
    · intro u hu
      exact erase_insert (subset_erase.mp (mem_powersetCard.mp hu).1).2
    · intro v hv
      exact insert_erase (mem_filter.mp hv).2
    · intro u hu
      exact (prod_insert (subset_erase.mp (mem_powersetCard.mp hu).1).2).symm
  have splitA (i : I) (hi : i ∈ s) (n : ℕ) :
      A s (n+1) = B i (n+1) + ((n : ℝ) + 1) * x i * B i n := by
    have hf : (s.powersetCard (n+1)).filter (fun u => i ∉ u) =
        (s.erase i).powersetCard (n+1) := by
      ext u
      simp only [mem_filter, mem_powersetCard, subset_erase]
      tauto
    have hs := sum_filter_add_sum_filter_not (s.powersetCard (n+1)) (fun u => i ∈ u) w
    rw [hf, ← mark i hi n] at hs
    dsimp only [B, A]
    rw [← hs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have nextA (n : ℕ) : A s (n+1) = ∑ i ∈ s, x i * B i n := by
    have count : (∑ i ∈ s, x i * ∑ u ∈ (s.erase i).powersetCard n, w u) =
        ((n : ℝ) + 1) * ∑ u ∈ s.powersetCard (n+1), w u := by
      calc
        _ = ∑ i ∈ s, ∑ u ∈ s.powersetCard (n+1), if i ∈ u then w u else 0 := by
          refine sum_congr rfl fun i hi => ?_
          rw [mark i hi n, sum_filter]
        _ = _ := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun u hu => ?_
          obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
          rw [← sum_filter, filter_mem_eq_of_subset hs, sum_const, hc, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
    calc
      _ = (n.factorial : ℝ) *
          (∑ i ∈ s, x i * ∑ u ∈ (s.erase i).powersetCard n, w u) := by
        rw [count]
        dsimp only [A]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        dsimp only [B, A]
        ring
  let P := fun (n j : ℕ) => (n.choose j : ℝ) * m^(n-j)
  have pascal (n j : ℕ) : P (n+1) (j+1) = m * P n (j+1) + P n j := by
    dsimp only [P]
    rw [Nat.choose_succ_succ', Nat.cast_add, show n+1-(j+1) = n-j by omega]
    by_cases hj : j+1 ≤ n
    · have hp : m^(n-j) = m^(n-(j+1)) * m := by
        rw [← pow_succ, show n-(j+1)+1 = n-j by omega]
      rw [hp]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show n < j+1 by omega)]
  have scale (n j : ℕ) :
      ((n : ℝ) + 1) * P n j = ((j : ℝ) + 1) * P (n+1) (j+1) := by
    have hc : ((n : ℝ) + 1) * (n.choose j : ℝ) =
        ((n+1).choose (j+1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    dsimp only [P]
    rw [show n+1-(j+1) = n-j by omega, ← mul_assoc, hc]
    ring
  let D := fun n : ℕ => A s n - m^n + P n 2 * q
  let E := fun (i : I) (n : ℕ) => P n 1 * x i - (A s n - B i n)
  have stepD (n : ℕ) : D (n+1) = m * D n + ∑ i ∈ s, x i * E i n := by
    have hs : (∑ i ∈ s, x i * E i n) =
        P n 1 * q - (m * A s n - A s (n+1)) := by
      calc
        _ = ∑ i ∈ s, (P n 1 * (x i)^2 - (x i * A s n - x i * B i n)) := by
          refine sum_congr rfl fun i _ => ?_
          dsimp only [E]
          ring
        _ = _ := by
          rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, ← nextA]
    dsimp only [D]
    rw [hs, pascal n 1, pow_succ]
    ring
  have aux : ∀ n : ℕ,
      (0 ≤ D n ∧ D n ≤ 3 * P n 3 * t + 3 * P n 4 * q^2) ∧
      ∀ i ∈ s, B i n ≤ m^n ∧ 0 ≤ E i n ∧
        E i n ≤ 3 * P n 2 * (x i)^2 + 3 * P n 3 * q * x i := by
    intro n
    induction n with
    | zero =>
      simp [D, E, B, A, P, w, powersetCard_zero, Nat.choose]
    | succ n ih =>
      obtain ⟨⟨hd, hu⟩, he⟩ := ih
      constructor
      · rw [stepD]
        constructor
        · exact add_nonneg (mul_nonneg hm hd)
            (sum_nonneg fun i hi => mul_nonneg (hx i hi) (he i hi).2.1)
        · have hs : (∑ i ∈ s, x i * E i n) ≤ 3 * P n 2 * t + 3 * P n 3 * q^2 := by
            calc
              _ ≤ ∑ i ∈ s, (3 * P n 2 * (x i)^3 + 3 * P n 3 * q * (x i)^2) := by
                refine sum_le_sum fun i hi => ?_
                exact (mul_le_mul_of_nonneg_left (he i hi).2.2 (hx i hi)).trans_eq (by ring)
              _ = _ := by
                rw [sum_add_distrib, ← mul_sum, ← mul_sum]
                change 3 * P n 2 * t + 3 * P n 3 * q * q = _
                ring
          refine (add_le_add (mul_le_mul_of_nonneg_left hu hm) hs).trans_eq ?_
          rw [pascal n 2, pascal n 3]
          ring
      · intro i hi
        have xi := hx i hi
        have hn : 0 ≤ (n : ℝ) + 1 := by positivity
        have h1 : P (n+1) 1 = ((n : ℝ) + 1) * m^n := by
          simp [P, Nat.choose_one_right]
        have ee : E i (n+1) = ((n : ℝ) + 1) * x i * (m^n - B i n) := by
          dsimp only [E]
          rw [splitA i hi n, h1]
          ring
        rw [ee]
        refine ⟨?_, mul_nonneg (mul_nonneg hn xi) (sub_nonneg.mpr (he i hi).1), ?_⟩
        · calc
            B i (n+1) ≤ A s (n+1) := by
              rw [splitA i hi n]
              exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hn xi) (hB i n))
            _ ≤ m^(n+1) := by
              rw [nextA, pow_succ', show m * m^n = ∑ j ∈ s, x j * m^n from
                sum_mul s x (m^n)]
              exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (he j hj).1 (hx j hj)
        · have loss : m^n - B i n ≤ P n 1 * x i + P n 2 * q := by
            have hei := (he i hi).2.1
            dsimp only [D] at hd
            dsimp only [E] at hei
            linarith only [hd, hei]
          have hp : 0 ≤ P (n+1) 2 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hm _)
          calc
            _ ≤ ((n : ℝ) + 1) * x i * (P n 1 * x i + P n 2 * q) :=
              mul_le_mul_of_nonneg_left loss (mul_nonneg hn xi)
            _ = (((n : ℝ) + 1) * P n 1) * (x i)^2 +
                (((n : ℝ) + 1) * P n 2) * q * x i := by ring
            _ ≤ _ := by
              rw [scale n 1, scale n 2]
              norm_num only [Nat.cast_one, Nat.cast_ofNat]
              linarith only [mul_nonneg hp (sq_nonneg (x i))]
  have h := (aux k).1
  dsimp only [D, P] at h
  change 0 ≤ A s k - m^k + (k.choose 2 : ℝ)*q*m^(k-2) ∧
    A s k - m^k + (k.choose 2 : ℝ)*q*m^(k-2) ≤
      3*(k.choose 3 : ℝ)*t*m^(k-3) + 3*(k.choose 4 : ℝ)*q^2*m^(k-4)
  constructor <;> linarith only [h.1, h.2]
