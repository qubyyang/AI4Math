import Mathlib

namespace CollatzDisplacementProof

variable (p : ℕ → Prop) [DecidablePred p]

private def positions (i k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun j => p (i + j))

private def weight (i k : ℕ) : ℕ := (positions p i k).card

private def numerator (i k : ℕ) : ℕ :=
  (positions p i k).sum (fun t => 2 ^ t * 3 ^ ((positions p i k).filter (fun j => t < j)).card)

private theorem positions_succ (i k : ℕ) :
    positions p i (k + 1) =
      if p (i + k) then insert k (positions p i k) else positions p i k := by
  simp only [positions, Finset.range_add_one, Finset.filter_insert]

private theorem weight_succ (i k : ℕ) :
    weight p i (k + 1) = weight p i k + (if p (i + k) then 1 else 0) := by
  have hk : k ∉ positions p i k := by simp [positions]
  by_cases hb : p (i + k)
  · simp only [weight, positions_succ, if_pos hb, Finset.card_insert_of_notMem hk]
  · simp only [weight, positions_succ, if_neg hb, Nat.add_zero]

private theorem numerator_succ (i k : ℕ) :
    numerator p i (k + 1) =
      3 ^ (if p (i + k) then 1 else 0 : ℕ) * numerator p i k +
        2 ^ k * (if p (i + k) then 1 else 0) := by
  have hk : k ∉ positions p i k := by simp [positions]
  by_cases hb : p (i + k)
  · have hlast : (insert k (positions p i k)).filter (fun j => k < j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Nat.lt_irrefl _
      · have hjk : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        omega
    have hlater (t : ℕ) (ht : t ∈ positions p i k) :
        ((insert k (positions p i k)).filter (fun j => t < j)).card =
          ((positions p i k).filter (fun j => t < j)).card + 1 := by
      have htk : t < k := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hnot : k ∉ (positions p i k).filter (fun j => t < j) :=
        fun h => hk (Finset.mem_filter.mp h).1
      rw [Finset.filter_insert, if_pos htk, Finset.card_insert_of_notMem hnot]
    simp only [numerator, positions_succ, if_pos hb, Finset.sum_insert hk, hlast,
      Finset.card_empty, pow_zero, mul_one, pow_one]
    rw [add_comm (2 ^ k), Finset.mul_sum]
    apply congrArg (fun z : ℕ => z + 2 ^ k)
    apply Finset.sum_congr rfl
    intro t ht
    rw [hlater t ht, pow_succ]
    ring
  · simp only [numerator, positions_succ, if_neg hb, pow_zero, one_mul, mul_zero, add_zero]

private theorem numerator_add (i a b : ℕ) :
    numerator p i (a + b) =
      3 ^ weight p (i + a) b * numerator p i a + 2 ^ a * numerator p (i + a) b := by
  induction b with
  | zero => simp [weight, numerator, positions]
  | succ b ih =>
      rw [Nat.add_succ, numerator_succ p i (a + b), numerator_succ p (i + a) b,
        weight_succ p (i + a) b, ih, Nat.add_assoc i a b, pow_add 3, pow_add 2]
      ring

private theorem abs_sub_cast (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).natAbs = (a - b) + (b - a) := by
  rcases le_total b a with h | h
  · rw [← Int.ofNat_sub h]
    simp only [Int.natAbs_natCast, Nat.sub_eq_zero_of_le h, add_zero]
  · rw [show (a : ℤ) - (b : ℤ) = -((b : ℤ) - (a : ℤ)) by ring,
      Int.natAbs_neg, ← Int.ofNat_sub h]
    simp only [Int.natAbs_natCast, Nat.sub_eq_zero_of_le h, zero_add]

private theorem gcd_affine (d a b q : ℕ) (x y : ℤ) (hc : d.Coprime a)
    (he : (a : ℤ) * x = y * (b : ℤ) + (d : ℤ) * (q : ℤ)) :
    d.gcd x.natAbs = d.gcd (y.natAbs * b) := by
  calc
    _ = Int.gcd (d : ℤ) ((a : ℤ) * x) := by
      simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]
      exact (hc.symm.gcd_mul_left_cancel_right x.natAbs).symm
    _ = Int.gcd (d : ℤ) (y * (b : ℤ)) := by
      rw [he, add_comm (y * (b : ℤ)), Int.gcd_mul_left_add_right]
    _ = _ := by simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]

private theorem gcd_factor (d b t : ℕ) (hd : 0 < d) :
    d.gcd (t * b) = d.gcd b * (d / d.gcd b).gcd t := by
  let g := d.gcd b
  have hD : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d b)
  have hB : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right d b)
  have hc : (b / g).Coprime (d / g) :=
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b hd)).symm
  change d.gcd (t * b) = g * (d / g).gcd t
  calc
    _ = (g * (d / g)).gcd (g * ((b / g) * t)) := by
      rw [← mul_assoc, hD, hB, mul_comm b t]
    _ = _ := by rw [Nat.gcd_mul_left, hc.gcd_mul_left_cancel_right t]

end CollatzDisplacementProof

open CollatzDisplacementProof in
theorem Conjectures.Collatz.IntegerDisplacement : (by
  classical
  exact (let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let g := Nat.gcd d (F n s 0); ∀ i h : ℕ, i < n → h ≤ n → let w := ((Finset.range h).filter (fun j => (i + j) % n ∈ s)).card; Nat.gcd d ((F n s (i + h) - F n s i) + (F n s i - F n s (i + h))) = g * Nat.gcd (d / g) ((2 ^ h - 3 ^ w) + (3 ^ w - 2 ^ h)))) := by
  classical
  dsimp only
  intro n s hn hs hcard hlt i h _ _
  let p : ℕ → Prop := fun x => x % n ∈ s
  letI : DecidablePred p := fun x => inferInstanceAs (Decidable (x % n ∈ s))
  let F := fun a : ℕ => numerator p a n
  let d : ℕ := 2 ^ n - 3 ^ s.card
  let g := d.gcd (F 0)
  let w := weight p i h
  change d.gcd ((F (i + h) - F i) + (F i - F (i + h))) =
    g * (d / g).gcd ((2 ^ h - 3 ^ w) + (3 ^ w - 2 ^ h))
  have hfull (a : ℕ) : weight p a n = s.card := by
    unfold weight
    refine Finset.card_bij (fun j _ => (a + j) % n) ?_ ?_ ?_
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j hj k hk he
      have hm : Nat.ModEq n j k := Nat.ModEq.add_left_cancel' a he
      change j % n = k % n at hm
      have hjlt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hklt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      simpa only [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hklt] using hm
    · intro b hb
      have hb' : b < n := Finset.mem_range.mp (hs hb)
      let j := (n - a % n + b) % n
      have hsum : a % n + (n - a % n + b) = n + b := by
        have := Nat.mod_lt a hn
        omega
      have hj : (a + j) % n = b := by
        dsimp only [j]
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod a n (n - a % n + b), hsum,
          Nat.add_mod_left, Nat.mod_eq_of_lt hb']
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩, hj⟩
      change (a + j) % n ∈ s
      rwa [hj]
  have hperiod (a k : ℕ) : positions p (a + n) k = positions p a k := by
    unfold positions
    apply Finset.filter_congr
    intro j _
    change ((a + n + j) % n ∈ s) ↔ ((a + j) % n ∈ s)
    rw [show a + n + j = (a + j) + n by omega, Nat.add_mod_right]
  have hsplit (a k : ℕ) :
      3 ^ weight p a k * F a + 2 ^ n * numerator p a k =
        3 ^ s.card * numerator p a k + 2 ^ k * F (a + k) := by
    have h₁ := numerator_add p a n k
    have h₂ := numerator_add p a k n
    have hw : weight p (a + n) k = weight p a k := congrArg Finset.card (hperiod a k)
    have hnum : numerator p (a + n) k = numerator p a k := by
      unfold numerator
      rw [hperiod a k]
    rw [Nat.add_comm n k, hw, hnum] at h₁
    rw [hfull (a + k)] at h₂
    exact h₁.symm.trans h₂
  have hdadd : d + 3 ^ s.card = 2 ^ n := Nat.sub_add_cancel hlt.le
  have hdpos : 0 < d := Nat.sub_pos_of_lt hlt
  have hc2 : d.Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hdiv
    have ht : 2 ∣ d + 3 ^ s.card := hdadd.symm ▸ dvd_pow_self 2 hn.ne'
    exact (by decide : ¬ 2 ∣ (3 : ℕ))
      (Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hdiv).mpr ht))
  have hc3 : d.Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hdiv
    have ht : 3 ∣ 2 ^ n := hdadd ▸ Nat.dvd_add hdiv (dvd_pow_self 3 hcard.ne')
    exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow ht)
  have hdaddZ : (d : ℤ) + (3 : ℤ) ^ s.card = (2 : ℤ) ^ n := by
    exact_mod_cast hdadd
  have haff (a k : ℕ) :
      (2 : ℤ) ^ k * (F (a + k) : ℤ) =
        (3 : ℤ) ^ weight p a k * (F a : ℤ) + (d : ℤ) * (numerator p a k : ℤ) := by
    have he : (3 : ℤ) ^ weight p a k * (F a : ℤ) +
          (2 : ℤ) ^ n * (numerator p a k : ℤ) =
        (3 : ℤ) ^ s.card * (numerator p a k : ℤ) +
          (2 : ℤ) ^ k * (F (a + k) : ℤ) := by
      exact_mod_cast hsplit a k
    rw [← hdaddZ, add_mul] at he
    linear_combination -he
  have hg (a : ℕ) : d.gcd (F a) = g := by
    have he : ((2 ^ a : ℕ) : ℤ) * (F a : ℤ) =
        ((3 ^ weight p 0 a : ℕ) : ℤ) * (F 0 : ℤ) +
          (d : ℤ) * (numerator p 0 a : ℤ) := by
      simpa only [Nat.zero_add, Nat.cast_pow, Nat.cast_ofNat] using haff 0 a
    have hh := gcd_affine d (2 ^ a) (F 0) (numerator p 0 a)
      (F a : ℤ) ((3 ^ weight p 0 a : ℕ) : ℤ) (hc2.pow_right a) he
    simpa only [Int.natAbs_natCast, (hc3.pow_right (weight p 0 a)).symm.gcd_mul_left_cancel_right
      (F 0), g] using hh
  have hdiff : ((2 ^ h : ℕ) : ℤ) * ((F (i + h) : ℤ) - (F i : ℤ)) =
      ((3 : ℤ) ^ w - (2 : ℤ) ^ h) * (F i : ℤ) + (d : ℤ) * (numerator p i h : ℤ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, w]
    linear_combination haff i h
  have hdist : ((3 : ℤ) ^ w - (2 : ℤ) ^ h).natAbs =
      ((2 : ℕ) ^ h - 3 ^ w) + (3 ^ w - 2 ^ h) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, add_comm] using abs_sub_cast (3 ^ w) (2 ^ h)
  have he := gcd_affine d (2 ^ h) (F i) (numerator p i h)
    ((F (i + h) : ℤ) - (F i : ℤ)) ((3 : ℤ) ^ w - (2 : ℤ) ^ h)
    (hc2.pow_right h) hdiff
  rw [abs_sub_cast (F (i + h)) (F i), hdist] at he
  rw [he, gcd_factor d (F i) _ hdpos, hg i]
