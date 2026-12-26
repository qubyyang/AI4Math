import Mathlib

private theorem arc_prime_three : Prime (3 : ℤ) :=
  Nat.prime_iff_prime_int.mp Nat.prime_three

private theorem arc_three_not_dvd_two_pow (k : ℕ) : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ k := by
  intro h
  exact (by decide : ¬ (3 : ℤ) ∣ 2) (arc_prime_three.dvd_of_dvd_pow h)

private theorem arc_pow_difference (a b : ℕ) :
    ∃ u : ℤ, (2 : ℤ) ^ b - 2 ^ a = (2 ^ Nat.dist a b - 1) * u ∧ ¬ (3 : ℤ) ∣ u := by
  rcases le_total a b with hab | hba
  · refine ⟨(2 : ℤ) ^ a, ?_, arc_three_not_dvd_two_pow a⟩
    rw [Nat.dist_eq_sub_of_le hab]
    conv_lhs => rw [← Nat.add_sub_of_le hab, pow_add]
    ring
  · refine ⟨-(2 : ℤ) ^ b, ?_, ?_⟩
    · rw [Nat.dist_eq_sub_of_le_right hba]
      calc
        (2 : ℤ) ^ b - 2 ^ a = 2 ^ b - 2 ^ (b + (a - b)) := by
          rw [Nat.add_sub_of_le hba]
        _ = _ := by rw [pow_add]; ring
    · simpa only [Int.dvd_neg] using arc_three_not_dvd_two_pow b

private theorem arc_even_order (s k : ℕ) :
    ((3 : ℤ) ^ (s + 1) ∣ (2 : ℤ) ^ (2 * k) - 1) ↔ (3 : ℕ) ^ s ∣ k := by
  have hbase : emultiplicity (3 : ℤ) ((4 : ℤ) - 1) = ((1 : ℕ) : ENat) :=
    emultiplicity_eq_coe.mpr (by norm_num)
  have hval : emultiplicity (3 : ℤ) ((4 : ℤ) ^ k - 1) =
      1 + emultiplicity (3 : ℕ) k := by
    simpa only [Nat.cast_ofNat, one_pow, hbase, Nat.cast_one] using
      (Int.emultiplicity_pow_sub_pow (x := 4) (y := 1) Nat.prime_three
        (by decide : Odd (3 : ℕ)) (by decide) (by decide) k)
  have hp : (2 : ℤ) ^ (2 * k) = (4 : ℤ) ^ k := by
    rw [pow_mul]
    norm_num
  rw [hp, pow_dvd_iff_le_emultiplicity, hval, pow_dvd_iff_le_emultiplicity]
  rw [Nat.cast_add, Nat.cast_one, add_comm (1 : ENat) (emultiplicity (3 : ℕ) k)]
  exact ENat.add_le_add_iff_right (by simp)

private theorem arc_order (s c : ℕ) :
    ((3 : ℤ) ^ (s + 1) ∣ (2 : ℤ) ^ c - 1) ↔ 2 * 3 ^ s ∣ c := by
  have heven (h : (3 : ℤ) ^ (s + 1) ∣ (2 : ℤ) ^ c - 1) : 2 ∣ c := by
    have h3 : (3 : ℤ) ∣ (2 : ℤ) ^ c - 1 :=
      dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) h
    by_contra hn
    have hc : c = 2 * (c / 2) + 1 := by omega
    have h4 : Int.ModEq 3 ((4 : ℤ) ^ (c / 2)) 1 := by
      simpa only [one_pow] using (by decide : Int.ModEq 3 4 1).pow (c / 2)
    have h2 : Int.ModEq 3 ((2 : ℤ) ^ c) 2 := by
      conv_lhs => rw [hc, pow_add, pow_mul, pow_one]
      simpa only [show (2 : ℤ) ^ (2 : ℕ) = 4 by norm_num, one_mul] using h4.mul_right 2
    have h1 : Int.ModEq 3 1 ((2 : ℤ) ^ c) := Int.modEq_of_dvd h3
    exact (by decide : ¬ Int.ModEq 3 1 2) (h1.trans h2)
  have hmul (k : ℕ) :
      ((3 : ℤ) ^ (s + 1) ∣ (2 : ℤ) ^ (2 * k) - 1) ↔ 2 * 3 ^ s ∣ 2 * k := by
    rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < (2 : ℕ))]
    exact arc_even_order s k
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := heven h
    exact (hmul k).mp h
  · intro h
    have hc : 2 ∣ c := dvd_trans (dvd_mul_right _ _) h
    obtain ⟨k, rfl⟩ := hc
    exact (hmul k).mpr h

theorem Conjectures.Collatz.ArcLinkedEdits : (by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (n s : ℕ) (x a b : ℕ → ℕ), seg n x a → s < n →
      (∀ i < n, 0 < b i) → (∀ i < n, s < i → a i = b i) →
      let c := Nat.dist (a s) (b s);
      0 < c → (∀ i < s, c ∣ Nat.dist (a i) (b i)) →
      ((∃ y : ℕ → ℕ, seg n y b ∧ y n = x n) ↔ (2 * 3 ^ s ∣ c)))) := by
  classical
  dsimp only
  intro n s x a b hx hs hb htail _ hearly
  let c := Nat.dist (a s) (b s)
  change (∀ i < s, c ∣ Nat.dist (a i) (b i)) at hearly
  rw [← arc_order s c]
  let d : ℤ := 2 ^ c - 1
  let e (i : ℕ) : ℤ := ((2 : ℤ) ^ b i - 2 ^ a i) * (x (i + 1) : ℤ)
  have hxEdge (i : ℕ) (hi : i < n) :
      (2 : ℤ) ^ a i * (x (i + 1) : ℤ) = 3 * (x i : ℤ) + 1 := by
    exact_mod_cast (hx.2 i hi).2
  have hdError (i : ℕ) (hi : i ≤ s) : d ∣ e i := by
    have hc : c ∣ Nat.dist (a i) (b i) := by
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact hearly i hlt
      · exact dvd_rfl
    obtain ⟨u, hu, _⟩ := arc_pow_difference (a i) (b i)
    dsimp only [e]
    rw [hu]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_sub_one_of_dvd (r := (2 : ℤ)) hc) u) _
  change (∃ y : ℕ → ℕ, _ ∧ y n = x n) ↔ (3 : ℤ) ^ (s + 1) ∣ d
  constructor
  · rintro ⟨y, hy, hyEnd⟩
    have htailEq : ∀ k i : ℕ, i + k = n → s < i → y i = x i := by
      intro k
      induction k with
      | zero =>
        intro i hi _
        have hin : i = n := by omega
        simpa only [hin] using hyEnd
      | succ k ih =>
        intro i hi hsi
        have hin : i < n := by omega
        have hnext := ih (i + 1) (by omega) (by omega)
        have hye := (hy.2 i hin).2
        rw [← htail i hin hsi, hnext, (hx.2 i hin).2] at hye
        omega
    let delta (i : ℕ) : ℤ := (y i : ℤ) - (x i : ℤ)
    have hrec (i : ℕ) (hi : i < n) :
        3 * delta i = (2 : ℤ) ^ b i * delta (i + 1) + e i := by
      have hye : (2 : ℤ) ^ b i * (y (i + 1) : ℤ) = 3 * (y i : ℤ) + 1 := by
        exact_mod_cast (hy.2 i hi).2
      dsimp only [delta, e]
      linear_combination hxEdge i hi - hye
    have hlast : ∃ u : ℤ, e s = d * u ∧ ¬ (3 : ℤ) ∣ u := by
      obtain ⟨v, hv, hv3⟩ := arc_pow_difference (a s) (b s)
      refine ⟨v * (x (s + 1) : ℤ), ?_, ?_⟩
      · dsimp only [e, d, c]
        rw [hv, mul_assoc]
      · intro h
        have h3 := (arc_prime_three.dvd_mul.mp h).resolve_left hv3
        have hprod := dvd_mul_of_dvd_right h3 ((2 : ℤ) ^ a s)
        rw [hxEdge s hs] at hprod
        obtain ⟨q, hq⟩ := hprod
        omega
    have hback : ∀ k i : ℕ, i + k = s →
        ∃ u : ℤ, (3 : ℤ) ^ (k + 1) * delta i = d * u ∧ ¬ (3 : ℤ) ∣ u := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have his : i = s := by omega
        subst i
        obtain ⟨u, hu, hu3⟩ := hlast
        have hnext : delta (s + 1) = 0 := by
          dsimp only [delta]
          rw [htailEq (n - (s + 1)) (s + 1) (by omega) (by omega), sub_self]
        refine ⟨u, ?_, hu3⟩
        simpa only [zero_add, pow_one, hnext, mul_zero, zero_add, hu] using hrec s hs
      | succ k ih =>
        intro i hi
        obtain ⟨u, hu, hu3⟩ := ih (i + 1) (by omega)
        obtain ⟨v, hv⟩ := hdError i (by omega)
        refine ⟨(2 : ℤ) ^ b i * u + (3 : ℤ) ^ (k + 1) * v, ?_, ?_⟩
        · calc
            (3 : ℤ) ^ (k.succ + 1) * delta i = (3 : ℤ) ^ (k + 1) * (3 * delta i) := by
              rw [pow_succ, mul_assoc]
            _ = d * ((2 : ℤ) ^ b i * u + (3 : ℤ) ^ (k + 1) * v) := by
              rw [hrec i (by omega), mul_add,
                mul_left_comm ((3 : ℤ) ^ (k + 1)) ((2 : ℤ) ^ b i), hu, hv]
              ring
        · intro h
          have hpow : (3 : ℤ) ∣ (3 : ℤ) ^ (k + 1) * v :=
            dvd_mul_of_dvd_left (by rw [pow_succ]; exact dvd_mul_left _ _) _
          have hprod : (3 : ℤ) ∣ (2 : ℤ) ^ b i * u := by
            simpa only [add_sub_cancel_right] using Int.dvd_sub h hpow
          exact hu3 ((arc_prime_three.dvd_mul.mp hprod).resolve_left
            (arc_three_not_dvd_two_pow (b i)))
    obtain ⟨u, hu, hu3⟩ := hback s 0 (by omega)
    exact arc_prime_three.pow_dvd_of_dvd_mul_right (s + 1) hu3
      ⟨delta 0, hu.symm⟩
  · intro hd
    have hreplay : ∀ k i : ℕ, i + k = s + 1 →
        ∃ y : ℕ → ℕ,
          (∀ j, i ≤ j → j ≤ n → y j % 2 = 1) ∧
          (∀ j, i ≤ j → j < n → (2 : ℕ) ^ b j * y (j + 1) = 3 * y j + 1) ∧
          y n = x n ∧ (3 : ℤ) ^ i ∣ (y i : ℤ) - (x i : ℤ) := by
      intro k
      induction k with
      | zero =>
        intro i hi
        refine ⟨x, fun j _ hj => hx.1 j hj, ?_, rfl, by simp⟩
        intro j hij hj
        rw [← htail j hj (by omega)]
        exact (hx.2 j hj).2
      | succ k ih =>
        intro i hi
        have his : i ≤ s := by omega
        have hin : i < n := by omega
        obtain ⟨y, hyOdd, hyEdge, hyEnd, hyDiff⟩ := ih (i + 1) (by omega)
        have he : (3 : ℤ) ^ (i + 1) ∣ e i :=
          (pow_dvd_pow (3 : ℤ) (by omega : i + 1 ≤ s + 1)).trans (hd.trans (hdError i his))
        have hEq :
            (2 : ℤ) ^ b i * (y (i + 1) : ℤ) - 1 - 3 * (x i : ℤ) =
              (2 : ℤ) ^ b i * ((y (i + 1) : ℤ) - (x (i + 1) : ℤ)) + e i := by
          dsimp only [e]
          linear_combination hxEdge i hin
        have hdiv : (3 : ℤ) ^ (i + 1) ∣
            (2 : ℤ) ^ b i * (y (i + 1) : ℤ) - 1 - 3 * (x i : ℤ) := by
          rw [hEq]
          exact Int.dvd_add (dvd_mul_of_dvd_right hyDiff _) he
        obtain ⟨q, hq⟩ := hdiv
        let zInt : ℤ := (x i : ℤ) + (3 : ℤ) ^ i * q
        have hzEdge : (2 : ℤ) ^ b i * (y (i + 1) : ℤ) = 3 * zInt + 1 := by
          dsimp only [zInt]
          rw [pow_succ] at hq
          linear_combination hq
        have hyPos : 0 < y (i + 1) := by
          have := hyOdd (i + 1) (by omega) (by omega)
          omega
        have hprod : 0 < (2 : ℤ) ^ b i * (y (i + 1) : ℤ) :=
          mul_pos (by positivity) (by exact_mod_cast hyPos)
        obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ zInt by omega)
        have hzEdgeNat : (2 : ℕ) ^ b i * y (i + 1) = 3 * z + 1 := by
          rw [hz] at hzEdge
          exact_mod_cast hzEdge
        have hbPred : b i = (b i - 1) + 1 := by have := hb i hin; omega
        have hEven : (2 : ℕ) ^ b i * y (i + 1) =
            2 * ((2 : ℕ) ^ (b i - 1) * y (i + 1)) := by
          calc
            _ = ((2 : ℕ) ^ (b i - 1) * 2) * y (i + 1) := by
              rw [← pow_succ, ← hbPred]
            _ = _ := by ac_rfl
        have hzOdd : z % 2 = 1 := by omega
        refine ⟨Function.update y i z, ?_, ?_, ?_, ?_⟩
        · intro j hij hjn
          by_cases hji : j = i
          · subst j
            simpa only [Function.update_self] using hzOdd
          · rw [Function.update_of_ne hji]
            exact hyOdd j (by omega) hjn
        · intro j hij hjn
          rw [Function.update_of_ne (show j + 1 ≠ i by omega)]
          by_cases hji : j = i
          · subst j
            simpa only [Function.update_self] using hzEdgeNat
          · rw [Function.update_of_ne hji]
            exact hyEdge j (by omega) hjn
        · rw [Function.update_of_ne (show n ≠ i by omega), hyEnd]
        · refine ⟨q, ?_⟩
          rw [Function.update_self, ← hz]
          dsimp only [zInt]
          ring
    obtain ⟨y, hyOdd, hyEdge, hyEnd, _⟩ := hreplay (s + 1) 0 (by omega)
    exact ⟨y, ⟨fun j hj => hyOdd j (Nat.zero_le j) hj,
      fun j hj => ⟨hb j hj, hyEdge j (Nat.zero_le j) hj⟩⟩, hyEnd⟩
