import Mathlib

theorem Conjectures.Collatz.ArcLiftBudget : (by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let drop := fun (d : ℕ) (x a : ℕ → ℕ) =>
      path d x a ∧ (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    ∀ (d : ℕ) (x a : ℕ → ℕ), drop d x a →
      let y := x d;
      let A := ∑ i ∈ Finset.range d, a i;
      ∃ v : ℕ, y ≤ v ∧ x 0 = 4 * v + 1 ∧
        4 * 3 ^ d * (3 * v + 1) ≤ 3 * y * 2 ^ A ∧
        3 * y ^ 2 * 2 ^ A ≤ 4 * 3 ^ d * v * (3 * y + d))) := by
  classical
  dsimp only
  intro d x a h
  rcases h with ⟨⟨hd, hinj, hodd, hedge⟩, hdrop, hlo, _, ha⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
  let y := x (k + 1)
  let v := x 0 / 4
  let A := ∑ i ∈ Finset.range (k + 1), a i
  have hxpos (i : ℕ) (hi : i ≤ k + 1) : 0 < x i := by
    have h := hodd i hi
    omega
  have hy : 0 < y := hxpos (k + 1) le_rfl
  have hfirst : x 0 = 4 * v + 1 := by
    have he := (hedge 0 (by omega)).2
    have hexp : a 0 = 3 + (a 0 - 3) := by omega
    have hp : (2 : ℕ) ^ a 0 = 8 * 2 ^ (a 0 - 3) := by
      calc
        _ = 2 ^ (3 + (a 0 - 3)) := congrArg (fun n : ℕ => (2 : ℕ) ^ n) hexp
        _ = _ := by rw [pow_add] <;> norm_num
    rw [hp, mul_assoc] at he
    change x 0 = 4 * (x 0 / 4) + 1
    omega
  have hyv : y ≤ v := by
    change 4 * y ≤ x 0 at hlo
    omega
  have hv : 0 < v := lt_of_lt_of_le hy hyv
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  let f (t : ℕ) : ℚ := 1 + 1 / (3 * (t : ℚ))
  let bound (b n : ℕ) : ℚ := 1 + (n : ℚ) / (3 * (b : ℚ))
  have hf (t : ℕ) : 1 ≤ f t := by
    have hnonneg : (0 : ℚ) ≤ 1 / (3 * (t : ℚ)) := by positivity
    dsimp only [f]
    linarith only [hnonneg]
  have hscale (t : ℕ) (ht : 0 < t) : (3 * (t : ℚ)) * f t = 3 * (t : ℚ) + 1 := by
    have htq : (0 : ℚ) < t := by exact_mod_cast ht
    dsimp only [f]
    field_simp [ne_of_gt htq] <;> ring
  have hmono (b c n : ℕ) (hb : 0 < b) (hbc : b ≤ c) : bound c n ≤ bound b n := by
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    have hbcq : (b : ℚ) ≤ c := by exact_mod_cast hbc
    have hdiv : (n : ℚ) / (3 * (c : ℚ)) ≤ (n : ℚ) / (3 * (b : ℚ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hbcq])
    dsimp only [bound]
    linarith only [hdiv]
  have hstep (b n : ℕ) (hb : 0 < b) : f b * bound (b + 1) n ≤ bound b (n + 1) := by
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    let z : ℚ := 3 * (b : ℚ)
    have hz : 0 < z := by dsimp only [z]; positivity
    have hz' : 0 < z + 3 := by linarith only [hz]
    have hfrac : (z + 1) / (z + 3) ≤ 1 := (div_le_iff₀ hz').2 (by linarith)
    have hterm : (n : ℚ) / z * ((z + 1) / (z + 3)) ≤ (n : ℚ) / z * 1 :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    simp only [f, bound, Nat.cast_add, Nat.cast_one]
    rw [show (3 : ℚ) * ((b : ℚ) + 1) = z + 3 by dsimp only [z]; ring]
    change (1 + 1 / z) * (1 + (n : ℚ) / (z + 3)) ≤ 1 + ((n : ℚ) + 1) / z
    calc
      _ = 1 + 1 / z + ((n : ℚ) / z) * ((z + 1) / (z + 3)) := by
        field_simp [ne_of_gt hz, ne_of_gt hz'] <;> ring
      _ ≤ 1 + 1 / z + ((n : ℚ) / z) * 1 := by linarith only [hterm]
      _ = _ := by ring
  have hset : ∀ (s : Finset ℕ) (b : ℕ), 0 < b → (∀ t ∈ s, b ≤ t) →
      (∏ t ∈ s, f t) ≤ bound b s.card := by
    intro s
    refine Finset.strongInductionOn s ?_
    intro s ih b hb hs
    by_cases hn : s.Nonempty
    · let m := s.min' hn
      have hm : m ∈ s := s.min'_mem hn
      have hbm : b ≤ m := hs m hm
      have hmp : 0 < m := lt_of_lt_of_le hb hbm
      have hrest (t : ℕ) (ht : t ∈ s.erase m) : m + 1 ≤ t := by
        obtain ⟨htm, hts⟩ := Finset.mem_erase.mp ht
        have hmt : m ≤ t := s.min'_le t hts
        omega
      have hcard : (s.erase m).card + 1 = s.card := by
        have he := Finset.card_erase_of_mem hm
        have hp := Finset.card_pos.mpr hn
        omega
      rw [← Finset.mul_prod_erase s f hm]
      calc
        _ ≤ f m * bound (m + 1) (s.erase m).card :=
          mul_le_mul_of_nonneg_left
            (ih (s.erase m) (Finset.erase_ssubset hm) (m + 1) (by omega) hrest)
            (by linarith only [hf m])
        _ ≤ bound m ((s.erase m).card + 1) := hstep m _ hmp
        _ ≤ _ := by rw [hcard]; exact hmono b m s.card hb hbm
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [he, bound]
  let P : ℚ := ∏ i ∈ Finset.range k, f (x (i + 1))
  have hPlo : 1 ≤ P :=
    Finset.one_le_prod₀ (fun i _ => hf (x (i + 1)))
  let s := (Finset.range k).image (fun i => x (i + 1))
  have hsInj : Set.InjOn (fun i : ℕ => x (i + 1)) (↑(Finset.range k) : Set ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.mp (show i ∈ Finset.range k from hi)
    have hj' := Finset.mem_range.mp (show j ∈ Finset.range k from hj)
    have hi'' : i + 1 ∈ Set.Iic (k + 1) := by
      change i + 1 ≤ k + 1
      omega
    have hj'' : j + 1 ∈ Set.Iic (k + 1) := by
      change j + 1 ≤ k + 1
      omega
    have he := hinj hi'' hj'' hij
    omega
  have hsLower (t : ℕ) (ht : t ∈ s) : y + 1 ≤ t := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp
      (show t ∈ (Finset.range k).image (fun i => x (i + 1)) from ht)
    have hi' := Finset.mem_range.mp hi
    have hh : y < x (i + 1) := hdrop (i + 1) (by omega)
    omega
  have hsCard : s.card = k := by
    simpa only [s, Finset.card_range] using Finset.card_image_of_injOn hsInj
  have hsProd : (∏ t ∈ s, f t) = P := Finset.prod_image hsInj
  have hPupper : P ≤ bound (y + 1) k := by
    have h := hset s (y + 1) (by omega) hsLower
    rwa [hsProd, hsCard] at h
  have hfv : f v ≤ f y := by
    simpa only [f, bound, Nat.cast_one] using hmono y v 1 hy hyv
  have hupper : f v * P ≤ bound y (k + 1) := calc
    _ ≤ f y * P := mul_le_mul_of_nonneg_right hfv (by linarith only [hPlo])
    _ ≤ f y * bound (y + 1) k :=
      mul_le_mul_of_nonneg_left hPupper (by linarith only [hf y])
    _ ≤ _ := hstep y k hy
  have hbudget : (3 * (y : ℚ)) * (f v * P) ≤ 3 * (y : ℚ) + ((k + 1 : ℕ) : ℚ) := by
    have hpos : (0 : ℚ) < 3 * (y : ℚ) := by positivity
    have h : f v * P ≤ (3 * (y : ℚ) + ((k + 1 : ℕ) : ℚ)) / (3 * (y : ℚ)) := by
      rw [add_div, div_self (ne_of_gt hpos)]
      exact hupper
    rw [mul_comm (3 * (y : ℚ))]
    exact (le_div_iff₀ hpos).mp h
  have hpath (n : ℕ) (hn : n ≤ k + 1) :
      (2 : ℚ) ^ (∑ i ∈ Finset.range n, a i) * (x n : ℚ) =
        (3 : ℚ) ^ n * (x 0 : ℚ) * ∏ i ∈ Finset.range n, f (x i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (2 : ℚ) ^ a n * (x (n + 1) : ℚ) = 3 * (x n : ℚ) + 1 := by
        exact_mod_cast (hedge n (by omega)).2
      rw [Finset.sum_range_succ, pow_add, pow_succ (3 : ℚ) n, Finset.prod_range_succ]
      calc
        _ = (2 : ℚ) ^ (∑ i ∈ Finset.range n, a i) *
            ((2 : ℚ) ^ a n * (x (n + 1) : ℚ)) := by ring
        _ = ((2 : ℚ) ^ (∑ i ∈ Finset.range n, a i) * (x n : ℚ)) * (3 * f (x n)) := by
          rw [he, ← hscale (x n) (hxpos n (by omega))]
          ring
        _ = _ := by rw [ih (by omega)]; ring
  have htotal : (2 : ℚ) ^ A * (y : ℚ) =
      (3 : ℚ) ^ k * (3 * (x 0 : ℚ) + 1) * P := by
    have h := hpath (k + 1) le_rfl
    rw [Finset.prod_range_succ' (fun i => f (x i)) k, pow_succ (3 : ℚ) k] at h
    calc
      _ = (3 : ℚ) ^ k * 3 * (x 0 : ℚ) * (P * f (x 0)) := h
      _ = (3 : ℚ) ^ k * ((3 * (x 0 : ℚ)) * f (x 0)) * P := by ring
      _ = _ := by rw [hscale (x 0) (hxpos 0 (by omega))]
  have hfirstq : (x 0 : ℚ) = 4 * (v : ℚ) + 1 := by exact_mod_cast hfirst
  have hkey : 3 * (y : ℚ) * (2 : ℚ) ^ A =
      (4 * (3 : ℚ) ^ (k + 1)) * ((3 * (v : ℚ) + 1) * P) := by
    calc
      _ = 3 * ((2 : ℚ) ^ A * (y : ℚ)) := by ring
      _ = _ := by rw [htotal, hfirstq, pow_succ (3 : ℚ) k]; ring
  have hlower : 4 * (3 : ℚ) ^ (k + 1) * (3 * (v : ℚ) + 1) ≤
      3 * (y : ℚ) * (2 : ℚ) ^ A := by
    rw [hkey]
    calc
      _ = (4 * (3 : ℚ) ^ (k + 1)) * ((3 * (v : ℚ) + 1) * 1) := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hPlo (by positivity)) (by positivity)
  have hup : 3 * (y : ℚ) ^ 2 * (2 : ℚ) ^ A ≤
      4 * (3 : ℚ) ^ (k + 1) * (v : ℚ) * (3 * (y : ℚ) + ((k + 1 : ℕ) : ℚ)) := by
    calc
      _ = (y : ℚ) * (3 * (y : ℚ) * (2 : ℚ) ^ A) := by ring
      _ = (4 * (3 : ℚ) ^ (k + 1)) * (v : ℚ) * ((3 * (y : ℚ)) * (f v * P)) := by
        rw [hkey, ← hscale v hv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)
  exact ⟨v, hyv, hfirst, by exact_mod_cast hlower, by exact_mod_cast hup⟩
