import Mathlib

theorem Conjectures.Collatz.ImageLongRuns : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let U : ℕ → ℕ → ℕ → ℕ := fun h x D => (Finset.range D).sup (fun i => J h (x + i)); let L : ℕ → ℕ → ℕ → ℕ := fun h x D => h - (Finset.range D).sup (fun i => h - J h (x + i)); let W : ℕ → ℕ → ℕ := fun h D => ∑ x ∈ Finset.range (2 ^ h), (U h x D - L h x D); let B : ℕ → ℕ → ℕ → ℕ → Prop := fun h D k x => ∀ i : ℕ, i < D → ¬ (J h x < k ↔ J h (x + 1 + i) < k); let G : ℕ → ℕ → ℕ := fun h D => ∑ k ∈ Finset.Icc 1 h, ((Finset.range (2 ^ h)).filter (B h D k)).card; ∀ h D : ℕ, 0 < D → W h (D + 1) = W h D + G h D ∧ G h (D + 1) ≤ G h D)) := by
  classical
  intro T V J U L W B G
  have step (y n c : ℕ) :
      ∃ b : ℕ, T (y + 2 ^ (n + 1) * c) = T y + 2 ^ n * b := by
    have hs : (2 : ℕ) ^ (n + 1) * c = 2 * (2 ^ n * c) := by
      rw [pow_succ]
      ring
    have hp : (y + 2 ^ (n + 1) * c) % 2 = y % 2 := by
      rw [hs]
      omega
    by_cases hy : y % 2 = 0
    · refine ⟨c, ?_⟩
      simp only [T, hp, hy, ite_true]
      rw [hs]
      omega
    · refine ⟨3 * c, ?_⟩
      simp only [T, hp, hy, ite_false]
      rw [hs, show (2 : ℕ) ^ n * (3 * c) = 3 * (2 ^ n * c) by ring]
      omega
  have iterateShift (i : ℕ) : ∀ n x c : ℕ,
      ∃ b : ℕ, V i (x + 2 ^ (n + i) * c) = V i x + 2 ^ n * b := by
    induction i with
    | zero =>
        intro n x c
        exact ⟨c, rfl⟩
    | succ i ih =>
        intro n x c
        have he : n + (i + 1) = (n + 1) + i := by omega
        obtain ⟨b, hb⟩ := ih (n + 1) x c
        change ∃ a : ℕ, T (V i (x + 2 ^ (n + (i + 1)) * c)) =
          T (V i x) + 2 ^ n * a
        rw [he, hb]
        exact step (V i x) n b
  have period (h x : ℕ) : J h (x + 2 ^ h) = J h x := by
    change ((Finset.range h).filter (fun i => V i (x + 2 ^ h) % 2 = 1)).card =
      ((Finset.range h).filter (fun i => V i x % 2 = 1)).card
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨c, hc⟩ := iterateShift i (h - i - 1 + 1) x 1
    have he : h - i - 1 + 1 + i = h := by omega
    rw [he, Nat.mul_one, pow_succ (2 : ℕ) (h - i - 1)] at hc
    have hp : V i (x + 2 ^ h) % 2 = V i x % 2 := by
      rw [hc, show (2 : ℕ) ^ (h - i - 1) * 2 * c =
        2 * (2 ^ (h - i - 1) * c) by ring]
      omega
    rw [hp]
  have upperBound (h x d : ℕ) : U h x d ≤ h := by
    change (Finset.range d).sup (fun i => J h (x + i)) ≤ h
    apply Finset.sup_le
    intro i _
    change ((Finset.range h).filter (fun j => V j (x + i) % 2 = 1)).card ≤ h
    simpa only [Finset.card_range] using
      Finset.card_filter_le (Finset.range h) (fun j => V j (x + i) % 2 = 1)
  have upper (h x d k : ℕ) (hk : 0 < k) :
      k ≤ U h x d ↔ ∃ i : ℕ, i < d ∧ k ≤ J h (x + i) := by
    change k ≤ (Finset.range d).sup (fun i => J h (x + i)) ↔ _
    have ht (y : ℕ) : k ≤ y ↔ k - 1 < y := by omega
    simp only [ht, Finset.lt_sup_iff, Finset.mem_range]
  have lower (h x d k : ℕ) (hk : 0 < k) (kh : k ≤ h) :
      L h x d < k ↔ ∃ i : ℕ, i < d ∧ J h (x + i) < k := by
    change h - (Finset.range d).sup (fun i => h - J h (x + i)) < k ↔ _
    have ht (y : ℕ) : h - y < k ↔ h - k < y := by omega
    have hb (y : ℕ) : h - k < h - y ↔ y < k := by omega
    rw [ht, Finset.lt_sup_iff]
    simp only [Finset.mem_range, hb]
  let F : ℕ → ℕ → ℕ → ℕ → ℕ := fun h x d k =>
    if (∃ i : ℕ, i < d ∧ J h (x + i) < k) ∧
      (∃ i : ℕ, i < d ∧ k ≤ J h (x + i)) then 1 else 0
  have count (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have rangeCount (h x d : ℕ) :
      U h x d - L h x d = ∑ k ∈ Finset.Icc 1 h, F h x d k := by
    have hs : (Finset.Icc 1 h).filter (fun k => L h x d < k ∧ k ≤ U h x d) =
        Finset.Ioc (L h x d) (U h x d) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      have hu := upperBound h x d
      omega
    calc
      _ = (Finset.Ioc (L h x d) (U h x d)).card :=
        (Nat.card_Ioc (L h x d) (U h x d)).symm
      _ = _ := by
        rw [← hs, count]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hp : 0 < k := hk'.1
        simp only [F, lower h x d k hp hk'.2, upper h x d k hp]
  have splitWindow (p : ℕ → Prop) (x d : ℕ) :
      (∃ i : ℕ, i < d + 1 ∧ p (x + i)) ↔
        p x ∨ ∃ i : ℕ, i < d ∧ p (x + 1 + i) := by
    constructor
    · rintro ⟨i, hi, hp⟩
      cases i with
      | zero => exact Or.inl (by simpa only [Nat.add_zero] using hp)
      | succ i =>
          refine Or.inr ⟨i, by omega, ?_⟩
          simpa only [show x + 1 + i = x + (i + 1) by omega] using hp
    · rintro (hp | ⟨i, hi, hp⟩)
      · exact ⟨0, by omega, by simpa only [Nat.add_zero] using hp⟩
      · refine ⟨i + 1, by omega, ?_⟩
        simpa only [show x + 1 + i = x + (i + 1) by omega] using hp
  have increment (h x d : ℕ) (hd : 0 < d) (k : ℕ) :
      F h x (d + 1) k = F h (x + 1) d k + (if B h d k x then 1 else 0) := by
    have hlow := splitWindow (fun y => J h y < k) x d
    have hhigh := splitWindow (fun y => k ≤ J h y) x d
    have htail : (∃ i : ℕ, i < d ∧ J h (x + 1 + i) < k) ∨
        (∃ i : ℕ, i < d ∧ k ≤ J h (x + 1 + i)) := by
      by_cases hz : J h (x + 1 + 0) < k
      · exact Or.inl ⟨0, hd, hz⟩
      · exact Or.inr ⟨0, hd, by omega⟩
    simp only [F, hlow, hhigh]
    by_cases hx : J h x < k
    · have hx' : ¬ k ≤ J h x := by omega
      have hb : B h d k x ↔ ¬ ∃ i : ℕ, i < d ∧ J h (x + 1 + i) < k := by
        change (∀ i : ℕ, i < d → ¬ (J h x < k ↔ J h (x + 1 + i) < k)) ↔ _
        simp only [hx, true_iff, not_exists, not_and]
      simp only [hb]
      by_cases hp : ∃ i : ℕ, i < d ∧ J h (x + 1 + i) < k
      · simp [hx, hx', hp]
      · have hq := htail.resolve_left hp
        simp [hx, hx', hp, hq]
    · have hx' : k ≤ J h x := by omega
      have hb : B h d k x ↔ ¬ ∃ i : ℕ, i < d ∧ k ≤ J h (x + 1 + i) := by
        change (∀ i : ℕ, i < d → ¬ (J h x < k ↔ J h (x + 1 + i) < k)) ↔ _
        simp only [hx, false_iff, not_not, not_exists, not_and, not_le]
      simp only [hb]
      by_cases hq : ∃ i : ℕ, i < d ∧ k ≤ J h (x + 1 + i)
      · simp [hx, hx', hq]
      · have hp := htail.resolve_right hq
        simp [hx, hx', hp, hq]
  intro h D hd
  let f : ℕ → ℕ := fun x => U h x D - L h x D
  have hf : f (2 ^ h) = f 0 := by
    have hj (i : ℕ) : J h (2 ^ h + i) = J h (0 + i) := by
      rw [show 2 ^ h + i = (0 + i) + 2 ^ h by omega, period]
    simp only [f, U, L, hj]
  have shiftSum : (∑ x ∈ Finset.range (2 ^ h), f (x + 1)) =
      ∑ x ∈ Finset.range (2 ^ h), f x := by
    have ha := Finset.sum_range_succ f (2 ^ h)
    have hb := Finset.sum_range_succ' f (2 ^ h)
    omega
  constructor
  · calc
      W h (D + 1) = ∑ x ∈ Finset.range (2 ^ h), ∑ k ∈ Finset.Icc 1 h,
          F h x (D + 1) k :=
        Finset.sum_congr rfl (fun x _ => rangeCount h x (D + 1))
      _ = ∑ x ∈ Finset.range (2 ^ h),
          ((∑ k ∈ Finset.Icc 1 h, F h (x + 1) D k) +
            ∑ k ∈ Finset.Icc 1 h, if B h D k x then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [increment h x D hd, Finset.sum_add_distrib]
      _ = (∑ x ∈ Finset.range (2 ^ h), f (x + 1)) + G h D := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl (fun x _ => (rangeCount h (x + 1) D).symm)
        · change (∑ x ∈ Finset.range (2 ^ h), ∑ k ∈ Finset.Icc 1 h,
              if B h D k x then 1 else 0) =
            ∑ k ∈ Finset.Icc 1 h, ((Finset.range (2 ^ h)).filter (B h D k)).card
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => (count _ (B h D k)).symm)
      _ = W h D + G h D := congrArg (fun a : ℕ => a + G h D) shiftSum
  · change (∑ k ∈ Finset.Icc 1 h, ((Finset.range (2 ^ h)).filter (B h (D + 1) k)).card) ≤
        ∑ k ∈ Finset.Icc 1 h, ((Finset.range (2 ^ h)).filter (B h D k)).card
    apply Finset.sum_le_sum
    intro k _
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx', hb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx', fun i hi => hb i (by omega)⟩
