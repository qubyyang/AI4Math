import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBranchingProcessApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {m : ℕ} {a : ℕ → ℝ}, (∀ k, 0 ≤ a k) → (∑ k ∈ Finset.range m, a k) = 1 → ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 → 0 ≤ ∑ k ∈ Finset.range m, a k * z ^ k ∧ (∑ k ∈ Finset.range m, a k * z ^ k) ≤ 1 ∧ (∑ k ∈ Finset.range m, a k * (1 : ℝ) ^ k) = 1 ∧ (∀ {w : ℝ}, 0 ≤ w → w ≤ z → (∑ k ∈ Finset.range m, a k * w ^ k) ≤ ∑ k ∈ Finset.range m, a k * z ^ k)) ∧ (∀ {m : ℕ} {a : ℕ → ℝ}, 0 < m → (∑ k ∈ Finset.range m, a k * (0 : ℝ) ^ k) = a 0) ∧ (∀ {μ : ℝ} {m : ℕ → ℝ}, (∀ n, m (n + 1) = μ * m n) → ∀ n : ℕ, m n = μ ^ n * m 0 ∧ (0 ≤ μ → μ ≤ 1 → 0 ≤ m 0 → m n ≤ m 0) ∧ (μ = 1 → m n = m 0)) ∧ (∀ {σ2 : ℝ} {v m : ℕ → ℝ}, (∀ n, m n = 1) → (∀ n, v (n + 1) = v n + σ2 * m n) → v 0 = 0 → ∀ n : ℕ, v n = (n : ℝ) * σ2) ∧ (∀ {μ : ℝ}, 0 ≤ μ → μ < 1 → ∀ n : ℕ, (∑ i ∈ Finset.range n, μ ^ i) = (1 - μ ^ n) / (1 - μ) ∧ (∑ i ∈ Finset.range n, μ ^ i) ≤ 1 / (1 - μ)) ∧ (∀ {m : ℕ} {a : ℕ → ℝ}, (∀ k, 0 ≤ a k) → (∑ k ∈ Finset.range m, a k) = 1 → ∀ {q : ℕ → ℝ}, q 0 = 0 → (∀ n, q (n + 1) = ∑ k ∈ Finset.range m, a k * (q n) ^ k) → ∀ n : ℕ, 0 ≤ q n ∧ q n ≤ 1 ∧ q n ≤ q (n + 1) ∧ ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → s = (∑ k ∈ Finset.range m, a k * s ^ k) → q n ≤ s) ∧ (∀ {m : ℕ} {a : ℕ → ℝ}, (∑ k ∈ Finset.range m, a k) = 1 → (∑ k ∈ Finset.range m, a k * (k : ℝ) ^ 2) = (∑ k ∈ Finset.range m, a k * ((k : ℝ) - ∑ j ∈ Finset.range m, a j * (j : ℝ)) ^ 2) + (∑ j ∈ Finset.range m, a j * (j : ℝ)) ^ 2))) := by
  intro R _ _ α β _ _
  have sumNonneg {m : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
      {z : ℝ} (hz : 0 ≤ z) : 0 ≤ ∑ k ∈ Finset.range m, a k * z ^ k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (pow_nonneg hz k)
  have sumMono {m : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
      {w z : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z) :
      (∑ k ∈ Finset.range m, a k * w ^ k) ≤ ∑ k ∈ Finset.range m, a k * z ^ k :=
    Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hwz k) (ha k)
  have sumOne {m : ℕ} {a : ℕ → ℝ} (ha : (∑ k ∈ Finset.range m, a k) = 1) :
      (∑ k ∈ Finset.range m, a k * (1 : ℝ) ^ k) = 1 := by
    simpa only [one_pow, mul_one] using ha
  have sumLeOne {m : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
      (hsum : (∑ k ∈ Finset.range m, a k) = 1) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
      (∑ k ∈ Finset.range m, a k * z ^ k) ≤ 1 :=
    (sumMono (m := m) ha hz hz1).trans_eq (sumOne hsum)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m a ha hsum z hz hz1
    exact ⟨sumNonneg ha hz, sumLeOne ha hsum hz hz1, sumOne hsum,
      fun {_} hw hwz => sumMono ha hw hwz⟩
  · intro m a hm
    have hmem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
    calc
      (∑ k ∈ Finset.range m, a k * (0 : ℝ) ^ k) = a 0 * (0 : ℝ) ^ (0 : ℕ) := by
        apply Finset.sum_eq_single_of_mem 0 hmem
        intro k _ hk
        rw [zero_pow hk, mul_zero]
      _ = a 0 := by simp
  · intro μ m hrec n
    have hformula : m n = μ ^ n * m 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hrec n, ih, pow_succ]
        ring
    refine ⟨hformula, ?_, ?_⟩
    · intro hμ hμ1 hm
      rw [hformula]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hμ hμ1) hm
    · intro hμ
      simp [hformula, hμ]
  · intro σ2 v m hm hv hv0 n
    induction n with
    | zero => simp [hv0]
    | succ n ih =>
      rw [hv n, hm n, ih, Nat.cast_succ, mul_one, add_mul, one_mul]
  · intro μ hμ hμ1 n
    have hd : 0 < 1 - μ := sub_pos.mpr hμ1
    have hsum : (∑ i ∈ Finset.range n, μ ^ i) = (1 - μ ^ n) / (1 - μ) :=
      (eq_div_iff (ne_of_gt hd)).2 (geom_sum_mul_neg μ n)
    refine ⟨hsum, ?_⟩
    rw [hsum]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hμ n)) hd.le
  · intro m a ha hsum q hzero hrec n
    induction n with
    | zero =>
      have hn : 0 ≤ q (0 + 1) := by
        rw [hrec 0]
        exact sumNonneg ha (by rw [hzero])
      refine ⟨by simp [hzero], by simp [hzero], ?_, ?_⟩
      · simpa only [hzero] using hn
      · intro s hs _ _
        simpa only [hzero] using hs
    | succ n ih =>
      obtain ⟨hn, hn1, hstep, hfixed⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrec n]
        exact sumNonneg ha hn
      · rw [hrec n]
        exact sumLeOne ha hsum hn hn1
      · rw [hrec (n + 1)]
        exact (hrec n).le.trans (sumMono ha hn hstep)
      · intro s hs hs1 hsfix
        rw [hrec n]
        exact (sumMono ha hn (hfixed hs hs1 hsfix)).trans_eq hsfix.symm
  · intro m a ha
    let c : ℝ := ∑ j ∈ Finset.range m, a j * (j : ℝ)
    change (∑ k ∈ Finset.range m, a k * (k : ℝ) ^ 2) =
      (∑ k ∈ Finset.range m, a k * ((k : ℝ) - c) ^ 2) + c ^ 2
    have hlinear : (∑ k ∈ Finset.range m, (a k * (k : ℝ)) * (2 * c)) = c * (2 * c) := by
      rw [← Finset.sum_mul]
    have hconst : (∑ k ∈ Finset.range m, a k * c ^ 2) = c ^ 2 := by
      rw [← Finset.sum_mul, ha, one_mul]
    have hexpand : (∑ k ∈ Finset.range m, a k * ((k : ℝ) - c) ^ 2) =
        (∑ k ∈ Finset.range m, (a k * (k : ℝ) ^ 2 -
          (a k * (k : ℝ)) * (2 * c) + a k * c ^ 2)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, hlinear, hconst]
    ring
