import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExplorepFFirstPoleZero : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    B.Nonempty → (∃ m ∈ A, x m = 1) →
    ∃! t : ℝ, 0 < t ∧ t < 1 ∧ (∑ m ∈ A, (1:ℝ)/(x m-t)) = 0) := by
  classical
  intro N _hN _hEven A B d x hB hm1
  have hdiv_pair : ∀ a b : ℕ, a.Prime → b.Prime →
      (Finset.Ico 2 (a * b)).filter (fun j => j ∣ a * b) = {a, b} := by
    intro a b ha hb
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hj2, hjlt⟩, hdvd⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨u, v, hu, hv, rfl⟩
      rcases ha.eq_one_or_self_of_dvd u hu with rfl | rfl <;>
        rcases hb.eq_one_or_self_of_dvd v hv with rfl | rfl
      · omega
      · right; omega
      · left; omega
      · omega
    · rintro (rfl | rfl)
      · exact ⟨⟨ha.two_le, lt_mul_of_one_lt_right ha.pos hb.one_lt⟩, dvd_mul_right j b⟩
      · exact ⟨⟨hb.two_le, lt_mul_of_one_lt_left hb.pos ha.one_lt⟩, dvd_mul_left j a⟩
  have hdiv_prime : ∀ m : ℕ, m.Prime →
      (Finset.Ico 2 m).filter (fun j => j ∣ m) = ∅ := by
    intro m hm
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hj2, hjlt⟩, hdvd⟩
    rcases hm.eq_one_or_self_of_dvd j hdvd with rfl | rfl <;> omega
  have hx_prime : ∀ m : ℕ, m.Prime → x m = 0 := by
    intro m hm
    have hd0 : d m = 0 := by simp [d, hdiv_prime m hm]
    simp [x, hd0]
  have hx_class : ∀ m ∈ A, m.Prime ∨ x m = 1 ∨ 4 ≤ x m := by
    intro m hm
    have htype := (Finset.mem_filter.mp hm).2.2.2.2
    rcases htype with hp | ⟨p, q, hp, hq, rfl⟩
    · exact Or.inl hp
    · by_cases hpq : p = q
      · subst hpq
        have hset : (Finset.Ico 2 (p * p)).filter (fun j => j ∣ p * p) = {p} := by
          rw [hdiv_pair p p hp hp]; simp
        have hdp : d (p * p) = p := by simp [d, hset]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hx1 : x (p * p) = 1 := by
          dsimp [x]
          rw [hdp]
          push_cast
          field_simp [hp_ne]
        exact Or.inr (Or.inl hx1)
      · have hdpq : d (p * q) = p + q := by
          simp [d, hdiv_pair p q hp hq, Finset.sum_pair hpq]
        have hge : 4 ≤ x (p * q) := by
          dsimp [x]
          rw [hdpq]
          have hpos : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos hp.pos hq.pos
          rw [le_div_iff₀ hpos]
          push_cast
          nlinarith [sq_nonneg ((p : ℝ) - (q : ℝ))]
        exact Or.inr (Or.inr hge)
  have hx_not_prime : ∀ m ∈ A, ¬ m.Prime → 1 ≤ x m := by
    intro m hm hnp
    rcases hx_class m hm with hp | hx1 | hx4
    · exact absurd hp hnp
    · linarith
    · linarith
  have hden_ne : ∀ t : ℝ, 0 < t → t < 1 → ∀ m ∈ A, x m - t ≠ 0 := by
    intro t ht0 ht1 m hm
    by_cases hp : m.Prime
    · rw [hx_prime m hp]; linarith
    · have h1 := hx_not_prime m hm hp; linarith
  let f : ℝ → ℝ := fun t => ∑ m ∈ A, (1 : ℝ) / (x m - t)
  have hA_ne : A.Nonempty := hB.mono (Finset.filter_subset _ _)
  have hmono : StrictMonoOn f (Set.Ioo 0 1) := by
    intro s hs t ht hst
    refine Finset.sum_lt_sum_of_nonempty hA_ne fun m hm => ?_
    by_cases hp : m.Prime
    · rw [hx_prime m hp]
      have hs' : 0 < s := hs.1
      have h1 : (1 : ℝ) / t < (1 : ℝ) / s := one_div_lt_one_div_of_lt hs' hst
      have hns : (1 : ℝ) / (0 - s) = -((1 : ℝ) / s) := by ring
      have hnt : (1 : ℝ) / (0 - t) = -((1 : ℝ) / t) := by ring
      rw [hns, hnt]
      linarith
    · have h1 := hx_not_prime m hm hp
      have hdt : 0 < x m - t := by linarith [ht.2]
      exact one_div_lt_one_div_of_lt hdt (by linarith)
  have hcont : ∀ a b : ℝ, 0 < a → b < 1 → ContinuousOn f (Set.Icc a b) := by
    intro a b ha hb
    have hsum : ∀ T : Finset ℕ, (∀ m ∈ T, m ∈ A) →
        ContinuousOn (fun t : ℝ => ∑ m ∈ T, (1 : ℝ) / (x m - t)) (Set.Icc a b) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc a b))
      | @insert m s hms ih =>
        intro hT
        have hmA : m ∈ A := hT m (Finset.mem_insert_self m s)
        have hm_cont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (x m - t)) (Set.Icc a b) :=
          continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht =>
            hden_ne t (by linarith [ht.1]) (by linarith [ht.2]) m hmA
        have hs_cont := ih (fun k hk => hT k (Finset.mem_insert_of_mem hk))
        have hadd : ContinuousOn (fun t : ℝ => (1 : ℝ) / (x m - t) + ∑ k ∈ s, (1 : ℝ) / (x k - t)) (Set.Icc a b) := hm_cont.add hs_cont
        simpa only [Finset.sum_insert hms] using hadd
    exact hsum A fun _ hm => hm
  have hf_split : ∀ t : ℝ, f t = -(B.card : ℝ) / t + ∑ m ∈ A \ B, (1 : ℝ) / (x m - t) := by
    intro t
    dsimp [f]
    have hsub : B ⊆ A := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hsub]
    have hBsum : ∑ m ∈ B, (1 : ℝ) / (x m - t) = -(B.card : ℝ) / t := by
      have hterm : ∀ m ∈ B, (1 : ℝ) / (x m - t) = -(1 : ℝ) / t := by
        intro m hm
        rw [hx_prime m (Finset.mem_filter.mp hm).2]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hBsum]
    ring
  have hB_pos : (1 : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hB
  let a : ℝ := min (1 / 4) (1 / (2 * ((A \ B).card : ℝ) + 1))
  have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
  have ha_le_quarter : a ≤ 1 / 4 := min_le_left _ _
  have ha_le_bound : a ≤ 1 / (2 * ((A \ B).card : ℝ) + 1) := min_le_right _ _
  have hfa : f a < 0 := by
    rw [hf_split a]
    have hsum_le : ∑ m ∈ A \ B, (1 : ℝ) / (x m - a) ≤ 2 * ((A \ B).card : ℝ) := by
      have hterm : ∀ m ∈ A \ B, (1 : ℝ) / (x m - a) ≤ 2 := by
        intro m hm
        have hm' := Finset.mem_sdiff.mp hm
        have hnp : ¬ m.Prime := fun hp => hm'.2 (Finset.mem_filter.mpr ⟨hm'.1, hp⟩)
        have h1 := hx_not_prime m hm'.1 hnp
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc ∑ m ∈ A \ B, (1 : ℝ) / (x m - a)
          ≤ ∑ _m ∈ A \ B, (2 : ℝ) := Finset.sum_le_sum hterm
        _ = 2 * ((A \ B).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hmul : a * (2 * ((A \ B).card : ℝ) + 1) ≤ 1 := by
      have hdpos : (0 : ℝ) < 2 * ((A \ B).card : ℝ) + 1 := by positivity
      exact (le_div_iff₀ hdpos).mp ha_le_bound
    have hlt : 2 * ((A \ B).card : ℝ) < (B.card : ℝ) / a := by
      rw [lt_div_iff₀ ha_pos]
      linarith
    have hneg : -(B.card : ℝ) / a = -((B.card : ℝ) / a) := by ring
    rw [hneg]
    linarith
  obtain ⟨m₀, hm₀A, hm₀x⟩ := hm1
  have hm₀_sdiff : m₀ ∈ A \ B := by
    refine Finset.mem_sdiff.mpr ⟨hm₀A, fun hm₀B => ?_⟩
    have hx0 := hx_prime m₀ (Finset.mem_filter.mp hm₀B).2
    linarith
  let δ : ℝ := min (1 / 4) (1 / (2 * (B.card : ℝ) + 1))
  let b : ℝ := 1 - δ
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_bound : δ ≤ 1 / (2 * (B.card : ℝ) + 1) := min_le_right _ _
  have hb_gt_half : (1 : ℝ) / 2 < b := by dsimp [b]; linarith
  have hb_lt_one : b < 1 := by dsimp [b]; linarith
  have hfb : 0 < f b := by
    rw [hf_split b]
    have hnonneg : ∀ m ∈ A \ B, (0 : ℝ) ≤ (1 : ℝ) / (x m - b) := by
      intro m hm
      have hm' := Finset.mem_sdiff.mp hm
      have hnp : ¬ m.Prime := fun hp => hm'.2 (Finset.mem_filter.mpr ⟨hm'.1, hp⟩)
      have h1 := hx_not_prime m hm'.1 hnp
      have hpos : 0 < x m - b := by linarith
      exact div_nonneg (by norm_num) hpos.le
    have hsingle : (1 : ℝ) / (x m₀ - b) ≤ ∑ m ∈ A \ B, (1 : ℝ) / (x m - b) :=
      Finset.single_le_sum hnonneg hm₀_sdiff
    have hm₀_val : (1 : ℝ) / (x m₀ - b) = 1 / δ := by
      rw [hm₀x]
      dsimp [b]
      ring
    rw [hm₀_val] at hsingle
    have hB_le : (B.card : ℝ) / b ≤ 2 * (B.card : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hB_pos, hb_gt_half]
    have hmul : δ * (2 * (B.card : ℝ) + 1) ≤ 1 := by
      have hdpos : (0 : ℝ) < 2 * (B.card : ℝ) + 1 := by positivity
      exact (le_div_iff₀ hdpos).mp hδ_le_bound
    have hlt : 2 * (B.card : ℝ) < 1 / δ := by
      rw [lt_div_iff₀ hδ_pos]
      linarith
    have hneg : -(B.card : ℝ) / b = -((B.card : ℝ) / b) := by ring
    rw [hneg]
    linarith
  have hab : a ≤ b := by dsimp [b]; linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨hfa.le, hfb.le⟩
  obtain ⟨t, ht_Icc, hft⟩ := intermediate_value_Icc hab (hcont a b ha_pos hb_lt_one) hmem
  have ht_pos : 0 < t := by linarith [ht_Icc.1]
  have ht_lt : t < 1 := by linarith [ht_Icc.2]
  refine ⟨t, ⟨ht_pos, ht_lt, hft⟩, ?_⟩
  rintro t' ⟨ht'_pos, ht'_lt, hft'⟩
  exact hmono.injOn ⟨ht'_pos, ht'_lt⟩ ⟨ht_pos, ht_lt⟩ (by change f t' = 0 at hft'; rw [hft', hft])
