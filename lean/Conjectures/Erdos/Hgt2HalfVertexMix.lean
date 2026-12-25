import Mathlib

private theorem halfMixWeights (s : Finset ℝ) (hp : ∀ z ∈ s, 0 < z) :
    ∃ w t : ℕ → ℝ,
      (∀ j ∈ Finset.range s.card, 0 < w j ∧ t j ∈ s) ∧
      ∀ z ∈ s, (∑ j ∈ Finset.range s.card, if t j ≤ z then w j else 0) = z := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, fun _ => 0, by simp⟩
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hpos := hp a (Finset.mem_insert_self a s)
    obtain ⟨w, t, hw, hc⟩ := ih (fun z hz => hp z (Finset.mem_insert_of_mem hz))
    let m := ∑ j ∈ Finset.range s.card, w j
    have hm : m < a := by
      rcases s.eq_empty_or_nonempty with he | hs
      · simpa [m, he] using hpos
      · have hmax := s.max'_mem hs
        have heq : m = s.max' hs := by
          refine Eq.trans ?_ (hc _ hmax)
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact (ite_eq_left (s.le_max' _ (hw j hj).2)).symm
        exact heq.trans_lt (ha _ hmax)
    let w' := fun j : ℕ => if j = s.card then a - m else w j
    let t' := fun j : ℕ => if j = s.card then a else t j
    rw [Finset.card_insert_of_notMem hnot]
    refine ⟨w', t', ?_, ?_⟩
    · intro j hj
      rcases (Finset.mem_range_succ_iff.mp hj).eq_or_lt with he | hl
      · subst j
        simp [w', t', sub_pos.mpr hm]
      · obtain ⟨hwj, htj⟩ := hw j (Finset.mem_range.mpr hl)
        have hmem : t j ∈ insert a s := Finset.mem_insert_of_mem htj
        simpa [w', t', hl.ne] using And.intro hwj hmem
    · intro z hz
      have hold :
          (∑ j ∈ Finset.range s.card, if t' j ≤ z then w' j else 0) =
          ∑ j ∈ Finset.range s.card, if t j ≤ z then w j else 0 := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp [w', t', (Finset.mem_range.mp hj).ne]
      rw [Finset.sum_range_succ, hold]
      rcases Finset.mem_insert.mp hz with hza | hz
      · subst z
        have heq : (∑ j ∈ Finset.range s.card, if t j ≤ a then w j else 0) = m := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact ite_eq_left (ha _ (hw j hj).2).le
        rw [heq]
        simp [w', t']
      · rw [hc z hz]
        simp [t', (ha z hz).not_ge]

private noncomputable def halfMixRound (t u : ℝ) : ℝ :=
  if t ≤ 2 * u - 1 then 1 else if t ≤ 1 - 2 * u then 0 else 1 / 2

private theorem halfMixPair (t u v : ℝ) (ht : 0 < t) :
    (u + v ≤ 1 → halfMixRound t u + halfMixRound t v ≤ 1) ∧
    (1 < u + v → 1 ≤ halfMixRound t u + halfMixRound t v) := by
  unfold halfMixRound
  split_ifs <;> constructor <;> intro h <;> linarith

theorem Conjectures.Erdos.Hgt2HalfVertexMix : (∀ (V : Type) [DecidableEq V] (W : Finset V) (x : V → ℝ),
  (∀ i ∈ W, 0 ≤ x i ∧ x i ≤ 1) →
  ∃ (D : Finset ℕ) (w : ℕ → ℝ) (y : ℕ → V → ℝ),
    D.card ≤ W.card + 1 ∧ (∀ j ∈ D, 0 < w j) ∧ (∑ j ∈ D, w j) = 1 ∧
    (∀ j ∈ D, ∀ i ∈ W, y j i = 0 ∨ y j i = 1/2 ∨ y j i = 1) ∧
    (∀ i ∈ W, (∑ j ∈ D, w j * y j i) = x i) ∧
    ∀ E ⊆ W, E.card ≤ 2 →
      (∑ j ∈ D, w j * max 0 (1 - ∑ i ∈ E, y j i)) = max 0 (1 - ∑ i ∈ E, x i)) := by
  intro V _ W x hx
  let r := fun i => |2 * x i - 1|
  let S := insert (1 : ℝ) ((W.image r).filter (fun z => 0 < z))
  have hS : ∀ z ∈ S, 0 < z ∧ z ≤ 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨zero_lt_one, le_rfl⟩
    obtain ⟨hz, hp⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h0, h1⟩ := hx i hi
    exact ⟨hp, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨w, t, hw, hc⟩ := halfMixWeights S (fun z hz => (hS z hz).1)
  let D := Finset.range S.card
  let y := fun j i => halfMixRound (t j) (x i)
  have ht (j) (hj : j ∈ D) : 0 < t j ∧ t j ≤ 1 := hS _ (hw j hj).2
  have htotal : (∑ j ∈ D, w j) = 1 := by
    refine Eq.trans ?_ (hc 1 (Finset.mem_insert_self _ _))
    refine Finset.sum_congr rfl ?_
    intro j hj
    exact (ite_eq_left (ht j hj).2).symm
  have hmean : ∀ i ∈ W, (∑ j ∈ D, w j * y j i) = x i := by
    intro i hi
    have hdist (z : ℝ) (hz : |z| = r i) :
        (∑ j ∈ D, if t j ≤ z then w j else 0) = max 0 z := by
      by_cases hp : 0 < z
      · rw [max_eq_right hp.le]
        apply hc
        apply Finset.mem_insert_of_mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨i, hi, hz.symm.trans (abs_of_pos hp)⟩, hp⟩
      · rw [max_eq_left (le_of_not_gt hp)]
        refine Finset.sum_eq_zero fun j hj => ite_eq_right ?_
        exact not_le.mpr (lt_of_le_of_lt (le_of_not_gt hp) (ht j hj).1)
    have hplus := hdist (2 * x i - 1) rfl
    have hminus := hdist (1 - 2 * x i) (abs_sub_comm _ _)
    have heq : 2 * (∑ j ∈ D, w j * y j i) =
        (∑ j ∈ D, w j) + (∑ j ∈ D, if t j ≤ 2 * x i - 1 then w j else 0) -
          (∑ j ∈ D, if t j ≤ 1 - 2 * x i then w j else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hp := (ht j hj).1
      dsimp only [y, halfMixRound]
      split_ifs <;> ring_nf
      linarith
    rw [htotal, hplus, hminus] at heq
    rcases le_total (2 * x i) 1 with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)] at heq
      linarith
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)] at heq
      linarith
  refine ⟨D, w, y, ?_, fun j hj => (hw j hj).1, htotal, ?_, hmean, ?_⟩
  · dsimp only [D, S]
    rw [Finset.card_range]
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_filter_le _ _).trans Finset.card_image_le) 1)
  · intro j hj i hi
    dsimp only [y, halfMixRound]
    split_ifs <;> simp
  · intro E hE hcard
    have hside (j : ℕ) (hj : j ∈ D) :
        ((∑ i ∈ E, x i) ≤ 1 → (∑ i ∈ E, y j i) ≤ 1) ∧
        (1 < (∑ i ∈ E, x i) → 1 ≤ (∑ i ∈ E, y j i)) := by
      have hcases : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
      rcases hcases with h | h | h
      · rw [Finset.card_eq_zero.mp h]
        simp
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        have hi := (hx i (hE (Finset.mem_singleton_self i))).2
        simp only [Finset.sum_singleton]
        constructor
        · intro _
          dsimp only [y, halfMixRound]
          split_ifs <;> norm_num
        · exact fun hlt => (hi.not_gt hlt).elim
      · obtain ⟨i, k, hik, rfl⟩ := Finset.card_eq_two.mp h
        simp only [Finset.sum_pair hik]
        exact halfMixPair (t j) (x i) (x k) (ht j hj).1
    rcases le_or_gt (∑ i ∈ E, x i) 1 with h | h
    · rw [max_eq_right (sub_nonneg.mpr h)]
      calc
        _ = ∑ j ∈ D, (w j - ∑ i ∈ E, w j * y j i) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [max_eq_right (sub_nonneg.mpr ((hside j hj).1 h)), mul_sub, mul_one,
            Finset.mul_sum]
        _ = _ := by
          rw [Finset.sum_sub_distrib, htotal, Finset.sum_comm]
          exact congrArg (fun z : ℝ => 1 - z)
            (Finset.sum_congr rfl (fun i hi => hmean i (hE hi)))
    · rw [max_eq_left (sub_nonpos.mpr h.le)]
      refine Finset.sum_eq_zero ?_
      intro j hj
      rw [max_eq_left (sub_nonpos.mpr ((hside j hj).2 h)), mul_zero]
