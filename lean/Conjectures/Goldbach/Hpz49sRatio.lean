import Mathlib

open Classical in
private theorem hpz49_marks (P Q : Finset ℕ) (N : ℕ → Finset ℕ)
    (hsub : ∀ q ∈ Q, N q ⊆ P)
    (hlocal : ∀ S ⊆ P, S.card ≤ 2 → (Q.filter (fun q => N q ⊆ S)).card ≤ S.card) :
    ((P.filter (fun p => ∃ q ∈ Q, N q = {p})).card =
      (Q.filter (fun q => (N q).card = 1)).card) ∧
    (∀ q ∈ Q, (N q).card = 2 → ¬ N q ⊆ P.filter (fun p => ∃ q ∈ Q, N q = {p})) := by
  classical
  have singletonUnique (p a b : ℕ) (hp : p ∈ P) (ha : a ∈ Q) (hb : b ∈ Q)
      (han : N a = {p}) (hbn : N b = {p}) : a = b := by
    have hc := hlocal {p} (Finset.singleton_subset_iff.mpr hp) (by simp)
    rw [Finset.card_singleton] at hc
    exact Finset.card_le_one_iff.mp hc (Finset.mem_filter.mpr ⟨ha, by simp [han]⟩)
      (Finset.mem_filter.mpr ⟨hb, by simp [hbn]⟩)
  constructor
  · have chooseClient : ∀ p ∈ P.filter (fun p => ∃ q ∈ Q, N q = {p}),
        ∃ q ∈ Q, N q = {p} := fun _ hp => (Finset.mem_filter.mp hp).2
    refine Finset.card_bij (fun p hp => (chooseClient p hp).choose) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hq, hn⟩ := (chooseClient p hp).choose_spec
      exact Finset.mem_filter.mpr ⟨hq, by simp [hn]⟩
    · intro p hp r hr h
      obtain ⟨_, hpn⟩ := (chooseClient p hp).choose_spec
      obtain ⟨_, hrn⟩ := (chooseClient r hr).choose_spec
      exact Finset.singleton_injective (hpn.symm.trans (h ▸ hrn))
    · intro q hq
      obtain ⟨hqQ, hcard⟩ := Finset.mem_filter.mp hq
      obtain ⟨p, hpn⟩ := Finset.card_eq_one.mp hcard
      have hp : p ∈ P := hsub q hqQ (by simp [hpn])
      have hmark : p ∈ P.filter (fun p => ∃ q ∈ Q, N q = {p}) :=
        Finset.mem_filter.mpr ⟨hp, q, hqQ, hpn⟩
      obtain ⟨ha, han⟩ := (chooseClient p hmark).choose_spec
      exact ⟨p, hmark, singletonUnique p _ q hp ha hqQ han hpn⟩
  · intro q hq hcard hmarked
    obtain ⟨p, r, hpr, hn⟩ := Finset.card_eq_two.mp hcard
    have hpm := Finset.mem_filter.mp (hmarked (show p ∈ N q by simp [hn]))
    have hrm := Finset.mem_filter.mp (hmarked (show r ∈ N q by simp [hn]))
    obtain ⟨a, ha, han⟩ := hpm.2
    obtain ⟨b, hb, hbn⟩ := hrm.2
    have haq : a ≠ q := by
      intro h
      have hone : (N q).card = 1 := Finset.card_eq_one.mpr ⟨p, h ▸ han⟩
      omega
    have hbq : b ≠ q := by
      intro h
      have hone : (N q).card = 1 := Finset.card_eq_one.mpr ⟨r, h ▸ hbn⟩
      omega
    have hab : a ≠ b := by
      intro h
      exact hpr (Finset.singleton_injective (han.symm.trans (h ▸ hbn)))
    have haN : N a ⊆ N q := by simp [han, hn]
    have hbN : N b ⊆ N q := by simp [hbn, hn]
    have hthree : ({a, b, q} : Finset ℕ) ⊆ Q.filter (fun s => N s ⊆ N q) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, haN⟩
      · exact Finset.mem_filter.mpr ⟨hb, hbN⟩
      · exact Finset.mem_filter.mpr ⟨hq, Finset.Subset.refl _⟩
    have hc := Finset.card_le_card hthree
    rw [Finset.card_insert_of_notMem (by simp [hab, haq]),
      Finset.card_pair_eq_two_iff.mpr hbq] at hc
    have hbound := hlocal (N q) (hsub q hq) hcard.le
    omega

theorem Conjectures.Goldbach.Hpz49sRatio : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (N : ℕ → Finset ℕ) (k : ℕ), 2 ≤ k →
      (∀ q ∈ Q, N q ⊆ P) →
      (∀ p ∈ P, (Q.filter (fun q => p ∈ N q)).card ≤ k) →
      (∀ S ⊆ P, S.card ≤ 2 → (Q.filter (fun q => N q ⊆ S)).card ≤ S.card) →
      (2*k - 1) * Q.card ≤ k^2 * P.card) := by
  classical
  intro P Q N k hk hsub hdeg hlocal
  let marked := P.filter (fun p => ∃ q ∈ Q, N q = {p})
  let unmarked := P \ marked
  let singles := Q.filter (fun q => (N q).card = 1)
  let pairs := Q.filter (fun q => (N q).card = 2)
  let incidences := ∑ q ∈ Q, (N q).card
  obtain ⟨hmarked, hpair⟩ := hpz49_marks P Q N hsub hlocal
  change marked.card = singles.card at hmarked
  have hpartition : unmarked.card + marked.card = P.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hpositive (q : ℕ) (hq : q ∈ Q) : 0 < (N q).card := by
    apply Finset.card_pos.mpr
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    have hbound := hlocal ∅ (Finset.empty_subset P) (by simp)
    have hmem : q ∈ Q.filter (fun r => N r ⊆ ∅) :=
      Finset.mem_filter.mpr ⟨hq, by simp [hempty]⟩
    have hpos := Finset.card_pos.mpr ⟨q, hmem⟩
    rw [Finset.card_empty] at hbound
    omega
  have hincidences : incidences ≤ k * P.card := by
    calc
      incidences = ∑ q ∈ Q, (P.bipartiteAbove (fun q p => p ∈ N q) q).card := by
        apply Finset.sum_congr rfl
        intro q hq
        congr 1
        ext p
        simp only [Finset.mem_bipartiteAbove]
        exact ⟨fun hp => ⟨hsub q hq hp, hp⟩, And.right⟩
      _ = ∑ p ∈ P, (Q.bipartiteBelow (fun q p => p ∈ N q) p).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ _p ∈ P, k := Finset.sum_le_sum hdeg
      _ = k * P.card := by simp [Nat.mul_comm]
  have hpairs : pairs.card ≤ k * unmarked.card := by
    have habove (q : ℕ) (hq : q ∈ pairs) :
        1 ≤ (unmarked.bipartiteAbove (fun q p => p ∈ N q) q).card := by
      obtain ⟨hqQ, hqcard⟩ := Finset.mem_filter.mp hq
      obtain ⟨p, hp, hpm⟩ := Finset.not_subset.mp (hpair q hqQ hqcard)
      refine Finset.card_pos.mpr ⟨p, ?_⟩
      rw [Finset.mem_bipartiteAbove]
      exact ⟨Finset.mem_sdiff.mpr ⟨hsub q hqQ hp, hpm⟩, hp⟩
    have hbelow (p : ℕ) (hp : p ∈ unmarked) :
        (pairs.bipartiteBelow (fun q p => p ∈ N q) p).card ≤ k := by
      refine (Finset.card_le_card ?_).trans (hdeg p (Finset.mem_sdiff.mp hp).1)
      intro q hq
      rw [Finset.mem_bipartiteBelow] at hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq.1).1, hq.2⟩
    simpa [Nat.mul_comm] using Finset.card_mul_le_card_mul _ habove hbelow
  have hextra : k * singles.card + pairs.card ≤ k * P.card := by
    calc
      k * singles.card + pairs.card ≤ k * marked.card + k * unmarked.card := by
        rw [← hmarked]
        omega
      _ = k * P.card := by rw [← Nat.mul_add, Nat.add_comm marked.card, hpartition]
  -- Charge k - 1 per incidence, with surcharges for singleton and pair clients.
  have hcharge : (2*k - 1) * Q.card ≤ (k - 1) * incidences + k * singles.card + pairs.card := by
    have hpoint (q : ℕ) (hq : q ∈ Q) :
        2*k - 1 ≤ (k - 1) * (N q).card + (if (N q).card = 1 then k else 0) +
          (if (N q).card = 2 then 1 else 0) := by
      by_cases h1 : (N q).card = 1
      · simp [h1]
        omega
      by_cases h2 : (N q).card = 2
      · simp [h2, Nat.mul_comm (k - 1)]
        omega
      have hd : 3 ≤ (N q).card := by
        have := hpositive q hq
        omega
      have hmul := Nat.mul_le_mul_left (k - 1) hd
      rw [Nat.mul_comm (k - 1) 3] at hmul
      simp only [h1, h2, ite_false, Nat.add_zero]
      omega
    have hsum := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, ← Finset.sum_filter] at hsum
    simpa [Finset.sum_const, Nat.mul_comm, incidences, singles, pairs] using hsum
  have hweighted := Nat.mul_le_mul_left (k - 1) hincidences
  calc
    (2*k - 1) * Q.card ≤ (k - 1) * incidences + k * singles.card + pairs.card := hcharge
    _ ≤ (k - 1) * (k * P.card) + k * P.card := by omega
    _ = (k - 1 + 1) * (k * P.card) := by rw [Nat.add_mul, Nat.one_mul]
    _ = k^2 * P.card := by rw [show k - 1 + 1 = k by omega, pow_two, Nat.mul_assoc]
