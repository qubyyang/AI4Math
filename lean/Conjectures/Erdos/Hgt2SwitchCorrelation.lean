import Mathlib

theorem Conjectures.Erdos.Hgt2SwitchCorrelation : (∀ (V : Type) [DecidableEq V] (W : Finset V) (H : Finset (Finset V))
  (w : V → ℝ) (u v : V), (∀ E ∈ H, E ⊆ W ∧ E.card = 2) →
  let D := W.powerset.filter (fun X => ∀ E ∈ H, ¬ E ⊆ X)
  let m := fun X : Finset V => ∏ i ∈ X, w i
  let Z := fun T : Finset V => ∑ X ∈ D with T ⊆ X, m X
  let joined := fun U : Finset V =>
    ∀ C ∈ U.powerset, u ∈ C → v ∉ C →
      ∃ E ∈ H, E ⊆ U ∧ (E ∩ C).card = 1
  Z ∅ * Z {u,v} - Z {u} * Z {v} =
    ∑ X ∈ D, ∑ Y ∈ D,
      let U := (X \ Y) ∪ (Y \ X)
      if u ∈ X \ Y ∧ v ∈ U ∧ joined U then
        (if v ∈ X then 1 else -1) * m X * m Y else 0) := by
  intro V inst W H w u v hH D m Z joined
  classical
  let delta := fun X Y : Finset V => (X \ Y) ∪ (Y \ X)
  let mix := fun C X Y : Finset V => (X ∩ C) ∪ (Y \ C)
  have cuts (U : Finset V) : ∃ C : Finset V, v ∉ C ∧ (¬ joined U → u ∈ C) ∧
      ∀ E ∈ H, E ⊆ U → (E ∩ C).card ≠ 1 := by
    by_cases hj : joined U
    · exact ⟨∅, by simp, fun hn => (hn hj).elim, by simp⟩
    by_contra h
    apply hj
    intro C _ hu hv
    by_contra hn
    exact h ⟨C, hv, fun _ => hu, fun E he hs hc => hn ⟨E, he, hs, hc⟩⟩
  choose cut hv hu hc using cuts
  have independent (C X Y : Finset V) (hx : X ∈ D) (hy : Y ∈ D)
      (hcut : ∀ E ∈ H, E ⊆ delta X Y → (E ∩ C).card ≠ 1) :
      mix C X Y ∈ D := by
    obtain ⟨hxW, hxI⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyW, hyI⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_powerset.mp hxW (Finset.mem_inter.mp hi).1
      · exact Finset.mem_powerset.mp hyW (Finset.mem_sdiff.mp hi).1
    intro E he hs
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hH E he).2
    have nx := hxI _ he
    have ny := hyI _ he
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mix,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at nx ny hs
    apply hcut _ he
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, delta,
        Finset.mem_union, Finset.mem_sdiff]
      grind only
    · by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
      · exact False.elim (nx ⟨(hs.1.resolve_right (fun h => h.2 ha)).1,
          (hs.2.resolve_right (fun h => h.2 hb)).1⟩)
      · rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_notMem hb]
        simp
      · rw [Finset.insert_inter_of_notMem ha, Finset.singleton_inter_of_mem hb]
        simp
      · exact False.elim (ny ⟨(hs.1.resolve_left (fun h => ha h.2)).1,
          (hs.2.resolve_left (fun h => hb h.2)).1⟩)
  have hd (C X Y : Finset V) : delta (mix C X Y) (mix C Y X) = delta X Y := by
    ext i
    by_cases hi : i ∈ C <;> simp [delta, mix, hi, or_comm]
  have twice (C X Y : Finset V) : mix C (mix C X Y) (mix C Y X) = X := by
    ext i
    by_cases hi : i ∈ C <;> simp [mix, hi]
  have weight (C X Y : Finset V) : m (mix C X Y) * m (mix C Y X) = m X * m Y := by
    have h₁ : mix C X Y ∪ mix C Y X = X ∪ Y := by
      ext i
      by_cases hi : i ∈ C <;> simp [mix, hi, or_comm]
    have h₂ : mix C X Y ∩ mix C Y X = X ∩ Y := by
      ext i
      by_cases hi : i ∈ C <;> simp [mix, hi, and_comm]
    dsimp only [m]
    rw [← Finset.prod_union_inter, h₁, h₂, Finset.prod_union_inter]
  let switch := fun p : Finset V × Finset V =>
    let C := cut (delta p.1 p.2)
    (mix C p.1 p.2, mix C p.2 p.1)
  let R := fun p : Finset V × Finset V =>
    if u ∈ p.1 ∧ (u ∈ p.2 ∨ ¬ joined (delta p.1 p.2)) then
      ((if v ∈ p.1 then (1 : ℝ) else 0) - (if v ∈ p.2 then 1 else 0)) *
        (m p.1 * m p.2)
    else 0
  have cancel (p : Finset V × Finset V) : R p + R (switch p) = 0 := by
    rcases p with ⟨X,Y⟩
    let C := cut (delta X Y)
    have guard : (u ∈ mix C X Y ∧ (u ∈ mix C Y X ∨ ¬ joined (delta X Y))) ↔
        (u ∈ X ∧ (u ∈ Y ∨ ¬ joined (delta X Y))) := by
      by_cases hj : joined (delta X Y)
      · by_cases h : u ∈ C <;> simp [mix, h, hj, and_comm]
      · have h : u ∈ C := hu _ hj
        simp [mix, h]
    have hvC : v ∉ C := hv _
    have vx : v ∈ mix C X Y ↔ v ∈ Y := by simp [mix, hvC]
    have vy : v ∈ mix C Y X ↔ v ∈ X := by simp [mix, hvC]
    change R (X,Y) + R (mix C X Y, mix C Y X) = 0
    simp only [R, hd]
    by_cases h : u ∈ X ∧ (u ∈ Y ∨ ¬ joined (delta X Y))
    · rw [if_pos h, if_pos (guard.mpr h), weight C X Y]
      by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;>
        simp [vx, vy, hx, hy] <;> ring
    · rw [if_neg h, if_neg (mt guard.mp h), add_zero]
  have zero : ∑ p ∈ D ×ˢ D, R p = 0 := by
    refine Finset.sum_involution (fun p _ => switch p) (fun p _ => cancel p) ?_ ?_ ?_
    · intro p _ hn he
      change switch p = p at he
      have h := cancel p
      rw [he] at h
      exact hn (by linarith)
    · rintro ⟨X,Y⟩ hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      let C := cut (delta X Y)
      change (mix C X Y, mix C Y X) ∈ D ×ˢ D
      refine Finset.mem_product.mpr ⟨independent C X Y hx hy (hc (delta X Y)),
        independent C Y X hy hx ?_⟩
      have hrev : delta Y X = delta X Y := Finset.union_comm _ _
      rw [hrev]
      exact hc (delta X Y)
    · rintro ⟨X,Y⟩ _
      simp only [switch, hd, twice]
  rw [Finset.sum_product] at zero
  apply sub_eq_zero.mp
  rw [mul_comm (Z ∅) (Z {u,v})]
  simp only [Z, Finset.sum_filter, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ zero
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  simp only [R, delta, Finset.empty_subset, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Finset.mem_sdiff, Finset.mem_union]
  by_cases hux : u ∈ X
  · by_cases huy : u ∈ Y <;> by_cases hvx : v ∈ X <;> by_cases hvy : v ∈ Y <;>
      by_cases hj : joined ((X \ Y) ∪ (Y \ X)) <;>
      simp [hux, huy, hvx, hvy, hj] <;> ring
  · simp [hux]
