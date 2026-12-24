import Mathlib

theorem Conjectures.Erdos.Hgt2ThirdCluster : (∀ (E V : Type) [DecidableEq E] [DecidableEq V],
  ∀ (S : Finset E) (B : E → Finset V) (w : E → ℝ),
  let b := fun i j : E => if i = j ∨ ¬Disjoint (B i) (B j) then (1:ℝ) else 0
  let a := fun k : ℕ =>
    ∑ X ∈ S.powersetCard k, if (∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (B i) (B j))
      then ∏ i ∈ X, w i else 0
  2 * (a 1 ^ 3 - 3 * a 1 * a 2 + 3 * a 3) =
    ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, w i * w j * w k *
      (b i j * b i k + b i j * b j k + b i k * b j k - b i j * b i k * b j k)) := by
  intro E V instE instV S B w b a
  let c := fun i j => 1 - b i j
  let good := fun X : Finset E =>
    ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (B i) (B j)
  letI : DecidablePred good := fun X => inferInstanceAs
    (Decidable (∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (B i) (B j)))
  let F := fun (u : E → ℝ) (X : Finset E) => if good X then ∏ j ∈ X, u j else 0
  let A := fun (u : E → ℝ) (n : ℕ) => ∑ X ∈ S.powersetCard n, F u X
  have step (u : E → ℝ) (i : E) (X : Finset E) :
      (if i ∉ X then F u (insert i X) else 0) =
        u i * F (fun j => u j * c i j) X := by
    have zero (j : E) (hj : j ∈ X) (hc : c i j = 0) :
        F (fun t => u t * c i t) X = 0 := by
      unfold F
      split
      · exact Finset.prod_eq_zero hj (by simp [hc])
      · rfl
    by_cases hi : i ∈ X
    · rw [ite_eq_right (not_not.mpr hi), zero i hi (by simp [c, b]), mul_zero]
    rw [ite_eq_left hi]
    by_cases hd : ∀ j ∈ X, Disjoint (B i) (B j)
    · have hg : good (insert i X) ↔ good X := by
        constructor
        · intro h x hx y hy
          exact h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
        · intro h x hx y hy hne
          rcases Finset.mem_insert.mp hx with hx | hx <;>
            rcases Finset.mem_insert.mp hy with hy | hy
          · exact (hne (hx.trans hy.symm)).elim
          · subst x
            exact hd y hy
          · subst y
            exact (hd x hx).symm
          · exact h x hx y hy hne
      have hp : (∏ j ∈ X, u j * c i j) = ∏ j ∈ X, u j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
        simp [c, b, hij, hd j hj]
      simp only [F, hg, Finset.prod_insert hi, hp, mul_ite, mul_zero]
    · push Not at hd
      obtain ⟨j, hj, hbad⟩ := hd
      have hg : ¬good (insert i X) := fun h =>
        hbad (h i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun e => hi (e.symm ▸ hj)))
      rw [zero j hj (by simp [c, b, hbad]), mul_zero]
      exact ite_eq_right hg
  -- Mark a member and absorb its compatibility into the remaining weights.
  have mark (u : E → ℝ) (n : ℕ) :
      ((n : ℝ) + 1) * A u (n + 1) =
        ∑ i ∈ S, u i * A (fun j => u j * c i j) n := by
    calc
      _ = ∑ X ∈ S.powersetCard (n + 1), ∑ i ∈ S, if i ∈ X then F u X else 0 := by
        unfold A
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X hX => ?_
        obtain ⟨hs, hn⟩ := Finset.mem_powersetCard.mp hX
        have he : S.filter (fun i => i ∈ X) = X := by
          ext i
          rw [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨hs h, h⟩⟩
        rw [← Finset.sum_filter, he, Finset.sum_const, hn, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        unfold A
        rw [Finset.mul_sum]
        simp_rw [← step u i]
        conv_lhs => rw [← Finset.sum_filter]
        conv_rhs => rw [← Finset.sum_filter]
        refine Finset.sum_bij' (fun X _ => X.erase i) (fun X _ => insert i X)
          ?_ ?_ ?_ ?_ ?_
        · intro X hX
          obtain ⟨hcard, hx⟩ := Finset.mem_filter.mp hX
          obtain ⟨hs, hn⟩ := Finset.mem_powersetCard.mp hcard
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨(Finset.erase_subset i X).trans hs, by rw [Finset.card_erase_of_mem hx, hn,
              Nat.add_sub_cancel]⟩, Finset.notMem_erase _ _⟩
        · intro X hX
          obtain ⟨hcard, hx⟩ := Finset.mem_filter.mp hX
          obtain ⟨hs, hn⟩ := Finset.mem_powersetCard.mp hcard
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset hi hs, by rw [Finset.card_insert_of_notMem hx, hn]⟩,
            Finset.mem_insert_self _ _⟩
        · intro X hX
          exact Finset.insert_erase (Finset.mem_filter.mp hX).2
        · intro X hX
          have hx : i ∉ X := (Finset.mem_filter.mp hX).2
          exact Finset.erase_insert hx
        · intro X hX
          exact congrArg (F u) (Finset.insert_erase (Finset.mem_filter.mp hX).2).symm
  have one (u : E → ℝ) : A u 1 = ∑ i ∈ S, u i := by
    simp [A, F, good, Finset.powersetCard_one, Finset.sum_map]
  have two (u : E → ℝ) :
      2 * A u 2 = ∑ i ∈ S, u i * (∑ j ∈ S, u j * c i j) := by
    have h := mark u 1
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at h
    simp_rw [one] at h
    exact h
  have three : 6 * A w 3 = ∑ i ∈ S, w i * (∑ j ∈ S, w j * c i j *
      (∑ k ∈ S, w k * c i k * c j k)) := by
    have h := mark w 2
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_assoc, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm (2 : ℝ) (w i), two]
  change 2 * (A w 1 ^ 3 - 3 * A w 1 * A w 2 + 3 * A w 3) = _
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
        (w i * (w j * w k) + w i * (w j * w k)
          - w i * (w j * c i j) * w k
          - w i * (w k * c i k) * w j
          - w i * (w j * (w k * c j k))
          + w i * (w j * c i j * (w k * c i k * c j k))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← three, ← two w, one w]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      unfold c
      ring
