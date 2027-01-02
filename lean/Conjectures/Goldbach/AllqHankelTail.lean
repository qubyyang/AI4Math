import Mathlib

theorem Conjectures.Goldbach.AllqHankelTail : (∀ (K : Type) [Field K] [Fintype K] , ∀ (s : ℕ → K) (l h r : ℕ), r < min l h → (Matrix.of (fun (i : Fin l) (j : Fin h) => s (i.val + j.val))).rank ≤ r → ∃ e ≤ r, ∃ c : Fin e → K, ∀ j : ℕ, j + e < l + h - 1 - (r - e) → s (j+e) = ∑ i : Fin e, c i * s (j+i.val)) := by
  classical
  intro K _ _ s l h r hr hrank
  have hl : r < l := lt_of_lt_of_le hr (min_le_left _ _)
  have hh : r < h := lt_of_lt_of_le hr (min_le_right _ _)
  let A : Matrix (Fin l) (Fin h) K := Matrix.of fun i j => s (i.val + j.val)
  let V := Submodule.span K (Set.range A.col)
  let C (j : ℕ) (i : Fin l) := s (i.val + j)
  have hC (j : ℕ) (hj : j < h) : C j ∈ V :=
    Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hV : Module.finrank K V ≤ r := by
    change A.rank ≤ r at hrank
    rw [Matrix.rank_eq_finrank_span_cols] at hrank
    exact hrank
  have card_le {ι : Type} [Fintype ι] (v : ι → Fin l → K)
      (hv : ∀ i, v i ∈ V) (hi : LinearIndependent K v) :
      Fintype.card ι ≤ r := by
    rw [← finrank_span_eq_card hi]
    exact (Submodule.finrank_mono (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hv i))).trans hV
  let P (n : ℕ) := ¬ LinearIndependent K (fun i : Fin (n + 1) => C i.val)
  have hp : P r := by
    intro hi
    have hb := card_le (fun i : Fin (r + 1) => C i.val)
      (fun i => hC _ (by have := i.isLt; omega)) hi
    rw [Fintype.card_fin] at hb
    omega
  let e := Nat.find (show ∃ n, P n from ⟨r, hp⟩)
  have he : e ≤ r := Nat.find_min' (show ∃ n, P n from ⟨r, hp⟩) hp
  have hdep : P e := Nat.find_spec (show ∃ n, P n from ⟨r, hp⟩)
  have hind : LinearIndependent K (fun i : Fin e => C i.val) := by
    by_cases hz : e = 0
    · rw [hz]
      exact Fintype.linearIndependent_iff.mpr (fun _ _ i => Fin.elim0 i)
    · have hlt : e - 1 < e := by omega
      have hn : ¬ P (e - 1) :=
        Nat.find_min (show ∃ n, P n from ⟨r, hp⟩) hlt
      have hi : LinearIndependent K (fun i : Fin (e - 1 + 1) => C i.val) :=
        not_not.mp hn
      rwa [show e - 1 + 1 = e by omega] at hi
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  rw [Fin.sum_univ_castSucc] at hg
  have hg' : (∑ j : Fin e, g j.castSucc • C j.val) + g (Fin.last e) • C e = 0 := hg
  have hg0 : g (Fin.last e) ≠ 0 := by
    intro hz
    have hsum : ∑ j : Fin e, g j.castSucc • C j.val = 0 := by
      simpa [hz] using hg'
    have hall := Fintype.linearIndependent_iff.mp hind _ hsum
    apply hi
    exact Fin.lastCases (motive := fun j => g j = 0) hz hall i
  let c (i : Fin e) := (-(g (Fin.last e)))⁻¹ * g i.castSucc
  let D (n : ℕ) := s (n + e) - ∑ i : Fin e, c i * s (n + i.val)
  have hrec (n : ℕ) (hn : n < l) :
      s (n + e) = ∑ i : Fin e, c i * s (n + i.val) := by
    have hx := congrFun hg' ⟨n, hn⟩
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, C] at hx
    have hs : (∑ i : Fin e, g i.castSucc * s (n + i.val)) =
        -(g (Fin.last e)) * s (n + e) := by linear_combination hx
    symm
    calc
      (∑ i : Fin e, c i * s (n + i.val)) =
          (-(g (Fin.last e)))⁻¹ * (∑ i : Fin e, g i.castSucc * s (n + i.val)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            simp only [c, mul_assoc]
      _ = s (n + e) := by
        rw [hs, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hg0), one_mul]
  refine ⟨e, he, c, ?_⟩
  intro j hj
  suffices hDj : D j = 0 by exact sub_eq_zero.mp hDj
  by_contra hj0
  have hex : ∃ n, D n ≠ 0 := ⟨j, hj0⟩
  let n := Nat.find hex
  have hn0 : D n ≠ 0 := Nat.find_spec hex
  have hnle : n ≤ j := Nat.find_min' hex hj0
  have hz (t : ℕ) (ht : t < n) : D t = 0 := not_not.mp (Nat.find_min hex ht)
  have hnl : l ≤ n := by
    by_contra! ht
    exact hn0 (sub_eq_zero.mpr (hrec n ht))
  let a := n + 1 - l
  let k := r - e + 1
  have ha : a + l = n + 1 := by dsimp [a]; omega
  have hb (q : Fin k) : a + q.val + e < h := by
    have hq := q.isLt
    dsimp [k] at hq
    omega
  let W (q : Fin k) (t : Fin l) := D (t.val + (a + q.val))
  have hW (q : Fin k) : W q ∈ V := by
    have hw : W q = C (a + q.val + e) -
        ∑ i : Fin e, c i • C (a + q.val + i.val) := by
      funext t
      simp only [W, D, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, C, Nat.add_assoc]
    rw [hw]
    refine V.sub_mem (hC _ (hb q)) (Submodule.sum_mem V fun i _ => ?_)
    exact V.smul_mem _ (hC _ (by have := i.isLt; have := hb q; omega))
  let v : Fin e ⊕ Fin k → Fin l → K :=
    Sum.elim (fun i => C i.val) W
  have hv : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro b hsum
    let B (t : ℕ) := ∑ i : Fin e, b (Sum.inl i) * s (t + i.val)
    have hrow (t : ℕ) (ht : t < l) :
        B t + ∑ q : Fin k, b (Sum.inr q) * D (t + (a + q.val)) = 0 := by
      have hx := congrFun hsum (⟨t, ht⟩ : Fin l)
      simpa only [Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, C, W, B] using hx
    have hB (t : ℕ) (ht : t < l) : B t = 0 := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        by_cases hte : t < e
        · have hzero : (∑ q : Fin k, b (Sum.inr q) * D (t + (a + q.val))) = 0 := by
            apply Finset.sum_eq_zero
            intro q _
            have hq := q.isLt
            dsimp [k] at hq
            rw [hz _ (by omega), mul_zero]
          simpa [hzero] using hrow t ht
        · have hshift (i : Fin e) : t - e + i.val < t := by
            have := i.isLt
            omega
          calc
            B t = ∑ i : Fin e, b (Sum.inl i) *
                (∑ u : Fin e, c u * s ((t - e + i.val) + u.val)) := by
              unfold B
              apply Finset.sum_congr rfl
              intro i _
              have hstep := hrec (t - e + i.val) (lt_trans (hshift i) ht)
              rw [show t - e + i.val + e = t + i.val by omega] at hstep
              exact congrArg (fun x => b (Sum.inl i) * x) hstep
            _ = ∑ u : Fin e, c u * B (t - e + u.val) := by
              simp only [B, Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro u _
              apply Finset.sum_congr rfl
              intro i _
              rw [show t - e + i.val + u.val = t - e + u.val + i.val by omega]
              ring
            _ = 0 := by
              apply Finset.sum_eq_zero
              intro u _
              rw [ih _ (hshift u) (lt_trans (hshift u) ht), mul_zero]
    have hleft : ∀ i : Fin e, b (Sum.inl i) = 0 := by
      apply Fintype.linearIndependent_iff.mp hind (fun i => b (Sum.inl i))
      funext t
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, C, B]
        using hB t.val t.isLt
    have hright : ∀ m : ℕ, ∀ q : Fin k, k - 1 - q.val = m → b (Sum.inr q) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro q hmq
        have hq := q.isLt
        have hq' : q.val < r - e + 1 := hq
        let t := n - (a + q.val)
        have ht : t < l := by dsimp [t]; omega
        have htq : t + (a + q.val) = n := by dsimp [t]; omega
        have hx := hrow t ht
        have hsingle :
            (∑ p : Fin k, b (Sum.inr p) * D (t + (a + p.val))) =
              b (Sum.inr q) * D (t + (a + q.val)) := by
          apply Finset.sum_eq_single q
          · intro p _ hpq
            have hne : p.val ≠ q.val := fun hp => hpq (Fin.ext hp)
            rcases lt_or_gt_of_ne hne with hp | hp
            · rw [hz _ (by omega), mul_zero]
            · have hp' := p.isLt
              have hlt : k - 1 - p.val < m := by omega
              rw [ih _ hlt p rfl, zero_mul]
          · simp
        rw [hB t ht, zero_add, hsingle, htq] at hx
        exact (mul_eq_zero.mp hx).resolve_right hn0
    intro z
    cases z with
    | inl i => exact hleft i
    | inr q => exact hright _ q rfl
  have hcard := card_le v (fun z => by
    cases z with
    | inl i => exact hC _ (by have := i.isLt; omega)
    | inr q => exact hW q) hv
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  dsimp [k] at hcard
  omega
