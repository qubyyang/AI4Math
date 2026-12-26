import Mathlib

open Function
open scoped BigOperators

theorem Conjectures.Collatz.BasinCycleQuantile : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let good : ℕ → Prop := fun t => 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0; let cyc : ℕ → Prop := fun t => 0 < t ∧ ∃ k : ℕ, 0 < k ∧ Tn k t = t; (∀ t : ℕ, good t → (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X)) → ((∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M) ↔ (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, cyc t → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → δ * X ≤ F t X)))) := by
  classical
  intro T Tn cnt R F good cyc hDensity
  have hIter (n x : ℕ) : Tn n x = (T^[n]) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact congrArg T ih
  have hAdd (m n x : ℕ) : Tn (m + n) x = Tn m (Tn n x) := by
    simp only [hIter, Function.iterate_add_apply]
  have hMod {a p : ℕ} (hp : Tn p a = a) (n : ℕ) :
      Tn (n % p) a = Tn n a := by
    have h : Function.IsPeriodicPt T p a := (hIter p a).symm.trans hp
    simpa only [hIter] using h.iterate_mod_apply n
  have hRefl (a : ℕ) : R a a := ⟨0, rfl⟩
  have hTrans {a b c : ℕ} (hab : R a b) (hbc : R b c) : R a c := by
    obtain ⟨m, hm⟩ := hab
    obtain ⟨n, hn⟩ := hbc
    exact ⟨n + m, by rw [hAdd, hm, hn]⟩
  have hBack {a b : ℕ} (ha : cyc a) (hab : R a b) : R b a := by
    obtain ⟨_, p, hp, he⟩ := ha
    obtain ⟨n, hn⟩ := hab
    have hb : Tn (n % p) a = b := (hMod he n).trans hn
    refine ⟨p - n % p, ?_⟩
    rw [← hb, ← hAdd, Nat.sub_add_cancel (Nat.mod_lt n hp).le, he]
  have hCompare {x a b : ℕ} (ha : R x a) (hb : R x b) : R a b ∨ R b a := by
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    rcases le_total m n with h | h
    · exact Or.inl ⟨n - m, by rw [← hm, ← hAdd, Nat.sub_add_cancel h, hn]⟩
    · exact Or.inr ⟨m - n, by rw [← hn, ← hAdd, Nat.sub_add_cancel h, hm]⟩
  have hPosStep (x : ℕ) (hx : 0 < x) : 0 < T x := by
    change 0 < (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    split <;> omega
  have hPosIter (n x : ℕ) (hx : 0 < x) : 0 < Tn n x := by
    induction n with
    | zero => exact hx
    | succ n ih => exact hPosStep _ ih
  have hCycReach {a b : ℕ} (ha : cyc a) (hab : R a b) : cyc b := by
    obtain ⟨ha, p, hp, he⟩ := ha
    obtain ⟨n, rfl⟩ := hab
    refine ⟨hPosIter n a ha, p, hp, ?_⟩
    rw [← hAdd, Nat.add_comm p n, hAdd, he]
  have hThreeStep (x : ℕ) (hx : x % 2 ≠ 0 ∨ x % 3 ≠ 0) : T x % 3 ≠ 0 := by
    change (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) % 3 ≠ 0
    by_cases he : x % 2 = 0
    · rw [if_pos he]
      have hdiv : 2 * (x / 2) = x := by omega
      have hthree : x % 3 ≠ 0 := hx.resolve_left (fun h => h he)
      omega
    · rw [if_neg he]
      have hdiv : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      omega
  have hThreeIter (n x : ℕ) (hx : x % 3 ≠ 0) : Tn n x % 3 ≠ 0 := by
    induction n with
    | zero => exact hx
    | succ n ih => exact hThreeStep _ (Or.inr ih)

  let reachable (t : ℕ) : ∃ u, R t u := ⟨t, hRefl t⟩
  let rep (t : ℕ) : ℕ := Nat.find (reachable t)
  have hRep (t : ℕ) : R t (rep t) := Nat.find_spec (reachable t)
  have hMin {t u : ℕ} (hu : R t u) : rep t ≤ u := Nat.find_min' (reachable t) hu
  have hRepEq {a b : ℕ} (hab : R a b) (hba : R b a) : rep a = rep b :=
    le_antisymm (hMin (hTrans hab (hRep b))) (hMin (hTrans hba (hRep a)))
  have hRepGood (t : ℕ) (ht : cyc t) : good (rep t) := by
    have hcy := hCycReach ht (hRep t)
    have hpos := hcy.1
    have hstep : R (rep t) (T (rep t)) := ⟨1, rfl⟩
    have hodd : rep t % 2 = 1 := by
      by_contra hn
      have he : rep t % 2 = 0 := by omega
      have hlt : T (rep t) < rep t := by
        change (if rep t % 2 = 0 then rep t / 2 else (3 * rep t + 1) / 2) < rep t
        rw [if_pos he]
        omega
      exact (not_lt_of_ge (hMin (hTrans (hRep t) hstep))) hlt
    obtain ⟨n, hn⟩ := hBack hcy hstep
    have hthree : T (rep t) % 3 ≠ 0 := hThreeStep _ (Or.inl (by omega))
    simpa only [hn] using (show 0 < rep t ∧ rep t % 2 = 1 ∧ Tn n (T (rep t)) % 3 ≠ 0 from
      ⟨hpos, hodd, hThreeIter n _ hthree⟩)

  let visitors (X t : ℕ) : Finset ℕ :=
    @Finset.filter ℕ (fun i => R (i + 1) t) (fun i => Classical.propDecidable (R (i + 1) t))
      (Finset.range X)
  have hCount (t X : ℕ) : F t X = ((visitors X t).card : ℝ) := rfl
  have hSameCount {a b : ℕ} (hab : R a b) (hba : R b a) (X : ℕ) : F a X = F b X := by
    have he : visitors X a = visitors X b :=
      Finset.filter_congr (fun _ _ => ⟨fun h => hTrans h hab, fun h => hTrans h hba⟩)
    rw [hCount, hCount, he]

  constructor
  · rintro ⟨M, hM⟩
    have hEach (t : ℕ) (ht : cyc t) :
        ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → c * X ≤ F t X := by
      obtain ⟨c, hc, N, hN⟩ := hDensity (rep t) (hRepGood t ht)
      refine ⟨c, hc, N, fun X hX => ?_⟩
      rw [hSameCount (hRep t) (hBack ht (hRep t)) X]
      exact hN X hX
    have hUniform (m : ℕ) : ∃ d : ℝ, 0 < d ∧ ∀ t : ℕ, t ≤ m → cyc t →
        ∃ N : ℕ, ∀ X : ℕ, N ≤ X → d * X ≤ F t X := by
      induction m with
      | zero =>
          refine ⟨1, zero_lt_one, fun t ht hcy => False.elim ?_⟩
          exact (not_lt_of_ge ht) hcy.1
      | succ m ih =>
          obtain ⟨d, hd, hprev⟩ := ih
          by_cases hm : cyc (m + 1)
          · obtain ⟨c, hc, N, hN⟩ := hEach _ hm
            refine ⟨min d c, lt_min hd hc, fun t ht hcy => ?_⟩
            by_cases hle : t ≤ m
            · obtain ⟨K, hK⟩ := hprev t hle hcy
              exact ⟨K, fun X hX => (mul_le_mul_of_nonneg_right (min_le_left d c)
                (Nat.cast_nonneg X)).trans (hK X hX)⟩
            · have he : t = m + 1 := by omega
              subst t
              exact ⟨N, fun X hX => (mul_le_mul_of_nonneg_right (min_le_right d c)
                (Nat.cast_nonneg X)).trans (hN X hX)⟩
          · refine ⟨d, hd, fun t ht hcy => hprev t ?_ hcy⟩
            by_contra hle
            have he : t = m + 1 := by omega
            exact hm (he ▸ hcy)
    obtain ⟨d, hd, hD⟩ := hUniform M
    refine ⟨d, hd, fun t ht => hD t ?_ ht⟩
    obtain ⟨hp, p, hp', he⟩ := ht
    exact hM t p hp hp' he
  · rintro ⟨δ, hδpos, hδ⟩
    let S : Set ℕ := {t | cyc t ∧ rep t = t}
    have hFinite : S.Finite := by
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      by_contra hInfinite
      obtain ⟨s, hs, hsCard⟩ := Set.Infinite.exists_subset_card_eq hInfinite n
      let cutoff (t : ℕ) : ℕ := if ht : cyc t then Classical.choose (hδ t ht) else 0
      -- Only the cutoffs for this finite selection enter the counting argument.
      let X := s.sup cutoff + 1
      have hX : 0 < (X : ℝ) := by exact_mod_cast (Nat.succ_pos (s.sup cutoff))
      have hLower (t : ℕ) (ht : t ∈ s) : δ * (X : ℝ) ≤ F t X := by
        have hcy : cyc t := (show cyc t ∧ rep t = t from hs ht).1
        have hle : cutoff t ≤ X :=
          (Finset.le_sup (f := cutoff) ht).trans (Nat.le_succ _)
        have hcut : Classical.choose (hδ t hcy) ≤ X := by simpa [cutoff, hcy] using hle
        exact Classical.choose_spec (hδ t hcy) X hcut
      have hDisjoint : (s : Set ℕ).PairwiseDisjoint (visitors X) := by
        intro a ha b hb hab
        have haS : cyc a ∧ rep a = a := hs ha
        have hbS : cyc b ∧ rep b = b := hs hb
        refine Finset.disjoint_left.2 ?_
        intro i hi hj
        have hia : R (i + 1) a := (Finset.mem_filter.mp hi).2
        have hib : R (i + 1) b := (Finset.mem_filter.mp hj).2
        have he : rep a = rep b := by
          rcases hCompare hia hib with h | h
          · exact hRepEq h (hBack haS.1 h)
          · exact hRepEq (hBack hbS.1 h) h
        exact hab (haS.2.symm.trans (he.trans hbS.2))
      have hSubset : s.biUnion (visitors X) ⊆ Finset.range X := by
        intro i hi
        obtain ⟨t, _, hit⟩ := Finset.mem_biUnion.mp hi
        exact (Finset.mem_filter.mp hit).1
      have hCard : (∑ t ∈ s, (visitors X t).card) ≤ X := by
        rw [← Finset.card_biUnion hDisjoint]
        exact (Finset.card_le_card hSubset).trans_eq (Finset.card_range X)
      have hCast : ((∑ t ∈ s, (visitors X t).card : ℕ) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast hCard
      have hTotal : (s.card : ℝ) * δ * (X : ℝ) ≤ 1 * (X : ℝ) := calc
        (s.card : ℝ) * δ * (X : ℝ) = ∑ _t ∈ s, δ * (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ t ∈ s, F t X := Finset.sum_le_sum (fun ht_mem ht => hLower ht_mem ht)
        _ ≤ 1 * (X : ℝ) := by simpa only [hCount, Nat.cast_sum, one_mul] using hCast
      have hLe := le_of_mul_le_mul_right hTotal hX
      rw [hsCard] at hLe
      exact (not_lt_of_ge hLe) ((div_lt_iff₀ hδpos).mp hn)
    have hOrbit (t : ℕ) (ht : cyc t) : {x : ℕ | R t x}.Finite := by
      obtain ⟨_, p, hp, he⟩ := ht
      refine ((Finset.range p).image (fun k => Tn k t)).finite_toSet.subset ?_
      intro x hx
      obtain ⟨k, hk⟩ := (show R t x from hx)
      exact Finset.mem_image.mpr ⟨k % p, Finset.mem_range.mpr (Nat.mod_lt k hp),
        (hMod he k).trans hk⟩
    have hUnion : (⋃ t ∈ S, {x : ℕ | R t x}).Finite :=
      hFinite.biUnion (fun t ht => hOrbit t (show cyc t ∧ rep t = t from ht).1)
    have hPeriodic : {t : ℕ | cyc t}.Finite := by
      refine hUnion.subset ?_
      intro t ht
      change cyc t at ht
      have hforward := hRep t
      have hback := hBack ht hforward
      have hmem : rep t ∈ S := ⟨hCycReach ht hforward, (hRepEq hforward hback).symm⟩
      exact Set.mem_biUnion hmem hback
    obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range hPeriodic.toFinset
    refine ⟨M, fun x k hx hk he => ?_⟩
    have hmem : x ∈ hPeriodic.toFinset :=
      hPeriodic.mem_toFinset.mpr ⟨hx, k, hk, he⟩
    exact (Finset.mem_range.mp (hM hmem)).le
