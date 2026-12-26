import Mathlib

theorem Conjectures.Collatz.ArcLiftFiniteness : (by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let drop := fun (d : ℕ) (x a : ℕ → ℕ) =>
      path d x a ∧ (∀ i < d, x d < x i) ∧ 4 * x d ≤ x 0 ∧ x 0 ≤ 5 * x d ∧ 3 ≤ a 0;
    let bound := fun (Y : ℕ) =>
      ∀ (d : ℕ) (x a : ℕ → ℕ), drop d x a → Y ≤ x d →
        4 * 3 ^ d * (x d + d) ≤ x d * 2 ^ (∑ i ∈ Finset.range d, a i);
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    (∃ Y : ℕ, bound Y) → (∃ B : ℕ, ∀ x : ℕ, 0 < x →
      (∃ k : ℕ, 0 < k ∧ T^[k] x = x) → x ≤ B))) := by
  classical
  intro path drop bound T hbound
  obtain ⟨Y, hY⟩ := hbound
  have evenStep (n : ℕ) (h : n % 2 = 0) : n = 2 * T n := by
    simp only [T, ite_eq_left h]
    omega
  have oddStep (n : ℕ) (h : n % 2 = 1) : 3 * n + 1 = 2 * T n := by
    have hn : n % 2 ≠ 0 := by omega
    simp only [T, ite_eq_right hn]
    omega
  have stepPos (n : ℕ) (h : 0 < n) : 0 < T n := by
    by_cases he : n % 2 = 0
    · have := evenStep n he
      omega
    · have := oddStep n (by omega)
      omega
  have iterPos (n : ℕ) (hn : 0 < n) (i : ℕ) : 0 < T^[i] n := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact stepPos _ ih
  have splitPos : ∀ n : ℕ, 0 < n → ∃ e u : ℕ, u % 2 = 1 ∧ n = 2 ^ e * u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases he : n % 2 = 0
      · have hs := evenStep n he
        have hlt : T n < n := by omega
        obtain ⟨e, u, hu, hfac⟩ := ih (T n) hlt (stepPos n hn)
        refine ⟨e + 1, u, hu, ?_⟩
        rw [pow_succ', mul_assoc, ← hfac]
        exact hs
      · exact ⟨0, n, by omega, by simp⟩
  have split (n : ℕ) : ∃ e u : ℕ, u % 2 = 1 ∧ (0 < n → n = 2 ^ e * u) := by
    by_cases hn : 0 < n
    · obtain ⟨e, u, hu, he⟩ := splitPos n hn
      exact ⟨e, u, hu, fun _ => he⟩
    · exact ⟨0, 1, rfl, fun h => (hn h).elim⟩
  let E (n : ℕ) : ℕ := (split n).choose
  let O (n : ℕ) : ℕ := (split n).choose_spec.choose
  have oddO (n : ℕ) : O n % 2 = 1 := (split n).choose_spec.choose_spec.1
  have fac (n : ℕ) (hn : 0 < n) : n = 2 ^ E n * O n :=
    (split n).choose_spec.choose_spec.2 hn
  have unique : ∀ a b u v : ℕ, u % 2 = 1 → v % 2 = 1 →
      2 ^ a * u = 2 ^ b * v → a = b ∧ u = v := by
    intro a
    induction a with
    | zero =>
      intro b u v hu hv he
      cases b with
      | zero => exact ⟨rfl, by simpa only [pow_zero, one_mul] using he⟩
      | succ b =>
        simp only [pow_zero, one_mul, pow_succ', mul_assoc] at he
        omega
    | succ a ih =>
      intro b u v hu hv he
      cases b with
      | zero =>
        simp only [pow_zero, one_mul, pow_succ', mul_assoc] at he
        omega
      | succ b =>
        simp only [pow_succ', mul_assoc] at he
        have h : 2 ^ a * u = 2 ^ b * v := mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0) he
        obtain ⟨hab, huv⟩ := ih b u v hu hv h
        exact ⟨congrArg Nat.succ hab, huv⟩
  have oddPartOdd (n : ℕ) (hn : n % 2 = 1) : O n = n := by
    have he : 2 ^ E n * O n = 2 ^ (0 : ℕ) * n := by
      simpa only [pow_zero, one_mul] using (fac n (by omega)).symm
    exact (unique _ _ _ _ (oddO n) hn he).2
  have oddPartEven (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) : O (T n) = O n := by
    have h : n = 2 ^ (E (T n) + 1) * O (T n) := by
      rw [pow_succ', mul_assoc, ← fac (T n) (stepPos n hn)]
      exact evenStep n he
    exact (unique _ _ _ _ (oddO (T n)) (oddO n) (h.symm.trans (fac n hn))).2
  let U (n : ℕ) : ℕ := O (T n)
  let A (n : ℕ) : ℕ := E (T n) + 1
  have aPos (n : ℕ) : 0 < A n := Nat.succ_pos _
  have jump (n : ℕ) (hn : n % 2 = 1) : 2 ^ A n * U n = 3 * n + 1 := by
    change 2 ^ (E (T n) + 1) * O (T n) = _
    rw [pow_succ', mul_assoc, ← fac (T n) (stepPos n (by omega))]
    exact (oddStep n hn).symm
  have halve (v : ℕ) : T (2 * v) = v := by
    have hv : (2 * v) % 2 = 0 := by omega
    have := evenStep (2 * v) hv
    omega
  have dividePow (e v : ℕ) : T^[e] (2 ^ e * v) = v := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Function.iterate_succ_apply, pow_succ', mul_assoc, halve]
      exact ih
  have reachJump (n : ℕ) (hn : n % 2 = 1) : T^[A n] n = U n := by
    change T^[(E (T n)).succ] n = O (T n)
    rw [Function.iterate_succ_apply]
    exact (congrArg (T^[E (T n)]) (fac (T n) (stepPos n (by omega)))).trans
      (dividePow _ _)
  have orbitOdd (n : ℕ) (hn : n % 2 = 1) (i : ℕ) : (U^[i] n) % 2 = 1 := by
    cases i with
    | zero => exact hn
    | succ i =>
      rw [Function.iterate_succ_apply']
      exact oddO _
  have reachOrbit (n : ℕ) (hn : n % 2 = 1) (i : ℕ) : ∃ j : ℕ, T^[j] n = U^[i] n := by
    induction i with
    | zero => exact ⟨0, rfl⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := ih
      refine ⟨A (U^[i] n) + j, ?_⟩
      rw [Function.iterate_add_apply, hj, Function.iterate_succ_apply' U i n]
      exact reachJump _ (orbitOdd n hn i)
  have project (k n : ℕ) (hn : 0 < n) : ∃ j : ℕ, O (T^[k] n) = U^[j] (O n) := by
    induction k generalizing n with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih (T n) (stepPos n hn)
      by_cases he : n % 2 = 0
      · refine ⟨j, ?_⟩
        rw [Function.iterate_succ_apply, hj, oddPartEven n hn he]
      · have ho : n % 2 = 1 := by omega
        refine ⟨j + 1, ?_⟩
        rw [Function.iterate_succ_apply T k n, hj, Function.iterate_succ_apply U j (O n),
          oddPartOdd n ho] <;> rfl
  let F (n : ℕ) : ℚ := (3 * (n : ℚ) + 1) / (3 * (n : ℚ))
  let G (n : ℕ) : ℚ := ((n : ℚ) + 1) / (n : ℚ)
  have fPos (n : ℕ) (hn : 0 < (n : ℚ)) : 0 < F n := by
    dsimp only [F]
    positivity
  have fLt (n : ℕ) (hn : 0 < (n : ℚ)) : F n < G n := by
    dsimp only [F, G]
    apply (div_lt_div_iff₀ (by positivity) hn).2
    nlinarith
  have productBound (s : Finset ℕ) : ∀ m : ℕ, 0 < m → (∀ n ∈ s, m ≤ n) →
      (∏ n ∈ s, G n) ≤ ((m : ℚ) + (s.card : ℚ)) / (m : ℚ) := by
    refine Finset.induction_on_min s ?_ ?_
    · intro m hm _
      have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
      simp [hmQ.ne']
    · intro a s horder ih m hm hmin
      have ha : m ≤ a := hmin a (Finset.mem_insert_self a s)
      have han : a ∉ s := fun hs => (lt_irrefl a) (horder a hs)
      have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
      have haQ : 0 < (a : ℚ) := by exact_mod_cast (hm.trans_le ha)
      have hamQ : (m : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      have hg : G a ≤ G m := by
        dsimp only [G]
        apply (div_le_div_iff₀ haQ hmQ).2
        nlinarith
      have hrest := ih (m + 1) (by omega) (fun n hn => by have := horder n hn; omega)
      have hgpos : 0 ≤ G m := by dsimp only [G]; positivity
      have hp : 0 ≤ ∏ n ∈ s, G n := by
        apply Finset.prod_nonneg
        intro n hn
        have hnQ : 0 ≤ (n : ℚ) := by positivity
        dsimp only [G]
        positivity
      rw [Finset.prod_insert han, Finset.card_insert_of_notMem han]
      calc
        _ ≤ G m * (((↑(m + 1) : ℚ) + (s.card : ℚ)) / (↑(m + 1) : ℚ)) :=
          mul_le_mul hg hrest hp hgpos
        _ = _ := by
          simp only [G, Nat.cast_add, Nat.cast_one]
          have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
          field_simp [hmQ.ne', hm1] <;> ring
  let orbitMax (m : ℕ) : ℕ :=
    (Finset.range (Function.minimalPeriod T m)).sup (fun i => T^[i] m)
  refine ⟨(Finset.range Y).sup orbitMax, ?_⟩
  intro z hz hzper
  obtain ⟨k, hk, hzret⟩ := hzper
  have hzper' : Function.IsPeriodicPt T k z := hzret
  have hex : ∃ n : ℕ, ∃ j : ℕ, T^[j] z = n := ⟨z, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨j, hj⟩ : ∃ j : ℕ, T^[j] z = m := Nat.find_spec hex
  have hm : 0 < m := hj ▸ iterPos z hz j
  have least (i : ℕ) : m ≤ T^[i] m := by
    have h : m ≤ T^[i + j] z := Nat.find_min' hex ⟨i + j, rfl⟩
    simpa only [Function.iterate_add_apply, hj] using h
  have hmo : m % 2 = 1 := by
    have h := least 1
    rw [Function.iterate_one] at h
    by_contra hn
    have he := evenStep m (by omega)
    omega
  have hmper : Function.IsPeriodicPt T k m := hj ▸ hzper'.apply_iterate j
  have hmret : T^[k] m = m := hmper
  obtain ⟨v, hv⟩ := project (k - 1) (T m) (stepPos m hm)
  have huper : Function.IsPeriodicPt U (v + 1) m := by
    change U^[v + 1] m = m
    rw [Function.iterate_succ_apply]
    change U^[v] (O (T m)) = m
    rw [← hv, ← Function.iterate_succ_apply T (k - 1) m,
      show (k - 1).succ = k by omega, hmret, oddPartOdd m hmo]
  let d := Function.minimalPeriod U m
  let w (i : ℕ) : ℕ := U^[i] m
  have hd : 0 < d := huper.minimalPeriod_pos (Nat.succ_pos _)
  have hdper : Function.IsPeriodicPt U d m := Function.isPeriodicPt_minimalPeriod U m
  have hw0 : w 0 = m := rfl
  have hwd : w d = m := hdper
  have hwNext (i : ℕ) : w (i + 1) = U (w i) := Function.iterate_succ_apply' U i m
  have hwOdd (i : ℕ) : w i % 2 = 1 := orbitOdd m hmo i
  have hwMin (i : ℕ) : m ≤ w i := by
    obtain ⟨s, hs⟩ := reachOrbit m hmo i
    change m ≤ U^[i] m
    rw [← hs]
    exact least s
  have hwInj {i l : ℕ} (hi : i < d) (hl : l < d) (h : w i = w l) : i = l :=
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hl).mp h
  have hwStrict (i : ℕ) (hi : 0 < i) (hid : i < d) : m < w i := by
    apply lt_of_le_of_ne (hwMin i)
    intro he
    have := hwInj hd hid (hw0.trans he)
    omega
  have hmY : m < Y := by
    by_contra hnY
    have hYm : Y ≤ m := by omega
    let L := 4 * m + 1
    have hLo : L % 2 = 1 := by dsimp only [L]; omega
    have hLm : m < L := by dsimp only [L]; omega
    have hLeq : 2 ^ (A m + 2) * U m = 3 * L + 1 := by
      calc
        _ = 4 * (2 ^ A m * U m) := by rw [pow_add]; norm_num <;> ring
        _ = _ := by rw [jump m hmo]; dsimp only [L]; ring
    have hLU : U L = U m :=
      (unique _ _ _ _ (oddO (T L)) (oddO (T m)) ((jump L hLo).trans hLeq.symm)).2
    have hLne (i : ℕ) : L ≠ w i := by
      intro he
      have hi : Function.IsPeriodicPt U d (w i) := hdper.apply_iterate i
      have hperL : Function.IsPeriodicPt U d L := he.symm ▸ hi
      have h : L = m := hperL.eq_of_apply_eq_same hdper hd hLU
      omega
    let p (i : ℕ) : ℕ := if i = 0 then L else w i
    let b (i : ℕ) : ℕ := A (w i) + (if i = 0 then 2 else 0)
    have hp0 : p 0 = L := if_pos rfl
    have hpne (i : ℕ) (hi : i ≠ 0) : p i = w i := if_neg hi
    have hpd : p d = m := (hpne d hd.ne').trans hwd
    have hb0 : b 0 = A m + 2 :=
      congrArg₂ Nat.add (congrArg A hw0)
        (if_pos (show (0 : ℕ) = 0 from rfl) :
          (if (0 : ℕ) = 0 then (2 : ℕ) else 0) = 2)
    have hbne (i : ℕ) (hi : i ≠ 0) : b i = A (w i) := by
      change A (w i) + (if i = 0 then 2 else 0) = A (w i)
      rw [if_neg hi, Nat.add_zero]
    have hdrop : drop d p b := by
      refine ⟨⟨hd, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro i hi l hl he
        change i ≤ d at hi
        change l ≤ d at hl
        by_cases hi0 : i = 0
        · by_cases hl0 : l = 0
          · exact hi0.trans hl0.symm
          · rw [hi0, hp0, hpne l hl0] at he
            exact (hLne l he).elim
        · by_cases hl0 : l = 0
          · rw [hl0, hpne i hi0, hp0] at he
            exact (hLne i he.symm).elim
          · rw [hpne i hi0, hpne l hl0] at he
            by_cases hid : i = d
            · by_cases hld : l = d
              · exact hid.trans hld.symm
              · rw [hid] at he
                have h0l : w 0 = w l := hw0.trans (hwd.symm.trans he)
                exact (hl0 (hwInj hd (lt_of_le_of_ne hl hld) h0l).symm).elim
            · by_cases hld : l = d
              · rw [hld] at he
                have hi0' : w i = w 0 := he.trans (hwd.trans hw0.symm)
                exact (hi0 (hwInj (lt_of_le_of_ne hi hid) hd hi0')).elim
              · exact hwInj (lt_of_le_of_ne hi hid) (lt_of_le_of_ne hl hld) he
      · intro i _
        by_cases hi : i = 0
        · rw [hi, hp0]
          exact hLo
        · rw [hpne i hi]
          exact hwOdd i
      · intro i _
        rw [hpne (i + 1) (Nat.succ_ne_zero i), hwNext]
        by_cases hi0 : i = 0
        · subst i
          rw [hp0, hb0, hw0]
          exact ⟨by have := aPos m; omega, hLeq⟩
        · rw [hpne i hi0, hbne i hi0]
          exact ⟨aPos _, jump _ (hwOdd i)⟩
      · intro i hi
        rw [hpd]
        by_cases hi0 : i = 0
        · rw [hi0, hp0]
          exact hLm
        · rw [hpne i hi0]
          exact hwStrict i (Nat.pos_of_ne_zero hi0) hi
      · rw [hpd, hp0]
        dsimp only [L]
        omega
      · rw [hpd, hp0]
        dsimp only [L]
        omega
      · rw [hb0]
        have := aPos m
        omega
    let S := ∑ i ∈ Finset.range d, A (w i)
    have hsum : (∑ i ∈ Finset.range d, b i) = S + 2 := by
      change (∑ i ∈ Finset.range d, (A (w i) + (if i = 0 then 2 else 0))) = S + 2
      have hzero : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hzero]
    have hnat : 4 * 3 ^ d * (m + d) ≤ m * (2 ^ S * 4) := by
      have h := hY d p b hdrop (hpd.symm ▸ hYm)
      change 4 * 3 ^ d * (p d + d) ≤ p d * 2 ^ (∑ i ∈ Finset.range d, b i) at h
      rw [hpd, hsum, pow_add] at h
      exact h
    have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
    have hwPosQ (i : ℕ) : 0 < (w i : ℚ) := by exact_mod_cast (hm.trans_le (hwMin i))
    have rotated : (∏ i ∈ Finset.range d, (w (i + 1) : ℚ)) =
        ∏ i ∈ Finset.range d, (w i : ℚ) := by
      apply mul_right_cancel₀ hmQ.ne'
      calc
        _ = ∏ i ∈ Finset.range (d + 1), (w i : ℚ) := by
          simpa only [hw0] using (Finset.prod_range_succ' (fun i => (w i : ℚ)) d).symm
        _ = _ := by
          simpa only [hwd] using (Finset.prod_range_succ (fun i => (w i : ℚ)) d)
    have hcycle : (2 : ℚ) ^ S = 3 ^ d * ∏ i ∈ Finset.range d, F (w i) := by
      have hp : 0 < ∏ i ∈ Finset.range d, (w i : ℚ) := Finset.prod_pos fun i _ => hwPosQ i
      apply mul_right_cancel₀ hp.ne'
      calc
        _ = ∏ i ∈ Finset.range d, (2 : ℚ) ^ A (w i) * (w (i + 1) : ℚ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, rotated]
        _ = ∏ i ∈ Finset.range d, (3 * F (w i)) * (w i : ℚ) := by
          apply Finset.prod_congr rfl
          intro i _
          have h := jump (w i) (hwOdd i)
          rw [← hwNext i] at h
          have hQ : (2 : ℚ) ^ A (w i) * (w (i + 1) : ℚ) = 3 * (w i : ℚ) + 1 := by
            exact_mod_cast h
          rw [hQ]
          dsimp only [F]
          field_simp [(hwPosQ i).ne'] <;> ring
        _ = _ := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hinj : Set.InjOn w (↑(Finset.range d) : Set ℕ) := by
      intro i hi l hl he
      exact hwInj (Finset.mem_range.mp hi) (Finset.mem_range.mp hl) he
    let s := (Finset.range d).image w
    have hsCard : s.card = d := (Finset.card_image_of_injOn hinj).trans (Finset.card_range d)
    have hsMin (n : ℕ) (hn : n ∈ s) : m ≤ n := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      exact hwMin i
    have hG := productBound s m hm hsMin
    change (∏ n ∈ (Finset.range d).image w, G n) ≤ ((m : ℚ) + (s.card : ℚ)) / (m : ℚ) at hG
    rw [Finset.prod_image hinj, hsCard] at hG
    have hF : (∏ i ∈ Finset.range d, F (w i)) < ∏ i ∈ Finset.range d, G (w i) :=
      Finset.prod_lt_prod_of_nonempty₀ (fun i _ => fPos _ (hwPosQ i))
        (fun i _ => fLt _ (hwPosQ i)) ⟨0, Finset.mem_range.mpr hd⟩
    have hmul := (lt_div_iff₀ hmQ).mp (hF.trans_le hG)
    have hstrict : (m : ℚ) * ((2 : ℚ) ^ S * 4) < 4 * 3 ^ d * ((m : ℚ) + (d : ℚ)) := by
      calc
        _ = (4 * 3 ^ d) * ((∏ i ∈ Finset.range d, F (w i)) * (m : ℚ)) := by
          rw [hcycle]
          ring
        _ < _ := mul_lt_mul_of_pos_left hmul (by positivity)
    have hQ : (4 : ℚ) * 3 ^ d * ((m : ℚ) + (d : ℚ)) ≤ (m : ℚ) * (2 ^ S * 4) := by
      exact_mod_cast hnat
    exact (not_lt_of_ge hQ) hstrict
  let q := j % k
  have hq : q < k := Nat.mod_lt j hk
  have hqm : T^[q] z = m := (hzper'.iterate_mod_apply j).trans hj
  have hback : T^[k - q] m = z := by
    rw [← hqm, ← Function.iterate_add_apply, show k - q + q = k by omega, hzret]
  let r := (k - q) % Function.minimalPeriod T m
  have hr : r < Function.minimalPeriod T m := Nat.mod_lt _ (hmper.minimalPeriod_pos hk)
  have hrz : T^[r] m = z :=
    ((Function.isPeriodicPt_minimalPeriod T m).iterate_mod_apply (k - q)).trans hback
  have hzle : z ≤ orbitMax m := by
    rw [← hrz]
    exact Finset.le_sup (f := fun i : ℕ => T^[i] m) (Finset.mem_range.mpr hr)
  exact hzle.trans (Finset.le_sup (f := orbitMax) (Finset.mem_range.mpr hmY))
