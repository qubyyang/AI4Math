import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.TmGuardedGapReturn : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (v r : Bool) (s : Fin 18) => some (v,r,s)
    let step := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    let go := fun u w : Z => fun k : ℕ =>
      ∃ v : ℕ → Z, v 0=u ∧ v k=w ∧ ∀ i < k, step (v i)=some (v (i+1))
    let put := fun (t : ℤ → Bool) (x : ℤ) (b : Bool) (i : ℤ) =>
      if i=x then b else t i
    T 13 false=a true false 15 → T 15 false=a true true 16 →
    T 15 true=a false false 17 → T 16 true=a true true 16 →
    T 17 true=a true false 17 → T 17 false=a false false 9 →
    T 9 true=a true false 0 → T 0 true=a true true 10 →
    T 10 true=a false true 13 → T 9 false=a false true 3 →
    T 3 false=a false true 14 →
    ∀ k : ℕ, 0 < k →
    (∀ (g : ℤ) (t : ℤ → Bool), t g=false → t (g+1)=true →
      go (16,g,t) (15,g-1,put t g true) k) →
    ∀ (x : ℤ) (p q : ℕ), 2 ≤ p → 2 ≤ q →
    let e := p+q+2
    let pair := fun (i j : ℕ) (u : ℤ) =>
      decide (x ≤ u ∧ u ≤ x+i ∨ x+i+2 ≤ u ∧ u ≤ x+i+j+2)
    let t := pair p q
    let holes := fun g : ℤ => ((13,g,put (put t (g-1) false) g false) : Z)
    let cut : Z := (16,x+p+1,t)
    let out : Z := (14,x,pair (p-1) (q+1))
    go cut out (p+4+k) ∧
    (∀ h : ℕ, 1 ≤ h → h ≤ p →
      go (holes (x+h)) out (2*p+7+k-h)) ∧
    (∀ h : ℕ, 1 ≤ h → h ≤ q →
      go (holes (x+p+2+h)) (16,x+e+1,t) (q+3-h)) ∧
    (∀ j : ℕ, go (13,x+e+1,put (pair p (q+j+1)) (x+e+1) false)
      (14,x,pair (p+q) (j+1)) (e+2*q+12+k))) := by
  classical
  intro T
  dsimp only
  intro h13f h15f h15t h16t h17t h17f h9t h0t h10t h9f h3f
  intro k _hk hrep x p q hp hq
  let Z := Fin 18 × ℤ × (ℤ → Bool)
  let step : Z → Option Z := fun z =>
    (T z.1 (z.2.2 z.2.1)).map fun (v, r, s) =>
      (s, z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
  let go : Z → Z → ℕ → Prop := fun u w n =>
    ∃ v : ℕ → Z, v 0 = u ∧ v n = w ∧ ∀ i < n, step (v i) = some (v (i + 1))
  let put : (ℤ → Bool) → ℤ → Bool → ℤ → Bool := fun t pos b i =>
    if i = pos then b else t i
  have put_self : ∀ (t : ℤ → Bool) (pos : ℤ) (b : Bool), put t pos b pos = b := by
    intro t pos b; simp [put]
  have put_ne : ∀ (t : ℤ → Bool) (pos : ℤ) (b : Bool) (i : ℤ), i ≠ pos → put t pos b i = t i := by
    intro t pos b i hi; simp [put, hi]
  have put_same : ∀ (t : ℤ → Bool) (pos : ℤ) (b : Bool), t pos = b → put t pos b = t := by
    intro t pos b hb
    funext i
    by_cases hi : i = pos
    · subst hi; simp [put, hb]
    · simp [put, hi]
  have put_idem : ∀ (t : ℤ → Bool) (pos : ℤ) (b1 b2 : Bool),
      put (put t pos b1) pos b2 = put t pos b2 := by
    intro t pos b1 b2
    funext i
    by_cases hi : i = pos
    · subst hi; simp [put]
    · simp [put, hi]
  have go_zero : ∀ u : Z, go u u 0 := fun u =>
    ⟨fun _ => u, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have go_step : ∀ {u w : Z}, step u = some w → go u w 1 := fun {u w} h =>
    ⟨fun i => if i = 0 then u else w, rfl, rfl, fun i hi => by
      have : i = 0 := Nat.lt_one_iff.mp hi
      subst this; simpa using h⟩
  have go_trans : ∀ {u v w : Z} {m n : ℕ}, go u v m → go v w n → go u w (m + n) := by
    intro u v w m n ⟨f1, h10, h1m, hs1⟩ ⟨f2, h20, h2n, hs2⟩
    refine ⟨fun i => if i ≤ m then f1 i else f2 (i - m), ?_, ?_, ?_⟩
    · simp [h10]
    · by_cases hn : n = 0
      · subst hn; simp [h1m, ← h20, h2n]
      · have : ¬ (m + n ≤ m) := by omega
        simp [this, h2n]
    · intro i hi
      by_cases hlt : i < m
      · have hle1 : i ≤ m := Nat.le_of_lt hlt
        have hle2 : i + 1 ≤ m := Nat.succ_le_of_lt hlt
        simpa [hle1, hle2] using hs1 i hlt
      · by_cases heq : i = m
        · rw [heq]
          have hle1 : m ≤ m := Nat.le_refl m
          have hnot : ¬ (m + 1 ≤ m) := by omega
          simp only [hle1, ↓reduceIte, hnot, Nat.add_sub_cancel_left]
          rw [h1m, ← h20]
          exact hs2 0 (by omega)
        · have hnot1 : ¬ (i ≤ m) := by omega
          have hnot2 : ¬ (i + 1 ≤ m) := by omega
          simp only [hnot1, hnot2, ite_false]
          have hsub : i + 1 - m = (i - m) + 1 := by omega
          rw [hsub]
          exact hs2 (i - m) (by omega)
  have go_cast : ∀ {u w : Z} {m n : ℕ}, go u w m → m = n → go u w n := by
    intro u w m n h heq; subst heq; exact h
  have mk_step : ∀ (s s' : Fin 18) (pos : ℤ) (t' : ℤ → Bool) (v r : Bool),
      T s (t' pos) = some (v, r, s') →
      step (s, pos, t') = some (s', pos + (if r then 1 else -1 : ℤ), put t' pos v) := by
    intro s s' pos t' v r hT
    simp [step, hT, put]
  have step_write_same : ∀ (s s' : Fin 18) (pos pos' : ℤ) (t' : ℤ → Bool) (b r : Bool),
      t' pos = b → T s b = some (b, r, s') → pos + (if r then 1 else -1 : ℤ) = pos' →
      go (s, pos, t') (s', pos', t') 1 := by
    intro s s' pos pos' t' b r ht hT hpos
    apply go_step
    rw [mk_step s s' pos t' b r (by rw [ht]; exact hT), hpos, put_same t' pos b ht]
  have step_write_put : ∀ (s s' : Fin 18) (pos pos' : ℤ) (t' t'' : ℤ → Bool) (b v r : Bool),
      t' pos = b → T s b = some (v, r, s') → pos + (if r then 1 else -1 : ℤ) = pos' →
      put t' pos v = t'' →
      go (s, pos, t') (s', pos', t'') 1 := by
    intro s s' pos pos' t' t'' b v r ht hT hpos htp
    apply go_step
    rw [mk_step s s' pos t' v r (by rw [ht]; exact hT), hpos, htp]
  have sweep16 : ∀ (n : ℕ) (start : ℤ) (t' : ℤ → Bool),
      (∀ i : ℕ, i < n → t' (start + i) = true) →
      go (16, start, t') (16, start + n, t') n := by
    intro n
    induction n with
    | zero =>
      intro start t' _
      have : start + (0 : ℕ) = start := by omega
      rw [this]; exact go_zero _
    | succ n ih =>
      intro start t' htr
      have h1 : go (16, start, t') (16, start + 1, t') 1 :=
        step_write_same 16 16 start (start + 1) t' true true
          (by simpa using htr 0 (Nat.zero_lt_succ n)) h16t (by simp)
      have h2 : go (16, start + 1, t') (16, (start + 1) + n, t') n :=
        ih (start + 1) t' (fun i hi => by
          have := htr (i + 1) (Nat.succ_lt_succ hi)
          convert this using 2; omega)
      have hpos : (start + 1) + (n : ℤ) = start + (n + 1 : ℕ) := by omega
      exact go_cast (go_trans h1 (by rwa [hpos] at h2)) (by omega)
  have sweep17 : ∀ (n : ℕ) (start : ℤ) (t' : ℤ → Bool),
      (∀ i : ℕ, i < n → t' (start - i) = true) →
      go (17, start, t') (17, start - n, t') n := by
    intro n
    induction n with
    | zero =>
      intro start t' _
      have : start - (0 : ℕ) = start := by omega
      rw [this]; exact go_zero _
    | succ n ih =>
      intro start t' htr
      have h1 : go (17, start, t') (17, start - 1, t') 1 :=
        step_write_same 17 17 start (start - 1) t' true false
          (by simpa using htr 0 (Nat.zero_lt_succ n)) h17t (by simp; omega)
      have h2 : go (17, start - 1, t') (17, (start - 1) - n, t') n :=
        ih (start - 1) t' (fun i hi => by
          have := htr (i + 1) (Nat.succ_lt_succ hi)
          convert this using 2; omega)
      have hpos : (start - 1) - (n : ℤ) = start - (n + 1 : ℕ) := by omega
      exact go_cast (go_trans h1 (by rwa [hpos] at h2)) (by omega)
  have exit17 : ∀ (t' : ℤ → Bool),
      t' (x - 1) = false → t' (x - 2) = false →
      go (17, x - 1, t') (14, x, t') 3 := by
    intro t' hm1 hm2
    have s1 := step_write_same 17 9 (x - 1) (x - 2) t' false false hm1 h17f (by simp; omega)
    have s2 := step_write_same 9 3 (x - 2) (x - 1) t' false true hm2 h9f (by simp; omega)
    have s3 := step_write_same 3 14 (x - 1) x t' false true hm1 h3f (by simp)
    exact go_cast (go_trans (go_trans s1 s2) s3) (by omega)
  have heal13 : ∀ (t' : ℤ → Bool) (g : ℤ),
      t' g = true → t' (g - 1) = true →
      go (13, g, put (put t' (g - 1) false) g false) (16, g, t') 2 := by
    intro t' g h1 h2
    have s1 : go (13, g, put (put t' (g - 1) false) g false)
        (15, g - 1, put (put t' (g - 1) false) g true) 1 :=
      step_write_put 13 15 g (g - 1) _ _ false true false
        (put_self _ _ _) h13f (by simp; omega) (put_idem _ _ _ _)
    have s2 : go (15, g - 1, put (put t' (g - 1) false) g true) (16, g, t') 1 := by
      apply step_write_put 15 16 (g - 1) g _ _ false true true
      · rw [put_ne _ _ _ _ (by omega), put_self]
      · exact h15f
      · simp
      · funext i
        by_cases hi1 : i = g - 1
        · subst hi1; simp [put, h2]
        · by_cases hi2 : i = g
          · subst hi2; simp [put, h1]
          · simp [put, hi1, hi2]
    exact go_cast (go_trans s1 s2) (by omega)
  let e := p + q + 2
  have he : e = p + q + 2 := rfl
  let pair : ℕ → ℕ → ℤ → Bool := fun i j u =>
    decide (x ≤ u ∧ u ≤ x + i ∨ x + i + 2 ≤ u ∧ u ≤ x + i + j + 2)
  let t := pair p q
  have pair_true_iff : ∀ (i j : ℕ) (u : ℤ),
      pair i j u = true ↔ (x ≤ u ∧ u ≤ x + i ∨ x + i + 2 ≤ u ∧ u ≤ x + i + j + 2) := by
    intro i j u; simp [pair]
  have pair_false_iff : ∀ (i j : ℕ) (u : ℤ),
      pair i j u = false ↔ ¬ (x ≤ u ∧ u ≤ x + i ∨ x + i + 2 ≤ u ∧ u ≤ x + i + j + 2) := by
    intro i j u; simp [pair]
  have hconj1 : go (16, x + p + 1, t) (14, x, pair (p - 1) (q + 1)) (p + 4 + k) := by
    have hrep1 : go (16, x + p + 1, t) (15, x + p + 1 - 1, put t (x + p + 1) true) k :=
      hrep (x + p + 1) t
        ((pair_false_iff p q (x + p + 1)).mpr (by omega))
        ((pair_true_iff p q (x + p + 1 + 1)).mpr (by omega))
    have hpos1 : x + p + 1 - 1 = x + p := by omega
    rw [hpos1] at hrep1
    let tp := pair (p - 1) (q + 1)
    have hstep15 : go (15, x + p, put t (x + p + 1) true) (17, x + p - 1, tp) 1 := by
      apply step_write_put 15 17 (x + p) (x + p - 1) _ tp true false false
      · rw [put_ne _ _ _ _ (by omega)]
        exact (pair_true_iff p q (x + p)).mpr (by omega)
      · exact h15t
      · simp; omega
      · funext i
        by_cases hi1 : i = x + p
        · subst hi1
          simp only [put, ite_true]
          symm
          exact (pair_false_iff (p - 1) (q + 1) (x + p)).mpr (by omega)
        · by_cases hi2 : i = x + p + 1
          · subst hi2
            simp only [put, hi1, ite_false, ite_true]
            symm
            exact (pair_true_iff (p - 1) (q + 1) (x + p + 1)).mpr (by omega)
          · simp only [put, hi1, hi2, ite_false]
            exact Bool.eq_iff_iff.mpr <| by
              rw [pair_true_iff, pair_true_iff]; omega
    have hsw : go (17, x + p - 1, tp) (17, (x + p - 1) - p, tp) p :=
      sweep17 p (x + p - 1) tp (fun i hi =>
        (pair_true_iff (p - 1) (q + 1) (x + p - 1 - i)).mpr (by omega))
    have hpos2 : (x + p - 1) - (p : ℤ) = x - 1 := by omega
    rw [hpos2] at hsw
    have hex := exit17 tp
      ((pair_false_iff (p - 1) (q + 1) (x - 1)).mpr (by omega))
      ((pair_false_iff (p - 1) (q + 1) (x - 2)).mpr (by omega))
    exact go_cast (go_trans (go_trans (go_trans hrep1 hstep15) hsw) hex) (by omega)
  refine ⟨hconj1, ?_, ?_, ?_⟩
  · intro h hh1 hhp
    have hh := heal13 t (x + h)
      ((pair_true_iff p q (x + h)).mpr (by omega))
      ((pair_true_iff p q (x + h - 1)).mpr (by omega))
    have hsw : go (16, x + h, t) (16, x + h + (p + 1 - h : ℕ), t) (p + 1 - h) :=
      sweep16 (p + 1 - h) (x + h) t (fun i hi =>
        (pair_true_iff p q (x + h + i)).mpr (by omega))
    have hpos : x + h + (p + 1 - h : ℕ) = x + p + 1 := by omega
    rw [hpos] at hsw
    exact go_cast (go_trans (go_trans hh hsw) hconj1) (by omega)
  · intro h hh1 hhq
    have hh := heal13 t (x + p + 2 + h)
      ((pair_true_iff p q (x + p + 2 + h)).mpr (by omega))
      ((pair_true_iff p q (x + p + 2 + h - 1)).mpr (by omega))
    have hsw : go (16, x + p + 2 + h, t) (16, x + p + 2 + h + (q + 1 - h : ℕ), t) (q + 1 - h) :=
      sweep16 (q + 1 - h) (x + p + 2 + h) t (fun i hi =>
        (pair_true_iff p q (x + p + 2 + h + i)).mpr (by omega))
    have hpos : x + p + 2 + h + (q + 1 - h : ℕ) = x + e + 1 := by omega
    rw [hpos] at hsw
    exact go_cast (go_trans hh hsw) (by omega)
  · intro j
    let tb := pair p (q + j + 1)
    let tc := put tb (x + e) false
    let te := put tc (x + p + 1) true
    let tf := pair (p + q) (j + 1)
    have htb_e1 : tb (x + e + 1) = true := (pair_true_iff p (q + j + 1) (x + e + 1)).mpr (by omega)
    have htb_e : tb (x + e) = true := (pair_true_iff p (q + j + 1) (x + e)).mpr (by omega)
    have s1 : go (13, x + e + 1, put tb (x + e + 1) false) (15, x + e, tb) 1 := by
      apply step_write_put 13 15 (x + e + 1) (x + e) _ tb false true false
      · exact put_self _ _ _
      · exact h13f
      · simp
      · rw [put_idem, put_same _ _ _ htb_e1]
    have s2 : go (15, x + e, tb) (17, x + e - 1, tc) 1 :=
      step_write_put 15 17 (x + e) (x + e - 1) tb tc true false false htb_e h15t (by simp; omega) rfl
    have s3 : go (17, x + e - 1, tc) (17, (x + e - 1) - q, tc) q :=
      sweep17 q (x + e - 1) tc (fun i hi => by
        dsimp only [tc]; rw [put_ne _ _ _ _ (by omega)]
        exact (pair_true_iff p (q + j + 1) (x + e - 1 - i)).mpr (by omega))
    have hpos3 : (x + e - 1) - (q : ℤ) = x + p + 1 := by omega
    rw [hpos3] at s3
    have s4 : go (17, x + p + 1, tc) (9, x + p, tc) 1 :=
      step_write_same 17 9 (x + p + 1) (x + p) tc false false
        (by dsimp only [tc]; rw [put_ne _ _ _ _ (by omega)]; exact (pair_false_iff p (q + j + 1) (x + p + 1)).mpr (by omega))
        h17f (by simp)
    have s5 : go (9, x + p, tc) (0, x + p - 1, tc) 1 :=
      step_write_same 9 0 (x + p) (x + p - 1) tc true false
        (by dsimp only [tc]; rw [put_ne _ _ _ _ (by omega)]; exact (pair_true_iff p (q + j + 1) (x + p)).mpr (by omega))
        h9t (by simp; omega)
    have s6 : go (0, x + p - 1, tc) (10, x + p, tc) 1 :=
      step_write_same 0 10 (x + p - 1) (x + p) tc true true
        (by dsimp only [tc]; rw [put_ne _ _ _ _ (by omega)]; exact (pair_true_iff p (q + j + 1) (x + p - 1)).mpr (by omega))
        h0t (by simp)
    have s7 : go (10, x + p, tc) (13, x + p + 1, put (put te (x + p + 1 - 1) false) (x + p + 1) false) 1 := by
      apply step_write_put 10 13 (x + p) (x + p + 1) tc _ true false true
      · dsimp only [tc]; rw [put_ne _ _ _ _ (by omega)]
        exact (pair_true_iff p (q + j + 1) (x + p)).mpr (by omega)
      · exact h10t
      · simp
      · funext i
        by_cases hi1 : i = x + p + 1
        · subst hi1
          simp only [put, tc, te, ite_true]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact (pair_false_iff p (q + j + 1) (x + p + 1)).mpr (by omega)
        · by_cases hi2 : i = x + p
          · subst hi2
            simp [put, hi1]
          · simp [put, te, hi1, hi2]
    have s8 : go (13, x + p + 1, put (put te (x + p + 1 - 1) false) (x + p + 1) false) (16, x + p + 1, te) 2 :=
      heal13 te (x + p + 1)
        (put_self _ _ _)
        (by
          dsimp only [te, tc]
          rw [show x + p + 1 - 1 = x + p by omega, put_ne _ _ _ _ (by omega), put_ne _ _ _ _ (by omega)]
          exact (pair_true_iff p (q + j + 1) (x + p)).mpr (by omega))
    have s9 : go (16, x + p + 1, te) (16, x + p + 1 + (q + 1 : ℕ), te) (q + 1) :=
      sweep16 (q + 1) (x + p + 1) te (fun i hi => by
        by_cases hi0 : i = 0
        · subst hi0; simpa using put_self tc (x + p + 1) true
        · dsimp only [te, tc]; rw [put_ne _ _ _ _ (by omega), put_ne _ _ _ _ (by omega)]
          exact (pair_true_iff p (q + j + 1) (x + p + 1 + i)).mpr (by omega))
    have hpos9 : x + p + 1 + (q + 1 : ℕ) = x + e := by omega
    rw [hpos9] at s9
    have s10 : go (16, x + e, te) (15, x + e - 1, put te (x + e) true) k :=
      hrep (x + e) te
        (by dsimp only [te, tc]; rw [put_ne _ _ _ _ (by omega), put_self])
        (by dsimp only [te, tc]; rw [put_ne _ _ _ _ (by omega), put_ne _ _ _ _ (by omega)]; exact htb_e1)
    have s11 : go (15, x + e - 1, put te (x + e) true) (17, x + e - 2, tf) 1 := by
      apply step_write_put 15 17 (x + e - 1) (x + e - 2) _ tf true false false
      · dsimp only [te, tc]; rw [put_ne _ _ _ _ (by omega), put_ne _ _ _ _ (by omega), put_ne _ _ _ _ (by omega)]
        exact (pair_true_iff p (q + j + 1) (x + e - 1)).mpr (by omega)
      · exact h15t
      · simp; omega
      · funext i
        by_cases hi1 : i = x + e - 1
        · subst hi1
          simp only [put, ite_true]
          symm
          exact (pair_false_iff (p + q) (j + 1) (x + e - 1)).mpr (by omega)
        · by_cases hi2 : i = x + e
          · subst hi2
            simp only [put, hi1, ite_false, ite_true]
            symm
            exact (pair_true_iff (p + q) (j + 1) (x + e)).mpr (by omega)
          · by_cases hi3 : i = x + p + 1
            · subst hi3
              simp only [put, te, hi1, hi2, ite_false, ite_true]
              symm
              exact (pair_true_iff (p + q) (j + 1) (x + p + 1)).mpr (by omega)
            · simp only [put, te, tc, hi1, hi2, hi3, ite_false]
              exact Bool.eq_iff_iff.mpr <| by
                rw [pair_true_iff, pair_true_iff]; omega
    have s12 : go (17, x + e - 2, tf) (17, (x + e - 2) - (e - 1 : ℕ), tf) (e - 1) :=
      sweep17 (e - 1) (x + e - 2) tf (fun i hi =>
        (pair_true_iff (p + q) (j + 1) (x + e - 2 - i)).mpr (by omega))
    have hpos12 : (x + e - 2) - (e - 1 : ℕ) = x - 1 := by omega
    rw [hpos12] at s12
    have s13 := exit17 tf
      ((pair_false_iff (p + q) (j + 1) (x - 1)).mpr (by omega))
      ((pair_false_iff (p + q) (j + 1) (x - 2)).mpr (by omega))
    have hchain := go_trans (go_trans (go_trans (go_trans (go_trans (go_trans
      (go_trans (go_trans (go_trans (go_trans (go_trans (go_trans s1 s2) s3) s4) s5) s6) s7) s8) s9) s10) s11) s12) s13
    exact go_cast hchain (by omega)
