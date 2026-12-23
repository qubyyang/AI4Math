import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.TmSingleGuardTrial : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)) (r b : Bool),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let act := fun (w u : Bool) (s : Fin 18) => some (w,u,s)
    let step := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (w,u,s) =>
        (s,z.2.1 + (if u then 1 else -1 : ℤ),fun j => if j=z.2.1 then w else z.2.2 j)
    T 0 r=act true true 0 → T 0 (!r)=act true true 10 →
    T 1 b=act false true 1 → T 1 (!b)=act true false 12 →
    T 2 true=act true true 5 →
    T 5 false=act false false 12 → T 5 true=act false true 5 →
    T 6 false=act b false 6 → T 6 true=act (!r) false 7 →
    T 7 false=act r false 7 → T 7 true=act r false 8 →
    T 8 false=act false true 0 → T 8 true=act true true 11 →
    T 9 false=act false true 2 → T 10 b=act true true 13 →
    T 11 r=act false true 11 → T 11 (!r)=act true true 1 →
    T 12 false=act (!b) false 6 → T 12 true=act true false 9 →
    T 13 b=act false true 13 → T 13 (!b)=act false true 5 →
    ∀ (x : ℤ) (f : ℤ → Bool) (m d i : ℕ), i < m → 0 < d →
    f (x-1)=false → f (x+m+d+1)=false →
    let u := fun t : ℕ => d-1-t % d
    let band := fun (h t a : ℕ) (j : ℤ) =>
      if x ≤ j ∧ j ≤ x+m+d then
        decide (j < x+((h-t : ℕ) : ℤ) ∨ j=x+h ∨
          x+h+a+1+(if b then 1 else 0 : ℤ) ≤ j)
      else f j
    let start : Z := (6,x+m+u i,band m i (u i))
    let finish : Z := if d ∣ m then (10,x+m+1,band m 0 0)
      else (6,x+m+d-1,band (m+1) 0 (d-2))
    let price := (∑ t ∈ Finset.Ico i (m-1),
      (2*(t+u t)+7+(if u t=0 then d+4 else 0))) +
      u (m-1)+2*m+3+(if d ∣ m then 0 else d+2)
    ∃ v : ℕ → Z, v 0=start ∧ v price=finish ∧
      ∀ t < price, step (v t)=some (v (t+1)) ∧
        x-1 ≤ (v t).2.1 ∧ (v t).2.1 ≤ x+m+d+1 ∧
        ((v t).1=12 → (v t).2.2 (v t).2.1=true → (v t).2.2 ((v t).2.1-1)=false)) := by
  classical
  intro T r b Z act step h0r h0nr h1b h1nb h2t h5f h5t h6f h6t h7f h7t h8f h8t h9f h10b h11r h11nr h12f h12t h13b h13nb
    x f m d i hi hd hfx hfxr u band start finish price
  let ok : Z → Prop := fun z =>
    x - 1 ≤ z.2.1 ∧ z.2.1 ≤ x + m + d + 1 ∧
      (z.1 = 12 → z.2.2 z.2.1 = true → z.2.2 (z.2.1 - 1) = false)
  let Seg : Z → Z → ℕ → Prop := fun w₁ w₂ n =>
    ∃ v : ℕ → Z, v 0 = w₁ ∧ v n = w₂ ∧ ∀ t < n, step (v t) = some (v (t + 1)) ∧ ok (v t)
  have mkZ : ∀ {s₁ s₂ : Fin 18} {p₁ p₂ : ℤ} {t₁ t₂ : ℤ → Bool},
      s₁ = s₂ → p₁ = p₂ → (∀ j, t₁ j = t₂ j) → ((s₁, p₁, t₁) : Z) = (s₂, p₂, t₂) := by
    intro s₁ s₂ p₁ p₂ t₁ t₂ hs hp ht
    subst hs; subst hp
    have : t₁ = t₂ := funext ht
    subst this; rfl
  have seg0 : ∀ w, Seg w w 0 := fun w =>
    ⟨fun _ => w, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have seg1 : ∀ {w₁ w₂}, step w₁ = some w₂ → ok w₁ → Seg w₁ w₂ 1 := by
    intro w₁ w₂ hs hok
    refine ⟨fun t => if t = 0 then w₁ else w₂, rfl, by simp, ?_⟩
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simpa using And.intro hs hok
  have segApp : ∀ {w₁ w₂ w₃ n₁ n₂}, Seg w₁ w₂ n₁ → Seg w₂ w₃ n₂ → Seg w₁ w₃ (n₁ + n₂) := by
    intro w₁ w₂ w₃ n₁ n₂ ⟨v₁, hv10, hv1n, h1⟩ ⟨v₂, hv20, hv2n, h2⟩
    refine ⟨fun t => if t < n₁ then v₁ t else v₂ (t - n₁), ?_, ?_, ?_⟩
    · by_cases h : 0 < n₁
      · simp [h, hv10]
      · have hn : n₁ = 0 := by omega
        subst hn
        simp [← hv1n, hv10, hv20]
    · simp [hv2n]
    · intro t ht
      by_cases h : t < n₁
      · have h1t := h1 t h
        by_cases h' : t + 1 < n₁
        · simp only [h, h', ite_true]
          exact h1t
        · have heq : t + 1 = n₁ := by omega
          simp only [h, h', ite_true, ite_false]
          rw [heq, Nat.sub_self, hv20, ← hv1n, ← heq]
          exact h1t
      · have ht2 : t - n₁ < n₂ := by omega
        have heq : t + 1 - n₁ = t - n₁ + 1 := by omega
        have h' : ¬ t + 1 < n₁ := by omega
        simp only [h, h', ite_false, heq]
        exact h2 (t - n₁) ht2
  have segCast : ∀ {w₁ w₂ w₁' w₂' n n'}, Seg w₁ w₂ n → w₁ = w₁' → w₂ = w₂' → n = n' → Seg w₁' w₂' n' := by
    intro w₁ w₂ w₁' w₂' n n' h hw1 hw2 hn
    subst hw1; subst hw2; subst hn; exact h
  have stepOf : ∀ (s s' : Fin 18) (p : ℤ) (tp : ℤ → Bool) (rd wr dir : Bool),
      T s rd = act wr dir s' → tp p = rd →
      step (s, p, tp) = some (s', p + (if dir then 1 else -1 : ℤ), fun j => if j = p then wr else tp j) := by
    intro s s' p tp rd wr dir hT htp
    change (T s (tp p)).map (fun (w, dir0, s0) =>
      (s0, p + (if dir0 then 1 else -1 : ℤ), fun j => if j = p then w else tp j)) = _
    rw [htp, hT]
    rfl
  have seg1S : ∀ (s s' : Fin 18) (p p' : ℤ) (tp : ℤ → Bool) (rd wr dir : Bool),
      T s rd = act wr dir s' → tp p = rd → p' = p + (if dir then 1 else -1 : ℤ) →
      x - 1 ≤ p → p ≤ x + m + d + 1 → s ≠ 12 →
      Seg (s, p, tp) (s', p', fun j => if j = p then wr else tp j) 1 := by
    intro s s' p p' tp rd wr dir hT htp hp' hlo hhi hs
    subst hp'
    exact seg1 (stepOf s s' p tp rd wr dir hT htp) ⟨hlo, hhi, fun h => (hs h).elim⟩
  have seg1_12f : ∀ (s' : Fin 18) (p p' : ℤ) (tp : ℤ → Bool) (wr dir : Bool),
      T 12 false = act wr dir s' → tp p = false → p' = p + (if dir then 1 else -1 : ℤ) →
      x - 1 ≤ p → p ≤ x + m + d + 1 →
      Seg (12, p, tp) (s', p', fun j => if j = p then wr else tp j) 1 := by
    intro s' p p' tp wr dir hT htp hp' hlo hhi
    subst hp'
    exact seg1 (stepOf 12 s' p tp false wr dir hT htp) ⟨hlo, hhi, fun _ ht => by dsimp only at ht ⊢; rw [htp] at ht; cases ht⟩
  have seg1_12t : ∀ (s' : Fin 18) (p p' : ℤ) (tp : ℤ → Bool) (wr dir : Bool),
      T 12 true = act wr dir s' → tp p = true → tp (p - 1) = false →
      p' = p + (if dir then 1 else -1 : ℤ) →
      x - 1 ≤ p → p ≤ x + m + d + 1 →
      Seg (12, p, tp) (s', p', fun j => if j = p then wr else tp j) 1 := by
    intro s' p p' tp wr dir hT htp hprev hp' hlo hhi
    subst hp'
    exact seg1 (stepOf 12 s' p tp true wr dir hT htp) ⟨hlo, hhi, fun _ _ => hprev⟩
  have runL : ∀ (s : Fin 18) (rd wr : Bool), T s rd = act wr false s → s ≠ 12 →
      ∀ (n : ℕ) (p : ℤ) (tp : ℤ → Bool),
        x - 1 ≤ p - n + 1 → p ≤ x + m + d + 1 →
        (∀ j : ℤ, p - n < j → j ≤ p → tp j = rd) →
        Seg (s, p, tp) (s, p - n, fun j => if p - n < j ∧ j ≤ p then wr else tp j) n := by
    intro s rd wr hT hs n
    induction n with
    | zero =>
      intro p tp _ _ _
      refine segCast (seg0 _) rfl (mkZ rfl (by simp) fun j => ?_) rfl
      have hf : ¬ (p - (0 : ℕ) < j ∧ j ≤ p) := by simp
      simp only [hf, ite_false]
    | succ k ih =>
      intro p tp hlo hhi htp
      have h1 := seg1S s s p (p - 1) tp rd wr false hT (htp p (by omega) le_rfl)
        (by simp [sub_eq_add_neg]) (by omega) hhi hs
      have h2 := ih (p - 1) (fun j => if j = p then wr else tp j) (by omega) (by omega) (by
        intro j hj1 hj2
        have hne : j ≠ p := by omega
        simp only [hne, ite_false]
        exact htp j (by omega) (by omega))
      refine segCast (segApp h1 h2) rfl (mkZ rfl (by omega) fun j => ?_) (by omega)
      by_cases hA : p - 1 - ↑k < j ∧ j ≤ p - 1
      · have hB : p - ↑(k + 1) < j ∧ j ≤ p := by omega
        rw [ite_eq_left hA, ite_eq_left hB]
      · by_cases hC : j = p
        · have hB : p - ↑(k + 1) < j ∧ j ≤ p := by omega
          rw [ite_eq_right hA, ite_eq_left hC, ite_eq_left hB]
        · have hB : ¬ (p - ↑(k + 1) < j ∧ j ≤ p) := by omega
          simp only [hA, hB, hC, ite_false]
  have runR : ∀ (s : Fin 18) (rd wr : Bool), T s rd = act wr true s → s ≠ 12 →
      ∀ (n : ℕ) (p : ℤ) (tp : ℤ → Bool),
        x - 1 ≤ p → p + n - 1 ≤ x + m + d + 1 →
        (∀ j : ℤ, p ≤ j → j < p + n → tp j = rd) →
        Seg (s, p, tp) (s, p + n, fun j => if p ≤ j ∧ j < p + n then wr else tp j) n := by
    intro s rd wr hT hs n
    induction n with
    | zero =>
      intro p tp _ _ _
      refine segCast (seg0 _) rfl (mkZ rfl (by simp) fun j => ?_) rfl
      have hf : ¬ (p ≤ j ∧ j < p + (0 : ℕ)) := by simp
      simp only [hf, ite_false]
    | succ k ih =>
      intro p tp hlo hhi htp
      have h1 := seg1S s s p (p + 1) tp rd wr true hT (htp p le_rfl (by omega))
        (by simp) hlo (by omega) hs
      have h2 := ih (p + 1) (fun j => if j = p then wr else tp j) (by omega) (by omega) (by
        intro j hj1 hj2
        have hne : j ≠ p := by omega
        simp only [hne, ite_false]
        exact htp j (by omega) (by omega))
      refine segCast (segApp h1 h2) rfl (mkZ rfl (by omega) fun j => ?_) (by omega)
      by_cases hA : p + 1 ≤ j ∧ j < p + 1 + ↑k
      · have hB : p ≤ j ∧ j < p + ↑(k + 1) := by omega
        rw [ite_eq_left hA, ite_eq_left hB]
      · by_cases hC : j = p
        · have hB : p ≤ j ∧ j < p + ↑(k + 1) := by omega
          rw [ite_eq_right hA, ite_eq_left hC, ite_eq_left hB]
        · have hB : ¬ (p ≤ j ∧ j < p + ↑(k + 1)) := by omega
          simp only [hA, hB, hC, ite_false]
  have u_lt : ∀ t : ℕ, u t < d := by
    intro t
    dsimp only [u]
    have : t % d < d := Nat.mod_lt t hd
    omega
  have u_succ : ∀ t : ℕ, u (t + 1) = if u t = 0 then d - 1 else u t - 1 := by
    intro t
    dsimp only [u]
    have hlt : t % d < d := Nat.mod_lt t hd
    by_cases h0 : d - 1 - t % d = 0
    · rw [ite_eq_left h0]
      have hmod_eq : t % d = d - 1 := by omega
      have hmod : (t + 1) % d = 0 := by
        rw [Nat.add_mod, hmod_eq]
        by_cases hd1 : d = 1
        · subst hd1; simp
        · rw [Nat.mod_eq_of_lt (show 1 < d by omega)]
          have : d - 1 + 1 = d := by omega
          rw [this, Nat.mod_self]
      rw [hmod]
      omega
    · rw [ite_eq_right h0]
      have hlt1 : t % d + 1 < d := by omega
      have hmod : (t + 1) % d = t % d + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega)]
        exact Nat.mod_eq_of_lt hlt1
      rw [hmod]
      omega
  have u_last_zero : u (m - 1) = 0 ↔ d ∣ m := by
    dsimp only [u]
    have hlt : (m - 1) % d < d := Nat.mod_lt (m - 1) hd
    constructor
    · intro h0
      have hmod : (m - 1) % d = d - 1 := by omega
      have hm_mod : m % d = 0 := by
        have hm_eq : m = (m - 1) + 1 := by omega
        rw [hm_eq, Nat.add_mod, hmod]
        by_cases hd1 : d = 1
        · subst hd1; simp
        · rw [Nat.mod_eq_of_lt (show 1 < d by omega)]
          have : d - 1 + 1 = d := by omega
          rw [this, Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero hm_mod
    · intro hdvd
      have hmod : m % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hm_eq : m = (m - 1) + 1 := by omega
      have hstep : ((m - 1) % d + 1) % d = 0 := by
        have := Nat.add_mod (m - 1) 1 d
        rw [← hm_eq, hmod] at this
        by_cases hd1 : d = 1
        · subst hd1; simp [Nat.mod_one]
        · rw [Nat.mod_eq_of_lt (show 1 < d by omega)] at this
          exact this.symm
      have : (m - 1) % d + 1 = d := by
        by_cases hlt1 : (m - 1) % d + 1 < d
        · rw [Nat.mod_eq_of_lt hlt1] at hstep; omega
        · omega
      omega
  let δ : ℤ := if b then 1 else 0
  have hδ_cases : δ = 0 ∨ δ = 1 := by
    dsimp only [δ]; cases b <;> simp
  have band_eval : ∀ (h t a : ℕ) (j : ℤ),
      band h t a j =
        if x ≤ j ∧ j ≤ x + m + d then
          if j < x + ((h - t : ℕ) : ℤ) then true
          else if j = x + h then true
          else if x + h + a + 1 + δ ≤ j then true
          else false
        else f j := by
    intro h t a j
    dsimp only [band, δ]
    by_cases hband : x ≤ j ∧ j ≤ x + m + d
    · rw [ite_eq_left hband, ite_eq_left hband]
      by_cases h1 : j < x + ((h - t : ℕ) : ℤ)
      · simp [h1]
      · by_cases h2 : j = x + h
        · simp [h2]
        · by_cases h3 : x + h + a + 1 + (if b then 1 else 0 : ℤ) ≤ j
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
    · rw [ite_eq_right hband, ite_eq_right hband]
  have b_eq_false_iff : ∀ (j : ℤ), (if b = true then (1 : ℤ) else 0) = δ := fun _ => rfl
  have decide_not_b : ∀ (y : ℤ) (a : ℕ),
      (if x + m + a + 1 + δ ≤ x + m + a + 1 then true else false) = !b := by
    intro _ _
    dsimp only [δ]
    cases b <;> simp
  have decide_ge_succ : ∀ (j : ℤ) (a : ℕ),
      x + m + a + 1 < j →
      (if x + m + a + 1 + δ ≤ j then true else false) = true := by
    intro j a hj
    have : x + m + a + 1 + δ ≤ j := by
      rcases hδ_cases with h | h <;> omega
    rw [ite_eq_left this]
  have decide_le_prev : ∀ (j : ℤ) (a : ℕ),
      j ≤ x + m + a →
      (if x + m + a + 1 + δ ≤ j then true else false) = false := by
    intro j a hj
    have : ¬ (x + m + a + 1 + δ ≤ j) := by
      rcases hδ_cases with h | h <;> omega
    rw [ite_eq_right this]
  have decide_eq_succ : ∀ (a : ℕ),
      (if x + m + a + 1 + δ ≤ x + m + a + 1 then true else false) = !b := by
    intro a
    dsimp only [δ]
    cases b <;> simp
  have decide_eq_d : (if x + m + ((d - 1 : ℕ) : ℤ) + 1 + δ ≤ x + m + d then true else false) = !b := by
    have : x + m + ↑(d - 1) + 1 = x + m + ↑d := by omega
    rw [this]
    dsimp only [δ]
    cases b <;> simp
  have decide_eq_m1_d2 : 2 ≤ d → (if x + ↑(m + 1) + ↑(d - 2) + 1 + δ ≤ x + m + d then true else false) = !b := by
    intro hd2
    have : x + ↑(m + 1) + ↑(d - 2) + 1 = x + m + ↑d := by omega
    rw [this]
    dsimp only [δ]
    cases b <;> simp
  let atSweep : ℕ → Z := fun t => (6, x + m + u t, band m t (u t))
  let cost : ℕ → ℕ := fun t => 2 * (t + u t) + 7 + (if u t = 0 then d + 4 else 0)
  have pre_sweep : ∀ (t : ℕ), t < m →
      let a := u t
      ∃ tp : ℤ → Bool,
        Seg (atSweep t) (7, x + m - 1 - t, tp) (a + t + 1) ∧
        (∀ j : ℤ, tp j =
          if x + m - t ≤ j ∧ j ≤ x + m - 1 then r
          else if j = x + m then !r
          else if x + m + 1 ≤ j ∧ j ≤ x + m + a then b
          else band m t a j) := by
    intro t ht
    set a := u t with ha_def
    have ha_lt : a < d := u_lt t
    let t0 : ℤ → Bool := band m t a
    have s1 := runL 6 false b h6f (by decide) a (x + m + a) t0 (by omega) (by omega) (by
      intro j hj1 hj2
      dsimp only [t0]
      rw [band_eval]
      have hband : x ≤ j ∧ j ≤ x + m + d := by omega
      have hno1 : ¬ (j < x + ((m - t : ℕ) : ℤ)) := by omega
      have hno2 : ¬ (j = x + m) := by omega
      rw [ite_eq_left hband, ite_eq_right hno1, ite_eq_right hno2, decide_le_prev j a (by omega)])
    have h1_pos : x + m + ↑a - ↑a = x + m := by omega
    set t1 : ℤ → Bool := fun j => if x + m + ↑a - ↑a < j ∧ j ≤ x + m + ↑a then b else t0 j
    have s2 := seg1S 6 7 (x + m) (x + m - 1) t1 true (!r) false h6t (by
      dsimp only [t1]
      have hno : ¬ (x + m + ↑a - ↑a < x + m ∧ x + m ≤ x + m + ↑a) := by omega
      rw [ite_eq_right hno]
      dsimp only [t0]
      rw [band_eval]
      have hband : x ≤ x + m ∧ x + m ≤ x + m + d := by omega
      have hno1 : ¬ (x + m < x + ((m - t : ℕ) : ℤ)) := by omega
      rw [ite_eq_left hband, ite_eq_right hno1, ite_eq_left rfl])
      (by simp [sub_eq_add_neg]) (by omega) (by omega) (by decide)
    set t2 : ℤ → Bool := fun j => if j = x + m then !r else t1 j
    have s3 := runL 7 false r h7f (by decide) t (x + m - 1) t2 (by omega) (by omega) (by
      intro j hj1 hj2
      have hne : j ≠ x + m := by omega
      have hno : ¬ (x + m + ↑a - ↑a < j ∧ j ≤ x + m + ↑a) := by omega
      dsimp only [t2, t1, t0]
      rw [ite_eq_right hne, ite_eq_right hno, band_eval]
      have hband : x ≤ j ∧ j ≤ x + m + d := by omega
      have hno1 : ¬ (j < x + ((m - t : ℕ) : ℤ)) := by omega
      have hno2 : ¬ (j = x + m) := by omega
      rw [ite_eq_left hband, ite_eq_right hno1, ite_eq_right hno2, decide_le_prev j a (by omega)])
    set t3 : ℤ → Bool := fun j => if x + m - 1 - ↑t < j ∧ j ≤ x + m - 1 then r else t2 j
    have s1' := segCast s1 rfl (mkZ rfl h1_pos fun _ => rfl) rfl
    refine ⟨t3, segCast (segApp (segApp s1' s2) s3) rfl rfl (by omega), fun j => ?_⟩
    dsimp only [t3, t2, t1, t0]
    by_cases hL : x + m - ↑t ≤ j ∧ j ≤ x + m - 1
    · have hA : x + m - 1 - ↑t < j ∧ j ≤ x + m - 1 := by omega
      rw [ite_eq_left hA, ite_eq_left hL]
    · have hA : ¬ (x + m - 1 - ↑t < j ∧ j ≤ x + m - 1) := by omega
      rw [ite_eq_right hA, ite_eq_right hL]
      by_cases hM : j = x + m
      · rw [ite_eq_left hM, ite_eq_left hM]
      · rw [ite_eq_right hM, ite_eq_right hM]
        by_cases hR : x + m + 1 ≤ j ∧ j ≤ x + m + ↑a
        · have hB : x + m + ↑a - ↑a < j ∧ j ≤ x + m + ↑a := by omega
          rw [ite_eq_left hB, ite_eq_left hR]
        · have hB : ¬ (x + m + ↑a - ↑a < j ∧ j ≤ x + m + ↑a) := by omega
          rw [ite_eq_right hB, ite_eq_right hR]
  have step_nonlast : ∀ (t : ℕ), t + 1 < m →
      Seg (atSweep t) (atSweep (t + 1)) (cost t) := by
    intro t ht
    set a := u t with ha_def
    have ha_lt : a < d := u_lt t
    have ha_succ : u (t + 1) = if a = 0 then d - 1 else a - 1 := u_succ t
    obtain ⟨t3, hpre3, ht3⟩ := pre_sweep t (by omega)
    have s4 := seg1S 7 8 (x + m - 1 - ↑t) (x + m - 2 - ↑t) t3 true r false h7t (by
      rw [ht3]
      have hL : ¬ (x + m - ↑t ≤ x + m - 1 - ↑t ∧ x + m - 1 - ↑t ≤ x + m - 1) := by omega
      have hM : ¬ (x + m - 1 - ↑t = x + m) := by omega
      have hR : ¬ (x + m + 1 ≤ x + m - 1 - ↑t ∧ x + m - 1 - ↑t ≤ x + m + ↑a) := by omega
      rw [ite_eq_right hL, ite_eq_right hM, ite_eq_right hR, band_eval]
      have hband : x ≤ x + m - 1 - ↑t ∧ x + m - 1 - ↑t ≤ x + m + d := by omega
      have h1 : x + m - 1 - ↑t < x + ((m - t : ℕ) : ℤ) := by omega
      rw [ite_eq_left hband, ite_eq_left h1])
      (by simp; omega) (by omega) (by omega) (by decide)
    set t4 : ℤ → Bool := fun j => if j = x + m - 1 - ↑t then r else t3 j
    have s5 := seg1S 8 11 (x + m - 2 - ↑t) (x + m - 1 - ↑t) t4 true true true h8t (by
      dsimp only [t4]
      have hne : x + m - 2 - ↑t ≠ x + m - 1 - ↑t := by omega
      rw [ite_eq_right hne, ht3]
      have hL : ¬ (x + m - ↑t ≤ x + m - 2 - ↑t ∧ x + m - 2 - ↑t ≤ x + m - 1) := by omega
      have hM : ¬ (x + m - 2 - ↑t = x + m) := by omega
      have hR : ¬ (x + m + 1 ≤ x + m - 2 - ↑t ∧ x + m - 2 - ↑t ≤ x + m + ↑a) := by omega
      rw [ite_eq_right hL, ite_eq_right hM, ite_eq_right hR, band_eval]
      have hband : x ≤ x + m - 2 - ↑t ∧ x + m - 2 - ↑t ≤ x + m + d := by omega
      have h1 : x + m - 2 - ↑t < x + ((m - t : ℕ) : ℤ) := by omega
      rw [ite_eq_left hband, ite_eq_left h1])
      (by simp; omega) (by omega) (by omega) (by decide)
    set t5 : ℤ → Bool := fun j => if j = x + m - 2 - ↑t then true else t4 j
    have s6 := runR 11 r false h11r (by decide) (t + 1) (x + m - 1 - ↑t) t5 (by omega) (by omega) (by
      intro j hj1 hj2
      have hne5 : j ≠ x + m - 2 - ↑t := by omega
      dsimp only [t5, t4]
      rw [ite_eq_right hne5]
      by_cases heq : j = x + m - 1 - ↑t
      · rw [ite_eq_left heq]
      · rw [ite_eq_right heq, ht3]
        have hL : x + m - ↑t ≤ j ∧ j ≤ x + m - 1 := by omega
        rw [ite_eq_left hL])
    have h6_pos : x + m - 1 - ↑t + ↑(t + 1) = x + m := by omega
    set t6 : ℤ → Bool := fun j => if x + m - 1 - ↑t ≤ j ∧ j < x + m - 1 - ↑t + ↑(t + 1) then false else t5 j
    have s7 := seg1S 11 1 (x + m) (x + m + 1) t6 (!r) true true h11nr (by
      have hno6 : ¬ (x + m - 1 - ↑t ≤ x + m ∧ x + m < x + m - 1 - ↑t + ↑(t + 1)) := by omega
      have hne5 : x + m ≠ x + m - 2 - ↑t := by omega
      have hne4 : x + m ≠ x + m - 1 - ↑t := by omega
      have hL : ¬ (x + m - ↑t ≤ x + m ∧ x + m ≤ x + m - 1) := by omega
      dsimp only [t6, t5, t4]
      rw [ite_eq_right hno6, ite_eq_right hne5, ite_eq_right hne4, ht3, ite_eq_right hL, ite_eq_left rfl])
      (by simp) (by omega) (by omega) (by decide)
    set t7 : ℤ → Bool := fun j => if j = x + m then true else t6 j
    have s8 := runR 1 b false h1b (by decide) a (x + m + 1) t7 (by omega) (by omega) (by
      intro j hj1 hj2
      have hne7 : j ≠ x + m := by omega
      have hno6 : ¬ (x + m - 1 - ↑t ≤ j ∧ j < x + m - 1 - ↑t + ↑(t + 1)) := by omega
      have hne5 : j ≠ x + m - 2 - ↑t := by omega
      have hne4 : j ≠ x + m - 1 - ↑t := by omega
      have hL : ¬ (x + m - ↑t ≤ j ∧ j ≤ x + m - 1) := by omega
      have hM : j ≠ x + m := by omega
      have hR : x + m + 1 ≤ j ∧ j ≤ x + m + ↑a := by omega
      dsimp only [t7, t6, t5, t4]
      rw [ite_eq_right hne7, ite_eq_right hno6, ite_eq_right hne5, ite_eq_right hne4, ht3, ite_eq_right hL, ite_eq_right hM, ite_eq_left hR])
    have h8_pos : x + m + 1 + ↑a = x + m + ↑a + 1 := by omega
    set t8 : ℤ → Bool := fun j => if x + m + 1 ≤ j ∧ j < x + m + 1 + ↑a then false else t7 j
    have s9 := seg1S 1 12 (x + m + ↑a + 1) (x + m + ↑a) t8 (!b) true false h1nb (by
      have hno8 : ¬ (x + m + 1 ≤ x + m + ↑a + 1 ∧ x + m + ↑a + 1 < x + m + 1 + ↑a) := by omega
      have hne7 : x + m + ↑a + 1 ≠ x + m := by omega
      have hno6 : ¬ (x + m - 1 - ↑t ≤ x + m + ↑a + 1 ∧ x + m + ↑a + 1 < x + m - 1 - ↑t + ↑(t + 1)) := by omega
      have hne5 : x + m + ↑a + 1 ≠ x + m - 2 - ↑t := by omega
      have hne4 : x + m + ↑a + 1 ≠ x + m - 1 - ↑t := by omega
      have hL : ¬ (x + m - ↑t ≤ x + m + ↑a + 1 ∧ x + m + ↑a + 1 ≤ x + m - 1) := by omega
      have hM : x + m + ↑a + 1 ≠ x + m := by omega
      have hR : ¬ (x + m + 1 ≤ x + m + ↑a + 1 ∧ x + m + ↑a + 1 ≤ x + m + ↑a) := by omega
      dsimp only [t8, t7, t6, t5, t4]
      rw [ite_eq_right hno8, ite_eq_right hne7, ite_eq_right hno6, ite_eq_right hne5, ite_eq_right hne4, ht3,
        ite_eq_right hL, ite_eq_right hM, ite_eq_right hR, band_eval]
      have hband : x ≤ x + m + ↑a + 1 ∧ x + m + ↑a + 1 ≤ x + m + d := by omega
      have h1 : ¬ (x + m + ↑a + 1 < x + ((m - t : ℕ) : ℤ)) := by omega
      rw [ite_eq_left hband, ite_eq_right h1, ite_eq_right hM]
      exact decide_eq_succ a)
      (by simp) (by omega) (by omega) (by decide)
    set t9 : ℤ → Bool := fun j => if j = x + m + ↑a + 1 then true else t8 j
    have s6' := segCast s6 rfl (mkZ rfl h6_pos fun _ => rfl) rfl
    have s8' := segCast s8 rfl (mkZ rfl h8_pos fun _ => rfl) rfl
    have hmid : Seg (atSweep t) (12, x + m + ↑a, t9) (2 * (t + a) + 6) :=
      segCast (segApp (segApp (segApp (segApp (segApp (segApp hpre3 s4) s5) s6') s7) s8') s9)
        rfl rfl (by omega)
    have ht9_eq : ∀ j : ℤ, t9 j =
        if x + m - ↑(t + 1) ≤ j ∧ j ≤ x + m - 1 then false
        else if j = x + m then true
        else if x + m + 1 ≤ j ∧ j ≤ x + m + ↑a then false
        else if j = x + m + ↑a + 1 then true
        else band m t a j := by
      intro j
      dsimp only [t9, t8, t7, t6, t5, t4]
      by_cases hj1 : x + m - ↑(t + 1) ≤ j ∧ j ≤ x + m - 1
      · have hne9 : j ≠ x + m + ↑a + 1 := by omega
        have hno8 : ¬ (x + m + 1 ≤ j ∧ j < x + m + 1 + ↑a) := by omega
        have hne7 : j ≠ x + m := by omega
        have hin6 : x + m - 1 - ↑t ≤ j ∧ j < x + m - 1 - ↑t + ↑(t + 1) := by omega
        rw [ite_eq_right hne9, ite_eq_right hno8, ite_eq_right hne7, ite_eq_left hin6, ite_eq_left hj1]
      · rw [ite_eq_right hj1]
        by_cases hj2 : j = x + m
        · have hne9 : j ≠ x + m + ↑a + 1 := by omega
          have hno8 : ¬ (x + m + 1 ≤ j ∧ j < x + m + 1 + ↑a) := by omega
          rw [ite_eq_right hne9, ite_eq_right hno8, ite_eq_left hj2, ite_eq_left hj2]
        · rw [ite_eq_right hj2]
          by_cases hj3 : x + m + 1 ≤ j ∧ j ≤ x + m + ↑a
          · have hne9 : j ≠ x + m + ↑a + 1 := by omega
            have hin8 : x + m + 1 ≤ j ∧ j < x + m + 1 + ↑a := by omega
            rw [ite_eq_right hne9, ite_eq_left hin8, ite_eq_left hj3, ite_eq_right hj2]
          · rw [ite_eq_right hj3]
            by_cases hj4 : j = x + m + ↑a + 1
            · rw [ite_eq_left hj4, ite_eq_left hj4, ite_eq_right hj2]
            · rw [ite_eq_right hj4, ite_eq_right hj4]
              have hno8 : ¬ (x + m + 1 ≤ j ∧ j < x + m + 1 + ↑a) := by omega
              have hno6 : ¬ (x + m - 1 - ↑t ≤ j ∧ j < x + m - 1 - ↑t + ↑(t + 1)) := by omega
              have hne4 : j ≠ x + m - 1 - ↑t := by omega
              have hL : ¬ (x + m - ↑t ≤ j ∧ j ≤ x + m - 1) := by omega
              rw [ite_eq_right hno8, ite_eq_right hj2, ite_eq_right hno6]
              by_cases hj5 : j = x + m - 2 - ↑t
              · rw [ite_eq_left hj5, band_eval]
                have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                have hlt : j < x + ((m - t : ℕ) : ℤ) := by omega
                rw [ite_eq_left hband, ite_eq_left hlt]
              · rw [ite_eq_right hj5, ite_eq_right hne4, ht3, ite_eq_right hL, ite_eq_right hj2, ite_eq_right hj3]
    by_cases ha0 : a = 0
    · have hpos : x + m + ↑a = x + m := by omega
      have hprev : t9 (x + m - 1) = false := by
        rw [ht9_eq]
        have h1 : x + m - ↑(t + 1) ≤ x + m - 1 ∧ x + m - 1 ≤ x + m - 1 := by omega
        rw [ite_eq_left h1]
      have hcur : t9 (x + m) = true := by
        rw [ht9_eq]
        have h1 : ¬ (x + m - ↑(t + 1) ≤ x + m ∧ x + m ≤ x + m - 1) := by omega
        rw [ite_eq_right h1, ite_eq_left rfl]
      have s10 := seg1_12t 9 (x + m) (x + m - 1) t9 true false h12t hcur hprev
        (by simp [sub_eq_add_neg]) (by omega) (by omega)
      set t10 : ℤ → Bool := fun j => if j = x + m then true else t9 j
      have s11 := seg1S 9 2 (x + m - 1) (x + m) t10 false false true h9f (by
        dsimp only [t10]
        rw [ite_eq_right (by omega), hprev])
        (by simp) (by omega) (by omega) (by decide)
      set t11 : ℤ → Bool := fun j => if j = x + m - 1 then false else t10 j
      have s12 := seg1S 2 5 (x + m) (x + m + 1) t11 true true true h2t (by
        dsimp only [t11, t10]
        rw [ite_eq_right (by omega), ite_eq_left rfl])
        (by simp) (by omega) (by omega) (by decide)
      set t12 : ℤ → Bool := fun j => if j = x + m then true else t11 j
      have s13 := runR 5 true false h5t (by decide) d (x + m + 1) t12 (by omega) (by omega) (by
        intro j hj1 hj2
        dsimp only [t12, t11, t10]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ht9_eq]
        have h1 : ¬ (x + m - ↑(t + 1) ≤ j ∧ j ≤ x + m - 1) := by omega
        have h2 : j ≠ x + m := by omega
        have h3 : ¬ (x + m + 1 ≤ j ∧ j ≤ x + m + ↑a) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        by_cases h4 : j = x + m + ↑a + 1
        · rw [ite_eq_left h4]
        · rw [ite_eq_right h4, band_eval]
          have hband : x ≤ j ∧ j ≤ x + m + d := by omega
          have hlt : ¬ (j < x + ((m - t : ℕ) : ℤ)) := by omega
          rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right h2]
          exact decide_ge_succ j a (by omega))
      have h13_pos : x + m + 1 + ↑d = x + m + ↑d + 1 := by omega
      set t13 : ℤ → Bool := fun j => if x + m + 1 ≤ j ∧ j < x + m + 1 + ↑d then false else t12 j
      have s14 := seg1S 5 12 (x + m + ↑d + 1) (x + m + ↑d) t13 false false false h5f (by
        have hno13 : ¬ (x + m + 1 ≤ x + m + ↑d + 1 ∧ x + m + ↑d + 1 < x + m + 1 + ↑d) := by omega
        dsimp only [t13, t12, t11, t10]
        rw [ite_eq_right hno13, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ht9_eq]
        have h1 : ¬ (x + m - ↑(t + 1) ≤ x + m + ↑d + 1 ∧ x + m + ↑d + 1 ≤ x + m - 1) := by omega
        have h2 : x + m + ↑d + 1 ≠ x + m := by omega
        have h3 : ¬ (x + m + 1 ≤ x + m + ↑d + 1 ∧ x + m + ↑d + 1 ≤ x + m + ↑a) := by omega
        have h4 : x + m + ↑d + 1 ≠ x + m + ↑a + 1 := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, band_eval]
        have hband : ¬ (x ≤ x + m + ↑d + 1 ∧ x + m + ↑d + 1 ≤ x + m + d) := by omega
        rw [ite_eq_right hband, hfxr])
        (by simp) (by omega) (by omega) (by decide)
      set t14 : ℤ → Bool := fun j => if j = x + m + ↑d + 1 then false else t13 j
      have s15 := seg1_12f 6 (x + m + ↑d) (x + m + ↑d - 1) t14 (!b) false h12f (by
        dsimp only [t14, t13]
        have hne : x + m + ↑d ≠ x + m + ↑d + 1 := by omega
        have hin : x + m + 1 ≤ x + m + ↑d ∧ x + m + ↑d < x + m + 1 + ↑d := by omega
        rw [ite_eq_right hne, ite_eq_left hin])
        (by simp [sub_eq_add_neg]) (by omega) (by omega)
      have hmid' := segCast hmid rfl (mkZ rfl hpos fun _ => rfl) rfl
      have s13' := segCast s13 rfl (mkZ rfl h13_pos fun _ => rfl) rfl
      refine segCast (segApp (segApp (segApp (segApp (segApp (segApp hmid' s10) s11) s12) s13') s14) s15)
        rfl ?_ ?_
      · dsimp only [atSweep]
        rw [ha_succ, ite_eq_left ha0]
        refine mkZ rfl (by omega) fun j => ?_
        dsimp only [t14, t13, t12, t11, t10]
        by_cases hjeq : j = x + m + ↑d
        · rw [ite_eq_left hjeq, band_eval]
          have hband : x ≤ j ∧ j ≤ x + m + d := by omega
          have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
          have hne : j ≠ x + m := by omega
          rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne, hjeq]
          exact decide_eq_d.symm
        · rw [ite_eq_right hjeq]
          by_cases hjr : j = x + m + ↑d + 1
          · rw [ite_eq_left hjr, band_eval]
            have hband : ¬ (x ≤ j ∧ j ≤ x + m + d) := by omega
            rw [ite_eq_right hband, hjr, hfxr]
          · rw [ite_eq_right hjr]
            by_cases hwin : x + m + 1 ≤ j ∧ j < x + m + 1 + ↑d
            · rw [ite_eq_left hwin, band_eval]
              have hband : x ≤ j ∧ j ≤ x + m + d := by omega
              have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
              have hne : j ≠ x + m := by omega
              rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne]
              exact (decide_le_prev j (d - 1) (by omega)).symm
            · rw [ite_eq_right hwin]
              by_cases hxm : j = x + m
              · rw [ite_eq_left hxm, band_eval]
                have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
                rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_left hxm]
              · rw [ite_eq_right hxm]
                by_cases hxm1 : j = x + m - 1
                · rw [ite_eq_left hxm1, band_eval]
                  have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                  have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
                  rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hxm]
                  exact (decide_le_prev j (d - 1) (by omega)).symm
                · rw [ite_eq_right hxm1, ite_eq_right hxm, ht9_eq]
                  by_cases hgap : x + m - ↑(t + 1) ≤ j ∧ j ≤ x + m - 1
                  · rw [ite_eq_left hgap, band_eval]
                    have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                    have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
                    rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hxm]
                    exact (decide_le_prev j (d - 1) (by omega)).symm
                  · rw [ite_eq_right hgap, ite_eq_right hxm]
                    have h3 : ¬ (x + m + 1 ≤ j ∧ j ≤ x + m + ↑a) := by omega
                    have h4 : j ≠ x + m + ↑a + 1 := by omega
                    rw [ite_eq_right h3, ite_eq_right h4, band_eval, band_eval]
                    by_cases hband : x ≤ j ∧ j ≤ x + m + d
                    · have hleft : j < x + ((m - t : ℕ) : ℤ) := by omega
                      have hleft' : j < x + ((m - (t + 1) : ℕ) : ℤ) := by omega
                      rw [ite_eq_left hband, ite_eq_left hband, ite_eq_left hleft, ite_eq_left hleft']
                    · rw [ite_eq_right hband, ite_eq_right hband]
      · dsimp only [cost]; rw [← ha_def, ite_eq_left ha0]; omega
    · have ha1 : 1 ≤ a := by omega
      have hcur : t9 (x + m + ↑a) = false := by
        rw [ht9_eq]
        have h1 : ¬ (x + m - ↑(t + 1) ≤ x + m + ↑a ∧ x + m + ↑a ≤ x + m - 1) := by omega
        have h2 : x + m + ↑a ≠ x + m := by omega
        have h3 : x + m + 1 ≤ x + m + ↑a ∧ x + m + ↑a ≤ x + m + ↑a := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      have s10 := seg1_12f 6 (x + m + ↑a) (x + m + ↑a - 1) t9 (!b) false h12f hcur
        (by simp [sub_eq_add_neg]) (by omega) (by omega)
      refine segCast (segApp hmid s10) rfl ?_ ?_
      · dsimp only [atSweep]
        rw [ha_succ, ite_eq_right ha0]
        refine mkZ rfl (by omega) fun j => ?_
        by_cases hjeq : j = x + m + ↑a
        · rw [ite_eq_left hjeq, band_eval]
          have hband : x ≤ j ∧ j ≤ x + m + d := by omega
          have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
          have hne : j ≠ x + m := by omega
          rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne, hjeq]
          have : x + m + ↑a = x + m + ↑(a - 1) + 1 := by omega
          rw [this]
          exact (decide_eq_succ (a - 1)).symm
        · rw [ite_eq_right hjeq, ht9_eq]
          by_cases hgap : x + m - ↑(t + 1) ≤ j ∧ j ≤ x + m - 1
          · rw [ite_eq_left hgap, band_eval]
            have hband : x ≤ j ∧ j ≤ x + m + d := by omega
            have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
            have hne : j ≠ x + m := by omega
            rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne]
            exact (decide_le_prev j (a - 1) (by omega)).symm
          · rw [ite_eq_right hgap]
            by_cases hxm : j = x + m
            · rw [ite_eq_left hxm, band_eval]
              have hband : x ≤ j ∧ j ≤ x + m + d := by omega
              have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
              rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_left hxm]
            · rw [ite_eq_right hxm]
              by_cases hwin : x + m + 1 ≤ j ∧ j ≤ x + m + ↑a
              · rw [ite_eq_left hwin, band_eval]
                have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
                rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hxm]
                exact (decide_le_prev j (a - 1) (by omega)).symm
              · rw [ite_eq_right hwin]
                by_cases hsucc : j = x + m + ↑a + 1
                · rw [ite_eq_left hsucc, band_eval]
                  have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                  have hlt : ¬ (j < x + ((m - (t + 1) : ℕ) : ℤ)) := by omega
                  rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hxm]
                  exact (decide_ge_succ j (a - 1) (by omega)).symm
                · rw [ite_eq_right hsucc, band_eval, band_eval]
                  by_cases hband : x ≤ j ∧ j ≤ x + m + d
                  · rw [ite_eq_left hband, ite_eq_left hband]
                    by_cases hleft : j < x + ((m - (t + 1) : ℕ) : ℤ)
                    · have hleft0 : j < x + ((m - t : ℕ) : ℤ) := by omega
                      rw [ite_eq_left hleft, ite_eq_left hleft0]
                    · have hleft0 : ¬ (j < x + ((m - t : ℕ) : ℤ)) := by omega
                      rw [ite_eq_right hleft, ite_eq_right hleft0, ite_eq_right hxm, ite_eq_right hxm]
                      have hge : x + m + ↑a + 1 < j := by omega
                      rw [decide_ge_succ j a hge, decide_ge_succ j (a - 1) (by omega)]
                  · rw [ite_eq_right hband, ite_eq_right hband]
      · dsimp only [cost]; rw [← ha_def, ite_eq_right ha0]
  have reach : ∀ n : ℕ, i ≤ n → n < m →
      Seg (atSweep i) (atSweep n) (∑ t ∈ Finset.Ico i n, cost t) := by
    intro n
    induction n with
    | zero =>
      intro hin _
      have hi0 : i = 0 := by omega
      subst hi0
      exact segCast (seg0 (atSweep 0)) rfl rfl (by simp)
    | succ k ih =>
      intro hik hk
      by_cases hEq : i = k + 1
      · subst hEq
        exact segCast (seg0 (atSweep (k + 1))) rfl rfl (by simp)
      · have hle : i ≤ k := by omega
        have hstep := step_nonlast k hk
        have hsum : (∑ t ∈ Finset.Ico i (k + 1), cost t) = (∑ t ∈ Finset.Ico i k, cost t) + cost k :=
          Finset.sum_Ico_succ_top hle cost
        exact segCast (segApp (ih hle (by omega)) hstep) rfl rfl hsum.symm
  have last_sweep : Seg (atSweep (m - 1)) finish
      (u (m - 1) + 2 * m + 3 + (if d ∣ m then 0 else d + 2)) := by
    set k := m - 1 with hk_def
    have hkm : k + 1 = m := by omega
    set a := u k with ha_def
    have ha_lt : a < d := u_lt k
    obtain ⟨t3, hpre3, ht3⟩ := pre_sweep k (by omega)
    have hpos_x : x + m - 1 - ↑k = x := by omega
    have hpre3' := segCast hpre3 rfl (mkZ rfl hpos_x fun _ => rfl) rfl
    have s4 := seg1S 7 8 x (x - 1) t3 true r false h7t (by
      rw [ht3]
      have hL : ¬ (x + m - ↑k ≤ x ∧ x ≤ x + m - 1) := by omega
      have hM : x ≠ x + m := by omega
      have hR : ¬ (x + m + 1 ≤ x ∧ x ≤ x + m + ↑a) := by omega
      rw [ite_eq_right hL, ite_eq_right hM, ite_eq_right hR, band_eval]
      have hband : x ≤ x ∧ x ≤ x + m + d := by omega
      have h1 : x < x + ((m - k : ℕ) : ℤ) := by omega
      rw [ite_eq_left hband, ite_eq_left h1])
      (by simp [sub_eq_add_neg]) (by omega) (by omega) (by decide)
    set t4 : ℤ → Bool := fun j => if j = x then r else t3 j
    have s5 := seg1S 8 0 (x - 1) x t4 false false true h8f (by
      dsimp only [t4]
      rw [ite_eq_right (by omega), ht3]
      have hL : ¬ (x + m - ↑k ≤ x - 1 ∧ x - 1 ≤ x + m - 1) := by omega
      have hM : x - 1 ≠ x + m := by omega
      have hR : ¬ (x + m + 1 ≤ x - 1 ∧ x - 1 ≤ x + m + ↑a) := by omega
      rw [ite_eq_right hL, ite_eq_right hM, ite_eq_right hR, band_eval]
      have hband : ¬ (x ≤ x - 1 ∧ x - 1 ≤ x + m + d) := by omega
      rw [ite_eq_right hband, hfx])
      (by simp) (by omega) (by omega) (by decide)
    set t5 : ℤ → Bool := fun j => if j = x - 1 then false else t4 j
    have s6 := runR 0 r true h0r (by decide) m x t5 (by omega) (by omega) (by
      intro j hj1 hj2
      dsimp only [t5, t4]
      rw [ite_eq_right (by omega)]
      by_cases heq : j = x
      · rw [ite_eq_left heq]
      · rw [ite_eq_right heq, ht3]
        have hL : x + m - ↑k ≤ j ∧ j ≤ x + m - 1 := by omega
        rw [ite_eq_left hL])
    set t6 : ℤ → Bool := fun j => if x ≤ j ∧ j < x + m then true else t5 j
    have s7 := seg1S 0 10 (x + m) (x + m + 1) t6 (!r) true true h0nr (by
      dsimp only [t6, t5, t4]
      have hno6 : ¬ (x ≤ x + m ∧ x + m < x + m) := by omega
      have hL : ¬ (x + m - ↑k ≤ x + m ∧ x + m ≤ x + m - 1) := by omega
      rw [ite_eq_right hno6, ite_eq_right (by omega), ite_eq_right (by omega), ht3, ite_eq_right hL, ite_eq_left rfl])
      (by simp) (by omega) (by omega) (by decide)
    set t7 : ℤ → Bool := fun j => if j = x + m then true else t6 j
    have hmid : Seg (atSweep k) (10, x + m + 1, t7) (a + 2 * m + 3) :=
      segCast (segApp (segApp (segApp (segApp hpre3' s4) s5) s6) s7) rfl rfl (by omega)
    have ht7_eq : ∀ j : ℤ, t7 j =
        if x ≤ j ∧ j ≤ x + m then true
        else if x + m + 1 ≤ j ∧ j ≤ x + m + ↑a then b
        else band m k a j := by
      intro j
      dsimp only [t7, t6, t5, t4]
      by_cases h1 : x ≤ j ∧ j ≤ x + m
      · rw [ite_eq_left h1]
        by_cases hxm : j = x + m
        · rw [ite_eq_left hxm]
        · have hlt : x ≤ j ∧ j < x + m := by omega
          rw [ite_eq_right hxm, ite_eq_left hlt]
      · rw [ite_eq_right h1]
        have hne1 : j ≠ x + m := by omega
        have hno6 : ¬ (x ≤ j ∧ j < x + m) := by omega
        rw [ite_eq_right hne1, ite_eq_right hno6]
        by_cases hx1 : j = x - 1
        · have hR : ¬ (x + m + 1 ≤ j ∧ j ≤ x + m + ↑a) := by omega
          rw [ite_eq_left hx1, ite_eq_right hR, band_eval]
          have hband : ¬ (x ≤ j ∧ j ≤ x + m + d) := by omega
          rw [ite_eq_right hband, hx1, hfx]
        · have hne_x : j ≠ x := by omega
          have hL : ¬ (x + m - ↑k ≤ j ∧ j ≤ x + m - 1) := by omega
          rw [ite_eq_right hx1, ite_eq_right hne_x, ht3, ite_eq_right hL, ite_eq_right hne1]
    by_cases hdvd : d ∣ m
    · have ha0 : a = 0 := u_last_zero.mpr hdvd
      refine segCast hmid rfl ?_ ?_
      · dsimp only [finish]; rw [ite_eq_left hdvd]
        refine mkZ rfl rfl fun j => ?_
        rw [ht7_eq]
        have hnoR : ¬ (x + m + 1 ≤ j ∧ j ≤ x + m + ↑a) := by omega
        rw [ite_eq_right hnoR]
        by_cases h1 : x ≤ j ∧ j ≤ x + m
        · rw [ite_eq_left h1, band_eval]
          have hband : x ≤ j ∧ j ≤ x + m + d := by omega
          rw [ite_eq_left hband]
          by_cases hxm : j = x + m
          · rw [ite_eq_left hxm]; by_cases hlt : j < x + ((m - 0 : ℕ) : ℤ) <;> simp
          · have hlt : j < x + ((m - 0 : ℕ) : ℤ) := by omega
            rw [ite_eq_left hlt]
        · rw [ite_eq_right h1, band_eval, band_eval]
          by_cases hband : x ≤ j ∧ j ≤ x + m + d
          · rw [ite_eq_left hband, ite_eq_left hband]
            have hlt1 : ¬ (j < x + ((m - k : ℕ) : ℤ)) := by omega
            have hlt2 : ¬ (j < x + ((m - 0 : ℕ) : ℤ)) := by omega
            have hne : j ≠ x + m := by omega
            rw [ite_eq_right hlt1, ite_eq_right hlt2, ite_eq_right hne, ite_eq_right hne, ha0]
          · rw [ite_eq_right hband, ite_eq_right hband]
      · rw [ite_eq_left hdvd]
    · have ha_pos : 1 ≤ a := by
        have : a ≠ 0 := fun h => hdvd (u_last_zero.mp h)
        omega
      have hd2 : 2 ≤ d := by omega
      have s8 := seg1S 10 13 (x + m + 1) (x + m + 2) t7 b true true h10b (by
        rw [ht7_eq]
        have h1 : ¬ (x ≤ x + m + 1 ∧ x + m + 1 ≤ x + m) := by omega
        have h2 : x + m + 1 ≤ x + m + 1 ∧ x + m + 1 ≤ x + m + ↑a := by omega
        rw [ite_eq_right h1, ite_eq_left h2])
        (by simp; omega) (by omega) (by omega) (by decide)
      set t8 : ℤ → Bool := fun j => if j = x + m + 1 then true else t7 j
      have s9 := runR 13 b false h13b (by decide) (a - 1) (x + m + 2) t8 (by omega) (by omega) (by
        intro j hj1 hj2
        dsimp only [t8]
        rw [ite_eq_right (by omega), ht7_eq]
        have h1 : ¬ (x ≤ j ∧ j ≤ x + m) := by omega
        have h2 : x + m + 1 ≤ j ∧ j ≤ x + m + ↑a := by omega
        rw [ite_eq_right h1, ite_eq_left h2])
      have h9_pos : x + m + 2 + ↑(a - 1) = x + m + ↑a + 1 := by omega
      set t9 : ℤ → Bool := fun j => if x + m + 2 ≤ j ∧ j < x + m + 2 + ↑(a - 1) then false else t8 j
      have s10 := seg1S 13 5 (x + m + ↑a + 1) (x + m + ↑a + 2) t9 (!b) false true h13nb (by
        have hno9 : ¬ (x + m + 2 ≤ x + m + ↑a + 1 ∧ x + m + ↑a + 1 < x + m + 2 + ↑(a - 1)) := by omega
        dsimp only [t9, t8]
        rw [ite_eq_right hno9, ite_eq_right (by omega), ht7_eq]
        have h1 : ¬ (x ≤ x + m + ↑a + 1 ∧ x + m + ↑a + 1 ≤ x + m) := by omega
        have h2 : ¬ (x + m + 1 ≤ x + m + ↑a + 1 ∧ x + m + ↑a + 1 ≤ x + m + ↑a) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, band_eval]
        have hband : x ≤ x + m + ↑a + 1 ∧ x + m + ↑a + 1 ≤ x + m + d := by omega
        have hlt : ¬ (x + m + ↑a + 1 < x + ((m - k : ℕ) : ℤ)) := by omega
        have hne : x + m + ↑a + 1 ≠ x + m := by omega
        rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne]
        exact decide_eq_succ a)
        (by simp; omega) (by omega) (by omega) (by decide)
      set t10 : ℤ → Bool := fun j => if j = x + m + ↑a + 1 then false else t9 j
      have s11 := runR 5 true false h5t (by decide) (d - a - 1) (x + m + ↑a + 2) t10 (by omega) (by omega) (by
        intro j hj1 hj2
        have hne10 : j ≠ x + m + ↑a + 1 := by omega
        have hno9 : ¬ (x + m + 2 ≤ j ∧ j < x + m + 2 + ↑(a - 1)) := by omega
        have hne8 : j ≠ x + m + 1 := by omega
        dsimp only [t10, t9, t8]
        rw [ite_eq_right hne10, ite_eq_right hno9, ite_eq_right hne8, ht7_eq]
        have h1 : ¬ (x ≤ j ∧ j ≤ x + m) := by omega
        have h2 : ¬ (x + m + 1 ≤ j ∧ j ≤ x + m + ↑a) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, band_eval]
        have hband : x ≤ j ∧ j ≤ x + m + d := by omega
        have hlt : ¬ (j < x + ((m - k : ℕ) : ℤ)) := by omega
        have hne : j ≠ x + m := by omega
        rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne]
        exact decide_ge_succ j a (by omega))
      have h11_pos : x + m + ↑a + 2 + ↑(d - a - 1) = x + m + ↑d + 1 := by omega
      set t11 : ℤ → Bool := fun j =>
        if x + m + ↑a + 2 ≤ j ∧ j < x + m + ↑a + 2 + ↑(d - a - 1) then false else t10 j
      have s12 := seg1S 5 12 (x + m + ↑d + 1) (x + m + ↑d) t11 false false false h5f (by
        have hno11 : ¬ (x + m + ↑a + 2 ≤ x + m + ↑d + 1 ∧ x + m + ↑d + 1 < x + m + ↑a + 2 + ↑(d - a - 1)) := by omega
        have hne10 : x + m + ↑d + 1 ≠ x + m + ↑a + 1 := by omega
        have hno9 : ¬ (x + m + 2 ≤ x + m + ↑d + 1 ∧ x + m + ↑d + 1 < x + m + 2 + ↑(a - 1)) := by omega
        have hne8 : x + m + ↑d + 1 ≠ x + m + 1 := by omega
        dsimp only [t11, t10, t9, t8]
        rw [ite_eq_right hno11, ite_eq_right hne10, ite_eq_right hno9, ite_eq_right hne8, ht7_eq]
        have h1 : ¬ (x ≤ x + m + ↑d + 1 ∧ x + m + ↑d + 1 ≤ x + m) := by omega
        have h2 : ¬ (x + m + 1 ≤ x + m + ↑d + 1 ∧ x + m + ↑d + 1 ≤ x + m + ↑a) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, band_eval]
        have hband : ¬ (x ≤ x + m + ↑d + 1 ∧ x + m + ↑d + 1 ≤ x + m + d) := by omega
        rw [ite_eq_right hband, hfxr])
        (by simp) (by omega) (by omega) (by decide)
      set t12 : ℤ → Bool := fun j => if j = x + m + ↑d + 1 then false else t11 j
      have s13 := seg1_12f 6 (x + m + ↑d) (x + m + ↑d - 1) t12 (!b) false h12f (by
        dsimp only [t12, t11, t10]
        rw [ite_eq_right (by omega)]
        by_cases hlast : a = d - 1
        · have hno11 : ¬ (x + m + ↑a + 2 ≤ x + m + ↑d ∧ x + m + ↑d < x + m + ↑a + 2 + ↑(d - a - 1)) := by omega
          have heq10 : x + m + ↑d = x + m + ↑a + 1 := by omega
          rw [ite_eq_right hno11, ite_eq_left heq10]
        · have hin11 : x + m + ↑a + 2 ≤ x + m + ↑d ∧ x + m + ↑d < x + m + ↑a + 2 + ↑(d - a - 1) := by omega
          rw [ite_eq_left hin11])
        (by simp [sub_eq_add_neg]) (by omega) (by omega)
      have s9' := segCast s9 rfl (mkZ rfl h9_pos fun _ => rfl) rfl
      have s11' := segCast s11 rfl (mkZ rfl h11_pos fun _ => rfl) rfl
      refine segCast (segApp (segApp (segApp (segApp (segApp (segApp hmid s8) s9') s10) s11') s12) s13)
        rfl ?_ ?_
      · dsimp only [finish]; rw [ite_eq_right hdvd]
        refine mkZ rfl (by omega) fun j => ?_
        dsimp only [t12, t11, t10, t9, t8]
        by_cases hjeq : j = x + m + ↑d
        · rw [ite_eq_left hjeq, band_eval]
          have hband : x ≤ j ∧ j ≤ x + m + d := by omega
          have hlt : ¬ (j < x + (((m + 1) - 0 : ℕ) : ℤ)) := by omega
          have hne : j ≠ x + ↑(m + 1) := by omega
          rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne, hjeq]
          exact (decide_eq_m1_d2 hd2).symm
        · rw [ite_eq_right hjeq]
          by_cases hjr : j = x + m + ↑d + 1
          · rw [ite_eq_left hjr, band_eval]
            have hband : ¬ (x ≤ j ∧ j ≤ x + m + d) := by omega
            rw [ite_eq_right hband, hjr, hfxr]
          · rw [ite_eq_right hjr]
            by_cases hwin1 : x + m + ↑a + 2 ≤ j ∧ j < x + m + ↑a + 2 + ↑(d - a - 1)
            · rw [ite_eq_left hwin1, band_eval]
              have hband : x ≤ j ∧ j ≤ x + m + d := by omega
              have hlt : ¬ (j < x + (((m + 1) - 0 : ℕ) : ℤ)) := by omega
              have hne : j ≠ x + ↑(m + 1) := by omega
              have hle : ¬ (x + ↑(m + 1) + ↑(d - 2) + 1 + δ ≤ j) := by
                rcases hδ_cases with h | h <;> omega
              rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne, ite_eq_right hle]
            · rw [ite_eq_right hwin1]
              by_cases hj10 : j = x + m + ↑a + 1
              · rw [ite_eq_left hj10, band_eval]
                have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                have hlt : ¬ (j < x + (((m + 1) - 0 : ℕ) : ℤ)) := by omega
                have hne : j ≠ x + ↑(m + 1) := by omega
                have hle : ¬ (x + ↑(m + 1) + ↑(d - 2) + 1 + δ ≤ j) := by
                  rcases hδ_cases with h | h <;> omega
                rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne, ite_eq_right hle]
              · rw [ite_eq_right hj10]
                by_cases hwin2 : x + m + 2 ≤ j ∧ j < x + m + 2 + ↑(a - 1)
                · rw [ite_eq_left hwin2, band_eval]
                  have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                  have hlt : ¬ (j < x + (((m + 1) - 0 : ℕ) : ℤ)) := by omega
                  have hne : j ≠ x + ↑(m + 1) := by omega
                  have hle : ¬ (x + ↑(m + 1) + ↑(d - 2) + 1 + δ ≤ j) := by
                    rcases hδ_cases with h | h <;> omega
                  rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_right hne, ite_eq_right hle]
                · rw [ite_eq_right hwin2]
                  by_cases hj8 : j = x + m + 1
                  · rw [ite_eq_left hj8, band_eval]
                    have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                    have hlt : ¬ (j < x + (((m + 1) - 0 : ℕ) : ℤ)) := by omega
                    have heq : j = x + ↑(m + 1) := by omega
                    rw [ite_eq_left hband, ite_eq_right hlt, ite_eq_left heq]
                  · rw [ite_eq_right hj8, ht7_eq]
                    by_cases hL : x ≤ j ∧ j ≤ x + m
                    · rw [ite_eq_left hL, band_eval]
                      have hband : x ≤ j ∧ j ≤ x + m + d := by omega
                      have hlt : j < x + (((m + 1) - 0 : ℕ) : ℤ) := by omega
                      rw [ite_eq_left hband, ite_eq_left hlt]
                    · rw [ite_eq_right hL]
                      have hnoR : ¬ (x + m + 1 ≤ j ∧ j ≤ x + m + ↑a) := by omega
                      rw [ite_eq_right hnoR, band_eval, band_eval]
                      have hband : ¬ (x ≤ j ∧ j ≤ x + m + d) := by omega
                      rw [ite_eq_right hband, ite_eq_right hband]
      · rw [ite_eq_right hdvd]; omega
  exact segCast (segApp (reach (m - 1) (by omega) (by omega)) last_sweep) rfl rfl (by dsimp only [price, cost]; omega)
