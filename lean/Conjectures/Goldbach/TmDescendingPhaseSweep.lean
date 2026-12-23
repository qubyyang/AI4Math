import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.TmDescendingPhaseSweep : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (v r : Bool) (s : Fin 18) => some (v,r,s)
    let step := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    ∀ r b : Bool,
    T 6 false = a b false 6 → T 6 true = a (!r) false 7 →
    T 7 false = a r false 7 → T 7 true = a r false 8 →
    T 8 true = a true true 11 → T 8 false = a false true 0 →
    T 11 r = a false true 11 → T 11 (!r) = a true true 5 →
    T 5 b = a false true 5 → T 5 (!b) = a true false 12 →
    T 12 false = a (!b) false 6 → T 12 true = a true true 1 →
    T 1 true = a false true 1 → T 1 false = a false false 12 →
    T 0 r = a true true 0 → T 0 (!r) = a true true 10 →
    T 10 b = a false true 13 → T 10 (!b) = a true true 3 →
    T 13 b = a false true 5 →
    ∀ (x : ℤ) (f : ℤ → Bool) (m d z : ℕ), 0 < m → 0 < d →
    f (x-1) = false → f (x+m+d+1) = false →
    let band := fun (g : ℤ → Bool) i => if x ≤ i ∧ i ≤ x+m+d then g i else f i
    let α := fun t : ℕ => (d-t % d) % d
    let atG := fun t : ℕ =>
      let j : ℤ := x+m+α t
      ((6,x+m+α t,band (fun i =>
        if x+m < i ∧ i ≤ j then false else if i=j+1 then !b else true)) : Z)
    let y := α (z+m-1)
    let fee := (∑ i ∈ Finset.range m,
      (2*i+2*α (z+i)+7+(if α (z+i)=0 then d+2 else 0))) -
      (if y=0 then d+3 else if y=1 then 2 else 0)
    let tgt : Z := if y=0 then (3,x+m+2,band (fun _ => true)) else
      if y=1 then (13,x+m+2,band (fun i =>
        if i=x+m+1 then false else if i=x+m+2 then !b else true))
      else atG (z+m)
    0 < fee ∧ ∃ v : ℕ → Z, v 0=atG z ∧ v fee=tgt ∧
      ∀ i < fee, step (v i) = some (v (i+1)) ∧
        x-1 ≤ (v i).2.1 ∧ (v i).2.1 ≤ x+m+d+1 ∧
        ((v i).1 ∈ ({0,1,5,6,7,8,10,11,12} : Finset (Fin 18)) ∨
          ((v i).1=13 ∧ (v i).2.2 (v i).2.1=b))) := by
  classical
  intro T Z a step r b h6f h6t h7f h7t h8t h8f h11r h11nr h5b h5nb h12f h12t h1t h1f h0r h0nr h10b h10nb h13b
    x f m d z hm hd hfx hfxr band α atG y fee tgt
  let ok : Z → Prop := fun w =>
    x - 1 ≤ w.2.1 ∧ w.2.1 ≤ x + m + d + 1 ∧
      (w.1 ∈ ({0,1,5,6,7,8,10,11,12} : Finset (Fin 18)) ∨ (w.1 = 13 ∧ w.2.2 w.2.1 = b))
  let Seg : Z → Z → ℕ → Prop := fun w₁ w₂ n =>
    ∃ v : ℕ → Z, v 0 = w₁ ∧ v n = w₂ ∧ ∀ i < n, step (v i) = some (v (i + 1)) ∧ ok (v i)
  have mkZ : ∀ {s₁ s₂ : Fin 18} {p₁ p₂ : ℤ} {t₁ t₂ : ℤ → Bool},
      s₁ = s₂ → p₁ = p₂ → (∀ i, t₁ i = t₂ i) → ((s₁, p₁, t₁) : Z) = (s₂, p₂, t₂) := by
    intro s₁ s₂ p₁ p₂ t₁ t₂ hs hp ht
    subst hs; subst hp
    have : t₁ = t₂ := funext ht
    subst this; rfl
  have seg0 : ∀ w, Seg w w 0 := fun w =>
    ⟨fun _ => w, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have seg1 : ∀ {w₁ w₂}, step w₁ = some w₂ → ok w₁ → Seg w₁ w₂ 1 := by
    intro w₁ w₂ hs hok
    refine ⟨fun i => if i = 0 then w₁ else w₂, rfl, by simp, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using And.intro hs hok
  have segApp : ∀ {w₁ w₂ w₃ n₁ n₂}, Seg w₁ w₂ n₁ → Seg w₂ w₃ n₂ → Seg w₁ w₃ (n₁ + n₂) := by
    intro w₁ w₂ w₃ n₁ n₂ ⟨v₁, hv10, hv1n, h1⟩ ⟨v₂, hv20, hv2n, h2⟩
    refine ⟨fun i => if i < n₁ then v₁ i else v₂ (i - n₁), ?_, ?_, ?_⟩
    · by_cases h : 0 < n₁
      · simp [h, hv10]
      · have hn : n₁ = 0 := by omega
        subst hn
        simp [← hv1n, hv10, hv20]
    · simp [hv2n]
    · intro i hi
      by_cases h : i < n₁
      · have h1i := h1 i h
        by_cases h' : i + 1 < n₁
        · simp only [h, h', ite_true, and_self]
          exact h1i
        · have heq : i + 1 = n₁ := by omega
          simp only [h, h', ite_true, ite_false]
          rw [heq, Nat.sub_self, hv20, ← hv1n, ← heq]
          exact h1i
      · have hi2 : i - n₁ < n₂ := by omega
        have heq : i + 1 - n₁ = i - n₁ + 1 := by omega
        have h' : ¬ i + 1 < n₁ := by omega
        simp only [h, h', ite_false, heq, and_self]
        exact h2 (i - n₁) hi2
  have segCast : ∀ {w₁ w₂ w₁' w₂' n n'}, Seg w₁ w₂ n → w₁ = w₁' → w₂ = w₂' → n = n' → Seg w₁' w₂' n' := by
    intro w₁ w₂ w₁' w₂' n n' h hw1 hw2 hn
    subst hw1; subst hw2; subst hn; exact h
  have stepOf : ∀ (s s' : Fin 18) (p : ℤ) (tp : ℤ → Bool) (rd wr dir : Bool),
      T s rd = a wr dir s' → tp p = rd →
      step (s, p, tp) = some (s', p + (if dir then 1 else -1 : ℤ), fun i => if i = p then wr else tp i) := by
    intro s s' p tp rd wr dir hT htp
    change (T s (tp p)).map (fun (v, r0, s0) =>
      (s0, p + (if r0 then 1 else -1 : ℤ), fun i => if i = p then v else tp i)) = _
    rw [htp, hT]
    rfl
  have seg1S : ∀ (s s' : Fin 18) (p p' : ℤ) (tp : ℤ → Bool) (rd wr dir : Bool),
      T s rd = a wr dir s' → tp p = rd → p' = p + (if dir then 1 else -1 : ℤ) →
      x - 1 ≤ p → p ≤ x + m + d + 1 →
      s ∈ ({0,1,5,6,7,8,10,11,12} : Finset (Fin 18)) →
      Seg (s, p, tp) (s', p', fun i => if i = p then wr else tp i) 1 := by
    intro s s' p p' tp rd wr dir hT htp hp' hlo hhi hs
    subst hp'
    exact seg1 (stepOf s s' p tp rd wr dir hT htp) ⟨hlo, hhi, Or.inl hs⟩
  have runL : ∀ (s : Fin 18) (rd wr : Bool), T s rd = a wr false s →
      s ∈ ({0,1,5,6,7,8,10,11,12} : Finset (Fin 18)) →
      ∀ (n : ℕ) (p : ℤ) (tp : ℤ → Bool),
        x - 1 ≤ p - n + 1 → p ≤ x + m + d + 1 →
        (∀ i : ℤ, p - n < i → i ≤ p → tp i = rd) →
        Seg (s, p, tp) (s, p - n, fun i => if p - n < i ∧ i ≤ p then wr else tp i) n := by
    intro s rd wr hT hs n
    induction n with
    | zero =>
      intro p tp _ _ _
      refine segCast (seg0 _) rfl (mkZ rfl (by simp) fun i => ?_) rfl
      have hf : ¬ (p - (0 : ℕ) < i ∧ i ≤ p) := by simp
      simp only [hf, ite_false, and_self]
    | succ k ih =>
      intro p tp hlo hhi htp
      have h1 := seg1S s s p (p - 1) tp rd wr false hT (htp p (by omega) le_rfl) (by simp [sub_eq_add_neg])
        (by omega) hhi hs
      have h2 := ih (p - 1) (fun i => if i = p then wr else tp i) (by omega) (by omega) (by
        intro i hi1 hi2
        have hne : i ≠ p := by omega
        simp only [hne, ite_false, and_self]
        exact htp i (by omega) (by omega))
      refine segCast (segApp h1 h2) rfl (mkZ rfl (by omega) fun i => ?_) (by omega)
      by_cases hA : p - 1 - ↑k < i ∧ i ≤ p - 1
      · have hB : p - ↑(k + 1) < i ∧ i ≤ p := by omega
        rw [ite_eq_left hA, ite_eq_left hB]
      · by_cases hC : i = p
        · have hB : p - ↑(k + 1) < i ∧ i ≤ p := by omega
          rw [ite_eq_right hA, ite_eq_left hC, ite_eq_left hB]
        · have hB : ¬ (p - ↑(k + 1) < i ∧ i ≤ p) := by omega
          simp only [hA, hB, hC, ite_false, and_self]
  have runR : ∀ (s : Fin 18) (rd wr : Bool), T s rd = a wr true s →
      s ∈ ({0,1,5,6,7,8,10,11,12} : Finset (Fin 18)) →
      ∀ (n : ℕ) (p : ℤ) (tp : ℤ → Bool),
        x - 1 ≤ p → p + n - 1 ≤ x + m + d + 1 →
        (∀ i : ℤ, p ≤ i → i < p + n → tp i = rd) →
        Seg (s, p, tp) (s, p + n, fun i => if p ≤ i ∧ i < p + n then wr else tp i) n := by
    intro s rd wr hT hs n
    induction n with
    | zero =>
      intro p tp _ _ _
      refine segCast (seg0 _) rfl (mkZ rfl (by simp) fun i => ?_) rfl
      have hf : ¬ (p ≤ i ∧ i < p + (0 : ℕ)) := by simp
      simp only [hf, ite_false, and_self]
    | succ k ih =>
      intro p tp hlo hhi htp
      have h1 := seg1S s s p (p + 1) tp rd wr true hT (htp p le_rfl (by omega)) (by simp)
        hlo (by omega) hs
      have h2 := ih (p + 1) (fun i => if i = p then wr else tp i) (by omega) (by omega) (by
        intro i hi1 hi2
        have hne : i ≠ p := by omega
        simp only [hne, ite_false, and_self]
        exact htp i (by omega) (by omega))
      refine segCast (segApp h1 h2) rfl (mkZ rfl (by omega) fun i => ?_) (by omega)
      by_cases hA : p + 1 ≤ i ∧ i < p + 1 + ↑k
      · have hB : p ≤ i ∧ i < p + ↑(k + 1) := by omega
        rw [ite_eq_left hA, ite_eq_left hB]
      · by_cases hC : i = p
        · have hB : p ≤ i ∧ i < p + ↑(k + 1) := by omega
          rw [ite_eq_right hA, ite_eq_left hC, ite_eq_left hB]
        · have hB : ¬ (p ≤ i ∧ i < p + ↑(k + 1)) := by omega
          simp only [hA, hB, hC, ite_false, and_self]
  have alpha_lt : ∀ t : ℕ, α t < d := fun t => Nat.mod_lt _ hd
  have alpha_succ : ∀ t : ℕ, α (t + 1) = if α t = 0 then d - 1 else α t - 1 := by
    intro t
    change (d - (t + 1) % d) % d = if (d - t % d) % d = 0 then d - 1 else (d - t % d) % d - 1
    have hlt : t % d < d := Nat.mod_lt t hd
    by_cases h0 : t % d = 0
    · have ha0 : (d - t % d) % d = 0 := by simp [h0]
      simp only [ha0, ite_true, and_self]
      by_cases hd1 : d = 1
      · subst hd1; simp [Nat.mod_one]
      · have hmod : (t + 1) % d = 1 := by
          rw [Nat.add_mod, h0, zero_add, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        exact Nat.mod_eq_of_lt (by omega)
    · have ha : (d - t % d) % d = d - t % d := Nat.mod_eq_of_lt (by omega)
      have hane : (d - t % d) % d ≠ 0 := by rw [ha]; omega
      have hne0 : d - t % d ≠ 0 := by omega
      simp only [hane, ite_false, ha, hne0]
      by_cases hlast : t % d + 1 = d
      · have hmod : (t + 1) % d = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega), hlast, Nat.mod_self]
        rw [hmod, Nat.sub_zero, Nat.mod_self]
        omega
      · have hmod : (t + 1) % d = t % d + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hlt2 : d - (t % d + 1) < d := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        omega
  let sweepTape : ℕ → ℤ → Bool := fun k =>
    let j : ℤ := x + m + α (z + k)
    band (fun i =>
      if x + m - k ≤ i ∧ i < x + m then false
      else if x + m < i ∧ i ≤ j then false
      else if i = j + 1 then !b
      else true)
  let atSweep : ℕ → Z := fun k => (6, x + m + α (z + k), sweepTape k)
  let cost : ℕ → ℕ := fun k => 2 * k + 2 * α (z + k) + 7 + (if α (z + k) = 0 then d + 2 else 0)
  have h0_eq : atSweep 0 = atG z := by
    refine mkZ rfl (by simp) fun i => ?_
    dsimp only [sweepTape, band]
    by_cases h1 : x ≤ i ∧ i ≤ x + m + d
    · have hno : ¬ (x + m - ↑(0 : ℕ) ≤ i ∧ i < x + m) := by simp
      simp only [h1, hno, Nat.add_zero, ite_true, ite_false, and_self]
    · simp only [h1, ite_false, and_self]
  have step_nonlast : ∀ k : ℕ, k + 1 < m →
      Seg (atSweep k) (atSweep (k + 1)) (cost k) := by
    intro k hk
    set ak := α (z + k) with hak_def
    have hak_lt : ak < d := alpha_lt (z + k)
    have hak_succ : α (z + (k + 1)) = if ak = 0 then d - 1 else ak - 1 := by
      have : z + (k + 1) = z + k + 1 := by omega
      rw [this, alpha_succ]
    set j : ℤ := x + m + ak
    let t0 : ℤ → Bool := sweepTape k
    have s1 := runL 6 false b h6f (by decide) ak j t0 (by omega) (by omega) (by
      intro i hi1 hi2
      have hband : x ≤ i ∧ i ≤ x + m + d := by omega
      have hle : x + m < i ∧ i ≤ j := by omega
      have hno : ¬ (x + m - ↑k ≤ i ∧ i < x + m) := by omega
      dsimp only [t0, sweepTape, band]
      change (if x ≤ i ∧ i ≤ x + m + d then
        if x + m - ↑k ≤ i ∧ i < x + m then false
        else if x + m < i ∧ i ≤ j then false
        else if i = j + 1 then !b else true else f i) = false
      simp only [hband, hno, hle, ite_true, ite_false, and_self])
    set t1 : ℤ → Bool := fun i => if j - ak < i ∧ i ≤ j then b else t0 i
    have h1_pos : j - ak = x + m := by omega
    have s2 := seg1S 6 7 (x + m) (x + m - 1) t1 true (!r) false h6t (by
      have hno1 : ¬ (j - ak < x + m ∧ x + m ≤ j) := by omega
      have hband : x ≤ x + m ∧ x + m ≤ x + m + d := by omega
      have hno2 : ¬ (x + m - ↑k ≤ x + m ∧ x + m < x + m) := by omega
      have hno3 : ¬ (x + m < x + m ∧ x + m ≤ j) := by omega
      have hno4 : ¬ (x + m = j + 1) := by omega
      change (if j - ak < x + m ∧ x + m ≤ j then b else
        if x ≤ x + m ∧ x + m ≤ x + m + d then
          if x + m - ↑k ≤ x + m ∧ x + m < x + m then false
          else if x + m < x + m ∧ x + m ≤ j then false
          else if x + m = j + 1 then !b else true else f (x + m)) = true
      simp only [hno1, hband, hno2, hno3, hno4, ite_true, ite_false, and_self]) (by simp [sub_eq_add_neg])
      (by omega) (by omega) (by decide)
    set t2 : ℤ → Bool := fun i => if i = x + m then !r else t1 i
    have s3 := runL 7 false r h7f (by decide) k (x + m - 1) t2 (by omega) (by omega) (by
      intro i hi1 hi2
      have hne : i ≠ x + m := by omega
      have hno1 : ¬ (j - ak < i ∧ i ≤ j) := by omega
      have hband : x ≤ i ∧ i ≤ x + m + d := by omega
      have hin : x + m - ↑k ≤ i ∧ i < x + m := by omega
      change (if i = x + m then !r else
        if j - ak < i ∧ i ≤ j then b else
        if x ≤ i ∧ i ≤ x + m + d then
          if x + m - ↑k ≤ i ∧ i < x + m then false
          else if x + m < i ∧ i ≤ j then false
          else if i = j + 1 then !b else true else f i) = false
      simp only [hne, hno1, hband, hin, ite_true, ite_false, and_self])
    set t3 : ℤ → Bool := fun i => if x + m - 1 - k < i ∧ i ≤ x + m - 1 then r else t2 i
    have s4 := seg1S 7 8 (x + m - 1 - k) (x + m - 2 - k) t3 true r false h7t (by
      have hno0 : ¬ (x + m - 1 - ↑k < x + m - 1 - ↑k ∧ x + m - 1 - ↑k ≤ x + m - 1) := by omega
      have hne : x + m - 1 - ↑k ≠ x + m := by omega
      have hno1 : ¬ (j - ak < x + m - 1 - ↑k ∧ x + m - 1 - ↑k ≤ j) := by omega
      have hband : x ≤ x + m - 1 - ↑k ∧ x + m - 1 - ↑k ≤ x + m + d := by omega
      have hno2 : ¬ (x + m - ↑k ≤ x + m - 1 - ↑k ∧ x + m - 1 - ↑k < x + m) := by omega
      have hno3 : ¬ (x + m < x + m - 1 - ↑k ∧ x + m - 1 - ↑k ≤ j) := by omega
      have hno4 : ¬ (x + m - 1 - ↑k = j + 1) := by omega
      change (if x + m - 1 - ↑k < x + m - 1 - ↑k ∧ x + m - 1 - ↑k ≤ x + m - 1 then r else
        if x + m - 1 - ↑k = x + m then !r else
        if j - ak < x + m - 1 - ↑k ∧ x + m - 1 - ↑k ≤ j then b else
        if x ≤ x + m - 1 - ↑k ∧ x + m - 1 - ↑k ≤ x + m + d then
          if x + m - ↑k ≤ x + m - 1 - ↑k ∧ x + m - 1 - ↑k < x + m then false
          else if x + m < x + m - 1 - ↑k ∧ x + m - 1 - ↑k ≤ j then false
          else if x + m - 1 - ↑k = j + 1 then !b else true else f (x + m - 1 - ↑k)) = true
      simp only [hno0, hne, hno1, hband, hno2, hno3, hno4, ite_true, ite_false, and_self])
      (by simp; omega) (by omega) (by omega) (by decide)
    set t4 : ℤ → Bool := fun i => if i = x + m - 1 - k then r else t3 i
    have s5 := seg1S 8 11 (x + m - 2 - k) (x + m - 1 - k) t4 true true true h8t (by
      have hne0 : x + m - 2 - ↑k ≠ x + m - 1 - ↑k := by omega
      have hno0 : ¬ (x + m - 1 - ↑k < x + m - 2 - ↑k ∧ x + m - 2 - ↑k ≤ x + m - 1) := by omega
      have hne1 : x + m - 2 - ↑k ≠ x + m := by omega
      have hno1 : ¬ (j - ak < x + m - 2 - ↑k ∧ x + m - 2 - ↑k ≤ j) := by omega
      have hband : x ≤ x + m - 2 - ↑k ∧ x + m - 2 - ↑k ≤ x + m + d := by omega
      have hno2 : ¬ (x + m - ↑k ≤ x + m - 2 - ↑k ∧ x + m - 2 - ↑k < x + m) := by omega
      have hno3 : ¬ (x + m < x + m - 2 - ↑k ∧ x + m - 2 - ↑k ≤ j) := by omega
      have hno4 : ¬ (x + m - 2 - ↑k = j + 1) := by omega
      change (if x + m - 2 - ↑k = x + m - 1 - ↑k then r else
        if x + m - 1 - ↑k < x + m - 2 - ↑k ∧ x + m - 2 - ↑k ≤ x + m - 1 then r else
        if x + m - 2 - ↑k = x + m then !r else
        if j - ak < x + m - 2 - ↑k ∧ x + m - 2 - ↑k ≤ j then b else
        if x ≤ x + m - 2 - ↑k ∧ x + m - 2 - ↑k ≤ x + m + d then
          if x + m - ↑k ≤ x + m - 2 - ↑k ∧ x + m - 2 - ↑k < x + m then false
          else if x + m < x + m - 2 - ↑k ∧ x + m - 2 - ↑k ≤ j then false
          else if x + m - 2 - ↑k = j + 1 then !b else true else f (x + m - 2 - ↑k)) = true
      simp only [hne0, hno0, hne1, hno1, hband, hno2, hno3, hno4, ite_true, ite_false, and_self])
      (by simp; omega) (by omega) (by omega) (by decide)
    set t5 : ℤ → Bool := fun i => if i = x + m - 2 - k then true else t4 i
    have s6 := runR 11 r false h11r (by decide) (k + 1) (x + m - 1 - k) t5 (by omega) (by omega) (by
      intro i hi1 hi2
      have hne5 : i ≠ x + m - 2 - ↑k := by omega
      by_cases heq : i = x + m - 1 - ↑k
      · dsimp only [t5, t4]; rw [ite_eq_right hne5, ite_eq_left heq]
      · have hin3 : x + m - 1 - ↑k < i ∧ i ≤ x + m - 1 := by omega
        dsimp only [t5, t4, t3]; simp only [hne5, heq, hin3, ite_false, ite_true, and_self])
    set t6 : ℤ → Bool := fun i => if x + m - 1 - k ≤ i ∧ i < x + m - 1 - k + ↑(k + 1) then false else t5 i
    have h6_pos : x + m - 1 - ↑k + ↑(k + 1) = x + m := by omega
    have s7 := seg1S 11 5 (x + m) (x + m + 1) t6 (!r) true true h11nr (by
      have hno6 : ¬ (x + m - 1 - ↑k ≤ x + m ∧ x + m < x + m - 1 - ↑k + ↑(k + 1)) := by omega
      have hne5 : x + m ≠ x + m - 2 - ↑k := by omega
      have hne4 : x + m ≠ x + m - 1 - ↑k := by omega
      have hno3 : ¬ (x + m - 1 - ↑k < x + m ∧ x + m ≤ x + m - 1) := by omega
      dsimp only [t6, t5, t4, t3, t2]
      simp only [hno6, hne5, hne4, hno3, ite_false, ite_true, and_self]) (by simp) (by omega) (by omega) (by decide)
    set t7 : ℤ → Bool := fun i => if i = x + m then true else t6 i
    have hpre : Seg (atSweep k) (5, x + m + 1, t7) (ak + 1 + k + 1 + 1 + (k + 1) + 1) := by
      have s1' := segCast s1 rfl (mkZ rfl h1_pos fun _ => rfl) rfl
      have s6' := segCast s6 rfl (mkZ rfl h6_pos fun _ => rfl) rfl
      exact segApp (segApp (segApp (segApp (segApp (segApp s1' s2) s3) s4) s5) s6') s7
    have ht7_eq : ∀ i : ℤ, t7 i = band (fun q =>
        if x + m - ↑(k + 1) ≤ q ∧ q < x + m then false
        else if x + m < q ∧ q ≤ j then b
        else if q = j + 1 then !b
        else true) i := by
      intro i
      change (if i = x + m then true else
        if x + m - 1 - ↑k ≤ i ∧ i < x + m - 1 - ↑k + ↑(k + 1) then false else
        if i = x + m - 2 - ↑k then true else
        if i = x + m - 1 - ↑k then r else
        if x + m - 1 - ↑k < i ∧ i ≤ x + m - 1 then r else
        if i = x + m then !r else
        if j - ak < i ∧ i ≤ j then b else
        if x ≤ i ∧ i ≤ x + m + d then
          if x + m - ↑k ≤ i ∧ i < x + m then false
          else if x + m < i ∧ i ≤ j then false
          else if i = j + 1 then !b else true else f i) =
        (if x ≤ i ∧ i ≤ x + m + d then
          if x + m - ↑(k + 1) ≤ i ∧ i < x + m then false
          else if x + m < i ∧ i ≤ j then b
          else if i = j + 1 then !b else true else f i)
      by_cases hxm : i = x + m
      · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
        have hnoL : ¬ (x + m - ↑(k + 1) ≤ i ∧ i < x + m) := by omega
        have hnoM : ¬ (x + m < i ∧ i ≤ j) := by omega
        have hnoJ : ¬ (i = j + 1) := by omega
        rw [ite_eq_left hxm, ite_eq_left hband, ite_eq_right hnoL, ite_eq_right hnoM, ite_eq_right hnoJ]
      · by_cases hL : x + m - ↑(k + 1) ≤ i ∧ i < x + m
        · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
          have h6 : x + m - 1 - ↑k ≤ i ∧ i < x + m - 1 - ↑k + ↑(k + 1) := by omega
          simp only [hxm, hL, hband, h6, ite_true, ite_false, and_self]
        · have h6 : ¬ (x + m - 1 - ↑k ≤ i ∧ i < x + m - 1 - ↑k + ↑(k + 1)) := by omega
          by_cases h5eq : i = x + m - 2 - ↑k
          · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
            have hnoM : ¬ (x + m < i ∧ i ≤ j) := by omega
            have hnoJ : ¬ (i = j + 1) := by omega
            rw [ite_eq_right hxm, ite_eq_right h6, ite_eq_left h5eq, ite_eq_right hL, ite_eq_left hband, ite_eq_right hnoM, ite_eq_right hnoJ]
          · have h4 : i ≠ x + m - 1 - ↑k := by omega
            have h3 : ¬ (x + m - 1 - ↑k < i ∧ i ≤ x + m - 1) := by omega
            simp only [hxm, h6, h5eq, h4, h3, hL, ite_false, and_self]
            by_cases hM : x + m < i ∧ i ≤ j
            · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
              have h1 : j - ↑ak < i ∧ i ≤ j := by omega
              simp only [hM, hband, h1, ite_true, and_self]
            · have h1 : ¬ (j - ↑ak < i ∧ i ≤ j) := by omega
              have hnoK : ¬ (x + m - ↑k ≤ i ∧ i < x + m) := by omega
              simp only [hM, h1, hnoK, ite_false, and_self]
    by_cases ha0 : ak = 0
    · have hj : j = x + m := by omega
      have s8 := seg1S 5 12 (x + m + 1) (x + m) t7 (!b) true false h5nb (by
        rw [ht7_eq]
        have hband : x ≤ x + m + 1 ∧ x + m + 1 ≤ x + m + d := by omega
        have hnoL : ¬ (x + m - ↑(k + 1) ≤ x + m + 1 ∧ x + m + 1 < x + m) := by omega
        have hnoM : ¬ (x + m < x + m + 1 ∧ x + m + 1 ≤ j) := by omega
        have heqJ : x + m + 1 = j + 1 := by omega
        dsimp only [band]; rw [ite_eq_left hband, ite_eq_right hnoL, ite_eq_right hnoM, ite_eq_left heqJ])
        (by simp [sub_eq_add_neg]) (by omega) (by omega) (by decide)
      set t8 : ℤ → Bool := fun i => if i = x + m + 1 then true else t7 i
      have s9 := seg1S 12 1 (x + m) (x + m + 1) t8 true true true h12t (by
        have hne : x + m ≠ x + m + 1 := by omega
        dsimp only [t8]; rw [ite_eq_right hne, ht7_eq]
        have hband : x ≤ x + m ∧ x + m ≤ x + m + d := by omega
        have hnoL : ¬ (x + m - ↑(k + 1) ≤ x + m ∧ x + m < x + m) := by omega
        have hnoM : ¬ (x + m < x + m ∧ x + m ≤ j) := by omega
        have hnoJ : ¬ (x + m = j + 1) := by omega
        dsimp only [band]; rw [ite_eq_left hband, ite_eq_right hnoL, ite_eq_right hnoM, ite_eq_right hnoJ])
        (by simp) (by omega) (by omega) (by decide)
      set t9 : ℤ → Bool := fun i => if i = x + m then true else t8 i
      have s10 := runR 1 true false h1t (by decide) d (x + m + 1) t9 (by omega) (by omega) (by
        intro i hi1 hi2
        by_cases hi : i = x + m + 1
        · have hne9 : i ≠ x + m := by omega
          dsimp only [t9, t8]; rw [ite_eq_right hne9, ite_eq_left hi]
        · have hne9 : i ≠ x + m := by omega
          dsimp only [t9, t8]; rw [ite_eq_right hne9, ite_eq_right hi, ht7_eq]
          have hband : x ≤ i ∧ i ≤ x + m + d := by omega
          have hno1 : ¬ (x + m - ↑(k + 1) ≤ i ∧ i < x + m) := by omega
          have hno2 : ¬ (x + m < i ∧ i ≤ j) := by omega
          have hno3 : ¬ (i = j + 1) := by omega
          dsimp only [band]; simp only [hband, hno1, hno2, hno3, ite_true, ite_false, and_self])
      set t10 : ℤ → Bool := fun i => if x + m + 1 ≤ i ∧ i < x + m + 1 + ↑d then false else t9 i
      have h10_pos : x + m + 1 + ↑d = x + m + d + 1 := by omega
      have s11 := seg1S 1 12 (x + m + d + 1) (x + m + d) t10 false false false h1f (by
        have hno10 : ¬ (x + m + 1 ≤ x + m + d + 1 ∧ x + m + d + 1 < x + m + 1 + ↑d) := by omega
        have hne9 : x + m + d + 1 ≠ x + m := by omega
        have hne8 : x + m + d + 1 ≠ x + m + 1 := by omega
        dsimp only [t10, t9, t8]; rw [ite_eq_right hno10, ite_eq_right hne9, ite_eq_right hne8, ht7_eq]
        have hband : ¬ (x ≤ x + m + d + 1 ∧ x + m + d + 1 ≤ x + m + d) := by omega
        dsimp only [band]; rw [ite_eq_right hband, hfxr])
        (by simp) (by omega) (by omega) (by decide)
      set t11 : ℤ → Bool := fun i => if i = x + m + d + 1 then false else t10 i
      have s12 := seg1S 12 6 (x + m + d) (x + m + d - 1) t11 false (!b) false h12f (by
        have hne : x + m + d ≠ x + m + d + 1 := by omega
        have hin : x + m + 1 ≤ x + m + d ∧ x + m + d < x + m + 1 + ↑d := by omega
        dsimp only [t11, t10]; simp only [hne, hin, ite_false, ite_true, and_self])
        (by simp [sub_eq_add_neg]) (by omega) (by omega) (by decide)
      have s10' := segCast s10 rfl (mkZ rfl h10_pos fun _ => rfl) rfl
      refine segCast (segApp (segApp (segApp (segApp (segApp hpre s8) s9) s10') s11) s12) rfl ?_ ?_
      · dsimp only [atSweep, sweepTape]
        rw [hak_succ, ite_eq_left ha0]
        refine mkZ rfl (by omega) fun i => ?_
        by_cases hlast : i = x + m + d
        · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
          have hno1 : ¬ (x + m - ↑(k + 1) ≤ i ∧ i < x + m) := by omega
          have hno2 : ¬ (x + m < i ∧ i ≤ x + m + ↑(d - 1)) := by omega
          have heqJ : i = x + m + ↑(d - 1) + 1 := by omega
          dsimp only [band]; rw [ite_eq_left hlast, ite_eq_left hband, ite_eq_right hno1, ite_eq_right hno2, ite_eq_left heqJ]
        · by_cases h11eq : i = x + m + d + 1
          · have hband : ¬ (x ≤ i ∧ i ≤ x + m + d) := by omega
            dsimp only [t11, band]; rw [ite_eq_right hlast, ite_eq_left h11eq, ite_eq_right hband, h11eq, hfxr]
          · by_cases h10 : x + m + 1 ≤ i ∧ i < x + m + 1 + ↑d
            · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
              have hno1 : ¬ (x + m - ↑(k + 1) ≤ i ∧ i < x + m) := by omega
              have hin2 : x + m < i ∧ i ≤ x + m + ↑(d - 1) := by omega
              dsimp only [t11, t10, band]; simp only [hlast, h11eq, h10, hband, hno1, hin2, ite_false, ite_true, and_self]
            · by_cases hxm : i = x + m
              · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
                have hno1 : ¬ (x + m - ↑(k + 1) ≤ i ∧ i < x + m) := by omega
                have hno2 : ¬ (x + m < i ∧ i ≤ x + m + ↑(d - 1)) := by omega
                have hno3 : ¬ (i = x + m + ↑(d - 1) + 1) := by omega
                dsimp only [t11, t10, t9, band]; rw [ite_eq_right hlast, ite_eq_right h11eq, ite_eq_right h10, ite_eq_left hxm, ite_eq_left hband, ite_eq_right hno1, ite_eq_right hno2, ite_eq_right hno3]
              · have hne8 : i ≠ x + m + 1 := by omega
                dsimp only [t11, t10, t9, t8]
                simp only [hlast, h11eq, h10, hxm, hne8, ite_false, and_self]
                rw [ht7_eq]
                dsimp only [band]
                by_cases hband : x ≤ i ∧ i ≤ x + m + d
                · have hnoM : ¬ (x + m < i ∧ i ≤ x + m + ↑(d - 1)) := by omega
                  have hnoJ : ¬ (i = x + m + ↑(d - 1) + 1) := by omega
                  have hnoMj : ¬ (x + m < i ∧ i ≤ j) := by omega
                  have hnoJj : ¬ (i = j + 1) := by omega
                  simp only [hband, hnoM, hnoJ, hnoMj, hnoJj, ite_true, ite_false, and_self]
                · simp only [hband, ite_false, and_self]
      · dsimp only [cost]; rw [← hak_def, ha0]; simp; omega
    · have hak_pos : 1 ≤ ak := by omega
      have s8 := runR 5 b false h5b (by decide) ak (x + m + 1) t7 (by omega) (by omega) (by
        intro i hi1 hi2
        rw [ht7_eq]
        have hband : x ≤ i ∧ i ≤ x + m + d := by omega
        have hno1 : ¬ (x + m - ↑(k + 1) ≤ i ∧ i < x + m) := by omega
        have hin2 : x + m < i ∧ i ≤ j := by omega
        dsimp only [band]; simp only [hband, hno1, hin2, ite_true, ite_false, and_self])
      set t8 : ℤ → Bool := fun i => if x + m + 1 ≤ i ∧ i < x + m + 1 + ↑ak then false else t7 i
      have h8_pos : x + m + 1 + ↑ak = j + 1 := by omega
      have s9 := seg1S 5 12 (j + 1) j t8 (!b) true false h5nb (by
        have hno8 : ¬ (x + m + 1 ≤ j + 1 ∧ j + 1 < x + m + 1 + ↑ak) := by omega
        dsimp only [t8]; rw [ite_eq_right hno8, ht7_eq]
        have hband : x ≤ j + 1 ∧ j + 1 ≤ x + m + d := by omega
        have hno1 : ¬ (x + m - ↑(k + 1) ≤ j + 1 ∧ j + 1 < x + m) := by omega
        have hno2 : ¬ (x + m < j + 1 ∧ j + 1 ≤ j) := by omega
        dsimp only [band]; rw [ite_eq_left hband, ite_eq_right hno1, ite_eq_right hno2, ite_eq_left rfl])
        (by simp) (by omega) (by omega) (by decide)
      set t9 : ℤ → Bool := fun i => if i = j + 1 then true else t8 i
      have s10 := seg1S 12 6 j (j - 1) t9 false (!b) false h12f (by
        have hne9 : j ≠ j + 1 := by omega
        have hin8 : x + m + 1 ≤ j ∧ j < x + m + 1 + ↑ak := by omega
        dsimp only [t9, t8]; simp only [hne9, hin8, ite_false, ite_true, and_self])
        (by simp [sub_eq_add_neg]) (by omega) (by omega) (by decide)
      have s8' := segCast s8 rfl (mkZ rfl h8_pos fun _ => rfl) rfl
      refine segCast (segApp (segApp (segApp hpre s8') s9) s10) rfl ?_ ?_
      · dsimp only [atSweep, sweepTape]
        rw [hak_succ, ite_eq_right ha0]
        refine mkZ rfl (by omega) fun i => ?_
        by_cases hjeq : i = j
        · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
          have hno1 : ¬ (x + m - ↑(k + 1) ≤ i ∧ i < x + m) := by omega
          have hno2 : ¬ (x + m < i ∧ i ≤ x + m + ↑(ak - 1)) := by omega
          have heqJ : i = x + m + ↑(ak - 1) + 1 := by omega
          dsimp only [band]; rw [ite_eq_left hjeq, ite_eq_left hband, ite_eq_right hno1, ite_eq_right hno2, ite_eq_left heqJ]
        · by_cases h9eq : i = j + 1
          · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
            have hno1 : ¬ (x + m - ↑(k + 1) ≤ i ∧ i < x + m) := by omega
            have hno2 : ¬ (x + m < i ∧ i ≤ x + m + ↑(ak - 1)) := by omega
            have hno3 : ¬ (i = x + m + ↑(ak - 1) + 1) := by omega
            dsimp only [t9, band]; rw [ite_eq_right hjeq, ite_eq_left h9eq, ite_eq_left hband, ite_eq_right hno1, ite_eq_right hno2, ite_eq_right hno3]
          · by_cases h8 : x + m + 1 ≤ i ∧ i < x + m + 1 + ↑ak
            · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
              have hno1 : ¬ (x + m - ↑(k + 1) ≤ i ∧ i < x + m) := by omega
              have hin2 : x + m < i ∧ i ≤ x + m + ↑(ak - 1) := by omega
              dsimp only [t9, t8, band]; simp only [hjeq, h9eq, h8, hband, hno1, hin2, ite_false, ite_true, and_self]
            · dsimp only [t9, t8]; simp only [hjeq, h9eq, h8, ite_false, and_self]
              rw [ht7_eq]
              dsimp only [band]
              by_cases hband : x ≤ i ∧ i ≤ x + m + d
              · have hnoM : ¬ (x + m < i ∧ i ≤ j) := by omega
                have hnoM' : ¬ (x + m < i ∧ i ≤ x + m + ↑(ak - 1)) := by omega
                have hnoJ' : ¬ (i = x + m + ↑(ak - 1) + 1) := by omega
                simp only [hband, hnoM, h9eq, hnoM', hnoJ', ite_true, ite_false, and_self]
              · simp only [hband, ite_false, and_self]
      · dsimp only [cost]; rw [← hak_def, ite_eq_right ha0]; omega
  have reach : ∀ n : ℕ, n < m → Seg (atG z) (atSweep n) (∑ i ∈ Finset.range n, cost i) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact segCast (seg0 (atG z)) rfl h0_eq.symm (by simp)
    | succ k ih =>
      intro hk
      exact segCast (segApp (ih (by omega)) (step_nonlast k hk)) rfl rfl (by rw [Finset.sum_range_succ])
  have last_sweep : Seg (atSweep (m - 1)) tgt
      (2 * (m - 1) + 2 * y + 7 - (if y = 0 then 1 else if y = 1 then 2 else 0)) := by
    set k := m - 1 with hk_def
    have hkm : k + 1 = m := by omega
    have hy_eq : α (z + k) = y := by dsimp only [y]; congr 1; omega
    have hy_lt : y < d := by rw [← hy_eq]; exact alpha_lt (z + k)
    have hysucc : α (z + m) = if y = 0 then d - 1 else y - 1 := by
      have : z + m = (z + k) + 1 := by omega
      rw [this, alpha_succ, hy_eq]
    set j : ℤ := x + m + y
    let t0 : ℤ → Bool := sweepTape k
    have s1 := runL 6 false b h6f (by decide) y j t0 (by dsimp only [j]; omega) (by dsimp only [j]; omega) (by
      intro i hi1 hi2
      have hband : x ≤ i ∧ i ≤ x + m + d := by omega
      have hno : ¬ (x + m - ↑k ≤ i ∧ i < x + m) := by omega
      have hle : x + m < i ∧ i ≤ x + m + ↑y := by omega
      change (if x ≤ i ∧ i ≤ x + m + d then
        if x + m - ↑k ≤ i ∧ i < x + m then false
        else if x + m < i ∧ i ≤ x + m + ↑(α (z + k)) then false
        else if i = x + m + ↑(α (z + k)) + 1 then !b else true else f i) = false
      rw [hy_eq]
      rw [ite_eq_left hband, ite_eq_right hno, ite_eq_left hle])
    set t1 : ℤ → Bool := fun i => if j - y < i ∧ i ≤ j then b else t0 i
    have h1_pos : j - y = x + m := by omega
    have s2 := seg1S 6 7 (x + m) (x + m - 1) t1 true (!r) false h6t (by
      have hno1 : ¬ (j - y < x + m ∧ x + m ≤ j) := by omega
      have hband : x ≤ x + m ∧ x + m ≤ x + m + d := by omega
      have hno2 : ¬ (x + m - ↑k ≤ x + m ∧ x + m < x + m) := by omega
      have hno3 : ¬ (x + m < x + m ∧ x + m ≤ j) := by omega
      have hno4 : ¬ (x + m = j + 1) := by omega
      change (if j - y < x + m ∧ x + m ≤ j then b else
        if x ≤ x + m ∧ x + m ≤ x + m + d then
          if x + m - ↑k ≤ x + m ∧ x + m < x + m then false
          else if x + m < x + m ∧ x + m ≤ x + m + ↑(α (z + k)) then false
          else if x + m = x + m + ↑(α (z + k)) + 1 then !b else true else f (x + m)) = true
      rw [hy_eq]
      rw [ite_eq_right hno1, ite_eq_left hband, ite_eq_right hno2, ite_eq_right hno3, ite_eq_right hno4]) (by simp [sub_eq_add_neg])
      (by omega) (by omega) (by decide)
    set t2 : ℤ → Bool := fun i => if i = x + m then !r else t1 i
    have s3 := runL 7 false r h7f (by decide) k (x + m - 1) t2 (by omega) (by omega) (by
      intro i hi1 hi2
      have hne : i ≠ x + m := by omega
      have hno1 : ¬ (j - y < i ∧ i ≤ j) := by omega
      have hband : x ≤ i ∧ i ≤ x + m + d := by omega
      have hin : x + m - ↑k ≤ i ∧ i < x + m := by omega
      change (if i = x + m then !r else
        if j - y < i ∧ i ≤ j then b else
        if x ≤ i ∧ i ≤ x + m + d then
          if x + m - ↑k ≤ i ∧ i < x + m then false
          else if x + m < i ∧ i ≤ x + m + ↑(α (z + k)) then false
          else if i = x + m + ↑(α (z + k)) + 1 then !b else true else f i) = false
      simp only [hne, hno1, hband, hin, ite_true, ite_false, and_self])
    set t3 : ℤ → Bool := fun i => if x + m - 1 - k < i ∧ i ≤ x + m - 1 then r else t2 i
    have h3_pos : x + m - 1 - ↑k = x := by omega
    have s4 := seg1S 7 8 x (x - 1) t3 true r false h7t (by
      have hno0 : ¬ (x + m - 1 - ↑k < x ∧ x ≤ x + m - 1) := by omega
      have hne : x ≠ x + m := by omega
      have hno1 : ¬ (j - y < x ∧ x ≤ j) := by omega
      have hband : x ≤ x ∧ x ≤ x + m + d := by omega
      have hno2 : ¬ (x + m - ↑k ≤ x ∧ x < x + m) := by omega
      have hno3 : ¬ (x + m < x ∧ x ≤ j) := by omega
      have hno4 : ¬ (x = j + 1) := by omega
      change (if x + m - 1 - ↑k < x ∧ x ≤ x + m - 1 then r else
        if x = x + m then !r else
        if j - y < x ∧ x ≤ j then b else
        if x ≤ x ∧ x ≤ x + m + d then
          if x + m - ↑k ≤ x ∧ x < x + m then false
          else if x + m < x ∧ x ≤ x + m + ↑(α (z + k)) then false
          else if x = x + m + ↑(α (z + k)) + 1 then !b else true else f x) = true
      rw [hy_eq]
      rw [ite_eq_right hno0, ite_eq_right hne, ite_eq_right hno1, ite_eq_left hband, ite_eq_right hno2, ite_eq_right hno3, ite_eq_right hno4])
      (by simp [sub_eq_add_neg]) (by omega) (by omega) (by decide)
    set t4 : ℤ → Bool := fun i => if i = x then r else t3 i
    have s5 := seg1S 8 0 (x - 1) x t4 false false true h8f (by
      have hne0 : x - 1 ≠ x := by omega
      have hno0 : ¬ (x + m - 1 - ↑k < x - 1 ∧ x - 1 ≤ x + m - 1) := by omega
      have hne1 : x - 1 ≠ x + m := by omega
      have hno1 : ¬ (j - y < x - 1 ∧ x - 1 ≤ j) := by omega
      have hband : ¬ (x ≤ x - 1 ∧ x - 1 ≤ x + m + d) := by omega
      change (if x - 1 = x then r else
        if x + m - 1 - ↑k < x - 1 ∧ x - 1 ≤ x + m - 1 then r else
        if x - 1 = x + m then !r else
        if j - y < x - 1 ∧ x - 1 ≤ j then b else
        if x ≤ x - 1 ∧ x - 1 ≤ x + m + d then _ else f (x - 1)) = false
      simp only [hne0, hno0, hne1, hno1, hband, ite_false, hfx, and_self])
      (by simp) (by omega) (by omega) (by decide)
    set t5 : ℤ → Bool := fun i => if i = x - 1 then false else t4 i
    have s6 := runR 0 r true h0r (by decide) m x t5 (by omega) (by omega) (by
      intro i hi1 hi2
      have hne5 : i ≠ x - 1 := by omega
      by_cases heq : i = x
      · dsimp only [t5, t4]; rw [ite_eq_right hne5, ite_eq_left heq]
      · have hin3 : x + m - 1 - ↑k < i ∧ i ≤ x + m - 1 := by omega
        dsimp only [t5, t4, t3]; simp only [hne5, heq, hin3, ite_false, ite_true, and_self])
    set t6 : ℤ → Bool := fun i => if x ≤ i ∧ i < x + m then true else t5 i
    have s7 := seg1S 0 10 (x + m) (x + m + 1) t6 (!r) true true h0nr (by
      have hno6 : ¬ (x ≤ x + m ∧ x + m < x + m) := by omega
      have hne5 : x + m ≠ x - 1 := by omega
      have hne4 : x + m ≠ x := by omega
      have hno3 : ¬ (x + m - 1 - ↑k < x + m ∧ x + m ≤ x + m - 1) := by omega
      dsimp only [t6, t5, t4, t3, t2]
      simp only [hno6, hne5, hne4, hno3, ite_false, ite_true, and_self]) (by simp) (by omega) (by omega) (by decide)
    set t7 : ℤ → Bool := fun i => if i = x + m then true else t6 i
    have hpre : Seg (atSweep k) (10, x + m + 1, t7) (y + 1 + k + 1 + 1 + m + 1) := by
      have s1' : Seg (atSweep k) (6, x + m, t1) y := segCast s1 (mkZ rfl (by dsimp only [j]; rw [hy_eq]) fun _ => rfl) (mkZ rfl h1_pos fun _ => rfl) rfl
      have s3' := segCast s3 rfl (mkZ rfl h3_pos fun _ => rfl) rfl
      exact segApp (segApp (segApp (segApp (segApp (segApp s1' s2) s3') s4) s5) s6) s7
    have ht7_eq : ∀ i : ℤ, t7 i = band (fun q =>
        if x + m < q ∧ q ≤ j then b
        else if q = j + 1 then !b
        else true) i := by
      intro i
      change (if i = x + m then true else
        if x ≤ i ∧ i < x + m then true else
        if i = x - 1 then false else
        if i = x then r else
        if x + m - 1 - ↑k < i ∧ i ≤ x + m - 1 then r else
        if i = x + m then !r else
        if j - y < i ∧ i ≤ j then b else
        if x ≤ i ∧ i ≤ x + m + d then
          if x + m - ↑k ≤ i ∧ i < x + m then false
          else if x + m < i ∧ i ≤ x + m + ↑(α (z + k)) then false
          else if i = x + m + ↑(α (z + k)) + 1 then !b else true else f i) =
        (if x ≤ i ∧ i ≤ x + m + d then
          if x + m < i ∧ i ≤ j then b
          else if i = j + 1 then !b else true else f i)
      rw [hy_eq]
      by_cases hxm : i = x + m
      · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
        have hnoM : ¬ (x + m < i ∧ i ≤ j) := by omega
        have hnoJ : ¬ (i = j + 1) := by omega
        rw [ite_eq_left hxm, ite_eq_left hband, ite_eq_right hnoM, ite_eq_right hnoJ]
      · by_cases hL : x ≤ i ∧ i < x + m
        · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
          have hnoM : ¬ (x + m < i ∧ i ≤ j) := by omega
          have hnoJ : ¬ (i = j + 1) := by omega
          rw [ite_eq_right hxm, ite_eq_left hL, ite_eq_left hband, ite_eq_right hnoM, ite_eq_right hnoJ]
        · by_cases h5eq : i = x - 1
          · have hband : ¬ (x ≤ i ∧ i ≤ x + m + d) := by omega
            rw [ite_eq_right hxm, ite_eq_right hL, ite_eq_left h5eq, ite_eq_right hband, h5eq, hfx]
          · have h4 : i ≠ x := by omega
            have h3 : ¬ (x + m - 1 - ↑k < i ∧ i ≤ x + m - 1) := by omega
            simp only [hxm, hL, h5eq, h4, h3, ite_false, and_self]
            by_cases hM : x + m < i ∧ i ≤ j
            · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
              have h1 : j - ↑y < i ∧ i ≤ j := by omega
              rw [ite_eq_left h1, ite_eq_left hband, ite_eq_left hM]
            · have h1 : ¬ (j - ↑y < i ∧ i ≤ j) := by omega
              have hnoK : ¬ (x + m - ↑k ≤ i ∧ i < x + m) := by omega
              rw [ite_eq_right h1]
              by_cases hband : x ≤ i ∧ i ≤ x + m + d
              · rw [ite_eq_left hband, ite_eq_left hband, ite_eq_right hnoK, ite_eq_right hM, ite_eq_right hM]
              · rw [ite_eq_right hband, ite_eq_right hband]
    by_cases hy0 : y = 0
    · have hj : j = x + m := by omega
      have s8 := seg1S 10 3 (x + m + 1) (x + m + 2) t7 (!b) true true h10nb (by
        rw [ht7_eq]
        have hband : x ≤ x + m + 1 ∧ x + m + 1 ≤ x + m + d := by omega
        have hnoM : ¬ (x + m < x + m + 1 ∧ x + m + 1 ≤ j) := by omega
        have heqJ : x + m + 1 = j + 1 := by omega
        dsimp only [band]; rw [ite_eq_left hband, ite_eq_right hnoM, ite_eq_left heqJ])
        (by simp; omega) (by omega) (by omega) (by decide)
      refine segCast (segApp hpre s8) rfl ?_ ?_
      · dsimp only [tgt]; rw [ite_eq_left hy0]
        refine mkZ rfl rfl fun i => ?_
        by_cases heq : i = x + m + 1
        · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
          dsimp only [band]; rw [ite_eq_left heq, ite_eq_left hband]
        · rw [ite_eq_right heq, ht7_eq]
          dsimp only [band]
          by_cases hband : x ≤ i ∧ i ≤ x + m + d
          · have hnoM : ¬ (x + m < i ∧ i ≤ j) := by omega
            have hnoJ : ¬ (i = j + 1) := by omega
            simp only [hband, hnoM, hnoJ, ite_true, ite_false, and_self]
          · simp only [hband, ite_false, and_self]
      · simp [hy0]; omega
    · by_cases hy1 : y = 1
      · have hj : j = x + m + 1 := by omega
        have s8 := seg1S 10 13 (x + m + 1) (x + m + 2) t7 b false true h10b (by
          rw [ht7_eq]
          have hband : x ≤ x + m + 1 ∧ x + m + 1 ≤ x + m + d := by omega
          have hin : x + m < x + m + 1 ∧ x + m + 1 ≤ j := by omega
          dsimp only [band]; simp only [hband, hin, ite_true, and_self])
          (by simp; omega) (by omega) (by omega) (by decide)
        refine segCast (segApp hpre s8) rfl ?_ ?_
        · dsimp only [tgt]; rw [ite_eq_right hy0, ite_eq_left hy1]
          refine mkZ rfl rfl fun i => ?_
          by_cases h1 : i = x + m + 1
          · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
            dsimp only [band]; rw [ite_eq_left h1, ite_eq_left hband, ite_eq_left h1]
          · rw [ite_eq_right h1, ht7_eq]
            dsimp only [band]
            by_cases hband : x ≤ i ∧ i ≤ x + m + d
            · have hnoM : ¬ (x + m < i ∧ i ≤ j) := by omega
              have hJ : (i = j + 1) ↔ (i = x + m + 2) := by omega
              simp only [hband, hnoM, h1, hJ, ite_true, ite_false, and_self]
            · simp only [hband, ite_false, and_self]
        · simp [hy0, hy1]; omega
      · have hy2 : 2 ≤ y := by omega
        have s8 := seg1S 10 13 (x + m + 1) (x + m + 2) t7 b false true h10b (by
          rw [ht7_eq]
          have hband : x ≤ x + m + 1 ∧ x + m + 1 ≤ x + m + d := by omega
          have hin : x + m < x + m + 1 ∧ x + m + 1 ≤ j := by omega
          dsimp only [band]; simp only [hband, hin, ite_true, and_self])
          (by simp; omega) (by omega) (by omega) (by decide)
        set t8 : ℤ → Bool := fun i => if i = x + m + 1 then false else t7 i
        have s9 : Seg (13, x + m + 2, t8) (5, x + m + 3, fun i => if i = x + m + 2 then false else t8 i) 1 := by
          have ht : t8 (x + m + 2) = b := by
            have hne : x + m + 2 ≠ x + m + 1 := by omega
            dsimp only [t8]; rw [ite_eq_right hne, ht7_eq]
            have hband : x ≤ x + m + 2 ∧ x + m + 2 ≤ x + m + d := by omega
            have hin : x + m < x + m + 2 ∧ x + m + 2 ≤ j := by omega
            dsimp only [band]; simp only [hband, hin, ite_true, and_self]
          refine seg1 ?_ ⟨by dsimp; omega, by dsimp; omega, Or.inr ⟨rfl, ht⟩⟩
          have hstep := stepOf 13 5 (x + m + 2) t8 b false true h13b ht
          have hpos : x + m + 2 + 1 = x + m + 3 := by omega
          simpa [hpos] using hstep
        set t9 : ℤ → Bool := fun i => if i = x + m + 2 then false else t8 i
        have s10 := runR 5 b false h5b (by decide) (y - 2) (x + m + 3) t9 (by omega) (by omega) (by
          intro i hi1 hi2
          have hne9 : i ≠ x + m + 2 := by omega
          have hne8 : i ≠ x + m + 1 := by omega
          dsimp only [t9, t8]; rw [ite_eq_right hne9, ite_eq_right hne8, ht7_eq]
          have hband : x ≤ i ∧ i ≤ x + m + d := by omega
          have hin : x + m < i ∧ i ≤ j := by omega
          dsimp only [band]; simp only [hband, hin, ite_true, and_self])
        set t10 : ℤ → Bool := fun i => if x + m + 3 ≤ i ∧ i < x + m + 3 + ↑(y - 2) then false else t9 i
        have h10_pos : x + m + 3 + ↑(y - 2) = j + 1 := by omega
        have s11 := seg1S 5 12 (j + 1) j t10 (!b) true false h5nb (by
          have hno10 : ¬ (x + m + 3 ≤ j + 1 ∧ j + 1 < x + m + 3 + ↑(y - 2)) := by omega
          have hne9 : j + 1 ≠ x + m + 2 := by omega
          have hne8 : j + 1 ≠ x + m + 1 := by omega
          dsimp only [t10, t9, t8]; rw [ite_eq_right hno10, ite_eq_right hne9, ite_eq_right hne8, ht7_eq]
          have hband : x ≤ j + 1 ∧ j + 1 ≤ x + m + d := by omega
          have hnoM : ¬ (x + m < j + 1 ∧ j + 1 ≤ j) := by omega
          dsimp only [band]; rw [ite_eq_left hband, ite_eq_right hnoM, ite_eq_left rfl])
          (by simp) (by omega) (by omega) (by decide)
        set t11 : ℤ → Bool := fun i => if i = j + 1 then true else t10 i
        have s12 := seg1S 12 6 j (j - 1) t11 false (!b) false h12f (by
          have hne11 : j ≠ j + 1 := by omega
          dsimp only [t11, t10, t9, t8]
          rw [ite_eq_right hne11]
          by_cases h2 : j = x + m + 2
          · have hno10 : ¬ (x + m + 3 ≤ j ∧ j < x + m + 3 + ↑(y - 2)) := by omega
            rw [ite_eq_right hno10, ite_eq_left h2]
          · have hin10 : x + m + 3 ≤ j ∧ j < x + m + 3 + ↑(y - 2) := by omega
            rw [ite_eq_left hin10])
          (by simp [sub_eq_add_neg]) (by omega) (by omega) (by decide)
        have s10' := segCast s10 rfl (mkZ rfl h10_pos fun _ => rfl) rfl
        refine segCast (segApp (segApp (segApp (segApp (segApp hpre s8) s9) s10') s11) s12) rfl ?_ ?_
        · dsimp only [tgt]; rw [ite_eq_right hy0, ite_eq_right hy1]
          dsimp only [atG]
          rw [hysucc, ite_eq_right hy0]
          refine mkZ rfl (by omega) fun i => ?_
          by_cases hjeq : i = j
          · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
            have hnoM : ¬ (x + m < i ∧ i ≤ x + m + ↑(y - 1)) := by omega
            have heqJ : i = x + m + ↑(y - 1) + 1 := by omega
            dsimp only [band]; rw [ite_eq_left hjeq, ite_eq_left hband, ite_eq_right hnoM, ite_eq_left heqJ]
          · by_cases h11eq : i = j + 1
            · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
              have hnoM : ¬ (x + m < i ∧ i ≤ x + m + ↑(y - 1)) := by omega
              have hnoJ : ¬ (i = x + m + ↑(y - 1) + 1) := by omega
              dsimp only [t11, band]; rw [ite_eq_right hjeq, ite_eq_left h11eq, ite_eq_left hband, ite_eq_right hnoM, ite_eq_right hnoJ]
            · by_cases hmid : x + m < i ∧ i ≤ x + m + ↑(y - 1)
              · have hband : x ≤ i ∧ i ≤ x + m + d := by omega
                dsimp only [t11, t10, t9, t8, band]
                simp only [hjeq, h11eq, hband, hmid, ite_false, ite_true, and_self]
                by_cases hi1 : i = x + m + 1
                · have hno10 : ¬ (x + m + 3 ≤ i ∧ i < x + m + 3 + ↑(y - 2)) := by omega
                  have hne9 : i ≠ x + m + 2 := by omega
                  rw [ite_eq_right hno10, ite_eq_right hne9, ite_eq_left hi1]
                · by_cases hi2 : i = x + m + 2
                  · have hno10 : ¬ (x + m + 3 ≤ i ∧ i < x + m + 3 + ↑(y - 2)) := by omega
                    rw [ite_eq_right hno10, ite_eq_left hi2]
                  · have hin10 : x + m + 3 ≤ i ∧ i < x + m + 3 + ↑(y - 2) := by omega
                    simp only [hin10, ite_true, and_self]
              · have hno10 : ¬ (x + m + 3 ≤ i ∧ i < x + m + 3 + ↑(y - 2)) := by omega
                have hne9 : i ≠ x + m + 2 := by omega
                have hne8 : i ≠ x + m + 1 := by omega
                dsimp only [t11, t10, t9, t8]
                simp only [hjeq, h11eq, hno10, hne9, hne8, ite_false, and_self]
                rw [ht7_eq]
                dsimp only [band]
                by_cases hband : x ≤ i ∧ i ≤ x + m + d
                · have hnoM : ¬ (x + m < i ∧ i ≤ j) := by omega
                  have hnoJ' : ¬ (i = x + m + ↑(y - 1) + 1) := by omega
                  simp only [hband, hnoM, h11eq, hmid, hnoJ', ite_true, ite_false, and_self]
                · simp only [hband, ite_false, and_self]
        · simp [hy0, hy1]; omega
  have hsum_split : (∑ i ∈ Finset.range m, cost i) = (∑ i ∈ Finset.range (m - 1), cost i) + cost (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    exact Finset.sum_range_succ cost (m - 1)
  have hfee_eq : fee = (∑ i ∈ Finset.range (m - 1), cost i) +
      (2 * (m - 1) + 2 * y + 7 - (if y = 0 then 1 else if y = 1 then 2 else 0)) := by
    dsimp only [fee]
    change (∑ i ∈ Finset.range m, cost i) - (if y = 0 then d + 3 else if y = 1 then 2 else 0) = _
    rw [hsum_split]
    have hy : α (z + (m - 1)) = y := by dsimp only [y]; congr 1; omega
    have hsub : (if y = 0 then d + 3 else if y = 1 then 2 else 0) ≤ cost (m - 1) := by
      dsimp only [cost]; rw [hy]
      by_cases h0 : y = 0
      · simp [h0]; omega
      · by_cases h1 : y = 1
        · simp [h0, h1]
        · simp [h0, h1]
    dsimp only [cost] at hsub ⊢
    rw [hy] at hsub ⊢
    by_cases h0 : y = 0
    · simp [h0] at hsub ⊢; omega
    · by_cases h1 : y = 1
      · simp [h1] at hsub ⊢; omega
      · simp [h0, h1] at hsub ⊢
  have hfee_pos : 0 < fee := by
    rw [hfee_eq]
    by_cases h0 : y = 0
    · simp [h0]
    · by_cases h1 : y = 1
      · simp [h1]
      · simp [h0, h1]
  refine ⟨hfee_pos, ?_⟩
  exact segCast (segApp (reach (m - 1) (by omega)) last_sweep) rfl rfl hfee_eq.symm
