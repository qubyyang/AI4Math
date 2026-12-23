import Mathlib

theorem Conjectures.Goldbach.TmBoundedRevisitStateRatio : (by
  exact
    let Tape := ℕ → Bool
    let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (b n : ℕ) (x y : Tape) =>
      ∃ (T : ℕ) (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
        T ≤ n + 2 * b ∧ q 0 = s ∧ h 0 = n ∧ a 0 = x ∧ h T = 0 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ n → a T i = y i) ∧
        (∀ t : ℕ, t < T →
          1 ≤ h t ∧ h t ≤ n ∧
          ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
            h (t+1) = (if r then h t + 1 else h t - 1) ∧
            a (t+1) = (fun i => if i = h t then w else a t i))
    let Fn := ℕ → Tape → Tape
    let does := fun (F : Fn) (b k : ℕ) (M : Tab k) (s : Fin k) =>
      ∀ (n : ℕ) (x : Tape), 0 < n → run k M s b n x (F n x)
    let size := fun (F : Fn) (b k : ℕ) => ∃ (M : Tab k) (s : Fin k), does F b k M s
    let best := fun (F : Fn) (b k : ℕ) =>
      size F b k ∧ ∀ j : ℕ, size F b j → k ≤ j
    ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ,
      ∃ (b t k j : ℕ) (F : Fn),
        B < b ∧ b ≤ d * t ∧ best F 0 j ∧ best F b k ∧ 2 ^ t * k ≤ j) := by
  classical
  let Tape := ℕ → Bool
  let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
  let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (b n : ℕ) (x y : Tape) =>
    ∃ (T : ℕ) (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
      T ≤ n + 2 * b ∧ q 0 = s ∧ h 0 = n ∧ a 0 = x ∧ h T = 0 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ n → a T i = y i) ∧
      (∀ t : ℕ, t < T →
        1 ≤ h t ∧ h t ≤ n ∧
        ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
          h (t+1) = (if r then h t + 1 else h t - 1) ∧
          a (t+1) = (fun i => if i = h t then w else a t i))
  let Fn := ℕ → Tape → Tape
  let does := fun (F : Fn) (b k : ℕ) (M : Tab k) (s : Fin k) =>
    ∀ (n : ℕ) (x : Tape), 0 < n → run k M s b n x (F n x)
  let size := fun (F : Fn) (b k : ℕ) => ∃ (M : Tab k) (s : Fin k), does F b k M s
  let best := fun (F : Fn) (b k : ℕ) =>
    size F b k ∧ ∀ j : ℕ, size F b j → k ≤ j
  -- Witness d = 2
  refine ⟨2, by decide, fun B => ?_⟩
  let t : ℕ := max B 6
  let m : ℕ := 2 * t
  have ht6 : 6 ≤ t := le_max_right B 6
  have hm2 : 2 ≤ m := by omega
  have hBt : B < m := by omega
  have hpoly : 5 * m + 2 ≤ 2 ^ t := by
    have haux : ∀ u : ℕ, 6 ≤ u → 10 * u + 2 ≤ 2 ^ u := by
      intro u hu
      induction u with
      | zero => omega
      | succ u ih =>
        by_cases h6 : 6 ≤ u
        · have hprev := ih h6
          have hpow : 2 ^ (u + 1) = 2 * 2 ^ u := by ring
          omega
        · have hu5 : u = 5 := by omega
          subst hu5
          decide
    have h := haux t ht6
    omega
  -- Target function F : query bit c from header of length m and write it at n - m - c
  let firstTrueFrom (n : ℕ) (x : Tape) : ℕ → Option ℕ :=
    Nat.rec none fun rem ih =>
      let c := m - (rem + 1)
      if m + c < n then
        if x (n - m - c) then some c
        else ih
      else none
  have hft_zero : ∀ (n : ℕ) (x : Tape), firstTrueFrom n x 0 = none := fun _ _ => rfl
  have hft_succ : ∀ (n : ℕ) (x : Tape) (r : ℕ),
      firstTrueFrom n x (r + 1) =
        if m + (m - (r + 1)) < n then
          if x (n - m - (m - (r + 1))) then some (m - (r + 1))
          else firstTrueFrom n x r
        else none := fun _ _ _ => rfl
  let F : Fn := fun n x i =>
    match firstTrueFrom n x m with
    | none => x i
    | some c => if i = n - m - c then x (n - c) else x i
  -- Part 1: Zero-revisit lower bound: ∀ j, size F 0 j → 2 ^ m ≤ j
  -- (Proved first so the context is small and fast for `whnf`/`isDefEq`.)
  have hLower0 : ∀ j : ℕ, size F 0 j → 2 ^ m ≤ j := by
    intro j ⟨M, s, hdoes⟩
    let n : ℕ := 2 * m + 1
    have hstrict : ∀ (x : Tape),
        ∃ (q : ℕ → Fin j) (a : ℕ → Tape),
          q 0 = s ∧ a 0 = x ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ n → a n i = F n x i) ∧
          (∀ u : ℕ, u < n →
            ∃ w : Bool, M (q u) (x (n - u)) = some (w, false, q (u + 1)) ∧
              a (u + 1) = (fun i => if i = n - u then w else a u i)) := by
      intro x
      obtain ⟨T, q, h, a, hT, hq0, hh0, ha0, hhT, haT, hstep⟩ := hdoes n x (by omega)
      have hTn : T ≤ n := by omega
      have hlower : ∀ u : ℕ, u ≤ T → n - u ≤ h u := by
        intro u hu
        induction u with
        | zero => simp [hh0]
        | succ u ih =>
          have hprev := ih (by omega)
          obtain ⟨_, _, w, r, _, hhsucc, _⟩ := hstep u (by omega)
          cases r <;> simp [hhsucc] at * <;> omega
      have hupper : ∀ u : ℕ, u ≤ T → h u ≤ T - u := by
        intro u hu
        have hd : ∀ v : ℕ, v ≤ T - u → h (u + v) ≥ h u - v := by
          intro v hv
          induction v with
          | zero => simp
          | succ v ih =>
            have hprev := ih (by omega)
            obtain ⟨_, _, w, r, _, hhsucc, _⟩ := hstep (u + v) (by omega)
            have hidx : u + (v + 1) = (u + v) + 1 := by omega
            rw [hidx, hhsucc]
            cases r <;> simp <;> omega
        have := hd (T - u) le_rfl
        rw [show u + (T - u) = T by omega, hhT] at this
        omega
      have hTeq : T = n := by
        have := hlower T le_rfl
        omega
      have hheq : ∀ u : ℕ, u ≤ n → h u = n - u := by
        intro u hu
        have h1 := hlower u (by omega)
        have h2 := hupper u (by omega)
        omega
      have haeq : ∀ u : ℕ, u ≤ n → ∀ i : ℕ, i ≤ n - u → a u i = x i := by
        intro u hu
        induction u with
        | zero => intro i _; rw [ha0]
        | succ u ih =>
          intro i hi
          obtain ⟨_, _, w, r, _, _, hasucc⟩ := hstep u (by omega)
          rw [hasucc]
          have hne : i ≠ h u := by rw [hheq u (by omega)]; omega
          simp [hne, ih (by omega) i (by omega)]
      refine ⟨q, a, hq0, ha0, ?_, ?_⟩
      · intro i hi1 hi2
        rw [hTeq] at haT
        exact haT i hi1 hi2
      · intro u hu
        obtain ⟨_, _, w, r, hM, hhsucc, hasucc⟩ := hstep u (by omega)
        have hr : r = false := by
          have h1 := hheq u (by omega)
          have h2 := hheq (u + 1) (by omega)
          cases r
          · rfl
          · exfalso
            simp [h1, h2] at hhsucc
            omega
        have hau : a u (h u) = x (n - u) := by
          have := haeq u (by omega) (n - u) le_rfl
          rw [hheq u (by omega)]
          exact this
        refine ⟨w, ?_, ?_⟩
        · rw [hr, hau] at hM; exact hM
        · rw [hheq u (by omega)] at hasucc; exact hasucc
    have hdet_prefix : ∀ {x1 x2 : Tape} {q1 q2 : ℕ → Fin j} {a1 a2 : ℕ → Tape},
        q1 0 = s → q2 0 = s →
        (∀ u : ℕ, u < n → ∃ w : Bool, M (q1 u) (x1 (n - u)) = some (w, false, q1 (u + 1)) ∧
          a1 (u + 1) = (fun i => if i = n - u then w else a1 u i)) →
        (∀ u : ℕ, u < n → ∃ w : Bool, M (q2 u) (x2 (n - u)) = some (w, false, q2 (u + 1)) ∧
          a2 (u + 1) = (fun i => if i = n - u then w else a2 u i)) →
        ∀ u : ℕ, u ≤ n → (∀ v : ℕ, v < u → x1 (n - v) = x2 (n - v)) → q1 u = q2 u := by
      intro x1 x2 q1 q2 a1 a2 hq1 hq2 hs1 hs2 u
      induction u with
      | zero => intro _ _; rw [hq1, hq2]
      | succ u ih =>
        intro hu hag
        have hqu := ih (by omega) (fun v hv => hag v (by omega))
        have hxu := hag u (by omega)
        obtain ⟨w1, hm1, _⟩ := hs1 u (by omega)
        obtain ⟨w2, hm2, _⟩ := hs2 u (by omega)
        rw [hqu, hxu] at hm1
        have heq := hm1.symm.trans hm2
        exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq)).2).2
    have hdet_suffix : ∀ {x1 x2 : Tape} {q1 q2 : ℕ → Fin j} {a1 a2 : ℕ → Tape},
        (∀ u : ℕ, u < n → ∃ w : Bool, M (q1 u) (x1 (n - u)) = some (w, false, q1 (u + 1)) ∧
          a1 (u + 1) = (fun i => if i = n - u then w else a1 u i)) →
        (∀ u : ℕ, u < n → ∃ w : Bool, M (q2 u) (x2 (n - u)) = some (w, false, q2 (u + 1)) ∧
          a2 (u + 1) = (fun i => if i = n - u then w else a2 u i)) →
        q1 m = q2 m →
        (∀ v : ℕ, m ≤ v → v < n → x1 (n - v) = x2 (n - v)) →
        (∀ v : ℕ, m ≤ v → v ≤ n → q1 v = q2 v) ∧
        (∀ v : ℕ, m ≤ v → v < n → a1 n (n - v) = a2 n (n - v)) := by
      intro x1 x2 q1 q2 a1 a2 hs1 hs2 hqm hag
      have hqeq : ∀ v : ℕ, m ≤ v → v ≤ n → q1 v = q2 v := by
        intro v hmv hvn
        obtain ⟨d, rfl⟩ : ∃ d, v = m + d := ⟨v - m, by omega⟩
        induction d with
        | zero => simpa using hqm
        | succ d ih =>
          have hprev := ih (by omega) (by omega)
          have hxv := hag (m + d) (by omega) (by omega)
          obtain ⟨w1, hm1, _⟩ := hs1 (m + d) (by omega)
          obtain ⟨w2, hm2, _⟩ := hs2 (m + d) (by omega)
          rw [hprev, hxv] at hm1
          have heq := hm1.symm.trans hm2
          have hidx : m + (d + 1) = (m + d) + 1 := by omega
          rw [hidx]
          exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq)).2).2
      have hfrozen : ∀ {a : ℕ → Tape} {q : ℕ → Fin j} {x : Tape},
          (∀ u : ℕ, u < n → ∃ w : Bool, M (q u) (x (n - u)) = some (w, false, q (u + 1)) ∧
            a (u + 1) = (fun i => if i = n - u then w else a u i)) →
          ∀ u : ℕ, u < n → ∀ t' : ℕ, u + 1 ≤ t' → t' ≤ n → a t' (n - u) = a (u + 1) (n - u) := by
        intro a q x hs u hu t' hlo hhi
        obtain ⟨d, rfl⟩ : ∃ d, t' = (u + 1) + d := ⟨t' - (u + 1), by omega⟩
        induction d with
        | zero => rfl
        | succ d ih =>
          obtain ⟨w, _, hasucc⟩ := hs ((u + 1) + d) (by omega)
          have hidx : (u + 1) + (d + 1) = ((u + 1) + d) + 1 := by omega
          rw [hidx, hasucc]
          have hne : n - u ≠ n - ((u + 1) + d) := by omega
          simp [hne, ih (by omega) (by omega)]
      refine ⟨hqeq, fun v hmv hvn => ?_⟩
      rw [hfrozen hs1 v hvn n (by omega) le_rfl, hfrozen hs2 v hvn n (by omega) le_rfl]
      obtain ⟨w1, hm1, ha1⟩ := hs1 v hvn
      obtain ⟨w2, hm2, ha2⟩ := hs2 v hvn
      rw [ha1, ha2]
      simp only [↓reduceIte]
      rw [hqeq v hmv (by omega), hag v hmv hvn] at hm1
      have heq := hm1.symm.trans hm2
      exact (Prod.mk.inj (Option.some.inj heq)).1
    let mkTape (w : Fin m → Bool) : Tape := fun i =>
      if h : n - m + 1 ≤ i ∧ i ≤ n then w ⟨n - i, by omega⟩ else false
    let mkQuery (w : Fin m → Bool) (c : Fin m) : Tape := fun i =>
      if i = n - m - c.val then true else mkTape w i
    have hFquery : ∀ (w : Fin m → Bool) (c : Fin m),
        F n (mkQuery w c) (n - m - c.val) = w c := by
      intro w c
      have hft_eq : ∀ rem : ℕ, rem ≤ m → m - rem ≤ c.val →
          firstTrueFrom n (mkQuery w c) rem = some c.val := by
        intro rem
        induction rem with
        | zero => intro _ hc; omega
        | succ r ih =>
          intro hrem hc
          have hlt : m + (m - (r + 1)) < n := by omega
          rw [hft_succ]
          by_cases heq : m - (r + 1) = c.val
          · have hqtrue : mkQuery w c (n - m - (m - (r + 1))) = true := by simp [mkQuery, heq]
            simp only [hlt, hqtrue, ↓reduceIte]
            exact congrArg some heq
          · have hqfalse : mkQuery w c (n - m - (m - (r + 1))) = false := by
              have hne : n - m - (m - (r + 1)) ≠ n - m - c.val := by omega
              simp [mkQuery, mkTape, hne, show ¬ (n - m < n - m - (m - (r + 1))) by omega]
            simp only [hlt, hqfalse, Bool.false_eq_true, ↓reduceIte]
            exact ih (by omega) (by omega)
      have hft := hft_eq m le_rfl (by omega)
      simp only [F, hft, ↓reduceIte]
      have hne : n - c.val ≠ n - m - c.val := by omega
      have hrange : n - m + 1 ≤ n - c.val ∧ n - c.val ≤ n := by omega
      simp only [mkQuery, mkTape, hne, hrange, ↓reduceIte, ↓reduceDIte, and_self]
      exact congrArg w (Fin.ext (by dsimp; omega))
    let stateAt (w : Fin m → Bool) : Fin j :=
      (Classical.choose (hstrict (mkTape w))) m
    have hInj : Function.Injective stateAt := by
      intro w1 w2 hseq
      funext c
      let x1 := mkQuery w1 c
      let x2 := mkQuery w2 c
      obtain ⟨q1, a1, hq10, _, ha1n, hs1⟩ := hstrict x1
      obtain ⟨q2, a2, hq20, _, ha2n, hs2⟩ := hstrict x2
      let q1t := Classical.choose (hstrict (mkTape w1))
      obtain ⟨a1t, hq1t0, _, _, hs1t⟩ := Classical.choose_spec (hstrict (mkTape w1))
      let q2t := Classical.choose (hstrict (mkTape w2))
      obtain ⟨a2t, hq2t0, _, _, hs2t⟩ := Classical.choose_spec (hstrict (mkTape w2))
      have hq1m : q1 m = stateAt w1 := by
        apply hdet_prefix hq10 hq1t0 hs1 hs1t m (by omega)
        intro v hv
        have hne : n - v ≠ n - m - c.val := by omega
        simp [x1, mkQuery, hne]
      have hq2m : q2 m = stateAt w2 := by
        apply hdet_prefix hq20 hq2t0 hs2 hs2t m (by omega)
        intro v hv
        have hne : n - v ≠ n - m - c.val := by omega
        simp [x2, mkQuery, hne]
      have hqm : q1 m = q2 m := by rw [hq1m, hq2m, hseq]
      have hsame := (hdet_suffix hs1 hs2 hqm (fun v hmv hvn => by
        have hno : ¬ (n - m < n - v) := by omega
        simp [x1, x2, mkQuery, mkTape, hno])).2 (m + c.val) (by omega) (by omega)
      have hpos : n - (m + c.val) = n - m - c.val := by omega
      rw [hpos] at hsame
      rw [ha1n (n - m - c.val) (by omega) (by omega),
          ha2n (n - m - c.val) (by omega) (by omega),
          hFquery w1 c, hFquery w2 c] at hsame
      exact hsame
    have hcard := Fintype.card_le_of_injective stateAt hInj
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard
  -- Deterministic transition runner helpers
  let nextCfg (k : ℕ) (step : Fin k → Bool → Bool × Bool × Fin k)
      (cfg : Fin k × ℕ × Tape) : Fin k × ℕ × Tape :=
    let res := step cfg.1 (cfg.2.2 cfg.2.1)
    (res.2.2, if res.2.1 then cfg.2.1 + 1 else cfg.2.1 - 1,
      fun i => if i = cfg.2.1 then res.1 else cfg.2.2 i)
  let reach (k : ℕ) (step : Fin k → Bool → Bool × Bool × Fin k)
      (n T : ℕ) (c1 c2 : Fin k × ℕ × Tape) : Prop :=
    Nat.iterate (nextCfg k step) T c1 = c2 ∧
    ∀ u : ℕ, u < T →
      1 ≤ (Nat.iterate (nextCfg k step) u c1).2.1 ∧
      (Nat.iterate (nextCfg k step) u c1).2.1 ≤ n
  have reach_zero : ∀ {k : ℕ} {step : Fin k → Bool → Bool × Bool × Fin k} {n : ℕ}
      (c : Fin k × ℕ × Tape), reach k step n 0 c c := fun c =>
    ⟨rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  have reach_one : ∀ {k : ℕ} {step : Fin k → Bool → Bool × Bool × Fin k} {n : ℕ}
      {q : Fin k} {pos : ℕ} {a : Tape} {c2 : Fin k × ℕ × Tape},
      1 ≤ pos → pos ≤ n → nextCfg k step (q, pos, a) = c2 → reach k step n 1 (q, pos, a) c2 := by
    intro k step n q pos a c2 h1 h2 hnext
    refine ⟨by simpa using hnext, ?_⟩
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact ⟨h1, h2⟩
  have reach_trans : ∀ {k : ℕ} {step : Fin k → Bool → Bool × Bool × Fin k} {n t1 t2 : ℕ}
      {c1 c2 c3 : Fin k × ℕ × Tape},
      reach k step n t1 c1 c2 → reach k step n t2 c2 c3 →
      reach k step n (t1 + t2) c1 c3 := by
    intro k step n t1 t2 c1 c2 c3 ⟨he1, hb1⟩ ⟨he2, hb2⟩
    refine ⟨?_, ?_⟩
    · have hsw : t1 + t2 = t2 + t1 := by omega
      rw [hsw, Function.iterate_add_apply, he1, he2]
    · intro u hu
      by_cases hlt : u < t1
      · exact hb1 u hlt
      · have hsplit : u = (u - t1) + t1 := by omega
        rw [hsplit, Function.iterate_add_apply, he1]
        exact hb2 (u - t1) (by omega)
  have mkRun : ∀ {k : ℕ} {step : Fin k → Bool → Bool × Bool × Fin k}
      {s qf : Fin k} {b n T : ℕ} {x y af : Tape},
      T ≤ n + 2 * b →
      reach k step n T (s, n, x) (qf, 0, af) →
      (∀ i : ℕ, 1 ≤ i → i ≤ n → af i = y i) →
      run k (fun q bit => some (step q bit)) s b n x y := by
    intro k step s qf b n T x y af hT ⟨he, hb⟩ hy
    refine ⟨T,
      fun u => (Nat.iterate (nextCfg k step) u (s, n, x)).1,
      fun u => (Nat.iterate (nextCfg k step) u (s, n, x)).2.1,
      fun u => (Nat.iterate (nextCfg k step) u (s, n, x)).2.2,
      hT, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only; rw [he]
    · intro i hi1 hi2
      dsimp only; rw [he]
      exact hy i hi1 hi2
    · intro u hu
      obtain ⟨hp1, hp2⟩ := hb u hu
      refine ⟨hp1, hp2, ?_⟩
      refine ⟨(step (Nat.iterate (nextCfg k step) u (s, n, x)).1
          ((Nat.iterate (nextCfg k step) u (s, n, x)).2.2
            (Nat.iterate (nextCfg k step) u (s, n, x)).2.1)).1,
        (step (Nat.iterate (nextCfg k step) u (s, n, x)).1
          ((Nat.iterate (nextCfg k step) u (s, n, x)).2.2
            (Nat.iterate (nextCfg k step) u (s, n, x)).2.1)).2.1,
        ?_, ?_, ?_⟩
      · dsimp only; rw [Function.iterate_succ_apply']
      · dsimp only; rw [Function.iterate_succ_apply']
      · dsimp only; rw [Function.iterate_succ_apply']
  have tape_id : ∀ (a : Tape) (pos : ℕ), (fun i => if i = pos then a pos else a i) = a := by
    intro a pos
    funext i
    split_ifs with h
    · rw [h]
    · rfl
  have tape_self : ∀ (a : Tape) (pos : ℕ) (bit : Bool), a pos = bit →
      (fun i => if i = pos then bit else a i) = a := by
    intro a pos bit hb
    funext i
    split_ifs with h
    · rw [h, hb]
    · rfl
  -- Part 2: Explicit revisit-budget-m machine with K = 5 * m + 2 states
  let K : ℕ := 5 * m + 2
  let sSkip (i : Fin m) : Fin K := ⟨i.val, by omega⟩
  let sWait (c : Fin m) : Fin K := ⟨m + c.val, by omega⟩
  let sRight (r : Fin m) : Fin K := ⟨2 * m + r.val, by omega⟩
  let sRead : Fin K := ⟨3 * m, by omega⟩
  let sLeft (r : Fin m) (w : Bool) : Fin K :=
    ⟨3 * m + 1 + 2 * r.val + (if w then 1 else 0), by cases w <;> simp <;> omega⟩
  let sDrain : Fin K := ⟨5 * m + 1, by omega⟩
  let stepK (q : Fin K) (bit : Bool) : Bool × Bool × Fin K :=
    if h1 : q.val < m then
      if h1' : q.val + 1 < m then (bit, false, sSkip ⟨q.val + 1, h1'⟩)
      else (bit, false, sWait ⟨0, by omega⟩)
    else if h2 : q.val < 2 * m then
      let c := q.val - m
      if bit then (bit, true, sRight ⟨1, by omega⟩)
      else if h2' : c + 1 < m then (bit, false, sWait ⟨c + 1, h2'⟩)
      else (bit, false, sDrain)
    else if h3 : q.val < 3 * m then
      let r := q.val - 2 * m
      if h3' : r + 1 < m then (bit, true, sRight ⟨r + 1, h3'⟩)
      else (bit, true, sRead)
    else if q.val = 3 * m then
      (bit, false, sLeft ⟨0, by omega⟩ bit)
    else if q.val < 5 * m + 1 then
      let off := q.val - (3 * m + 1)
      let r := off / 2
      let w := off % 2 == 1
      if h5' : r + 1 < m then (bit, false, sLeft ⟨r + 1, h5'⟩ w)
      else (w, false, sDrain)
    else
      (bit, false, sDrain)
  have stepK_skip : ∀ (i : Fin m) (bit : Bool),
      stepK (sSkip i) bit =
        if h : i.val + 1 < m then (bit, false, sSkip ⟨i.val + 1, h⟩)
        else (bit, false, sWait ⟨0, by omega⟩) := by
    intro i bit
    have hi : (sSkip i).val < m := i.isLt
    simp only [stepK, hi, ↓reduceDIte]
    rfl
  have stepK_wait : ∀ (c : Fin m) (bit : Bool),
      stepK (sWait c) bit =
        if bit then (bit, true, sRight ⟨1, by omega⟩)
        else if h : c.val + 1 < m then (bit, false, sWait ⟨c.val + 1, h⟩)
        else (bit, false, sDrain) := by
    intro c bit
    have h1 : ¬ (sWait c).val < m := by show ¬ m + c.val < m; omega
    have h2 : (sWait c).val < 2 * m := by show m + c.val < 2 * m; omega
    have hsub : (sWait c).val - m = c.val := by show m + c.val - m = c.val; omega
    simp only [stepK, h1, h2, ↓reduceDIte, hsub]
  have stepK_right : ∀ (r : Fin m) (bit : Bool),
      stepK (sRight r) bit =
        if h : r.val + 1 < m then (bit, true, sRight ⟨r.val + 1, h⟩)
        else (bit, true, sRead) := by
    intro r bit
    have h1 : ¬ (sRight r).val < m := by show ¬ 2 * m + r.val < m; omega
    have h2 : ¬ (sRight r).val < 2 * m := by show ¬ 2 * m + r.val < 2 * m; omega
    have h3 : (sRight r).val < 3 * m := by show 2 * m + r.val < 3 * m; omega
    have hsub : (sRight r).val - 2 * m = r.val := by show 2 * m + r.val - 2 * m = r.val; omega
    simp only [stepK, h1, h2, h3, ↓reduceDIte, hsub]
  have stepK_read : ∀ (bit : Bool),
      stepK sRead bit = (bit, false, sLeft ⟨0, by omega⟩ bit) := by
    intro bit
    have h1 : ¬ sRead.val < m := by show ¬ 3 * m < m; omega
    have h2 : ¬ sRead.val < 2 * m := by show ¬ 3 * m < 2 * m; omega
    have h3 : ¬ sRead.val < 3 * m := by show ¬ 3 * m < 3 * m; omega
    simp only [stepK, h1, h2, h3, ↓reduceDIte, ↓reduceIte, sRead]
  have stepK_left : ∀ (r : Fin m) (w bit : Bool),
      stepK (sLeft r w) bit =
        if h : r.val + 1 < m then (bit, false, sLeft ⟨r.val + 1, h⟩ w)
        else (w, false, sDrain) := by
    intro r w bit
    have h1 : ¬ (sLeft r w).val < m := by
      show ¬ 3 * m + 1 + 2 * r.val + (if w then 1 else 0) < m; cases w <;> simp <;> omega
    have h2 : ¬ (sLeft r w).val < 2 * m := by
      show ¬ 3 * m + 1 + 2 * r.val + (if w then 1 else 0) < 2 * m; cases w <;> simp <;> omega
    have h3 : ¬ (sLeft r w).val < 3 * m := by
      show ¬ 3 * m + 1 + 2 * r.val + (if w then 1 else 0) < 3 * m; cases w <;> simp <;> omega
    have h4 : (sLeft r w).val ≠ 3 * m := by
      show 3 * m + 1 + 2 * r.val + (if w then 1 else 0) ≠ 3 * m; cases w <;> simp <;> omega
    have h5 : (sLeft r w).val < 5 * m + 1 := by
      show 3 * m + 1 + 2 * r.val + (if w then 1 else 0) < 5 * m + 1; cases w <;> simp <;> omega
    have hdiv : ((sLeft r w).val - (3 * m + 1)) / 2 = r.val := by
      show (3 * m + 1 + 2 * r.val + (if w then 1 else 0) - (3 * m + 1)) / 2 = r.val
      cases w <;> simp <;> omega
    have hmod : (((sLeft r w).val - (3 * m + 1)) % 2 == 1) = w := by
      show ((3 * m + 1 + 2 * r.val + (if w then 1 else 0) - (3 * m + 1)) % 2 == 1) = w
      cases w <;> simp <;> omega
    simp only [stepK, h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte, hdiv, hmod]
  have stepK_drain : ∀ (bit : Bool), stepK sDrain bit = (bit, false, sDrain) := by
    intro bit
    have h1 : ¬ sDrain.val < m := by show ¬ 5 * m + 1 < m; omega
    have h2 : ¬ sDrain.val < 2 * m := by show ¬ 5 * m + 1 < 2 * m; omega
    have h3 : ¬ sDrain.val < 3 * m := by show ¬ 5 * m + 1 < 3 * m; omega
    have h4 : sDrain.val ≠ 3 * m := by show 5 * m + 1 ≠ 3 * m; omega
    have h5 : ¬ sDrain.val < 5 * m + 1 := by show ¬ 5 * m + 1 < 5 * m + 1; omega
    simp only [stepK, h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]
  have hDrain : ∀ (n pos : ℕ) (a : Tape), pos ≤ n →
      reach K stepK n pos (sDrain, pos, a) (sDrain, 0, a) := by
    intro n pos a hpos
    induction pos with
    | zero => exact reach_zero _
    | succ p ih =>
      have h1 : reach K stepK n 1 (sDrain, p + 1, a) (sDrain, p, a) := by
        apply reach_one (by omega) hpos
        simp [nextCfg, stepK_drain, tape_id]
      have h2 := ih (by omega)
      have := reach_trans h1 h2
      rwa [show 1 + p = p + 1 by omega] at this
  have hWalkLeft : ∀ (n : ℕ) (a : Tape) (w : Bool) (rem : ℕ) (hrem : rem ≤ m) (hr : 0 < rem)
      (pos : ℕ) (hlo : rem ≤ pos) (hhi : pos ≤ n),
      reach K stepK n rem (sLeft ⟨m - rem, by omega⟩ w, pos, a)
        (sDrain, pos - rem, fun i => if i = pos - rem + 1 then w else a i) := by
    intro n a w rem
    induction rem with
    | zero => intro _ hr; omega
    | succ r ih =>
      intro hrem _ pos hlo hhi
      cases r with
      | zero =>
        have hstep : reach K stepK n 1 (sLeft ⟨m - 1, by omega⟩ w, pos, a)
            (sDrain, pos - 1, fun i => if i = pos then w else a i) := by
          apply reach_one (by omega) hhi
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          simp [nextCfg, stepK_left, hnot]
        have heq : pos - 1 + 1 = pos := by omega
        simpa [heq] using hstep
      | succ r' =>
        have hlt : (m - (r' + 2)) + 1 < m := by omega
        have hstep : reach K stepK n 1 (sLeft ⟨m - (r' + 2), by omega⟩ w, pos, a)
            (sLeft ⟨m - (r' + 1), by omega⟩ w, pos - 1, a) := by
          apply reach_one (by omega) hhi
          have hidx : (⟨m - (r' + 2) + 1, hlt⟩ : Fin m) = ⟨m - (r' + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp [nextCfg, stepK_left, hlt, hidx, tape_id]
        have hrest := ih (by omega) (by omega) (pos - 1) (by omega) (by omega)
        have hcomb := reach_trans hstep hrest
        have h1 : 1 + (r' + 1) = r' + 2 := by omega
        have h2 : pos - 1 - (r' + 1) = pos - (r' + 2) := by omega
        simpa [h1, h2] using hcomb
  have hWalkRight : ∀ (n : ℕ) (a : Tape) (rem : ℕ) (hrem : rem ≤ m) (hr : 0 < rem)
      (pos : ℕ) (hlo : 1 ≤ pos) (hhi : pos + rem - 1 ≤ n),
      reach K stepK n rem (sRight ⟨m - rem, by omega⟩, pos, a)
        (sRead, pos + rem, a) := by
    intro n a rem
    induction rem with
    | zero => intro _ hr; omega
    | succ r ih =>
      intro hrem _ pos hlo hhi
      cases r with
      | zero =>
        have hstep : reach K stepK n 1 (sRight ⟨m - 1, by omega⟩, pos, a)
            (sRead, pos + 1, a) := by
          apply reach_one hlo (by omega)
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          simp [nextCfg, stepK_right, hnot, tape_id]
        exact hstep
      | succ r' =>
        have hlt : (m - (r' + 2)) + 1 < m := by omega
        have hstep : reach K stepK n 1 (sRight ⟨m - (r' + 2), by omega⟩, pos, a)
            (sRight ⟨m - (r' + 1), by omega⟩, pos + 1, a) := by
          apply reach_one hlo (by omega)
          have hidx : (⟨m - (r' + 2) + 1, hlt⟩ : Fin m) = ⟨m - (r' + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp [nextCfg, stepK_right, hlt, hidx, tape_id]
        have hrest := ih (by omega) (by omega) (pos + 1) (by omega) (by omega)
        have hcomb := reach_trans hstep hrest
        have h1 : 1 + (r' + 1) = r' + 2 := by omega
        have h2 : pos + 1 + (r' + 1) = pos + (r' + 2) := by omega
        simpa [h1, h2] using hcomb
  have hSkip : ∀ (n : ℕ) (x : Tape) (rem : ℕ) (hrem : rem ≤ m) (hr : 0 < rem)
      (pos : ℕ) (hlo : 1 ≤ pos) (hhi : pos ≤ n),
      (pos ≤ rem → ∃ qf : Fin K, reach K stepK n pos (sSkip ⟨m - rem, by omega⟩, pos, x) (qf, 0, x)) ∧
      (rem < pos → reach K stepK n rem (sSkip ⟨m - rem, by omega⟩, pos, x)
        (sWait ⟨0, by omega⟩, pos - rem, x)) := by
    intro n x rem
    induction rem with
    | zero => intro _ hr; omega
    | succ r ih =>
      intro hrem _ pos hlo hhi
      cases r with
      | zero =>
        have hnot : ¬ (m - 1 + 1 < m) := by omega
        have s1 : reach K stepK n 1 (sSkip ⟨m - 1, by omega⟩, pos, x)
            (sWait ⟨0, by omega⟩, pos - 1, x) := by
          apply reach_one hlo hhi
          simp [nextCfg, stepK_skip, hnot, tape_id]
        refine ⟨fun hle => ?_, fun _ => s1⟩
        have hp1 : pos = 1 := by omega
        subst hp1
        exact ⟨sWait ⟨0, by omega⟩, s1⟩
      | succ r' =>
        have hlt : (m - (r' + 2)) + 1 < m := by omega
        have hidx : (⟨m - (r' + 2) + 1, hlt⟩ : Fin m) = ⟨m - (r' + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have s1 : reach K stepK n 1 (sSkip ⟨m - (r' + 2), by omega⟩, pos, x)
            (sSkip ⟨m - (r' + 1), by omega⟩, pos - 1, x) := by
          apply reach_one hlo hhi
          simp [nextCfg, stepK_skip, hlt, hidx, tape_id]
        refine ⟨fun hle => ?_, fun hgt => ?_⟩
        · by_cases hp1 : pos = 1
          · subst hp1
            exact ⟨sSkip ⟨m - (r' + 1), by omega⟩, s1⟩
          · obtain ⟨qf, hrest⟩ := (ih (by omega) (by omega) (pos - 1) (by omega) (by omega)).1 (by omega)
            have hcomb := reach_trans s1 hrest
            rw [show 1 + (pos - 1) = pos by omega] at hcomb
            exact ⟨qf, hcomb⟩
        · have hrest := (ih (by omega) (by omega) (pos - 1) (by omega) (by omega)).2 (by omega)
          have hcomb := reach_trans s1 hrest
          have h1 : 1 + (r' + 1) = r' + 2 := by omega
          have h2 : pos - 1 - (r' + 1) = pos - (r' + 2) := by omega
          simpa [h1, h2] using hcomb
  have hWait : ∀ (n : ℕ) (x : Tape) (rem : ℕ) (hrem : rem ≤ m) (hr : 0 < rem)
      (hpos : m + (m - rem) < n),
      ∃ (T : ℕ) (qf : Fin K), T ≤ (n - m - (m - rem)) + 2 * m ∧
        reach K stepK n T (sWait ⟨m - rem, by omega⟩, n - m - (m - rem), x)
          (qf, 0, fun i =>
            match firstTrueFrom n x rem with
            | none => x i
            | some c' => if i = n - m - c' then x (n - c') else x i) := by
    intro n x rem
    induction rem with
    | zero => intro _ hr; omega
    | succ r ih =>
      intro hrem _ hpos
      have hpos1 : 1 ≤ n - m - (m - (r + 1)) := by omega
      have hpos2 : n - m - (m - (r + 1)) ≤ n := by omega
      cases hx : x (n - m - (m - (r + 1))) with
      | true =>
        have hft : firstTrueFrom n x (r + 1) = some (m - (r + 1)) := by
          rw [hft_succ]; simp [hpos, hx]
        refine ⟨(n - m - (m - (r + 1))) + 2 * m, sDrain, le_rfl, ?_⟩
        rw [hft]
        have s1 : reach K stepK n 1 (sWait ⟨m - (r + 1), by omega⟩, n - m - (m - (r + 1)), x)
            (sRight ⟨1, by omega⟩, n - m - (m - (r + 1)) + 1, x) := by
          apply reach_one hpos1 hpos2
          simp only [nextCfg, stepK_wait, hx, ↓reduceIte, tape_self x _ true hx]
        have s2 : reach K stepK n (m - 1) (sRight ⟨1, by omega⟩, n - m - (m - (r + 1)) + 1, x)
            (sRead, n - (m - (r + 1)), x) := by
          have hrw := hWalkRight n x (m - 1) (by omega) (by omega) (n - m - (m - (r + 1)) + 1)
            (by omega) (by omega)
          have hidx : m - (m - 1) = 1 := by omega
          have hdst : n - m - (m - (r + 1)) + 1 + (m - 1) = n - (m - (r + 1)) := by omega
          simpa [hidx, hdst] using hrw
        have s3 : reach K stepK n 1 (sRead, n - (m - (r + 1)), x)
            (sLeft ⟨0, by omega⟩ (x (n - (m - (r + 1)))), n - (m - (r + 1)) - 1, x) := by
          apply reach_one (by omega) (by omega)
          simp [nextCfg, stepK_read, tape_id]
        have s4 : reach K stepK n m
            (sLeft ⟨0, by omega⟩ (x (n - (m - (r + 1)))), n - (m - (r + 1)) - 1, x)
            (sDrain, n - m - (m - (r + 1)) - 1,
              fun i => if i = n - m - (m - (r + 1)) then x (n - (m - (r + 1))) else x i) := by
          have hlw := hWalkLeft n x (x (n - (m - (r + 1)))) m le_rfl (by omega)
            (n - (m - (r + 1)) - 1) (by omega) (by omega)
          have hidx : m - m = 0 := by omega
          have hdst1 : n - (m - (r + 1)) - 1 - m = n - m - (m - (r + 1)) - 1 := by omega
          have hdst2 : n - m - (m - (r + 1)) - 1 + 1 = n - m - (m - (r + 1)) := by omega
          simpa [hidx, hdst1, hdst2] using hlw
        have s5 : reach K stepK n (n - m - (m - (r + 1)) - 1)
            (sDrain, n - m - (m - (r + 1)) - 1,
              fun i => if i = n - m - (m - (r + 1)) then x (n - (m - (r + 1))) else x i)
            (sDrain, 0,
              fun i => if i = n - m - (m - (r + 1)) then x (n - (m - (r + 1))) else x i) :=
          hDrain n (n - m - (m - (r + 1)) - 1) _ (by omega)
        have htot := reach_trans (reach_trans (reach_trans (reach_trans s1 s2) s3) s4) s5
        have hsum : 1 + (m - 1) + 1 + m + (n - m - (m - (r + 1)) - 1) =
            (n - m - (m - (r + 1))) + 2 * m := by omega
        rwa [hsum] at htot
      | false =>
        have hft : firstTrueFrom n x (r + 1) = firstTrueFrom n x r := by
          rw [hft_succ]; simp [hpos, hx]
        rw [hft]
        cases r with
        | zero =>
          rw [hft_zero]
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          have s1 : reach K stepK n 1 (sWait ⟨m - 1, by omega⟩, n - m - (m - 1), x)
              (sDrain, n - m - (m - 1) - 1, x) := by
            apply reach_one hpos1 hpos2
            simp only [nextCfg, stepK_wait, hx, hnot, ↓reduceIte, ↓reduceDIte,
              Bool.false_eq_true, tape_self x _ false hx]
          have s2 := hDrain n (n - m - (m - 1) - 1) x (by omega)
          refine ⟨1 + (n - m - (m - 1) - 1), sDrain, by omega, reach_trans s1 s2⟩
        | succ r' =>
          have hlt : (m - (r' + 2)) + 1 < m := by omega
          have s1 : reach K stepK n 1 (sWait ⟨m - (r' + 2), by omega⟩, n - m - (m - (r' + 2)), x)
              (sWait ⟨m - (r' + 1), by omega⟩, n - m - (m - (r' + 1)), x) := by
            apply reach_one hpos1 hpos2
            have hidx : (⟨m - (r' + 2) + 1, hlt⟩ : Fin m) = ⟨m - (r' + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hdst : n - m - (m - (r' + 2)) - 1 = n - m - (m - (r' + 1)) := by omega
            simp only [nextCfg, stepK_wait, hx, hlt, hidx, hdst, ↓reduceIte, ↓reduceDIte,
              Bool.false_eq_true, tape_self x _ false hx]
          by_cases hnext : m + (m - (r' + 1)) < n
          · obtain ⟨T', qf, hT', hr'⟩ := ih (by omega) (by omega) hnext
            exact ⟨1 + T', qf, by omega, reach_trans s1 hr'⟩
          · have hftNone : firstTrueFrom n x (r' + 1) = none := by
              rw [hft_succ]; simp [hnext]
            have hzero : n - m - (m - (r' + 1)) = 0 := by omega
            refine ⟨1, sWait ⟨m - (r' + 1), by omega⟩, by omega, ?_⟩
            rw [hftNone]
            simpa [hzero] using s1
  have hSizeK : size F m K := by
    refine ⟨fun q bit => some (stepK q bit), sSkip ⟨0, by omega⟩, fun n x hn => ?_⟩
    have hidx0 : m - m = 0 := by omega
    by_cases hmn : n ≤ m
    · obtain ⟨qf, hr⟩ := (hSkip n x m le_rfl (by omega) n hn le_rfl).1 hmn
      have hftNone : firstTrueFrom n x m = none := by
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h1 : firstTrueFrom n x (m' + 1) = none := by
          rw [hft_succ]
          have hnot : ¬ (m + (m - (m' + 1)) < n) := by omega
          simp only [hnot, ↓reduceIte]
        exact hm' ▸ h1
      have hr' : reach K stepK n n (sSkip ⟨0, by omega⟩, n, x) (qf, 0, x) := by
        simpa [hidx0] using hr
      exact mkRun (y := F n x) (b := m) (by omega) hr' (fun i _ _ => by simp [F, hftNone])
    · have hs1 : reach K stepK n m (sSkip ⟨0, by omega⟩, n, x) (sWait ⟨0, by omega⟩, n - m, x) := by
        have := (hSkip n x m le_rfl (by omega) n hn le_rfl).2 (by omega)
        simpa [hidx0] using this
      obtain ⟨T', qf, hT', hs2⟩ := hWait n x m le_rfl (by omega) (by omega)
      have htot := reach_trans hs1 (by simpa [hidx0] using hs2)
      exact mkRun (y := F n x) (by omega) htot (fun _ _ _ => rfl)
  -- Part 3: Explicit zero-revisit machine proving `∃ j, size F 0 j`
  let Q0 : Type := (Fin m × (Fin m → Bool)) ⊕ (Fin m × (Fin m → Bool)) ⊕ Unit
  let J0 : ℕ := Fintype.card Q0
  let e0 : Q0 ≃ Fin J0 := Fintype.equivFin Q0
  let rawStep0 (q : Q0) (bit : Bool) : Bool × Bool × Q0 :=
    match q with
    | Sum.inl (i, buf) =>
      let buf' : Fin m → Bool := fun idx => if idx = i then bit else buf idx
      if h : i.val + 1 < m then (bit, false, Sum.inl (⟨i.val + 1, h⟩, buf'))
      else (bit, false, Sum.inr (Sum.inl (⟨0, by omega⟩, buf')))
    | Sum.inr (Sum.inl (c, buf)) =>
      if bit then (buf c, false, Sum.inr (Sum.inr ()))
      else if h : c.val + 1 < m then (bit, false, Sum.inr (Sum.inl (⟨c.val + 1, h⟩, buf)))
      else (bit, false, Sum.inr (Sum.inr ()))
    | Sum.inr (Sum.inr ()) =>
      (bit, false, Sum.inr (Sum.inr ()))
  let step0 (q : Fin J0) (bit : Bool) : Bool × Bool × Fin J0 :=
    let res := rawStep0 (e0.symm q) bit
    (res.1, res.2.1, e0 res.2.2)
  have hDrain0 : ∀ (n pos : ℕ) (a : Tape), pos ≤ n →
      reach J0 step0 n pos (e0 (Sum.inr (Sum.inr ())), pos, a)
        (e0 (Sum.inr (Sum.inr ())), 0, a) := by
    intro n pos a hpos
    induction pos with
    | zero => exact reach_zero _
    | succ p ih =>
      have s1 : reach J0 step0 n 1 (e0 (Sum.inr (Sum.inr ())), p + 1, a)
          (e0 (Sum.inr (Sum.inr ())), p, a) := by
        apply reach_one (by omega) hpos
        simp [nextCfg, step0, rawStep0, tape_id]
      have s2 := ih (by omega)
      have := reach_trans s1 s2
      rwa [show 1 + p = p + 1 by omega] at this
  have hWait0 : ∀ (n : ℕ) (x : Tape) (buf : Fin m → Bool)
      (hbuf : ∀ idx : Fin m, idx.val < n → buf idx = x (n - idx.val))
      (rem : ℕ) (hrem : rem ≤ m) (hr : 0 < rem) (hpos : m + (m - rem) < n),
      ∃ qf : Fin J0,
        reach J0 step0 n (n - m - (m - rem))
          (e0 (Sum.inr (Sum.inl (⟨m - rem, by omega⟩, buf))), n - m - (m - rem), x)
          (qf, 0, fun i =>
            match firstTrueFrom n x rem with
            | none => x i
            | some c' => if i = n - m - c' then x (n - c') else x i) := by
    intro n x buf hbuf rem
    induction rem with
    | zero => intro _ hr; omega
    | succ r ih =>
      intro hrem _ hpos
      have hpos1 : 1 ≤ n - m - (m - (r + 1)) := by omega
      have hpos2 : n - m - (m - (r + 1)) ≤ n := by omega
      cases hx : x (n - m - (m - (r + 1))) with
      | true =>
        have hft : firstTrueFrom n x (r + 1) = some (m - (r + 1)) := by
          rw [hft_succ]; simp [hpos, hx]
        rw [hft]
        have hbc : buf ⟨m - (r + 1), by omega⟩ = x (n - (m - (r + 1))) :=
          hbuf ⟨m - (r + 1), by omega⟩ (by omega)
        have s1 : reach J0 step0 n 1
            (e0 (Sum.inr (Sum.inl (⟨m - (r + 1), by omega⟩, buf))), n - m - (m - (r + 1)), x)
            (e0 (Sum.inr (Sum.inr ())), n - m - (m - (r + 1)) - 1,
              fun i => if i = n - m - (m - (r + 1)) then x (n - (m - (r + 1))) else x i) := by
          apply reach_one hpos1 hpos2
          simp [nextCfg, step0, rawStep0, hx, hbc]
        have s2 := hDrain0 n (n - m - (m - (r + 1)) - 1)
          (fun i => if i = n - m - (m - (r + 1)) then x (n - (m - (r + 1))) else x i) (by omega)
        have htot := reach_trans s1 s2
        rw [show 1 + (n - m - (m - (r + 1)) - 1) = n - m - (m - (r + 1)) by omega] at htot
        exact ⟨e0 (Sum.inr (Sum.inr ())), htot⟩
      | false =>
        have hft : firstTrueFrom n x (r + 1) = firstTrueFrom n x r := by
          rw [hft_succ]; simp [hpos, hx]
        rw [hft]
        cases r with
        | zero =>
          rw [hft_zero]
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          have s1 : reach J0 step0 n 1
              (e0 (Sum.inr (Sum.inl (⟨m - 1, by omega⟩, buf))), n - m - (m - 1), x)
              (e0 (Sum.inr (Sum.inr ())), n - m - (m - 1) - 1, x) := by
            apply reach_one hpos1 hpos2
            simp only [nextCfg, step0, rawStep0, Equiv.symm_apply_apply, hx, hnot,
              ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, tape_self x _ false hx]
          have s2 := hDrain0 n (n - m - (m - 1) - 1) x (by omega)
          have htot := reach_trans s1 s2
          rw [show 1 + (n - m - (m - 1) - 1) = n - m - (m - 1) by omega] at htot
          exact ⟨e0 (Sum.inr (Sum.inr ())), htot⟩
        | succ r' =>
          have hlt : (m - (r' + 2)) + 1 < m := by omega
          have s1 : reach J0 step0 n 1
              (e0 (Sum.inr (Sum.inl (⟨m - (r' + 2), by omega⟩, buf))), n - m - (m - (r' + 2)), x)
              (e0 (Sum.inr (Sum.inl (⟨m - (r' + 1), by omega⟩, buf))),
                n - m - (m - (r' + 1)), x) := by
            apply reach_one hpos1 hpos2
            have hidx : (⟨m - (r' + 2) + 1, hlt⟩ : Fin m) = ⟨m - (r' + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hdst : n - m - (m - (r' + 2)) - 1 = n - m - (m - (r' + 1)) := by omega
            simp only [nextCfg, step0, rawStep0, Equiv.symm_apply_apply, hx, hlt, hidx, hdst,
              ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, tape_self x _ false hx]
          by_cases hnext : m + (m - (r' + 1)) < n
          · obtain ⟨qf, hrest⟩ := ih (by omega) (by omega) hnext
            have htot := reach_trans s1 hrest
            rw [show 1 + (n - m - (m - (r' + 1))) = n - m - (m - (r' + 2)) by omega] at htot
            exact ⟨qf, htot⟩
          · have hftNone : firstTrueFrom n x (r' + 1) = none := by
              rw [hft_succ]; simp [hnext]
            have hzero : n - m - (m - (r' + 1)) = 0 := by omega
            have hone : n - m - (m - (r' + 2)) = 1 := by omega
            refine ⟨e0 (Sum.inr (Sum.inl (⟨m - (r' + 1), by omega⟩, buf))), ?_⟩
            rw [hftNone, hone]
            simpa [hone, hzero] using s1
  have hCollect0 : ∀ (n : ℕ) (x : Tape) (rem : ℕ) (hrem : rem ≤ m) (hr : 0 < rem)
      (buf : Fin m → Bool)
      (hbuf : ∀ idx : Fin m, idx.val < m - rem → buf idx = x (n - idx.val))
      (hpos : m - rem < n),
      (n - (m - rem) ≤ rem →
        ∃ qf : Fin J0, reach J0 step0 n (n - (m - rem))
          (e0 (Sum.inl (⟨m - rem, by omega⟩, buf)), n - (m - rem), x) (qf, 0, x)) ∧
      (rem < n - (m - rem) →
        ∃ buf' : Fin m → Bool,
          (∀ idx : Fin m, buf' idx = x (n - idx.val)) ∧
          reach J0 step0 n rem
            (e0 (Sum.inl (⟨m - rem, by omega⟩, buf)), n - (m - rem), x)
            (e0 (Sum.inr (Sum.inl (⟨0, by omega⟩, buf'))), n - m, x)) := by
    intro n x rem
    induction rem with
    | zero => intro _ hr; omega
    | succ r ih =>
      intro hrem _ buf hbuf hpos
      let i := m - (r + 1)
      have hi : i < m := by omega
      let buf' : Fin m → Bool := fun idx => if idx = ⟨i, hi⟩ then x (n - i) else buf idx
      have hbuf' : ∀ idx : Fin m, idx.val < i + 1 → buf' idx = x (n - idx.val) := by
        intro idx hidx
        by_cases heq : idx = ⟨i, hi⟩
        · simp [buf', heq]
        · have hlt : idx.val < i := by
            have : idx.val ≠ i := fun h => heq (Fin.ext h)
            omega
          simp [buf', heq, hbuf idx hlt]
      cases r with
      | zero =>
        have hnot : ¬ (i + 1 < m) := by omega
        have s1 : reach J0 step0 n 1
            (e0 (Sum.inl (⟨i, hi⟩, buf)), n - i, x)
            (e0 (Sum.inr (Sum.inl (⟨0, by omega⟩, buf'))), n - i - 1, x) := by
          apply reach_one (by omega) (by omega)
          simp [nextCfg, step0, rawStep0, hnot, tape_id, buf']
        refine ⟨fun hle => ?_, fun _ => ⟨buf', fun idx => hbuf' idx (by omega), ?_⟩⟩
        · have h1 : n - i = 1 := by omega
          refine ⟨e0 (Sum.inr (Sum.inl (⟨0, by omega⟩, buf'))), ?_⟩
          have h1' : n - (m - 1) = 1 := h1
          rw [h1']
          simpa [h1] using s1
        · have hdst : n - i - 1 = n - m := by omega
          simpa [hdst] using s1
      | succ r' =>
        have hlt : i + 1 < m := by omega
        have s1 : reach J0 step0 n 1
            (e0 (Sum.inl (⟨i, hi⟩, buf)), n - i, x)
            (e0 (Sum.inl (⟨m - (r' + 1), by omega⟩, buf')), n - (m - (r' + 1)), x) := by
          apply reach_one (by omega) (by omega)
          have hidx : (⟨i + 1, hlt⟩ : Fin m) = ⟨m - (r' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          have hdst : n - i - 1 = n - (m - (r' + 1)) := by omega
          simp [nextCfg, step0, rawStep0, hlt, hidx, hdst, tape_id, buf']
        refine ⟨fun hle => ?_, fun hgt => ?_⟩
        · by_cases hp1 : n - i = 1
          · refine ⟨e0 (Sum.inl (⟨m - (r' + 1), by omega⟩, buf')), ?_⟩
            have hzero : n - (m - (r' + 1)) = 0 := by omega
            have hp1' : n - (m - (r' + 2)) = 1 := hp1
            rw [hp1']
            simpa [hp1, hzero] using s1
          · obtain ⟨qf, hrest⟩ :=
              (ih (by omega) (by omega) buf' (fun idx h => hbuf' idx (by omega)) (by omega)).1
                (by omega)
            have htot := reach_trans s1 hrest
            rw [show 1 + (n - (m - (r' + 1))) = n - i by omega] at htot
            exact ⟨qf, htot⟩
        · obtain ⟨buf'', hbuf'', hrest⟩ :=
            (ih (by omega) (by omega) buf' (fun idx h => hbuf' idx (by omega)) (by omega)).2
              (by omega)
          have htot := reach_trans s1 hrest
          rw [show 1 + (r' + 1) = r' + 2 by omega] at htot
          exact ⟨buf'', hbuf'', htot⟩
  have hSize0 : size F 0 J0 := by
    refine ⟨fun q bit => some (step0 q bit), e0 (Sum.inl (⟨0, by omega⟩, fun _ => false)),
      fun n x hn => ?_⟩
    have hidx0 : m - m = 0 := by omega
    by_cases hmn : n ≤ m
    · obtain ⟨qf, hr⟩ :=
        (hCollect0 n x m le_rfl (by omega) (fun _ => false) (fun _ h => by omega) (by omega)).1
          (by omega)
      have hftNone : firstTrueFrom n x m = none := by
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h1 : firstTrueFrom n x (m' + 1) = none := by
          rw [hft_succ]
          have hnot : ¬ (m + (m - (m' + 1)) < n) := by omega
          simp only [hnot, ↓reduceIte]
        exact hm' ▸ h1
      have hr' : reach J0 step0 n n (e0 (Sum.inl (⟨0, by omega⟩, fun _ => false)), n, x) (qf, 0, x) := by
        simpa [hidx0] using hr
      exact mkRun (y := F n x) (b := 0) (by omega) hr' (fun i _ _ => by simp [F, hftNone])
    · obtain ⟨buf', hbuf', hs1⟩ :=
        (hCollect0 n x m le_rfl (by omega) (fun _ => false) (fun _ h => by omega) (by omega)).2
          (by omega)
      obtain ⟨qf, hs2⟩ := hWait0 n x buf' (fun idx _ => hbuf' idx) m le_rfl (by omega) (by omega)
      have htot := reach_trans (by simpa [hidx0] using hs1) (by simpa [hidx0] using hs2)
      exact mkRun (y := F n x) (by omega) htot (fun _ _ _ => rfl)
  -- Part 4: Pick minimum k and minimum j via Nat.find
  have hexK : ∃ k : ℕ, size F m k := ⟨K, hSizeK⟩
  have hexJ : ∃ j : ℕ, size F 0 j := ⟨J0, hSize0⟩
  let k : ℕ := Nat.find hexK
  let j : ℕ := Nat.find hexJ
  have hbestK : best F m k := ⟨Nat.find_spec hexK, fun k' hk' => Nat.find_min' hexK hk'⟩
  have hbestJ : best F 0 j := ⟨Nat.find_spec hexJ, fun j' hj' => Nat.find_min' hexJ hj'⟩
  have hk_le : k ≤ K := Nat.find_min' hexK hSizeK
  have hj_ge : 2 ^ m ≤ j := hLower0 j (Nat.find_spec hexJ)
  refine ⟨m, t, k, j, F, hBt, le_rfl, hbestJ, hbestK, ?_⟩
  have hpow : 2 ^ m = 2 ^ t * 2 ^ t := by
    change 2 ^ (2 * t) = 2 ^ t * 2 ^ t
    rw [show 2 * t = t + t by omega, pow_add]
  have h1 : 2 ^ t * k ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_left (2 ^ t) (by omega)
  omega
