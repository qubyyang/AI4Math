import Mathlib

theorem Conjectures.Goldbach.TmBoundedRevisitShortFailure : (by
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
    ∃ C : ℕ, 0 < C ∧
      ∀ (k m b : ℕ) (M : Tab k) (s : Fin k) (u : Fin m)
        (D : Fin m → Bool → Bool → Fin m) (acc : Fin m → Prop),
        let good := fun (n : ℕ) (x : Tape) =>
          ∃ (y : Tape) (v : ℕ → Fin m),
            run k M s b n x y ∧ v 0 = u ∧ acc (v n) ∧
            (∀ i : ℕ, i < n → v (i+1) = D (v i) (x (n-i)) (y (n-i)))
        (∃ (n : ℕ) (x : Tape), 0 < n ∧ ¬ good n x) →
        ∃ (n : ℕ) (x : Tape), 0 < n ∧ n ≤ C * k * m * (b+1) ∧ ¬ good n x) := by
  dsimp only
  refine ⟨6, by omega, ?_⟩
  intro k m b M s u D acc hex
  let good : ℕ → (ℕ → Bool) → Prop := fun n x =>
    ∃ (y : ℕ → Bool) (v : ℕ → Fin m),
      (∃ (T : ℕ) (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → ℕ → Bool),
        T ≤ n + 2 * b ∧ q 0 = s ∧ h 0 = n ∧ a 0 = x ∧ h T = 0 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ n → a T i = y i) ∧
        (∀ t : ℕ, t < T →
          1 ≤ h t ∧ h t ≤ n ∧
          ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t + 1)) ∧
            h (t + 1) = (if r then h t + 1 else h t - 1) ∧
            a (t + 1) = (fun i => if i = h t then w else a t i))) ∧
      v 0 = u ∧ acc (v n) ∧
      (∀ i : ℕ, i < n → v (i + 1) = D (v i) (x (n - i)) (y (n - i)))
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  let Cfg := Fin k × ℕ × (ℕ → Bool) × ℕ
  let stepCfg (n : ℕ) (c : Cfg) : Option Cfg :=
    if 1 ≤ c.2.1 ∧ c.2.1 ≤ n then
      match M c.1 (c.2.2.1 c.2.1) with
      | none => none
      | some (w, r, q') =>
        some (q', if r then c.2.1 + 1 else c.2.1 - 1,
              fun i => if i = c.2.1 then w else c.2.2.1 i,
              if r then c.2.2.2 + 1 else c.2.2.2)
    else none
  let stepOpt (n : ℕ) (o : Option Cfg) : Option Cfg := o.bind (stepCfg n)
  let iter (n : ℕ) (c0 : Cfg) (t : ℕ) : Option Cfg := (stepOpt n)^[t] (some c0)
  have iter_zero : ∀ n c0, iter n c0 0 = some c0 := by
    intro n c0; rfl
  have iter_succ : ∀ n c0 t, iter n c0 (t + 1) = (iter n c0 t).bind (stepCfg n) := by
    intro n c0 t
    change (stepOpt n)^[t + 1] (some c0) = stepOpt n ((stepOpt n)^[t] (some c0))
    exact Function.iterate_succ_apply' (stepOpt n) t (some c0)
  have iter_none_mono : ∀ n c0 t₁ t₂,
      t₁ ≤ t₂ → iter n c0 t₁ = none → iter n c0 t₂ = none := by
    intro n c0 t₁ t₂ hle hn
    induction hle with
    | refl => exact hn
    | step _ ih => rw [iter_succ, ih]; rfl
  have iter_inv : ∀ n x t q h a rc,
      iter n (s, n, x, 0) t = some (q, h, a, rc) → h + t = n + 2 * rc := by
    intro n x t
    induction t with
    | zero =>
      intro q h a rc ht
      simp [iter_zero] at ht
      rcases ht with ⟨_, rfl, _, rfl⟩
      omega
    | succ t ih =>
      intro q h a rc ht
      rw [iter_succ] at ht
      cases hprev : iter n (s, n, x, 0) t with
      | none => simp [hprev] at ht
      | some c =>
        rcases c with ⟨q0, h0, a0, rc0⟩
        have hinv := ih q0 h0 a0 rc0 hprev
        simp [hprev, stepCfg] at ht
        rcases ht with ⟨⟨hh1, _⟩, hst⟩
        cases hM : M q0 (a0 h0) with
        | none => simp [hM] at hst
        | some tr =>
          rcases tr with ⟨w, r, q'⟩
          simp [hM] at hst
          rcases hst with ⟨_, rfl, _, rfl⟩
          cases r <;> simp <;> omega
  have iter_rc_mono : ∀ n c0 t₁ t₂ q₁ h₁ a₁ rc₁ q₂ h₂ a₂ rc₂,
      t₁ ≤ t₂ →
      iter n c0 t₁ = some (q₁, h₁, a₁, rc₁) →
      iter n c0 t₂ = some (q₂, h₂, a₂, rc₂) →
      rc₁ ≤ rc₂ := by
    intro n c0 t₁ t₂ q₁ h₁ a₁ rc₁ q₂ h₂ a₂ rc₂ hle h1 h2
    induction hle generalizing q₂ h₂ a₂ rc₂ with
    | refl =>
      rw [h1] at h2
      simp at h2
      omega
    | @step r hle' ih =>
      rw [iter_succ] at h2
      cases hm' : iter n c0 r with
      | none => simp [hm'] at h2
      | some c =>
        rcases c with ⟨qm, hm0, am, rcm⟩
        have hle_rc := ih qm hm0 am rcm hm'
        simp [hm', stepCfg] at h2
        rcases h2 with ⟨_, hst⟩
        cases hM : M qm (am hm0) with
        | none => simp [hM] at hst
        | some tr =>
          rcases tr with ⟨w, dir, q'⟩
          simp [hM] at hst
          rcases hst with ⟨_, _, _, rfl⟩
          cases dir <;> simp <;> omega
  have iter_stop_zero : ∀ n c0 t₁ t₂ q a rc,
      t₁ < t₂ → iter n c0 t₁ = some (q, 0, a, rc) → iter n c0 t₂ = none := by
    intro n c0 t₁ t₂ q a rc hlt h1
    have hsucc : iter n c0 (t₁ + 1) = none := by
      rw [iter_succ, h1]; simp [stepCfg]
    exact iter_none_mono n c0 (t₁ + 1) t₂ hlt hsucc
  have iter_stop_over : ∀ n c0 t₁ t₂ q a rc,
      t₁ < t₂ → iter n c0 t₁ = some (q, n + 1, a, rc) → iter n c0 t₂ = none := by
    intro n c0 t₁ t₂ q a rc hlt h1
    have hsucc : iter n c0 (t₁ + 1) = none := by
      rw [iter_succ, h1]; simp [stepCfg]
    exact iter_none_mono n c0 (t₁ + 1) t₂ hlt hsucc
  have iter_unique_zero : ∀ n c0 t₁ t₂ q₁ a₁ rc₁ q₂ a₂ rc₂,
      iter n c0 t₁ = some (q₁, 0, a₁, rc₁) →
      iter n c0 t₂ = some (q₂, 0, a₂, rc₂) →
      t₁ = t₂ ∧ q₁ = q₂ ∧ a₁ = a₂ ∧ rc₁ = rc₂ := by
    intro n c0 t₁ t₂ q₁ a₁ rc₁ q₂ a₂ rc₂ h1 h2
    have ht : t₁ = t₂ := by
      rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
      · have := iter_stop_zero n c0 t₁ t₂ q₁ a₁ rc₁ hlt h1
        rw [this] at h2; cases h2
      · exact heq
      · have := iter_stop_zero n c0 t₂ t₁ q₂ a₂ rc₂ hgt h2
        rw [this] at h1; cases h1
    subst ht
    rw [h1] at h2
    simp at h2
    exact ⟨rfl, h2⟩
  let accFun (n : ℕ) (x y : ℕ → Bool) (i : ℕ) : Fin m :=
    Nat.rec u (fun r st => D st (x (n - r)) (y (n - r))) i
  have accFun_eq : ∀ n x y (v : ℕ → Fin m),
      v 0 = u → (∀ i, i < n → v (i + 1) = D (v i) (x (n - i)) (y (n - i))) →
      ∀ i, i ≤ n → v i = accFun n x y i := by
    intro n x y v hv0 hstep i hi
    induction i with
    | zero => exact hv0
    | succ i ih =>
      rw [hstep i (by omega), ih (by omega)]
  have accFun_congr_tape : ∀ n x y₁ y₂,
      (∀ i, 1 ≤ i → i ≤ n → y₁ i = y₂ i) →
      ∀ t, t ≤ n → accFun n x y₁ t = accFun n x y₂ t := by
    intro n x y₁ y₂ hagree t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      change D (accFun n x y₁ t) (x (n - t)) (y₁ (n - t)) =
             D (accFun n x y₂ t) (x (n - t)) (y₂ (n - t))
      rw [ih (by omega), hagree (n - t) (by omega) (by omega)]
  have run_to_iter : ∀ (n : ℕ) (x y : ℕ → Bool),
      (∃ (T : ℕ) (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → ℕ → Bool),
        T ≤ n + 2 * b ∧ q 0 = s ∧ h 0 = n ∧ a 0 = x ∧ h T = 0 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ n → a T i = y i) ∧
        (∀ t : ℕ, t < T →
          1 ≤ h t ∧ h t ≤ n ∧
          ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t + 1)) ∧
            h (t + 1) = (if r then h t + 1 else h t - 1) ∧
            a (t + 1) = (fun i => if i = h t then w else a t i))) →
      ∃ T q a rc,
        iter n (s, n, x, 0) T = some (q, 0, a, rc) ∧
        rc ≤ b ∧
        ∀ i, 1 ≤ i → i ≤ n → a i = y i := by
    intro n x y ⟨T, q, h, a, hT, hq0, hh0, ha0, hhT, hagree, hsteps⟩
    have hbuild : ∀ t, t ≤ T → ∃ rc, iter n (s, n, x, 0) t = some (q t, h t, a t, rc) := by
      intro t ht
      induction t with
      | zero => exact ⟨0, by simp [iter_zero, hq0, hh0, ha0]⟩
      | succ t ih =>
        obtain ⟨rc, hrc⟩ := ih (by omega)
        obtain ⟨hh1, hh2, w, r, hM, hhn, han⟩ := hsteps t (by omega)
        refine ⟨if r then rc + 1 else rc, ?_⟩
        rw [iter_succ, hrc]
        simp [stepCfg, hh1, hh2, hM, hhn, han]
    obtain ⟨rc, hrc⟩ := hbuild T (le_refl T)
    have hinv := iter_inv n x T (q T) (h T) (a T) rc hrc
    refine ⟨T, q T, a T, rc, ?_, by omega, hagree⟩
    simpa [hhT] using hrc
  have good_to_iter : ∀ n x, good n x →
      ∃ T q a rc,
        iter n (s, n, x, 0) T = some (q, 0, a, rc) ∧
        rc ≤ b ∧
        acc (accFun n x a n) := by
    intro n x ⟨y, v, hrun, hv0, hacc, hvstep⟩
    obtain ⟨T, q, a, rc, hit, hrc, hagree⟩ := run_to_iter n x y hrun
    refine ⟨T, q, a, rc, hit, hrc, ?_⟩
    have h1 := accFun_eq n x y v hv0 hvstep n (le_refl n)
    have h2 := accFun_congr_tape n x y a (fun i hi1 hi2 => (hagree i hi1 hi2).symm) n (le_refl n)
    rw [h1, h2] at hacc
    exact hacc
  have not_good_of_zero : ∀ n x T q a rc,
      iter n (s, n, x, 0) T = some (q, 0, a, rc) →
      ¬ acc (accFun n x a n) →
      ¬ good n x := by
    intro n x T q a rc hit hna hg
    obtain ⟨T', q', a', rc', hit', _, hacc'⟩ := good_to_iter n x hg
    obtain ⟨rfl, _, rfl, _⟩ := iter_unique_zero n (s, n, x, 0) T T' q a rc q' a' rc' hit hit'
    exact hna hacc'
  have not_good_of_stuck : ∀ n x t q h a rc,
      iter n (s, n, x, 0) t = some (q, h, a, rc) →
      1 ≤ h → h ≤ n →
      M q (a h) = none →
      ¬ good n x := by
    intro n x t q h a rc hit hh1 hh2 hM hg
    obtain ⟨T, q', a', rc', hit', _, _⟩ := good_to_iter n x hg
    by_cases hle : T ≤ t
    · rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have := iter_stop_zero n (s, n, x, 0) T t q' a' rc' hlt hit'
        rw [this] at hit; cases hit
      · subst heq; rw [hit'] at hit; simp at hit; omega
    · have hnone : iter n (s, n, x, 0) (t + 1) = none := by
        rw [iter_succ, hit]; simp [stepCfg, hh1, hh2, hM]
      have := iter_none_mono n (s, n, x, 0) (t + 1) T (by omega) hnone
      rw [this] at hit'; cases hit'
  have not_good_of_over : ∀ n x t q a rc w q',
      iter n (s, n, x, 0) t = some (q, n, a, rc) →
      1 ≤ n →
      M q (a n) = some (w, true, q') →
      ¬ good n x := by
    intro n x t q a rc w q' hit hn hM hg
    obtain ⟨T, qT, aT, rcT, hitT, _, _⟩ := good_to_iter n x hg
    by_cases hle : T ≤ t
    · rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have := iter_stop_zero n (s, n, x, 0) T t qT aT rcT hlt hitT
        rw [this] at hit; cases hit
      · subst heq; rw [hitT] at hit; simp at hit; omega
    · have hsucc : iter n (s, n, x, 0) (t + 1) =
          some (q', n + 1, fun i => if i = n then w else a i, rc + 1) := by
        rw [iter_succ, hit]; simp [stepCfg, hn, hM]
      rcases Nat.lt_or_eq_of_le (show t + 1 ≤ T by omega) with hlt | heq
      · have := iter_stop_over n (s, n, x, 0) (t + 1) T q' (fun i => if i = n then w else a i) (rc + 1) hlt hsucc
        rw [this] at hitT; cases hitT
      · subst heq; rw [hsucc] at hitT; simp at hitT
  have not_good_of_budget : ∀ n x t q h a w q',
      iter n (s, n, x, 0) t = some (q, h, a, b) →
      1 ≤ h → h ≤ n →
      M q (a h) = some (w, true, q') →
      ¬ good n x := by
    intro n x t q h a w q' hit hh1 hh2 hM hg
    obtain ⟨T, qT, aT, rcT, hitT, hrcT, _⟩ := good_to_iter n x hg
    by_cases hle : T ≤ t
    · rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have := iter_stop_zero n (s, n, x, 0) T t qT aT rcT hlt hitT
        rw [this] at hit; cases hit
      · subst heq; rw [hitT] at hit; simp at hit; omega
    · have hsucc : iter n (s, n, x, 0) (t + 1) =
          some (q', h + 1, fun i => if i = h then w else a i, b + 1) := by
        rw [iter_succ, hit]; simp [stepCfg, hh1, hh2, hM]
      have hge := iter_rc_mono n (s, n, x, 0) (t + 1) T q' (h + 1)
        (fun i => if i = h then w else a i) (b + 1) qT 0 aT rcT (by omega) hsucc hitT
      omega
  have walk_ivt : ∀ (f : ℕ → ℕ) (t₀ t₁ c : ℕ),
      t₀ ≤ t₁ →
      (∀ t, t₀ ≤ t → t < t₁ → f (t + 1) ≤ f t + 1 ∧ f t ≤ f (t + 1) + 1) →
      f t₁ ≤ c → c ≤ f t₀ →
      ∃ t, t₀ ≤ t ∧ t ≤ t₁ ∧ f t = c := by
    intro f t₀ t₁ c hle hstep h1 h0
    have haux : ∀ d, (∀ t, t₀ ≤ t → t < t₀ + d → f (t + 1) ≤ f t + 1 ∧ f t ≤ f (t + 1) + 1) →
        f (t₀ + d) ≤ c → c ≤ f t₀ → ∃ t, t₀ ≤ t ∧ t ≤ t₀ + d ∧ f t = c := by
      intro d
      induction d with
      | zero =>
        intro _ ha hb
        simp only [Nat.add_zero] at ha
        exact ⟨t₀, le_refl _, by omega, by omega⟩
      | succ d ih =>
        intro hs ha hb
        have hst := hs (t₀ + d) (by omega) (by omega)
        by_cases hc : f (t₀ + d) ≤ c
        · obtain ⟨t, ht1, ht2, hft⟩ := ih (fun t a b => hs t a (by omega)) hc hb
          exact ⟨t, ht1, by omega, hft⟩
        · refine ⟨t₀ + (d + 1), by omega, le_refl _, ?_⟩
          rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega] at ha ⊢
          omega
    obtain ⟨t, ht1, ht2, hft⟩ := haux (t₁ - t₀)
      (fun t a b => hstep t a (by omega))
      (by rwa [show t₀ + (t₁ - t₀) = t₁ by omega]) h0
    exact ⟨t, ht1, by omega, hft⟩
  have exists_gap : ∀ (B : Finset ℕ) (L N : ℕ),
      (B.card + 1) * L ≤ N →
      ∃ l : ℕ, 1 ≤ l ∧ l + L ≤ N + 1 ∧ ∀ c, l ≤ c → c < l + L → c ∉ B := by
    intro B L N hN
    by_contra hno
    push Not at hno
    have hL : ∀ p : Fin (B.card + 1),
        ∃ c ∈ B, p.val * L + 1 ≤ c ∧ c < p.val * L + 1 + L := by
      intro p
      have hbound : p.val * L + 1 + L ≤ N + 1 := by
        have hp : p.val + 1 ≤ B.card + 1 := p.isLt
        have : (p.val + 1) * L ≤ (B.card + 1) * L := Nat.mul_le_mul_right L hp
        have hmul : (p.val + 1) * L = p.val * L + L := Nat.succ_mul p.val L
        omega
      obtain ⟨c, hc1, hc2, hcB⟩ := hno (p.val * L + 1) (by omega) hbound
      exact ⟨c, hcB, hc1, hc2⟩
    choose f hfB hf1 hf2 using hL
    have hinj : Function.Injective (fun p : Fin (B.card + 1) => (⟨f p, hfB p⟩ : {x // x ∈ B})) := by
      intro p₁ p₂ heq
      have hfeq : f p₁ = f p₂ := congrArg Subtype.val heq
      have hp1 := hf1 p₁
      have hp2 := hf2 p₁
      have hq1 := hf1 p₂
      have hq2 := hf2 p₂
      ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : (p₁.val + 1) * L ≤ p₂.val * L := Nat.mul_le_mul_right L hlt
        have hmul : (p₁.val + 1) * L = p₁.val * L + L := Nat.succ_mul p₁.val L
        omega
      · have : (p₂.val + 1) * L ≤ p₁.val * L := Nat.mul_le_mul_right L hgt
        have hmul : (p₂.val + 1) * L = p₂.val * L + L := Nat.succ_mul p₂.val L
        omega
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  let badLen (n : ℕ) : Prop := 0 < n ∧ ∃ x, ¬ good n x
  have hbad : ∃ n, badLen n := by
    obtain ⟨n, x, hn, hg⟩ := hex
    exact ⟨n, hn, x, hg⟩
  classical
  let n := Nat.find hbad
  have hn_spec : badLen n := Nat.find_spec hbad
  have hn_pos : 0 < n := hn_spec.1
  obtain ⟨x, hx_bad⟩ := hn_spec.2
  have hn_min : ∀ n', n' < n → 0 < n' → ∀ x', good n' x' := by
    intro n' hlt hpos x'
    by_contra hnb
    exact Nat.find_min hbad hlt ⟨hpos, x', hnb⟩
  suffices hle : n ≤ 6 * k * m * (b + 1) by
    exact ⟨n, x, hn_pos, hle, hx_bad⟩
  by_contra hbig
  push Not at hbig
  let isValid (t : ℕ) : Prop :=
    ∃ q h a rc, iter n (s, n, x, 0) t = some (q, h, a, rc) ∧ 1 ≤ h ∧ h ≤ n ∧ rc ≤ b
  have hv0 : isValid 0 := ⟨s, n, x, 0, iter_zero n _, hn_pos, le_refl n, Nat.zero_le b⟩
  have hv_end : ¬ isValid (n + 2 * b + 1) := by
    intro ⟨q, h, a, rc, hit, _, _, hrc⟩
    have hinv := iter_inv n x (n + 2 * b + 1) q h a rc hit
    omega
  have hfirst : ∀ K, ¬ isValid K → ∃ t, (∀ i ≤ t, isValid i) ∧ ¬ isValid (t + 1) := by
    intro K hK
    have hEx : ∃ j, ¬ isValid j := ⟨K, hK⟩
    let j := Nat.find hEx
    have hj_not : ¬ isValid j := Nat.find_spec hEx
    have hj0 : 0 < j := by
      by_contra h0
      have : j = 0 := by omega
      rw [this] at hj_not
      exact hj_not hv0
    refine ⟨j - 1, ?_, ?_⟩
    · intro i hi
      by_contra hni
      exact Nat.find_min hEx (by omega) hni
    · rw [Nat.sub_add_cancel hj0]; exact hj_not
  obtain ⟨tStar, hvalid_le, hnot_valid_succ⟩ := hfirst (n + 2 * b + 1) hv_end
  let dflt : Cfg := (s, 0, x, 0)
  let cfgAt (t : ℕ) : Cfg := (iter n (s, n, x, 0) t).getD dflt
  let qAt (t : ℕ) : Fin k := (cfgAt t).1
  let hAt (t : ℕ) : ℕ := (cfgAt t).2.1
  let aAt (t : ℕ) : ℕ → Bool := (cfgAt t).2.2.1
  let rcAt (t : ℕ) : ℕ := (cfgAt t).2.2.2
  have hcfg_some : ∀ t ≤ tStar,
      iter n (s, n, x, 0) t = some (qAt t, hAt t, aAt t, rcAt t) ∧
      1 ≤ hAt t ∧ hAt t ≤ n ∧ rcAt t ≤ b := by
    intro t ht
    obtain ⟨q, h, a, rc, hit, h1, h2, hrc⟩ := hvalid_le t ht
    have hq : qAt t = q := by simp [qAt, cfgAt, hit]
    have hh : hAt t = h := by simp [hAt, cfgAt, hit]
    have ha : aAt t = a := by simp [aAt, cfgAt, hit]
    have hr : rcAt t = rc := by simp [rcAt, cfgAt, hit]
    rw [hq, hh, ha, hr]
    exact ⟨hit, h1, h2, hrc⟩
  have hq0 : qAt 0 = s := by
    simp [qAt, cfgAt, iter_zero]
  have hh0 : hAt 0 = n := by
    simp [hAt, cfgAt, iter_zero]
  have ha0 : aAt 0 = x := by
    simp [aAt, cfgAt, iter_zero]
  have hrc0 : rcAt 0 = 0 := by
    simp [rcAt, cfgAt, iter_zero]
  have hstep_at : ∀ t < tStar,
      ∃ w r : Bool,
        M (qAt t) (aAt t (hAt t)) = some (w, r, qAt (t + 1)) ∧
        hAt (t + 1) = (if r then hAt t + 1 else hAt t - 1) ∧
        aAt (t + 1) = (fun p => if p = hAt t then w else aAt t p) ∧
        rcAt (t + 1) = (if r then rcAt t + 1 else rcAt t) := by
    intro t ht
    obtain ⟨hct, h1, h2, _⟩ := hcfg_some t (by omega)
    obtain ⟨hct1, _, _, _⟩ := hcfg_some (t + 1) (by omega)
    rw [iter_succ, hct] at hct1
    simp [stepCfg, h1, h2] at hct1
    cases hM : M (qAt t) (aAt t (hAt t)) with
    | none => simp [hM] at hct1
    | some tr =>
      rcases tr with ⟨w, r, q'⟩
      simp only [hM, Option.some.injEq] at hct1
      have hq' : q' = qAt (t + 1) := congrArg (fun c : Cfg => c.1) hct1
      have hh' : (if r then hAt t + 1 else hAt t - 1) = hAt (t + 1) :=
        congrArg (fun c : Cfg => c.2.1) hct1
      have ha' : (fun p => if p = hAt t then w else aAt t p) = aAt (t + 1) :=
        congrArg (fun c : Cfg => c.2.2.1) hct1
      have hrc' : (if r then rcAt t + 1 else rcAt t) = rcAt (t + 1) :=
        congrArg (fun c : Cfg => c.2.2.2) hct1
      exact ⟨w, r, by rw [← hq'], hh'.symm, ha'.symm, hrc'.symm⟩
  have hinv_at : ∀ t ≤ tStar, hAt t + t = n + 2 * rcAt t := by
    intro t ht
    exact iter_inv n x t (qAt t) (hAt t) (aAt t) (rcAt t) (hcfg_some t ht).1
  have hwalk_step : ∀ t < tStar,
      hAt (t + 1) ≤ hAt t + 1 ∧ hAt t ≤ hAt (t + 1) + 1 := by
    intro t ht
    obtain ⟨_, r, _, hh', _, _⟩ := hstep_at t ht
    have h1 := (hcfg_some t (by omega)).2.1
    cases r <;> simp at hh' <;> omega
  have hnot_write : ∀ t₁ t₂ p,
      t₁ ≤ t₂ → t₂ ≤ tStar →
      (∀ t, t₁ ≤ t → t < t₂ → hAt t ≠ p) →
      aAt t₂ p = aAt t₁ p := by
    intro t₁ t₂ p hle h2 hne
    induction hle with
    | refl => rfl
    | @step r hle' ih =>
      obtain ⟨w, _, _, _, ha', _⟩ := hstep_at r (by omega)
      rw [ha']
      have hmp : p ≠ hAt r := (hne r hle' (Nat.lt_succ_self r)).symm
      simp only [hmp, ↓reduceIte]
      exact ih (by omega) (fun t a b => hne t a (by omega))
  obtain ⟨hcS, hS1, hS2, hSrc⟩ := hcfg_some tStar (le_refl tStar)
  have hfail_case :
      M (qAt tStar) (aAt tStar (hAt tStar)) = none ∨
      (∃ w q', M (qAt tStar) (aAt tStar (hAt tStar)) = some (w, false, q') ∧
        hAt tStar = 1 ∧
        ¬ acc (accFun n x (fun p => if p = 1 then w else aAt tStar p) n)) ∨
      (∃ w q', M (qAt tStar) (aAt tStar (hAt tStar)) = some (w, true, q') ∧
        hAt tStar = n) ∨
      (∃ w q', M (qAt tStar) (aAt tStar (hAt tStar)) = some (w, true, q') ∧
        rcAt tStar = b) := by
    cases hM : M (qAt tStar) (aAt tStar (hAt tStar)) with
    | none => left; rfl
    | some tr =>
      rcases tr with ⟨w, r, q'⟩
      have hsucc : iter n (s, n, x, 0) (tStar + 1) =
          some (q', if r then hAt tStar + 1 else hAt tStar - 1,
                fun p => if p = hAt tStar then w else aAt tStar p,
                if r then rcAt tStar + 1 else rcAt tStar) := by
        rw [iter_succ, hcS]; simp [stepCfg, hS1, hS2, hM]
      cases r with
      | false =>
        right; left
        have hh1 : hAt tStar = 1 := by
          by_contra hne
          apply hnot_valid_succ
          refine ⟨q', hAt tStar - 1, fun p => if p = hAt tStar then w else aAt tStar p, rcAt tStar, ?_, ?_, ?_, hSrc⟩
          · simpa using hsucc
          · omega
          · omega
        refine ⟨w, q', rfl, hh1, ?_⟩
        intro hacc_end
        apply hx_bad
        let aEnd : ℕ → Bool := fun p => if p = 1 then w else aAt tStar p
        have hsucc0 : iter n (s, n, x, 0) (tStar + 1) = some (q', 0, aEnd, rcAt tStar) := by
          simpa [hh1, aEnd] using hsucc
        have hTle : tStar + 1 ≤ n + 2 * b := by
          have hinv := iter_inv n x (tStar + 1) q' 0 aEnd (rcAt tStar) hsucc0
          omega
        let qF : ℕ → Fin k := fun t => if t = tStar + 1 then q' else qAt t
        let hF : ℕ → ℕ := fun t => if t = tStar + 1 then 0 else hAt t
        let aF : ℕ → ℕ → Bool := fun t => if t = tStar + 1 then aEnd else aAt t
        refine ⟨aEnd, accFun n x aEnd, ?_, rfl, hacc_end, fun i _ => rfl⟩
        refine ⟨tStar + 1, qF, hF, aF, hTle, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [qF, hq0]
        · simp [hF, hh0]
        · simp [aF, ha0]
        · simp [hF]
        · intro i _ _; simp [aF]
        · intro t ht
          have hne_t : t ≠ tStar + 1 := by omega
          by_cases hlt : t < tStar
          · have hne_t0 : t ≠ tStar := by omega
            obtain ⟨w0, r0, hM0, hh0', ha0', _⟩ := hstep_at t hlt
            obtain ⟨_, ht1, ht2, _⟩ := hcfg_some t (by omega)
            refine ⟨by simpa [hF, hne_t] using ht1, by simpa [hF, hne_t] using ht2,
              w0, r0, by simpa [qF, hF, aF, hne_t, hne_t0] using hM0,
              by simpa [hF, hne_t, hne_t0] using hh0',
              by simpa [hF, aF, hne_t, hne_t0] using ha0'⟩
          · have heq : t = tStar := by omega
            subst heq
            refine ⟨by simp [hF, hS1], by simp [hF, hS2],
              w, false, ?_, ?_, ?_⟩
            · simp [qF, hF, aF, hM]
            · simp [hF, hh1]
            · simp [hF, aF, hh1, aEnd]
      | true =>
        by_cases htop : hAt tStar = n
        · right; right; left; exact ⟨w, q', rfl, htop⟩
        · right; right; right
          refine ⟨w, q', rfl, ?_⟩
          by_contra hne
          apply hnot_valid_succ
          refine ⟨q', hAt tStar + 1, fun p => if p = hAt tStar then w else aAt tStar p, rcAt tStar + 1, ?_, ?_, ?_, ?_⟩
          · simpa using hsucc
          · omega
          · omega
          · omega
  by_cases hmin1 : ∃ t ≤ tStar, hAt t = 1
  · obtain ⟨tMin, htMin_le, htMin_eq⟩ := hmin1
    let Rset : Finset ℕ := (Finset.range tStar).filter (fun t => rcAt (t + 1) = rcAt t + 1)
    have hRcard_aux : ∀ t, t ≤ tStar →
        ((Finset.range t).filter (fun r => rcAt (r + 1) = rcAt r + 1)).card = rcAt t := by
      intro t ht
      induction t with
      | zero => simp [hrc0]
      | succ t ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        obtain ⟨_, r, _, _, _, hrc'⟩ := hstep_at t (by omega)
        have hih := ih (by omega)
        cases r with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrc'
          have hne : rcAt t ≠ rcAt t + 1 := by omega
          simp only [hrc', hne, ↓reduceIte, hih]
        | true =>
          simp only [↓reduceIte] at hrc'
          have hnotmem : t ∉ (Finset.range t).filter (fun r => rcAt (r + 1) = rcAt r + 1) := by
            simp
          simp only [hrc', ↓reduceIte, Finset.card_insert_of_notMem hnotmem, hih]
    have hRcard : Rset.card ≤ b := by
      have := hRcard_aux tStar (le_refl tStar)
      exact this.symm ▸ hSrc
    let B0 : Finset ℕ := insert (hAt tStar) (Rset.image hAt)
    have hB0_card : B0.card ≤ b + 1 := by
      have h1 : B0.card ≤ (Rset.image hAt).card + 1 := Finset.card_insert_le _ _
      have h2 : (Rset.image hAt).card ≤ Rset.card := Finset.card_image_le
      omega
    have hgap_bound : (B0.card + 1) * (k * m + 2) ≤ n - 1 := by
      have hkm : 1 ≤ k * m := Nat.mul_pos hk hm
      have h1 : k * m + 2 ≤ 3 * k * m := by nlinarith
      have h2 : B0.card + 1 ≤ 2 * (b + 1) := by omega
      have h3 : (B0.card + 1) * (k * m + 2) ≤ (2 * (b + 1)) * (3 * k * m) := Nat.mul_le_mul h2 h1
      have h4 : (2 * (b + 1)) * (3 * k * m) = 6 * k * m * (b + 1) := by ring
      omega
    obtain ⟨l, hl1, hl2, hgap⟩ := exists_gap B0 (k * m + 2) (n - 1) hgap_bound
    have hnotB : ∀ c, l ≤ c → c < l + (k * m + 2) → c ∉ B0 := hgap
    have hleft_of_notB : ∀ c, c ∉ B0 → ∀ t < tStar, hAt t = c →
        rcAt (t + 1) = rcAt t ∧ hAt (t + 1) = c - 1 := by
      intro c hcB t ht hht
      obtain ⟨_, r, _, hh', _, hrc'⟩ := hstep_at t ht
      cases r with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hh' hrc'
        exact ⟨hrc', by omega⟩
      | true =>
        simp only [↓reduceIte] at hh' hrc'
        exfalso; apply hcB
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨t, ?_, hht⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hrc'⟩
    have hhit_ex : ∀ c, l ≤ c → c < l + (k * m + 2) → ∃ t, t ≤ tStar ∧ hAt t = c := by
      intro c hc1 hc2
      obtain ⟨t, _, htS, hht⟩ := walk_ivt hAt 0 tMin c (Nat.zero_le _)
        (fun t _ hlt => hwalk_step t (by omega))
        (by omega) (by omega)
      exact ⟨t, by omega, hht⟩
    let τ (c : ℕ) : ℕ :=
      if hc : ∃ t, t ≤ tStar ∧ hAt t = c then Nat.find hc else 0
    have hτ_spec : ∀ c, l ≤ c → c < l + (k * m + 2) →
        τ c < tStar ∧ hAt (τ c) = c ∧
        (∀ t < τ c, c < hAt t) := by
      intro c hc1 hc2
      have hex_c := hhit_ex c hc1 hc2
      have hτ_def : τ c = Nat.find hex_c := by simp [τ, hex_c]
      have hspec := Nat.find_spec hex_c
      have hle_S : τ c ≤ tStar := by rw [hτ_def]; exact hspec.1
      have heq_c : hAt (τ c) = c := by rw [hτ_def]; exact hspec.2
      have hlt_S : τ c < tStar := by
        rcases Nat.lt_or_eq_of_le hle_S with hlt | heq
        · exact hlt
        · exfalso
          have hcB := hnotB c hc1 hc2
          apply hcB
          rw [← heq_c, heq]
          exact Finset.mem_insert_self _ _
      have hbefore : ∀ t < τ c, c < hAt t := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih =>
          have hprev := ih (by omega)
          have hne : hAt (t + 1) ≠ c := by
            intro heq
            exact Nat.find_min hex_c (by rw [← hτ_def]; exact ht) ⟨by omega, heq⟩
          have hst := hwalk_step t (by omega)
          omega
      exact ⟨hlt_S, heq_c, hbefore⟩
    have hτ_after : ∀ c, l + 1 ≤ c → c < l + (k * m + 2) →
        ∀ t, τ c < t → t ≤ tStar → hAt t < c := by
      intro c hc1 hc2 t ht htS
      obtain ⟨hτ_lt, hτ_eq, _⟩ := hτ_spec c (by omega) hc2
      have hcm1_notB : c - 1 ∉ B0 := hnotB (c - 1) (by omega) (by omega)
      have hc_notB : c ∉ B0 := hnotB c (by omega) hc2
      have hind : ∀ r, τ c + 1 + r ≤ tStar → hAt (τ c + 1 + r) < c := by
        intro r hr
        induction r with
        | zero =>
          have ⟨_, hnext⟩ := hleft_of_notB c hc_notB (τ c) hτ_lt hτ_eq
          simp only [Nat.add_zero]
          omega
        | succ r ih =>
          have hprev := ih (by omega)
          have hst := hwalk_step (τ c + 1 + r) (by omega)
          rw [show τ c + 1 + (r + 1) = τ c + 1 + r + 1 by omega]
          by_cases heqm : hAt (τ c + 1 + r) = c - 1
          · have ⟨_, hnext⟩ := hleft_of_notB (c - 1) hcm1_notB (τ c + 1 + r) (by omega) heqm
            rw [hnext]
            omega
          · omega
      have := hind (t - (τ c + 1)) (by omega)
      rwa [show τ c + 1 + (t - (τ c + 1)) = t by omega] at this
    let aEnd : ℕ → Bool :=
      match M (qAt tStar) (aAt tStar (hAt tStar)) with
      | some (w, false, _) => fun p => if p = hAt tStar then w else aAt tStar p
      | _ => aAt tStar
    let cellOf (p : Fin (k * m + 1)) : ℕ := l + 1 + p.val
    let sig (p : Fin (k * m + 1)) : Fin k × Fin m :=
      (qAt (τ (cellOf p)), accFun n x aEnd (n - cellOf p))
    have hcard_lt : Fintype.card (Fin k × Fin m) < Fintype.card (Fin (k * m + 1)) := by
      simp [Fintype.card_prod]
    obtain ⟨p₁, p₂, hne, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hcard_lt
    have hpair : ∃ j i, l + 1 ≤ j ∧ j < i ∧ i < l + (k * m + 2) ∧
        qAt (τ i) = qAt (τ j) ∧
        accFun n x aEnd (n - i) = accFun n x aEnd (n - j) := by
      have hval_ne : p₁.val ≠ p₂.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
      · refine ⟨cellOf p₁, cellOf p₂, by dsimp [cellOf]; omega, by dsimp [cellOf]; omega, by dsimp [cellOf]; have := p₂.isLt; omega, ?_, ?_⟩
        · exact congrArg (fun z : Fin k × Fin m => z.1) hsig.symm
        · exact congrArg (fun z : Fin k × Fin m => z.2) hsig.symm
      · refine ⟨cellOf p₂, cellOf p₁, by dsimp [cellOf]; omega, by dsimp [cellOf]; omega, by dsimp [cellOf]; have := p₁.isLt; omega, ?_, ?_⟩
        · exact congrArg (fun z : Fin k × Fin m => z.1) hsig
        · exact congrArg (fun z : Fin k × Fin m => z.2) hsig
    obtain ⟨j, i, hj1, hji, hi2, hq_eq, hacc_eq⟩ := hpair
    obtain ⟨hτi_lt, hτi_eq, hτi_bef⟩ := hτ_spec i (by omega) hi2
    obtain ⟨hτj_lt, hτj_eq, hτj_bef⟩ := hτ_spec j (by omega) (by omega)
    have hτi_aft := hτ_after i (by omega) hi2
    have hτj_aft := hτ_after j (by omega) (by omega)
    have hτ_lt_ji : τ i < τ j := by
      by_contra hge
      rcases Nat.lt_or_eq_of_le (show τ j ≤ τ i by omega) with hlt | heq
      · have := hτi_bef (τ j) hlt; omega
      · rw [← heq] at hτi_eq; omega
    have hmid_bounds : ∀ t, τ i ≤ t → t < τ j → j < hAt t ∧ hAt t ≤ i := by
      intro t ht1 ht2
      refine ⟨hτj_bef t ht2, ?_⟩
      rcases Nat.lt_or_eq_of_le ht1 with hlt | heq
      · exact Nat.le_of_lt (hτi_aft t hlt (by omega))
      · rw [← heq, hτi_eq]
    have hmid_rc : ∀ t, τ i ≤ t → t ≤ τ j → rcAt t = rcAt (τ i) := by
      intro t ht1 ht2
      induction ht1 with
      | refl => rfl
      | @step r hr ih =>
        have hbd := hmid_bounds r hr (by omega)
        have hr_notB : hAt r ∉ B0 := hnotB (hAt r) (by omega) (by omega)
        have ⟨hrc_eq, _⟩ := hleft_of_notB (hAt r) hr_notB r (by omega) rfl
        rw [hrc_eq, ih (by omega)]
    have hrc_ij : rcAt (τ j) = rcAt (τ i) := hmid_rc (τ j) (le_of_lt hτ_lt_ji) (le_refl _)
    have hdt : τ j - τ i = i - j := by
      have h1 := hinv_at (τ i) (by omega)
      have h2 := hinv_at (τ j) (by omega)
      omega
    let d := i - j
    let n' := n - d
    have hn'_pos : 0 < n' := by omega
    have hn'_lt : n' < n := by omega
    let shiftIdx (p : ℕ) : ℕ := if p ≤ j then p else p + d
    let x' : ℕ → Bool := fun p => x (shiftIdx p)
    have hphase1 : ∀ t, t ≤ τ i →
        iter n' (s, n', x', 0) t =
          some (qAt t, hAt t - d, fun p => aAt t (shiftIdx p), rcAt t) := by
      intro t ht
      induction t with
      | zero =>
        simp only [iter_zero, hq0, hh0, ha0, hrc0]
        rfl
      | succ t ih =>
        have hprev := ih (by omega)
        have hgt_i : i < hAt t := hτi_bef t (by omega)
        have hle_n : hAt t ≤ n := (hcfg_some t (by omega)).2.2.1
        obtain ⟨w, r, hM, hh', ha', hrc'⟩ := hstep_at t (by omega)
        have hsh_head : shiftIdx (hAt t - d) = hAt t := by
          simp only [shiftIdx]
          have : ¬ (hAt t - d ≤ j) := by omega
          simp only [this, ↓reduceIte]
          omega
        rw [iter_succ, hprev]
        have h1 : 1 ≤ hAt t - d := by omega
        have h2 : hAt t - d ≤ n' := by omega
        simp only [Option.bind_some, stepCfg, h1, h2, and_self, ↓reduceIte, hsh_head, hM]
        congr 1
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ hrc'.symm))
        · cases r <;> simp at hh' ⊢ <;> omega
        · funext p
          rw [ha']
          have heq_iff : (p = hAt t - d) ↔ (shiftIdx p = hAt t) := by
            simp only [shiftIdx]
            split_ifs <;> omega
          by_cases hp : p = hAt t - d
          · simp [hp, hsh_head]
          · have hp' := mt heq_iff.mpr hp
            simp [hp, hp']
    have hbridge : iter n' (s, n', x', 0) (τ i) =
        some (qAt (τ j), hAt (τ j), fun p => aAt (τ j) (shiftIdx p), rcAt (τ j)) := by
      have h1 := hphase1 (τ i) (le_refl _)
      rw [h1]
      congr 1
      refine Prod.ext hq_eq (Prod.ext ?_ (Prod.ext ?_ hrc_ij.symm))
      · dsimp only; omega
      · funext p
        symm
        apply hnot_write (τ i) (τ j) (shiftIdx p) (le_of_lt hτ_lt_ji) (by omega)
        intro t ht1 ht2
        have hbd := hmid_bounds t ht1 ht2
        simp only [shiftIdx]
        split_ifs <;> omega
    have hphase2 : ∀ r, τ j + r ≤ tStar →
        iter n' (s, n', x', 0) (τ i + r) =
          some (qAt (τ j + r), hAt (τ j + r), fun p => aAt (τ j + r) (shiftIdx p), rcAt (τ j + r)) := by
      intro r hr
      induction r with
      | zero => simpa using hbridge
      | succ r ih =>
        have hprev := ih (by omega)
        have hlt_j : hAt (τ j + r) ≤ j := by
          cases r with
          | zero => simp [hτj_eq]
          | succ r' =>
            exact Nat.le_of_lt (hτj_aft (τ j + (r' + 1)) (by omega) (by omega))
        have h1 : 1 ≤ hAt (τ j + r) := (hcfg_some (τ j + r) (by omega)).2.1
        have h2 : hAt (τ j + r) ≤ n' := by omega
        obtain ⟨w, dir, hM, hh', ha', hrc'⟩ := hstep_at (τ j + r) (by omega)
        have hsh_head : shiftIdx (hAt (τ j + r)) = hAt (τ j + r) := by
          simp [shiftIdx, hlt_j]
        rw [Nat.add_succ, iter_succ, hprev]
        simp only [Option.bind_some, stepCfg, h1, h2, and_self, ↓reduceIte, hsh_head, hM]
        rw [show τ j + (r + 1) = τ j + r + 1 by omega]
        congr 1
        refine Prod.ext rfl (Prod.ext hh'.symm (Prod.ext ?_ hrc'.symm))
        funext p
        dsimp only
        rw [ha']
        have heq_iff : (p = hAt (τ j + r)) ↔ (shiftIdx p = hAt (τ j + r)) := by
          simp only [shiftIdx]
          split_ifs <;> omega
        by_cases hp : p = hAt (τ j + r)
        · simp [hp, hsh_head]
        · simp [hp, mt heq_iff.mpr hp]
    let tStar' := τ i + (tStar - τ j)
    have htStar'_cfg : iter n' (s, n', x', 0) tStar' =
        some (qAt tStar, hAt tStar, fun p => aAt tStar (shiftIdx p), rcAt tStar) := by
      have h := hphase2 (tStar - τ j) (by omega)
      rwa [show τ j + (tStar - τ j) = tStar by omega] at h
    have hS_lt_j : hAt tStar < j := hτj_aft tStar (by omega) (le_refl tStar)
    have hsh_S : shiftIdx (hAt tStar) = hAt tStar := by
      simp [shiftIdx, le_of_lt hS_lt_j]
    have hbad' : ¬ good n' x' := by
      rcases hfail_case with hMnone | ⟨w, q', hM, hh1, hna⟩ | ⟨w, q', hM, htop⟩ | ⟨w, q', hM, hrcb⟩
      · exact not_good_of_stuck n' x' tStar' (qAt tStar) (hAt tStar)
          (fun p => aAt tStar (shiftIdx p)) (rcAt tStar) htStar'_cfg hS1 (by omega)
          (by rwa [hsh_S])
      · have haEnd_eq : aEnd = fun p => if p = 1 then w else aAt tStar p := by
          dsimp only [aEnd]
          rw [hM, hh1]
        let aEnd' : ℕ → Bool := fun p => aEnd (shiftIdx p)
        have hsucc' : iter n' (s, n', x', 0) (tStar' + 1) =
            some (q', 0, aEnd', rcAt tStar) := by
          rw [iter_succ, htStar'_cfg]
          simp only [Option.bind_some, stepCfg, hh1, show 1 ≤ n' by omega,
            show 1 ≤ 1 by omega, and_self, ↓reduceIte]
          have hM1 : M (qAt tStar) (aAt tStar (shiftIdx 1)) = some (w, false, q') := by
            have : shiftIdx 1 = 1 := by simp [shiftIdx]; omega
            rw [this, ← hh1]; exact hM
          simp only [hM1, Nat.sub_self, Bool.false_eq_true, ↓reduceIte]
          congr 1
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
          funext p
          dsimp only [aEnd']
          rw [haEnd_eq]
          have heq_iff : (p = 1) ↔ (shiftIdx p = 1) := by
            simp only [shiftIdx]
            split_ifs <;> omega
          by_cases hp : p = 1
          · simp [hp, shiftIdx, show 1 ≤ j by omega]
          · simp [hp, mt heq_iff.mpr hp]
        apply not_good_of_zero n' x' (tStar' + 1) q' aEnd' (rcAt tStar) hsucc'
        have hacc_pref : ∀ r, r ≤ n - i →
            accFun n' x' aEnd' r = accFun n x aEnd r := by
          intro r hr
          induction r with
          | zero => rfl
          | succ r ih =>
            change D (accFun n' x' aEnd' r) (x' (n' - r)) (aEnd' (n' - r)) =
                   D (accFun n x aEnd r) (x (n - r)) (aEnd (n - r))
            have hsh_r : shiftIdx (n' - r) = n - r := by
              simp only [shiftIdx]
              have : ¬ (n' - r ≤ j) := by omega
              simp only [this, ↓reduceIte]
              omega
            simp only [x', aEnd', hsh_r, ih (by omega)]
        have hacc_suf : ∀ r, r ≤ j →
            accFun n' x' aEnd' ((n - i) + r) = accFun n x aEnd ((n - j) + r) := by
          intro r hr
          induction r with
          | zero =>
            simp only [Nat.add_zero]
            rw [hacc_pref (n - i) (le_refl _), hacc_eq]
          | succ r ih =>
            rw [Nat.add_succ, Nat.add_succ]
            change D (accFun n' x' aEnd' ((n - i) + r)) (x' (n' - ((n - i) + r))) (aEnd' (n' - ((n - i) + r))) =
                   D (accFun n x aEnd ((n - j) + r)) (x (n - ((n - j) + r))) (aEnd (n - ((n - j) + r)))
            have hidx_eq : n' - ((n - i) + r) = n - ((n - j) + r) := by omega
            have hsh_r : shiftIdx (n - ((n - j) + r)) = n - ((n - j) + r) := by
              simp only [shiftIdx]
              have : n - ((n - j) + r) ≤ j := by omega
              simp only [this, ↓reduceIte]
            simp only [x', aEnd', hidx_eq, hsh_r, ih (by omega)]
        have hacc_final : accFun n' x' aEnd' n' = accFun n x aEnd n := by
          have h := hacc_suf j (le_refl j)
          rwa [show (n - i) + j = n' by omega, show (n - j) + j = n by omega] at h
        rw [hacc_final, haEnd_eq]
        exact hna
      · omega
      · rw [hrcb] at htStar'_cfg
        exact not_good_of_budget n' x' tStar' (qAt tStar) (hAt tStar)
          (fun p => aAt tStar (shiftIdx p)) w q' htStar'_cfg hS1 (by omega)
          (by rwa [hsh_S])
    exact hbad' (hn_min n' hn'_lt hn'_pos x')
  · push Not at hmin1
    have hall_ge2 : ∀ t ≤ tStar, 2 ≤ hAt t := by
      intro t ht
      have h1 := (hcfg_some t ht).2.1
      have hne := hmin1 t ht
      omega
    let n' := n - 1
    have hn'_pos : 0 < n' := by have := hall_ge2 0 (Nat.zero_le _); omega
    have hn'_lt : n' < n := by omega
    let x' : ℕ → Bool := fun p => x (p + 1)
    have hshift : ∀ t, t ≤ tStar →
        iter n' (s, n', x', 0) t =
          some (qAt t, hAt t - 1, fun p => aAt t (p + 1), rcAt t) := by
      intro t ht
      induction t with
      | zero =>
        simp only [iter_zero, hq0, hh0, ha0, hrc0]
        rfl
      | succ t ih =>
        have hprev := ih (by omega)
        have hge2 := hall_ge2 t (by omega)
        have hle_n := (hcfg_some t (by omega)).2.2.1
        obtain ⟨w, r, hM, hh', ha', hrc'⟩ := hstep_at t (by omega)
        rw [iter_succ, hprev]
        have h1 : 1 ≤ hAt t - 1 := by omega
        have h2 : hAt t - 1 ≤ n' := by omega
        have hidx : (hAt t - 1) + 1 = hAt t := by omega
        simp only [Option.bind_some, stepCfg, h1, h2, and_self, ↓reduceIte, hidx, hM]
        congr 1
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ hrc'.symm))
        · cases r <;> simp at hh' ⊢ <;> omega
        · funext p
          rw [ha']
          have heq_iff : (p = hAt t - 1) ↔ (p + 1 = hAt t) := by omega
          by_cases hp : p = hAt t - 1
          · simp [hp, hidx]
          · simp [hp, mt heq_iff.mpr hp]
    have hS_cfg := hshift tStar (le_refl tStar)
    have hS_ge2 := hall_ge2 tStar (le_refl tStar)
    have hS_idx : (hAt tStar - 1) + 1 = hAt tStar := by omega
    have hbad' : ¬ good n' x' := by
      rcases hfail_case with hMnone | ⟨_, _, _, hh1, _⟩ | ⟨w, q', hM, htop⟩ | ⟨w, q', hM, hrcb⟩
      · exact not_good_of_stuck n' x' tStar (qAt tStar) (hAt tStar - 1)
          (fun p => aAt tStar (p + 1)) (rcAt tStar) hS_cfg (by omega) (by omega)
          (by rwa [hS_idx])
      · omega
      · rw [htop] at hS_cfg
        exact not_good_of_over n' x' tStar (qAt tStar)
          (fun p => aAt tStar (p + 1)) (rcAt tStar) w q' hS_cfg hn'_pos
          (by rw [show n' + 1 = hAt tStar by omega]; exact hM)
      · rw [hrcb] at hS_cfg
        exact not_good_of_budget n' x' tStar (qAt tStar) (hAt tStar - 1)
          (fun p => aAt tStar (p + 1)) w q' hS_cfg (by omega) (by omega)
          (by rwa [hS_idx])
    exact hbad' (hn_min n' hn'_lt hn'_pos x')
