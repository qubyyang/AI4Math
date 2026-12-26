import Mathlib

private def arcExp (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => arcExp a i + a i

private def arcWeight (a : ℕ → ℕ) (i : ℕ) : ℕ := 2 ^ arcExp a i

private theorem arcWeight_succ (a : ℕ → ℕ) (i : ℕ) :
    arcWeight a (i + 1) = arcWeight a i * 2 ^ a i := by
  change 2 ^ (arcExp a i + a i) = _
  exact pow_add _ _ _

private def arcNum (a : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => s
  | i + 1 => 3 * arcNum a s i + arcWeight a i

private def arcOrbit (a : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => s
  | i + 1 => (3 * arcOrbit a s i + 1) / 2 ^ a i

private theorem arcNum_eq_of_steps (a x : ℕ → ℕ) (n : ℕ)
    (hs : ∀ i < n, 2 ^ a i * x (i + 1) = 3 * x i + 1) :
    arcNum a (x 0) n = arcWeight a n * x n := by
  induction n with
  | zero => simp [arcNum, arcWeight, arcExp]
  | succ n ih =>
      have h := hs n (by omega)
      have hprefix := ih (fun i hi => hs i (by omega))
      change 3 * arcNum a (x 0) n + arcWeight a n =
        arcWeight a (n + 1) * x (n + 1)
      rw [hprefix, arcWeight_succ, mul_assoc, h]
      ring

private theorem arcOrbit_of_endpoint (a : ℕ → ℕ) (s : ℕ)
    (ha : ∀ i, 0 < a i) : ∀ n e : ℕ,
    arcNum a s n = arcWeight a n * e → e % 2 = 1 →
    arcOrbit a s n = e ∧
      (∀ i ≤ n, arcOrbit a s i % 2 = 1) ∧
      (∀ i < n, 2 ^ a i * arcOrbit a s (i + 1) = 3 * arcOrbit a s i + 1) := by
  intro n
  induction n with
  | zero =>
      intro e he ho
      have h : s = e := by simpa [arcNum, arcWeight, arcExp] using he
      refine ⟨h, ?_, ?_⟩
      · intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa [arcOrbit, h] using ho
      · intro i hi
        omega
  | succ n ih =>
      intro e he ho
      change 3 * arcNum a s n + arcWeight a n = arcWeight a (n + 1) * e at he
      rw [arcWeight_succ, mul_assoc] at he
      have hsum : arcWeight a n ∣ 3 * arcNum a s n + arcWeight a n :=
        ⟨2 ^ a n * e, he⟩
      have hcop : (arcWeight a n).Coprime 3 :=
        (show Nat.Coprime 2 3 by decide).pow_left _
      have hdiv : arcWeight a n ∣ arcNum a s n :=
        hcop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left (dvd_refl _)).mpr hsum)
      obtain ⟨t, ht⟩ := hdiv
      have hp : 0 < arcWeight a n := by
        unfold arcWeight
        positivity
      have hstep : 2 ^ a n * e = 3 * t + 1 := by
        apply Nat.mul_left_cancel hp
        calc
          arcWeight a n * (2 ^ a n * e) = 3 * arcNum a s n + arcWeight a n := he.symm
          _ = arcWeight a n * (3 * t + 1) := by rw [ht]; ring
      have htwo : 2 ∣ 2 ^ a n :=
        Nat.pow_dvd_pow 2 (show 1 ≤ a n from ha n)
      have hmod : (3 * t + 1) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (by rw [← hstep]; exact htwo.trans (dvd_mul_right _ _))
      have htodd : t % 2 = 1 := by omega
      obtain ⟨hprev, hodds, hsteps⟩ := ih t ht htodd
      have hnext : arcOrbit a s (n + 1) = e := by
        change (3 * arcOrbit a s n + 1) / 2 ^ a n = e
        rw [hprev, ← hstep, Nat.mul_div_cancel_left _ (by positivity)]
      refine ⟨hnext, ?_, ?_⟩
      · intro i hi
        by_cases hn : i ≤ n
        · exact hodds i hn
        · have hi' : i = n + 1 := by omega
          rw [hi', hnext]
          exact ho
      · intro i hi
        by_cases hn : i < n
        · exact hsteps i hn
        · have hi' : i = n := by omega
          rw [hi', hnext, hprev]
          exact hstep

private theorem arcBlockFormula (u v s : ℕ) :
    let a : ℕ → ℕ := fun i => if i < u then 1 else 2
    arcWeight a (u + v) = 2 ^ (u + 2 * v) ∧
    arcNum a s (u + v) =
      3 ^ (u + v) * s + (3 ^ v * (3 ^ u - 2 ^ u) + 2 ^ u * (4 ^ v - 3 ^ v)) := by
  let a : ℕ → ℕ := fun i => if i < u then 1 else 2
  let p := arcWeight a
  let b := arcNum a s
  change p (u + v) = _ ∧ b (u + v) = _
  have bp (i : ℕ) : b (i + 1) = 3 * b i + p i := rfl
  have pp (i : ℕ) : p (i + 1) = p i * 2 ^ a i := arcWeight_succ a i
  have hfirst : ∀ i ≤ u, p i = 2 ^ i ∧ b i + p i = 3 ^ i * (s + 1) := by
    intro i
    induction i with
    | zero => intro _; simp [b, p, arcNum, arcWeight, arcExp]
    | succ i ih =>
        intro hi
        obtain ⟨hp, hb⟩ := ih (by omega)
        have ha : a i = 1 := by
          simp [a, show i < u by omega]
        have hp' : p (i + 1) = p i * 2 := by rw [pp, ha, pow_one]
        constructor
        · rw [hp', hp, pow_succ]
        · calc
            b (i + 1) + p (i + 1) = 3 * (b i + p i) := by rw [bp, hp']; ring
            _ = 3 ^ (i + 1) * (s + 1) := by rw [hb, pow_succ]; ring
  obtain ⟨hpu, hbu⟩ := hfirst u le_rfl
  have hsecond : ∀ i, p (u + i) = 2 ^ u * 4 ^ i ∧
      b (u + i) + 3 ^ i * p u = 3 ^ i * b u + p (u + i) := by
    intro i
    induction i with
    | zero => simp [hpu]
    | succ i ih =>
        have ha : a (u + i) = 2 := by
          simp [a, show ¬ (u + i < u) by omega]
        have hp' : p (u + i + 1) = p (u + i) * 4 := by
          rw [pp, ha, show (2 : ℕ) ^ 2 = 4 by decide]
        change p (u + i + 1) = 2 ^ u * 4 ^ (i + 1) ∧
          b (u + i + 1) + 3 ^ (i + 1) * p u = 3 ^ (i + 1) * b u + p (u + i + 1)
        constructor
        · rw [hp', ih.1, pow_succ, mul_assoc]
        · calc
            b (u + i + 1) + 3 ^ (i + 1) * p u =
                3 * (b (u + i) + 3 ^ i * p u) + p (u + i) := by rw [bp, pow_succ]; ring
            _ = 3 ^ (i + 1) * b u + p (u + i + 1) := by
              rw [ih.2, hp', pow_succ]
              ring
  obtain ⟨hpv, hbv⟩ := hsecond v
  have h23 : 2 ^ u ≤ 3 ^ u := Nat.pow_le_pow_left (by decide) u
  have h34 : 3 ^ v ≤ 4 ^ v := Nat.pow_le_pow_left (by decide) v
  constructor
  · rw [hpv, pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  · apply Nat.add_right_cancel (m := 3 ^ v * 2 ^ u)
    calc
      b (u + v) + 3 ^ v * 2 ^ u = 3 ^ v * b u + 2 ^ u * 4 ^ v := by
        simpa only [hpu, hpv] using hbv
      _ = 3 ^ v * (b u + p u) + 2 ^ u * (4 ^ v - 3 ^ v) := by
        rw [hpu]
        conv_lhs => rw [← Nat.sub_add_cancel h34]
        ring
      _ = 3 ^ (u + v) * s +
          (3 ^ v * (3 ^ u - 2 ^ u) + 2 ^ u * (4 ^ v - 3 ^ v)) + 3 ^ v * 2 ^ u := by
        rw [hbu, pow_add]
        have hsplit : 3 ^ u * (s + 1) = 3 ^ u * s + ((3 ^ u - 2 ^ u) + 2 ^ u) := by
          rw [Nat.sub_add_cancel h23]
          ring
        rw [hsplit]
        ring

theorem Conjectures.Collatz.ArcRepeatedRun : (by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ d u v q : ℕ, 0 < d → 0 < u → 0 < v → q % 4 = 3 →
      let R := u + v;
      let L := u + 2 * v;
      let D := 3 ^ v * (3 ^ u - 2 ^ u) + 2 ^ u * (4 ^ v - 3 ^ v);
      let w : ℕ → ℕ := fun i => if i % R < u then 1 else 2;
      let N := 2 ^ (d * L + 2);
      ((∃ x : ℕ → ℕ, seg (d * R) x w ∧ x 0 = q ∧
        ∀ j ≤ d, x (j * R) % 4 = 3) ↔
       ((3 ^ R * q + D) % N = (2 ^ L * q) % N)))) := by
  intro _seg d u v q hd hu hv hq
  let R := u + v
  let L := u + 2 * v
  let D := 3 ^ v * (3 ^ u - 2 ^ u) + 2 ^ u * (4 ^ v - 3 ^ v)
  let w : ℕ → ℕ := fun i => if i % R < u then 1 else 2
  let a : ℕ → ℕ := fun i => if i < u then 1 else 2
  let P := 2 ^ L
  let C := 3 ^ R
  let M (k : ℕ) := 2 ^ (k * L + 2)
  let H (k s : ℕ) := Nat.ModEq (M k) (C * s + D) (P * s)
  change (∃ x : ℕ → ℕ, ((∀ i ≤ d * R, x i % 2 = 1) ∧
    (∀ i < d * R, 0 < w i ∧ 2 ^ w i * x (i + 1) = 3 * x i + 1)) ∧
    x 0 = q ∧ ∀ j ≤ d, x (j * R) % 4 = 3) ↔ H d q
  have hR : 0 < R := by dsimp [R]; omega
  have hP : 0 < P := by dsimp [P]; positivity
  have hM (k : ℕ) : M (k + 1) = P * M k := by
    change 2 ^ ((k + 1) * L + 2) = 2 ^ L * 2 ^ (k * L + 2)
    rw [show (k + 1) * L + 2 = L + (k * L + 2) by rw [Nat.add_mul, one_mul]; omega,
      pow_add]
  have hMzero : M 0 = 4 := by norm_num [M]
  have hfour (k : ℕ) : 4 ∣ M k := by
    change 2 ^ 2 ∣ 2 ^ (k * L + 2)
    exact Nat.pow_dvd_pow 2 (by omega)
  have hcop (k : ℕ) : Nat.Coprime (M k) C :=
    ((show Nat.Coprime 2 3 by decide).pow_left (k * L + 2)).pow_right R
  have ha (i : ℕ) : 0 < a i := by
    unfold a
    split <;> decide
  have hres (j r : ℕ) (hr : r < R) : (j * R + r) % R = r := by
    rw [mul_comm j R, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hw (j i : ℕ) (hi : i < R) : w (j * R + i) = a i := by
    change (if (j * R + i) % R < u then 1 else 2) = _
    rw [hres j i hi]
  have hblock (s : ℕ) : arcWeight a R = P ∧ arcNum a s R = C * s + D :=
    arcBlockFormula u v s
  constructor
  · rintro ⟨x, ⟨_, hs⟩, hx, hvx⟩
    let s (j : ℕ) := x (j * R)
    have hstep (j : ℕ) (hj : j < d) : P * s (j + 1) = C * s j + D := by
      let y (i : ℕ) := x (j * R + i)
      have hy (i : ℕ) (hi : i < R) :
          2 ^ a i * y (i + 1) = 3 * y i + 1 := by
        have hbound : j * R + i < d * R := by
          have hm := Nat.mul_le_mul_right R (show j + 1 ≤ d by omega)
          rw [Nat.add_mul, one_mul] at hm
          omega
        have h := (hs (j * R + i) hbound).2
        rw [hw j i hi] at h
        simpa only [y, Nat.add_assoc] using h
      have h := arcNum_eq_of_steps a y R hy
      have hstart : y 0 = s j := by simp [y, s]
      have hend : y R = s (j + 1) := by simp [y, s, Nat.add_mul]
      rw [hstart, hend, (hblock (s j)).1, (hblock (s j)).2] at h
      exact h.symm
    have hall : ∀ k j, j + (k + 1) ≤ d → H (k + 1) (s j) := by
      intro k
      induction k with
      | zero =>
          intro j hj
          have h : Nat.ModEq (M 0) (s (j + 1)) (s j) := by
            rw [hMzero]
            exact (hvx (j + 1) (by omega)).trans (hvx j (by omega)).symm
          change Nat.ModEq (M (0 + 1)) (C * s j + D) (P * s j)
          rw [hM, ← hstep j (by omega)]
          exact h.mul_left' P
      | succ k ih =>
          intro j hj
          have ht := ih (j + 1) (by omega)
          change Nat.ModEq (M (k + 1)) (C * s (j + 1) + D) (P * s (j + 1)) at ht
          rw [hstep j (by omega)] at ht
          have he := Nat.ModEq.cancel_left_of_coprime (hcop (k + 1))
            (Nat.ModEq.add_right_cancel' D ht)
          change Nat.ModEq (M ((k + 1) + 1)) (C * s j + D) (P * s j)
          rw [hM, ← hstep j (by omega)]
          exact he.mul_left' P
    have h := hall (d - 1) 0 (by omega)
    rw [show d - 1 + 1 = d by omega] at h
    have hstart : s 0 = q := by simpa [s] using hx
    rwa [hstart] at h
  · intro hqmod
    let s : ℕ → ℕ := Nat.rec q (fun _ t => (C * t + D) / P)
    have hs0 : s 0 = q := rfl
    have advance (j k : ℕ) (h : H (k + 1) (s j)) :
        P * s (j + 1) = C * s j + D ∧
        Nat.ModEq (M k) (s (j + 1)) (s j) ∧ H k (s (j + 1)) := by
      change Nat.ModEq (M (k + 1)) (C * s j + D) (P * s j) at h
      rw [hM] at h
      have hdvd : P ∣ C * s j + D :=
        (h.dvd_iff (dvd_mul_right P (M k))).mpr (dvd_mul_right P (s j))
      have he : P * s (j + 1) = C * s j + D := by
        change P * ((C * s j + D) / P) = _
        exact Nat.mul_div_cancel_left' hdvd
      rw [← he] at h
      have hm := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hP) h
      refine ⟨he, hm, ?_⟩
      change Nat.ModEq (M k) (C * s (j + 1) + D) (P * s (j + 1))
      rw [he]
      exact (hm.mul_left C).add_right D
    have hall : ∀ j ≤ d, H (d - j) (s j) ∧ s j % 4 = 3 := by
      intro j
      induction j with
      | zero =>
          intro _
          rw [Nat.sub_zero, hs0]
          exact ⟨hqmod, hq⟩
      | succ j ih =>
          intro hj
          have hp := ih (by omega)
          have hm := hp.1
          rw [show d - j = (d - (j + 1)) + 1 by omega] at hm
          have hn := advance j (d - (j + 1)) hm
          have hresidue : s (j + 1) % 4 = s j % 4 := hn.2.1.of_dvd (hfour _)
          exact ⟨hn.2.2, hresidue.trans hp.2⟩
    have horbit (j : ℕ) (hj : j < d) :
        arcOrbit a (s j) R = s (j + 1) ∧
        (∀ i ≤ R, arcOrbit a (s j) i % 2 = 1) ∧
        (∀ i < R, 2 ^ a i * arcOrbit a (s j) (i + 1) = 3 * arcOrbit a (s j) i + 1) := by
      have hm := (hall j hj.le).1
      rw [show d - j = (d - (j + 1)) + 1 by omega] at hm
      have he := (advance j (d - (j + 1)) hm).1
      have hodd : s (j + 1) % 2 = 1 := by
        have h := (hall (j + 1) (by omega)).2
        omega
      apply arcOrbit_of_endpoint a (s j) ha R (s (j + 1)) _ hodd
      rw [(hblock (s j)).1, (hblock (s j)).2, he]
    let x (i : ℕ) := arcOrbit a (s (i / R)) (i % R)
    have hx (j r : ℕ) (hr : r < R) : x (j * R + r) = arcOrbit a (s j) r := by
      change arcOrbit a (s ((j * R + r) / R)) ((j * R + r) % R) = _
      rw [hres j r hr, mul_comm j R, Nat.mul_add_div hR, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hx0 (j : ℕ) : x (j * R) = s j := by
      simpa only [Nat.add_zero, arcOrbit] using hx j 0 hR
    have hindex (i : ℕ) : i / R * R + i % R = i := by
      rw [Nat.add_comm, Nat.mod_add_div']
    refine ⟨x, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      by_cases hj : i / R < d
      · exact (horbit (i / R) hj).2.1 (i % R) (Nat.mod_lt _ hR).le
      · have hj' : i / R = d := by
          have hb : i < (d + 1) * R := by rw [Nat.add_mul, one_mul]; omega
          have hh := (Nat.div_lt_iff_lt_mul hR).mpr hb
          omega
        have he := hindex i
        rw [hj'] at he
        have hi' : i = d * R := by omega
        rw [hi', hx0]
        have h := (hall d le_rfl).2
        omega
    · intro i hi
      let j := i / R
      let r := i % R
      have hj : j < d := (Nat.div_lt_iff_lt_mul hR).mpr hi
      have hr : r < R := Nat.mod_lt _ hR
      have hi' : j * R + r = i := hindex i
      have hw' : w i = a r := (congrArg w hi'.symm).trans (hw j r hr)
      have hn : x (i + 1) = arcOrbit a (s j) (r + 1) := by
        have hle : r + 1 ≤ R := by omega
        by_cases hlt : r + 1 < R
        · calc
            x (i + 1) = x (j * R + (r + 1)) := congrArg x (by omega)
            _ = arcOrbit a (s j) (r + 1) := hx j (r + 1) hlt
        · have he : r + 1 = R := by omega
          have hb : (j + 1) * R = i + 1 := by rw [Nat.add_mul, one_mul]; omega
          rw [← hb, hx0, he, (horbit j hj).1]
      constructor
      · rw [hw']
        exact ha r
      · rw [hw', hn]
        exact (horbit j hj).2.2 r hr
    · simpa only [Nat.zero_mul] using (hx0 0).trans hs0
    · intro j hj
      rw [hx0]
      exact (hall j hj).2
