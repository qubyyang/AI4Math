import Mathlib

theorem Conjectures.EhMomentFrontier.YounglogfreeMertensBalance : (∀ v γ : ℝ, 1 ≤ v →
  let S := Finset.Icc 1 ⌊v⌋₊
  let μ := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
  let D := fun s : ℝ => s * ((∑ j ∈ Finset.Icc 1 ⌊s⌋₊, 1 / (j : ℝ)) - Real.log s) - γ * ⌊s⌋₊
  (∑ n ∈ S, μ n / n * Real.log (v / n)) =
    1 - γ / v - (∑ n ∈ S, μ n * D (v / n)) / v) := by
  intro v γ hv
  dsimp only
  let S := Finset.Icc 1 ⌊v⌋₊
  let T (n : ℕ) := Finset.Icc 1 ⌊v / (n : ℝ)⌋₊
  let m (n : ℕ) : ℝ := ArithmeticFunction.moebius n
  let d (k : ℕ) : ℝ := if k = 1 then 1 else 0
  have hvpos : 0 < v := by linarith
  have hv0 : v ≠ 0 := ne_of_gt hvpos
  have hOne : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hv)⟩
  change (∑ n ∈ S, m n / n * Real.log (v / n)) =
    1 - γ / v -
      (∑ n ∈ S, m n *
        (v / n * ((∑ j ∈ T n, 1 / (j : ℝ)) - Real.log (v / n)) -
          γ * (⌊v / (n : ℝ)⌋₊ : ℝ))) / v
  have regroup (F : ℕ → ℕ → ℝ) :
      (∑ n ∈ S, ∑ j ∈ T n, F n j) =
        ∑ k ∈ S, ∑ p ∈ k.divisorsAntidiagonal, F p.1 p.2 := by
    calc
      _ = ∑ p ∈ S.sigma T, F p.1 p.2 := (Finset.sum_sigma S T _).symm
      _ = ∑ q ∈ S.sigma Nat.divisorsAntidiagonal, F q.2.1 q.2.2 := by
        refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, (p.1, p.2)⟩) ?_ ?_ ?_ ?_
        · rintro ⟨n, j⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hn, hj⟩
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hprod : 1 ≤ n * j := by
            simpa using Nat.mul_le_mul hn1 hj1
          have hjle := (Nat.le_floor_iff (div_nonneg hvpos.le hnpos.le)).mp
            (Finset.mem_Icc.mp hj).2
          have hreal : ((n * j : ℕ) : ℝ) ≤ v := by
            simpa [Nat.cast_mul, mul_comm] using (le_div_iff₀ hnpos).mp hjle
          exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hprod, Nat.le_floor hreal⟩,
            Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hprod⟩⟩
        · rintro ⟨n, j⟩ _ ⟨a, b⟩ _ h
          have hna : n = a := congrArg (fun q : Σ _ : ℕ, ℕ × ℕ => q.2.1) h
          have hjb : j = b := congrArg (fun q : Σ _ : ℕ, ℕ × ℕ => q.2.2) h
          subst a
          subst b
          rfl
        · rintro ⟨k, n, j⟩ hq
          rcases Finset.mem_sigma.mp hq with ⟨hk, hp⟩
          rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hkprod, hk0⟩
          change n * j = k at hkprod
          subst k
          have hn1 : 1 ≤ n := by
            by_contra h
            have : n = 0 := by omega
            simp [this] at hk0
          have hj1 : 1 ≤ j := by
            by_contra h
            have : j = 0 := by omega
            simp [this] at hk0
          have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hnle : n ≤ n * j := by
            simpa using Nat.mul_le_mul_left n hj1
          have hkBound : n * j ≤ ⌊v⌋₊ := (Finset.mem_Icc.mp hk).2
          have hreal := (Nat.le_floor_iff hvpos.le).mp hkBound
          have hjle : (j : ℝ) ≤ v / n := by
            apply (le_div_iff₀ hnpos).mpr
            simpa [Nat.cast_mul, mul_comm] using hreal
          exact ⟨⟨n, j⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_Icc.mpr ⟨hn1, hnle.trans hkBound⟩,
              Finset.mem_Icc.mpr ⟨hj1, Nat.le_floor hjle⟩⟩, rfl⟩
        · intro p hp
          rfl
      _ = _ := Finset.sum_sigma S Nat.divisorsAntidiagonal _
  have hinv (k : ℕ) (hk : 0 < k) :
      (∑ p ∈ k.divisorsAntidiagonal, m p.1) = d k := by
    have h : ∀ n > 0, (∑ i ∈ n.divisors, d i) = (1 : ℝ) := by
      intro n hn
      have hmem : 1 ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨one_dvd n, ne_of_gt hn⟩
      simp [d, Finset.sum_ite_eq', hmem]
    simpa [m] using
      (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
        (f := d) (g := fun _ => (1 : ℝ))).mp h k hk
  have hsum (w : ℕ → ℝ) :
      (∑ n ∈ S, ∑ j ∈ T n, m n * w (n * j)) = w 1 := by
    rw [regroup]
    calc
      _ = ∑ k ∈ S, d k * w k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
        rw [← hinv k hkpos, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
      _ = w 1 := by
        simp [d, ite_mul, Finset.sum_ite_eq', hOne]
  have hH : (∑ n ∈ S, m n / n * (∑ j ∈ T n, 1 / (j : ℝ))) = 1 := by
    calc
      _ = ∑ n ∈ S, ∑ j ∈ T n, m n * (1 / ((n * j : ℕ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hn0 : (n : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
        have hj0 : (j : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
        rw [Nat.cast_mul]
        field_simp [hn0, hj0] <;> ring
      _ = 1 := by simpa using hsum (fun k => 1 / (k : ℝ))
  have hF : (∑ n ∈ S, m n * (⌊v / (n : ℝ)⌋₊ : ℝ)) = 1 := by
    calc
      _ = ∑ n ∈ S, ∑ j ∈ T n, m n * (fun _ : ℕ => (1 : ℝ)) (n * j) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [← Finset.mul_sum]
        simp [T]
      _ = 1 := hsum (fun _ => 1)
  let L := ∑ n ∈ S, m n / n * Real.log (v / n)
  have hD :
      (∑ n ∈ S, m n *
        (v / n * ((∑ j ∈ T n, 1 / (j : ℝ)) - Real.log (v / n)) -
          γ * (⌊v / (n : ℝ)⌋₊ : ℝ))) = v * (1 - L) - γ := by
    calc
      _ = v * ((∑ n ∈ S, m n / n * (∑ j ∈ T n, 1 / (j : ℝ))) - L) -
          γ * (∑ n ∈ S, m n * (⌊v / (n : ℝ)⌋₊ : ℝ)) := by
        calc
          _ = ∑ n ∈ S,
              (v * (m n / n * (∑ j ∈ T n, 1 / (j : ℝ))) -
                v * (m n / n * Real.log (v / n)) -
                γ * (m n * (⌊v / (n : ℝ)⌋₊ : ℝ))) := by
            apply Finset.sum_congr rfl
            intro n hn
            simp only [div_eq_mul_inv]
            ring
          _ = _ := by
            simp only [L, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
      _ = _ := by rw [hH, hF, mul_one]
  rw [hD]
  change L = 1 - γ / v - (v * (1 - L) - γ) / v
  field_simp [hv0]
  <;> ring
