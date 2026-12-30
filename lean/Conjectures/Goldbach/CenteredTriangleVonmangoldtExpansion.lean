import Mathlib

theorem Conjectures.Goldbach.CenteredTriangleVonmangoldtExpansion : (by
  classical
  exact ∀ N : ℕ, 2 ≤ N →
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
      (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)) =
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
      ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b) -
    2 * (∑ a ∈ Finset.Icc 1 (N - 1), ((N - a : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt a) +
    (N : ℝ) * ((N : ℝ) - 1) / 2) := by
  classical
  intro N hN
  let f : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a
  change
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
      (f a - 1) * (f b - 1)) =
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), f a * f b) -
    2 * (∑ a ∈ Finset.Icc 1 (N - 1), ((N - a : ℕ) : ℝ) * f a) +
    (N : ℝ) * ((N : ℝ) - 1) / 2
  have hcard (n : ℕ) : (Finset.Icc 1 n).card = n := by
    rw [Nat.card_Icc]
    omega
  have hfilter (a : ℕ) (ha : a ∈ Finset.Icc 1 N) :
      (Finset.Icc 1 N).filter (fun b => a + b ≤ N) =
        Finset.Icc 1 (N - a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    omega
  have hrect (g : ℕ → ℕ → ℝ) :
      (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), g a b) =
      (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        if a + b ≤ N then g a b else 0) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_filter, hfilter a ha]
  have hsym :
      (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), f b) =
      (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), f a) := by
    rw [hrect (fun _ b => f b), hrect (fun a _ => f a)]
    rw [Finset.sum_comm]
    simp only [Nat.add_comm]
  have hrows :
      (∑ a ∈ Finset.Icc 1 N, ∑ _b ∈ Finset.Icc 1 (N - a), f a) =
      ∑ a ∈ Finset.Icc 1 (N - 1), ((N - a : ℕ) : ℝ) * f a := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    symm
    apply Finset.sum_subset
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    · intro a ha hn
      simp only [Finset.mem_Icc] at ha hn
      have he : N - a = 0 := by omega
      simp [he]
  have hcount (n : ℕ) :
      (∑ a ∈ Finset.Icc 1 n, ((n - a : ℕ) : ℝ)) =
        (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext a
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hn : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      have hr :
          (∑ a ∈ Finset.Icc 1 n, ((n + 1 - a : ℕ) : ℝ)) =
            ∑ a ∈ Finset.Icc 1 n, (((n - a : ℕ) : ℝ) + 1) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := (Finset.mem_Icc.mp ha).2
        have he : n + 1 - a = (n - a) + 1 := by omega
        rw [he, Nat.cast_add, Nat.cast_one]
      change (∑ a ∈ Finset.Icc 1 (n + 1), ((n + 1 - a : ℕ) : ℝ)) = _
      rw [hs, Finset.sum_insert hn, hr, Finset.sum_add_distrib, ih]
      simp only [Nat.sub_self, Nat.cast_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul, hcard, mul_one, Nat.cast_succ]
      ring
  have hex (a b : ℕ) :
      (f a - 1) * (f b - 1) = f a * f b - f a - f b + 1 := by
    ring
  simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsym, hrows]
  simp only [Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  rw [hcount N]
  ring
