import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AnfCesaroBridge

private lemma sum_Icc_one_succ {f : ℕ → ℝ} (n : ℕ) :
    (Finset.Icc 1 (n + 1)).sum f = (Finset.Icc 1 n).sum f + f (n + 1) := by
  have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert h2, add_comm]

private lemma sum_range_cast (X : ℕ) :
    ∑ m ∈ Finset.range X, (m : ℝ) = (X : ℝ) ^ 2 / 2 - (X : ℝ) / 2 := by
  induction X with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma conv_sum_eq (Λ : ℕ → ℝ) (h0 : Λ 0 = 0) (X : ℕ) :
    (Finset.Icc 1 X).sum (fun n => (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))) =
    (Finset.Icc 1 X).sum (fun a => Λ a * (Finset.Icc 1 (X - a)).sum Λ) := by
  induction X with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_one_succ, ih, sum_Icc_one_succ, Nat.sub_self, h0, mul_zero, add_zero]
    rw [sum_Icc_one_succ, Nat.sub_self]
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, mul_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ n := (Finset.mem_Icc.mp ha).2
    have hsub : n + 1 - a = (n - a) + 1 := by omega
    rw [hsub, sum_Icc_one_succ, mul_add]

private lemma abel_sum_eq (Λ : ℕ → ℝ) (X : ℕ) :
    (Finset.Icc 1 X).sum (fun a => Λ a * ((X - a : ℕ) : ℝ)) =
    ∑ m ∈ Finset.range X, (Finset.Icc 1 m).sum Λ := by
  induction X with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_one_succ, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero,
      Finset.sum_range_succ, ← ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ n := (Finset.mem_Icc.mp ha).2
    have hsub : n + 1 - a = (n - a) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

end AnfCesaroBridge

theorem Conjectures.Goldbach.AnfCesaroChebyshevToGoldbachBridge : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    ∀ Θ : ℝ, (1 : ℝ) / 2 ≤ Θ → Θ < 1 →
      ∀ C₀ : ℝ, 0 < C₀ →
        (∀ X : ℕ, 1 ≤ X → |((Finset.Icc 1 X).sum Λ) - (X : ℝ)| ≤ C₀ * (X : ℝ) ^ Θ) →
        ∃ C₁ : ℝ, 0 < C₁ ∧
          ∀ X : ℕ, 1 ≤ X →
            |((Finset.Icc 1 X).sum R) - (X : ℝ) ^ 2 / 2| ≤ C₁ * (X : ℝ) ^ (1 + Θ)) := by
  intro Λ R Θ hΘ_lo hΘ_hi C₀ hC₀ hψ
  have hΘ_pos : 0 < Θ := by linarith
  have hΛ0 : Λ 0 = 0 := by
    simp only [Λ, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.notMem_empty,
      false_and, exists_false, ite_false]
  have hΛ_nonneg : ∀ m : ℕ, 0 ≤ Λ m := by
    intro m
    simp only [Λ]
    split_ifs with h
    · rcases h with ⟨_, _, _, hprime⟩
      have h1 : (1 : ℝ) ≤ (m.minFac : ℝ) := by exact_mod_cast hprime.one_le
      exact Real.log_nonneg h1
    · exact le_rfl
  have hψ_all : ∀ M : ℕ,
      |((Finset.Icc 1 M).sum Λ) - (M : ℝ)| ≤ C₀ * (M : ℝ) ^ Θ := by
    intro M
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · simp [Real.zero_rpow hΘ_pos.ne']
    · exact hψ M hMpos
  refine ⟨C₀ + 1 / 2 + C₀ * (1 + C₀), by positivity, ?_⟩
  intro X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpow_add : (X : ℝ) ^ (1 + Θ) = (X : ℝ) * (X : ℝ) ^ Θ := by
    rw [Real.rpow_add hXpos, Real.rpow_one]
  have hconv : (Finset.Icc 1 X).sum R =
      (Finset.Icc 1 X).sum (fun a => Λ a * (Finset.Icc 1 (X - a)).sum Λ) :=
    AnfCesaroBridge.conv_sum_eq Λ hΛ0 X
  have hsplit :
      (Finset.Icc 1 X).sum R - (X : ℝ) ^ 2 / 2 =
      ((∑ m ∈ Finset.range X, ((Finset.Icc 1 m).sum Λ - (m : ℝ))) - (X : ℝ) / 2) +
      (Finset.Icc 1 X).sum (fun a =>
        Λ a * ((Finset.Icc 1 (X - a)).sum Λ - ((X - a : ℕ) : ℝ))) := by
    rw [hconv]
    have hmain :
        (Finset.Icc 1 X).sum (fun a => Λ a * (Finset.Icc 1 (X - a)).sum Λ) =
        (Finset.Icc 1 X).sum (fun a => Λ a * ((X - a : ℕ) : ℝ)) +
        (Finset.Icc 1 X).sum (fun a =>
          Λ a * ((Finset.Icc 1 (X - a)).sum Λ - ((X - a : ℕ) : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hmain, AnfCesaroBridge.abel_sum_eq Λ X, Finset.sum_sub_distrib,
      AnfCesaroBridge.sum_range_cast X]
    ring
  have hA1 :
      |∑ m ∈ Finset.range X, ((Finset.Icc 1 m).sum Λ - (m : ℝ))| ≤
      C₀ * (X : ℝ) ^ (1 + Θ) := by
    calc |∑ m ∈ Finset.range X, ((Finset.Icc 1 m).sum Λ - (m : ℝ))|
        ≤ ∑ m ∈ Finset.range X, |((Finset.Icc 1 m).sum Λ - (m : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range X, C₀ * (X : ℝ) ^ Θ := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmX : (m : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast (Finset.mem_range.mp hm).le
          exact (hψ_all m).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg m) hmX hΘ_pos.le) hC₀.le)
      _ = (X : ℝ) * (C₀ * (X : ℝ) ^ Θ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = C₀ * (X : ℝ) ^ (1 + Θ) := by rw [hXpow_add]; ring
  have hA2 : (X : ℝ) / 2 ≤ (1 / 2) * (X : ℝ) ^ (1 + Θ) := by
    have h1le : (1 : ℝ) ≤ (X : ℝ) ^ Θ := Real.one_le_rpow hX1 hΘ_pos.le
    rw [hXpow_add]
    nlinarith
  have hB :
      |(Finset.Icc 1 X).sum (fun a =>
        Λ a * ((Finset.Icc 1 (X - a)).sum Λ - ((X - a : ℕ) : ℝ)))| ≤
      C₀ * (1 + C₀) * (X : ℝ) ^ (1 + Θ) := by
    have hψX_le : (Finset.Icc 1 X).sum Λ ≤ (1 + C₀) * (X : ℝ) := by
      have h1 := (abs_le.mp (hψ X hX)).2
      have hpow_le : (X : ℝ) ^ Θ ≤ (X : ℝ) := by
        calc (X : ℝ) ^ Θ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hΘ_hi.le
          _ = (X : ℝ) := Real.rpow_one _
      nlinarith
    calc |(Finset.Icc 1 X).sum (fun a =>
          Λ a * ((Finset.Icc 1 (X - a)).sum Λ - ((X - a : ℕ) : ℝ)))|
        ≤ (Finset.Icc 1 X).sum (fun a =>
          |Λ a * ((Finset.Icc 1 (X - a)).sum Λ - ((X - a : ℕ) : ℝ))|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.Icc 1 X).sum (fun a => Λ a * (C₀ * (X : ℝ) ^ Θ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (hΛ_nonneg a)]
          refine mul_le_mul_of_nonneg_left ?_ (hΛ_nonneg a)
          have hsub_le : ((X - a : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X a
          exact (hψ_all (X - a)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hsub_le hΘ_pos.le) hC₀.le)
      _ = ((Finset.Icc 1 X).sum Λ) * (C₀ * (X : ℝ) ^ Θ) := by rw [← Finset.sum_mul]
      _ ≤ ((1 + C₀) * (X : ℝ)) * (C₀ * (X : ℝ) ^ Θ) :=
          mul_le_mul_of_nonneg_right hψX_le (by positivity)
      _ = C₀ * (1 + C₀) * (X : ℝ) ^ (1 + Θ) := by rw [hXpow_add]; ring
  rw [hsplit]
  have htri1 := abs_add_le
    ((∑ m ∈ Finset.range X, ((Finset.Icc 1 m).sum Λ - (m : ℝ))) - (X : ℝ) / 2)
    ((Finset.Icc 1 X).sum (fun a =>
      Λ a * ((Finset.Icc 1 (X - a)).sum Λ - ((X - a : ℕ) : ℝ))))
  have htri2 := abs_sub
    (∑ m ∈ Finset.range X, ((Finset.Icc 1 m).sum Λ - (m : ℝ)))
    ((X : ℝ) / 2)
  rw [abs_of_pos (by positivity : (0 : ℝ) < (X : ℝ) / 2)] at htri2
  linarith
