import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthSingularSeriesUpperBoundViaPrimorialLoglog : (letI := Classical.propDecidable;
∀ (N : ℕ), 2 ≤ N → 2 ∣ N →
  (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 3 ≤ p), (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
    ((1 : ℝ) / 4) * (((N : ℝ) / (Nat.totient N : ℝ)) ^ 2)) := by
  intro N hN2 h2dvd
  have hNpos : 0 < N := by omega
  have hphi_pos : (0 : ℝ) < (Nat.totient N : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hNpos)
  have hnat_id :
      Nat.totient N * ∏ p ∈ N.primeFactors, p = N * ∏ p ∈ N.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    calc (N / ∏ p ∈ N.primeFactors, p) * (∏ p ∈ N.primeFactors, (p - 1)) *
            (∏ p ∈ N.primeFactors, p)
        = (N / ∏ p ∈ N.primeFactors, p) * (∏ p ∈ N.primeFactors, p) *
            (∏ p ∈ N.primeFactors, (p - 1)) := by ring
      _ = N * ∏ p ∈ N.primeFactors, (p - 1) := by
            rw [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd N)]
  have hreal_id :
      (Nat.totient N : ℝ) * ∏ p ∈ N.primeFactors, (p : ℝ) =
      (N : ℝ) * ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) := by
    have hcast :
        ((Nat.totient N * ∏ p ∈ N.primeFactors, p : ℕ) : ℝ) =
        ((N * ∏ p ∈ N.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat_id
    simp only [Nat.cast_mul, Nat.cast_prod] at hcast
    rw [hcast]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hprod_sub_pos : (0 : ℝ) < ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hratio :
      (N : ℝ) / (Nat.totient N : ℝ) =
      ∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' hprod_sub_pos.ne']
    linarith
  have h2mem : 2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hNpos.ne'⟩
  have hsplit :
      (N : ℝ) / (Nat.totient N : ℝ) =
      2 * ∏ p ∈ N.primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [hratio, ← Finset.mul_prod_erase N.primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1)) h2mem]
    norm_num
  have herase :
      @Finset.filter ℕ (fun p : ℕ => 3 ≤ p) (fun _ => Classical.propDecidable _) N.primeFactors =
      N.primeFactors.erase 2 := by
    ext p
    rw [@Finset.mem_filter ℕ (fun p : ℕ => 3 ≤ p) (fun _ => Classical.propDecidable _)
      N.primeFactors p, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hp3⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hp2, hp⟩
      have h2le : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      exact ⟨hp, by omega⟩
  rw [herase, hsplit]
  have hrhs :
      ((1 : ℝ) / 4) * ((2 * ∏ p ∈ N.primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 1))) ^ 2) =
      ∏ p ∈ N.primeFactors.erase 2, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) := by
    rw [mul_pow, ← Finset.prod_pow]
    ring
  rw [hrhs]
  have hterm : ∀ p ∈ N.primeFactors.erase 2,
      0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) ∧
      ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
    intro p hp
    have hp_mem := Finset.mem_erase.mp hp
    have h2le : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp_mem.2).two_le
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hsub1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsub2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_pow, div_le_div_iff₀ hsub2 (by positivity)]
    nlinarith
  generalize hS : N.primeFactors.erase 2 = S at hterm ⊢
  clear hS hsplit hrhs herase hratio hprod_sub_pos hreal_id hnat_id hphi_pos h2mem h2dvd hNpos hN2
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha' := hterm a (Finset.mem_insert_self a s)
      have ih' := ih (fun p hp => hterm p (Finset.mem_insert_of_mem hp))
      have hs0 : 0 ≤ ∏ p ∈ s, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        Finset.prod_nonneg fun p hp => (hterm p (Finset.mem_insert_of_mem hp)).1
      exact mul_le_mul ha'.2 ih' hs0 (le_trans ha'.1 ha'.2)
