import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ZpMomentInversionAux

lemma inv_char_eq_char_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) : χ⁻¹ a = χ a⁻¹ := by
  rw [MulChar.inv_apply]
  congr 1
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit]
  have hmul : (u : ZMod N) * (u : ZMod N)⁻¹ = 1 := by
    simp
  have h1 : (u⁻¹ : (ZMod N)ˣ) = (u⁻¹ : (ZMod N)ˣ) * ((u : ZMod N) * (u : ZMod N)⁻¹) := by
    rw [hmul, mul_one]
  rw [← mul_assoc, u.inv_mul, one_mul] at h1
  exact h1

lemma sum_char_twist_eq {N : ℕ} [NeZero N] {m r : ℕ}
    (hm : m.Coprime N) :
    ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ r =
      if (m : ZMod N) = -(r : ZMod N) then (N.totient : ℂ) else 0 := by
  have hunit : IsUnit (m : ZMod N) := (ZMod.isUnit_iff_coprime m N).mpr hm
  have hrewrite : ∀ χ : DirichletCharacter ℂ N,
      χ (-1) * star (χ m) * χ r = χ (m : ZMod N)⁻¹ * χ (-(r : ZMod N)) := by
    intro χ
    calc
      χ (-1) * star (χ m) * χ r
        = χ (-1) * χ (m : ZMod N)⁻¹ * χ r := by
          rw [MulChar.star_apply', inv_char_eq_char_inv χ hunit]
      _ = χ (m : ZMod N)⁻¹ * (χ (-1) * χ r) := by ring
      _ = χ (m : ZMod N)⁻¹ * χ (-(r : ZMod N)) := by rw [← map_mul, neg_one_mul]
  simp_rw [hrewrite]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (-(r : ZMod N))

lemma zmod_eq_neg_iff {N m r : ℕ} [NeZero N]
    (hm0 : 0 < m) (hmN : m < N) (hr0 : 0 < r) (hrN : r < N) :
    (m : ZMod N) = -(r : ZMod N) ↔ r = N - m := by
  constructor
  · intro h
    have hadd : ((m + r : ℕ) : ZMod N) = 0 := by
      push_cast
      rw [h, neg_add_cancel]
    have hdvd : N ∣ m + r := (ZMod.natCast_eq_zero_iff (m + r) N).mp hadd
    obtain ⟨q, hq⟩ := hdvd
    rcases q with _ | _ | q
    · simp at hq; omega
    · simp at hq; omega
    · nlinarith
  · intro hr
    subst hr
    have hadd : ((m + (N - m) : ℕ) : ZMod N) = 0 := by
      rw [Nat.add_sub_of_le (le_of_lt hmN), ZMod.natCast_self]
    push_cast at hadd
    exact eq_neg_of_add_eq_zero_left hadd

lemma sub_mem_I {N m : ℕ}
    (hI : m ∈ (Finset.range N).filter (fun m => N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N)) :
    N - m ∈ (Finset.range N).filter (fun m => N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N) := by
  simp only [Finset.mem_filter, Finset.mem_range] at hI ⊢
  obtain ⟨hmN, h1, h2, hcop⟩ := hI
  refine ⟨by omega, by omega, by omega, ?_⟩
  refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
  have hdm : p ∣ m := (Nat.dvd_add_right hd1).mp (by rwa [Nat.sub_add_cancel (le_of_lt hmN)])
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdm hd2)

end ZpMomentInversionAux

theorem Conjectures.Goldbach.ZpMomentInversion : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
    let D := fun m : ℕ => if m.Prime then (1:ℝ) else 0
    let J := fun (k m : ℕ) => if ok m then (x m)^k else (0:ℝ)
    let W := fun (g : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (g m : ℂ) * star (χ m)
    let C := fun k : ℕ => (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ)
    let A := I.filter (fun m => ok m ∧ (N-m).Prime)
    let B := A.filter (fun m => m.Prime)
    let Q := A.filter (fun m => ¬ m.Prime)
    ∀ k : ℕ, C k = ∑ m ∈ A, (x m)^k) := by
  classical
  intro N _ hN8 _hNeven I ok x D J W C A _B _Q k
  dsimp only [C, W]
  have hsum :
      ∑ χ : DirichletCharacter ℂ N,
        χ (-1) * (∑ m ∈ I, (J k m : ℂ) * star (χ m)) *
          star (∑ r ∈ I, (D r : ℂ) * star (χ r)) =
      ∑ m ∈ I, ∑ r ∈ I,
        ((J k m * D r : ℝ) : ℂ) *
          ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ r := by
    calc
      ∑ χ : DirichletCharacter ℂ N,
          χ (-1) * (∑ m ∈ I, (J k m : ℂ) * star (χ m)) *
            star (∑ r ∈ I, (D r : ℂ) * star (χ r))
        = ∑ χ : DirichletCharacter ℂ N,
            χ (-1) * (∑ m ∈ I, (J k m : ℂ) * star (χ m)) *
              (∑ r ∈ I, (D r : ℂ) * χ r) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          congr 1
          rw [star_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp
      _ = ∑ χ : DirichletCharacter ℂ N, ∑ m ∈ I, ∑ r ∈ I,
            ((J k m * D r : ℝ) : ℂ) * (χ (-1) * star (χ m) * χ r) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          calc
            χ (-1) * (∑ m ∈ I, (J k m : ℂ) * star (χ m)) * (∑ r ∈ I, (D r : ℂ) * χ r)
              = (∑ m ∈ I, χ (-1) * ((J k m : ℂ) * star (χ m))) * (∑ r ∈ I, (D r : ℂ) * χ r) := by
                congr 1
                exact Finset.mul_sum ..
            _ = ∑ m ∈ I, (χ (-1) * ((J k m : ℂ) * star (χ m))) * (∑ r ∈ I, (D r : ℂ) * χ r) :=
                Finset.sum_mul ..
            _ = ∑ m ∈ I, ∑ r ∈ I,
                  ((J k m * D r : ℝ) : ℂ) * (χ (-1) * star (χ m) * χ r) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                push_cast
                ring
      _ = ∑ m ∈ I, ∑ χ : DirichletCharacter ℂ N, ∑ r ∈ I,
            ((J k m * D r : ℝ) : ℂ) * (χ (-1) * star (χ m) * χ r) :=
          Finset.sum_comm
      _ = ∑ m ∈ I, ∑ r ∈ I, ∑ χ : DirichletCharacter ℂ N,
            ((J k m * D r : ℝ) : ℂ) * (χ (-1) * star (χ m) * χ r) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m ∈ I, ∑ r ∈ I,
            ((J k m * D r : ℝ) : ℂ) *
              ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ r := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum]
  rw [hsum]
  have hinner :
      ∑ m ∈ I, ∑ r ∈ I,
        ((J k m * D r : ℝ) : ℂ) *
          ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ r =
      (N.totient : ℂ) * ∑ m ∈ I, ((J k m * D (N - m) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_data := hm
    simp only [I, Finset.mem_filter, Finset.mem_range] at hm_data
    obtain ⟨hmN, hm1, _hm2, hmcop⟩ := hm_data
    have hm0 : 0 < m := by omega
    have hmem : N - m ∈ I := ZpMomentInversionAux.sub_mem_I hm
    have hterm :
        ∑ r ∈ I, ((J k m * D r : ℝ) : ℂ) *
          ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ r =
        ∑ r ∈ I, if r = N - m then ((J k m * D r : ℝ) : ℂ) * (N.totient : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_data := hr
      simp only [I, Finset.mem_filter, Finset.mem_range] at hr_data
      obtain ⟨hrN, hr1, _hr2, _hrcop⟩ := hr_data
      have hr0 : 0 < r := by omega
      rw [ZpMomentInversionAux.sum_char_twist_eq hmcop]
      simp only [ZpMomentInversionAux.zmod_eq_neg_iff hm0 hmN hr0 hrN]
      split_ifs <;> simp
    rw [hterm, Finset.sum_ite_eq' I (N - m)]
    simp [hmem, mul_comm]
  rw [hinner]
  have htot_pos : (0 : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < N)
  have hre :
      ((N.totient : ℂ) * ∑ m ∈ I, ((J k m * D (N - m) : ℝ) : ℂ)).re =
      (N.totient : ℝ) * ∑ m ∈ I, J k m * D (N - m) := by
    have hcast :
        (N.totient : ℂ) * ∑ m ∈ I, ((J k m * D (N - m) : ℝ) : ℂ) =
        (((N.totient : ℝ) * ∑ m ∈ I, J k m * D (N - m) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [hre, mul_div_cancel_left₀ _ (ne_of_gt htot_pos)]
  change ∑ m ∈ I, J k m * D (N - m) =
    ∑ m ∈ I.filter (fun m => ok m ∧ (N - m).Prime), (x m) ^ k
  rw [Finset.sum_filter (s := I)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [J, D]
  by_cases hok : ok m <;> by_cases hp : (N - m).Prime <;> simp [hok, hp]
