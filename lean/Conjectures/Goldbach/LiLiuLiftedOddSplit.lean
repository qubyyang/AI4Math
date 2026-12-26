import Conjectures.Goldbach.LiLiuOddCharacterProjection

namespace LiLiuLiftedAux

open Finset

variable {N : ℕ} [NeZero (2 * N)]

private theorem shift {n : ℕ} (hn : Odd n) :
    ((N + 1 : ℕ) : ZMod (2 * N)) * (n : ZMod (2 * N)) =
      ((N + n : ℕ) : ZMod (2 * N)) := by
  obtain ⟨k, rfl⟩ := hn
  have hz : (2 : ZMod (2 * N)) * N = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2 * N)
  push_cast
  calc
    _ = (2 * (N : ZMod (2 * N))) * k + (N + (2 * (k : ZMod (2 * N)) + 1)) := by ring
    _ = _ := by rw [hz, zero_mul, zero_add]

private theorem signs (a b z : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ((2 * ((if a = -1 ∧ b = -1 then ‖z‖ ^ 2 else 0) -
      (if a = -1 ∧ b = 1 then ‖z‖ ^ 2 else 0)) : ℝ) : ℂ) =
      (a - 1) * b * (z * (starRingEnd ℂ) z) := by
  rw [Complex.mul_conj']
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    norm_num <;> ring

private theorem inner (hN : 8 ≤ N) (he : Even N) (w : ℕ → ℝ)
    {n : ℕ} (hn : n ∈ Icc 1 N) :
    ∑ m ∈ Icc 1 N, (w n : ℂ) * (w m : ℂ) *
      ((if IsUnit (m : ZMod (2 * N)) ∧ (m : ZMod (2 * N)) =
          (-1) * (((N + 1 : ℕ) : ZMod (2 * N)) * n) then ((2 * N).totient : ℂ) else 0) -
       (if IsUnit (m : ZMod (2 * N)) ∧ (m : ZMod (2 * N)) =
          ((N + 1 : ℕ) : ZMod (2 * N)) * n then ((2 * N).totient : ℂ) else 0)) =
      ((2 * N).totient : ℂ) *
        ((if n.Coprime N then w n * w (N - n) else 0 : ℝ) : ℂ) := by
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  by_cases hc : n.Coprime N
  · have hlt : n < N := by
      by_contra h
      have hn' : n = N := by omega
      have hg := Nat.coprime_iff_gcd_eq_one.mp hc
      rw [hn', Nat.gcd_self] at hg
      omega
    have ho : Odd n := Nat.coprime_two_right.mp (hc.of_dvd_right he.two_dvd)
    have hneg : (-1 : ZMod (2 * N)) * ((N + n : ℕ) : ZMod (2 * N)) =
        ((N - n : ℕ) : ZMod (2 * N)) := by
      have hz : (2 : ZMod (2 * N)) * N = 0 := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2 * N)
      rw [Nat.cast_add, Nat.cast_sub hnN]
      calc
        _ = (N : ZMod (2 * N)) - n - 2 * N := by ring
        _ = _ := by rw [hz, sub_zero]
    have hu : IsUnit ((N - n : ℕ) : ZMod (2 * N)) := by
      have hd := (Nat.coprime_self_sub_left hnN).mpr hc
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
      exact ⟨hd.of_dvd_right he.two_dvd, hd⟩
    have hcast : ∀ a b : ℕ, a < 2 * N → b < 2 * N →
        (a : ZMod (2 * N)) = (b : ZMod (2 * N)) → a = b := by
      intro a b ha hb hab
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    have hne : ∀ m ∈ Icc 1 N, (m : ZMod (2 * N)) ≠ ((N + n : ℕ) : ZMod (2 * N)) := by
      intro m hm heq
      have hmN := (mem_Icc.mp hm).2
      have := hcast m (N + n) (by omega) (by omega) heq
      omega
    have hmem : N - n ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [shift ho, hneg, if_pos hc]
    rw [Finset.sum_eq_single_of_mem (N - n) hmem]
    · rw [if_pos ⟨hu, rfl⟩, if_neg (fun h => hne _ hmem h.2), Complex.ofReal_mul]
      ring
    · intro m hm hmn
      have hmN := (mem_Icc.mp hm).2
      have hd : (m : ZMod (2 * N)) ≠ ((N - n : ℕ) : ZMod (2 * N)) :=
        fun h => hmn (hcast m (N - n) (by omega) (by omega) h)
      rw [if_neg (fun h => hd h.2), if_neg (fun h => hne m hm h.2), sub_self, mul_zero]
  · have hnu : ¬ IsUnit (n : ZMod (2 * N)) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
      exact fun h => hc h.2
    rw [if_neg hc, Complex.ofReal_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro m _
    have hbad : ∀ x : ZMod (2 * N), ¬ (IsUnit (m : ZMod (2 * N)) ∧
        (m : ZMod (2 * N)) = x * n) := by
      rintro x ⟨hu, hx⟩
      rw [hx] at hu
      exact hnu (isUnit_of_mul_isUnit_right hu)
    rw [← mul_assoc (-1 : ZMod (2 * N)), if_neg (hbad _), if_neg (hbad _),
      sub_self, mul_zero]

private theorem expand (he : Even N) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ (2 * N)) :
    let z := ∑ n ∈ Icc 1 N, (w n : ℂ) * χ (n : ZMod (2 * N))
    let t := ((N + 1 : ℕ) : ZMod (2 * N))
    ((2 * ((if χ (-1) = -1 ∧ χ t = -1 then ‖z‖ ^ 2 else 0) -
      (if χ (-1) = -1 ∧ χ t = 1 then ‖z‖ ^ 2 else 0)) : ℝ) : ℂ) =
    ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, (w n : ℂ) * (w m : ℂ) *
      (χ ((-1) * (t * n)) * (starRingEnd ℂ) (χ (m : ZMod (2 * N))) -
       χ (t * n) * (starRingEnd ℂ) (χ (m : ZMod (2 * N)))) := by
  intro z t
  have ht : t ^ 2 = 1 := by
    have hs := shift (N := N) he.add_one
    have heq : N + (N + 1) = 2 * N + 1 := by omega
    unfold t
    rw [sq, hs, heq, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  have hb : χ t = 1 ∨ χ t = -1 := by
    apply sq_eq_one_iff.mp
    rw [← map_pow, ht, map_one]
  have ha : χ (-1) = 1 ∨ χ (-1) = -1 := χ.even_or_odd
  rw [signs _ _ z ha hb]
  unfold z
  rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [map_mul, Complex.conj_ofReal]
  ring

end LiLiuLiftedAux

theorem Conjectures.Goldbach.LiLiuLiftedOddSplit : (by
  classical
  exact ∀ (N : ℕ) [NeZero (2 * N)], 8 ≤ N → Even N → ∀ w : ℕ → ℝ,
    let F := fun s : ℂ => ∑ χ : DirichletCharacter ℂ (2 * N),
      if χ (-1 : ZMod (2 * N)) = -1 ∧ χ ((N + 1 : ℕ) : ZMod (2 * N)) = s then
        ‖∑ n ∈ Finset.Icc 1 N, (w n : ℂ) * χ (n : ZMod (2 * N))‖ ^ 2 else 0
    (2 / ((2 * N).totient : ℝ)) * (F (-1) - F 1) =
      ∑ n ∈ Finset.Icc 1 N, if n.Coprime N then w n * w (N - n) else 0) := by
  classical
  intro N _ hN he w F
  have hφ : ((2 * N).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < 2 * N by omega)).ne'
  unfold F
  rw [div_mul_eq_mul_div, div_eq_iff hφ, mul_comm _ ((2 * N).totient : ℝ),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    Finset.sum_congr rfl (fun χ _ => LiLiuLiftedAux.expand he w χ),
    Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_comm, ← LiLiuLiftedAux.inner hN he w hn]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, LiLiuOddProjAux.ortho, LiLiuOddProjAux.ortho]
