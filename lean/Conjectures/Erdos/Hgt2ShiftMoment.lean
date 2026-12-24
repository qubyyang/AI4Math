import Mathlib

theorem Conjectures.Erdos.Hgt2ShiftMoment : (∀ (G : Type) [AddCommGroup G] [Fintype G] (g : G → ℝ) (r s : ℕ),
  let N := (Fintype.card G : ℝ)
  let d := fun z : Fin r → G => (∑ w : G, ∏ i : Fin r, g (z i + w)) / N
  N^s * (∑ z : Fin r → G, (d z)^(s+1)) =
    ∑ t : Fin s → G, (∑ x : G, g x * ∏ j : Fin s, g (x + t j))^r) := by
  classical
  intro G _ _ g r s N d
  let A := fun (z : Fin r → G) (w : G) => ∏ i : Fin r, g (z i + w)
  let B := ∑ t : Fin s → G, (∑ x : G, g x * ∏ j : Fin s, g (x + t j)) ^ r
  have expand (w : G) (z : Fin r → G) :
      A z w * (∑ v : G, A z v) ^ s =
        ∑ t : Fin s → G, A z w * ∏ j : Fin s, A z (w + t j) := by
    have shift : (∑ v : G, A z v) = ∑ u : G, A z (w + u) := by
      exact (Equiv.sum_comp (Equiv.addLeft w) (A z)).symm
    rw [shift, Fintype.sum_pow, Finset.mul_sum]
  have anchor (w : G) :
      (∑ z : Fin r → G, A z w * (∑ v : G, A z v) ^ s) = B := by
    simp only [expand, B]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_pow]
    apply Fintype.sum_equiv (Equiv.addRight (fun _ : Fin r => w))
    intro z
    change (∏ i : Fin r, g (z i + w)) *
        (∏ j : Fin s, ∏ i : Fin r, g (z i + (w + t j))) =
      ∏ i : Fin r, (g (z i + w) * ∏ j : Fin s, g (z i + w + t j))
    rw [Finset.prod_comm, Finset.prod_mul_distrib]
    simp only [add_assoc]
  have moment : (∑ z : Fin r → G, (∑ w : G, A z w) ^ (s + 1)) = N * B := by
    simp only [pow_succ', Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [anchor, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hN : N ≠ 0 := by
    change (Fintype.card G : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero (α := G))
  change N ^ s * (∑ z : Fin r → G, ((∑ w : G, A z w) / N) ^ (s + 1)) = B
  simp only [div_pow]
  rw [← Finset.sum_div, moment, ← mul_div_assoc, div_eq_iff (pow_ne_zero (s + 1) hN),
    pow_succ N]
  ring
