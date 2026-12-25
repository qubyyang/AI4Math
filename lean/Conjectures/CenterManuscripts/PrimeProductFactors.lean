import Mathlib

theorem Conjectures.CenterManuscripts.PrimeProductFactors : (by
  classical
  exact ∀ S : Set ℕ, (∀ q ∈ S, Nat.Prime q) → let L := Algebra.adjoin ℤ ((fun q : ℕ => (q:ℚ)⁻¹) '' S); ∀ (N : ℤ), N ≠ 0 → ∀ x y : ℚ, x ∈ L → y ∈ L → x*y=N → ∃ (a b : ℤ) (u : ℚ), a*b=N ∧ u ≠ 0 ∧ u ∈ L ∧ u⁻¹ ∈ L ∧ x=a*u ∧ y=b/u) := by
  intro S hS L N hN x y hx hy hxy
  have clearDen : ∀ z : ℚ, z ∈ L →
      ∃ m d : ℤ, (d : ℚ) ≠ 0 ∧ (d : ℚ)⁻¹ ∈ L ∧ z * d = m := by
    intro z hz
    refine Algebra.adjoin_induction (R := ℤ) (A := ℚ)
      (s := (fun q : ℕ => (q : ℚ)⁻¹) '' S) (x := z)
      (p := fun t _ => ∃ m d : ℤ, (d : ℚ) ≠ 0 ∧ (d : ℚ)⁻¹ ∈ L ∧ t * d = m)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨q, hq, rfl⟩
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hS q hq).ne_zero
      refine ⟨1, q, ?_, ?_, ?_⟩
      · simpa only [Int.cast_natCast] using hq0
      · rw [Int.cast_natCast]
        exact Algebra.subset_adjoin ⟨q, hq, rfl⟩
      · simp only [Int.cast_natCast, Int.cast_one, inv_mul_cancel₀ hq0]
    · intro r
      refine ⟨r, 1, by simp, ?_, ?_⟩
      · rw [Int.cast_one, inv_one]
        exact L.one_mem
      · simp
    · rintro s t _ _ ⟨m, d, hd, hid, hm⟩ ⟨n, e, he, hie, hn⟩
      refine ⟨m * e + n * d, d * e, ?_, ?_, ?_⟩
      · rw [Int.cast_mul]
        exact mul_ne_zero hd he
      · rw [Int.cast_mul, mul_inv_rev]
        exact L.mul_mem hie hid
      · push_cast
        rw [← hm, ← hn]
        ring
    · rintro s t _ _ ⟨m, d, hd, hid, hm⟩ ⟨n, e, he, hie, hn⟩
      refine ⟨m * n, d * e, ?_, ?_, ?_⟩
      · rw [Int.cast_mul]
        exact mul_ne_zero hd he
      · rw [Int.cast_mul, mul_inv_rev]
        exact L.mul_mem hie hid
      · push_cast
        rw [← hm, ← hn]
        ring
  obtain ⟨m, d, hd, hid, hm⟩ := clearDen x hx
  obtain ⟨n, e, he, hie, hn⟩ := clearDen y hy
  have hprod : N * (d * e) = m * n := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← hxy, ← hm, ← hn]
    ring
  obtain ⟨a, c, ⟨b, hab⟩, ⟨k, hck⟩, hmc⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show m ∣ N * (d * e) from ⟨n, hprod⟩)
  let u : ℚ := (c : ℚ) / d
  have hunit : u * ((k : ℚ) / e) = 1 := by
    unfold u
    rw [div_mul_div_comm, ← Int.cast_mul, ← hck, Int.cast_mul, div_self (mul_ne_zero hd he)]
  have hu : u ≠ 0 := left_ne_zero_of_mul (show u * ((k : ℚ) / e) ≠ 0 by
    rw [hunit]
    exact one_ne_zero)
  have hxu : x = a * u := by
    unfold u
    rw [← mul_div_assoc]
    apply (eq_div_iff hd).2
    rw [hm, hmc, Int.cast_mul]
  refine ⟨a, b, u, hab.symm, hu, ?_, ?_, hxu, ?_⟩
  · unfold u
    rw [div_eq_mul_inv]
    exact L.mul_mem (L.intCast_mem c) hid
  · rw [inv_eq_of_mul_eq_one_right hunit, div_eq_mul_inv]
    exact L.mul_mem (L.intCast_mem k) hie
  · have hx0 : x ≠ 0 := by
      intro h
      rw [h, zero_mul] at hxy
      exact hN (by exact_mod_cast hxy.symm)
    apply mul_left_cancel₀ hx0
    rw [hxy, hab, Int.cast_mul, hxu, mul_assoc, mul_comm u, div_mul_cancel₀ _ hu]
