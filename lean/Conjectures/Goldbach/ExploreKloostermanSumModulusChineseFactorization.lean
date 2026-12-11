import Mathlib

theorem Conjectures.Goldbach.ExploreKloostermanSumModulusChineseFactorization : (letI := Classical.propDecidable;
∀ (r s r_inv s_inv : ℕ) (a b : ℤ) (inv_r inv_s inv_rs : ℕ → ℕ),
  2 ≤ r → 2 ≤ s → Nat.Coprime r s →
  (r * r_inv) % s = 1 → (s * s_inv) % r = 1 →
  (∀ x ∈ Finset.Icc 1 r, Nat.Coprime x r → (x * inv_r x) % r = 1) →
  (∀ x ∈ Finset.Icc 1 s, Nat.Coprime x s → (x * inv_s x) % s = 1) →
  (∀ x ∈ Finset.Icc 1 (r * s), Nat.Coprime x (r * s) → (x * inv_rs x) % (r * s) = 1) →
  (∑ x ∈ (Finset.Icc 1 (r * s)).filter (fun x : ℕ => Nat.Coprime x (r * s)),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a : ℂ) * (x : ℂ) + (b : ℂ) * ((inv_rs x : ℕ) : ℂ)) / (((r * s : ℕ) : ℝ) : ℂ))) =
  (∑ x ∈ (Finset.Icc 1 r).filter (fun x : ℕ => Nat.Coprime x r),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a : ℂ) * (s_inv : ℂ) * (x : ℂ) + (b : ℂ) * (s_inv : ℂ) * ((inv_r x : ℕ) : ℂ)) / (r : ℂ))) *
  (∑ y ∈ (Finset.Icc 1 s).filter (fun y : ℕ => Nat.Coprime y s),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a : ℂ) * (r_inv : ℂ) * (y : ℂ) + (b : ℂ) * (r_inv : ℂ) * ((inv_s y : ℕ) : ℂ)) / (s : ℂ)))) := by
  intro r s ri si a b ir is irs hr hs hrs hri hsi hir his hirs
  simp only [@Finset.filter_congr_decidable ℕ _ (fun x => x.Coprime _)
    (fun _ => Classical.propDecidable _) inferInstance]
  have r0 : r ≠ 0 := by omega
  have s0 : s ≠ 0 := by omega
  have rs2 : 2 ≤ r * s := hr.trans (Nat.le_mul_of_pos_right _ (by omega))
  have gcd_mod (n z : ℕ) : Nat.Coprime (z % n) n ↔ Nat.Coprime z n := by
    change (z % n).gcd n = 1 ↔ z.gcd n = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm n z]
  have mem_units {n z : ℕ} (hn : 2 ≤ n) :
      z ∈ (Finset.Icc 1 n).filter (fun x => x.Coprime n) ↔ z < n ∧ z.Coprime n := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases h₀ : z = 0
    · subst z
      simp [show n ≠ 1 by omega]
    by_cases h₁ : z = n
    · subst z
      simp [show n ≠ 1 by omega]
    omega
  have residue {n z : ℕ} (hn : 2 ≤ n) (hc : z.Coprime n) :
      z % n ∈ (Finset.Icc 1 n).filter (fun x => x.Coprime n) :=
    (mem_units hn).2 ⟨Nat.mod_lt _ (by omega), (gcd_mod n z).2 hc⟩
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun z _ => (z % r, z % s)) ?_ ?_ ?_ ?_
  · intro z hz
    have hc := ((mem_units rs2).1 hz).2
    exact Finset.mem_product.mpr ⟨residue hr (hc.of_dvd_right (dvd_mul_right r s)),
      residue hs (hc.of_dvd_right (dvd_mul_left s r))⟩
  · intro x hx y hy he
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hrs).mp
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ((mem_units rs2).1 hx).1,
      Nat.mod_eq_of_lt ((mem_units rs2).1 hy).1] using h
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h
    obtain ⟨hx, hxr⟩ := (mem_units hr).1 hx
    obtain ⟨hy, hys⟩ := (mem_units hs).1 hy
    let z := Nat.chineseRemainder hrs x y
    have hzr := Nat.mod_eq_of_modEq z.prop.1 hx
    have hzs := Nat.mod_eq_of_modEq z.prop.2 hy
    exact ⟨z, (mem_units rs2).2 ⟨Nat.chineseRemainder_lt_mul hrs x y r0 s0,
      Nat.coprime_mul_iff_right.mpr
        ⟨(gcd_mod r z).mp (hzr.symm ▸ hxr), (gcd_mod s z).mp (hzs.symm ▸ hys)⟩⟩, Prod.ext hzr hzs⟩
  · intro z hz
    obtain ⟨hz, hc⟩ := Finset.mem_filter.mp hz
    have hprod : z * irs z ≡ 1 [MOD r * s] := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < r * s by omega)] using hirs z hz hc
    have component {n t k : ℕ} {inv : ℕ → ℕ} (hn : 2 ≤ n) (ht : n ∣ r * s)
        (hk : t * k % n = 1)
        (hi : ∀ x ∈ Finset.Icc 1 n, x.Coprime n → x * inv x % n = 1) :
        (a * z + b * (irs z) : ℤ) ≡
          (t : ℤ) * k * (a * (z % n : ℕ) + b * inv (z % n)) [ZMOD n] := by
      have hm := (Nat.mod_modEq z n).symm
      obtain ⟨hx, hxc⟩ := Finset.mem_filter.mp (residue hn (hc.of_dvd_right ht))
      have hi' : z % n * inv (z % n) ≡ 1 [MOD n] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < n by omega)] using hi _ hx hxc
      have hv := ((hprod.of_dvd ht).trans (hi'.symm.trans
        (hm.mul_right (inv (z % n))).symm)).cancel_left_of_coprime
          (hc.of_dvd_right ht).symm.gcd_eq_one
      have hk' : t * k ≡ 1 [MOD n] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < n by omega)] using hk
      have hlinear := ((Int.natCast_modEq_iff.mpr hm).mul_left a).add
        ((Int.natCast_modEq_iff.mpr hv).mul_left b)
      have hscale := (Int.natCast_modEq_iff.mpr hk').symm.mul_right
        (a * (z % n : ℕ) + b * inv (z % n))
      exact hlinear.trans (by simpa using hscale)
    let A : ℤ := a * z + b * irs z
    let B : ℤ := (si : ℤ) * (a * (z % r : ℕ) + b * ir (z % r))
    let C : ℤ := (ri : ℤ) * (a * (z % s : ℕ) + b * is (z % s))
    have hm : A ≡ (s : ℤ) * B + (r : ℤ) * C [ZMOD (r : ℤ) * s] := by
      apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hrs)).mp
      constructor
      · exact (by simpa [A, B, mul_assoc] using component hr (dvd_mul_right r s) hsi hir :
          A ≡ (s : ℤ) * B [ZMOD r]).trans
          (by simp)
      · exact (by simpa [A, C, mul_assoc] using component hs (dvd_mul_left s r) hri his :
          A ≡ (r : ℤ) * C [ZMOD s]).trans
          (by simp)
    obtain ⟨k, hk⟩ := hm.symm.dvd
    have hk' := congrArg (fun n : ℤ => (n : ℂ)) hk
    push_cast at hk'
    rcases (show (r : ℂ) ≠ 0 ∧ (s : ℂ) ≠ 0 by exact_mod_cast And.intro r0 s0) with ⟨hr', hs'⟩
    rw [← Complex.exp_add]
    have hphase : (A : ℂ) / ((r : ℂ) * s) = (B : ℂ) / r + (C : ℂ) / s + k := by
      field_simp
      linear_combination hk'
    have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((A : ℂ) / ((r : ℂ) * s))) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((B : ℂ) / r + (C : ℂ) / s)) := by
      rw [hphase, mul_add, Complex.exp_add, mul_comm _ (k : ℂ),
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    convert he using 2 <;> simp only [A, B, C, div_eq_mul_inv, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul] <;> ring
