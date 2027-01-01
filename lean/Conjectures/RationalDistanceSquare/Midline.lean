import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private theorem midlinePositiveSquareFactor {x y : ℤ} (hx : 0 < x)
    (hcop : IsCoprime x y) (hxy : IsSquare (x * y)) :
    ∃ u : ℤ, 0 < u ∧ x = u ^ 2 := by
  obtain ⟨z, hz⟩ := hxy.exists_sq
  obtain ⟨u, hu | hu⟩ := Int.sq_of_isCoprime hcop hz
  · refine ⟨|u|, abs_pos.mpr ?_, by simpa only [sq_abs] using hu⟩
    intro hzero
    simp [hzero] at hu
    omega
  · nlinarith only [hx, hu, sq_nonneg u]

private theorem midlinePrimitiveDescent {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (htri : PythagoreanTriple a b c) (hcop : Int.gcd a b = 1)
    (hodd : a % 2 = 1) (harea : IsSquare ((a : ℚ) * b / 2)) :
    ∃ a' b' c' : ℤ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧ c' < c ∧
      PythagoreanTriple a' b' c' ∧ IsSquare ((a' : ℚ) * b' / 2) := by
  obtain ⟨m, n, hae, hbe, hce, hmn, _, hm0⟩ :=
    htri.coprime_classification' hcop hodd hc
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    exact hb.ne' (by simpa [hz] using hbe)
  have hn : 0 < n :=
    (mul_pos_iff_of_pos_left (show 0 < 2 * m by positivity)).mp (by rwa [← hbe])
  have hdiff : 0 < m - n := by
    by_contra! h
    have hmul := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ m + n by omega)
    nlinarith only [hmul, ha, hae]
  have hlegs : IsCoprime (m ^ 2 - n ^ 2) (2 * m * n) := by
    rw [← hae, ← hbe]
    exact Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hprod : IsSquare ((m ^ 2 - n ^ 2) * (m * n)) := by
    apply Rat.isSquare_intCast_iff.mp
    have he : (↑((m ^ 2 - n ^ 2) * (m * n)) : ℚ) = (a : ℚ) * b / 2 := by
      rw [hae, hbe]
      push_cast
      ring
    exact he.symm ▸ harea
  have hfactors : IsCoprime (m ^ 2 - n ^ 2) (m * n) :=
    hlegs.of_isCoprime_of_dvd_right ⟨2, by ring⟩
  obtain ⟨w, _, hw⟩ := midlinePositiveSquareFactor (by rwa [← hae]) hfactors hprod
  have hprod' : IsSquare (m * n) := by
    rw [mul_comm] at hprod
    obtain ⟨d, _, hd⟩ :=
      midlinePositiveSquareFactor (mul_pos hm hn) hfactors.symm hprod
    exact (isSquare_iff_exists_sq _).mpr ⟨d, hd⟩
  have hmn' := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  obtain ⟨u, hu, hue⟩ := midlinePositiveSquareFactor hm hmn' hprod'
  obtain ⟨v, _, hve⟩ :=
    midlinePositiveSquareFactor hn hmn'.symm (by simpa only [mul_comm n m] using hprod')
  have hsum : IsCoprime (m + n) (2 * m * n) :=
    hlegs.of_isCoprime_of_dvd_left ⟨m - n, by ring⟩
  have hsumdiff : IsCoprime (m + n) (m - n) := by
    have h := hsum.of_mul_right_left.add_mul_left_right (-1)
    rwa [show 2 * m + (m + n) * (-1) = m - n by ring] at h
  have hsumprod : IsSquare ((m + n) * (m - n)) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨w, ?_⟩
    linear_combination hw
  obtain ⟨r, hr, hre⟩ := midlinePositiveSquareFactor (add_pos hm hn) hsumdiff hsumprod
  obtain ⟨s, hs, hse⟩ := midlinePositiveSquareFactor hdiff hsumdiff.symm
    (by simpa only [mul_comm (m - n) (m + n)] using hsumprod)
  have hrs : 0 < r - s := by
    by_contra! h
    have hmul := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ r + s by omega)
    nlinarith only [hmul, hre, hse, hn]
  have hsmall : 2 * u < c := by
    rw [hce]
    have hu_le : u ≤ m := by rw [hue]; exact Int.le_self_sq u
    have hm_le : 2 * m ≤ m ^ 2 := by
      have h := mul_nonneg hm.le (show 0 ≤ m - 2 by omega)
      nlinarith only [h]
    nlinarith only [hu_le, hm_le, sq_pos_of_ne_zero hn.ne']
  refine ⟨r + s, r - s, 2 * u, add_pos hr hs, hrs, by positivity, hsmall, ?_, ?_⟩
  · change (r + s) * (r + s) + (r - s) * (r - s) = (2 * u) * (2 * u)
    linear_combination -2 * hre - 2 * hse + 4 * hue
  · have he : (r + s) * (r - s) = 2 * v ^ 2 := by
      linear_combination -hre + hse + 2 * hve
    have heq : (↑(r + s) : ℚ) * ↑(r - s) = 2 * (v : ℚ) ^ 2 := by
      exact_mod_cast he
    refine (isSquare_iff_exists_sq _).mpr ⟨(v : ℚ), ?_⟩
    rw [heq]
    ring

private theorem midlineNoSquareArea (c : ℕ) :
    ∀ a b : ℤ, 0 < a → 0 < b → 0 < (c : ℤ) → PythagoreanTriple a b c →
      IsSquare ((a : ℚ) * b / 2) → False := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro a b ha hb hc htri harea
    let g : ℤ := Int.gcd a b
    have hgcd : 0 < Int.gcd a b :=
      Nat.pos_of_ne_zero (fun hz => ha.ne' (Int.gcd_eq_zero_iff.mp hz).1)
    have hg : 0 < g := by
      change (0 : ℤ) < ↑(Int.gcd a b)
      exact_mod_cast hgcd
    obtain ⟨a', b', hp, hae, hbe⟩ := Int.exists_gcd_one hgcd
    change a = a' * g at hae
    change b = b' * g at hbe
    obtain ⟨c', hce⟩ := htri.gcd_dvd
    change (c : ℤ) = g * c' at hce
    have ha' : 0 < a' := (mul_pos_iff_of_pos_right hg).mp (by rwa [← hae])
    have hb' : 0 < b' := (mul_pos_iff_of_pos_right hg).mp (by rwa [← hbe])
    have hc' : 0 < c' := (mul_pos_iff_of_pos_left hg).mp (by rwa [← hce])
    have hcle : c' ≤ (c : ℤ) := by
      have hh := mul_nonneg (show 0 ≤ g - 1 by omega) hc'.le
      nlinarith only [hce, hh]
    have htri' : PythagoreanTriple a' b' c' := by
      apply (PythagoreanTriple.mul_iff g hg.ne').mp
      rw [mul_comm g a', ← hae, mul_comm g b', ← hbe, ← hce]
      exact htri
    have harea' : IsSquare ((a' : ℚ) * b' / 2) := by
      obtain ⟨d, hd⟩ := harea.exists_sq
      have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
      have haq : (a : ℚ) = (a' : ℚ) * (g : ℚ) := by exact_mod_cast hae
      have hbq : (b : ℚ) = (b' : ℚ) * (g : ℚ) := by exact_mod_cast hbe
      refine (isSquare_iff_exists_sq _).mpr ⟨d / (g : ℚ), ?_⟩
      calc
        (a' : ℚ) * b' / 2 = ((a : ℚ) * b / 2) / (g : ℚ) ^ 2 := by
          rw [haq, hbq]
          field_simp [hgq] <;> ring
        _ = (d / (g : ℚ)) ^ 2 := by rw [hd, div_pow]
    have hdesc : ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ z < c' ∧
        PythagoreanTriple x y z ∧ IsSquare ((x : ℚ) * y / 2) := by
      rcases htri'.even_odd_of_coprime hp with h | h
      · exact midlinePrimitiveDescent hb' ha' hc' htri'.symm
          (by simpa only [Int.gcd_comm b' a'] using hp) h.2
          (by simpa only [mul_comm (b' : ℚ) (a' : ℚ)] using harea')
      · exact midlinePrimitiveDescent ha' hb' hc' htri' hp h.1 harea'
    obtain ⟨x, y, z, hx, hy, hz, hlt, hxyz, hsquare⟩ := hdesc
    have hzcast : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz.le
    have hzlt : z.natAbs < c := by
      exact_mod_cast (show (z.natAbs : ℤ) < (c : ℤ) by
        rw [hzcast]
        exact hlt.trans_le hcle)
    exact ih z.natAbs hzlt x y hx hy (by simpa only [hzcast] using hz)
      (by simpa only [hzcast] using hxyz) hsquare

theorem Conjectures.RationalDistanceSquare.Midline : (by
  classical
  exact ∀ y : ℚ,
    IsSquare ((1 / 2 : ℚ) ^ 2 + y ^ 2) →
    ¬ IsSquare ((1 / 2 : ℚ) ^ 2 + (y - 1) ^ 2)) := by
  intro y h₁ h₂
  let t : ℚ := 2 * y - 1
  by_cases ht : t = 0
  · have hy : y = 1 / 2 := by dsimp [t] at ht; linarith
    have hn : ¬ IsSquare ((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) ^ 2) := by norm_num
    exact hn (by simpa only [hy] using h₁)
  obtain ⟨p, hp⟩ := h₁.exists_sq
  obtain ⟨q, hq⟩ := h₂.exists_sq
  let z : ℚ := |4 * p * q|
  have htriangle : (t ^ 2) ^ 2 + (2 : ℚ) ^ 2 = z ^ 2 := by
    calc
      _ = 16 * (((1 / 2 : ℚ) ^ 2 + y ^ 2) * ((1 / 2 : ℚ) ^ 2 + (y - 1) ^ 2)) := by
        dsimp [t]
        ring
      _ = _ := by rw [hp, hq]; dsimp [z]; rw [sq_abs]; ring
  have hz : 0 < z := by
    have hne : z ≠ 0 := by
      intro hzero
      rw [hzero] at htriangle
      nlinarith only [htriangle, sq_nonneg (t ^ 2)]
    exact lt_of_le_of_ne (abs_nonneg _) hne.symm
  let A : ℤ := t.num ^ 2 * (z.den : ℤ)
  let B : ℤ := 2 * (t.den : ℤ) ^ 2 * (z.den : ℤ)
  let C : ℤ := z.num * (t.den : ℤ) ^ 2
  let D : ℚ := (t.den : ℚ) ^ 2 * (z.den : ℚ)
  have hD : 0 < D := by dsimp [D]; positivity
  have htn : (t.num : ℚ) = t * (t.den : ℚ) :=
    (div_eq_iff (by positivity : (t.den : ℚ) ≠ 0)).mp (Rat.num_div_den t)
  have hzn : (z.num : ℚ) = z * (z.den : ℚ) :=
    (div_eq_iff (by positivity : (z.den : ℚ) ≠ 0)).mp (Rat.num_div_den z)
  have hA : (A : ℚ) = D * t ^ 2 := by
    dsimp only [A, D]
    push_cast
    rw [htn]
    ring
  have hB : (B : ℚ) = D * 2 := by
    dsimp only [B, D]
    push_cast
    ring
  have hC : (C : ℚ) = D * z := by
    dsimp only [C, D]
    push_cast
    rw [hzn]
    ring
  have hAp : 0 < A := by
    exact_mod_cast (show (0 : ℚ) < A by rw [hA]; exact mul_pos hD (sq_pos_of_ne_zero ht))
  have hBp : 0 < B := by
    exact_mod_cast (show (0 : ℚ) < B by rw [hB]; exact mul_pos hD (by norm_num))
  have hCp : 0 < C := by
    exact_mod_cast (show (0 : ℚ) < C by rw [hC]; exact mul_pos hD hz)
  have hABC : PythagoreanTriple A B C := by
    change A * A + B * B = C * C
    apply Rat.intCast_inj.mp
    push_cast
    rw [hA, hB, hC]
    linear_combination D ^ 2 * htriangle
  have harea : IsSquare ((A : ℚ) * B / 2) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨D * t, ?_⟩
    rw [hA, hB]
    ring
  have hcast : (C.natAbs : ℤ) = C := Int.natAbs_of_nonneg hCp.le
  exact midlineNoSquareArea C.natAbs A B hAp hBp (by simpa only [hcast] using hCp)
    (by simpa only [hcast] using hABC) harea
