import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Collatz.BridgeArcFamily : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let Arc : ℕ → ℕ → ℕ → Prop := fun h x n => h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X n x = h ∧ ∀ i < n, h < X i x; let O : ℕ → ℕ → Finset ℕ := fun x n => (Finset.range (n + 1)).filter (fun i => X i x % 2 = 1); ∀ k L b r : ℕ, 0 < k → ∃ h x n : ℕ, 3 ≤ h ∧ L < h ∧ h % 4 = 3 ∧ Arc h x n ∧ (O x n).card = k + 1 ∧ (3 * h + 1) % (2 ^ (b + 2)) = (2 * x + 4 * r) % (2 ^ (b + 2)) ∧ 4 * L < Nat.dist (3 * h + 1) (2 * x))) := by
  classical
  intro T X Arc O k L b r hk
  let P : ℕ := 2 ^ k
  let C : ℕ := 3 ^ k
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hPC : P < C := Nat.pow_lt_pow_left (by decide : (2 : ℕ) < 3) (by omega)
  have hCpos : 0 < C := hPpos.trans hPC
  have hCodd : C % 2 = 1 := Nat.odd_iff.mp ((show Odd (3 : ℕ) from ⟨1, by decide⟩).pow)
  have hex : ∃ j : ℕ, C ≤ P * 2 ^ j :=
    ⟨C, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hPpos)⟩
  let q := Nat.find hex
  let D : ℕ := 2 ^ q
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hlow : C ≤ P * D := Nat.find_spec hex
  have hq : 0 < q := by
    by_contra hn
    have hq0 : q = 0 := by omega
    have hh : C ≤ P := by simpa only [D, hq0, pow_zero, mul_one] using hlow
    omega
  let j := q - 1
  have hj : j + 1 = q := by dsimp [j]; omega
  have hprev : ¬ C ≤ P * 2 ^ j := Nat.find_min hex (show j < q by omega)
  have hdouble : P * D = 2 * (P * 2 ^ j) := by
    dsimp only [D]
    rw [← hj, pow_succ]
    ring
  have hCD : C < P * D := by omega
  have hDC : P * D < 2 * C := by omega
  have hPeven : P = 2 * 2 ^ (k - 1) := by
    change (2 : ℕ) ^ k = _
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring

  let N : ℕ := 2 ^ (b + 2)
  let M := D * N
  have hM : M = 2 ^ (q + (b + 2)) := by simp only [M, D, N, pow_add]
  have hMpos : 0 < M := by rw [hM]; positivity
  haveI : NeZero M := ⟨hMpos.ne'⟩
  let A := 3 * C + 2 * (D * P * (M - 1))
  have hAeq : A + 2 * (D * P) = 3 * C + M * (2 * (D * P)) := by
    calc
      _ = 3 * C + (M - 1 + 1) * (2 * (D * P)) := by dsimp only [A]; ring
      _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ M by omega)]
  have hAodd : Odd A := Nat.odd_iff.mpr (by dsimp only [A]; omega)
  have hAcop : Nat.Coprime A M := by
    rw [hM]
    exact hAodd.coprime_two_right.pow_right _
  let z : ZMod M := (A⁻¹ : ZMod M) * (4 * (D : ZMod M) * r + 3 - 3 * D)
  let B := (4 * L + 10) * D + 10
  let u := z.val + M * B
  have huB : B ≤ u :=
    (Nat.le_mul_of_pos_left B hMpos).trans (by dsimp only [u]; omega)
  have hu : (4 * L + 10) * D < u := by dsimp only [B] at huB; omega
  have hmargin : 4 * L * D + 3 * D + 3 < u := by nlinarith only [hu, hDpos]
  have hupos : 0 < u := by omega
  have hucast : (u : ZMod M) = z := by
    simp only [u, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  have hsol : (A : ZMod M) * u = 4 * (D : ZMod M) * r + 3 - 3 * D := by
    rw [hucast]
    dsimp only [z]
    rw [← mul_assoc, ZMod.coe_mul_inv_eq_one A hAcop, one_mul]
  have hAcast : (A : ZMod M) + 2 * ((D : ZMod M) * P) = 3 * C := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self,
      zero_mul, add_zero] using congrArg (fun a : ℕ => (a : ZMod M)) hAeq

  let x := P * u - 1
  let y := C * u - 1
  have hx : x + 1 = P * u := Nat.sub_add_cancel (Nat.mul_pos hPpos hupos)
  have hy : y + 1 = C * u := Nat.sub_add_cancel (Nat.mul_pos hCpos hupos)
  have hxcast : (x : ZMod M) + 1 = P * (u : ZMod M) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      congrArg (fun a : ℕ => (a : ZMod M)) hx
  have hycast : (y : ZMod M) + 1 = C * (u : ZMod M) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      congrArg (fun a : ℕ => (a : ZMod M)) hy
  have hscaled : Nat.ModEq M (3 * y + D) (D * (2 * x + 4 * r)) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination 3 * hycast - 2 * (D : ZMod M) * hxcast + hsol -
      (u : ZMod M) * hAcast
  have hdiv3 : D ∣ 3 * y := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.add_modulus_modEq_iff.mp
    have hh : Nat.ModEq D (3 * y + D) (D * (2 * x + 4 * r)) :=
      Nat.ModEq.of_dvd ⟨N, rfl⟩ hscaled
    exact hh.trans (Dvd.dvd.modEq_zero_nat ⟨_, rfl⟩)
  have hcop : Nat.Coprime D 3 := ((show Nat.Coprime 3 2 by decide).pow_right q).symm
  obtain ⟨h, hyD⟩ := hcop.dvd_of_dvd_mul_left hdiv3
  have hscaledh : D * h + 1 = C * u := by omega
  have hDx := congrArg (fun a : ℕ => D * a) hx
  have hmod : Nat.ModEq N (3 * h + 1) (2 * x + 4 * r) := by
    apply Nat.ModEq.mul_left_cancel' hDpos.ne'
    have heq : D * (3 * h + 1) = 3 * y + D := by rw [hyD]; ring
    rw [heq]
    exact hscaled
  have hxodd : x % 2 = 1 := by
    have heq : P * u = 2 * (2 ^ (k - 1) * u) := by rw [hPeven]; ring
    omega
  have hhfour : h % 4 = 3 := by
    have hd : 4 ∣ N := ⟨2 ^ b, by
      change (2 : ℕ) ^ (b + 2) = 4 * 2 ^ b
      rw [show b + 2 = 2 + b by omega, pow_add]
      rfl⟩
    have hh := Nat.ModEq.of_dvd hd hmod
    change (3 * h + 1) % 4 = (2 * x + 4 * r) % 4 at hh
    omega

  have hhlarge : L + 3 < h := by
    by_contra hn
    have hm := Nat.mul_le_mul_left D (show h ≤ L + 3 by omega)
    have hc := Nat.le_mul_of_pos_left u hCpos
    nlinarith only [hm, hc, hscaledh, hu, hDpos, Nat.zero_le (L * D)]
  have hhx : h < x := by
    by_contra hn
    have hm := Nat.mul_le_mul_left D (show x ≤ h by omega)
    have hg := Nat.mul_le_mul_right u (show C + 1 ≤ P * D by omega)
    nlinarith only [hm, hg, hDx, hscaledh, hmargin, hDpos, Nat.zero_le (L * D)]
  have hxh : x < 2 * h := by
    by_contra hn
    have hm := Nat.mul_le_mul_left D (show 2 * h ≤ x by omega)
    have hg := Nat.mul_le_mul_right u (show P * D + 1 ≤ 2 * C by omega)
    nlinarith only [hm, hg, hDx, hscaledh, hmargin, hDpos, Nat.zero_le (L * D)]
  have hdist : 4 * L < Nat.dist (3 * h + 1) (2 * x) := by
    have hne : 3 * C ≠ 2 * (D * P) := by omega
    rcases lt_or_gt_of_ne hne with hc | hc
    · have hg := Nat.mul_le_mul_right u (show 3 * C + 1 ≤ 2 * (D * P) by omega)
      have hh : 3 * h + 1 + 4 * L < 2 * x := by
        by_contra hn
        have hm := Nat.mul_le_mul_left D (show 2 * x ≤ 3 * h + 1 + 4 * L by omega)
        nlinarith only [hm, hg, hDx, hscaledh, hmargin]
      rw [Nat.dist_eq_sub_of_le (show 3 * h + 1 ≤ 2 * x by omega)]
      omega
    · have hg := Nat.mul_le_mul_right u (show 2 * (D * P) + 1 ≤ 3 * C by omega)
      have hh : 2 * x + 4 * L < 3 * h + 1 := by
        by_contra hn
        have hm := Nat.mul_le_mul_left D (show 3 * h + 1 ≤ 2 * x + 4 * L by omega)
        nlinarith only [hm, hg, hDx, hscaledh, hmargin, hDpos]
      rw [Nat.dist_eq_sub_of_le_right (show 2 * x ≤ 3 * h + 1 by omega)]
      omega

  have hXsucc (i : ℕ) : X (i + 1) x = T (X i x) := rfl
  have hstep (i j : ℕ) (hij : i + j = k) : X i x = 2 ^ j * (3 ^ i * u) - 1 := by
    induction i generalizing j with
    | zero =>
      have hjk : j = k := by omega
      subst j
      change x = 2 ^ k * (3 ^ (0 : ℕ) * u) - 1
      simp only [x, P, pow_zero, one_mul]
    | succ i ih =>
      have hi := ih (j + 1) (by omega)
      let v : ℕ := 2 ^ j * (3 ^ i * u)
      have hv : 0 < v := by dsimp only [v]; positivity
      have hf : (2 : ℕ) ^ (j + 1) * (3 ^ i * u) = 2 * v := by
        dsimp only [v]; rw [pow_succ]; ring
      have he : (2 : ℕ) ^ j * (3 ^ (i + 1) * u) = 3 * v := by
        dsimp only [v]; rw [pow_succ]; ring
      rw [hXsucc, hi, hf, he]
      have hvodd : (2 * v - 1) % 2 ≠ 0 := by omega
      simp only [T, if_neg hvodd] <;> omega
  have hbefore (i : ℕ) (hi : i < k) : x ≤ X i x ∧ X i x % 2 = 1 := by
    let s := k - i - 1
    have his : i + (s + 1) = k := by dsimp only [s]; omega
    have hp : P ≤ (2 : ℕ) ^ (s + 1) * 3 ^ i := by
      calc
        P = (2 : ℕ) ^ (s + 1) * 2 ^ i := by
          dsimp only [P]
          rw [← pow_add, show s + 1 + i = k by omega]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) i)
    have hmul := Nat.mul_le_mul_right u hp
    rw [mul_assoc] at hmul
    rw [hstep i (s + 1) his]
    constructor
    · exact Nat.sub_le_sub_right hmul 1
    · have huv : 0 < (2 : ℕ) ^ s * (3 ^ i * u) := by positivity
      have he : (2 : ℕ) ^ (s + 1) * (3 ^ i * u) = 2 * (2 ^ s * (3 ^ i * u)) := by
        rw [pow_succ]; ring
      rw [he]
      omega
  have hhalf (i j : ℕ) (hij : i + j = q) : X (k + i) x = 2 ^ j * h := by
    induction i generalizing j with
    | zero =>
      have hjq : j = q := by omega
      subst j
      calc
        X (k + 0) x = y := by
          simpa only [Nat.add_zero, y, C, pow_zero, one_mul] using hstep k 0 (Nat.add_zero k)
        _ = 2 ^ q * h := hyD
    | succ i ih =>
      have he := ih (j + 1) (by omega)
      have hp : (2 : ℕ) ^ (j + 1) * h = 2 * (2 ^ j * h) := by rw [pow_succ]; ring
      rw [show k + i.succ = (k + i) + 1 by omega, hXsucc, he, hp]
      have hm : (2 * (2 ^ j * h)) % 2 = 0 := by omega
      simp only [T, if_pos hm] <;> omega
  have hlast : X (k + q) x = h := by simpa only [pow_zero, one_mul] using hhalf q 0 (Nat.add_zero q)
  have hmiddle (i : ℕ) (hi : k ≤ i) (hn : i < k + q) : h < X i x ∧ X i x % 2 = 0 := by
    let t := i - k
    let s := q - t - 1
    have ht : k + t = i := by dsimp only [t]; omega
    have hs : t + (s + 1) = q := by dsimp only [s, t]; omega
    have he : (2 : ℕ) ^ (s + 1) * h = 2 * (2 ^ s * h) := by rw [pow_succ]; ring
    have heval := hhalf t (s + 1) hs
    rw [ht, he] at heval
    have hh := Nat.le_mul_of_pos_left h (show 0 < (2 : ℕ) ^ s by positivity)
    rw [heval]
    constructor <;> omega
  have hfilter : (Finset.range (k + q + 1)).filter (fun i => X i x % 2 = 1) =
      insert (k + q) (Finset.range k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hi, ho⟩
      by_cases hh : i < k
      · exact Or.inr hh
      · left
        by_contra hn
        have hz := (hmiddle i (by omega) (by omega)).2
        omega
    · intro hi
      rcases hi with rfl | hi
      · rw [hlast]
        exact ⟨by omega, by omega⟩
      · exact ⟨by omega, (hbefore i hi).2⟩
  have hcard : (O x (k + q)).card = k + 1 := by
    change ((Finset.range (k + q + 1)).filter (fun i => X i x % 2 = 1)).card = k + 1
    have hn : k + q ∉ Finset.range k := by simp only [Finset.mem_range]; omega
    rw [hfilter, Finset.card_insert_of_notMem hn, Finset.card_range]
  refine ⟨h, x, k + q, by omega, by omega, hhfour, ?_, hcard, hmod, hdist⟩
  refine ⟨hhx, hxh, hxodd, by omega, hlast, ?_⟩
  intro i hi
  by_cases hik : i < k
  · exact hhx.trans_le (hbefore i hik).1
  · exact (hmiddle i (by omega) hi).1
