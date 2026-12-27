import Mathlib

private noncomputable def tb03Bit {F : Type*} [Mul F] (z : F) : ZMod 2 :=
  open scoped Classical in if IsSquare z then 0 else 1

private def tb03Sign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private theorem tb03Sign_injective : Function.Injective tb03Sign := by
  intro a b h
  fin_cases a <;> fin_cases b
  all_goals
    first
    | rfl
    | exact ((by decide : tb03Sign (0 : ZMod 2) ≠ tb03Sign 1) h).elim
    | exact ((by decide : tb03Sign (1 : ZMod 2) ≠ tb03Sign 0) h).elim

private theorem tb03Sign_add (a b : ZMod 2) :
    tb03Sign (a + b) = tb03Sign a * tb03Sign b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem tb03_char {F : Type*} [Field F] [Fintype F] [DecidableEq F] {z : F} (hz : z ≠ 0) :
    tb03Sign (tb03Bit z) = quadraticChar F z := by
  classical
  by_cases hs : IsSquare z
  · rw [(quadraticChar_one_iff_isSquare hz).2 hs]
    simp [tb03Sign, tb03Bit, hs]
  · rw [quadraticChar_neg_one_iff_not_isSquare.2 hs]
    simp [tb03Sign, tb03Bit, hs]

private theorem tb03_mul {F : Type*} [Field F] [Fintype F] {z w : F}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    tb03Bit (z * w) = tb03Bit z + tb03Bit w := by
  classical
  apply tb03Sign_injective
  rw [tb03Sign_add, tb03_char hz, tb03_char hw, tb03_char (mul_ne_zero hz hw), map_mul]

private theorem tb03_nonconstant {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (t : ZMod p) (ht : t = 0 ∨ 5 ≤ p) (c : ZMod 2) :
    ¬ ∀ z : ZMod p, z ≠ 0 → z ≠ t → tb03Bit z = c := by
  intro h
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨w, hw⟩ := quadraticChar_exists_neg_one (F := ZMod p) hchar
  have hw0 : w ≠ 0 := by
    intro he
    rw [he, quadraticChar_zero] at hw
    norm_num at hw
  have hb1 : tb03Bit (1 : ZMod p) = 0 := by simp [tb03Bit, show IsSquare (1 : ZMod p) from ⟨1, by simp⟩]
  have hbw : tb03Bit w = 1 := by
    classical
    simp [tb03Bit, quadraticChar_neg_one_iff_not_isSquare.mp hw]
  rcases ht with rfl | hp5
  · have h1 := h 1 one_ne_zero one_ne_zero
    have h2 := h w hw0 hw0
    rw [hb1] at h1
    rw [hbw, ← h1] at h2
    exact one_ne_zero h2
  · have castne (a b : ℕ) (ha : a < p) (hb : b < p) (hab : a ≠ b) :
        (a : ZMod p) ≠ (b : ZMod p) := by
      rw [ne_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      exact hab
    have h40 : (4 : ZMod p) ≠ 0 := by
      simpa only [Nat.cast_ofNat, Nat.cast_zero] using
        castne 4 0 (by omega) (by omega) (by decide)
    have h41 : (4 : ZMod p) ≠ 1 := by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using
        castne 4 1 (by omega) (by omega) (by decide)
    have hb4 : tb03Bit (4 : ZMod p) = 0 := by
      classical
      simp [tb03Bit, show IsSquare (4 : ZMod p) from ⟨2, by ring⟩]
    have hc0 : c = 0 := by
      by_cases h1 : (1 : ZMod p) = t
      · exact (h 4 h40 (fun he => h41 (he.trans h1.symm))).symm.trans hb4
      · exact (h 1 one_ne_zero h1).symm.trans hb1
    have hc1 : c = 1 := by
      by_cases he : w = t
      · have hne : (4 : ZMod p) * w ≠ t := by
          intro he'
          apply h41
          apply mul_right_cancel₀ hw0
          simpa only [one_mul, ← he] using he'
        have hb := h (4 * w) (mul_ne_zero h40 hw0) hne
        rw [tb03_mul h40 hw0, hb4, hbw, zero_add] at hb
        exact hb.symm
      · exact (h w hw0 he).symm.trans hbw
    exact one_ne_zero (hc1.symm.trans hc0)

private theorem tb03_no_affine {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {t : ZMod p} (ht : t ≠ 0) (e : Prop) [Decidable e] (c : ZMod 2) :
    ¬ ∀ z : ZMod p, z ≠ 0 → z ≠ t →
      tb03Bit (t - z) - (if e then tb03Bit z else 0) = c := by
  intro h
  by_cases he : e
  · apply tb03_nonconstant (by omega : 3 ≤ p) (-1 : ZMod p) (Or.inr hp) c
    intro u hu hune
    have hd : u + 1 ≠ 0 := by
      intro hz
      apply hune
      linear_combination hz
    let z := t / (u + 1)
    have hz : z ≠ 0 := div_ne_zero ht hd
    have hm : z * (u + 1) = t := (div_mul_cancel₀ t hd)
    have hrs : t - z = u * z := by linear_combination -hm
    have hzt : z ≠ t := by
      intro hzt
      apply mul_ne_zero hu hz
      rw [← hrs, hzt, sub_self]
    simpa [he, hrs, tb03_mul hu hz] using h z hz hzt
  · apply tb03_nonconstant (by omega : 3 ≤ p) t (Or.inr hp) c
    intro u hu hut
    have hz : t - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hut)
    have hzt : t - u ≠ t := by
      intro hh
      apply hu
      linear_combination -hh
    simpa [he] using h (t - u) hz hzt

private theorem tb03_cast_bit {p : ℕ} [NeZero p] (a : ℕ) :
    ((if ∃ x : ℕ, x < p ∧ (x*x) % p = a % p then (0:ℕ) else 1 : ℕ) : ZMod 2) =
      tb03Bit (a : ZMod p) := by
  classical
  have h : (∃ x : ℕ, x < p ∧ (x*x) % p = a % p) ↔ IsSquare (a : ZMod p) := by
    constructor
    · rintro ⟨x, _, hx⟩
      exact ⟨(x : ZMod p), by
        simpa only [Nat.cast_mul] using ((ZMod.natCast_eq_natCast_iff' (x*x) a p).2 hx).symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨x.val, x.val_lt, (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_⟩
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hx.symm
  by_cases hs : IsSquare (a : ZMod p)
  · simp [tb03Bit, hs, h.mpr hs]
  · simp [tb03Bit, hs, mt h.mp hs]

theorem Conjectures.TriangleLogSaving.Tb03 : (open scoped Classical in
let bit := fun a q : ℕ =>
 if ∃ x : ℕ, x < q ∧ (x*x) % q = a % q then (0:ℕ) else 1
let primes := fun m : ℕ => (Finset.range m).image (Nat.nth Nat.Prime)
∀ n m : ℕ, n % 24 = 18 → 2 ≤ m →
 let P := primes m
 let M := 8 * ∏ p ∈ P.erase 2, p
 let r := fun x : ℕ => (n+M-x) % M
 let Ω := (Finset.range M).filter fun x => Nat.Coprime (x * r x) M
 let L := fun p x : ℕ =>
   if p = 2 then (if x % 8 = 3 ∨ x % 8 = 5 then (1:ℕ) else 0)
   else (bit x p + if p % 4 = 3 ∧ x % 4 = 3 then 1 else 0) % 2
 ∀ J : Finset ℕ, J ⊆ P →
  ((∃ I : Finset ℕ, I ⊆ P ∧ ∃ b : ℕ, b ≤ 1 ∧ ∀ x ∈ Ω,
    (∑ p ∈ J, L p (r x)) % 2 = (b + ∑ p ∈ I, L p x) % 2) ↔
   (∀ p ∈ J, Odd p ∧ p ∣ n))) := by
  classical
  intro bit primes n m hn hm P M r Ω L J hJ
  have primeP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have h2P : 2 ∈ P := Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (by omega), Nat.nth_prime_zero_eq_two⟩
  let s := fun p : ℕ => if p = 2 then 8 else p
  have hmprod : ∏ p ∈ P, s p = M := by
    rw [← Finset.mul_prod_erase P s h2P]
    change s 2 * (∏ p ∈ P.erase 2, s p) = 8 * ∏ p ∈ P.erase 2, p
    exact congrArg (fun z : ℕ => 8 * z)
      (Finset.prod_congr rfl fun p hp => if_neg (Finset.mem_erase.mp hp).1)
  have hsM (p : ℕ) (hp : p ∈ P) : s p ∣ M :=
    hmprod ▸ Finset.dvd_prod_of_mem s hp
  have h8M : 8 ∣ M := hsM 2 h2P
  have hn8 : n % 8 = 2 := by omega
  have hn3 : 3 ∣ n := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have refl (q x : ℕ) (hq : q ∣ M) (hx : x < M) :
      (r x : ZMod q) = (n : ZMod q) - (x : ZMod q) := by
    have he : (r x : ZMod q) = ((n+M-x : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hq)
    rw [he, Nat.cast_sub (show x ≤ n + M by omega), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff M q).2 hq, add_zero]
  have mod8ref (x : ℕ) (hx : x < M) : ((r x) % 8 + x % 8) % 8 = 2 := by
    have he : (r x : ZMod 8) + (x : ZMod 8) = (n : ZMod 8) := by
      rw [refl 8 x h8M hx, sub_add_cancel]
    rw [← Nat.cast_add] at he
    rw [← Nat.add_mod, ← hn8]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 he
  have unitAt (p x : ℕ) (hp : p ∈ P) (hp2 : p ≠ 2) (hx : x ∈ Ω) :
      (x : ZMod p) ≠ 0 := by
    have hd : p ∣ M := by simpa [s, hp2] using hsM p hp
    have hc := (Finset.mem_filter.mp hx).2.of_dvd_right hd
    have hcx := (Nat.coprime_mul_iff_left.mp hc).1
    exact fun he => ((primeP p hp).coprime_iff_not_dvd.mp hcx.symm)
      ((ZMod.natCast_eq_zero_iff x p).mp he)
  let ell := fun p x : ℕ => (L p x : ZMod 2)
  let k := fun p : ℕ => (if p % 4 = 3 then 1 else 0 : ZMod 2)
  have ellOdd (p x : ℕ) (hp : p ∈ P) (hp2 : p ≠ 2) :
      ell p x = tb03Bit (x : ZMod p) + (if x % 4 = 3 then k p else 0) := by
    letI : Fact p.Prime := ⟨primeP p hp⟩
    have he (a : ℕ) : (↑(a % 2) : ZMod 2) = (a : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ (dvd_refl 2))
    change (L p x : ZMod 2) = _
    dsimp only [L]
    rw [if_neg hp2, he, Nat.cast_add]
    change ((bit x p : ℕ) : ZMod 2) + _ = _
    rw [tb03_cast_bit x]
    by_cases hp4 : p % 4 = 3 <;> by_cases hx4 : x % 4 = 3 <;> simp [k, hp4, hx4]
  have good (p x : ℕ) (hp : p ∈ P) (hp2 : p ≠ 2) (hpn : p ∣ n) (hx : x ∈ Ω) :
      ell p (r x) = ell p x + k p := by
    letI : Fact p.Prime := ⟨primeP p hp⟩
    have hxM := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hd : p ∣ M := by simpa [s, hp2] using hsM p hp
    have hr := refl p x hd hxM
    rw [(ZMod.natCast_eq_zero_iff n p).2 hpn, zero_sub] at hr
    have ho : x % 2 = 1 := by
      have hc := (Finset.mem_filter.mp hx).2.of_dvd_right
        ((by decide : 2 ∣ 8).trans h8M)
      have hnd := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1.symm
      rw [Nat.dvd_iff_mod_eq_zero] at hnd
      omega
    have h4 : r x % 4 = x % 4 := by
      have h := mod8ref x hxM
      omega
    have hb : tb03Bit (-1 : ZMod p) = k p := by
      have hh := FiniteField.isSquare_neg_one_iff (F := ZMod p)
      rw [ZMod.card] at hh
      by_cases h4p : p % 4 = 3 <;> simp [tb03Bit, k, hh, h4p]
    rw [ellOdd p (r x) hp hp2, ellOdd p x hp hp2, h4, hr,
      ← neg_one_mul, tb03_mul (neg_ne_zero.mpr one_ne_zero) (unitAt p x hp hp2 hx), hb]
    abel
  let Valid := fun (p a : ℕ) =>
    if p = 2 then a % 2 = 1
    else (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ≠ (n : ZMod p)
  have lift (a : ℕ → ℕ) (ha : ∀ p ∈ P, Valid p (a p)) :
      ∃ x ∈ Ω, ∀ p ∈ P, x % s p = a p % s p := by
    have hs : ∀ p ∈ P, s p ≠ 0 := by
      intro p hp
      by_cases h : p = 2
      · simp [s, h]
      · simpa [s, h] using (primeP p hp).ne_zero
    have pair : Set.Pairwise (↑P : Set ℕ) (fun p q => Nat.Coprime (s p) (s q)) := by
      intro p hp q hq hne
      have hpp := primeP p hp
      have hqq := primeP q hq
      by_cases h : p = 2
      · subst p
        have hh : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqq).2 hne
        simpa [s, hne.symm] using (show Nat.Coprime (2^3) q from hh.pow_left 3)
      · by_cases h' : q = 2
        · subst q
          have hh : Nat.Coprime p 2 := (Nat.coprime_primes hpp Nat.prime_two).2 h
          simpa [s, h] using (show Nat.Coprime p (2^3) from hh.pow_right 3)
        · simpa [s, h, h'] using (Nat.coprime_primes hpp hqq).2 hne
    let z := Nat.chineseRemainderOfFinset a s P hs pair
    let x : ℕ := z
    have hxM : x < M := hmprod ▸ Nat.chineseRemainderOfFinset_lt_prod a s hs pair
    have hxmod (p : ℕ) (hp : p ∈ P) : x % s p = a p % s p := z.property p hp
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxM, ?_⟩, hxmod⟩
    rw [← hmprod, Nat.coprime_prod_right_iff]
    intro p hp
    have hv := ha p hp
    by_cases hp2 : p = 2
    · subst p
      have hv2 : a 2 % 2 = 1 := by simpa [Valid] using hv
      have he : x % 8 = a 2 % 8 := hxmod 2 hp
      have hr8 := mod8ref x hxM
      have hc : Nat.Coprime 2 (x * r x) := by
        apply Nat.prime_two.coprime_iff_not_dvd.mpr
        intro hd
        rcases Nat.prime_two.dvd_mul.mp hd with h | h <;>
          rw [Nat.dvd_iff_mod_eq_zero] at h <;> omega
      simpa [s] using (show Nat.Coprime (2^3) (x * r x) from hc.pow_left 3).symm
    · letI : Fact p.Prime := ⟨primeP p hp⟩
      have hc : (x : ZMod p) = (a p : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simpa [s, hp2] using hxmod p hp)
      have hv' : (a p : ZMod p) ≠ 0 ∧ (a p : ZMod p) ≠ (n : ZMod p) := by
        simpa [Valid, hp2] using hv
      have hd : p ∣ M := by simpa [s, hp2] using hsM p hp
      have hr := refl p x hd hxM
      have hne : ((x * r x : ℕ) : ZMod p) ≠ 0 := by
        rw [Nat.cast_mul, hc, hr, hc]
        exact mul_ne_zero hv'.1 (sub_ne_zero.mpr hv'.2.symm)
      have hh := (primeP p hp).coprime_iff_not_dvd.mpr
        (fun h => hne ((ZMod.natCast_eq_zero_iff _ _).2 h))
      simpa [s, hp2] using hh.symm
  let a₀ := fun p : ℕ => if p = 2 then 1 else if n % p = 1 then 2 else 1
  have ha₀ (p : ℕ) (hp : p ∈ P) : Valid p (a₀ p) := by
    by_cases h : p = 2
    · subst p
      simp [Valid, a₀]
    · have hp3 := (primeP p hp).odd_iff.mp ((primeP p hp).odd_of_ne_two h)
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
      simp only [Valid, a₀, if_neg h]
      split <;> rename_i hh
      · constructor
        · change ((2 : ℕ) : ZMod p) ≠ 0
          rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, h2]
          decide
        · change ((2 : ℕ) : ZMod p) ≠ (n : ZMod p)
          rw [ne_eq, ZMod.natCast_eq_natCast_iff', h2, hh]
          decide
      · constructor
        · change ((1 : ℕ) : ZMod p) ≠ 0
          rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, h1]
          decide
        · change ((1 : ℕ) : ZMod p) ≠ (n : ZMod p)
          rw [ne_eq, ZMod.natCast_eq_natCast_iff', h1]
          exact Ne.symm hh
  have parity (A B : ℕ) : A % 2 = B % 2 ↔ (A : ZMod 2) = (B : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff' A B 2).symm
  constructor
  · rintro ⟨I, hI, b, _, h⟩
    let D := fun p x : ℕ =>
      (if p ∈ J then ell p (r x) else 0) - (if p ∈ I then ell p x else 0)
    have sumD (x : ℕ) (hx : x ∈ Ω) : ∑ p ∈ P, D p x = (b : ZMod 2) := by
      have he := (parity _ _).1 (h x hx)
      push_cast at he
      change (∑ p ∈ J, ell p (r x)) = (b : ZMod 2) + ∑ p ∈ I, ell p x at he
      have hsum (S : Finset ℕ) (hS : S ⊆ P) (f : ℕ → ZMod 2) :
          (∑ q ∈ P, if q ∈ S then f q else 0) = ∑ q ∈ S, f q := by
        calc
          _ = ∑ q ∈ S, (if q ∈ S then f q else 0) :=
            (Finset.sum_subset hS (fun q _ hq => if_neg hq)).symm
          _ = _ := Finset.sum_congr rfl fun q hq => if_pos hq
      dsimp only [D]
      rw [Finset.sum_sub_distrib, hsum J hJ, hsum I hI, he, add_sub_cancel_right]
    have cancel (p x y : ℕ) (hp : p ∈ P) (hx : x ∈ Ω) (hy : y ∈ Ω)
        (hrest : ∀ q ∈ P.erase p, D q x = D q y) : D p x = D p y := by
      have he := (sumD x hx).trans (sumD y hy).symm
      rw [← Finset.sum_erase_add P (fun q => D q x) hp,
        ← Finset.sum_erase_add P (fun q => D q y) hp,
        Finset.sum_congr rfl hrest] at he
      exact add_left_cancel he
    have localEq (p : ℕ) (hp : p ∈ P) (hp2 : p ≠ 2) :
        ∃ c : ZMod 2, ∀ z : ZMod p, z ≠ 0 → z ≠ (n : ZMod p) →
          (if p ∈ J then tb03Bit ((n : ZMod p) - z) else 0) -
            (if p ∈ I then tb03Bit z else 0) = c := by
      letI : Fact p.Prime := ⟨primeP p hp⟩
      obtain ⟨y, hy, hym⟩ := lift a₀ ha₀
      refine ⟨D p y, ?_⟩
      intro z hz hzn
      let a : ℕ → ℕ := fun q => if q = p then z.val else a₀ q
      have haoff (q : ℕ) (hqp : q ≠ p) : a q = a₀ q := if_neg hqp
      have ha (q : ℕ) (hq : q ∈ P) : Valid q (a q) := by
        by_cases he : q = p
        · subst q
          simpa [a, Valid, hp2, ZMod.natCast_zmod_val] using And.intro hz hzn
        · rw [haoff q he]
          exact ha₀ q hq
      obtain ⟨x, hx, hxm⟩ := lift a ha
      have hxM := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hyM := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hx8 : x % 8 = 1 := by
        simpa [s, haoff 2 hp2.symm, a₀] using hxm 2 h2P
      have hy8 : y % 8 = 1 := by simpa [s, a₀] using hym 2 h2P
      have hrx8 : r x % 8 = 1 := by
        have hh := mod8ref x hxM
        omega
      have hry8 : r y % 8 = 1 := by
        have hh := mod8ref y hyM
        omega
      have el (q u : ℕ) (hq : q ∈ P) (hq2 : q ≠ 2) (hu : u % 8 = 1) :
          ell q u = tb03Bit (u : ZMod q) := by
        have hu4 : u % 4 ≠ 3 := by omega
        rw [ellOdd q u hq hq2, if_neg hu4, add_zero]
      have hD := cancel p x y hp hx hy (by
        intro q hq
        obtain ⟨hqp, hqP⟩ := Finset.mem_erase.mp hq
        by_cases hq2 : q = 2
        · subst q
          simp [D, ell, L, hx8, hy8, hrx8, hry8]
        · have hcast : (x : ZMod q) = (y : ZMod q) := by
            apply (ZMod.natCast_eq_natCast_iff' _ _ _).2
            have hmod := hxm q hqP
            rw [haoff q hqp] at hmod
            simpa [s, hq2] using hmod.trans (hym q hqP).symm
          have hd : q ∣ M := by simpa [s, hq2] using hsM q hqP
          have hr : (r x : ZMod q) = (r y : ZMod q) := by rw [refl q x hd hxM, refl q y hd hyM, hcast]
          dsimp only [D]
          rw [el q x hqP hq2 hx8, el q y hqP hq2 hy8,
            el q (r x) hqP hq2 hrx8, el q (r y) hqP hq2 hry8, hcast, hr])
      have hzcast : (x : ZMod p) = z := by
        rw [← ZMod.natCast_zmod_val z]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simpa [s, hp2, a] using hxm p hp)
      have hd : p ∣ M := by simpa [s, hp2] using hsM p hp
      change (if p ∈ J then ell p (r x) else 0) -
        (if p ∈ I then ell p x else 0) = D p y at hD
      rw [el p x hp hp2 hx8, el p (r x) hp hp2 hrx8, refl p x hd hxM, hzcast] at hD
      exact hD
    have divides (p : ℕ) (hp : p ∈ J) (hp2 : p ≠ 2) : p ∣ n := by
      by_contra hnd
      have hpp := primeP p (hJ hp)
      have hp3 := hpp.odd_iff.mp (hpp.odd_of_ne_two hp2)
      have hp5 : 5 ≤ p := by
        by_contra hh
        have hcases : p = 3 ∨ p = 4 := by omega
        rcases hcases with rfl | rfl
        · exact hnd hn3
        · norm_num at hpp
      letI : Fact p.Prime := ⟨hpp⟩
      obtain ⟨c, hc⟩ := localEq p (hJ hp) hp2
      apply tb03_no_affine hp5 (t := (n : ZMod p))
        (fun he => hnd ((ZMod.natCast_eq_zero_iff n p).mp he)) (p ∈ I) c
      intro z hz hzn
      simpa only [if_pos hp] using hc z hz hzn
    have same (p : ℕ) (hp : p ∈ P) (hp2 : p ≠ 2) : p ∈ J ↔ p ∈ I := by
      have hpp := primeP p hp
      letI : Fact p.Prime := ⟨hpp⟩
      have hp3 := hpp.odd_iff.mp (hpp.odd_of_ne_two hp2)
      have hp5 (hnp : (n : ZMod p) ≠ 0) : 5 ≤ p := by
        by_contra hh
        have hcases : p = 3 ∨ p = 4 := by omega
        rcases hcases with rfl | rfl
        · exact hnp ((ZMod.natCast_eq_zero_iff n 3).2 hn3)
        · norm_num at hpp
      obtain ⟨c, hc⟩ := localEq p hp hp2
      constructor
      · intro hj
        by_contra hi
        have ht : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).2 (divides p hj hp2)
        apply tb03_nonconstant hp3 (0 : ZMod p) (Or.inl rfl) c
        intro z hz _
        have he := hc (-z) (neg_ne_zero.mpr hz) (by simpa [ht] using neg_ne_zero.mpr hz)
        simpa [hj, hi, ht] using he
      · intro hi
        by_contra hj
        have ht : (n : ZMod p) = 0 ∨ 5 ≤ p := by
          by_cases hh : (n : ZMod p) = 0
          · exact Or.inl hh
          · exact Or.inr (hp5 hh)
        apply tb03_nonconstant hp3 (n : ZMod p) ht (-c)
        intro z hz hzn
        have he := hc z hz hzn
        simp only [if_neg hj, if_pos hi, zero_sub] at he
        rw [← he, neg_neg]
    have hnot2 : 2 ∉ J := by
      intro hj
      obtain ⟨x, hx, hxm⟩ := lift a₀ ha₀
      let a : ℕ → ℕ := fun q => if q = 2 then 7 else a₀ q
      obtain ⟨y, hy, hym⟩ := lift a (by
        intro q hq
        by_cases he : q = 2
        · subst q
          simp [a, Valid]
        · simpa only [a, if_neg he] using ha₀ q hq)
      have hx8 : x % 8 = 1 := by simpa [s, a₀] using hxm 2 h2P
      have hy8 : y % 8 = 7 := by simpa [a, s] using hym 2 h2P
      have hrx : r x % 8 = 1 := by
        have hh := mod8ref x (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
        omega
      have hry : r y % 8 = 3 := by
        have hh := mod8ref y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
        omega
      have he := cancel 2 x y h2P hx hy (by
        intro q hq
        obtain ⟨hq2, hqP⟩ := Finset.mem_erase.mp hq
        by_cases hjq : q ∈ J
        · have hiq := (same q hqP hq2).1 hjq
          have hd := divides q hjq hq2
          simp only [D, if_pos hjq, if_pos hiq, good q x hqP hq2 hd hx,
            good q y hqP hq2 hd hy, add_sub_cancel_left]
        · have hiq := mt (same q hqP hq2).2 hjq
          simp [D, hjq, hiq])
      by_cases hi : 2 ∈ I <;> simp [D, ell, L, hj, hi, hx8, hy8, hrx, hry] at he
    intro p hp
    have hp2 : p ≠ 2 := fun he => hnot2 (he ▸ hp)
    exact ⟨(primeP p (hJ hp)).odd_of_ne_two hp2, divides p hp hp2⟩
  · intro h
    let B := ∑ p ∈ J, (if p % 4 = 3 then 1 else 0 : ℕ)
    refine ⟨J, hJ, B % 2, by omega, ?_⟩
    intro x hx
    apply (parity _ _).2
    push_cast
    change (∑ p ∈ J, ell p (r x)) = (↑(B % 2) : ZMod 2) + ∑ p ∈ J, ell p x
    have hb : (↑(B % 2) : ZMod 2) = ∑ p ∈ J, k p := by
      rw [(ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd B (dvd_refl 2))]
      dsimp only [B]
      push_cast
      exact Finset.sum_congr rfl fun p _ => by by_cases he : p % 4 = 3 <;> simp [k, he]
    rw [hb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hp2 : p ≠ 2 := by
      intro he
      have ho := (h p hp).1
      rw [he] at ho
      norm_num at ho
    rw [good p x (hJ hp) hp2 (h p hp).2 hx, add_comm]
