import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
namespace TerminalCrt

private def dot {n : ℕ} (a x : Fin n → ℤ) : ℤ := ∑ j, a j * x j

private theorem dot_congr {n : ℕ} {d : ℤ} {a x y : Fin n → ℤ}
    (h : ∀ j, d ∣ x j - y j) : d ∣ dot a x - dot a y := by
  rw [dot, dot, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h j) _

private theorem dvd_congr {d x y : ℤ} (h : d ∣ x-y) : d ∣ x ↔ d ∣ y := by
  constructor
  · intro hx
    convert dvd_sub hx h using 1; ring
  · intro hy
    convert dvd_add h hy using 1; ring

private theorem pow_dvd_congr {q k l : ℕ} {x y : ℤ} (hl : l ≤ k)
    (h : (q : ℤ)^k ∣ x-y) : (q : ℤ)^l ∣ x ↔ (q : ℤ)^l ∣ y :=
  dvd_congr ((pow_dvd_pow _ hl).trans h)

private def LocalValid {m n : ℕ} (d l : Fin m → Fin n → ℤ)
    (q k : ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ i, ¬ (q : ℤ)^k ∣ dot (d i) x ∧
    ∀ b < k, (q : ℤ)^b ∣ dot (d i) x → (q : ℤ)^b ∣ dot (l i) x

private theorem LocalValid.congr {m n q k : ℕ} {d l : Fin m → Fin n → ℤ}
    {x y : Fin n → ℤ} (hy : LocalValid d l q k y)
    (h : ∀ j, (q : ℤ)^k ∣ x j - y j) : LocalValid d l q k x := by
  intro i
  refine ⟨fun hi => (hy i).1 ((dvd_congr (dot_congr h)).1 hi), ?_⟩
  intro b hb hd
  exact (pow_dvd_congr hb.le (dot_congr h)).2
    ((hy i).2 b hb ((pow_dvd_congr hb.le (dot_congr h)).1 hd))

private theorem LocalValid.of_orders {m n q k : ℕ} {d l : Fin m → Fin n → ℤ}
    {x : Fin n → ℤ} (ed el : Fin m → ℕ)
    (hd : ∀ i, ed i < k ∧ (q : ℤ)^ed i ∣ dot (d i) x ∧
      ¬ (q : ℤ)^(ed i+1) ∣ dot (d i) x)
    (hl : ∀ i, ed i ≤ el i ∧ (q : ℤ)^el i ∣ dot (l i) x) :
    LocalValid d l q k x := by
  intro i
  refine ⟨fun h => (hd i).2.2 ((pow_dvd_pow _ (hd i).1).trans h), ?_⟩
  intro b _ hb
  have hbd : b ≤ ed i := by
    by_contra! hh
    exact (hd i).2.2 ((pow_dvd_pow _ hh).trans hb)
  exact (pow_dvd_pow _ (hbd.trans (hl i).1)).trans (hl i).2

private theorem dot_bound {n B C : ℕ} {a x : Fin n → ℤ}
    (ha : ∀ j, (a j).natAbs ≤ B) (hx : ∀ j, (x j).natAbs ≤ C) :
    (dot a x).natAbs ≤ n * B * C := by
  calc
    (dot a x).natAbs ≤ ∑ j, (a j * x j).natAbs := Int.natAbs_sum_le ..
    _ ≤ ∑ _j : Fin n, B * C := by
      exact Finset.sum_le_sum fun j _ => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ha j) (hx j)
    _ = _ := by simp [Nat.mul_assoc]

private def cut {n : ℕ} (s : ℕ) (x : Fin n → ℤ) (j : Fin n) : ℤ :=
  if j.val < s then x j else 0

private def fits {n : ℕ} (s q k : ℕ) (x z : Fin n → ℤ) : Prop :=
  ∀ j, j.val < s → (q : ℤ)^k ∣ x j - z j

private theorem cut_congr {n s : ℕ} {x y : Fin n → ℤ}
    (h : ∀ j, j.val < s → x j = y j) : cut s x = cut s y := by
  funext j
  by_cases hj : j.val < s
  · simp [cut, hj, h j hj]
  · simp [cut, hj]

private theorem dot_cut_eq {n s : ℕ} {a x : Fin n → ℤ}
    (h : ∀ j, s ≤ j.val → a j = 0) : dot a (cut s x) = dot a x := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < s
  · simp [cut, hj]
  · simp [cut, hj, h j (by omega)]

private theorem int_crt {Q : Finset ℕ} (hp : ∀ q ∈ Q, q.Prime)
    (e : ℕ → ℕ) (r : ℕ → ℤ) (a : ℤ) :
    ∃ x : ℤ, a ≤ x ∧ x < a + (↑(∏ q ∈ Q, q^e q) : ℤ) ∧
      ∀ q ∈ Q, (q : ℤ)^e q ∣ x - r q := by
  classical
  let b : ℕ → ℕ := fun q => ((r q - a) % ((q : ℤ)^e q)).toNat
  have hc : (Q : Set ℕ).Pairwise (fun i j => (i^e i).Coprime (j^e j)) := by
    intro i hi j hj hij
    exact ((hp i hi).coprime_iff_not_dvd.mpr
      (fun h => hij ((Nat.prime_dvd_prime_iff_eq (hp i hi) (hp j hj)).mp h)))|> Nat.Coprime.pow_left (e i) |> Nat.Coprime.pow_right (e j)
  have hm : ∀ q ∈ Q, q^e q ≠ 0 :=
    fun q hq => pow_ne_zero _ (hp q hq).ne_zero
  let z := Nat.chineseRemainderOfFinset b (fun q => q^e q) Q hm hc
  refine ⟨a + (z.val : ℤ), by omega, ?_, ?_⟩
  · have hz : z.val < ∏ q ∈ Q, q^e q :=
      Nat.chineseRemainderOfFinset_lt_prod b (fun q => q^e q) hm hc
    have hz' : (z.val : ℤ) < (↑(∏ q ∈ Q, q^e q) : ℤ) := by exact_mod_cast hz
    exact add_lt_add_right hz' a
  · intro q hq
    have hz := z.property q hq
    have hk : (q : ℤ)^e q ∣ (z.val : ℤ) - (b q : ℤ) := by
      exact Int.modEq_iff_dvd.mp (by exact_mod_cast hz.symm)
    have hb : (q : ℤ)^e q ∣ (b q : ℤ) - (r q - a) := by
      dsimp [b]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm q hq))]
      exact (Int.dvd_iff_emod_eq_zero.mpr (by simp))
    convert dvd_add hk hb using 1; ring

/-- Avoid a family of proper affine hyperplanes over a finite field larger than the family. -/
private theorem avoid {R : Type*} [Field R] [Fintype R] {m n : ℕ}
    (hm : m < Fintype.card R) (P : Fin m → Prop)
    (B : Fin m → Fin n → R) (a : Fin m → R)
    (hb : ∀ i, P i → ∃ j, B i j ≠ 0) :
    ∃ x : Fin n → R, ∀ i, P i → a i + ∑ j, B i j * x j ≠ 0 := by
  classical
  revert P B a
  induction n with
  | zero =>
    intro P B a hb
    refine ⟨Fin.elim0, fun i hi => ?_⟩
    obtain ⟨j, _⟩ := hb i hi
    exact Fin.elim0 j
  | succ n ih =>
    intro P B a hb
    have htail : ∀ i, P i ∧ B i 0 = 0 → ∃ j : Fin n, B i j.succ ≠ 0 := by
      intro i hi
      obtain ⟨j, hj⟩ := hb i hi.1
      refine Fin.cases ?_ (fun j h => ⟨j, h⟩) j hj
      exact fun h => (h hi.2).elim
    obtain ⟨y, hy⟩ :=
      ih (fun i => P i ∧ B i 0 = 0) (fun i j => B i j.succ) a htail
    let r (i : Fin m) := -(a i + ∑ j : Fin n, B i j.succ * y j) / B i 0
    have hcard : (Finset.univ.image r).card < Fintype.card R :=
      Finset.card_image_le.trans_lt (by simpa using hm)
    obtain ⟨t, ht⟩ : ∃ t : R, t ∉ Finset.univ.image r := by
      by_contra! h
      rw [Finset.eq_univ_of_forall h, Finset.card_univ] at hcard
      exact (lt_irrefl _) hcard
    refine ⟨Fin.cons t y, fun i hi => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    by_cases hz : B i 0 = 0
    · simpa [hz] using hy i ⟨hi, hz⟩
    · intro he
      apply ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)
      dsimp [r]
      apply (div_eq_iff hz).2
      rw [mul_comm t]
      linear_combination -he

private theorem zmod_sub_eq {q : ℕ} {x y : ℤ} :
    (x : ZMod q) = (y : ZMod q) ↔ (q : ℤ) ∣ x-y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]

private theorem int_dvd_from_powers {d l : ℤ} (hd : d ≠ 0)
    (h : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ d →
      ∀ b, (q : ℤ)^b ∣ d → (q : ℤ)^b ∣ l) : d ∣ l := by
  by_cases hl : l = 0
  · simp [hl]
  rw [← Int.natAbs_dvd_natAbs, ← Nat.factorization_prime_le_iff_dvd
    (by simpa) (by simpa)]
  intro q hq
  by_cases hqd : (q : ℤ) ∣ d
  · have hpow : q ^ d.natAbs.factorization q ∣ d.natAbs := by
      exact (hq.pow_dvd_iff_le_factorization (by simpa)).2 le_rfl
    have hlpow := h q hq hqd _ (by
      rw [← Int.natAbs_dvd_natAbs]
      simpa using hpow)
    exact (hq.pow_dvd_iff_le_factorization (by simpa)).1 (by
      rw [← Int.natAbs_dvd_natAbs] at hlpow
      simpa using hlpow)
  · rw [Nat.factorization_eq_zero_of_not_dvd (by
      exact fun h => hqd (Int.natAbs_dvd_natAbs.mp (by simpa using h)))]
    exact Nat.zero_le _

open Matrix

private theorem border_det {k : ℕ} (C : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (B : Matrix (Fin k) (Fin k) ℤ) (hB : B = C.submatrix Fin.succ Fin.succ)
    (h : B.det ≠ 0) :
    C.det = B.det * C 0 0 -
      ∑ i : Fin k, ((fun j => C 0 j.succ) ᵥ* B.adjugate) i * C i.succ 0 := by
  classical
  let b : Fin k → ℤ := (fun j => C 0 j.succ) ᵥ* B.adjugate
  let c : Fin (k+1) → ℤ := Fin.cons B.det (-b)
  let V := C.updateRow 0 (∑ i, c i • C i)
  have hb : ∀ j, (∑ i : Fin k, b i * B i j) = B.det * C 0 j.succ := by
    intro j
    have he : b ᵥ* B = B.det • (fun j : Fin k => C 0 j.succ) := by
      dsimp [b]
      rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
    exact congrFun he j
  have hv (j : Fin (k+1)) :
      V 0 j = B.det * C 0 j - ∑ i : Fin k, b i * C i.succ j := by
    simp [V, c, Fin.sum_univ_succ, Finset.sum_apply, sub_eq_add_neg]
  have hz (j : Fin k) : V 0 j.succ = 0 := by
    rw [hv, ← hb j]
    simp [hB]
  have hm : V.submatrix Fin.succ Fin.succ = B := by
    ext i j
    simp [V, hB]
  have hd : V.det = (B.det * C 0 0 - ∑ i : Fin k, b i * C i.succ 0) * B.det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    simp [hz, hm, hv]
  have he : V.det = B.det * C.det := by
    dsimp only [V]
    rw [det_updateRow_sum]
    rfl
  exact mul_left_cancel₀ h (by linear_combination hd - he)

private def minor {n f k : ℕ} (F : Fin f → Fin n → ℤ)
    (r : Fin k → Fin f) (c : Fin k → Fin n) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin k => F (r i) (c j))

private theorem minor_ne_injective {n f k : ℕ} {F : Fin f → Fin n → ℤ}
    {r : Fin k → Fin f} {c : Fin k → Fin n} (h : minor F r c ≠ 0) :
    Function.Injective r ∧ Function.Injective c := by
  constructor
  · intro i j hij
    by_contra hne
    apply h
    exact det_zero_of_row_eq hne (by funext l; exact congrArg (fun t => F t (c l)) hij)
  · intro i j hij
    by_contra hne
    apply h
    exact det_zero_of_column_eq hne (fun l => congrArg (F (r l)) hij)

private theorem minor_bound {n f k H : ℕ} {F : Fin f → Fin n → ℤ}
    (h : ∀ l (r : Fin l ↪ Fin f) (c : Fin l ↪ Fin n), (minor F r c).natAbs ≤ H)
    (r : Fin k → Fin f) (c : Fin k → Fin n) : (minor F r c).natAbs ≤ H := by
  by_cases hn : minor F r c = 0
  · simp [hn]
  · exact h k ⟨r, (minor_ne_injective hn).1⟩ ⟨c, (minor_ne_injective hn).2⟩

private def rowQ {n f : ℕ} (F : Fin f → Fin n → ℤ) (i : Fin f) (j : Fin n) : ℚ :=
  F i j

private def closure {n f m : ℕ} (F : Fin f → Fin n → ℤ)
    (ds ls : Fin m → Fin f) (i : Fin m) : Submodule ℚ (Fin n → ℚ) :=
  sInf {V | rowQ F (ds i) ∈ V ∧ ∀ j, rowQ F (ds j) ∈ V → rowQ F (ls j) ∈ V}

private theorem mem_closure {n f m : ℕ} {F : Fin f → Fin n → ℤ}
    {ds ls : Fin m → Fin f} {i : Fin m} {v : Fin n → ℚ} :
    v ∈ closure F ds ls i ↔ ∀ V : Submodule ℚ (Fin n → ℚ),
      rowQ F (ds i) ∈ V → (∀ j, rowQ F (ds j) ∈ V → rowQ F (ls j) ∈ V) → v ∈ V := by
  simp [closure, Submodule.mem_sInf, and_imp]

/-- A largest nonzero minor of the closure rows restricted to the unassigned columns. -/
private structure Projection {n f : ℕ} (F : Fin f → Fin n → ℤ)
    (V : Submodule ℚ (Fin n → ℚ)) (s : ℕ) where
  k : ℕ
  r : Fin k → Fin f
  c : Fin k → Fin n
  hr : ∀ i, rowQ F (r i) ∈ V
  hc : ∀ j, s ≤ (c j).val
  det_ne : minor F r c ≠ 0
  zero_tail : ∀ i, rowQ F i ∈ V → ∀ j, s ≤ j.val →
    minor F (Fin.cons i r) (Fin.cons j c) = 0

private theorem projection_exists {n f : ℕ} (F : Fin f → Fin n → ℤ)
    (V : Submodule ℚ (Fin n → ℚ)) (s : ℕ) : Nonempty (Projection F V s) := by
  classical
  let P (k : ℕ) := ∃ (r : Fin k → Fin f) (c : Fin k → Fin n),
    (∀ i, rowQ F (r i) ∈ V) ∧ (∀ j, s ≤ (c j).val) ∧ minor F r c ≠ 0
  have hzero : P 0 := ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, by rw [minor, Matrix.det_isEmpty]; decide⟩
  let k := Nat.findGreatest P f
  obtain ⟨r, c, hr, hc, hd⟩ := Nat.findGreatest_spec (Nat.zero_le f) hzero
  refine ⟨⟨k, r, c, hr, hc, hd, ?_⟩⟩
  intro i hi j hj
  by_contra hh
  have hle : k+1 ≤ f := by
    simpa using Fintype.card_le_of_injective _ (minor_ne_injective hh).1
  have hw : P (k+1) := ⟨Fin.cons i r, Fin.cons j c,
    fun a => Fin.cases hi hr a, fun a => Fin.cases hj hc a, hh⟩
  exact (Nat.not_succ_le_self k) (Nat.le_findGreatest hle hw)

private def Projection.g {n f s : ℕ} {F : Fin f → Fin n → ℤ}
    {V : Submodule ℚ (Fin n → ℚ)} (E : Projection F V s) (i : Fin f) (j : Fin n) : ℤ :=
  minor F (Fin.cons i E.r) (Fin.cons j E.c)

private def Projection.B {n f s : ℕ} {F : Fin f → Fin n → ℤ}
    {V : Submodule ℚ (Fin n → ℚ)} (E : Projection F V s) : Matrix (Fin E.k) (Fin E.k) ℤ :=
  Matrix.of fun i j => F (E.r i) (E.c j)

private def Projection.coeff {n f s : ℕ} {F : Fin f → Fin n → ℤ}
    {V : Submodule ℚ (Fin n → ℚ)} (E : Projection F V s) (i : Fin f) : Fin E.k → ℤ :=
  (fun j => F i (E.c j)) ᵥ* E.B.adjugate

private theorem Projection.elim {n f s : ℕ} {F : Fin f → Fin n → ℤ}
    {V : Submodule ℚ (Fin n → ℚ)} (E : Projection F V s) (i : Fin f) (j : Fin n) :
    E.g i j = E.B.det * F i j - ∑ t, E.coeff i t * F (E.r t) j := by
  let r : Fin (E.k+1) → Fin f := Fin.cons i E.r
  let c : Fin (E.k+1) → Fin n := Fin.cons j E.c
  let C : Matrix (Fin (E.k+1)) (Fin (E.k+1)) ℤ := Matrix.of fun a b => F (r a) (c b)
  have hC : E.B = C.submatrix Fin.succ Fin.succ := by
    ext a b
    simp [Projection.B, C, r, c]
  have h := border_det C E.B hC E.det_ne
  simpa only [Projection.g, Projection.coeff, minor, C, r, c, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ] using h

private theorem Projection.g_pivot {n f s : ℕ} {F : Fin f → Fin n → ℤ}
    {V : Submodule ℚ (Fin n → ℚ)} (E : Projection F V s) (i : Fin f) (j : Fin E.k) :
    E.g i (E.c j) = 0 := by
  exact det_zero_of_column_eq (Fin.succ_ne_zero j).symm (by intro a; rfl)

private theorem Projection.g_mem_iff {n f s : ℕ} {F : Fin f → Fin n → ℤ}
    {V : Submodule ℚ (Fin n → ℚ)} (E : Projection F V s) (i : Fin f) :
    (fun j => (E.g i j : ℚ)) ∈ V ↔ rowQ F i ∈ V := by
  classical
  have he : (fun j => (E.g i j : ℚ)) =
      (E.B.det : ℚ) • rowQ F i -
        ∑ t, (E.coeff i t : ℚ) • rowQ F (E.r t) := by
    funext j
    simp [E.elim, rowQ, Finset.sum_apply]
  have hs : (∑ t, (E.coeff i t : ℚ) • rowQ F (E.r t)) ∈ V :=
    V.sum_mem (fun t _ => V.smul_mem _ (E.hr t))
  rw [he, V.sub_mem_iff_left hs]
  exact V.smul_mem_iff (by exact_mod_cast E.det_ne)

private def Good {n f : ℕ} (F : Fin f → Fin n → ℤ) (q : ℕ) : Prop :=
  ∀ k (r : Fin k → Fin f) (c : Fin k → Fin n),
    minor F r c ≠ 0 → ¬ (q : ℤ) ∣ minor F r c

private theorem Good.entry {n f q : ℕ} {F : Fin f → Fin n → ℤ}
    (h : Good F q) {i j} (hne : F i j ≠ 0) : ¬ (q : ℤ) ∣ F i j := by
  simpa [minor, Matrix.det_fin_one] using (h 1 (fun _ => i) (fun _ => j)
    (by simpa [minor, Matrix.det_fin_one] using hne))

private theorem unit_intCast {q : ℕ} (hq : q.Prime) {d : ℤ}
    (hd : ¬ (q : ℤ) ∣ d) (e : ℕ) : IsUnit (d : ZMod (q^e)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one,
    Int.gcd_eq_natAbs_gcd_natAbs]
  rw [Nat.gcd_comm]
  simpa using
    (hq.coprime_pow_of_not_dvd (m := e) (a := d.natAbs)
      (fun h => hd (Int.natAbs_dvd_natAbs.mp (by simpa using h))))

private theorem pow_dvd_cancel {q e : ℕ} (hq : q.Prime) {d a : ℤ}
    (hd : ¬ (q : ℤ) ∣ d) (ha : (q : ℤ)^e ∣ d*a) : (q : ℤ)^e ∣ a := by
  have hh : ((d : ZMod (q^e)) * (a : ZMod (q^e))) = 0 := by
    rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast ha
  have hz : (a : ZMod (q^e)) = 0 := (unit_intCast hq hd e).mul_left_cancel
    (hh.trans (mul_zero _).symm)
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz
  exact_mod_cast this

private theorem dot_add {n : ℕ} (a x y : Fin n → ℤ) :
    dot a (fun j => x j + y j) = dot a x + dot a y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private theorem dot_smul {n : ℕ} (a x : Fin n → ℤ) (b : ℤ) :
    dot a (fun j => b * x j) = b * dot a x := by
  simp only [dot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem dot_elim {n f s : ℕ} {F : Fin f → Fin n → ℤ}
    {V : Submodule ℚ (Fin n → ℚ)} (E : Projection F V s) (i : Fin f)
    (x : Fin n → ℤ) :
    dot (E.g i) x = E.B.det * dot (F i) x -
      ∑ t, E.coeff i t * dot (F (E.r t)) x := by
  simp only [dot, E.elim, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [Finset.sum_comm]

private theorem Projection.solve_pivots {n f s q e : ℕ} {F : Fin f → Fin n → ℤ}
    {V : Submodule ℚ (Fin n → ℚ)} (E : Projection F V s)
    (hq : q.Prime) (hg : Good F q) (x : Fin n → ℤ) :
    ∃ y : Fin n → ℤ, (∀ j, j ∉ Set.range E.c → y j = x j) ∧
      ∀ t, (q : ℤ)^e ∣ dot (F (E.r t)) y := by
  classical
  let B := (Int.castRingHom (ZMod (q^e))).mapMatrix E.B
  have hB : IsUnit B.det := by
    change IsUnit (((Int.castRingHom _).mapMatrix E.B).det)
    rw [← RingHom.map_det]
    exact unit_intCast hq (hg E.k E.r E.c E.det_ne) e
  obtain ⟨b, hb⟩ := (Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det B).mpr hB)) (fun t => -(dot (F (E.r t)) x : ZMod (q^e)))
  let z (j : Fin n) : ℤ := ∑ t, if E.c t = j then (b t).cast else 0
  refine ⟨fun j => x j + z j, ?_, ?_⟩
  · intro j hj
    simp [z, show ∀ t, E.c t ≠ j from fun t ht => hj ⟨t, ht⟩]
  · intro t
    have hz : (dot (F (E.r t)) z : ZMod (q^e)) = (B *ᵥ b) t := by
      simp only [dot, z, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
      rw [Finset.sum_comm]
      simp [Matrix.mulVec, dotProduct, B, Projection.B]
    have he : (dot (F (E.r t)) (fun j => x j + z j) : ZMod (q^e)) = 0 := by
      rw [dot_add, Int.cast_add, hz, hb]
      simp
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 he

private theorem scale_of_proportional {n : ℕ} {a b : Fin n → ℤ} (j : Fin n)
    (h : ∃ t : ℚ, (fun u => (b u : ℚ)) = fun u => t * (a u : ℚ)) :
    ∀ u, a j * b u = b j * a u := by
  obtain ⟨t, ht⟩ := h
  intro u
  suffices (a j : ℚ) * b u = (b j : ℚ) * a u by exact_mod_cast this
  rw [congrFun ht j, congrFun ht u]
  ring

private theorem dot_scale {n : ℕ} {a b x : Fin n → ℤ} {c d : ℤ}
    (h : ∀ u, c * b u = d * a u) : c * dot b x = d * dot a x := by
  simp only [dot, Finset.mul_sum, ← mul_assoc, h]

private def resultant {n : ℕ} (d g : Fin n → ℤ) (t : Fin n) (j : Fin n) :=
  d t * g j - g t * d j

private theorem dot_resultant {n : ℕ} (d g x : Fin n → ℤ) (t : Fin n) :
    dot (resultant d g t) x = d t * dot g x - g t * dot d x := by
  simp [dot, resultant, Finset.mul_sum, Finset.sum_sub_distrib, sub_mul, mul_assoc]

/-- Extend a headSeg at a prime first encountered in a terminal denominator. -/
private theorem new_prime {n f m s q e : ℕ} {F : Fin f → Fin n → ℤ}
    {ds ls : Fin m → Fin f} (i : Fin m) (t : Fin n)
    (E : Projection F (closure F ds ls i) s)
    (x : Fin n → ℤ) (hq : q.Prime) (hqm : m < q) (hg : Good F q)
    (he : 0 < e) (ha : F (ds i) t ≠ 0)
    (hseed : ∀ j, s ≤ j.val → F (ds i) j = 0)
    (hprop : ∀ z : Fin n → ℚ, z ∈ closure F ds ls i →
      (∀ j, s ≤ j.val → z j = 0) → ∃ c : ℚ, z = fun j => c * rowQ F (ds i) j)
    (hne : ∀ k, ∃ j, F (ds k) j ≠ 0)
    (hd : (q : ℤ)^e ∣ dot (F (ds i)) x)
    (hd' : ¬ (q : ℤ)^(e+1) ∣ dot (F (ds i)) x)
    (hr : ∀ k, rowQ F (ds k) ∉ closure F ds ls i →
      (∀ j, s ≤ j.val → E.g (ds k) j = 0) →
      ¬ (q : ℤ) ∣ dot (resultant (F (ds i)) (E.g (ds k)) t) (cut s x)) :
    ∃ y : Fin n → ℤ, (∀ j, j.val < s → y j = x j) ∧
      LocalValid (F ∘ ds) (F ∘ ls) q (e+1) y := by
  classical
  let V := closure F ds ls i
  let D := F (ds i)
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcard : m < Fintype.card (ZMod q) := by rwa [ZMod.card]
  have htail {a : Fin n → ℤ} {y : Fin n → ℤ} (hy : ∀ j, j.val < s → y j = x j)
      (hb : ∀ j, s ≤ j.val → a j = 0) :
      dot a y = dot a x := by
    rw [← dot_cut_eq (x := y) hb, ← dot_cut_eq (x := x) hb, cut_congr hy]
  have hqpow : (q : ℤ) ∣ (q : ℤ)^e := by
    simpa using pow_dvd_pow (q : ℤ) (m := 1) he
  let g (k : Fin m) := E.g (ds k)
  let Tail (a : Fin n → ℤ) := ∃ j : Fin n, s ≤ j.val ∧ a j ≠ 0
  have off (k : Fin m) (hk : rowQ F (ds k) ∉ V) (hz : ¬ Tail (g k)) :
      ¬ (q : ℤ) ∣ dot (g k) x := by
    have hh : ∀ j, s ≤ j.val → g k j = 0 :=
      fun j hj => by by_contra h; exact hz ⟨j, hj, h⟩
    intro hgx
    apply hr k hk hh
    rw [dot_resultant, dot_cut_eq hh, dot_cut_eq hseed]
    exact dvd_sub (dvd_mul_of_dvd_right hgx _) (dvd_mul_of_dvd_right (hqpow.trans hd) _)
  let B (k : Fin m) (j : Fin n) : ZMod q :=
    if s ≤ j.val then (g k j : ZMod q) else 0
  obtain ⟨b, hb⟩ := avoid hcard
    (fun k => rowQ F (ds k) ∉ V ∧ Tail (g k)) B
    (fun k => (dot (g k) (cut s x) : ZMod q)) (by
      rintro k ⟨_, j, hj, hj'⟩
      exact ⟨j, by simpa [B, g, Projection.g, hj, ZMod.intCast_zmod_eq_zero_iff_dvd] using
        (hg (E.k+1) (Fin.cons (ds k) E.r) (Fin.cons j E.c) hj')⟩)
  -- Choose the free coordinates modulo q before solving the pivot equations modulo q^e.
  let x0 (j : Fin n) : ℤ := if j.val < s then x j else (b j).cast
  have hx0 (j : Fin n) (hj : j.val < s) : x0 j = x j := by simp [x0, hj]
  have off0 (k : Fin m) (hk : rowQ F (ds k) ∉ V) :
      ¬ (q : ℤ) ∣ dot (g k) x0 := by
    by_cases hh : Tail (g k)
    · have hsum : (dot (g k) x0 : ZMod q) =
          (dot (g k) (cut s x) : ZMod q) + ∑ j, B k j * b j := by
        simp only [dot, Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j.val < s
        · simp [hx0 j hj, cut, B, hj, show ¬ s ≤ j.val by omega]
        · simp [x0, cut, B, hj, show s ≤ j.val by omega]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hsum]
      exact hb k ⟨hk, hh⟩
    · rw [htail hx0 (fun j hj => by by_contra h; exact hh ⟨j, hj, h⟩)]
      exact off k hk hh
  obtain ⟨x1, hx1, hpiv⟩ := E.solve_pivots hq hg (e := e) x0
  have hx1' (j : Fin n) (hj : j.val < s) : x1 j = x j :=
    (hx1 j (by rintro ⟨r, rfl⟩; exact (not_lt_of_ge (E.hc r)) hj)).trans (hx0 j hj)
  have gsame (k : Fin m) : dot (g k) x1 = dot (g k) x0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ Set.range E.c
    · obtain ⟨r, rfl⟩ := hj
      change E.g (ds k) (E.c r) * x1 (E.c r) = E.g (ds k) (E.c r) * x0 (E.c r)
      simp [E.g_pivot]
    · rw [hx1 j hj]
  have inside1 (k : Fin f) (hk : rowQ F k ∈ V) : (q : ℤ)^e ∣ dot (F k) x1 := by
    have hgzero : (q : ℤ)^e ∣ dot (E.g k) x1 := by
      have hz : ∀ j, s ≤ j.val → E.g k j = 0 := E.zero_tail k hk
      have hmem := (E.g_mem_iff k).2 hk
      obtain ⟨c, hc⟩ := hprop _ hmem (fun j hj => by simp [hz j hj])
      have hsc := dot_scale (x := x1) (scale_of_proportional t ⟨c, hc⟩)
      apply pow_dvd_cancel hq (hg.entry ha)
      rw [hsc, htail hx1' hseed]
      exact dvd_mul_of_dvd_right hd _
    have hadd := dvd_add hgzero (Finset.dvd_sum (s := Finset.univ) fun u _ =>
      dvd_mul_of_dvd_right (hpiv u) (E.coeff k u))
    rw [dot_elim, sub_add_cancel] at hadd
    exact pow_dvd_cancel hq (hg E.k E.r E.c E.det_ne) hadd
  have outside1 (k : Fin m) (hk : rowQ F (ds k) ∉ V) :
      ¬ (q : ℤ) ∣ dot (F (ds k)) x1 := by
    intro h
    apply off0 k hk
    rw [← gsame, dot_elim]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (Finset.dvd_sum fun u _ =>
      dvd_mul_of_dvd_right (hqpow.trans (hpiv u)) _)
  -- The last digit keeps every denominator in the closure from exceeding exponent e.
  let dig (k : Fin m) := dot (F (ds k)) x1 / (q : ℤ)^e
  obtain ⟨b', hb'⟩ := avoid hcard
    (fun k => rowQ F (ds k) ∈ V ∧ Tail (F (ds k)))
    (fun k j => if s ≤ j.val then (F (ds k) j : ZMod q) else 0)
    (fun k => (dig k : ZMod q)) (by
      rintro k ⟨_, j, hj, hj'⟩
      exact ⟨j, by simpa [hj, ZMod.intCast_zmod_eq_zero_iff_dvd] using (hg.entry hj')⟩)
  let z (j : Fin n) := if s ≤ j.val then (b' j).cast else (0 : ℤ)
  let y (j : Fin n) := x1 j + (q : ℤ)^e * z j
  have hy (j : Fin n) (hj : j.val < s) : y j = x j := by
    simp [y, z, show ¬ s ≤ j.val by omega, hx1' j hj]
  have hchange (k : Fin f) : dot (F k) y = dot (F k) x1 + (q : ℤ)^e * dot (F k) z := by
    simp [y, dot_add, dot_smul]
  have hin (k : Fin f) (hk : rowQ F k ∈ V) : (q : ℤ)^e ∣ dot (F k) y := by
    rw [hchange]
    exact dvd_add (inside1 k hk) (dvd_mul_right ..)
  refine ⟨y, hy, fun k => ?_⟩
  change ¬ (q : ℤ)^(e+1) ∣ dot (F (ds k)) y ∧
    ∀ b < e+1, (q : ℤ)^b ∣ dot (F (ds k)) y → (q : ℤ)^b ∣ dot (F (ls k)) y
  by_cases hk : rowQ F (ds k) ∈ V
  · refine ⟨?_, fun b hb _ => (pow_dvd_pow _ (by omega : b ≤ e)).trans
        (hin (ls k) ((mem_closure.mp hk |> fun h => mem_closure.mpr
          (fun U hi hU => hU k (h U hi hU)))))⟩
    by_cases ht' : Tail (F (ds k))
    · have hnon : ¬ (q : ℤ) ∣ dig k + dot (F (ds k)) z := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add]
        have hs : (dot (F (ds k)) z : ZMod q) =
            ∑ j, (if s ≤ j.val then (F (ds k) j : ZMod q) else 0) * b' j := by
          simp only [dot, Int.cast_sum, Int.cast_mul]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : s ≤ j.val <;> simp [z, hj]
        rw [hs]
        exact hb' k ⟨hk, ht'⟩
      have heq : dot (F (ds k)) x1 = (q : ℤ)^e * dig k := by
        rw [mul_comm]
        exact (Int.ediv_mul_cancel (inside1 (ds k) hk)).symm
      rw [hchange, heq, ← mul_add, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by
        exact_mod_cast hq.ne_zero))]
      exact hnon
    · have hz : ∀ j, s ≤ j.val → F (ds k) j = 0 :=
        fun j hj => by by_contra h; exact ht' ⟨j, hj, h⟩
      obtain ⟨c, hc⟩ := hprop _ hk (fun j hj => by simp [rowQ, hz j hj])
      have hs := scale_of_proportional t (a := D) (b := F (ds k)) ⟨c, hc⟩
      have htne : F (ds k) t ≠ 0 := by
        intro hh
        obtain ⟨j, hj⟩ := hne k
        exact (mul_ne_zero ha hj) (by simpa [D, hh] using hs j)
      intro hh
      have hmul := dvd_mul_of_dvd_right hh (D t)
      rw [dot_scale hs, htail hy hseed] at hmul
      exact hd' (pow_dvd_cancel hq (hg.entry htne) hmul)
  · have hno : ¬ (q : ℤ) ∣ dot (F (ds k)) y := by
      rw [hchange]
      exact fun h => outside1 k hk ((dvd_congr (by
        rw [add_sub_cancel_left]
        exact dvd_mul_of_dvd_left hqpow _)).1 h)
    have hpow : (q : ℤ) ∣ (q : ℤ)^(e+1) := by
      simpa only [pow_one] using pow_dvd_pow (q : ℤ) (m := 1) (show 1 ≤ e+1 by omega)
    refine ⟨fun h => hno (hpow.trans h), ?_⟩
    intro b _ hb
    have : b = 0 := by
      by_contra! ht
      apply hno
      have hh : (q : ℤ) ∣ (q : ℤ)^b := by
        simpa using pow_dvd_pow (q : ℤ) (m := 1) (show 1 ≤ b by omega)
      exact hh.trans hb
    subst b
    simp

private theorem LocalValid.mono {m n q e E : ℕ} {d l : Fin m → Fin n → ℤ}
    {x : Fin n → ℤ} (hl : LocalValid d l q e x) (he : e ≤ E) :
    LocalValid d l q E x := by
  intro i
  refine ⟨fun h => (hl i).1 ((pow_dvd_pow _ he).trans h), ?_⟩
  intro b _ hb
  apply (hl i).2 b _ hb
  by_contra! hh
  exact (hl i).1 ((pow_dvd_pow _ hh).trans hb)

private theorem nat_pow_dvd_int {q b : ℕ} {a : ℤ} :
    q^b ∣ a.natAbs ↔ (q : ℤ)^b ∣ a := by
  rw [← Int.natAbs_dvd_natAbs]
  simp

private theorem powers_prod_dvd {Q : Finset ℕ} {d : ℕ} (e : ℕ → ℕ)
    (hp : ∀ q ∈ Q, q.Prime) (hd : ∀ q ∈ Q, q^e q ∣ d) :
    (∏ q ∈ Q, q^e q) ∣ d := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q Q hq ih =>
    rw [Finset.prod_insert hq]
    have hqP := hp q (Finset.mem_insert_self _ _)
    have hdQ := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hd q (Finset.mem_insert_self _ _)) hdQ
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    exact Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _
      ((Nat.coprime_primes hqP (hp j (Finset.mem_insert_of_mem hj))).2
        (fun h => hq (h ▸ hj))))

private theorem headSeg_bound {n s A : ℕ} {U : ℕ → ℕ} (hU : Monotone U)
    {x : Fin n → ℤ}
    (hx : ∀ j, j.val < s → (n*A*U j.val : ℕ) < x j ∧ x j ≤ (U (j.val+1) : ℤ))
    (j : Fin n) : (cut s x j).natAbs ≤ U s := by
  by_cases hj : j.val < s
  · have h := hx j hj
    rw [cut, ite_eq_left hj, ← Int.ofNat_le, Int.natAbs_of_nonneg (by omega)]
    exact h.2.trans (by exact_mod_cast hU (by omega : j.val+1 ≤ s))
  · simp [cut, hj]

private theorem dominant_dot {n s A : ℕ} {U : ℕ → ℕ} (hU : Monotone U)
    {x a : Fin n → ℤ}
    (hx : ∀ j, j.val < s → (n*A*U j.val : ℕ) < x j ∧ x j ≤ (U (j.val+1) : ℤ))
    (ha : ∀ j, (a j).natAbs ≤ A) (ht : ∀ j, s ≤ j.val → a j = 0)
    (hne : ∃ j, a j ≠ 0) : dot a (cut s x) ≠ 0 := by
  classical
  let C := Finset.univ.filter fun j => a j ≠ 0
  have hC : C.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, by simp [C, hj]⟩
  let k := C.max' hC
  have hk : a k ≠ 0 := (Finset.mem_filter.mp (C.max'_mem hC)).2
  have hks : k.val < s := by by_contra! h; exact hk (ht k h)
  have htail : ∀ (j : Fin n), k.val < j.val → a j = 0 := by
    intro j hj
    by_contra h
    have hle : j ≤ k := C.le_max' j (by simp [C, h])
    exact (not_le_of_gt hj) hle
  have hsum : dot a (cut s x) = a k * x k + dot a (cut k.val x) := by
    rw [dot, dot, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), cut, ite_eq_left hks]
    congr 1
    calc
      _ = ∑ j ∈ Finset.univ.erase k, a j * cut k.val x j := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : j.val < k.val
        · simp [cut, h, h.trans hks]
        · have hne : j ≠ k := (Finset.mem_erase.mp hj).1
          have hgt : k.val < j.val := by
            have hne' : j.val ≠ k.val := fun he => hne (Fin.ext he)
            omega
          simp [htail j hgt]
      _ = _ := by
        apply Finset.sum_subset (Finset.erase_subset _ _)
        intro j _ hj
        have hej : j = k := by simpa using hj
        subst j
        simp [cut]

  have hh := dot_bound ha (headSeg_bound hU (s := k.val) (fun j hj => hx j (hj.trans hks)))
  have hm : (a k * x k).natAbs > n*A*U k.val := by
    rw [Int.natAbs_mul]
    have hp : 1 ≤ (a k).natAbs := by omega
    have hp' : (n*A*U k.val) < (x k).natAbs := by
      have hh' := (hx k hks).1
      omega
    exact hp'.trans_le (by simpa using Nat.mul_le_mul_right (x k).natAbs hp)
  intro h
  rw [hsum] at h
  have heq : a k * x k = -(dot a (cut k.val x)) := by omega
  rw [heq, Int.natAbs_neg] at hm
  omega

private theorem prime_dvd_prod {ι : Type*} {q : ℕ} (hq : q.Prime)
    (C : Finset ι) (a : ι → ℕ) (h : q ∣ ∏ i ∈ C, a i) :
    ∃ i ∈ C, q ∣ a i := by
  classical
  induction C using Finset.induction_on with
  | empty => exact (hq.not_dvd_one (by simpa using h)).elim
  | insert i C hi ih =>
    rw [Finset.prod_insert hi] at h
    rcases hq.dvd_mul.1 h with h | h
    · exact ⟨i, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩

private theorem terminal_coordinates {n f m H A0 A K M : ℕ} (F : Fin f → Fin n → ℤ)
    (ds ls : Fin m → Fin f) (last : Fin m → Fin n) (S : Finset ℕ)
    (w : ℕ → Fin n → ℤ) (U : ℕ → ℕ)
    (hA : 0 < A) (hA0 : A0 ≤ A) (hA' : 2*H*A0 ≤ A)
    (hU0 : U 0 = 1) (hU : ∀ s, U (s+1) = 1 + n*A*U s + M*(n*A*U s)^(2*m+m^2))
    (hcoeff : ∀ i j, (F i j).natAbs ≤ A0)
    (hminor : ∀ l (r : Fin l ↪ Fin f) (c : Fin l ↪ Fin n), (minor F r c).natAbs ≤ H)
    (hS : ∀ q ∈ S, q.Prime) (hM : (∏ q ∈ S, q^K) ≤ M)
    (hgood : ∀ q, q.Prime → q ∉ S → m < q ∧ Good F q)
    (hlast : ∀ i, F (ds i) (last i) ≠ 0 ∧ ∀ j, last i < j → F (ds i) j = 0)
    (hprop : ∀ i (z : Fin n → ℚ), z ∈ closure F ds ls i →
      (∀ j, last i < j → z j = 0) → ∃ c : ℚ, z = fun j => c * rowQ F (ds i) j)
    (hw : ∀ q ∈ S, LocalValid (F ∘ ds) (F ∘ ls) q K (w q)) (hn : 0 < n) :
    ∃ x : Fin n → ℤ, (∀ j, 0 < x j) ∧ (∀ j k, j ≤ k → x j ≤ x k) ∧
      (∀ j, x j ≤ (U n : ℤ)) ∧ (∀ q ∈ S, ∀ j, (q : ℤ)^K ∣ x j - w q j) ∧
      ∀ i, dot (F (ds i)) x ∣ dot (F (ls i)) x := by
  classical
  let D := F ∘ ds
  let L := F ∘ ls
  let term (s : ℕ) (x : Fin n → ℤ) (i : Fin m) :=
    if (last i).val < s then (dot (D i) (cut s x)).natAbs else 1
  let P (s : ℕ) (x : Fin n → ℤ) := ∏ i, term s x i
  let E (i : Fin m) : Projection F (closure F ds ls i) ((last i).val+1) :=
    Classical.choice (projection_exists F _ _)
  let R (i j : Fin m) := resultant (D i) ((E i).g (ds j)) (last i)
  let Height (s : ℕ) (x : Fin n → ℤ) :=
    ∀ j, j.val < s → (n*A*U j.val : ℕ) < x j ∧ x j ≤ (U (j.val+1) : ℤ)
  have hu : Monotone U := monotone_nat_of_le_succ (by
    intro s
    rw [hU]
    have hna : 1 ≤ n*A := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hn.ne' hA.ne')
    have hh := Nat.mul_le_mul_right (U s) hna
    simp only [one_mul] at hh
    omega)
  have huPos (s : ℕ) : 0 < U s := by
    have := hu (Nat.zero_le s)
    omega
  have hSup (i : Fin m) (s : ℕ) (hi : (last i).val < s) :
      ∀ j, s ≤ j.val → D i j = 0 :=
    fun j hj => (hlast i).2 j (by exact hi.trans_le hj)
  have hD (i : Fin m) (j : Fin n) : (D i j).natAbs ≤ A :=
    (hcoeff _ _).trans hA0
  have hR (i j : Fin m) (u : Fin n) : (R i j u).natAbs ≤ A := by
    have hb (v : Fin n) : (((E i).g (ds j) v)).natAbs ≤ H := minor_bound hminor _ _
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_mul]
    have h₁ := Nat.mul_le_mul (hcoeff (ds i) (last i)) (hb u)
    have h₂ := Nat.mul_le_mul (hb (last i)) (hcoeff (ds i) u)
    calc
      _ ≤ A0*H + H*A0 := Nat.add_le_add h₁ h₂
      _ = 2*H*A0 := by ring
      _ ≤ A := hA'
  have hterm (s : ℕ) (x : Fin n → ℤ) (hx : Height s x) (i : Fin m) :
      term s x i ≠ 0 := by
    by_cases hi : (last i).val < s
    · simp only [term, ite_eq_left hi]
      have hh := dominant_dot hu hx (hD i) (hSup i s hi) ⟨last i, (hlast i).1⟩
      omega
    · simp [term, hi]
  have hP (s : ℕ) (x : Fin n → ℤ) (hx : Height s x) : P s x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hterm s x hx i
  have head_dot (s : ℕ) (x y : Fin n → ℤ) (i : Fin m) (hi : (last i).val < s)
      (h : ∀ j, j.val < s → x j = y j) : dot (D i) x = dot (D i) y := by
    rw [← dot_cut_eq (x := x) (hSup i s hi), ← dot_cut_eq (x := y) (hSup i s hi), cut_congr h]
  -- Each prime in an earlier denominator retains a local extension of the current headSeg.
  have invariant (s : ℕ) (hs : s ≤ n) :
      ∃ x : Fin n → ℤ, Height s x ∧
        (∀ q ∈ S, fits s q K x (w q)) ∧
        ∀ q ∈ (P s x).primeFactors, q ∉ S →
          ∃ y : Fin n → ℤ, fits s q ((P s x ^ 2).factorization q) x y ∧
            LocalValid D L q ((P s x ^ 2).factorization q) y := by
    induction s with
    | zero =>
      refine ⟨fun _ => 0, by simp [Height], by simp [fits], ?_⟩
      simp [P, term]
    | succ s ih =>
      obtain ⟨x, hx, hfixed, hprev⟩ := ih (by omega)
      let t : Fin n := ⟨s, by omega⟩
      let N := P s x
      let Y := n*A*U s
      have hY : 1 ≤ Y := Nat.one_le_iff_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero hn.ne' hA.ne') (huPos s).ne')
      -- Resultants cancel the current coordinate and identify the primes to avoid at this step.
      let Rval (ij : Fin m × Fin m) : ℕ :=
        if last ij.1 = t then max 1 (dot (R ij.1 ij.2) (cut s x)).natAbs else 1
      let B := ∏ ij, Rval ij
      have hN : N ≠ 0 := hP s x hx
      have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
        intro ij _
        by_cases hi : last ij.1 = t <;> simp [Rval, hi])
      have hNY : N ≤ Y^m := by
        simpa [N, P] using Finset.prod_le_pow_card Finset.univ (term s x) Y (by
          intro i _
          by_cases hi : (last i).val < s
          · simpa [term, hi, Y] using dot_bound (hD i) (headSeg_bound hu hx)
          · simpa [term, hi] using hY)
      have hBY : B ≤ Y^(m^2) := by
        simpa [B, pow_two] using Finset.prod_le_pow_card Finset.univ Rval Y (by
          intro ij _
          have hb := dot_bound (hR ij.1 ij.2) (headSeg_bound hu hx)
          by_cases hi : last ij.1 = t
          · simpa [Rval, hi, Y] using max_le hY hb
          · simpa [Rval, hi] using hY)
      let Q := S ∪ N.primeFactors ∪ B.primeFactors
      have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime := by
        rcases Finset.mem_union.mp hq with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact hS q h
          · exact Nat.prime_of_mem_primeFactors h
        · exact Nat.prime_of_mem_primeFactors h
      let onOld (q : ℕ) := q ∈ N.primeFactors ∧ q ∉ S
      let e (q : ℕ) := if q ∈ S then K else if q ∈ N.primeFactors then (N^2).factorization q else 1
      let z (q : ℕ) : Fin n → ℤ := if h : onOld q then (hprev q h.1 h.2).choose else 0
      have hz (q : ℕ) (hq : onOld q) :
          fits s q ((N^2).factorization q) x (z q) ∧
          LocalValid D L q ((N^2).factorization q) (z q) := by
        simpa [z, hq] using (hprev q hq.1 hq.2).choose_spec
      have hchoose (q : ℕ) (hqB : q ∈ B.primeFactors) (hqS : q ∉ S) :
          ∃ a : ℤ, ∀ i, last i = t →
            ¬ (q : ℤ) ∣ dot (D i) (cut s x) + D i t * a := by
        have hp := Nat.prime_of_mem_primeFactors hqB
        have : Fact q.Prime := ⟨hp⟩
        have : NeZero q := ⟨hp.ne_zero⟩
        obtain ⟨v, hv⟩ := avoid (R := ZMod q) (n := 1)
          (by simpa [ZMod.card] using (hgood q hp hqS).1) (fun i => last i = t)
          (fun i _ => (D i t : ZMod q)) (fun i => (dot (D i) (cut s x) : ZMod q))
          (by
            intro i hi
            have hne : D i t ≠ 0 := hi ▸ (hlast i).1
            exact ⟨0, by simpa [D, ZMod.intCast_zmod_eq_zero_iff_dvd] using
              ((hgood q hp hqS).2.entry hne)⟩)
        refine ⟨(v 0).cast, fun i hi => ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using hv i hi
      let r (q : ℕ) : ℤ := if q ∈ S then w q t else if q ∈ N.primeFactors then z q t
        else if h : q ∈ B.primeFactors ∧ q ∉ S then (hchoose q h.1 h.2).choose else 0
      have hMod : (∏ q ∈ Q, q^e q) ≤ M * Y^(2*m+m^2) := by
        let G := ∏ q ∈ S, q^K
        have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS q hq).ne_zero
        have hdvd : (∏ q ∈ Q, q^e q) ∣ G * N^2 * B := by
          apply powers_prod_dvd e hQ
          intro q hq
          by_cases hqS : q ∈ S
          · simp only [e, hqS, ite_true]
            exact ((Finset.dvd_prod_of_mem (fun q => q^K) hqS).trans
              (dvd_mul_right G (N^2))).trans (dvd_mul_right _ B)
          · by_cases hqN : q ∈ N.primeFactors
            · have hd := ((hQ q hq).pow_dvd_iff_le_factorization (pow_ne_zero 2 hN)).2 le_rfl
              simpa only [e, ite_eq_right hqS, ite_eq_left hqN] using (hd.trans (dvd_mul_left (N^2) G)).trans (dvd_mul_right _ B)
            · have hb : q ∈ B.primeFactors := by simpa [Q, hqS, hqN] using hq
              simpa only [e, ite_eq_right hqS, ite_eq_right hqN, pow_one] using (Nat.dvd_of_mem_primeFactors hb).trans (dvd_mul_left B (G*N^2))
        calc
          _ ≤ G * N^2 * B := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hG (pow_ne_zero _ hN)) hB)) hdvd
          _ ≤ M * (Y^m)^2 * Y^(m^2) := Nat.mul_le_mul
              (Nat.mul_le_mul hM (Nat.pow_le_pow_left hNY 2)) hBY
          _ = _ := by rw [← pow_mul, mul_assoc, ← pow_add, mul_comm m 2]
      obtain ⟨a, ha, ha', hcrt⟩ := int_crt hQ e r ((Y : ℤ)+1)
      let x' := Function.update x t a
      have hsame (j : Fin n) (hj : j.val < s) : x' j = x j := by
        exact Function.update_of_ne (fun h => by subst j; exact (lt_irrefl s) hj) _ _
      have ht' : x' t = a := by simp [x']
      have hsplit (j : Fin n) (hj : j.val < s+1) : j = t ∨ j.val < s := by
        by_cases h : j.val < s
        · exact Or.inr h
        · exact Or.inl (Fin.ext (by dsimp [t]; omega))
      have hx' : Height (s+1) x' := by
        intro j hj
        rcases hsplit j hj with rfl | hj
        · rw [ht']
          change (Y : ℤ) < a ∧ a ≤ (U (s+1) : ℤ)
          refine ⟨by omega, ?_⟩
          have hm : ((∏ q ∈ Q, q ^ e q) : ℕ) ≤ M*Y^(2*m+m^2) := hMod
          have hm' : (↑(∏ q ∈ Q, q ^ e q) : ℤ) ≤ (↑(M*Y^(2*m+m^2)) : ℤ) := by exact_mod_cast hm
          have hUb : U (s+1) = 1 + Y + M*Y^(2*m+m^2) := hU s
          rw [hUb, Nat.cast_add, Nat.cast_add, Nat.cast_one]
          rw [add_comm (1 : ℤ) (Y : ℤ)]
          exact ha'.le.trans (add_le_add_right hm' ((Y : ℤ)+1))
        · rw [hsame j hj]
          exact hx j hj
      refine ⟨x', hx', ?_, ?_⟩
      · intro q hq j hj
        rcases hsplit j hj with rfl | hj
        · have hh := hcrt q (show q ∈ Q by simp [Q, hq])
          simpa [ht', e, r, hq] using hh
        · rw [hsame j hj]
          exact hfixed q hq j hj
      · let N' := P (s+1) x'
        have hN' : N' ≠ 0 := hP _ _ hx'
        have sameTerm (i : Fin m) (hi : (last i).val < s) : term s x i = term (s+1) x' i := by
          have hi' : (last i).val < s+1 := by omega
          simp only [term, ite_eq_left hi, ite_eq_left hi', dot_cut_eq (hSup i s hi),
            dot_cut_eq (hSup i (s+1) hi')]
          rw [head_dot s x' x i hi hsame]
        have hNdiv : N ∣ N' := by
          apply Finset.prod_dvd_prod_of_dvd
          intro i _
          by_cases hi : (last i).val < s
          · rw [sameTerm i hi]
          · simp [term, hi]
        intro q hq hqS
        have hp := Nat.prime_of_mem_primeFactors hq
        by_cases hqN : q ∈ N.primeFactors
        · let y := Function.update (z q) t a
          have hh := hz q ⟨hqN, hqS⟩
          have hcrt' : (q : ℤ)^((N^2).factorization q) ∣ a - z q t := by
            have hh' := hcrt q (show q ∈ Q by simp [Q, hqN])
            simpa only [e, r, ite_eq_right hqS, ite_eq_left hqN] using hh'
          have hv : LocalValid D L q ((N^2).factorization q) y := by
            apply hh.2.congr
            intro j
            by_cases hj : j = t
            · subst j
              simpa [y] using hcrt'
            · simp [y, Function.update_of_ne hj]
          let y' (j : Fin n) := if j.val < s+1 then x' j else y j
          have hy' : LocalValid D L q ((N^2).factorization q) y' := by
            apply hv.congr
            intro j
            by_cases hj : j.val < s+1
            · rcases hsplit j hj with rfl | hj'
              · change (q : ℤ)^((N^2).factorization q) ∣ (if t.val < s+1 then x' t else y t) - y t
                rw [ite_eq_left hj, ht']
                simp [y]
              · change (q : ℤ)^((N^2).factorization q) ∣ (if j.val < s+1 then x' j else y j) - y j
                rw [ite_eq_left hj, hsame j hj']
                exact (by
                  simpa only [y, Function.update_of_ne
                    (show j ≠ t by intro h; subst j; exact (lt_irrefl s) hj')] using hh.1 j hj')
            · change (q : ℤ)^((N^2).factorization q) ∣ (if j.val < s+1 then x' j else y j) - y j
              rw [ite_eq_right hj, sub_self]
              exact dvd_zero _
          refine ⟨y', fun j hj => by
            change (q : ℤ)^((N'^2).factorization q) ∣ x' j - (if j.val < s+1 then x' j else y j)
            rw [ite_eq_left hj, sub_self]
            exact dvd_zero _, hy'.mono ?_⟩
          exact (Nat.factorization_le_iff_dvd (pow_ne_zero _ hN) (pow_ne_zero _ hN')).2
            (pow_dvd_pow_of_dvd hNdiv _) q
        · obtain ⟨i, _, hdi⟩ := prime_dvd_prod hp Finset.univ (term (s+1) x') (Nat.dvd_of_mem_primeFactors hq)
          have hi : last i = t := by
            have hs' : (last i).val < s+1 := by
              by_contra h
              exact hp.not_dvd_one (by simpa [term, h] using hdi)
            have hnot : ¬ (last i).val < s := fun h => hqN (hp.mem_primeFactors
              ((by rwa [sameTerm i h] : q ∣ term s x i).trans
                (Finset.dvd_prod_of_mem (term s x) (Finset.mem_univ i))) hN)
            exact Fin.ext (by dsimp [t]; omega)
          have hdi' : q ∣ (dot (D i) x').natAbs := by
            simpa [term, hi, t, dot_cut_eq (hSup i (s+1) (by simp [hi, t]))] using hdi
          have hnum : (dot (D i) x').natAbs ≠ 0 := by
            simpa [term, hi, t, dot_cut_eq (hSup i (s+1) (by simp [hi, t]))] using
              hterm (s+1) x' hx' i
          let b := (dot (D i) x').natAbs.factorization q
          have hb : 0 < b := hp.factorization_pos_of_dvd hnum hdi'
          have hpos := (hp.pow_dvd_iff_le_factorization hnum (k := b)).2 le_rfl
          have hneg := Nat.pow_succ_factorization_not_dvd hnum hp
          have hlinear : dot (D i) x' = dot (D i) (cut s x) + D i t * a := by
            rw [← dot_cut_eq (x := x') (hSup i (s+1) (by simp [hi, t]))]
            have hvector : cut (s+1) x' = fun j => cut s x j + if j = t then a else 0 := by
              funext j
              by_cases hj : j.val < s+1
              · rcases hsplit j hj with rfl | hj'
                · simp [cut, t, x']
                · have hne : j ≠ t := by intro h; subst j; exact (lt_irrefl s) hj'
                  simp [cut, hj, hj', hsame j hj', hne]
              · have hne : j ≠ t := by intro h; subst j; exact hj (Nat.lt_succ_self _)
                simp [cut, hj, show ¬ j.val < s by omega, hne]
            rw [hvector, dot_add]
            simp [dot]
          have hqB : q ∉ B.primeFactors := by
            intro h
            have hh := hcrt q (show q ∈ Q by simp [Q, h])
            have hv : (q : ℤ) ∣ a - (hchoose q h hqS).choose := by
              simpa only [e, r, ite_eq_right hqS, ite_eq_right hqN, dite_eq_left (And.intro h hqS), pow_one] using hh
            have hdiff : (q : ℤ) ∣ (dot (D i) (cut s x) + D i t * a) -
                (dot (D i) (cut s x) + D i t * (hchoose q h hqS).choose) := by
              convert dvd_mul_of_dvd_right hv (D i t) using 1
              ring
            apply (hchoose q h hqS).choose_spec i hi
            exact (dvd_congr hdiff).1 (by rw [← hlinear]; exact Int.natAbs_dvd_natAbs.mp (by simpa using hdi'))
          have hr (j : Fin m) (hj : rowQ F (ds j) ∉ closure F ds ls i)
              (hzero : ∀ u, (last i).val+1 ≤ u.val → (E i).g (ds j) u = 0) :
              ¬ (q : ℤ) ∣ dot (R i j) (cut ((last i).val+1) x') := by
            have htail : ∀ u, s ≤ u.val → R i j u = 0 := by
              intro u hu'
              by_cases hut : u = t
              · subst u
                simp [R, resultant, hi, mul_comm]
              · have hh : s+1 ≤ u.val := by
                  have hne : u.val ≠ s := fun h => hut (Fin.ext h)
                  omega
                have hg' := hzero u (by simpa [hi, t] using hh)
                have hd' := hSup i (s+1) (by simp [hi, t]) u hh
                simp [R, resultant, hg', hd']
            have hne : ∃ u, R i j u ≠ 0 := by
              by_contra! h
              apply hj
              apply ((E i).g_mem_iff (ds j)).1
              have hEq : (fun u => ((E i).g (ds j) u : ℚ)) =
                  (((E i).g (ds j) (last i) : ℚ) / (D i (last i) : ℚ)) • rowQ F (ds i) := by
                funext u
                change ((E i).g (ds j) u : ℚ) =
                  ((E i).g (ds j) (last i) : ℚ) / (D i (last i) : ℚ) * (D i u : ℚ)
                have hnz : (D i (last i) : ℚ) ≠ 0 := by exact_mod_cast (hlast i).1
                have hh : (D i (last i) : ℚ) * (E i).g (ds j) u =
                    ((E i).g (ds j) (last i) : ℚ) * D i u := by
                  exact_mod_cast sub_eq_zero.mp (h u)
                field_simp
                linear_combination hh
              rw [hEq]
              exact Submodule.smul_mem _ _ (mem_closure.mpr fun _ h _ => h)
            have hd0 := dominant_dot hu hx (hR i j) htail hne
            have hcut : dot (R i j) (cut ((last i).val+1) x') = dot (R i j) (cut s x) := by
              rw [dot_cut_eq (x := x') (show ∀ u, (last i).val+1 ≤ u.val → R i j u = 0 from
                fun u hu' => htail u (by simpa [hi, t] using (Nat.le_succ s).trans (by simpa [hi, t] using hu'))),
                ← dot_cut_eq (x := x') htail, cut_congr hsame]
            rw [hcut]
            intro hh
            apply hqB
            apply hp.mem_primeFactors _ hB
            have ha' : q ∣ (dot (R i j) (cut s x)).natAbs :=
              by simpa using (Int.natAbs_dvd_natAbs.mpr hh)
            have hle : 1 ≤ (dot (R i j) (cut s x)).natAbs := by omega
            have hv : Rval (i,j) = (dot (R i j) (cut s x)).natAbs := by
              simp [Rval, hi, max_eq_right hle]
            exact (hv ▸ ha').trans (Finset.dvd_prod_of_mem Rval (Finset.mem_univ (i,j)))
          obtain ⟨y, hy, hv⟩ := new_prime i (last i) (E i) x' hp
            (hgood q hp hqS).1 (hgood q hp hqS).2 hb (hlast i).1
            (hSup i _ (Nat.lt_succ_self _))
            (fun z hz hh => hprop i z hz (fun u hu' => hh u hu'))
            (fun j => ⟨last j, (hlast j).1⟩)
            (nat_pow_dvd_int.1 hpos) (fun h => hneg (nat_pow_dvd_int.2 h)) hr
          have hdvd : (dot (D i) x').natAbs ∣ N' := by
            have he' : term (s+1) x' i = (dot (D i) x').natAbs := by
              simp [term, hi, t, dot_cut_eq (hSup i (s+1) (by simp [hi, t]))]
            rw [← he']
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
          have hle : b+1 ≤ (N'^2).factorization q := by
            rw [Nat.factorization_pow]
            have hh := (Nat.factorization_le_iff_dvd hnum hN').2 hdvd q
            simp only [Finsupp.smul_apply, nsmul_eq_mul]
            change b ≤ N'.factorization q at hh
            omega
          refine ⟨y, ?_, hv.mono hle⟩
          intro j hj
          rw [hy j (by simpa [hi, t] using hj), sub_self]
          exact dvd_zero _
  obtain ⟨x, hx, hfixed, hlocal⟩ := invariant n le_rfl
  have hpos (j : Fin n) : 0 < x j := by
    have hh := (hx j j.isLt).1
    omega
  have hbound (j : Fin n) : x j ≤ (U n : ℤ) :=
    (hx j j.isLt).2.trans (by exact_mod_cast hu (Nat.succ_le_of_lt j.isLt))
  refine ⟨x, hpos, ?_, hbound, fun q hq j => hfixed q hq j j.isLt, ?_⟩
  · intro j k hjk
    rcases lt_or_eq_of_le hjk with hjk | rfl
    · have h₁ := (hx k k.isLt).1
      have h₂ := (hx j j.isLt).2
      have h₃ : (U (j.val+1) : ℤ) ≤ (U k.val : ℤ) := by exact_mod_cast hu hjk
      have h₄ : U k.val ≤ n*A*U k.val := by
        nth_rw 1 [← one_mul (U k.val)]
        exact Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hn.ne' hA.ne'))
      omega
    · rfl
  · intro i
    have hcut (a : Fin n → ℤ) : dot a (cut n x) = dot a x :=
      dot_cut_eq (fun j hj => (j.isLt.not_ge hj).elim)
    have hDN : (dot (D i) x).natAbs ∣ P n x := by
      have ht : term n x i = (dot (D i) x).natAbs := by simp [term, (last i).isLt, hcut]
      rw [← ht]
      exact Finset.dvd_prod_of_mem (term n x) (Finset.mem_univ i)
    have hd : dot (D i) x ≠ 0 := by
      rw [← hcut]
      exact dominant_dot hu hx (hD i) (hSup i _ (last i).isLt) ⟨last i, (hlast i).1⟩
    apply int_dvd_from_powers hd
    intro q hp hq b hb
    by_cases h : q ∈ S
    · have hv := (hw q h).congr (fun j => hfixed q h j j.isLt)
      exact (hv i).2 b (by
        by_contra! he
        exact (hv i).1 ((pow_dvd_pow _ he).trans hb)) hb
    · have hmem : q ∈ (P n x).primeFactors := hp.mem_primeFactors
        (((show q ∣ (dot (D i) x).natAbs by simpa using Int.natAbs_dvd_natAbs.mpr hq)).trans hDN) (hP n x hx)
      obtain ⟨y, hy, hv⟩ := hlocal q hmem h
      have hh := hv.congr (fun j => hy j j.isLt)
      exact (hh i).2 b (by
        by_contra! he
        exact (hh i).1 ((pow_dvd_pow _ he).trans hb)) hb

private theorem recover_velocities {n A U p K : ℕ} (F : Fin 19 → Fin n → ℤ)
    (x z : Fin n → ℤ) (ords : Fin 19 → ℕ) (a : ℕ)
    (hp : p.Prime) (hx : ∀ j, 0 < x j ∧ x j ≤ (U : ℤ))
    (hb : ∀ i j, (F i j).natAbs ≤ A)
    (hv : (∀ i, 0 < dot (F i) x) ∧ Function.Injective (fun i => dot (F i) x))
    (hcrt : ∀ j, (p : ℤ)^K ∣ x j - z j)
    (ho : ∀ i, ords i < K ∧ ((p : ℤ)^ords i ∣ dot (F i) z) ∧
      ¬ ((p : ℤ)^(ords i+1) ∣ dot (F i) z))
    (hg : ∀ i, if i.val < 8 then a < ords i else ords i = a) :
    ∃ out : Fin 19 → ℕ, Function.Injective out ∧
      ∀ i, 0 < out i ∧ out i ≤ n*A*U ∧
        dot (F i) x = (p : ℤ)^a * (out i : ℤ) ∧ (p ∣ out i ↔ i.val < 8) := by
  have hOrd (i : Fin 19) :
      ((p : ℤ)^ords i ∣ dot (F i) x) ∧ ¬ ((p : ℤ)^(ords i+1) ∣ dot (F i) x) :=
    ⟨(pow_dvd_congr (ho i).1.le (dot_congr hcrt)).2 (ho i).2.1,
      fun h => (ho i).2.2 ((pow_dvd_congr (ho i).1 (dot_congr hcrt)).1 h)⟩
  have ha (i : Fin 19) : a ≤ ords i := by
    have h := hg i
    split at h <;> omega
  have hD (i : Fin 19) : (p : ℤ)^a ∣ dot (F i) x :=
    (pow_dvd_pow _ (ha i)).trans (hOrd i).1
  let c (i : Fin 19) := dot (F i) x / (p : ℤ)^a
  have heq (i : Fin 19) : dot (F i) x = (p : ℤ)^a * c i := by
    rw [mul_comm]
    exact (Int.ediv_mul_cancel (hD i)).symm
  have hpp : 0 < (p : ℤ)^a := pow_pos (by exact_mod_cast hp.pos) _
  have hc (i : Fin 19) : 0 < c i := by
    have h := hv.1 i
    rw [heq] at h
    exact pos_of_mul_pos_right h hpp.le
  let out (i : Fin 19) := (c i).toNat
  have hout (i : Fin 19) : (out i : ℤ) = c i := Int.toNat_of_nonneg (hc i).le
  refine ⟨out, fun i j h => hv.2 ?_, ?_⟩
  · change dot (F i) x = dot (F j) x
    rw [heq i, heq j, ← hout i, ← hout j, h]
  · intro i
    refine ⟨by have := hc i; have := hout i; omega, ?_, (heq i).trans (by rw [hout]), ?_⟩
    · have hdot := dot_bound (hb i) (fun j => show (x j).natAbs ≤ U by
          have h := hx j
          omega)
      have hle : c i ≤ dot (F i) x := by
        rw [heq i]
        conv_lhs => rw [← one_mul (c i)]
        exact mul_le_mul_of_nonneg_right (by omega) (hc i).le
      have : dot (F i) x ≤ (dot (F i) x).natAbs := Int.le_natAbs
      have := hout i
      omega
    · rw [← Int.natCast_dvd_natCast, hout]
      have hiff : (p : ℤ) ∣ c i ↔ (p : ℤ)^(a+1) ∣ dot (F i) x := by
        rw [heq i, pow_succ, mul_dvd_mul_iff_left hpp.ne']
      rw [hiff]
      by_cases hi : i.val < 8
      · have hh : a < ords i := by simpa [hi] using hg i
        simp [hi, (pow_dvd_pow (p : ℤ) hh).trans (hOrd i).1]
      · have hh : ords i = a := by simpa [hi] using hg i
        simpa [hi, hh] using (hOrd i).2

end TerminalCrt

open TerminalCrt in
theorem Conjectures.LonelyRunner.TerminalCrtVelocityRecovery : (by
  classical
  exact ∀ (n f m H A0 p T : ℕ) (F : Fin f → Fin n → ℤ)
      (ds ls : Fin m → Fin f) (last : Fin m → Fin n) (v : Fin 19 → Fin f)
      (bad : Finset ℕ),
    0 < n → 0 < H → 0 < A0 → Nat.Prime p → 400 < p → p < T →
    let dot : Fin f → (Fin n → ℤ) → ℤ := fun i x => ∑ j, F i j * x j
    let rat : Fin f → (Fin n → ℚ) := fun i j => (F i j : ℚ)
    let ord : ℕ → ℤ → ℕ → Prop := fun q y a =>
      ((q : ℤ)^a ∣ y) ∧ ¬ ((q : ℤ)^(a+1) ∣ y)
    let minor : (k : ℕ) → (Fin k ↪ Fin f) → (Fin k ↪ Fin n) → ℤ :=
      fun k r c => Matrix.det (fun i j : Fin k => F (r i) (c j))
    let ordered : (Fin n → ℤ) → Prop := fun x =>
      (∀ j, 0 < x j) ∧ ∀ j k, j ≤ k → x j ≤ x k
    (∀ i, ∃ j, F i j ≠ 0) →
    (∀ j, ∃ i, ∀ k, F i k = if j = k then 1 else 0) →
    (∀ i j, (F i j).natAbs ≤ A0) →
    (∀ k (r : Fin k ↪ Fin f) (c : Fin k ↪ Fin n), (minor k r c).natAbs ≤ H) →
    (∀ q : ℕ, (q ∈ bad ↔ Nat.Prime q ∧
      (q ≤ m ∨ ∃ (k : ℕ) (r : Fin k ↪ Fin f) (c : Fin k ↪ Fin n),
        minor k r c ≠ 0 ∧ (q : ℤ) ∣ minor k r c))) →
    (∀ i, (∀ k, 0 ≤ F (ds i) k ∧ 0 ≤ F (ls i) k) ∧
      0 < F (ds i) (last i) ∧ (∀ k, last i < k → F (ds i) k = 0)) →
    (∀ i (w : Fin n → ℚ),
      (∀ U : Submodule ℚ (Fin n → ℚ), rat (ds i) ∈ U →
        (∀ j, rat (ds j) ∈ U → rat (ls j) ∈ U) → w ∈ U) →
      (∀ k, last i < k → w k = 0) → ∃ c : ℚ, w = fun k => c * rat (ds i) k) →
    (∀ x, ordered x → (∀ i, 0 < dot (v i) x) ∧ Function.Injective (fun i => dot (v i) x)) →
    let K := 1 + (f - 1) * (1 + Nat.log 2 H)
    let S := insert p bad
    let A := 2 * (n + 1) * H * A0^2
    let M := (T * (∏ q ∈ bad, q)) ^ K
    let U : ℕ → ℕ := fun k => Nat.rec 1 (fun _ u =>
      let Y := n * A * u
      1 + Y + M * Y^(2*m + m^2)) k
    ∀ w : ℕ → Fin n → ℤ,
      (∀ q ∈ S, ∃ ords : Fin f → ℕ,
        (∀ i, ords i < K ∧ ord q (dot i (w q)) (ords i)) ∧
        (∀ i, ords (ds i) ≤ ords (ls i)) ∧
        (q = p → ∃ a : ℕ, ∀ i, if i.val < 8 then a < ords (v i) else ords (v i) = a)) →
      ∃ (x : Fin n → ℤ) (a : ℕ) (out : Fin 19 → ℕ),
        ordered x ∧ (∀ j, x j ≤ Int.ofNat (U n)) ∧
        (∀ q ∈ S, ∀ j, (q : ℤ)^K ∣ x j - w q j) ∧
        (∀ i, dot (ds i) x ∣ dot (ls i) x) ∧ Function.Injective out ∧
        ∀ i, 0 < out i ∧ out i ≤ n * A * U n ∧
          dot (v i) x = (p : ℤ)^a * (out i : ℤ) ∧
          (p ∣ out i ↔ i.val < 8)) := by
  classical
  intro n f m H A0 p T F ds ls last v bad hn hH hA0 hp _ hpT dot rat ord minor ordered
    _ _ hcoeff hminor hbad hlast hprop hvelocity K S A M U w hw
  have hA' : 2*H*A0 ≤ A := by
    change 2*H*A0 ≤ 2*(n+1)*H*A0^2
    have h₁ : A0 ≤ A0^2 := by
      rw [pow_two]
      simpa using Nat.mul_le_mul_left A0 (show 1 ≤ A0 by omega)
    calc
      _ ≤ 2*(n+1)*H*A0 := Nat.mul_le_mul_right A0 (Nat.mul_le_mul_right H (by omega))
      _ ≤ _ := Nat.mul_le_mul_left _ h₁
  have hA0' : A0 ≤ A :=
    (show A0 ≤ 2*H*A0 by
      simpa using Nat.mul_le_mul_right A0 (show 1 ≤ 2*H by omega)).trans hA'
  have hS (q : ℕ) (hq : q ∈ S) : q.Prime := by
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact hp
    · exact ((hbad q).1 h).1
  have hM : (∏ q ∈ S, q^K) ≤ M := by
    rw [Finset.prod_pow]
    apply Nat.pow_le_pow_left
    change (∏ q ∈ insert p bad, q) ≤ T * (∏ q ∈ bad, q)
    by_cases h : p ∈ bad
    · rw [Finset.insert_eq_of_mem h]
      simpa using Nat.mul_le_mul_right (∏ q ∈ bad, q) (show 1 ≤ T by omega)
    · rw [Finset.prod_insert h]
      exact Nat.mul_le_mul_right _ hpT.le
  have hgood (q : ℕ) (hq : q.Prime) (h : q ∉ S) : m < q ∧ Good F q := by
    have hnq : q ∉ bad := fun hb => h (Finset.mem_insert_of_mem hb)
    refine ⟨?_, ?_⟩
    · by_contra! hm
      exact hnq ((hbad q).2 ⟨hq, Or.inl hm⟩)
    · intro k r c hne hd
      have hi := minor_ne_injective hne
      exact hnq ((hbad q).2 ⟨hq, Or.inr ⟨k, ⟨r, hi.1⟩, ⟨c, hi.2⟩, hne, hd⟩⟩)
  have hw' (q : ℕ) (hq : q ∈ S) : LocalValid (F ∘ ds) (F ∘ ls) q K (w q) := by
    obtain ⟨o, ho, he, _⟩ := hw q hq
    exact LocalValid.of_orders (o ∘ ds) (o ∘ ls) (fun i => ho (ds i))
      (fun i => ⟨he i, (ho (ls i)).2.1⟩)
  obtain ⟨x, hx, hmon, hbd, hcrt, hd⟩ := terminal_coordinates F ds ls last S w U
    (show 0 < A by omega) hA0' hA' rfl (fun _ => rfl) hcoeff hminor hS hM
    hgood (fun i => ⟨(hlast i).2.1.ne', (hlast i).2.2⟩)
    (fun i z hz => hprop i z (mem_closure.mp hz)) hw' hn
  have hpin : p ∈ S := Finset.mem_insert_self _ _
  obtain ⟨o, ho, _, hh⟩ := hw p hpin
  obtain ⟨a, ha⟩ := hh rfl
  obtain ⟨out, hout, hval⟩ := recover_velocities (F ∘ v) x (w p) (o ∘ v) a hp
    (fun j => ⟨hx j, hbd j⟩) (fun i j => (hcoeff (v i) j).trans hA0')
    (hvelocity x ⟨hx, hmon⟩) (hcrt p hpin) (fun i => ho (v i)) ha
  exact ⟨x, a, out, ⟨hx, hmon⟩, hbd, hcrt, hd, hout, hval⟩
