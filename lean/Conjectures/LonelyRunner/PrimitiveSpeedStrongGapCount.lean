import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace StrongGap

private def modulus : ℕ := 2329089562800

private noncomputable def gapGood (d : Fin 11 → ℕ) (x : ℝ) : Prop :=
  ∀ i, 1 / 20 < min (Int.fract ((d i : ℝ) * x)) (1 - Int.fract ((d i : ℝ) * x))

private noncomputable def endpoint (a k : ℕ) : ℝ :=
  ((k : ℝ) + 1 / 20) / a

private theorem bad_of_interval {z : ℝ} {n : ℤ}
    (hl : (n : ℝ) - 1 / 20 ≤ z) (hu : z ≤ (n : ℝ) + 1 / 20) :
    min (Int.fract z) (1 - Int.fract z) ≤ 1 / 20 := by
  by_cases h : (n : ℝ) ≤ z
  · have hf : ⌊z⌋ = n := Int.floor_eq_iff.mpr ⟨h, by linarith⟩
    exact (min_le_left _ _).trans (by rw [Int.fract, hf]; linarith)
  · have hf : ⌊z⌋ = n - 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    exact (min_le_right _ _).trans (by rw [Int.fract, hf]; push_cast; linarith)

private theorem interval_of_bad {z : ℝ}
    (h : min (Int.fract z) (1 - Int.fract z) ≤ 1 / 20) :
    ∃ n : ℤ, (n : ℝ) - 1 / 20 ≤ z ∧ z ≤ (n : ℝ) + 1 / 20 := by
  rcases min_le_iff.mp h with h | h
  · refine ⟨⌊z⌋, ?_, ?_⟩
    · linarith [Int.floor_le z]
    · unfold Int.fract at h
      linarith
  · refine ⟨⌊z⌋ + 1, ?_, ?_⟩ <;> push_cast
    · unfold Int.fract at h
      linarith
    · linarith [Int.lt_floor_add_one z]

private theorem right_of_start {d : Fin 11 → ℕ} (hd : ∀ i, 0 < d i)
    {x : ℝ} {ε : ℝ} (hε : 0 < ε) (hgood : ∀ y ∈ Set.Ioo x (x + ε), gapGood d y)
    (i : Fin 11) (n : ℤ) (hl : (n : ℝ) - 1 / 20 ≤ (d i : ℝ) * x) :
    (n : ℝ) + 1 / 20 ≤ (d i : ℝ) * x := by
  by_contra! hu
  have hd' : (0 : ℝ) < d i := by exact_mod_cast hd i
  let r : ℝ := ((n : ℝ) + 1 / 20) / d i
  have hr : x < r := (lt_div_iff₀ hd').2 (by linarith)
  let y := (x + min r (x + ε)) / 2
  have hy : x < y := by dsimp [y]; linarith [lt_min hr (show x < x + ε by linarith)]
  have hyr : y ≤ r := by dsimp [y]; linarith [min_le_left r (x + ε)]
  have hyε : y < x + ε := by dsimp [y]; linarith [min_le_right r (x + ε)]
  have hxy := mul_le_mul_of_nonneg_left hy.le hd'.le
  have hyu := (le_div_iff₀ hd').1 hyr
  exact (not_lt_of_ge (bad_of_interval (hl.trans hxy) (by linarith))) (hgood y ⟨hy, hyε⟩ i)

private theorem start_endpoint {d : Fin 11 → ℕ} (hd : ∀ i, 0 < d i)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hb : ¬ gapGood d x)
    {ε : ℝ} (hε : 0 < ε) (hgood : ∀ y ∈ Set.Ioo x (x + ε), gapGood d y) :
    ∃ i : Fin 11, ∃ k ∈ Finset.range (d i), x = endpoint (d i) k := by
  simp only [gapGood, not_forall, not_lt] at hb
  obtain ⟨i, hi⟩ := hb
  obtain ⟨n, hl, hu⟩ := interval_of_bad hi
  have he := le_antisymm hu (right_of_start hd hε hgood i n hl)
  have hd' : (0 : ℝ) < d i := by exact_mod_cast hd i
  have h0 := mul_pos hd' hx.1
  have h1 := mul_lt_mul_of_pos_left hx.2 hd'
  have hn0 : (-1 : ℝ) < n := by linarith
  have hn1 : (n : ℝ) < (d i : ℝ) := by linarith
  have hn0' : (-1 : ℤ) < n := by exact_mod_cast hn0
  have hn1' : n < (d i : ℤ) := by exact_mod_cast hn1
  have hnc : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
  refine ⟨i, n.toNat, Finset.mem_range.mpr (by omega), ?_⟩
  unfold endpoint
  apply (eq_div_iff hd'.ne').2
  have hc : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hnc
  linarith

/-- A partner excludes an endpoint when its phase belongs to the half-open bad arc. -/
private def hits (p q k : ℕ) : Prop :=
  (p * (20 * k + 1) + q) % (20 * q) < 2 * q

private instance (p q : ℕ) : DecidablePred (hits p q) :=
  fun _ => inferInstanceAs (Decidable (_ < _))

private def hitSet (a p q : ℕ) : Finset ℕ :=
  (Finset.range a).filter (hits p q)

private def low (p q : ℕ) : ℤ := (-(q : ℤ) - p + 19) / 20
private def high (p q : ℕ) : ℤ := ((q : ℤ) - p + 19) / 20
private def window (p q : ℕ) : Finset ℤ := Finset.Ico (low p q) (high p q)
private def representative (p q k : ℕ) : ℤ :=
  low p q + ((p : ℤ) * k - low p q) % q

private theorem win_spec {p q : ℕ} {z : ℤ} :
    z ∈ window p q ↔ -(q : ℤ) ≤ 20 * z + p ∧ 20 * z + p < q := by
  simp only [window, Finset.mem_Ico, low, high]
  omega

private theorem win_card_bounds (p q : ℕ) :
    q / 10 ≤ (window p q).card ∧ (window p q).card ≤ (q + 9) / 10 := by
  rw [window, Int.card_Ico]
  unfold low high
  omega

private theorem congruent_eq {q : ℤ} {a b : ℤ} (hq : 0 < q)
    (hl : -q < b - a) (hu : b - a < q) (h : a ≡ b [ZMOD q]) : a = b := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
  by_cases ht0 : 0 ≤ t
  · by_cases ht1 : 1 ≤ t
    · linarith [mul_le_mul_of_nonneg_left ht1 hq.le]
    · have : t = 0 := by omega
      simp [this] at ht
      omega
  · have ht1 : t ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_left ht1 hq.le]

private theorem rep_mod (p q k : ℕ) :
    (p : ℤ) * k ≡ representative p q k [ZMOD q] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(((p : ℤ) * k - low p q) / q), ?_⟩
  dsimp [representative]
  linarith [Int.emod_add_mul_ediv ((p : ℤ) * k - low p q) (q : ℤ)]

private theorem rep_in_range (p : ℕ) {q : ℕ} (hq : 0 < q) (k : ℕ) :
    low p q ≤ representative p q k ∧ representative p q k < low p q + q := by
  unfold representative
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hl := Int.emod_nonneg ((p : ℤ) * k - low p q) hq'.ne'
  have hu := Int.emod_lt_of_pos ((p : ℤ) * k - low p q) hq'
  omega

private theorem win_in_range {p q : ℕ} {z : ℤ} (hq : 0 < q) (hz : z ∈ window p q) :
    low p q ≤ z ∧ z < low p q + q := by
  simp only [window, Finset.mem_Ico] at hz
  unfold low high at *
  omega

private theorem hits_iff_exists {p q k : ℕ} (hq : 0 < q) :
    hits p q k ↔ ∃ n : ℤ, -(q : ℤ) ≤ (p : ℤ) * (20 * k + 1) - 20 * q * n ∧
      (p : ℤ) * (20 * k + 1) - 20 * q * n < q := by
  have hq' : (0 : ℤ) < 20 * (q : ℤ) := by positivity
  unfold hits
  rw [← Int.ofNat_lt]
  push_cast
  let a : ℤ := (p : ℤ) * (20 * k + 1) + q
  change a % (20 * (q : ℤ)) < 2 * (q : ℤ) ↔ _
  constructor
  · intro h
    refine ⟨a / (20 * (q : ℤ)), ?_, ?_⟩
    · have hl := Int.emod_nonneg a hq'.ne'
      have he := Int.emod_add_mul_ediv a (20 * (q : ℤ))
      dsimp [a] at he
      linarith
    · have he := Int.emod_add_mul_ediv a (20 * (q : ℤ))
      dsimp [a] at he
      linarith
  · rintro ⟨n, hl, hu⟩
    have he : a % (20 * (q : ℤ)) = a - 20 * (q : ℤ) * n := by
      calc
        _ = (a - 20 * (q : ℤ) * n) % (20 * (q : ℤ)) := by
          exact (Int.modEq_iff_dvd.mpr ⟨-n, by ring⟩)
        _ = _ := Int.emod_eq_of_lt (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    rw [he]
    dsimp [a]
    linarith

private theorem hits_iff_rep {p q k : ℕ} (hq : 0 < q) :
    hits p q k ↔ representative p q k ∈ window p q := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [hits_iff_exists hq]
  constructor
  · rintro ⟨n, hl, hu⟩
    let z : ℤ := (p : ℤ) * k - q * n
    have hz : z ∈ window p q := win_spec.mpr (by dsimp [z]; constructor <;> linarith)
    have hc : (p : ℤ) * k ≡ z [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨-n, by dsimp [z]; ring⟩
    have hr := rep_in_range p hq k
    have hw := win_in_range hq hz
    have he := congruent_eq hq' (by omega) (by omega) ((rep_mod p q k).symm.trans hc)
    simpa only [he] using hz
  · intro h
    obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp (rep_mod p q k)
    have hw := win_spec.mp h
    refine ⟨-n, ?_, ?_⟩ <;> linarith [hw.1, hw.2]

private theorem rep_eq_of_modeq {p q k l : ℕ} (hq : 0 < q) (h : k ≡ l [MOD q]) :
    representative p q k = representative p q l := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hk := rep_in_range p hq k
  have hl := rep_in_range p hq l
  apply congruent_eq hq' (by omega) (by omega)
  exact (rep_mod p q k).symm.trans
    (((Int.natCast_modEq_iff.mpr h).mul_left p).trans (rep_mod p q l))

private theorem hit_periodic (p : ℕ) {q : ℕ} (hq : 0 < q) :
    Function.Periodic (hits p q) q := by
  intro k
  rw [propext (hits_iff_rep hq), propext (hits_iff_rep hq)]
  rw [rep_eq_of_modeq hq (Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl k))]

private theorem filter_count_mul (P : ℕ → Prop) [DecidablePred P] {q : ℕ}
    (hq : 0 < q) (hper : Function.Periodic P q) (m : ℕ) :
    ((Finset.range (m * q)).filter P).card = m * ((Finset.range q).filter P).card := by
  calc
    _ = ((Finset.range m) ×ˢ ((Finset.range q).filter P)).card := ?_
    _ = _ := by simp
  refine Finset.card_bij (fun k _ => (k / q, k % q)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hp : P (k % q) := (hper.map_mod_nat k).symm ▸ hk.2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).2 hk.1),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), hp⟩⟩
  · intro k _ l _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simpa only [Nat.mod_add_div] using congrArg₂ (fun r s => r + q * s) h2 h1
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    refine ⟨y + q * x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
    · have hh := Nat.mul_le_mul_left q (show x + 1 ≤ m by omega)
      rw [Nat.mul_add, Nat.mul_one, mul_comm q m] at hh
      omega
    · have he := hper.nsmul x y
      simp only [smul_eq_mul, mul_comm x q] at he
      exact he.symm ▸ hy.2
    · simp [Nat.add_mul_div_left, Nat.add_mul_mod_self_left, hq, Nat.div_eq_of_lt hy.1,
        Nat.mod_eq_of_lt hy.1]

private theorem count_hit_period (p : ℕ) {q : ℕ} (hq : 0 < q)
    (hco : Nat.Coprime p q) : (hitSet q p q).card = (window p q).card := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hmul : Function.Injective (fun k : Fin q => (⟨p * k.val % q, Nat.mod_lt _ hq⟩ : Fin q)) := by
    intro k l h
    apply Fin.ext
    have hh : p * k.val ≡ p * l.val [MOD q] := congrArg Fin.val h
    have hc := Nat.ModEq.cancel_left_of_coprime hco.symm.gcd_eq_one hh
    exact (Nat.mod_eq_of_lt k.isLt).symm.trans (Eq.trans (show k.val % q = l.val % q from hc) (Nat.mod_eq_of_lt l.isLt))
  have hsur := (Finite.injective_iff_surjective).mp hmul
  unfold hitSet
  refine Finset.card_bij (fun k _ => representative p q k) ?_ ?_ ?_
  · intro k hk
    exact (hits_iff_rep hq).1 (Finset.mem_filter.mp hk).2
  · intro k hk l hl he
    have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hl' := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    apply congrArg Fin.val (hmul (a₁ := ⟨k, hk'⟩) (a₂ := ⟨l, hl'⟩) (Fin.ext ?_))
    exact Int.natCast_modEq_iff.mp (by push_cast; exact (rep_mod p q k).trans (he ▸ (rep_mod p q l).symm))
  · intro z hz
    have hzq := Int.emod_lt_of_pos z hq'
    have hz0 := Int.emod_nonneg z hq'.ne'
    obtain ⟨k, hk⟩ := hsur ⟨(z % q).toNat, by omega⟩
    have hkc : (p : ℤ) * (k.val : ℤ) ≡ z [ZMOD q] := by
      dsimp [Int.ModEq]
      have he := congrArg Fin.val hk
      change p * k.val % q = (z % q).toNat at he
      have he' := congrArg (fun t : ℕ => (t : ℤ)) he
      push_cast at he'
      rwa [Int.toNat_of_nonneg hz0] at he'
    have hr := rep_in_range p hq k
    have hw := win_in_range hq hz
    have he := congruent_eq hq' (by omega) (by omega) ((rep_mod p q k).symm.trans hkc)
    exact ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, (hits_iff_rep hq).2 (he ▸ hz)⟩, he⟩

private structure Reduction (a b : ℕ) where
  p : ℕ
  q : ℕ
  scale : ℕ
  scale_pos : 0 < scale
  p_pos : 0 < p
  q_pos : 0 < q
  p_coprime : Nat.Coprime p q
  base_eq : a = q * scale
  other_eq : b = p * scale
  scale_eq : scale = a.gcd b

private def reduceSpeed {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Reduction a b := by
  let g := a.gcd b
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hab := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hba := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  exact ⟨b / g, a / g, g, hg,
    Nat.pos_of_ne_zero (fun h => hb.ne' (by simpa [g, h] using hba.symm)),
    Nat.pos_of_ne_zero (fun h => ha.ne' (by simpa [g, h] using hab.symm)),
    (Nat.coprime_div_gcd_div_gcd hg).symm, hab.symm, hba.symm, rfl⟩

private theorem reduced_smaller {a b : ℕ} (R : Reduction a b) (h : b < a) : R.p < R.q := by
  have he : R.p * R.scale < R.q * R.scale :=
    calc
      R.p * R.scale = b := R.other_eq.symm
      _ < a := h
      _ = R.q * R.scale := R.base_eq
  exact Nat.lt_of_mul_lt_mul_right he

/-- Primitivity forces a denominator outside the divisors of the modulus. -/
private theorem large_reduction {d : Fin 11 → ℕ} (hd : ∀ i, 0 < d i)
    (hg : Finset.univ.gcd d = 1) {i : Fin 11} (hi : modulus < d i) :
    ∃ j : Fin 11, ¬ (reduceSpeed (hd i) (hd j)).q ∣ modulus := by
  by_contra! h
  have hh : d i ∣ Finset.univ.gcd (fun j => modulus * d j) := by
    apply Finset.dvd_gcd
    intro j _
    let R := reduceSpeed (hd i) (hd j)
    have hm : R.q * R.scale ∣ modulus * R.scale := Nat.mul_dvd_mul_right (h j) _
    rw [← R.base_eq] at hm
    exact hm.trans (Nat.mul_dvd_mul_left modulus (show R.scale ∣ d j from
      R.scale_eq ▸ Nat.gcd_dvd_right (d i) (d j)))
  rw [Finset.gcd_mul_left, hg, mul_one] at hh
  exact hi.not_ge (Nat.le_of_dvd (by decide : 0 < modulus) hh)

private theorem excluded {d : Fin 11 → ℕ} (hd : ∀ i, 0 < d i)
    {i j : Fin 11} {k : ℕ} (R : Reduction (d i) (d j)) (h : hits R.p R.q k)
    {ε : ℝ} (hε : 0 < ε)
    (hgood : ∀ y ∈ Set.Ioo (endpoint (d i) k) (endpoint (d i) k + ε), gapGood d y) :
    False := by
  obtain ⟨n, hl, hu⟩ := (hits_iff_exists R.q_pos).1 h
  have hl' : -(R.q : ℝ) ≤ (R.p : ℝ) * (20 * k + 1) - 20 * R.q * (n : ℝ) := by
    exact_mod_cast hl
  have hu' : (R.p : ℝ) * (20 * k + 1) - 20 * R.q * (n : ℝ) < R.q := by
    exact_mod_cast hu
  have hs : (0 : ℝ) < R.scale := by exact_mod_cast R.scale_pos
  have hq : (0 : ℝ) < R.q := by exact_mod_cast R.q_pos
  have he : (d j : ℝ) * endpoint (d i) k =
      (R.p : ℝ) * (20 * k + 1) / (20 * (R.q : ℝ)) := by
    unfold endpoint
    calc
      _ = ((R.p * R.scale : ℕ) : ℝ) * ((k : ℝ) + 1 / 20) / ((R.q * R.scale : ℕ) : ℝ) := by
        rw [← R.base_eq, ← R.other_eq, mul_div_assoc]
      _ = _ := ?_
    push_cast
    field_simp
  have he₁ : (n : ℝ) - 1 / 20 ≤ (d j : ℝ) * endpoint (d i) k := by
    rw [he, le_div_iff₀ (by positivity)]
    linarith
  have he₂ : (d j : ℝ) * endpoint (d i) k < (n : ℝ) + 1 / 20 := by
    rw [he, div_lt_iff₀ (by positivity)]
    linarith
  exact (right_of_start hd hε hgood j n he₁).not_gt he₂

private theorem denominator_bound {q : ℕ} (hq : 0 < q) (h : ¬ q ∣ modulus) :
    31 ≤ q ∧ 3 * q ≤ 37 * (q / 10) := by
  have h31 : 31 ≤ q := by
    by_contra! hn
    interval_cases q <;> exact h (by decide)
  refine ⟨h31, ?_⟩
  by_cases h40 : 40 ≤ q
  · omega
  · interval_cases q <;> first | decide | exact False.elim (h (by decide))

private theorem window_smaller {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    q ≤ 18 * (window p q).card := by
  by_cases hq : 20 ≤ q
  · have h := (win_card_bounds p q).1
    omega
  · have h0 : (0 : ℤ) ∈ window p q := win_spec.mpr (by omega)
    by_cases hn : q ≤ 18
    · have hc := Finset.card_pos.mpr ⟨0, h0⟩
      omega
    · have h1 : (-1 : ℤ) ∈ window p q := win_spec.mpr (by omega)
      have hin : ({0, -1} : Finset ℤ) ⊆ window p q := by
        intro z hz
        rcases (by simpa using hz : z = 0 ∨ z = -1) with rfl | rfl
        · exact h0
        · exact h1
      have hc := Finset.card_le_card hin
      norm_num at hc
      omega

private noncomputable def density (a : ℕ) (s : Finset ℕ) : ℝ := (s.card : ℝ) / a

private theorem density_hit {a p q : ℕ} (hq : 0 < q) (hco : Nat.Coprime p q)
    (hd : q ∣ a) (ha : 0 < a) :
    density a (hitSet a p q) = ((window p q).card : ℝ) / q := by
  obtain ⟨m, rfl⟩ := hd
  have hm : (0 : ℝ) < m := by
    exact_mod_cast Nat.pos_of_ne_zero (show m ≠ 0 from fun h => by simp [h] at ha)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold density hitSet
  rw [mul_comm q m, filter_count_mul _ hq (hit_periodic p hq),
    show ((Finset.range q).filter (hits p q)).card = (window p q).card from count_hit_period p hq hco]
  push_cast
  field_simp

private theorem base_density {a b : ℕ} (R : Reduction a b) (ha : 0 < a)
    (h : ¬ R.q ∣ modulus) :
    (3 : ℝ) / 37 ≤ density a (hitSet a R.p R.q) := by
  rw [density_hit R.q_pos R.p_coprime ⟨R.scale, R.base_eq⟩ ha]
  have hq : (0 : ℝ) < R.q := by exact_mod_cast R.q_pos
  have h' := (denominator_bound R.q_pos h).2.trans
    (Nat.mul_le_mul_left 37 (win_card_bounds R.p R.q).1)
  have hr : (3 : ℝ) * R.q ≤ 37 * ((window R.p R.q).card : ℝ) := by exact_mod_cast h'
  rw [le_div_iff₀ hq]
  linarith

private theorem modeq_of_rep_eq {p q k l : ℕ} (hco : Nat.Coprime p q)
    (h : representative p q k = representative p q l) : k ≡ l [MOD q] := by
  apply Nat.ModEq.cancel_left_of_coprime hco.symm.gcd_eq_one
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact (rep_mod p q k).trans (h ▸ (rep_mod p q l).symm)

private theorem modeq_eq_of_lt {q k l : ℕ} (hk : k < q) (hl : l < q)
    (h : k ≡ l [MOD q]) : k = l := by
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] using h

private theorem window_class_card {p q g s : ℕ} (hg : 0 < g) (he : q = g * s) (w : ℤ) :
    ((window p q).filter (fun z => z ≡ w [ZMOD g])).card ≤ (s + 9) / 10 := by
  let c := (s + 9) / 10
  have hq : q ≤ 10 * (g * c) := by
    rw [he, mul_left_comm]
    exact Nat.mul_le_mul_left _ (by dsimp [c]; omega)
  have hw := (win_card_bounds p q).2
  have hlen : high p q - low p q ≤ ((g * c : ℕ) : ℤ) := by
    rw [window, Int.card_Ico] at hw
    omega
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  calc
    _ ≤ (Finset.range c).card := by
      apply Finset.card_le_card_of_injOn (fun z : ℤ => ((z - low p q) / g).toNat)
      · intro z hz
        have hz' := Finset.mem_Ico.mp (Finset.mem_filter.mp hz).1
        have hd0 : 0 ≤ (z - low p q) / (g : ℤ) := Int.ediv_nonneg (by omega) hg'.le
        have hd1 : (z - low p q) / (g : ℤ) < c := by
          apply (Int.ediv_lt_iff_lt_mul hg').2
          push_cast at hlen
          rw [mul_comm]
          omega
        apply Finset.mem_range.mpr
        change ((z - low p q) / (g : ℤ)).toNat < c
        omega
      · intro z hz w hw h
        obtain ⟨hz, hc⟩ := Finset.mem_filter.mp hz
        obtain ⟨hw, hd⟩ := Finset.mem_filter.mp hw
        have hz' := (Finset.mem_Ico.mp hz).1
        have hw' := (Finset.mem_Ico.mp hw).1
        have hz0 : 0 ≤ (z - low p q) / (g : ℤ) := Int.ediv_nonneg (by omega) hg'.le
        have hw0 : 0 ≤ (w - low p q) / (g : ℤ) := Int.ediv_nonneg (by omega) hg'.le
        change ((z - low p q) / (g : ℤ)).toNat = ((w - low p q) / (g : ℤ)).toNat at h
        have hc' := (hc.trans hd.symm).sub (Int.ModEq.refl (low p q))
        have he := (Int.ext_ediv_modEq_iff (g : ℤ) _ _).2 ⟨by omega, hc'⟩
        omega
    _ = _ := Finset.card_range c

/-- Fix the secondary residue. The primary representatives then lie in one congruence class. -/
private theorem pair_inter_card {p q b r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hc : Nat.Coprime p q) :
    (hitSet (q.lcm r) p q ∩ hitSet (q.lcm r) b r).card ≤
      (hitSet r b r).card * ((q / q.gcd r + 9) / 10) := by
  let S := hitSet (q.lcm r) p q ∩ hitSet (q.lcm r) b r
  have hmaps : Set.MapsTo (fun k : ℕ => k % r) (↑S) (↑(hitSet r b r)) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hr),
      ((hit_periodic b hr).map_mod_nat k).symm ▸ hk'⟩
  change S.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun k : ℕ => k % r) hmaps]
  calc
    _ ≤ ∑ _l ∈ hitSet r b r, (q / q.gcd r + 9) / 10 := by
      apply Finset.sum_le_sum
      intro l _
      let g := q.gcd r
      let T := (window p q).filter (fun z => z ≡ (p : ℤ) * l [ZMOD g])
      have hg := Nat.gcd_pos_of_pos_left r hq
      have hqg := Nat.gcd_dvd_left q r
      have hrg := Nat.gcd_dvd_right q r
      refine le_trans (Finset.card_le_card_of_injOn (representative p q) (t := T) ?_ ?_) ?_
      · intro k hk
        obtain ⟨hk, he⟩ := Finset.mem_filter.mp hk
        have hk' := (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
        have hkl : k ≡ l [MOD r] := by
          unfold Nat.ModEq
          rw [← he, Nat.mod_mod]
        have hkl' := (Int.natCast_modEq_iff.mpr (hkl.of_dvd hrg)).mul_left (p : ℤ)
        have hm := (rep_mod p q k).of_dvd (by exact_mod_cast hqg : (g : ℤ) ∣ (q : ℤ))
        exact Finset.mem_filter.mpr ⟨(hits_iff_rep hq).1 hk', hm.symm.trans hkl'⟩
      · intro k hk l' hl' he
        obtain ⟨hk, hk'⟩ := Finset.mem_filter.mp hk
        obtain ⟨hl', hl''⟩ := Finset.mem_filter.mp hl'
        have hk0 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).1
        have hl0 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hl').1).1
        exact modeq_eq_of_lt hk0 hl0 (Nat.modEq_and_modEq_iff_modEq_lcm.mp
          ⟨modeq_of_rep_eq hc he, hk'.trans hl''.symm⟩)
      · exact window_class_card hg (Nat.mul_div_cancel' hqg).symm _
    _ = _ := by simp

private theorem grid_union {a p q b r m : ℕ} (ha : 0 < a)
    (hq : 0 < q) (hr : 0 < r) (hc : Nat.Coprime p q)
    (hqa : q ∣ a) (hra : r ∣ a) (hm : 0 < m)
    (hcap : m * ((q / q.gcd r + 9) / 10) ≤ q / q.gcd r) :
    density a (hitSet a p q) + (1 - 1 / (m : ℝ)) * density a (hitSet a b r) ≤
      density a (hitSet a p q ∪ hitSet a b r) := by
  let L := q.lcm r
  let s := q / q.gcd r
  have hL : L = r * s := by
    dsimp [L, s]
    rw [Nat.lcm_comm, Nat.lcm_eq_mul_div, Nat.gcd_comm r q, Nat.mul_div_assoc _ (Nat.gcd_dvd_left q r)]
  have hLd : L ∣ a := Nat.lcm_dvd hqa hra
  have hLp : 0 < L := Nat.pos_of_dvd_of_pos hLd ha
  obtain ⟨t, ht⟩ := hLd
  have ht' : a = t * L := ht.trans (mul_comm _ _)
  have hI (v : ℕ) :
      hitSet v p q ∩ hitSet v b r = (Finset.range v).filter (fun k => hits p q k ∧ hits b r k) := by
    ext k
    simp only [hitSet, Finset.mem_inter, Finset.mem_filter]
    tauto
  have hpq := (hit_periodic p hq).nat_mul (L / q)
  have hbr := (hit_periodic b hr).nat_mul (L / r)
  change Function.Periodic (hits p q) (L / q * q) at hpq
  change Function.Periodic (hits b r) (L / r * r) at hbr
  rw [Nat.div_mul_cancel (show q ∣ L from Nat.dvd_lcm_left q r)] at hpq
  rw [Nat.div_mul_cancel (show r ∣ L from Nat.dvd_lcm_right q r)] at hbr
  have hper : Function.Periodic (fun k => hits p q k ∧ hits b r k) L := by
    intro k
    change (hits p q (k + L) ∧ hits b r (k + L)) = (hits p q k ∧ hits b r k)
    rw [hpq k, hbr k]
  have hIa : (hitSet a p q ∩ hitSet a b r).card =
      t * (hitSet L p q ∩ hitSet L b r).card := by
    rw [hI, ht', filter_count_mul _ hLp hper, ← hI]
  have hBa : (hitSet a b r).card = t * (s * (hitSet r b r).card) := by
    have hh : a = (t * s) * r := by rw [ht', hL]; ring
    unfold hitSet
    rw [hh, filter_count_mul _ hr (hit_periodic b hr), mul_assoc]
  have hIc := pair_inter_card (p := p) (b := b) hq hr hc
  have hmul : m * (hitSet a p q ∩ hitSet a b r).card ≤ (hitSet a b r).card := by
    rw [hIa, hBa, mul_left_comm]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ m * ((hitSet r b r).card * ((q / q.gcd r + 9) / 10)) := Nat.mul_le_mul_left _ hIc
      _ = (m * ((q / q.gcd r + 9) / 10)) * (hitSet r b r).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hcap
  have hreal : (m : ℝ) * ((hitSet a p q ∩ hitSet a b r).card : ℝ) ≤
      ((hitSet a b r).card : ℝ) := by exact_mod_cast hmul
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : ((hitSet a p q ∩ hitSet a b r).card : ℝ) ≤ ((hitSet a b r).card : ℝ) / m :=
    (le_div_iff₀ hm').2 (by linarith)
  have hcard : ((hitSet a p q ∪ hitSet a b r).card : ℝ) +
      ((hitSet a p q ∩ hitSet a b r).card : ℝ) =
      ((hitSet a p q).card : ℝ) + ((hitSet a b r).card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter (hitSet a p q) (hitSet a b r)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  unfold density
  have hh : ((hitSet a p q).card : ℝ) + (1 - 1 / (m : ℝ)) * (hitSet a b r).card ≤
      ((hitSet a p q ∪ hitSet a b r).card : ℝ) := by
    rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
    linarith
  convert div_le_div_of_nonneg_right hh ha'.le using 1
  rw [add_div, mul_div_assoc]

private theorem density_lower {a b : ℕ} (R : Reduction a b) (ha : 0 < a)
    {u v : ℕ} (h : u * R.q ≤ v * (window R.p R.q).card) (hv : 0 < v) :
    (u : ℝ) / v ≤ density a (hitSet a R.p R.q) := by
  have hq : (0 : ℝ) < R.q := by exact_mod_cast R.q_pos
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [density_hit R.q_pos R.p_coprime ⟨R.scale, R.base_eq⟩ ha, div_le_div_iff₀ hv' hq]
  simpa only [mul_comm] using (show (u : ℝ) * R.q ≤ (v : ℝ) * (window R.p R.q).card by
    exact_mod_cast h)

private theorem second_denominator {q r : ℕ} (hr : 0 < r) (hr30 : r ≤ 30)
    (hq : 31 ≤ q) (hmod : ¬ q ∣ modulus) (hs : q / q.gcd r = 2) : q = 32 ∧ r = 16 := by
  let g := q.gcd r
  have hg : 0 < g := Nat.gcd_pos_of_pos_right q hr
  have hrg : g ∣ r := Nat.gcd_dvd_right q r
  have hqg : g ∣ q := Nat.gcd_dvd_left q r
  have he := Nat.div_mul_cancel hqg
  change q / g * g = q at he
  change q / g = 2 at hs
  rw [hs] at he
  have h16 : 16 ≤ g := by omega
  have h30 : g ≤ 30 := (Nat.le_of_dvd hr hrg).trans hr30
  obtain ⟨m, hm⟩ := hrg
  have hm1 : m = 1 := by
    by_contra! h
    have hm2 : 2 ≤ m := by
      have : m ≠ 0 := fun h => by simp [h] at hm; omega
      omega
    have hl := Nat.mul_le_mul_left g hm2
    omega
  have he' : r = g := by simpa [hm1] using hm
  have hrare : ¬ 2 * g ∣ modulus := he.symm ▸ hmod
  have hg16 : g = 16 := by
    interval_cases g <;> first | rfl | exact False.elim (hrare (by decide))
  omega

private theorem two_classes {s : ℕ} (h : 2 ≤ s) : 2 * ((s + 9) / 10) ≤ s := by omega

private theorem three_classes {s : ℕ} (h : 3 ≤ s) : 3 * ((s + 9) / 10) ≤ s := by omega

private theorem distinct_grid_density {a b c : ℕ} (ha : 0 < a)
    (A : Reduction a b) (B : Reduction a c) (hc : c < a)
    (hrare : ¬ A.q ∣ modulus) (hne : A.q ≠ B.q) :
    (59 : ℝ) / 500 ≤ density a (hitSet a A.p A.q ∪ hitSet a B.p B.q) := by
  let q := A.q
  let r := B.q
  let g := q.gcd r
  let s := q / g
  have h31 : 31 ≤ q := (denominator_bound A.q_pos hrare).1
  have hgd : g ∣ q := Nat.gcd_dvd_left q r
  have hgr : g ∣ r := Nat.gcd_dvd_right q r
  have hga := Nat.div_mul_cancel hgd
  change s * g = q at hga
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h => by
    have hq := A.q_pos
    change 0 < q at hq
    simp [h] at hga
    omega)
  have hA := base_density A ha hrare
  have hB : (1 : ℝ) / 18 ≤ density a (hitSet a B.p B.q) := by
    refine density_lower B ha (u := 1) (v := 18) ?_ (by decide)
    simpa only [one_mul] using window_smaller B.p_pos (reduced_smaller B hc)
  have hb31 (hr : 31 ≤ r) : (1 : ℝ) / 13 ≤ density a (hitSet a B.p B.q) := by
    refine density_lower B ha (u := 1) (v := 13) ?_ (by decide)
    have hh := (win_card_bounds B.p B.q).1
    change 31 ≤ B.q at hr
    omega
  have hab (m : ℕ) (hm : 0 < m) (hcap : m * ((s + 9) / 10) ≤ s) :=
    grid_union (b := B.p) ha A.q_pos B.q_pos A.p_coprime ⟨A.scale, A.base_eq⟩
      ⟨B.scale, B.base_eq⟩ hm hcap
  by_cases hs1 : s = 1
  · have hqg : q = g := by simpa [hs1] using hga.symm
    have hqr : q ∣ r := hqg.symm ▸ hgr
    have hrr : 2 ≤ r / q := by
      have hp : 0 < r / q := Nat.div_pos (Nat.le_of_dvd B.q_pos hqr) A.q_pos
      have hn : r / q ≠ 1 := by
        intro h
        have he := Nat.div_mul_cancel hqr
        rw [h, one_mul] at he
        exact hne he
      omega
    have hr62 : 62 ≤ r := by
      have hh := Nat.mul_le_mul_right q hrr
      rw [Nat.div_mul_cancel hqr] at hh
      omega
    have hb : (2 : ℝ) / 23 ≤ density a (hitSet a B.p B.q) := by
      refine density_lower B ha (u := 2) (v := 23) ?_ (by decide)
      have hh := (win_card_bounds B.p B.q).1
      change 62 ≤ B.q at hr62
      omega
    have hcap : 2 * ((r / r.gcd q + 9) / 10) ≤ r / r.gcd q := by
      rw [Nat.gcd_comm r q]
      change 2 * ((r / g + 9) / 10) ≤ r / g
      rw [← hqg]
      exact two_classes hrr
    have hu := grid_union (b := A.p) ha B.q_pos A.q_pos B.p_coprime ⟨B.scale, B.base_eq⟩
      ⟨A.scale, A.base_eq⟩ (by decide : 0 < 2) hcap
    rw [Finset.union_comm] at hu
    norm_num at hu
    linarith only [hu, hb, hA]
  · have hs2 : 2 ≤ s := by omega
    by_cases hr : 31 ≤ r
    · have hu := hab 2 (by decide) (two_classes hs2)
      have hb := hb31 hr
      norm_num at hu
      linarith only [hu, hb, hA]
    · by_cases hs3 : 3 ≤ s
      · have hu := hab 3 (by decide) (three_classes hs3)
        norm_num at hu
        linarith only [hu, hA, hB]
      · have he := second_denominator B.q_pos (by omega) h31 hrare (show s = 2 by omega)
        have hA' : (3 : ℝ) / 32 ≤ density a (hitSet a A.p A.q) := by
          refine density_lower A ha (u := 3) (v := 32) ?_ (by decide)
          have hh := (win_card_bounds A.p A.q).1
          have he' : A.q = 32 := he.1
          omega
        have hB' : (1 : ℝ) / 16 ≤ density a (hitSet a B.p B.q) := by
          refine density_lower B ha (u := 1) (v := 16) ?_ (by decide)
          have h0 : (0 : ℤ) ∈ window B.p B.q := win_spec.mpr (by
            have hh := reduced_smaller B hc
            omega)
          have hh := Finset.card_pos.mpr ⟨0, h0⟩
          have he' : B.q = 16 := he.2
          omega
        have hu := hab 2 (by decide) (two_classes hs2)
        norm_num at hu
        linarith only [hu, hA', hB']

private theorem interval_difference {S : Finset ℤ} {l n j : ℤ}
    (hS : S ⊆ Finset.Ico l (l + n)) (hn : 0 ≤ n) (hj : 0 ≤ j)
    (h : n + j < 2 * (S.card : ℤ)) : ∃ x ∈ S, ∃ y ∈ S, y - x = j := by
  by_contra! H
  let T := S.image (fun z => z + j)
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro y hy ht
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
    exact H x hx y hy (by omega)
  have hsub : S ∪ T ⊆ Finset.Ico l (l + n + j) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · have h' := Finset.mem_Ico.mp (hS hy)
      exact Finset.mem_Ico.mpr (by omega)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have h' := Finset.mem_Ico.mp (hS hx)
      exact Finset.mem_Ico.mpr (by omega)
  have hle := Finset.card_le_card hsub
  have ht : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  rw [Finset.card_union_of_disjoint hdis, ht, Int.card_Ico] at hle
  omega

private theorem complementary_inter {p b q : ℕ} (hq : 0 < q)
    (hpq : p + b = q) (hc : Nat.Coprime p q) :
    (hitSet q p q ∩ hitSet q b q).card ≤ (q + 19) / 20 := by
  let T := Finset.Ico ((-(p : ℤ)) / 20 + 1) (((q : ℤ) - p + 19) / 20)
  calc
    _ ≤ T.card := by
      apply Finset.card_le_card_of_injOn (representative p q)
      · intro k hk
        obtain ⟨hp, hb⟩ := Finset.mem_inter.mp hk
        have hp' := win_spec.mp ((hits_iff_rep hq).1 (Finset.mem_filter.mp hp).2)
        have hb' := win_spec.mp ((hits_iff_rep hq).1 (Finset.mem_filter.mp hb).2)
        have he : representative p q k + representative b q k ≡ 0 [ZMOD q] := by
          have h := (rep_mod p q k).symm.add (rep_mod b q k).symm
          have hr : (p : ℤ) * k + (b : ℤ) * k = (q : ℤ) * k := by
            rw [← add_mul, ← Nat.cast_add, hpq]
          rw [hr] at h
          exact h.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
        have he' : (p : ℤ) + b = q := by exact_mod_cast hpq
        have hq' : (0 : ℤ) < q := by exact_mod_cast hq
        have h0 := congruent_eq hq' (by omega) (by omega) he
        exact Finset.mem_Ico.mpr (by omega)
      · intro k hk l hl h
        have hk' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).1
        have hl' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hl).1).1
        exact modeq_eq_of_lt hk' hl' (modeq_of_rep_eq hc h)
    _ ≤ _ := by dsimp [T]; rw [Int.card_Ico]; omega

/-- A large intersection realizes consecutive differences in one window. In the other window,
these differences force the change of multiplier to be one or minus one. -/
private theorem same_grid_structural {p b q : ℕ} (hq : 31 ≤ q)
    (hp : 0 < p) (hb : 0 < b) (hpq : p < q) (hbq : b < q) (hpb : p ≠ b)
    (hc : Nat.Coprime p q) (hd : Nat.Coprime b q)
    (hnum : ((window b q).card + 1) / 2 + 2 * ((59 * q - 1) / 500) <
      (window p q).card + 2 * (window b q).card)
    (hcom : p + b = q → 59 * q ≤ 500 * (2 * (q / 10) - (q + 19) / 20)) :
    59 * q ≤ 500 * (hitSet q p q ∪ hitSet q b q).card := by
  have hpos : 0 < q := by omega
  have hpos' : (0 : ℤ) < q := by exact_mod_cast hpos
  let n := (window b q).card
  let m := (window p q).card
  let h := (n + 1) / 2
  have hnlo := (win_card_bounds b q).1
  have hnhi := (win_card_bounds b q).2
  change q / 10 ≤ n at hnlo
  change n ≤ (q + 9) / 10 at hnhi
  have hmlo := (win_card_bounds p q).1
  change q / 10 ≤ m at hmlo
  have hhi (a : ℕ) : high a q = low a q + ((window a q).card : ℤ) := by
    have h := (win_card_bounds a q).1
    rw [window, Int.card_Ico] at h ⊢
    omega
  let K (a : ℕ) := hitSet q a q
  by_contra! H
  have hu : (K p ∪ K b).card ≤ (59 * q - 1) / 500 := by
    change 500 * (K p ∪ K b).card < 59 * q at H
    omega
  let J := K p ∩ K b
  let S := J.image (representative p q)
  have hS : S ⊆ Finset.Ico (low p q) (low p q + (m : ℤ)) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have ht := (hits_iff_rep hpos).1 (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
    change representative p q k ∈ Finset.Ico (low p q) (high p q) at ht
    rw [hhi p] at ht
    exact ht
  have hsc : S.card = J.card := by
    apply Finset.card_image_of_injOn
    intro k hk l hl he
    have hk' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).1
    have hl' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hl).1).1
    exact modeq_eq_of_lt hk' hl' (modeq_of_rep_eq hc he)
  have hsum := Finset.card_union_add_card_inter (K p) (K b)
  change (K p ∪ K b).card + J.card = (K p).card + (K b).card at hsum
  rw [← hsc] at hsum
  have hcp : (K p).card = m := count_hit_period p hpos hc
  have hcb : (K b).card = n := count_hit_period b hpos hd
  change h + 2 * ((59 * q - 1) / 500) < m + 2 * n at hnum
  have hbig : m + h < 2 * S.card := by omega
  have hdif (j : ℕ) (hj : j ≤ h) :
      ∃ z : ℤ, -(n : ℤ) < z ∧ z < n ∧ (p : ℤ) * z ≡ (b : ℤ) * j [ZMOD q] := by
    have hbig' : (m : ℤ) + j < 2 * (S.card : ℤ) := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := interval_difference hS (by positivity) (by positivity) hbig'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    let z := representative b q l - representative b q k
    have hkb := Finset.mem_Ico.mp ((hits_iff_rep hpos).1
      (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2)
    have hlb := Finset.mem_Ico.mp ((hits_iff_rep hpos).1
      (Finset.mem_filter.mp (Finset.mem_inter.mp hl).2).2)
    rw [hhi b] at hkb hlb
    change low b q ≤ representative b q k ∧ representative b q k < low b q + (n : ℤ) at hkb
    change low b q ≤ representative b q l ∧ representative b q l < low b q + (n : ℤ) at hlb
    refine ⟨z, by dsimp [z]; omega, by dsimp [z]; omega, ?_⟩
    have ha := ((rep_mod b q l).sub (rep_mod b q k)).symm.mul_left (p : ℤ)
    have hb' := ((rep_mod p q l).sub (rep_mod p q k)).mul_left (b : ℤ)
    rw [hxy] at hb'
    exact ha.trans (by
      convert hb' using 1
      ring)
  have hh : 1 ≤ h := by dsimp [h]; omega
  obtain ⟨δ, hδl, hδu, hδ⟩ := hdif 1 hh
  simp only [Nat.cast_one, mul_one] at hδ
  have hgcd : Int.gcd (q : ℤ) (p : ℤ) = 1 := by simpa using hc.symm.gcd_eq_one
  have hjbounds (j : ℕ) (hj : j ≤ h) : -(n : ℤ) < j * δ ∧ j * δ < (n : ℤ) := by
    induction j with
    | zero =>
      have : 0 < n := by omega
      simp [this]
    | succ j ih =>
      obtain ⟨z, hzl, hzu, hz⟩ := hdif (j + 1) hj
      have hm : (p : ℤ) * ((j + 1 : ℕ) * δ) ≡ (p : ℤ) * z [ZMOD q] := by
        have he := hδ.mul_left ((j + 1 : ℕ) : ℤ)
        exact (by
          convert he.trans (by simpa only [mul_comm (b : ℤ)] using hz.symm) using 1
          ring)
      have hmem := Int.ModEq.cancel_left_div_gcd hpos' hm
      rw [hgcd] at hmem
      simp only [Int.natCast_one, Int.ediv_one] at hmem
      obtain ⟨hjl, hju⟩ := ih (by omega)
      have he : ((j + 1 : ℕ) : ℤ) * δ = z := by
        apply congruent_eq hpos' _ _ hmem
        all_goals
          push_cast
          rw [add_mul, one_mul]
          omega
      simpa only [he] using And.intro hzl hzu
  obtain ⟨hl, hu'⟩ := hjbounds h le_rfl
  have hδrange : -1 ≤ δ ∧ δ ≤ 1 := by
    have hh' : (0 : ℤ) ≤ h := by positivity
    constructor
    · by_contra! H'
      have H'' : δ ≤ -2 := by omega
      have H''' := mul_le_mul_of_nonneg_left H'' hh'
      dsimp [h] at *
      omega
    · by_contra! H'
      have H'' : 2 ≤ δ := by omega
      have H''' := mul_le_mul_of_nonneg_left H'' hh'
      dsimp [h] at *
      omega
  have hthree : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
  rcases hthree with hneg | hzero | hone
  · have he : (p : ℤ) + b = q := by
      rw [hneg, mul_neg_one] at hδ
      have hm := hδ.add_left p
      rw [add_neg_cancel] at hm
      have hc' : (p : ℤ) + b ≡ (q : ℤ) [ZMOD q] :=
        hm.symm.trans (Int.modEq_iff_dvd.mpr (by simp))
      exact congruent_eq hpos' (by omega) (by omega) hc'
    have hsumP : p + b = q := by exact_mod_cast he
    have hcom' := hcom hsumP
    have hh' := complementary_inter hpos hsumP hc
    have hcp := (count_hit_period p hpos hc).trans_ge (win_card_bounds p q).1
    have hcb := (count_hit_period b hpos hd).trans_ge (win_card_bounds b q).1
    have hsum := Finset.card_union_add_card_inter (hitSet q p q) (hitSet q b q)
    omega
  · rw [hzero, mul_zero] at hδ
    have he : (0 : ℤ) = b := congruent_eq hpos' (by omega) (by omega) hδ
    omega
  · rw [hone, mul_one] at hδ
    have he := congruent_eq hpos' (by omega) (by omega) hδ
    exact hpb (by exact_mod_cast he)

private def windowLen (p q : ℕ) : ℕ := (high p q - low p q).toNat

private theorem window_len_eq (p q : ℕ) : windowLen p q = (window p q).card := by
  rw [window, Int.card_Ico]
  rfl

private def numericGap (p b q : ℕ) : Prop :=
  (windowLen b q + 1) / 2 + 2 * ((59 * q - 1) / 500) <
    windowLen p q + 2 * windowLen b q

private def companionGap (q : ℕ) : Prop :=
  59 * q ≤ 500 * (2 * (q / 10) - (q + 19) / 20)

private instance (p b q : ℕ) : Decidable (numericGap p b q) :=
  inferInstanceAs (Decidable (_ < _))

private instance (q : ℕ) : Decidable (companionGap q) :=
  inferInstanceAs (Decidable (_ ≤ _))

private def smallCheck (q : ℕ) : Prop :=
  ∀ p b : Fin q, 0 < p.val → 0 < b.val → p.val < b.val →
    Nat.Coprime p.val q → Nat.Coprime b.val q →
    ¬ (numericGap p.val b.val q ∧ (p.val + b.val = q → companionGap q)) →
    59 * q ≤ 500 * ((Finset.range q).filter (fun k => hits p.val q k ∨ hits b.val q k)).card

private def exceptionList : List ℕ :=
  [37, 43, 47, 49, 53, 59, 79, 86, 89, 94, 96, 97, 98, 128, 129, 137, 139, 178, 179]

private def necessaryCheck (q : ℕ) : Prop :=
  31 ≤ q → ¬ q ∣ modulus →
    ¬ ((q / 10 + 1) / 2 + 2 * ((59 * q - 1) / 500) < 3 * (q / 10) ∧
      companionGap q) → q ∈ exceptionList

private instance (q : ℕ) : Decidable (necessaryCheck q) :=
  inferInstanceAs (Decidable (_ → _ → _ → _))

private theorem exception_bound (q : Fin 180) : necessaryCheck q.val :=
  (by decide +kernel : ∀ k : Fin 180, necessaryCheck k.val) q

/-- Evaluate the finite cases left by the difference bound using the same endpoint predicate. -/
private def pairCheck (q p b : ℕ) : Bool :=
  if 0 < p ∧ 0 < b ∧ p < b ∧ Nat.Coprime p q ∧ Nat.Coprime b q ∧
      ¬ (numericGap p b q ∧ (p + b = q → companionGap q)) then
    decide (59 * q ≤ 500 *
      ((List.range q).filter (fun k => decide (hits p q k ∨ hits b q k))).length)
  else true

private def runChecks (q : ℕ) : Bool :=
  (List.range q).all (fun p => (List.range q).all (pairCheck q p))

private theorem reflectsChecks {q : ℕ} (h : runChecks q = true) : smallCheck q := by
  intro p b hp hb hpb hc hd hgap
  have hrow := List.all_eq_true.mp h p.val (List.mem_range.mpr p.isLt)
  have hentry := List.all_eq_true.mp hrow b.val (List.mem_range.mpr b.isLt)
  unfold pairCheck at hentry
  rw [ite_eq_left ⟨hp, hb, hpb, hc, hd, hgap⟩] at hentry
  exact of_decide_eq_true hentry

private theorem checked37 : runChecks 37 = true := by decide +kernel
private theorem checked43 : runChecks 43 = true := by decide +kernel
private theorem checked47 : runChecks 47 = true := by decide +kernel
private theorem checked49 : runChecks 49 = true := by decide +kernel
private theorem checked53 : runChecks 53 = true := by decide +kernel
private theorem checked59 : runChecks 59 = true := by decide +kernel
private theorem checked79 : runChecks 79 = true := by decide +kernel
private theorem checked86 : runChecks 86 = true := by decide +kernel
private theorem checked89 : runChecks 89 = true := by decide +kernel
private theorem checked94 : runChecks 94 = true := by decide +kernel
private theorem checked96 : runChecks 96 = true := by decide +kernel
private theorem checked97 : runChecks 97 = true := by decide +kernel
private theorem checked98 : runChecks 98 = true := by decide +kernel
private theorem checked128 : runChecks 128 = true := by decide +kernel
private theorem checked129 : runChecks 129 = true := by decide +kernel
private theorem checked137 : runChecks 137 = true := by decide +kernel
private theorem checked139 : runChecks 139 = true := by decide +kernel
private theorem checked178 : runChecks 178 = true := by decide +kernel
private theorem checked179 : runChecks 179 = true := by decide +kernel

private theorem certified_small (q : ℕ) (hq : q ∈ exceptionList) : smallCheck q := by
  apply reflectsChecks
  simp only [exceptionList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ checked37
  · exact h.symm ▸ checked43
  · exact h.symm ▸ checked47
  · exact h.symm ▸ checked49
  · exact h.symm ▸ checked53
  · exact h.symm ▸ checked59
  · exact h.symm ▸ checked79
  · exact h.symm ▸ checked86
  · exact h.symm ▸ checked89
  · exact h.symm ▸ checked94
  · exact h.symm ▸ checked96
  · exact h.symm ▸ checked97
  · exact h.symm ▸ checked98
  · exact h.symm ▸ checked128
  · exact h.symm ▸ checked129
  · exact h.symm ▸ checked137
  · exact h.symm ▸ checked139
  · exact h.symm ▸ checked178
  · exact h.symm ▸ checked179

private theorem same_grid_count_ordered {p b q : ℕ} (hq : 0 < q) (hr : ¬ q ∣ modulus)
    (hp : 0 < p) (hb : 0 < b) (hpb : p < b) (hbq : b < q)
    (hc : Nat.Coprime p q) (hd : Nat.Coprime b q) :
    59 * q ≤ 500 * (hitSet q p q ∪ hitSet q b q).card := by
  have h31 := (denominator_bound hq hr).1
  have structural (h : numericGap p b q ∧ (p + b = q → companionGap q)) :
      59 * q ≤ 500 * (hitSet q p q ∪ hitSet q b q).card := by
    have hn := h.1
    unfold numericGap at hn
    simp only [window_len_eq] at hn
    exact same_grid_structural h31 hp hb (hpb.trans hbq) hbq hpb.ne hc hd hn h.2
  by_cases H : numericGap p b q ∧ (p + b = q → companionGap q)
  · exact structural H
  · have hgeneral : ¬ ((q / 10 + 1) / 2 + 2 * ((59 * q - 1) / 500) < 3 * (q / 10) ∧
        companionGap q) := by
      intro h
      have h1 := (win_card_bounds p q).1
      have h2 := (win_card_bounds b q).1
      apply H
      refine ⟨?_, fun _ => h.2⟩
      unfold numericGap
      rw [window_len_eq, window_len_eq]
      omega
    have hq180 : q < 180 := by
      by_contra! hh
      apply hgeneral
      constructor
      · by_cases h190 : q ≥ 190
        · omega
        · interval_cases q <;> decide
      · unfold companionGap
        omega
    have hh := certified_small q (exception_bound ⟨q, hq180⟩ h31 hr hgeneral)
      ⟨p, hpb.trans hbq⟩ ⟨b, hbq⟩ hp hb hpb hc hd H
    have he : hitSet q p q ∪ hitSet q b q =
        (Finset.range q).filter (fun k => hits p q k ∨ hits b q k) := by
      ext k
      simp only [hitSet, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [he]
    exact hh

private theorem same_grid_count {p b q : ℕ} (hq : 0 < q) (hr : ¬ q ∣ modulus)
    (hp : 0 < p) (hb : 0 < b) (hpq : p < q) (hbq : b < q) (hpb : p ≠ b)
    (hc : Nat.Coprime p q) (hd : Nat.Coprime b q) :
    59 * q ≤ 500 * (hitSet q p q ∪ hitSet q b q).card := by
  rcases lt_or_gt_of_ne hpb with h | h
  · exact same_grid_count_ordered hq hr hp hb h hbq hc hd
  · rw [Finset.union_comm]
    exact same_grid_count_ordered hq hr hb hp h hpq hd hc

private theorem union_period {a p b q : ℕ} (ha : 0 < a) (hq : 0 < q) (hd : q ∣ a) :
    density a (hitSet a p q ∪ hitSet a b q) =
      density q (hitSet q p q ∪ hitSet q b q) := by
  have he (v : ℕ) : hitSet v p q ∪ hitSet v b q =
      (Finset.range v).filter (fun k => hits p q k ∨ hits b q k) := by
    ext k
    simp only [hitSet, Finset.mem_union, Finset.mem_filter]
    tauto
  have hp : Function.Periodic (fun k => hits p q k ∨ hits b q k) q := by
    intro k
    change (hits p q (k + q) ∨ hits b q (k + q)) = (hits p q k ∨ hits b q k)
    rw [hit_periodic p hq k, hit_periodic b hq k]
  obtain ⟨m, hm⟩ := hd
  have hm' : (0 : ℝ) < m := by
    exact_mod_cast Nat.pos_of_ne_zero (show m ≠ 0 from fun h => by simp [hm, h] at ha)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold density
  rw [he, he, hm, mul_comm q m, filter_count_mul _ hq hp]
  push_cast
  field_simp

private noncomputable def discarded (d : Fin 11 → ℕ) (hd : ∀ i, 0 < d i)
    (i : Fin 11) : Finset ℕ := by
  classical
  exact (Finset.range (d i)).filter (fun k =>
    ∃ j, let R := reduceSpeed (hd i) (hd j); hits R.p R.q k)

private theorem discard_subset {d : Fin 11 → ℕ} (hd : ∀ i, 0 < d i) (i j : Fin 11) :
    let R := reduceSpeed (hd i) (hd j)
    hitSet (d i) R.p R.q ⊆ discarded d hd i := by
  classical
  intro R k hk
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨h1, j, h2⟩

private theorem density_mono {a : ℕ} {S T : Finset ℕ} (h : S ⊆ T) :
    density a S ≤ density a T := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (by positivity)

private theorem reduced_eq_numerator {a b c : ℕ} (A : Reduction a b) (B : Reduction a c)
    (hq : A.q = B.q) (hp : A.p = B.p) : b = c := by
  have he := A.base_eq.symm.trans B.base_eq
  have he' : A.q * A.scale = A.q * B.scale := by simpa only [← hq] using he
  have hs := Nat.eq_of_mul_eq_mul_left A.q_pos he'
  calc
    b = A.p * A.scale := A.other_eq
    _ = B.p * B.scale := congrArg₂ (· * ·) hp hs
    _ = c := B.other_eq.symm

private theorem discard_rate {d : Fin 11 → ℕ} (hd : ∀ i, 0 < d i)
    (hg : Finset.univ.gcd d = 1) {i : Fin 11} (hi : modulus < d i) :
    (3 : ℝ) / 37 ≤ density (d i) (discarded d hd i) := by
  obtain ⟨j, hj⟩ := large_reduction hd hg hi
  exact (base_density (reduceSpeed (hd i) (hd j)) (hd i) hj).trans
    (density_mono (discard_subset hd i j))

private theorem discard_rate_two {d : Fin 11 → ℕ} (hd : ∀ i, 0 < d i)
    (hdi : Function.Injective d) (hg : Finset.univ.gcd d = 1) {i j k : Fin 11}
    (hi : modulus < d i) (hj : d j < d i) (hk : d k < d i) (hjk : j ≠ k) :
    (59 : ℝ) / 500 ≤ density (d i) (discarded d hd i) := by
  obtain ⟨l, hl⟩ := large_reduction hd hg hi
  let A := reduceSpeed (hd i) (hd l)
  let B := reduceSpeed (hd i) (hd j)
  let C := reduceSpeed (hd i) (hd k)
  by_cases hab : A.q = B.q
  · by_cases hac : A.q = C.q
    · have hbc := hab.symm.trans hac
      have hbp : B.p ≠ C.p := fun e => hjk (hdi (reduced_eq_numerator B C hbc e))
      have hq : ¬ B.q ∣ modulus := hab ▸ hl
      have hdp : B.q ∣ d i := ⟨B.scale, B.base_eq⟩
      have hcard := same_grid_count B.q_pos hq B.p_pos C.p_pos (reduced_smaller B hj)
        (show C.p < B.q from hbc.symm ▸ reduced_smaller C hk) hbp B.p_coprime
        (show Nat.Coprime C.p B.q from hbc.symm ▸ C.p_coprime)
      have hf : (59 : ℝ) / 500 ≤ density B.q (hitSet B.q B.p B.q ∪ hitSet B.q C.p B.q) := by
        unfold density
        have hq' : (0 : ℝ) < B.q := by exact_mod_cast B.q_pos
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 500) hq']
        simpa only [mul_comm] using (show (59 : ℝ) * B.q ≤
          500 * ((hitSet B.q B.p B.q ∪ hitSet B.q C.p B.q).card : ℝ) by exact_mod_cast hcard)
      have he : density (d i) (hitSet (d i) B.p B.q ∪ hitSet (d i) C.p C.q) =
          density B.q (hitSet B.q B.p B.q ∪ hitSet B.q C.p B.q) := by
        conv_lhs => rw [← hbc]
        exact union_period (hd i) B.q_pos hdp
      exact (he.symm ▸ hf).trans (density_mono (Finset.union_subset
        (discard_subset hd i j) (discard_subset hd i k)))
    · exact (distinct_grid_density (hd i) A C hk hl hac).trans
        (density_mono (Finset.union_subset (discard_subset hd i l) (discard_subset hd i k)))
  · exact (distinct_grid_density (hd i) A B hj hl hab).trans
      (density_mono (Finset.union_subset (discard_subset hd i l) (discard_subset hd i j)))

private noncomputable def remaining (d : Fin 11 → ℕ) (hd : ∀ i, 0 < d i) (i : Fin 11) :
    Finset ℕ :=
  Finset.range (d i) \ discarded d hd i

private theorem remaining_card (d : Fin 11 → ℕ) (hd : ∀ i, 0 < d i) (i : Fin 11) :
    (remaining d hd i).card + (discarded d hd i).card = d i := by
  have hsub : discarded d hd i ⊆ Finset.range (d i) := Finset.filter_subset _ _
  rw [remaining, Finset.card_sdiff_add_card_eq_card hsub, Finset.card_range]

private theorem good_cover (d : Fin 11 → ℕ) (hd : ∀ i, 0 < d i) :
    let starts : Set ℝ := {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ gapGood d x ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Set.Ioo x (x + ε), gapGood d y}
    starts.Finite ∧ starts.ncard ≤ ∑ i, (remaining d hd i).card := by
  classical
  intro starts
  let C : Finset ℝ := Finset.univ.biUnion (fun i => (remaining d hd i).image (endpoint (d i)))
  have hsub : starts ⊆ (↑C : Set ℝ) := by
    intro x hx
    obtain ⟨h01, hb, ε, hε, hgood⟩ := hx
    obtain ⟨i, k, hk, rfl⟩ := start_endpoint hd h01 hb hε hgood
    have hmem : k ∈ remaining d hd i := by
      apply Finset.mem_sdiff.mpr
      refine ⟨hk, ?_⟩
      intro hk'
      obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hk'
      exact excluded hd (reduceSpeed (hd i) (hd j)) hj hε hgood
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, hmem, rfl⟩⟩
  refine ⟨C.finite_toSet.subset hsub, ?_⟩
  calc
    starts.ncard ≤ (↑C : Set ℝ).ncard := Set.ncard_le_ncard hsub C.finite_toSet
    _ = C.card := Set.ncard_coe_finset C
    _ ≤ ∑ i : Fin 11, ((remaining d hd i).image (endpoint (d i))).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)

private noncomputable def weight (i : Fin 11) : ℝ :=
  if i.val < 2 then 3 / 37 else 59 / 500

/-- The nine larger speeds compensate for the smaller discard rate on the first two. -/
private theorem weighted_budget (x : Fin 11 → ℝ) (hx : Monotone x) (h0 : 0 ≤ x 0) :
    ∑ i, x i ≤ 9 * ∑ i, weight i * x i := by
  have h01 : x 0 ≤ x 1 := hx (by decide)
  have h1 : 0 ≤ x 1 := h0.trans h01
  have htail : 9 * x 1 ≤ ∑ i : Fin 9, x i.succ.succ := by
    calc
      _ = ∑ _ : Fin 9, x 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hx (by
        change (1 : ℕ) ≤ i.val.succ.succ
        omega)
  rw [Fin.sum_univ_succ (f := x), Fin.sum_univ_succ (f := fun i : Fin 10 => x i.succ),
    Fin.sum_univ_succ (f := fun i : Fin 11 => weight i * x i),
    Fin.sum_univ_succ (f := fun i : Fin 10 => weight i.succ * x i.succ)]
  have hw0 : weight 0 = 3 / 37 := by norm_num [weight]
  have hw1 : weight (Fin.succ (0 : Fin 10)) = 3 / 37 := by norm_num [weight]
  have hw (i : Fin 9) : weight i.succ.succ = 59 / 500 := by
    unfold weight
    apply ite_eq_right
    change ¬ i.val.succ.succ < 2
    omega
  simp only [hw0, hw1, hw, ← Finset.mul_sum]
  change x 0 + (x 1 + ∑ i : Fin 9, x i.succ.succ) ≤
    9 * (3 / 37 * x 0 + (3 / 37 * x 1 + 59 / 500 * ∑ i : Fin 9, x i.succ.succ))
  linarith only [h01, h1, htail]

private theorem count_budget (d : Fin 11 → ℕ) (hd : ∀ i, 0 < d i)
    (hdi : Function.Injective d) (hg : Finset.univ.gcd d = 1) :
    9 * (∑ i, (remaining d hd i).card) ≤ 8 * (∑ i, d i) + 11 * modulus := by
  classical
  let D := Finset.univ.image d
  have hD : D.card = 11 := by simp [D, Finset.card_image_of_injective _ hdi]
  let f : Fin 11 → D := fun i => ⟨d i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => hdi (congrArg Subtype.val h)
    · intro y
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp y.property
      exact ⟨i, Subtype.ext he⟩
  let e : Fin 11 ≃ Fin 11 := (D.orderIsoOfFin hD).toEquiv.trans (Equiv.ofBijective f hf).symm
  have he (i : Fin 11) : d (e i) = D.orderEmbOfFin hD i := by
    change (f ((Equiv.ofBijective f hf).symm ((D.orderIsoOfFin hD) i))).val = _
    exact congrArg Subtype.val ((Equiv.ofBijective f hf).apply_symm_apply _)
  have hmono : StrictMono (fun i => d (e i)) := by
    intro i j h
    change d (e i) < d (e j)
    rw [he, he]
    exact (D.orderEmbOfFin hD).strictMono h
  let x (i : Fin 11) : ℝ := max 0 ((d (e i) : ℝ) - modulus)
  have hx : Monotone x := by
    intro i j hij
    apply max_le_max le_rfl
    have hh := hmono.monotone hij
    exact sub_le_sub_right (by exact_mod_cast hh) _
  have hm (i : Fin 11) : (d (e i) : ℝ) ≤ x i + modulus := by
    have hh := le_max_right (0 : ℝ) ((d (e i) : ℝ) - modulus)
    change (d (e i) : ℝ) - modulus ≤ x i at hh
    linarith
  have hdr (i : Fin 11) : weight i * x i ≤ ((discarded d hd (e i)).card : ℝ) := by
    by_cases hi : modulus < d (e i)
    · have hh : (modulus : ℝ) < d (e i) := by exact_mod_cast hi
      have hx' : x i ≤ (d (e i) : ℝ) := by
        apply max_le (by positivity)
        linarith [show (0 : ℝ) ≤ modulus by positivity]
      have hw : (0 : ℝ) ≤ weight i := by unfold weight; split <;> norm_num
      have hr : weight i ≤ density (d (e i)) (discarded d hd (e i)) := by
        unfold weight
        split
        · exact discard_rate hd hg hi
        · rename_i hh
          have h0' : (0 : Fin 11) < i := by change 0 < i.val; omega
          have h1' : (1 : Fin 11) < i := by change 1 < i.val; omega
          exact discard_rate_two hd hdi hg hi (hmono h0') (hmono h1') (e.injective.ne (by decide))
      unfold density at hr
      have hde : (0 : ℝ) < d (e i) := by exact_mod_cast hd (e i)
      exact (mul_le_mul_of_nonneg_left hx' hw).trans ((le_div_iff₀ hde).mp hr)
    · have hh : (d (e i) : ℝ) ≤ modulus := by exact_mod_cast Nat.le_of_not_gt hi
      have hx' : x i = 0 := max_eq_left (sub_nonpos.mpr hh)
      simp [hx']
  have hsumx := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 11))) => hm i)
  rw [Finset.sum_add_distrib] at hsumx
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumx
  norm_num only [Nat.cast_ofNat] at hsumx
  have hsumd := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 11))) => hdr i)
  have hw := weighted_budget x hx (le_max_left _ _)
  have heq : (∑ i, ((remaining d hd (e i)).card : ℝ)) +
      (∑ i, ((discarded d hd (e i)).card : ℝ)) = ∑ i, (d (e i) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by exact_mod_cast remaining_card d hd (e i))
  have hbound : 9 * (∑ i, ((remaining d hd (e i)).card : ℝ)) ≤
      8 * (∑ i, (d (e i) : ℝ)) + 11 * (modulus : ℝ) := by
    linarith only [hsumx, hsumd, hw, heq]
  rw [e.sum_comp (fun i => ((remaining d hd i).card : ℝ)),
    e.sum_comp (fun i => (d i : ℝ))] at hbound
  exact_mod_cast hbound

end StrongGap

theorem Conjectures.LonelyRunner.PrimitiveSpeedStrongGapCount : (by
  classical
  exact
    ∀ d : Fin 11 → ℕ, Function.Injective d → (∀ i, 0 < d i) →
    Finset.univ.gcd d = 1 →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let good : ℝ → Prop := fun x => ∀ i, 1 / 20 < ρ ((d i : ℝ) * x)
    let starts : Set ℝ := {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ ¬ good x ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Set.Ioo x (x + ε), good y}
    starts.Finite ∧ 9 * starts.ncard ≤ 8 * (∑ i, d i) + 11 * 2329089562800) := by
  intro d hdi hd hg
  obtain ⟨hf, hc⟩ := StrongGap.good_cover d hd
  exact ⟨hf, (Nat.mul_le_mul_left 9 hc).trans (StrongGap.count_budget d hd hdi hg)⟩
