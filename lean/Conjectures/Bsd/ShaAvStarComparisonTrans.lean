import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarMixtureEntry
import Conjectures.Bsd.ShaAvStarErrorSum
import Conjectures.Bsd.ShaAvStarSmallError
import Conjectures.Bsd.ShaAvStarParamMono

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor (Layout tpow)
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

private theorem starSmallSum {I : Type} [Fintype I] {k q : ℕ}
    (hc : Fintype.card I ≤ 2 ^ q) (w : I → ℚ) (hw : ∀ i, Small k (w i)) :
    Small (k + q) (∑ i, w i) := by
  constructor
  · have hcast : (Fintype.card I : ℚ) ≤ (2 : ℚ) ^ q := by exact_mod_cast hc
    calc
      _ ≤ ∑ i, |w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I, (2 : ℚ) ^ k := Finset.sum_le_sum (fun i _ => (hw i).1)
      _ = (Fintype.card I : ℚ) * 2 ^ k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℚ) ^ q * 2 ^ k := mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = _ := by rw [pow_add, mul_comm]
  · choose a ha using fun i => (hw i).2
    refine ⟨(∑ i, a i) * 2 ^ q, ?_⟩
    rw [pow_add, ← mul_assoc, Finset.sum_mul, Int.cast_mul, Int.cast_sum]
    simp only [ha, Int.cast_pow, Int.cast_ofNat]

private theorem starLowerError {S X Y : Type} {b b' k r : ℕ}
    {L : Layout S X} {t : X → ℚ} {M : Layout S Y} {v : Y → ℚ}
    (hb : b' ≤ b) (h : Approx b k r L t M v) : Approx b' k r L t M v := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨f, hf, fun x =>
    Conjectures.Bsd.ShaAvStarSmallError.2.2.2.2.2.2.2.2.1 hb _ (he x)⟩

private theorem starPureComp :
    ∀ {S X Y Z : Type} [Fintype S] [Fintype Y] [Nonempty Y]
      (L : Layout S X) (M : Layout S Y) (N : Layout S Z)
      [∀ s, DecidableRel (M.rel s)] (k k' q : ℕ) (f : X × Y → ℚ) (g : Y × Z → ℚ),
      (∀ s, Fintype.card (Quotient ⟨M.rel s, M.equivalence s⟩) ≤ 2 ^ q) →
      Pure k (L.prod M) f →
      Pure k' (M.prod N) g →
      Pure (k + k' + q) (L.prod N) (fun p => ∑ y, f (p.1, y) * g (y, p.2)) := by
  intro S X Y Z _ _ _ L M N inst k k' q f g hc hf hg
  let legFinite : ∀ s, Fintype (M.Leg s) := fun s =>
    inferInstanceAs (Fintype (Quotient ⟨M.rel s, M.equivalence s⟩))
  classical
  obtain ⟨a, aloc, asmall, af⟩ := hf
  obtain ⟨b, bloc, bsmall, bg⟩ := hg
  let term (p : X × Z) (s : S) (i : M.Leg s) :=
    a s (p.1, i.out) * b s (i.out, p.2)
  refine ⟨fun s p => ∑ i : M.Leg s, term p s i, ?_, ?_, ?_⟩
  · intro s p p' h
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg₂ (· * ·)
      (aloc s (p.1, i.out) (p'.1, i.out) ⟨h.1, M.refl s _⟩)
      (bloc s (i.out, p.2) (i.out, p'.2) ⟨M.refl s _, h.2⟩)
  · intro s p
    refine starSmallSum (k := k + k') (q := q) (I := M.Leg s) (hc s) (term p s) ?_
    intro i
    exact Conjectures.Bsd.ShaAvStarSmallError.2.2.2.2.1 k k' _ _
      (asmall s (p.1, i.out)) (bsmall s (i.out, p.2))
  · intro p
    rw [finprod_eq_prod_of_fintype, Fintype.prod_sum (term p)]
    refine Fintype.sum_equiv M.legEquiv _ _ ?_
    intro y
    rw [af (p.1, y), bg (y, p.2), finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hy : M.rel s y (M.legEquiv y s).out :=
      (M.coord_eq_iff s _ _).mp (M.coord_out s (M.coord s y)).symm
    exact congrArg₂ (· * ·)
      (aloc s (p.1, y) (p.1, (M.legEquiv y s).out) ⟨L.refl s _, hy⟩)
      (bloc s (y, p.2) ((M.legEquiv y s).out, p.2) ⟨hy, N.refl s _⟩)

private theorem starMixComp :
    ∀ {S X Y Z : Type} [Fintype S] [Fintype Y] [Nonempty Y]
      (L : Layout S X) (M : Layout S Y) (N : Layout S Z)
      [∀ s, DecidableRel (M.rel s)] (k k' r r' q : ℕ) (f : X × Y → ℚ) (g : Y × Z → ℚ),
      (∀ s, Fintype.card (Quotient ⟨M.rel s, M.equivalence s⟩) ≤ 2 ^ q) →
      Mixture k r (L.prod M) f →
      Mixture k' r' (M.prod N) g →
      Mixture (k + k' + q) (r + r') (L.prod N) (fun p => ∑ y, f (p.1, y) * g (y, p.2)) := by
  intro S X Y Z _ _ _ L M N inst k k' r r' q f g hc hf hg
  obtain ⟨I, fi, a, hi, ha, af⟩ := hf
  obtain ⟨J, fj, b, hj, hb, bg⟩ := hg
  let w (ij : I × J) (p : X × Z) :=
    ∑ y, a ij.1 (p.1, y) * b ij.2 (y, p.2)
  refine ⟨I × J, inferInstance, w, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul hi hj
  · intro ij
    exact starPureComp L M N k k' q (a ij.1) (b ij.2) hc (ha ij.1) (hb ij.2)
  · intro p
    simp only [af, bg, Fintype.sum_mul_sum, Fintype.sum_prod_type, w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]

private theorem starApproxComp :
    ∀ {S X Y Z : Type} [Fintype S] [Fintype Y] [Fintype Z] [Nonempty Y] {b' k k' r r' m q qh : ℕ}
      (L : Layout S X) (t : X → ℚ) (M : Layout S Y) (v : Y → ℚ) (N : Layout S Z) (u : Z → ℚ)
      [∀ s, DecidableRel (M.rel s)], r + k * Fintype.card S ≤ m →
      Fintype.card Y ≤ 2 ^ q →
      (∀ s, Fintype.card (Quotient ⟨M.rel s, M.equivalence s⟩) ≤ 2 ^ qh) →
      Approx (b' + 1) k r L t M v →
      Approx (b' + 1 + m + q) k' r' M v N u →
      Approx b' (k + k' + qh) (r + r') L t N u := by
  intro S X Y Z _ _ _ _ b' k k' r r' m q qh L t M v N u inst hm hc hs h₁ h₂
  obtain ⟨f, hf, ef, entries⟩ :=
    Conjectures.Bsd.ShaAvStarMixtureEntry.2.2.2.2 (b' + 1) k r L t M v h₁
  obtain ⟨g, hg, eg⟩ := h₂
  let w (p : X × Z) := ∑ y, f (p.1, y) * g (y, p.2)
  refine ⟨w, starMixComp L M N k k' r r' qh f g hs hf hg, ?_⟩
  intro x
  have hentry (y : Y) : Small m (f (x, y)) := by
    obtain ⟨habs, a, ha⟩ := entries (x, y)
    constructor
    · rw [← pow_mul, ← pow_add] at habs
      exact habs.trans (pow_le_pow_right₀ (by norm_num) hm)
    · rw [← pow_mul] at ha
      have hkm : k * Fintype.card S ≤ m := by omega
      refine ⟨a * 2 ^ (m - k * Fintype.card S), ?_⟩
      have hpow : (2 : ℚ) ^ m =
          2 ^ (k * Fintype.card S) * 2 ^ (m - k * Fintype.card S) := by
        rw [← pow_add, Nat.add_sub_cancel' hkm]
      rw [hpow, ← mul_assoc, ha]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have happ : applyK w u x = applyK f (applyK g u) x := by
    simp only [applyK, finsum_eq_sum_of_fintype, w, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have he := Conjectures.Bsd.ShaAvStarErrorSum.2.1 (b' := b' + 1) (m := m) (q := q)
    hc f v (applyK g u) x (fun y => (hentry y).1) (fun y => (hentry y).2) eg
  rw [happ, show t x - applyK f (applyK g u) x =
    (t x - applyK f v x) + (applyK f v x - applyK f (applyK g u) x) by ring]
  exact Conjectures.Bsd.ShaAvStarSmallError.2.2.2.2.2.2.2.2.2.1 b' _ _ (ef x) he

private theorem starLegPow :
    ∀ {S Y : Type} [Fintype Y] (M : Layout S Y)
      [∀ s, DecidableRel (M.rel s)] (n q : ℕ)
      [∀ s, DecidableRel ((M.pow n).rel s)],
      (∀ s, Fintype.card (Quotient ⟨M.rel s, M.equivalence s⟩) ≤ 2 ^ q) →
      ∀ s, Fintype.card (Quotient ⟨(M.pow n).rel s, (M.pow n).equivalence s⟩) ≤ 2 ^ (n * q) := by
  intro S Y _ M inst n q instPow hc s
  let project : Quotient ⟨(M.pow n).rel s, (M.pow n).equivalence s⟩ →
      Fin n → Quotient ⟨M.rel s, M.equivalence s⟩ :=
    fun a i => M.coord s (a.out i)
  have hinj : Function.Injective project := by
    intro a b h
    have hab : (M.pow n).rel s a.out b.out := fun i =>
      (M.coord_eq_iff s (a.out i) (b.out i)).mp (congrFun h i)
    exact ((M.pow n).coord_out s a).symm.trans
      (((M.pow n).coord_eq_iff s _ _).mpr hab |>.trans ((M.pow n).coord_out s b))
  refine (Fintype.card_le_of_injective project hinj).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.mul_comm n q, pow_mul]
  exact Nat.pow_le_pow_left (hc s) n

private theorem starComparisonComp :
    ∀ {S X Y Z : Type} [Finite S] [Finite X] [Finite Y] [Finite Z] [Nonempty Y]
      (L : Layout S X) (t : X → ℚ) (M : Layout S Y) (v : Y → ℚ) (N : Layout S Z) (u : Z → ℚ), Comparison L t M v →
      Comparison M v N u →
      Comparison L t N u := by
  intro S X Y Z _ _ _ _ _ L t M v N u h₁ h₂ c hc
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Z
  let q := Fintype.card Y
  obtain ⟨k, hk⟩ := h₁ (c + c) (by omega)
  let a := 1 + k * Fintype.card S
  let d := c + c + a + q
  have hd : c + c ≤ d := by unfold d; omega
  obtain ⟨k', hk'⟩ := h₂ d (by omega)
  refine ⟨k + k' + q, ?_⟩
  filter_upwards [hk, hk', Filter.eventually_gt_atTop (0 : ℕ)] with n hf hg hn
  have hprec : c * n + 1 ≤ (c + c) * n := by
    rw [Nat.add_mul]
    have hpos := Nat.mul_pos hc hn
    omega
  have hprec' : c * n + 1 + a * n + q * n ≤ d * n := by
    unfold d
    rw [Nat.add_mul (c + c + a), Nat.add_mul (c + c)]
    exact Nat.add_le_add (Nat.add_le_add hprec le_rfl) le_rfl
  have hsize : n / (c + c) + k * n * Fintype.card S ≤ a * n := by
    unfold a
    rw [Nat.add_mul, one_mul, Nat.mul_right_comm k (Fintype.card S) n]
    exact Nat.add_le_add (Nat.div_le_self n _) le_rfl
  have hcard : Fintype.card (Fin n → Y) ≤ 2 ^ (q * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    have hq : Fintype.card Y < 2 ^ q := Nat.lt_two_pow_self
    exact Nat.pow_le_pow_left hq.le n
  let decPow : ∀ s, DecidableRel ((M.pow n).rel s) :=
    fun _ _ _ => Classical.propDecidable _
  have hleg : ∀ s, Fintype.card (Quotient
      ⟨(M.pow n).rel s, (M.pow n).equivalence s⟩) ≤ 2 ^ (q * n) := by
    intro s
    exact (Fintype.card_quotient_le
      (⟨(M.pow n).rel s, (M.pow n).equivalence s⟩ : Setoid (Fin n → Y))).trans hcard
  have hr : n / (c + c) + n / d ≤ n / c := by
    have hdiv : n / d ≤ n / (c + c) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < c + c)).mpr
        ((Nat.mul_le_mul_left _ hd).trans (Nat.div_mul_le_self n d))
    apply (Nat.le_div_iff_mul_le hc).mpr
    calc
      _ ≤ (n / (c + c) + n / (c + c)) * c :=
        Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl hdiv)
      _ = n / (c + c) * (c + c) := by rw [Nat.add_mul, Nat.mul_add]
      _ ≤ n := Nat.div_mul_le_self n _
  have hcomp := starApproxComp (b' := c * n) (k := k * n) (k' := k' * n)
    (r := n / (c + c)) (r' := n / d) (m := a * n) (q := q * n) (qh := q * n)
    (L.pow n) (tpow t n) (M.pow n) (tpow v n) (N.pow n) (tpow u n)
    hsize hcard hleg (starLowerError hprec hf) (starLowerError hprec' hg)
  have hcost : k * n + k' * n + q * n ≤ (k + k' + q) * n := by
    rw [Nat.add_mul, Nat.add_mul]
  exact Conjectures.Bsd.ShaAvStarParamMono.2.2 (c * n) _ _ _ _ hcost hr
    (L.pow n) (tpow t n) (N.pow n) (tpow u n) hcomp

theorem Conjectures.Bsd.ShaAvStarComparisonTrans : (((∀ {S X Y Z : Type} [Fintype S] [Fintype Y] [Nonempty Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) [∀ s, DecidableRel (M.rel s)] (k k' q : ℕ) (f : X × Y → ℚ) (g : Y × Z → ℚ), (∀ s, Fintype.card (Quotient ⟨M.rel s, M.equivalence s⟩) ≤ 2 ^ q) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k (L.prod M) f → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k' (M.prod N) g → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure (k + k' + q) (L.prod N) (fun p => ∑ y, f (p.1, y) * g (y, p.2))) ∧ (∀ {S X Y Z : Type} [Fintype S] [Fintype Y] [Nonempty Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) [∀ s, DecidableRel (M.rel s)] (k k' r r' q : ℕ) (f : X × Y → ℚ) (g : Y × Z → ℚ), (∀ s, Fintype.card (Quotient ⟨M.rel s, M.equivalence s⟩) ≤ 2 ^ q) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r (L.prod M) f → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k' r' (M.prod N) g → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture (k + k' + q) (r + r') (L.prod N) (fun p => ∑ y, f (p.1, y) * g (y, p.2))) ∧ (∀ {S X Y Z : Type} [Fintype S] [Fintype Y] [Fintype Z] [Nonempty Y] {b' k k' r r' m q qh : ℕ} (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (v : Y → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (u : Z → ℚ) [∀ s, DecidableRel (M.rel s)], r + k * Fintype.card S ≤ m → Fintype.card Y ≤ 2 ^ q → (∀ s, Fintype.card (Quotient ⟨M.rel s, M.equivalence s⟩) ≤ 2 ^ qh) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (b' + 1) k r L t M v → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (b' + 1 + m + q) k' r' M v N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b' (k + k' + qh) (r + r') L t N u) ∧ (∀ {S Y : Type} [Fintype Y] (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) [∀ s, DecidableRel (M.rel s)] (n q : ℕ) [∀ s, DecidableRel ((M.pow n).rel s)], (∀ s, Fintype.card (Quotient ⟨M.rel s, M.equivalence s⟩) ≤ 2 ^ q) → ∀ s, Fintype.card (Quotient ⟨(M.pow n).rel s, (M.pow n).equivalence s⟩) ≤ 2 ^ (n * q)) ∧ (∀ {S X Y Z : Type} [Finite S] [Finite X] [Finite Y] [Finite Z] [Nonempty Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (v : Y → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (u : Z → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M v → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison M v N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u))) := by
  exact ⟨@starPureComp, @starMixComp, @starApproxComp, @starLegPow, @starComparisonComp⟩
