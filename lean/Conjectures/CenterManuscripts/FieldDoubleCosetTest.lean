import Conjectures.CenterManuscripts.FieldZeroDimensionalList

/- Taoyu Zhu, Hilbert X in Two Variables, number fields, Arithmetic Inputs
   (53bd725dcc). We use the verified FieldZeroDimensionalList solver and
   ZSearch.poly, and @wuumark's FieldSystemVerification arithmetic via
   FieldSysCommon (Apache-2.0). The duplication identities are from Mathlib's
   WeierstrassCurve.Affine.Formula and Point (Apache 2.0). -/

namespace DoubleCoset
noncomputable section
open FieldSysCommon Computable
open WeierstrassCurve WeierstrassCurve.Affine

abbrev CurveCode := A × A × A × A × A
abbrev U := Option (A × A)
abbrev Input := (A × CurveCode) × U × U
abbrev Target := Bool × A × A
abbrev Coeff := (A × A × A × A × A) × A × A × A

def minus (u v : A) := addA u (mulA [-1] v)

lemma minusC : Computable₂ minus :=
  (addAC.comp fst (mulAC.comp (const [-1]) snd)).to₂

-- The flag records cases known to be doubles. Otherwise the two codes
-- give a numerator and nonzero denominator for the x-coordinate of P + Q.
def target (t : Input) : Target :=
  let p := t.2.1.getD ([], [])
  let q := t.2.2.getD ([], [])
  let dx := minus p.1 q.1
  let dy := minus p.2 q.2
  let d := mulA dx dx
  let n := minus (addA (mulA dy dy) (mulA t.1.2.1 (mulA dy dx)))
    (mulA (addA (addA t.1.2.2.1 p.1) q.1) d)
  bif t.2.1.isSome then
    bif t.2.2.isSome then
      bif eqA t.1.1 p.1 q.1 then (true, [], [1]) else (false, n, d)
    else (false, p.1, [1])
  else bif t.2.2.isSome then (false, q.1, [1]) else (true, [], [1])

lemma targetC : Computable target := by
  have u : Computable (fun t : Input => t.2.1) := fst.comp snd
  have v : Computable (fun t : Input => t.2.2) := snd.comp snd
  have p := Computable.option_getD u (const ([], []))
  have q := Computable.option_getD v (const ([], []))
  have x := fst.comp p
  have y := fst.comp q
  have dx := minusC.comp x y
  have dy := minusC.comp (snd.comp p) (snd.comp q)
  have d := mulAC.comp dx dx
  have b : Computable (fun t : Input => t.1.2.1) := fst.comp (snd.comp fst)
  have c : Computable (fun t : Input => t.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have n := minusC.comp (addAC.comp (mulAC.comp dy dy) (mulAC.comp b (mulAC.comp dy dx)))
    (mulAC.comp (addAC.comp (addAC.comp c x) y) d)
  have same := eqAC.comp ((fst.comp fst).pair (x.pair y))
  have cv := Primrec.option_isSome.to_comp.comp v
  exact Computable.cond (Primrec.option_isSome.to_comp.comp u)
    (Computable.cond cv
      (Computable.cond same (const (true, [], [1])) ((const false).pair (n.pair d)))
      ((const false).pair (x.pair (const [1]))))
    (Computable.cond cv ((const false).pair (y.pair (const [1]))) (const (true, [], [1])))

def coefficients (t : CurveCode × Target) : Coeff :=
  let b := t.1.1
  let c := t.1.2.1
  let d := t.1.2.2.1
  let e := t.1.2.2.2.1
  let f := t.1.2.2.2.2
  let n := t.2.2.1
  let m := t.2.2.2
  let b2 := addA (mulA b b) (mulA [4] c)
  let b4 := addA (mulA [2] e) (mulA b d)
  let b6 := addA (mulA d d) (mulA [4] f)
  let b8 := minus (addA (minus (mulA b2 f) (mulA (mulA b d) e))
    (mulA c (mulA d d))) (mulA e e)
  let k := mulA [2] b4
  ((m, mulA [-4] n, minus (mulA (mulA [-1] m) b4) (mulA n b2),
    minus (mulA (mulA [-2] m) b6) (mulA n k),
    minus (mulA (mulA [-1] m) b8) (mulA n b6)), b2, k, b6)

lemma coefficientsC : Computable coefficients := by
  let V := CurveCode × Target
  have b : Computable (fun t : V => t.1.1) := fst.comp fst
  have c : Computable (fun t : V => t.1.2.1) := fst.comp (snd.comp fst)
  have g : Computable (fun t : V => t.1.2.2) := snd.comp (snd.comp fst)
  have d := fst.comp g
  have e := fst.comp (snd.comp g)
  have f := snd.comp (snd.comp g)
  have n : Computable (fun t : V => t.2.2.1) := fst.comp (snd.comp snd)
  have m : Computable (fun t : V => t.2.2.2) := snd.comp (snd.comp snd)
  have b2 := addAC.comp (mulAC.comp b b) (mulAC.comp (const [4]) c)
  have b4 := addAC.comp (mulAC.comp (const [2]) e) (mulAC.comp b d)
  have b6 := addAC.comp (mulAC.comp d d) (mulAC.comp (const [4]) f)
  have b8 := minusC.comp (addAC.comp
    (minusC.comp (mulAC.comp b2 f) (mulAC.comp (mulAC.comp b d) e))
    (mulAC.comp c (mulAC.comp d d))) (mulAC.comp e e)
  have k := mulAC.comp (const [2]) b4
  have neg := mulAC.comp (const [-1]) m
  have r := minusC.comp (mulAC.comp neg b4) (mulAC.comp n b2)
  have s := minusC.comp (mulAC.comp (mulAC.comp (const [-2]) m) b6) (mulAC.comp n k)
  have w := minusC.comp (mulAC.comp neg b8) (mulAC.comp n b6)
  exact (m.pair ((mulAC.comp (const [-4]) n).pair (r.pair (s.pair w)))).pair
    (b2.pair (k.pair b6))

def system (r : Coeff) : List ZSearch.N :=
  [[(r.1.1,[0,0,0,0]), (r.1.2.1,[0,0,0]), (r.1.2.2.1,[0,0]),
    (r.1.2.2.2.1,[0]), (r.1.2.2.2.2,[])],
   [([-1],[1,1]), ([4],[0,0,0]), (r.2.1,[0,0]), (r.2.2.1,[0]), (r.2.2.2,[])]]

lemma systemC : Computable system := by
  have consT {f : Coeff → A} {g : Coeff → ZSearch.N} (w : List ℕ)
      (hf : Computable f) (hg : Computable g) :
      Computable (fun r => (f r, w) :: g r) :=
    list_cons.comp (hf.pair (const w)) hg
  have t : Computable (fun r : Coeff => r.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have p := consT [0,0,0,0] (fst.comp fst)
    (consT [0,0,0] (fst.comp (snd.comp fst))
      (consT [0,0] (fst.comp (snd.comp (snd.comp fst)))
        (consT [0] (fst.comp t) (consT [] (snd.comp t) (const [])))))
  have q := consT [1,1] (const [-1]) (consT [0,0,0] (const [4])
    (consT [0,0] (fst.comp snd) (consT [0] (fst.comp (snd.comp snd))
      (consT [] (snd.comp (snd.comp snd)) (const [])))))
  exact list_cons.comp p (list_cons.comp q (const []))

lemma validSystem (r : Coeff) :
    ∀ f ∈ system r, ∀ t ∈ f, ∀ i ∈ t.2, i < 2 := by
  simp only [system, List.forall_mem_cons]
  simp

def satisfies {R : Type} [CommRing R] (v : A → R) (r : Coeff) (x z : R) : Prop :=
  v r.1.1 * x^4 + (v r.1.2.1 * x^3 + (v r.1.2.2.1 * x^2 +
    (v r.1.2.2.2.1 * x + v r.1.2.2.2.2))) = 0 ∧
  -(z^2) + (v [4] * x^3 + (v r.2.1 * x^2 + (v r.2.2.1 * x + v r.2.2.2))) = 0

variable {K : Type} [Field K] [NumberField K] (a : K)

lemma constantVal (q : ℚ) : val a [q] = algebraMap ℚ K q := by
  rw [val_cons]
  simp [val, pol]

open MvPolynomial in
lemma interpret {R : Type} [CommRing R] (φ : MvPolynomial (Fin 2) K →+* R) (r : Coeff) :
    (∀ f ∈ system r, φ (ZSearch.poly a 2 f) = 0) ↔
    satisfies (fun w => φ (C (val a w))) r (φ (X 0)) (φ (X 1)) := by
  have hm : val a [-1] = -1 := by rw [constantVal, map_neg, map_one]
  simp [system, ZSearch.poly, satisfies, hm, pow_succ, mul_assoc]

open Polynomial in
lemma integralPair {L R : Type} [Field L] [CommRing R] [Algebra L R]
    (v : A → L) (r : Coeff) (x z : R) (hd : v r.1.1 ≠ 0)
    (h : satisfies (fun w => algebraMap L R (v w)) r x z) :
    IsIntegral L x ∧ IsIntegral L z := by
  let p : Polynomial L := C (v r.1.1) * X^4 + (C (v r.1.2.1) * X^3 +
    (C (v r.1.2.2.1) * X^2 + (C (v r.1.2.2.2.1) * X + C (v r.1.2.2.2.2))))
  have hp : p ≠ 0 := by
    have hc : p.coeff 4 = v r.1.1 := by
      simp only [p, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    intro e
    apply hd
    rw [← hc, e, coeff_zero]
  have hx : IsIntegral L x := by
    apply IsAlgebraic.isIntegral
    refine ⟨p, hp, ?_⟩
    simpa only [p, map_add, map_mul, map_pow, aeval_C, aeval_X] using h.1
  refine ⟨hx, IsIntegral.of_pow (n := 2) (by decide) ?_⟩
  have hz := h.2
  rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at hz
  rw [← hz]
  have ci (w : A) : IsIntegral L (algebraMap L R (v w)) := isIntegral_algebraMap
  exact ((ci _).mul (hx.pow 3)).add (((ci _).mul (hx.pow 2)).add
    (((ci _).mul hx).add (ci _)))

open MvPolynomial in
lemma dimension (r : Coeff) (hd : val a r.1.1 ≠ 0) :
    let L := AlgebraicClosure K
    let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ ZSearch.poly a 2) ''
      (↑(system r).toFinset : Set ZSearch.N))
    ringKrullDim (MvPolynomial (Fin 2) L ⧸ J) ≤ 0 := by
  classical
  intro L J
  let B := MvPolynomial (Fin 2) L ⧸ J
  let π := Ideal.Quotient.mk J
  let φ := π.comp (MvPolynomial.map (algebraMap K L))
  have sol : ∀ f ∈ system r, φ (ZSearch.poly a 2 f) = 0 := by
    intro f hf
    change Ideal.Quotient.mk J (MvPolynomial.map (algebraMap K L) (ZSearch.poly a 2 f)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨f, List.mem_toFinset.mpr hf, rfl⟩
  have hs := (interpret a φ r).mp sol
  simp only [φ, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.map_X] at hs
  have pair := integralPair (fun w => algebraMap K L (val a w)) r (π (X 0)) (π (X 1))
    ((map_ne_zero (algebraMap K L)).mpr hd) hs
  have vars (i : Fin 2) : IsIntegral L (π (X i)) := by
    fin_cases i
    · exact pair.1
    · exact pair.2
  have hi : Algebra.IsIntegral L B := by
    constructor
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    change IsIntegral L (π p)
    induction p using MvPolynomial.induction_on with
    | C c => exact isIntegral_algebraMap (R := L) (A := B) (x := c)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (vars i)
  have hf : Module.Finite L B := Algebra.IsIntegral.finite
  have hdim := (Module.finite_iff_krullDimLE_zero L B).mp hf
  simpa only [Nat.cast_zero] using (Ring.krullDimLE_iff.mp hdim)

def curve (c : CurveCode) : WeierstrassCurve.Affine K :=
  ⟨val a c.1, val a c.2.1, val a c.2.2.1, val a c.2.2.2.1, val a c.2.2.2.2⟩

def numerator (W : WeierstrassCurve.Affine K) (x : K) :=
  x^4 - W.b₄ * x^2 - 2 * W.b₆ * x - W.b₈

def denominator (W : WeierstrassCurve.Affine K) (x : K) :=
  4 * x^3 + W.b₂ * x^2 + 2 * W.b₄ * x + W.b₆

lemma valMinus (u v : A) : val a (minus u v) = val a u - val a v := by
  rw [minus, val_addA, val_mulA, constantVal, map_neg, map_one]
  ring

lemma coeffSpec (c : CurveCode) (t : Target) (x z : K) :
    satisfies (val a) (coefficients (c,t)) x z ↔
    val a t.2.2 * numerator (curve a c) x = val a t.2.1 * denominator (curve a c) x ∧
      z^2 = denominator (curve a c) x := by
  simp only [satisfies, coefficients, valMinus, val_addA, val_mulA, constantVal,
    numerator, denominator, curve, b₂, b₄, b₆, b₈]
  simp only [map_neg, map_ofNat, map_one]
  apply and_congr
  · constructor <;> intro h <;> linear_combination h
  · constructor <;> intro h <;> linear_combination -h

variable {W : WeierstrassCurve.Affine K}

lemma squarePoint [W.IsElliptic] {x z : K} (hz : z^2 = denominator W x) :
    ∃ y, W.Nonsingular x y := by
  refine ⟨(z - W.a₁ * x - W.a₃) / 2, equation_iff_nonsingular.mp ?_⟩
  rw [equation_iff]
  simp only [denominator, b₂, b₄, b₆] at hz
  field_simp
  linear_combination hz

variable [DecidableEq K]

def half (P : W.Point) := ∃ T : W.Point, P = (2 : ℕ) • T

omit [NumberField K] in
lemma halfZero : half (0 : W.Point) := ⟨0, (smul_zero _).symm⟩

omit [NumberField K] in
lemma halfSum (P Q : W.Point) : half (P + Q) ↔ half (P - Q) := by
  constructor
  · rintro ⟨T,h⟩
    refine ⟨T - Q, ?_⟩
    rw [smul_sub, ← h, two_nsmul]
    abel
  · rintro ⟨T,h⟩
    refine ⟨T + Q, ?_⟩
    rw [smul_add, ← h, two_nsmul]
    abel

lemma fibre [W.IsElliptic] {u v : K} (h : W.Nonsingular u v) :
    (∃ x z : K, numerator W x = u * denominator W x ∧ z^2 = denominator W x) ↔
      half (Point.some u v h) := by
  constructor
  · rintro ⟨x,z,hx,hz⟩
    obtain ⟨y,hy⟩ := squarePoint hz
    have hd : denominator W x ≠ 0 := by
      rcases den_duplication_ne_zero_or_num_duplication_ne_zero hy with hd | hn
      · exact hd
      · intro he
        apply hn
        change numerator W x = 0
        rw [hx, he, mul_zero]
    have hn : y ≠ W.negY x y := (den_duplication_eq_zero_iff hy.1).not.mp hd
    have he : W.addX x x (W.slope x x y y) = u := by
      rw [addX_self_of_Y_ne hy.1 hn]
      exact (div_eq_iff hd).mpr hx
    let T := Point.some x y hy
    have hpm : T + T = Point.some u v h ∨ T + T = -Point.some u v h := by
      unfold T
      rw [Point.add_self_of_Y_ne hn]
      exact Point.X_eq_iff.mp he
    rcases hpm with hp | hp
    · exact ⟨T, by rw [two_nsmul, hp]⟩
    · exact ⟨-T, by rw [smul_neg, two_nsmul, hp, neg_neg]⟩
  · rintro ⟨T,ht⟩
    rw [two_nsmul] at ht
    cases T with
    | zero =>
      change Point.some u v h = 0 + 0 at ht
      exact (Point.some_ne_zero h (ht.trans (add_zero _))).elim
    | some x y hy =>
      by_cases hn : y = W.negY x y
      · rw [Point.add_self_of_Y_eq hn] at ht
        exact (Point.some_ne_zero h ht).elim
      rw [Point.add_self_of_Y_ne hn] at ht
      have hx : u = W.addX x x (W.slope x x y y) := (Point.some.inj ht).1
      rw [addX_self_of_Y_ne hy.1 hn] at hx
      have hd : denominator W x ≠ 0 := (den_duplication_eq_zero_iff hy.1).not.mpr hn
      exact ⟨x, 2 * y + W.a₁ * x + W.a₃, (div_eq_iff hd).mp hx.symm,
        (den_duplication_eq hy.1).symm⟩

def possible (c : CurveCode) (t : Target) : Prop :=
  t.1 = true ∨ ∃ x z, satisfies (val a) (coefficients (c,t)) x z

lemma affineTest (c : CurveCode) [(curve a c).IsElliptic] (n m : A)
    {u v : K} (h : (curve a c).Nonsingular u v) (hm : val a m ≠ 0)
    (hn : val a n = u * val a m) :
    possible a c (false,n,m) ↔ half (Point.some u v h) := by
  rw [← fibre h]
  simp only [possible, Bool.false_eq_true, false_or, coeffSpec, hn]
  apply exists_congr
  intro x
  apply exists_congr
  intro z
  refine and_congr ?_ Iff.rfl
  rw [mul_comm u (val a m), mul_assoc (val a m) u]
  exact ⟨mul_left_cancel₀ hm, congrArg (val a m * ·)⟩

def represents (c : CurveCode) (t : U) (P : (curve a c).Point) : Prop :=
  (t = none ∧ P = 0) ∨ ∃ x y : A, t = some (x,y) ∧
    ∃ h : (curve a c).Nonsingular (val a x) (val a y), P = Point.some _ _ h

lemma both (c : CurveCode) [(curve a c).IsElliptic] {l : A}
    (hl : minpoly ℚ a = pol l) (x y u v : A)
    (hp : (curve a c).Nonsingular (val a x) (val a y))
    (hq : (curve a c).Nonsingular (val a u) (val a v)) :
    let t := target ((l,c),some (x,y),some (u,v))
    val a t.2.2 ≠ 0 ∧ (possible a c t ↔ half (Point.some _ _ hp + Point.some _ _ hq)) := by
  have one : val a [1] = 1 := by rw [constantVal, map_one]
  by_cases he : eqA l x u = true
  · have ex := (eqA_iff a hl x u).mp he
    have hs : half (Point.some _ _ hp + Point.some _ _ hq) := by
      rcases (Point.X_eq_iff (h₁ := hp) (h₂ := hq)).mp ex with h | h
      · exact ⟨Point.some _ _ hq, by rw [h, two_nsmul]⟩
      · rw [h, neg_add_cancel]
        exact halfZero
    simp only [target, Option.getD_some, Option.isSome_some, he, Bool.cond_true]
    exact ⟨by rw [one]; exact one_ne_zero, iff_of_true (Or.inl rfl) hs⟩
  · have ex : val a x ≠ val a u := mt (eqA_iff a hl x u).mpr he
    have hf : eqA l x u = false := Bool.eq_false_iff.mpr he
    have hd : val a (mulA (minus x u) (minus x u)) ≠ 0 := by
      rw [val_mulA, valMinus]
      exact mul_ne_zero (sub_ne_zero.mpr ex) (sub_ne_zero.mpr ex)
    simp only [target, Option.getD_some, Option.isSome_some, hf, Bool.cond_true, Bool.cond_false]
    refine ⟨hd, ?_⟩
    rw [Point.add_of_X_ne ex]
    apply affineTest a c _ _ _ hd
    rw [addX_of_X_ne ex]
    simp only [valMinus, val_addA, val_mulA, curve, ← sq]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr ex))]
    ring

lemma targetSpec (c : CurveCode) [(curve a c).IsElliptic] {l : A}
    (hl : minpoly ℚ a = pol l) (u v : U) (P Q : (curve a c).Point)
    (hp : represents a c u P) (hq : represents a c v Q) :
    let t := target ((l,c),u,v)
    val a t.2.2 ≠ 0 ∧ (possible a c t ↔ half (P - Q)) := by
  have one : val a [1] = 1 := by rw [constantVal, map_one]
  have ho : val a [1] ≠ 0 := by rw [one]; exact one_ne_zero
  dsimp only
  rw [← halfSum]
  rcases hp with ⟨rfl,rfl⟩ | ⟨x,y,rfl,hx,rfl⟩ <;>
    rcases hq with ⟨rfl,rfl⟩ | ⟨u,v,rfl,hu,rfl⟩
  · rw [zero_add]
    exact ⟨ho, iff_of_true (Or.inl rfl) halfZero⟩
  · rw [zero_add]
    exact ⟨ho, affineTest a c u [1] hu ho (by rw [one, mul_one])⟩
  · rw [add_zero]
    exact ⟨ho, affineTest a c x [1] hx ho (by rw [one, mul_one])⟩
  · exact both a c hl x y u v hx hu

def query (t : Input) : ZSearch.Inp :=
  (t.1.1, 2, system (coefficients (t.1.2, target t)))

lemma queryC : Computable query :=
  (fst.comp fst).pair ((const 2).pair (systemC.comp
    (coefficientsC.comp ((snd.comp fst).pair targetC))))

def answer (t : Input) (w : List (List A)) : Bool :=
  (target t).1 || w.head?.isSome

lemma answerC : Computable₂ answer :=
  (Primrec.or.to_comp.comp (fst.comp (targetC.comp fst))
    (Primrec.option_isSome.to_comp.comp (Primrec.list_head?.to_comp.comp snd))).to₂

lemma hasSolution (r : Coeff) (w : List (List A))
    (hw : (↑(w.map (List.map (val a))).toFinset : Set (List K)) =
      {s | ∃ u : Fin 2 → K, s = List.ofFn u ∧
        ∀ f ∈ system r, MvPolynomial.eval u (ZSearch.poly a 2 f) = 0}) :
    w.head?.isSome = true ↔ ∃ x z, satisfies (val a) r x z := by
  have ev (u : Fin 2 → K) :
      (∀ f ∈ system r, MvPolynomial.eval u (ZSearch.poly a 2 f) = 0) ↔
        satisfies (val a) r (u 0) (u 1) := by
    simpa only [MvPolynomial.eval_C, MvPolynomial.eval_X] using
      interpret a (MvPolynomial.eval u) r
  have ne : w.head?.isSome = true ↔
      (↑(w.map (List.map (val a))).toFinset : Set (List K)).Nonempty := by
    cases w with
    | nil => simp [Set.nonempty_def]
    | cons t ts =>
      exact iff_of_true rfl ⟨t.map (val a), List.mem_toFinset.mpr (by simp)⟩
  rw [ne, hw]
  constructor
  · rintro ⟨_,u,_,hu⟩
    exact ⟨u 0, u 1, (ev u).mp hu⟩
  · rintro ⟨x,z,h⟩
    exact ⟨_, ![x,z], rfl, (ev ![x,z]).mpr h⟩

end
end DoubleCoset

open DoubleCoset in
theorem Conjectures.CenterManuscripts.FieldDoubleCosetTest : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let U := Option (A × A); ∃ F : (A × A × A × A × A × A) × U × U →. Bool, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ b c d e f : A, let E : WeierstrassCurve K := ⟨val a b,val a c,val a d,val a e,val a f⟩; ∀ [E.IsElliptic], let point := fun (t : U) (P : E.toAffine.Point) => (t = none ∧ P = 0) ∨ ∃ x y : A, t = some (x,y) ∧ ∃ h : E.toAffine.Nonsingular (val a x) (val a y), P = WeierstrassCurve.Affine.Point.some (val a x) (val a y) h; ∀ (u v : U) (P Q : E.toAffine.Point), point u P → point v Q → ∃ b' ∈ F ((l,b,c,d,e,f),u,v), (b' = true ↔ ∃ T : E.toAffine.Point, P - Q = (2 : ℕ) • T)) := by
  classical
  intro A _P pol valid val U
  obtain ⟨solve, cs, hs⟩ := Conjectures.CenterManuscripts.FieldZeroDimensionalList
  refine ⟨fun t => (solve (query t)).map (answer t), (cs.comp queryC).map answerC, ?_⟩
  intro K _ _ a l hl b c d e f E hE point u v P Q hp hq
  let g : CurveCode := (b,c,d,e,f)
  let t : Input := ((l,g),u,v)
  let r := coefficients (g,target t)
  haveI : (curve a g).IsElliptic := hE
  obtain ⟨hd, he⟩ := targetSpec a g (l := l) hl.1 u v P Q hp hq
  have lead : FieldSysCommon.val a r.1.1 ≠ 0 := hd
  obtain ⟨w, hw, _, hset⟩ := hs K a l hl 2 (system r) (validSystem r) (dimension a r lead)
  refine ⟨answer t w, Part.mem_map (answer t) hw, ?_⟩
  rw [answer, Bool.or_eq_true, hasSolution a r w hset]
  exact he
