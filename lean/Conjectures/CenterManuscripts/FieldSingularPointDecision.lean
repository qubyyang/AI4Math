import Conjectures.CenterManuscripts.FieldZeroDimensionalList

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables, number fields,
   Thm. 4.3 (53bd725dcc). Uses the verified FieldZeroDimensionalList
   and its ZSearch polynomial encoding and FieldSysCommon arithmetic.
   The degree and height arguments use Mathlib (Apache 2.0). -/
namespace SingularListProof
open MvPolynomial
open FieldSysCommon (A P pol val)
open ZSearch (N poly poly_append)

variable {K : Type} [Field K]

lemma escaping_partial [CharZero K] {f : MvPolynomial (Fin 2) K}
    (hf : Irreducible f) : ∃ i, ¬ f ∣ pderiv i f := by
  have hv : f.vars ≠ ∅ := by
    intro he
    have hc := vars_eq_empty_iff_eq_C.mp he
    have hn : f.coeff 0 ≠ 0 := by
      intro hz
      exact hf.ne_zero (hc.trans (by rw [hz, map_zero]))
    apply hf.not_isUnit
    rw [hc]
    exact (isUnit_iff_ne_zero.mpr hn).map (C : K →+* MvPolynomial (Fin 2) K)
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hv
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  have hle : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi))
  have hd : pderiv i f ≠ 0 := by
    have hn : (pderiv i f).coeff (m - Finsupp.single i 1) ≠ 0 := by
      rw [coeff_pderiv, tsub_add_cancel_of_le hle]
      apply mul_ne_zero (mem_support_iff.mp hm)
      rw [← Nat.cast_add_one]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    intro h
    exact hn (by rw [h] <;> rfl)
  have hlt : degreeOf i (pderiv i f) < degreeOf i f := by
    apply (degreeOf_lt_iff (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi))).mpr
    intro d hd'
    have hmem : d + Finsupp.single i 1 ∈ f.support := by
      apply mem_support_iff.mpr
      intro hz
      exact mem_support_iff.mp hd' (by rw [coeff_pderiv, hz, zero_mul])
    have hdeg := le_degreeOf_of_mem_support i hmem
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hdeg
    exact Nat.lt_of_succ_le hdeg
  refine ⟨i, ?_⟩
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := fun h => hd (by rw [hq, h, mul_zero])
  rw [hq, degreeOf_mul_eq hf.ne_zero hq0] at hlt
  exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) hlt

lemma maximal_over_partials [CharZero K] {f : MvPolynomial (Fin 2) K}
    (hf : Irreducible f) (I : Ideal (MvPolynomial (Fin 2) K)) [hI : I.IsPrime]
    (h : f ∈ I) (hd : ∀ i, pderiv i f ∈ I) : I.IsMaximal := by
  let B := Ideal.span ({f} : Set (MvPolynomial (Fin 2) K))
  haveI : B.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  have hb : ⊥ < B := bot_lt_iff_ne_bot.mpr (mt Ideal.span_singleton_eq_bot.mp hf.ne_zero)
  have hi : B < I := by
    refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem I).mpr h) ?_
    obtain ⟨i, hi⟩ := escaping_partial hf
    exact fun hle => hi (Ideal.mem_span_singleton.mp (hle (hd i)))
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal I hI.ne_top
  haveI : M.IsPrime := hM.isPrime
  suffices I = M by rw [this]; exact hM
  refine eq_of_le_of_not_lt hle fun hlt => ?_
  have h1 : 1 ≤ B.height := by
    simpa only [Ideal.height_bot, zero_add] using
      Ideal.height_add_one_le_of_lt_of_isPrime hb
  have h3 : (3 : ENat) ≤ M.height := by
    calc
      (3 : ENat) = 1 + 1 + 1 := by norm_num
      _ ≤ B.height + 1 + 1 := add_le_add (add_le_add h1 le_rfl) le_rfl
      _ ≤ I.height + 1 := add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime hi) le_rfl
      _ ≤ M.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h2 : M.height ≤ (2 : ENat) := by
    apply WithBot.coe_le_coe.mp
    refine (Ideal.height_le_ringKrullDim_of_isPrime (I := M)).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card, Fintype.card_fin]
    simp
  have h32 : (3 : ℕ) ≤ 2 := ENat.natCast_le_natCast.mp (h3.trans h2)
  exact (by decide : ¬ (3 : ℕ) ≤ 2) h32

lemma map_integral :
    (MvPolynomial.map (σ := Fin 2) (algebraMap K (AlgebraicClosure K))).IsIntegral := by
  let _ : Algebra (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) (AlgebraicClosure K)) :=
    MvPolynomial.algebraMvPolynomial
  change (algebraMap (MvPolynomial (Fin 2) K)
    (MvPolynomial (Fin 2) (AlgebraicClosure K))).IsIntegral
  apply algebraMap_isIntegral_iff.mpr
  have h : Algebra.IsIntegral K (AlgebraicClosure K) :=
    Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
  exact ⟨fun _ => MvPolynomial.isIntegral_iff_isIntegral_coeff.mpr
    (fun _ => h.isIntegral _)⟩

lemma dim_bound [CharZero K] {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (J : Ideal (MvPolynomial (Fin 2) (AlgebraicClosure K)))
    (h : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f ∈ J)
    (hd : ∀ i, MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (pderiv i f) ∈ J) :
    ringKrullDim (MvPolynomial (Fin 2) (AlgebraicClosure K) ⧸ J) ≤ 0 := by
  let ρ := MvPolynomial.map (σ := Fin 2) (algebraMap K (AlgebraicClosure K))
  let φ := (Ideal.Quotient.mk J).comp ρ
  have hint : φ.IsIntegral := RingHom.IsIntegral.trans ρ (Ideal.Quotient.mk J)
    map_integral ((Ideal.Quotient.mk J).isIntegral_of_surjective Ideal.Quotient.mk_surjective)
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff, Ring.krullDimLE_zero_iff]
  intro I hI
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap φ hint I
  have mem (g : MvPolynomial (Fin 2) K) (hg : ρ g ∈ J) : g ∈ I.comap φ := by
    change Ideal.Quotient.mk J (ρ g) ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg]
    exact I.zero_mem
  exact maximal_over_partials hf _ (mem f h) (fun i => mem _ (hd i))

abbrev T := A × ℕ × ℕ

def block (v : A) (k x y : ℕ) : N :=
  List.replicate k (v, List.replicate x 0 ++ List.replicate y 1)

def original (t : T) := block t.1 1 t.2.1 t.2.2
def dx (t : T) := block t.1 t.2.1 (t.2.1 - 1) t.2.2
def dy (t : T) := block t.1 t.2.2 t.2.1 (t.2.2 - 1)
def system (p : P) : List N := [p.flatMap original, p.flatMap dx, p.flatMap dy]

open Primrec in
lemma replicateP {α : Type} [Primcodable α] : Primrec₂ (@List.replicate α) := by
  have h : Primrec (fun t : ℕ × α => (List.range t.1).map (fun _ => t.2)) :=
    list_map (list_range.comp fst) (snd.comp fst).to₂
  exact (h.of_eq (g := fun t => List.replicate t.1 t.2)
    (fun t => by simp [List.map_const'])).to₂

open Primrec in
lemma blockP {k x y : T → ℕ} (hk : Primrec k) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun t : T => block t.1 (k t) (x t) (y t)) :=
  replicateP.comp hk (fst.pair (list_append.comp
    (replicateP.comp hx (const 0)) (replicateP.comp hy (const 1))))

open Primrec in
lemma inputP : Primrec (fun t : A × P => (t.1, (2 : ℕ), system t.2)) := by
  have x : Primrec (fun t : T => t.2.1) := fst.comp snd
  have y : Primrec (fun t : T => t.2.2) := snd.comp snd
  have ho : Primrec original := blockP (const 1) x y
  have hx : Primrec dx := blockP x (nat_sub.comp x (const 1)) y
  have hy : Primrec dy := blockP y x (nat_sub.comp y (const 1))
  have expand {g : T → N} (hg : Primrec g) :
      Primrec (fun t : A × P => t.2.flatMap g) :=
    list_flatMap snd (hg.comp snd).to₂
  exact fst.pair ((const 2).pair (list_cons.comp (expand ho)
    (list_cons.comp (expand hx) (list_cons.comp (expand hy) (const [])))))

def good (f : N) := ∀ t ∈ f, ∀ i ∈ t.2, i < 2

lemma good_block (v : A) (k x y : ℕ) : good (block v k x y) := by
  intro t ht
  unfold block at ht
  rw [List.eq_of_mem_replicate ht]
  intro i hi
  rcases List.mem_append.mp hi with h | h <;> rw [List.eq_of_mem_replicate h] <;> decide

lemma valid_system (p : P) : ∀ f ∈ system p, good f := by
  have expand (g : T → N) (hg : ∀ t, good (g t)) : good (p.flatMap g) := by
    intro t ht
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp ht
    exact hg s t hs
  intro f hf
  simp only [system, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact expand original (fun _ => good_block _ _ _ _)
  · exact expand dx (fun _ => good_block _ _ _ _)
  · exact expand dy (fun _ => good_block _ _ _ _)

variable [NumberField K] (a : K)
noncomputable section

def H (p : P) : MvPolynomial (Fin 2) K :=
  (p.map (fun t => C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2)).sum

lemma poly_block (v : A) (k x y : ℕ) :
    poly a 2 (block v k x y) =
      (k : MvPolynomial (Fin 2) K) * (C (val a v) * X 0 ^ x * X 1 ^ y) := by
  simp [poly, block, List.map_replicate, nsmul_eq_mul, mul_assoc] <;> rfl

lemma equations (p : P) :
    poly a 2 (p.flatMap original) = H a p ∧
    poly a 2 (p.flatMap dx) = pderiv 0 (H a p) ∧
    poly a 2 (p.flatMap dy) = pderiv 1 (H a p) := by
  induction p with
  | nil => simp [poly, H]
  | cons t p ih =>
    have hc : H a (t :: p) =
        C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2 + H a p := by
      simp only [H, List.map_cons, List.sum_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.flatMap_cons, poly_append, ih.1, hc, original, poly_block,
        Nat.cast_one, one_mul]
    · rw [List.flatMap_cons, poly_append, ih.2.1, hc, dx, poly_block, map_add]
      simp [pderiv_mul, pderiv_C, pderiv_pow, Pi.single_apply] <;> ring
    · rw [List.flatMap_cons, poly_append, ih.2.2, hc, dy, poly_block, map_add]
      simp [pderiv_mul, pderiv_C, pderiv_pow, Pi.single_apply] <;> ring

def dim (p : P) :=
  let L := AlgebraicClosure K
  let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a 2) ''
    (↑(system p).toFinset : Set N))
  ringKrullDim (MvPolynomial (Fin 2) L ⧸ J)

lemma dimension (p : P) (hf : Irreducible (H a p)) : dim a p ≤ 0 := by
  let ρ := MvPolynomial.map (σ := Fin 2) (algebraMap K (AlgebraicClosure K))
  let J := Ideal.span ((ρ ∘ poly a 2) '' (↑(system p).toFinset : Set N))
  have member (g : N) (hg : g ∈ system p) : ρ (poly a 2 g) ∈ J :=
    Ideal.subset_span (Set.mem_image_of_mem (ρ ∘ poly a 2) (show g ∈
      (↑(system p).toFinset : Set N) from List.mem_toFinset.mpr hg))
  obtain ⟨ho, hx, hy⟩ := equations a p
  apply dim_bound hf J
  · rw [← ho]
    exact member _ (by simp [system])
  · intro i
    fin_cases i
    · change ρ (pderiv 0 (H a p)) ∈ J
      rw [← hx]
      exact member _ (by simp [system])
    · change ρ (pderiv 1 (H a p)) ∈ J
      rw [← hy]
      exact member _ (by simp [system])

def points (p : P) : Set (List K) :=
  {w | ∃ u : Fin 2 → K, w = List.ofFn u ∧ ∀ g ∈ system p, eval u (poly a 2 g) = 0}

def zeros (p : P) : Set (K × K) :=
  {u | (p.map (fun t => val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0}

def smooth (p : P) : Prop :=
  ∀ u ∈ zeros a p, ∃ i : Fin 2, aeval ![u.1, u.2] (pderiv i (H a p)) ≠ 0

lemma eval_zero (p : P) (u : Fin 2 → K) :
    eval u (H a p) = 0 ↔ (u 0, u 1) ∈ zeros a p := by
  simp [zeros, H, map_list_sum, List.map_map, Function.comp_def]

lemma singular (p : P) : (points a p).Nonempty ↔ ¬ smooth a p := by
  obtain ⟨ho, hx, hy⟩ := equations a p
  constructor
  · rintro ⟨w, u, _, hu⟩ hs
    have hz := hu (p.flatMap original) (by simp [system])
    rw [ho] at hz
    obtain ⟨i, hi⟩ := hs (u 0, u 1) ((eval_zero a p u).mp hz)
    have hv : ![u 0, u 1] = u := by funext j; fin_cases j <;> rfl
    apply hi
    change eval ![u 0, u 1] (pderiv i (H a p)) = 0
    rw [hv]
    fin_cases i
    · change eval u (pderiv 0 (H a p)) = 0
      rw [← hx]
      exact hu _ (by simp [system])
    · change eval u (pderiv 1 (H a p)) = 0
      rw [← hy]
      exact hu _ (by simp [system])
  · intro h
    by_contra hn
    apply h
    intro v hv
    by_contra! hall
    let u : Fin 2 → K := ![v.1, v.2]
    apply hn
    refine ⟨List.ofFn u, u, rfl, ?_⟩
    intro g hg
    simp only [system, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · rw [ho]
      exact (eval_zero a p u).mpr hv
    · rw [hx]
      exact hall 0
    · rw [hy]
      exact hall 1

def answer (z : List (List A)) : Bool := decide (0 < z.length)

lemma answerC : Computable₂ (fun (_ : A × P) (z : List (List A)) => answer z) :=
  by
    have len : Primrec (fun t : (A × P) × List (List A) => t.2.length) :=
      Primrec.list_length.comp Primrec.snd
    exact (Primrec.nat_lt.decide.comp (Primrec.const 0) len).to_comp.to₂

open scoped Classical in
lemma answer_spec (z : List (List A)) :
    answer z = true ↔ (↑(z.map (List.map (val a))).toFinset : Set (List K)).Nonempty := by
  change answer z = true ↔ (z.map (List.map (val a))).toFinset.Nonempty
  rw [List.toFinset_nonempty_iff]
  cases z <;> simp [answer]

theorem solve :
    ∃ f : A × P →. Bool, Partrec f ∧
      ∀ (F : Type) [Field F] [NumberField F] (b : F) (l : A),
      minpoly ℚ b = pol l ∧ Algebra.adjoin ℚ ({b} : Set F) = ⊤ →
      ∀ p : P, Irreducible (H b p) → ∃ r ∈ f (l, p), (r = true ↔ ¬ smooth b p) := by
  classical
  obtain ⟨f, cf, hf⟩ := Conjectures.CenterManuscripts.FieldZeroDimensionalList
  refine ⟨fun t => (f (t.1, 2, system t.2)).map answer,
    (cf.comp inputP.to_comp).map answerC, ?_⟩
  intro F _ _ b l hl p hp
  obtain ⟨z, hz, hspec⟩ := hf F b l hl 2 (system p) (valid_system p) (dimension b p hp)
  have he : (↑(z.map (List.map (val b))).toFinset : Set (List F)) = points b p := hspec.2
  refine ⟨answer z, Part.mem_map answer hz, ?_⟩
  rw [answer_spec b z, he, singular]

end
end SingularListProof

theorem Conjectures.CenterManuscripts.FieldSingularPointDecision : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; ∃ f : A × P →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ∃ b ∈ f (l,p), (b = true ↔ ¬ Sm a p)) := by
  exact SingularListProof.solve
