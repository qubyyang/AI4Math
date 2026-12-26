import Conjectures.Bsd.ClosureUpperAirSubsV1

open OAI.NumberTheory.RankCircuits.SQ.Sampling
open Conjectures.Bsd.UpperAirSubsV1.Echo

namespace EchoPaletteProof

private theorem liftFull {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (l : List B) (hl : Full l) :
    ∃ d : List A, d.length = l.length ∧ Covers f d := by
  choose g hg using hf
  refine ⟨l.map g, List.length_map g, fun x => bits_map_lift f 1 (l.map g) ?_⟩
  rw [List.map_map, show (⇑f ∘ g) = id from funext hg, List.map_id]
  exact hl x

section Product

variable {I : Type} (F : I → Type) [∀ i, Field (F i)]

-- Combine coordinate palettes of the same length into a single list.
private theorem parallelBits (n : ℕ) (d : ∀ i, List (F i)) (hd : ∀ i, (d i).length = n) :
    ∃ l : List (∀ i, F i), l.length = n ∧
      ∀ i, ∀ x ∈ bits 1 (d i), ∃ y ∈ bits 1 l, y i = x := by
  induction n generalizing d with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    intro i x hx
    rw [List.length_eq_zero_iff.mp (hd i), bits] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    rw [bits]
    exact ⟨(m : ∀ i, F i), ⟨m, hm, rfl⟩, by simp⟩
  | succ n ih =>
    have split (i : I) : ∃ a t, d i = a :: t :=
      List.exists_cons_of_length_pos (by rw [hd]; exact Nat.succ_pos n)
    choose a t ht using split
    obtain ⟨l, hl, h⟩ := ih t (fun i => by simpa [ht i] using hd i)
    refine ⟨a :: l, by simp [hl], ?_⟩
    intro i x hx
    rw [ht i, bits] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨y, hy, ey⟩ := h i u hu
    obtain ⟨z, hz, ez⟩ := h i v hv
    rw [bits]
    exact ⟨y + a * z, ⟨y, hy, z, hz, rfl⟩, by simp [ey, ez]⟩

-- At each binary split, correct the values on the second branch.
private theorem separateBits (l : List (∀ i, F i))
    (h : ∀ i, ∀ x : F i, ∃ y ∈ bits 1 l, y i = x)
    (k : ℕ) (c : I → Fin k → Bool) :
    ∃ d : List (∀ i, F i), d.length = l.length + k ∧
      ∀ s : Set I, Set.InjOn c s → ∀ x : (∀ i, F i),
        ∃ y ∈ bits 1 d, ∀ i ∈ s, y i = x i := by
  induction k with
  | zero =>
    refine ⟨l, rfl, ?_⟩
    intro s hs x
    by_cases he : s.Nonempty
    · obtain ⟨i, hi⟩ := he
      obtain ⟨y, hy, ey⟩ := h i (x i)
      refine ⟨y, hy, fun j hj => ?_⟩
      have e : j = i := hs hj hi (funext fun a => Fin.elim0 a)
      subst j
      exact ey
    · exact ⟨0, bits_zero _ _, fun i hi => (he ⟨i, hi⟩).elim⟩
  | succ k ih =>
    let tail (i : I) (j : Fin k) := c i j.succ
    let a : ∀ i, F i := fun i => if c i 0 = true then 1 else 0
    obtain ⟨d, hd, solve⟩ := ih tail
    refine ⟨a :: d, by simp [hd, Nat.add_assoc], ?_⟩
    intro s hs x
    have inj (b : Bool) : Set.InjOn tail {i | i ∈ s ∧ c i 0 = b} := by
      intro i hi j hj e
      apply hs hi.1 hj.1
      funext r
      refine Fin.cases ?_ (fun t => ?_) r
      · exact hi.2.trans hj.2.symm
      · exact congrFun e t
    obtain ⟨y, hy, ey⟩ := solve _ (inj false) x
    obtain ⟨z, hz, ez⟩ := solve _ (inj true) (x - y)
    rw [bits]
    refine ⟨y + a * z, ⟨y, hy, z, hz, rfl⟩, ?_⟩
    intro i hi
    cases e : c i 0 with
    | false => simp [a, e, ey i ⟨hi, e⟩]
    | true =>
      change y i + a i * z i = x i
      rw [ez i ⟨hi, e⟩]
      simp [a, e]

private theorem productFull [Finite I] [∀ i, Finite (F i)] (k : ℕ)
    (bound : Nat.card (∀ i, F i) ≤ 2 ^ (2 ^ k)) :
    ∃ l : List (∀ i, F i), l.length = 3 * k ∧ Full l := by
  classical
  let := Fintype.ofFinite I
  have small : 2 ^ Fintype.card I ≤ Nat.card (∀ i, F i) := by
    rw [Nat.card_pi]
    calc
      _ = ∏ _i : I, (2 : ℕ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun i _ => show 1 < Nat.card (F i) from Finite.one_lt_card)
  have size : Fintype.card I ≤ 2 ^ k :=
    (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (small.trans bound)
  obtain ⟨c⟩ : Nonempty (I ↪ (Fin k → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using size)
  have coord (i : I) : Nat.card (F i) ≤ 2 ^ (2 ^ k) :=
    (Nat.card_le_card_of_surjective _ (Function.surjective_eval (β := F) i)).trans bound
  choose d hd hf using fun i => field_full (F i) k (coord i)
  obtain ⟨l, hl, hp⟩ := parallelBits F (2 * k) d hd
  obtain ⟨m, hm, h⟩ := separateBits F l (fun i x => hp i x (hf i x)) k c
  refine ⟨m, by omega, fun x => ?_⟩
  obtain ⟨y, hy, e⟩ := h Set.univ c.injective.injOn x
  exact (show y = x from funext fun i => e i (Set.mem_univ i)) ▸ hy

private theorem fullViaProduct [Finite I] [∀ i, Finite (F i)]
    {A : Type} [CommRing A] (e : A ≃+* (∀ i, F i)) (k : ℕ)
    (bound : Nat.card A ≤ 2 ^ (2 ^ k)) :
    ∃ l : List A, l.length = 3 * k ∧ Full l := by
  obtain ⟨l, hl, h⟩ := productFull F k ((Nat.card_congr e.toEquiv).symm.le.trans bound)
  obtain ⟨d, hd, cover⟩ := liftFull e.toRingHom e.surjective l h
  refine ⟨d, hd.trans hl, fun x => ?_⟩
  obtain ⟨y, hy, eq⟩ := cover (e x)
  exact (show y = x from e.injective eq) ▸ hy

private theorem splitInProduct (h2 : IsUnit (2 : ∀ i, F i)) (x : ∀ i, F i) :
    ∃ y, IsUnit y ∧ IsUnit (x - y) := by
  classical
  let y : ∀ i, F i := fun i => if x i = 1 then -1 else 1
  refine ⟨y, Pi.isUnit_iff.mpr ?_, Pi.isUnit_iff.mpr ?_⟩
  · intro i
    by_cases hi : x i = 1 <;> simp [y, hi]
  · intro i
    by_cases hi : x i = 1
    · rw [← one_add_one_eq_two] at h2
      have hu := Pi.isUnit_iff.mp h2 i
      change IsUnit ((1 : F i) + 1) at hu
      simpa [y, hi, sub_neg_eq_add] using hu
    · change IsUnit (x i - y i)
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (by simp [y, hi]))

end Product

private theorem reducedFull (A : Type) [CommRing A] [Finite A] [IsReduced A]
    (k : ℕ) (bound : Nat.card A ≤ 2 ^ (2 ^ k)) :
    ∃ l : List A, l.length = 3 * k ∧ Full l := by
  let : IsArtinianRing A := isArtinian_of_finite
  let _ (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let _ (m : MaximalSpectrum A) : Finite (A ⧸ m.asIdeal) :=
    Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := m.asIdeal))
  exact fullViaProduct (fun m : MaximalSpectrum A => A ⧸ m.asIdeal)
    (IsArtinianRing.equivPi A).toRingEquiv k bound

section Principal

variable {A : Type} [CommRing A]

-- Multiplication by a nilpotent strictly shrinks each nonzero principal ideal.
private theorem growth [Finite A] (t : A) (ht : IsNilpotent t)
    (n : ℕ) (a : A) (ha : a * t ^ n ≠ 0) :
    2 ^ n < Nat.card ↥(Ideal.span ({a} : Set A)) := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, mul_one] at ha
    rw [pow_zero, Finite.one_lt_card_iff_nontrivial]
    exact ⟨⟨⟨a, Ideal.mem_span_singleton_self a⟩, 0, fun h => ha (congrArg Subtype.val h)⟩⟩
  | succ n ih =>
    let J := Ideal.span ({a * t} : Set A)
    let K := Ideal.span ({a} : Set A)
    have hne : a ≠ 0 := by
      intro e
      exact ha (by rw [e, zero_mul])
    have strict : J < K := by
      refine lt_of_le_not_ge (Ideal.span_singleton_le_span_singleton.mpr ⟨t, rfl⟩) ?_
      intro h
      obtain ⟨b, hb⟩ := Ideal.span_singleton_le_span_singleton.mp h
      have hn : IsNilpotent (t * b) := by
        obtain ⟨r, hr⟩ := ht
        exact ⟨r, by rw [mul_pow, hr, zero_mul]⟩
      apply hne
      apply hn.isUnit_one_sub.mul_left_eq_zero.mp
      rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero]
      exact hb
    have hs : J.toAddSubgroup < K.toAddSubgroup := strict
    have hlt : Nat.card J < Nat.card K := AddSubgroup.card_lt_of_lt hs
    have hdvd : Nat.card J ∣ Nat.card K := AddSubgroup.card_dvd_of_le hs.le
    have lower : 2 ^ n < Nat.card J := ih (a * t) (by
      rw [mul_assoc, ← pow_succ']
      exact ha)
    obtain ⟨r, hr⟩ := hdvd
    have hr2 : 2 ≤ r := by
      by_contra! e
      interval_cases r <;> simp_all only [mul_zero, mul_one] <;> omega
    change 2 ^ (n + 1) < Nat.card K
    rw [pow_succ, hr]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lower (by decide : 0 < 2))
      (Nat.mul_le_mul_left _ hr2)

private theorem nilBound [Finite A] (t : A) (ht : IsNilpotent t) (n : ℕ)
    (bound : Nat.card A ≤ 2 ^ n) : t ^ n = 0 := by
  by_contra h
  have hlt := growth t ht n 1 (by simpa using h)
  have hle : Nat.card ↥(Ideal.span ({(1 : A)} : Set A)) ≤ Nat.card A :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  exact (not_lt_of_ge (hle.trans bound)) hlt

private theorem doublePrecision (t : A) (l : List A)
    (h : ∀ x, ∃ y ∈ bits 1 l, t ∣ x - y) (k : ℕ) :
    ∃ d : List A, d.length = l.length + k ∧
      ∀ x, ∃ y ∈ bits 1 d, t ^ (2 ^ k) ∣ x - y := by
  induction k with
  | zero => exact ⟨l, rfl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨d, hd, cover⟩ := ih
    let p := t ^ (2 ^ k)
    refine ⟨p :: d, by simp [hd, Nat.add_assoc], fun x => ?_⟩
    obtain ⟨y, hy, b, hb⟩ := cover x
    obtain ⟨z, hz, c, hc⟩ := cover b
    change x - y = p * b at hb
    change b - z = p * c at hc
    rw [bits, pow_succ (2 : ℕ) k, pow_mul]
    refine ⟨y + p * z, ⟨y, hy, z, hz, rfl⟩, c, ?_⟩
    change x - (y + p * z) = p ^ 2 * c
    rw [← sub_sub, hb, ← mul_sub, hc, pow_two, mul_assoc]

private theorem principalFull (R : Type) [CommRing R] [Finite R] [IsPrincipalIdealRing R]
    (k : ℕ) (bound : Nat.card R ≤ 2 ^ (2 ^ k)) :
    ∃ l : List R, l.length = 4 * k ∧ Full l := by
  let : IsArtinianRing R := isArtinian_of_finite
  let _ (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let _ (m : MaximalSpectrum R) : Finite (R ⧸ m.asIdeal) :=
    Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := m.asIdeal))
  let q := Ideal.Quotient.mk (nilradical R)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  obtain ⟨l, hl, hf⟩ := fullViaProduct (fun m : MaximalSpectrum R => R ⧸ m.asIdeal)
    (IsArtinianRing.quotNilradicalEquivPi R).toRingEquiv k
    ((Nat.card_le_card_of_surjective q hq).trans bound)
  obtain ⟨d, hd, cov⟩ := liftFull q hq l hf
  let t := Submodule.IsPrincipal.generator (nilradical R)
  have ht : IsNilpotent t := mem_nilradical.mp (Submodule.IsPrincipal.generator_mem (nilradical R))
  have base (x : R) : ∃ y ∈ bits 1 d, t ∣ x - y := by
    obtain ⟨y, hy, ey⟩ := cov (q x)
    exact ⟨y, hy, (Submodule.IsPrincipal.mem_iff_generator_dvd (nilradical R)).mp
      (Ideal.Quotient.eq.mp ey.symm)⟩
  obtain ⟨m, hm, cover⟩ := doublePrecision t d base k
  refine ⟨m, by omega, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := cover x
  rw [nilBound t ht _ bound, zero_dvd_iff, sub_eq_zero] at hxy
  exact hxy.symm ▸ hy

private theorem splitUnits [Finite A] (h2 : IsUnit (2 : A)) (x : A) :
    ∃ u v : Aˣ, x = (u : A) + (v : A) := by
  let : IsArtinianRing A := isArtinian_of_finite
  let _ (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let q := Ideal.Quotient.mk (nilradical A)
  let e := (IsArtinianRing.quotNilradicalEquivPi A).toRingEquiv
  have htwo : IsUnit (2 : ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) := by
    simpa only [map_ofNat] using (h2.map q).map e
  obtain ⟨z, hz, hx⟩ := splitInProduct (fun m : MaximalSpectrum A => A ⧸ m.asIdeal)
    htwo (e (q x))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := nilradical A) (e.symm z)
  change q y = e.symm z at hy
  have lift (a : A) (h : IsUnit (e (q a))) : IsUnit a := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (IsArtinianRing.isNilpotent_nilradical A)).mp
    simpa only [RingEquiv.symm_apply_apply] using h.map e.symm
  have uy : IsUnit y := lift y (by rw [hy, e.apply_symm_apply]; exact hz)
  have ux : IsUnit (x - y) := lift _ (by
    rw [map_sub, map_sub, hy, e.apply_symm_apply]
    exact hx)
  exact ⟨uy.unit, ux.unit, by simp⟩

private theorem replaceUnits [Finite A] (h2 : IsUnit (2 : A)) (l : List A) :
    ∃ d : List Aˣ, d.length = 2 * l.length ∧ bits 1 l ⊆ bits 1 (d.map Units.val) := by
  induction l with
  | nil => exact ⟨[], rfl, Set.Subset.rfl⟩
  | cons a l ih =>
    obtain ⟨d, hd, h⟩ := ih
    obtain ⟨u, v, ha⟩ := splitUnits h2 a
    refine ⟨u :: v :: d, by simp only [List.length_cons]; omega, ?_⟩
    intro x hx
    rw [bits] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [List.map_cons, List.map_cons, bits]
    refine ⟨y + (v : A) * z, ?_, z, ?_, ?_⟩
    · rw [bits]
      exact ⟨y, h hy, z, h hz, rfl⟩
    · rw [bits]
      exact ⟨z, h hz, 0, bits_zero _ _, by simp⟩
    · rw [ha]
      ring

end Principal

section Measures

variable {I : Type} (μ : FMeasure I)

private theorem evalZero : μ.eval (fun _ => 0) = 0 := by
  simpa using μ.eval_mul 0 (fun _ => 0)

private theorem evalSum (s : Finset I) (v : I → I → ℝ) :
    μ.eval (fun j => ∑ i ∈ s, v i j) = ∑ i ∈ s, μ.eval (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalZero μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [μ.eval_add, ih]

private theorem evalOver (s : Finset I) (hs : μ.finite_support.choose ⊆ s) (f : I → ℝ) :
    μ.eval f = ∑ i ∈ s, μ.weight i * f i := by
  classical
  let v (i j : I) : ℝ := f i * (if i = j then 1 else 0)
  calc
    μ.eval f = μ.eval (fun j => ∑ i ∈ s, v i j) := by
      apply μ.finite_support.choose_spec
      intro j hj
      simp [v, mul_ite, hs hj]
    _ = ∑ i ∈ s, μ.eval (v i) := evalSum μ s v
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold v FMeasure.weight
      rw [μ.eval_mul, mul_comm]

private theorem evalSupport (f : I → ℝ) :
    μ.eval f = ∑ i ∈ μ.supp, μ.weight i * f i := by
  classical
  rw [evalOver μ μ.finite_support.choose (fun _ h => h) f]
  symm
  unfold FMeasure.supp
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i hi h
  have hw : μ.weight i = 0 := by
    by_contra hn
    exact h (Finset.mem_filter.mpr ⟨hi, hn⟩)
  rw [hw, zero_mul]

private theorem weightNonneg (i : I) : 0 ≤ μ.weight i := by
  classical
  rw [← evalZero μ]
  unfold FMeasure.weight
  apply μ.mono
  intro j
  split <;> simp

private theorem supportMass : μ.supp.Nonempty ↔ 0 < μ.mass := by
  have hm : μ.mass = ∑ i ∈ μ.supp, μ.weight i := by
    simpa [FMeasure.mass] using evalSupport μ (fun _ => 1)
  rw [hm]
  constructor
  · intro h
    refine Finset.sum_pos (fun i hi => ?_) h
    have hn : μ.weight i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact lt_of_le_of_ne (weightNonneg μ i) hn.symm
  · intro h
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at h
    exact lt_irrefl _ h

private theorem swapEval {J : Type} (ν : FMeasure J) (f : I → J → ℝ) :
    μ.eval (fun i => ν.eval (f i)) = ν.eval (fun j => μ.eval (fun i => f i j)) := by
  simp_rw [evalSupport μ, evalSupport ν, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    mul_left_comm _ _ _

private theorem evalSchwarz (f g : I → ℝ) :
    μ.eval (fun i => f i * g i) ^ 2 ≤
      μ.eval (fun i => f i ^ 2) * μ.eval (fun i => g i ^ 2) := by
  simp_rw [evalSupport μ]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (weightNonneg μ i) (sq_nonneg _)
  · exact fun i _ => mul_nonneg (weightNonneg μ i) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

private theorem measureExt (ν : FMeasure I) (h : ∀ i, μ.weight i = ν.weight i) : μ = ν := by
  classical
  have he : μ.eval = ν.eval := by
    funext f
    let s := μ.finite_support.choose ∪ ν.finite_support.choose
    rw [evalOver μ s Finset.subset_union_left f, evalOver ν s Finset.subset_union_right f]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]
  cases μ
  cases ν
  cases he
  rfl

end Measures

end EchoPaletteProof

open EchoPaletteProof

theorem Conjectures.Bsd.UpperAirSubsP373EchoSamplingFmeasure : (Conjectures.Bsd.UpperAirSubsV1.Echo.EchoSamplingFMeasureProp) := by
  refine ⟨reducedFull, principalFull, ?_, fun _ _ _ _ => liftFull,
    fun _ => evalSupport, fun _ => supportMass, fun _ _ μ ν f => swapEval μ ν f,
    fun _ => evalSchwarz, fun _ => measureExt⟩
  intro A _ _ _ h2 k bound
  obtain ⟨l, hl, h⟩ := principalFull A k bound
  obtain ⟨d, hd, hd'⟩ := replaceUnits h2 l
  exact ⟨d, by omega, fun x => hd' (h x)⟩
