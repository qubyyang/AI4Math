import Conjectures.Bsd.ClosureExportErUpperMegaA

open Conjectures.Bsd.ErUpperMegaA

private theorem erNormProduct {K : Type} [Field K] [NumberField K]
    (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∏ v : K →+* F, v x = (Algebra.norm ℚ x : F) := by
  rw [← eq_ratCast (algebraMap ℚ F), Algebra.norm_eq_prod_embeddings]
  exact (RingHom.equivRatAlgHom K F).prod_comp fun v => v x

private theorem erDenPrime (p : ℕ) [Fact p.Prime]
    (E : Type) [NormedField E] [NormedAlgebra (Padic p) E]
    {q : ℚ} (h : ‖(q : E)‖ ≤ 1) : ¬ p ∣ q.den := by
  rw [← map_ratCast (algebraMap (Padic p) E) q, norm_algebraMap'] at h
  exact Rat.padicValuation_le_one_iff.mp
    ((Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp h)

private theorem erCompletionDen (p : ℕ) [Fact p.Prime]
    (E : Type) [NormedField E] [NormedAlgebra (Padic p) E]
    {q : ℚ} (h : ‖(q : UniformSpace.Completion E)‖ ≤ 1) : ¬ p ∣ q.den := by
  rw [← map_ratCast (algebraMap E (UniformSpace.Completion E)) q, norm_algebraMap'] at h
  exact erDenPrime p E (q := q) h

private theorem erIntegralNorm {q : ℚ} (hq : ∀ p : Nat.Primes, ¬ p.val ∣ q.den) :
    ∃ n : ℤ, (n : ℚ) = q := by
  have hd : q.den = 1 := by
    by_contra h
    obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd h
    exact hq ⟨r, hr⟩ hdvd
  exact ⟨q.num, by simpa [hd] using (Rat.den_mul_eq_num q).symm⟩

private theorem erFiniteBound {K : Type} [Field K] [NumberField K]
    (x : K) (p : Nat.Primes) (h : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) :
    ¬ p.val ∣ (Algebra.norm ℚ x).den := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hb : ‖(Algebra.norm ℚ x : Cp p)‖ ≤ 1 := by
    rw [← erNormProduct (Cp p) x, norm_prod]
    exact Finset.prod_le_one₀ (fun v _ => norm_nonneg _) (fun v _ => h v)
  exact erCompletionDen p.val (PadicAlgCl p.val) (q := Algebra.norm ℚ x) hb

private theorem erSmallNorm {K : Type} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) (τ : Arch K) (ht : ‖τ x‖ < 1)
    (hall : ∀ v : Arch K, ‖v x‖ ≤ 1)
    (hfinite : ∀ p : Nat.Primes, ¬ p.val ∣ (Algebra.norm ℚ x).den) : False := by
  have hsmall : ‖(Algebra.norm ℚ x : ℂ)‖ < 1 := by
    rw [← erNormProduct ℂ x, norm_prod]
    calc
      _ < ∏ _v : K →+* ℂ, (1 : ℝ) := by
        apply Finset.prod_lt_prod₀
        · intro v _
          exact norm_pos_iff.mpr ((map_ne_zero v).mpr hx)
        · exact fun v _ => hall v
        · exact ⟨τ, Finset.mem_univ _, ht⟩
      _ = 1 := Finset.prod_const_one
  obtain ⟨n, hn⟩ := erIntegralNorm hfinite
  rw [← hn, Rat.cast_intCast, Complex.norm_intCast] at hsmall
  have hlt : |n| < (1 : ℤ) := by exact_mod_cast hsmall
  have hn0 : n = 0 := by
    rw [abs_lt] at hlt
    omega
  exact (Algebra.norm_ne_zero_iff.mpr hx) (by rw [← hn, hn0, Int.cast_zero])

private theorem erConjugateBounds [PlaceAPI] {K : Type} [Field K] [NumberField K]
    (σ τ : Arch K) (hne : σ ≠ τ) (heq : ∀ y, ‖σ y‖ = ‖τ y‖) : False := by
  classical
  have hst : Place.arch σ ≠ Place.arch τ := fun h => hne (Place.arch.inj h)
  let f : Place K → ℝ := fun v =>
    if v = Place.arch σ then adelicCost K * (Module.finrank ℚ K : ℝ) + 1
    else if v = Place.arch τ then -1 else 0
  have hs : Function.support f ⊆ (↑({Place.arch σ, Place.arch τ} : Finset (Place K)) :
      Set (Place K)) := by
    intro v hv
    by_contra h
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact hv (by simp [f, h.1, h.2])
  let a : Divisor K := ⟨f, Filter.eventually_cofinite.mpr
    ((Finset.finite_toSet _).subset hs)⟩
  have ha : adelicCost K ≤ a.deg := by
    change adelicCost K ≤ (∑ᶠ v, f v) / (Module.finrank ℚ K : ℝ)
    have hpos : 0 < (Module.finrank ℚ K : ℝ) :=
      Nat.cast_pos.mpr Module.finrank_pos
    rw [le_div_iff₀ hpos, finsum_eq_sum_of_support_subset f hs,
      Finset.sum_insert (by simpa using hst), Finset.sum_singleton]
    simp [f, hst.symm]
  obtain ⟨x, hx, hb⟩ := PlaceAPI.approx a ha (fun _ => 0)
    (Filter.Eventually.of_forall fun _ => rfl) (by intros; rfl)
  have bound (v : Place K) : v.abs x ≤ Real.exp (f v) := by
    simpa only [sub_zero] using hb v
  have ht : ‖τ x‖ < 1 := by
    have h : ‖τ x‖ ≤ Real.exp (f (.arch τ)) := bound (.arch τ)
    exact h.trans_lt (Real.exp_lt_one_iff.mpr (by simp [f, hst.symm]))
  have hall (v : Arch K) : ‖v x‖ ≤ 1 := by
    by_cases hv : v = σ
    · subst v
      exact (heq x).le.trans ht.le
    by_cases hw : v = τ
    · subst v
      exact ht.le
    have h : ‖v x‖ ≤ Real.exp (f (.arch v)) := bound (.arch v)
    simpa [f, hv, hw] using h
  refine erSmallNorm hx τ ht hall ?_
  intro p
  apply erFiniteBound x p
  intro v
  have h : ‖v x‖ ≤ Real.exp (f (.fin ⟨p, v⟩)) := bound (.fin ⟨p, v⟩)
  simpa [f] using h

theorem Conjectures.Bsd.ClosureErCouponsAndChoreo : (Conjectures.Bsd.ErUpperMegaA.Targets.CouponsAndChoreography) := by
  intro api passage plus z F
  let K := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
  letI : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  letI : NumberField K := NumberField.of_module_finite ℚ K
  let σ : Arch K := algebraMap K ℂ
  let τ : Arch K := (starRingEnd ℂ).comp σ
  have hne : σ ≠ τ := by
    intro h
    have hi := DFunLike.congr_fun h (IntermediateField.AdjoinSimple.gen ℚ Complex.I)
    change Complex.I = starRingEnd ℂ Complex.I at hi
    have him := congrArg Complex.im hi
    norm_num [Complex.conj_I] at him
  exact (erConjugateBounds σ τ hne (fun y => (Complex.norm_conj (σ y)).symm)).elim
