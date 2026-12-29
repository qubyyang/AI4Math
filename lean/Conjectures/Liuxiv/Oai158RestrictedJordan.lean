import Mathlib

open Polynomial

theorem Conjectures.Liuxiv.Oai158RestrictedJordan : (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n e : ℕ) (d : Fin n → K) (N : Matrix (Fin n) (Fin n) K), letI : Algebra (ZMod p) K := ZMod.algebra K p; let r := Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range d)); Commute (Matrix.diagonal d) N → N ^ (p ^ e) = 0 → ∃! c : Fin r → K, Matrix.diagonal d = ∑ j : Fin r, c j • ((Matrix.diagonal d + N) ^ (p ^ (e + j.val)))) := by
  classical
  intro p hp K _ _ n e d N
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let V := Submodule.span (ZMod p) (Set.range d)
  intro r hcomm hn
  letI : Module.Finite (ZMod p) V := Module.Finite.span_of_finite _ (Set.finite_range d)
  let b : Module.Basis (Fin r) (ZMod p) V := Module.finBasis (ZMod p) V
  letI : Fintype V := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  let L (c : Fin r → K) : K →ₗ[ZMod p] K :=
    ∑ j : Fin r, c j • (iterateFrobenius K p (e + j.val)).toAddMonoidHom.toZModLinearMap p
  have hL (c : Fin r → K) (x : K) :
      L c x = ∑ j : Fin r, c j * x ^ (p ^ (e + j.val)) := by
    unfold L
    rw [LinearMap.sum_apply]
    rfl
  let T : (Fin r → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun c i => L c (b i)
      map_add' := by
        intro c a
        funext i
        simp [hL, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext i
        simp [hL, Finset.mul_sum, mul_assoc] }
  have hT (c : Fin r → K) (f : K →ₗ[ZMod p] K)
      (h : T c = fun i => f (b i)) (x : V) : L c x = f x := by
    have he : (L c).comp V.subtype = f.comp V.subtype := by
      apply b.ext
      intro i
      exact congrFun h i
    exact DFunLike.congr_fun he x
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro c hc
    funext j
    let P : K[X] := ∑ k : Fin r, C (c k) * X ^ (p ^ k.val)
    have hz : P = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
        ((iterateFrobenius K p e).injective.comp
          (Subtype.val_injective : Function.Injective (fun x : V => (x : K))))
      · intro x
        have hx : L c x = 0 := hT c 0 hc x
        rw [hL] at hx
        simpa only [P, Function.comp_apply, iterateFrobenius_def, eval_finsetSum,
          eval_mul, eval_C, eval_pow, eval_X, pow_add, pow_mul] using hx
      · rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
        change P.natDegree < p ^ r
        refine lt_of_le_of_lt (b := p ^ (r - 1)) ?_ ?_
        · unfold P
          apply natDegree_sum_le_of_forall_le
          intro k _
          exact (natDegree_C_mul_X_pow_le _ _).trans
            (Nat.pow_le_pow_right hp.out.pos (by omega))
        · exact pow_lt_pow_right₀ hp.out.one_lt (by have hj : j.val < r := j.isLt; omega)
    have hcoeff := congrArg (fun Q : K[X] => Q.coeff (p ^ j.val)) hz
    change P.coeff (p ^ j.val) = (0 : K[X]).coeff (p ^ j.val) at hcoeff
    unfold P at hcoeff
    rw [finsetSum_coeff, Finset.sum_eq_single j] at hcoeff
    · simpa [coeff_C_mul_X_pow] using hcoeff
    · intro k _ hkj
      have hne : p ^ j.val ≠ p ^ k.val := fun he =>
        hkj (Fin.ext ((pow_right_strictMono₀ hp.out.one_lt).injective he.symm))
      simp [coeff_C_mul_X_pow, hne]
    · simp
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) rfl).mp hi
  have hm (j : Fin r) :
      (Matrix.diagonal d + N) ^ (p ^ (e + j.val)) =
        Matrix.diagonal (d ^ (p ^ (e + j.val))) := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => exact Subsingleton.elim _ _
    | inr h =>
      rw [add_pow_char_pow_of_commute p _ hcomm, Matrix.diagonal_pow]
      have hz : N ^ (p ^ (e + j.val)) = 0 := by
        rw [pow_add, pow_mul, hn, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
      rw [hz, add_zero]
  obtain ⟨c, hc⟩ := hs (fun i => (b i : K))
  refine ⟨c, ?_, ?_⟩
  · ext i k
    by_cases hik : i = k
    · subst k
      have hx : L c (d i) = d i :=
        hT c LinearMap.id hc ⟨d i, Submodule.subset_span (Set.mem_range_self i)⟩
      simpa [hL, hm, Matrix.sum_apply] using hx.symm
    · simp [hm, Matrix.sum_apply, Matrix.diagonal_apply, hik]
  · intro a ha
    have he : Set.EqOn (L a) (LinearMap.id : K →ₗ[ZMod p] K) (Set.range d) := by
      rintro _ ⟨i, rfl⟩
      have hx := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i) ha
      simpa [hm, Matrix.sum_apply, hL] using hx.symm
    apply hi
    rw [hc]
    funext i
    exact LinearMap.eqOn_span he (b i).property
