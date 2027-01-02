import Mathlib

open Polynomial

theorem Conjectures.Goldbach.AllqCubicJet : (∀ (K : Type) [Field K] [Fintype K] [CharP K 3], ∀ M B : Polynomial K, M.Monic → Squarefree M → 0 < M.natDegree → IsCoprime B M → Set.ncard {C : Polynomial K | C.degree < ↑(3*M.natDegree) ∧ M^3 ∣ B * Polynomial.derivative C - Polynomial.derivative B * C} = Fintype.card K ^ M.natDegree) := by
  classical
  intro K _ _ _ M B hM _ _ hBM
  let d := M.natDegree
  let Q := M ^ 3
  have hQ : Q.Monic := hM.pow 3
  have hdeg : Q.degree = (↑(3 * d) : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ.ne_zero]
    exact congrArg (fun n : ℕ => (n : WithBot ℕ)) (hM.natDegree_pow 3)
  have hthree : ((3 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K 3 3).2 dvd_rfl
  have hder : derivative Q = 0 := by
    change derivative (M ^ 3) = 0
    rw [derivative_pow, hthree, C_0, zero_mul, zero_mul]
  have hcop : IsCoprime B Q := hBM.pow_right
  have hcopSq : IsCoprime Q (B ^ 2) := hcop.symm.pow_right
  let W (P : Polynomial K) := B * derivative P - derivative B * P
  have hWB (P : Polynomial K) : W (B * P) = B ^ 2 * derivative P := by
    dsimp [W]
    rw [derivative_mul]
    ring
  have hcongr (P R : Polynomial K) (h : Q ∣ P - R) :
      (Q ∣ W P) ↔ (Q ∣ W R) := by
    apply dvd_iff_dvd_of_dvd_sub
    obtain ⟨U, hU⟩ := h
    have hd : derivative P - derivative R = Q * derivative U := by
      rw [← derivative_sub, hU, derivative_mul, hder, zero_mul, zero_add]
    refine ⟨B * derivative U - derivative B * U, ?_⟩
    calc
      W P - W R = B * (derivative P - derivative R) - derivative B * (P - R) := by
        dsimp [W]
        ring
      _ = Q * (B * derivative U - derivative B * U) := by rw [hd, hU]; ring
  have hunique (P R : Polynomial K) (hP : P.degree < Q.degree)
      (hR : R.degree < Q.degree) (h : Q ∣ P - R) : P = R :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt h
      ((degree_sub_le P R).trans_lt (max_lt hP hR)))
  let S : Set (Polynomial K) := {P | P.degree < Q.degree ∧ Q ∣ W P}
  let T : Set (Polynomial K) := {P | P.degree < Q.degree ∧ derivative P = 0}
  let f : T → S := fun P =>
    ⟨(B * P.val) %ₘ Q, degree_modByMonic_lt _ hQ,
      (hcongr _ _ (dvd_modByMonic_sub _ _)).2 (by
        rw [hWB, P.property.2, mul_zero]
        exact dvd_zero _)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro P R he
      have he' : (B * P.val) %ₘ Q = (B * R.val) %ₘ Q :=
        congrArg (fun s : S => s.val) he
      have h₁ := dvd_modByMonic_sub (B * P.val) Q
      have h₂ := dvd_modByMonic_sub (B * R.val) Q
      rw [he'] at h₁
      have hh := dvd_sub h₂ h₁
      have hh' : Q ∣ B * (P.val - R.val) := by
        convert hh using 1 <;> ring
      exact Subtype.ext (hunique _ _ P.property.1 R.property.1
        (hcop.symm.dvd_of_dvd_mul_left hh'))
    · intro R
      obtain ⟨A, E, hAE⟩ := hcop
      let P := (A * R.val) %ₘ Q
      have hP : P.degree < Q.degree := degree_modByMonic_lt _ hQ
      obtain ⟨U, hU⟩ := dvd_modByMonic_sub (A * R.val) Q
      change P - A * R.val = Q * U at hU
      have hU' : P = A * R.val + Q * U := by
        calc
          P = (P - A * R.val) + A * R.val := by ring
          _ = A * R.val + Q * U := by rw [hU, add_comm]
      have hrel : Q ∣ B * P - R.val := by
        refine ⟨B * U - E * R.val, ?_⟩
        calc
          B * P - R.val = (A * B + E * Q) * R.val - R.val +
              Q * (B * U - E * R.val) := by rw [hU']; ring
          _ = _ := by rw [hAE, one_mul, sub_self, zero_add]
      have hw := (hcongr _ _ hrel).2 R.property.2
      rw [hWB] at hw
      have hpzero : derivative P = 0 :=
        eq_zero_of_dvd_of_degree_lt (hcopSq.dvd_of_dvd_mul_left hw)
          (degree_derivative_le.trans_lt hP)
      refine ⟨⟨P, hP, hpzero⟩, Subtype.ext ?_⟩
      change (B * P) %ₘ Q = R.val
      apply hunique _ _ (degree_modByMonic_lt _ hQ) R.property.1
      convert dvd_add (dvd_modByMonic_sub (B * P) Q) hrel using 1 <;> ring
  have hvanish (P : T) (j : ℕ) (hj : ¬ 3 ∣ j) : P.val.coeff j = 0 := by
    cases j with
    | zero => exact (hj (dvd_zero _)).elim
    | succ j =>
      have hh := congrArg (fun p : Polynomial K => p.coeff j) P.property.2
      change (derivative P.val).coeff j = (0 : Polynomial K).coeff j at hh
      rw [coeff_derivative, coeff_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right fun hz =>
        hj ((CharP.cast_eq_zero_iff K 3 (j + 1)).mp
          (by simpa only [Nat.cast_add, Nat.cast_one] using hz))
  let build (a : Fin d → K) : Polynomial K := ∑ i : Fin d, monomial (3 * i.val) (a i)
  have hit (a : Fin d → K) (i : Fin d) : (build a).coeff (3 * i.val) = a i := by
    dsimp [build]
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · exact coeff_monomial_same _ _
    · intro b _ hb
      apply coeff_monomial_of_ne
      intro he
      apply hb
      apply Fin.ext
      omega
    · simp
  have miss (a : Fin d → K) (j : ℕ) (hj : ∀ i : Fin d, 3 * i.val ≠ j) :
      (build a).coeff j = 0 := by
    dsimp [build]
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => coeff_monomial_of_ne _ (Ne.symm (hj i))
  let g : (Fin d → K) → T := fun a => ⟨build a, by
    change (build a).degree < Q.degree
    rw [hdeg, degree_lt_iff_coeff_zero]
    intro j hj
    apply miss
    intro i
    have hi := i.isLt
    omega, by
    change derivative (build a) = 0
    apply Polynomial.ext
    intro j
    rw [coeff_derivative, coeff_zero]
    by_cases hj : 3 ∣ j + 1
    · have hz : (j : K) + 1 = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (CharP.cast_eq_zero_iff K 3 (j + 1)).2 hj
      rw [hz, mul_zero]
    · rw [miss a (j + 1) (by
        intro i hi
        exact hj ⟨i.val, hi.symm⟩), zero_mul]⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      funext i
      have hh := congrArg (fun P : T => P.val.coeff (3 * i.val)) h
      change (build a).coeff (3 * i.val) = (build b).coeff (3 * i.val) at hh
      simpa only [hit] using hh
    · intro P
      let a : Fin d → K := fun i => P.val.coeff (3 * i.val)
      refine ⟨a, Subtype.ext ?_⟩
      change build a = P.val
      apply Polynomial.ext
      intro j
      by_cases hj : ∃ i : Fin d, 3 * i.val = j
      · obtain ⟨i, rfl⟩ := hj
        exact hit a i
      · rw [miss a j (fun i hi => hj ⟨i, hi⟩)]
        symm
        by_cases hd : 3 ∣ j
        · obtain ⟨k, hk⟩ := hd
          have hk' : d ≤ k := by
            by_contra h
            exact hj ⟨⟨k, Nat.lt_of_not_ge h⟩, hk.symm⟩
          have hh := P.property.1
          rw [hdeg, degree_lt_iff_coeff_zero] at hh
          exact hh j (by omega)
        · exact hvanish P j hd
  have hc := Nat.card_congr ((Equiv.ofBijective g hg).trans (Equiv.ofBijective f hf))
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Nat.card_coe_set_eq] at hc
  simpa only [S, hdeg, Q, W, d] using hc.symm
