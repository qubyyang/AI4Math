import Mathlib

theorem Conjectures.LanglandsBridges.VerticalFourAxisTraceCriterion : (by
  classical
  exact
    ∀ (p q n d a r : ℕ) [Fact p.Prime], p ≠ 2 → 1 < q → 0 < r →
      let E := AlgebraicClosure (Padic p)
      let A := ℤ →₀ E
      let str := fun f : A => f.sum (fun j z => (-1 : E) ^ j * z)
      let e := (q : E)
      let P := Fin 4 → Bool
      ∀ (μ : E) (M₀ M₁ C R : A) (T : P → A), μ ≠ 0 →
        let M := (e-1)^4 * e^a * (r : E) * μ
        let L := (e-1) * e^((n : ℤ) - d - 1) * M
        str M₀ = M →
        (∃ f g h : A, ∀ j : ℤ,
          M₁ j = f j + h (j-1) ∧ M₀ j = f j + g j ∧ C j = g j + h j) →
        (∀ j : ℤ, e^n * (C (j-4-2*(n : ℤ)) + e*C (j-5-2*(n : ℤ))) =
          e^(d+1) * R (j-2*(d : ℤ)-1)) →
        (∃ (B : ℕ → P → A) (f g h : Fin 4 → P → A),
          B 0 = T ∧ (∀ u, B 4 u = M₁) ∧
          ∀ (i : Fin 4) (u : P) (j : ℤ),
            B i.val (Function.update u i false) j = f i u j + h i u (j-1) ∧
            B i.val (Function.update u i true) j = f i u j + g i u j ∧
            B (i.val+1) u j = g i u j + h i u j) →
        M ≠ 0 ∧ str M₁ = M - e^((d : ℤ)+1-n) / (e-1) * str R ∧
        ((∀ u, str (T u) = 0) → str R = L ∧ L ≠ 0 ∧ C ≠ 0) ∧
        ((str R ≠ L ∨ R = 0 ∨ C = 0) →
          str M₁ ≠ 0 ∧ ∃ u : P, str (T u) ≠ 0)) := by
  classical
  intro p q n d a r hp _ hq hr E A str e P μ M₀ M₁ C R T hμ M L hM₀ hseq hrel hbox
  have he : e ≠ 0 := Nat.cast_ne_zero.mpr (by omega : q ≠ 0)
  have he1 : e - 1 ≠ 0 := sub_ne_zero.mpr (by
    change (q : E) ≠ 1
    exact_mod_cast (by omega : q ≠ 1))
  have hr' : (r : E) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hM : M ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ he1) (pow_ne_zero _ he)) hr') hμ
  have hL : L ≠ 0 := mul_ne_zero (mul_ne_zero he1 (zpow_ne_zero _ he)) hM
  have add (x y : A) : str (x + y) = str x + str y := by
    unfold str
    exact Finsupp.sum_add_index' (by simp) (by intros; simp [mul_add])
  have scale (b : E) (x : A) : str (b • x) = b * str x := by
    unfold str
    rw [Finsupp.sum_smul_index (by simp)]
    unfold Finsupp.sum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  let emb := fun k : ℕ => (⟨fun j : ℤ => j + (k : ℤ), fun _ _ h => add_right_cancel h⟩ : ℤ ↪ ℤ)
  let shift := fun (k : ℕ) (x : A) => x.embDomain (emb k)
  have app (k : ℕ) (x : A) (j : ℤ) : shift k x j = x (j - k) := by
    have h := Finsupp.embDomain_apply_self (emb k) x (j - k)
    change shift k x (j - (k : ℤ) + k) = x (j - k) at h
    rw [sub_add_cancel] at h
    exact h
  have sign (k : ℕ) (x : A) : str (shift k x) = (-1 : E)^k * str x := by
    unfold str shift
    rw [Finsupp.sum_embDomain]
    unfold Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (-1 : E) ^ (j + (k : ℤ)) * x j = _
    rw [zpow_add₀ (by simp : (-1 : E) ≠ 0), zpow_natCast]
    ring
  have triangle (x y z f g h : A)
      (hs : ∀ j : ℤ, x j = f j + h (j-1) ∧ y j = f j + g j ∧ z j = g j + h j) :
      str x = str y - str z := by
    have hx : x = f + shift 1 h := by
      apply Finsupp.ext
      intro j
      change x j = f j + shift 1 h j
      rw [app, Nat.cast_one]
      exact (hs j).1
    have hy : y = f + g := Finsupp.ext fun j => (hs j).2.1
    have hz : z = g + h := Finsupp.ext fun j => (hs j).2.2
    rw [hx, hy, hz, add, add, add, sign, pow_one]
    ring
  obtain ⟨f, g, h, hs⟩ := hseq
  have htrace := triangle M₁ M₀ C f g h hs
  rw [hM₀] at htrace
  have eq : e^n • (shift (4+2*n) C + e • shift (5+2*n) C) =
      e^(d+1) • shift (2*d+1) R := by
    ext j
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, app,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← sub_sub]
    exact hrel j
  have ht := congrArg str eq
  rw [scale, add, scale, scale, sign, sign, sign] at ht
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, mul_one, one_mul] at ht
  have balance : e^n * (e-1) * str C = e^(d+1) * str R := by
    linear_combination -ht
  have hc : str C = e^((d : ℤ)+1-n) / (e-1) * str R := by
    rw [zpow_sub₀ he, zpow_add₀ he, zpow_natCast, zpow_natCast, zpow_one]
    rw [pow_succ] at balance
    field_simp
    linear_combination balance
  obtain ⟨B, F, G, H, hB, htop, step⟩ := hbox
  have vanish (zero : ∀ u, str (T u) = 0) : str M₁ = 0 := by
    have layers (k : ℕ) (hk : k ≤ 4) : ∀ u, str (B k u) = 0 := by
      induction k with
      | zero => rwa [hB]
      | succ k ih =>
        intro u
        let i : Fin 4 := ⟨k, by omega⟩
        have t := triangle _ _ _ _ _ _ (step i u)
        have prev := ih (by omega)
        rw [prev, prev, zero_sub] at t
        exact neg_eq_zero.mp t.symm
    simpa only [htop] using layers 4 le_rfl (fun _ => false)
  have consequence (zero : str M₁ = 0) : str R = L ∧ L ≠ 0 ∧ C ≠ 0 := by
    have cm : str C = M := (sub_eq_zero.mp (htrace.symm.trans zero)).symm
    rw [cm] at balance
    refine ⟨?_, hL, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero (d+1) he)
      rw [← balance]
      unfold L
      rw [zpow_sub₀ he, zpow_sub₀ he, zpow_natCast, zpow_natCast, zpow_one, pow_succ e d]
      field_simp
      <;> ring
    · intro hzero
      apply hM
      rw [← cm, hzero]
      simp [str]
  refine ⟨hM, by rw [htrace, hc], fun zero => consequence (vanish zero), ?_⟩
  intro bad
  have nonzero : str M₁ ≠ 0 := by
    intro zero
    obtain ⟨rel, nz, cnz⟩ := consequence zero
    rcases bad with bad | bad | bad
    · exact bad rel
    · apply nz
      rw [← rel, bad]
      simp [str]
    · exact cnz bad
  refine ⟨nonzero, ?_⟩
  by_contra! allzero
  exact nonzero (vanish allzero)
