import Mathlib

private theorem arc_zero_eval {k : Type} [Field k] [Infinite k]
    (p : Polynomial k) (h : ∀ t : k, t ≠ 0 → p.eval t = 0) :
    p.eval 0 = 0 := by
  have hp : Polynomial.X * p = 0 := by
    apply Polynomial.funext
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp [h t ht]
  have := (mul_eq_zero.mp hp).resolve_left Polynomial.X_ne_zero
  simp [this]

private theorem arc_linear_zero {k : Type} [Field k] [Infinite k] {n : ℕ}
    (f : Fin n → Polynomial k) (u : (Fin n → k) →ₗ[k] k)
    (h : ∀ t : k, t ≠ 0 → u (fun i => (f i).eval t) = 0) :
    u (fun i => (f i).eval 0) = 0 := by
  let v := fun i j : Fin n => if i = j then (1 : k) else 0
  let p := ∑ i, f i * Polynomial.C (u (v i))
  have he (t : k) : p.eval t = u (fun i => (f i).eval t) := by
    have hv : (fun i => (f i).eval t) = ∑ i, (f i).eval t • v i := by
      funext j
      simp [Finset.sum_apply, v, mul_ite]
    rw [hv, map_sum]
    simp [p, Polynomial.eval_finsetSum]
  rw [← he]
  exact arc_zero_eval p fun t ht => (he t).trans (h t ht)

private theorem arc_cone_zero {k : Type} [Field k] [Infinite k] {n : ℕ}
    (f : Fin n → Polynomial k) (p : MvPolynomial (Fin n) k)
    (h : ∀ t : k, t ≠ 0 → MvPolynomial.eval (fun i => (f i).eval t) p = 0) :
    MvPolynomial.eval (fun i => (f i).eval 0) p = 0 := by
  let F := MvPolynomial.eval₂Hom Polynomial.C f
  have he (t : k) (q : MvPolynomial (Fin n) k) :
      (F q).eval t = MvPolynomial.eval (fun i => (f i).eval t) q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [F, MvPolynomial.eval₂Hom_C]
    | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, Polynomial.eval_mul, ha, map_mul, MvPolynomial.eval_X]
      simp [F, MvPolynomial.eval₂Hom_X']
  rw [← he]
  exact arc_zero_eval (F p) fun t ht => (he t p).trans (h t ht)

theorem Conjectures.LanglandsBridges.RamifiedContactAllRelativePositions : (by
  classical
  exact
    ∀ (k : Type) [Field k] [Infinite k] [CharP k 2] (n : ℕ)
      (G A C W : Type) [Group G] [AddCommGroup A]
      (H B L M : Subgroup G) (z : G)
      (lam e : A) (T : A → G) (grade : A →+ ℤ)
      (weyl : W → A →+ A) (dom : A → C) (pos : G → C)
      (height : C → ℕ) (m : G → ℕ),
      let I := Fin n
      let V := I → k
      let bound := fun g : G => pos g = dom 0 ∨ pos g = dom lam
      let mu := fun j : ℕ =>
        if Even j then (j / 2) • lam else (j / 2 + 1) • lam - e
      ∀ (coeff : G → ℤ → Module.End k V)
        (ψ : ℕ → Module.Dual k V)
        (br : V →ₗ[k] V →ₗ[k] V)
        (P : V →ₗ[k] (Fin 2 → k))
        (Z : Set (MvPolynomial I k)) (root : V → G)
        (f : I → Polynomial k),
        let integral := fun g : G =>
          ∀ (d : ℕ) (x : V), (0 < d → ∃ N : ℕ, ∀ l : ℕ, (N ≤ l →
            (∑ j ∈ Finset.range l, ψ j (coeff g (-((d+j : ℕ) : ℤ)) x)) = 0))
        let cone := fun x : V => ∀ p ∈ Z, MvPolynomial.eval x p = 0
        let arc := fun t : k => fun i => Polynomial.eval t (f i)
        let pole := fun g => coeff g (-2)
        let middle := fun g => ∀ x : V, P (pole g x) = 0
        B ≤ L → z ∈ H → z ∈ M → z ^ 2 = T lam →
        (∀ g ∈ H, ∃ a ∈ B, ∃ b ∈ B, g = a * z^(m g) * b) →
        (∀ g, (integral g → ∃ h ∈ H, ∃ b ∈ L, g = h * b)) →
        (∀ g a b, (a ∈ L → b ∈ L → pos (a*g*b) = pos g)) →
        (∀ x y, T (x+y) = T x * T y) →
        (∀ x, pos (T x) = dom x) →
        (∀ g ∈ M, Commute (T lam) g) →
        (∃ a ∈ L ⊓ M, ∃ b ∈ L ⊓ M, ∃ x : A,
          grade x = 1 ∧ z = a * T x * b) →
        (∀ w x, dom (weyl w x) = dom x) →
        (∀ x, (grade x = 1 → dom x = dom lam →
          ∃ w, weyl w lam = lam ∧ weyl w x = lam - e)) →
        height (dom 0) = 0 → 0 < height (dom lam) →
        (∀ j : ℕ, height (dom (j • lam)) = j * height (dom lam)) →
        (∀ g h, height (pos (g*h)) ≤ height (pos g) + height (pos h)) →
        (∀ a ∈ B, ∀ b ∈ L, ¬middle (a * T lam * b)) →
        (∀ x : V, (cone x → x ≠ 0 →
          pos (root x) = dom lam ∧
          (∀ j : ℤ, (j < -2 → coeff (root x) j = 0)) ∧
          (∀ y : V, coeff (root x) (-1) y = br x y) ∧
          (∀ y : V, ∃ c : k, pole (root x) y = c • x))) →
        arc 0 ≠ 0 → P (arc 0) = 0 →
        (∀ t : k, (t ≠ 0 → cone (arc t) ∧ ψ 0 (arc t) = 0 ∧ ψ 1 (arc t) = 0 ∧
          ∀ y : V, ψ 0 (br (arc t) y) = 0)) →
        (∃ g ∈ H, m g = 1 ∧ pos g = dom lam) ∧
        (∀ g ∈ H, pos g = dom (mu (m g)) ∧ (bound g ↔ m g ≤ 2)) ∧
        ∀ a ∈ H, ∀ b ∈ H,
          pos (a⁻¹*b) = dom (mu (m (a⁻¹*b))) ∧ (bound (a⁻¹*b) ↔ m (a⁻¹*b) ≤ 2)) := by
  classical
  intro k _ _ _ n G A C W _ _ H B L M z lam e T grade weyl dom pos height m
  intro I V bound mu coeff ψ br P Z root f integral cone arc pole middle
  intro hBL hzH _ hz2 dec liftG invpos addT posT comm factZ orbit transW
  intro hzero hpos hscale subadd obstruction roots hn hp family
  have hc : cone (arc 0) := by
    intro p h
    exact arc_cone_zero f p fun t ht => (family t ht).1 p h
  obtain ⟨hr, low, first, second⟩ := roots _ hc hn
  have hmid : middle (root (arc 0)) := by
    intro y
    obtain ⟨c, h⟩ := second y
    rw [h, map_smul, hp, smul_zero]
  have hint : integral (root (arc 0)) := by
    intro d y hd
    refine ⟨0, fun l _ => Finset.sum_eq_zero fun j _ => ?_⟩
    by_cases h : d + j = 1
    · have hj : j = 0 := by omega
      rw [h, hj, Nat.cast_one, first]
      exact arc_linear_zero f ((ψ 0).comp (br.flip y)) fun t ht =>
        (family t ht).2.2.2 y
    by_cases h2 : d + j = 2
    · obtain ⟨c, hy⟩ := second y
      change coeff (root (arc 0)) (-2) y = _ at hy
      have hj : ψ j (arc 0) = 0 := by
        apply arc_linear_zero f (ψ j)
        intro t ht
        rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
        · exact (family t ht).2.1
        · exact (family t ht).2.2.1
      rw [show -((d+j : ℕ) : ℤ) = -2 by omega, hy, map_smul, hj, smul_zero]
    rw [low _ (by omega), LinearMap.zero_apply, map_zero]
  have powers (j : ℕ) : (T lam)^j = T (j • lam) := by
    induction j with
    | zero =>
      rw [pow_zero, zero_smul]
      apply mul_left_cancel (a := T 0)
      rw [mul_one, ← addT, zero_add]
    | succ j ih => rw [pow_succ, ih, ← addT, succ_nsmul]
  have evenpos (j : ℕ) : pos (z^(2*j)) = dom (j • lam) := by
    rw [pow_mul, hz2, powers, posT]
  have reducePos (g : G) (hg : g ∈ H) : pos g = pos (z^(m g)) := by
    obtain ⟨a, ha, b, hb, eq⟩ := dec g hg
    exact (congrArg pos eq).trans (invpos _ _ _ (hBL ha) (hBL hb))
  have small (g : G) (hg : g ∈ H) (hb : bound g) : m g ≤ 2 := by
    have hu : height (pos g) ≤ height (dom lam) := by
      rcases hb with h | h <;> rw [h] <;> omega
    rw [reducePos g hg] at hu
    have hs := subadd (z^(m g)) (z^(m g))
    rw [← pow_add, ← two_mul, evenpos, hscale] at hs
    apply Nat.le_of_mul_le_mul_right _ hpos
    omega
  obtain ⟨g, hg, b, hb, eq⟩ := liftG _ hint
  have pg : pos g = dom lam := by
    rw [eq] at hr
    have hi := invpos g 1 b L.one_mem hb
    rw [one_mul] at hi
    exact hi.symm.trans hr
  have mg : m g = 1 := by
    have le := small g hg (Or.inr pg)
    have nz : m g ≠ 0 := by
      intro h
      have he := reducePos g hg
      rw [pg, h, ← show 2 * (0 : ℕ) = 0 by rfl, evenpos, zero_smul] at he
      rw [he, hzero] at hpos
      omega
    have ne : m g ≠ 2 := by
      intro h
      obtain ⟨a, ha, c, hc', eg⟩ := dec g hg
      rw [h, hz2] at eg
      rw [eq, eg, mul_assoc (a * T lam)] at hmid
      exact obstruction a ha _ (L.mul_mem (hBL hc') hb) hmid
    omega
  have pz := reducePos g hg
  rw [mg, pow_one, pg] at pz
  obtain ⟨a, ha, c, hcc, x, hx, ez⟩ := factZ
  have px : dom x = dom lam := by
    rw [← posT, ← invpos (T x) a c ha.1 hcc.1, ← ez, ← pz]
  obtain ⟨w, wl, wx⟩ := transW x hx px
  have formula (j : ℕ) : pos (z^j) = dom (mu j) := by
    unfold mu
    split
    next h =>
      rw [Nat.even_iff] at h
      exact (congrArg (fun i : ℕ => pos (z^i))
        (show j = 2 * (j / 2) by omega)).trans (evenpos _)
    next h =>
      rw [Nat.even_iff] at h
      let r := j / 2
      have hj : j = 2*r + 1 := by unfold r; omega
      have he : z^j = a * T (r • lam + x) * c := by
        calc
          z^j = (T lam)^r * z := by rw [hj, pow_succ, pow_mul, hz2]
          _ = (T lam)^r * (a * T x * c) := by rw [← ez]
          _ = a * T (r • lam + x) * c := by
            rw [← mul_assoc, ← mul_assoc, ((comm a ha.2).pow_left r).eq,
              mul_assoc a, powers, ← addT]
      rw [he, invpos _ _ _ ha.1 hcc.1, posT, ← orbit w (r • lam + x),
        map_add, map_nsmul, wl, wx, ← add_sub_assoc, ← succ_nsmul]
  have allG (u : G) (hu : u ∈ H) :
      pos u = dom (mu (m u)) ∧ (bound u ↔ m u ≤ 2) := by
    refine ⟨(reducePos u hu).trans (formula _), small u hu, fun le => ?_⟩
    unfold bound
    rw [reducePos u hu]
    interval_cases m u
    · exact Or.inl (by simpa using evenpos 0)
    · exact Or.inr (by simpa using pz.symm)
    · exact Or.inr (by rw [hz2, posT])
  exact ⟨⟨g, hg, mg, pg⟩, allG, fun u hu v hv => allG _ (H.mul_mem (H.inv_mem hu) hv)⟩
