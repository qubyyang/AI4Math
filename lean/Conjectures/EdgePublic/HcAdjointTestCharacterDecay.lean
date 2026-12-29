import Mathlib

theorem Conjectures.EdgePublic.HcAdjointTestCharacterDecay : (by
  classical
  exact (∀ (G Q E I : Type) [Group G] [Group Q] [Fintype Q]
      [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [DecidableEq I]
      (S : Subgroup G) (π : S →* Q) (ad : G →* Module.End ℂ E)
      (Act : (Q → ℂ) → Module.End ℂ (I →₀ ℂ)),
    Function.Surjective π →
    (∀ s : S, π s = 1 ↔ (s : G) ∈ Subgroup.center G) →
    (∀ g : G, ad g = 1 ↔ g ∈ Subgroup.center G) →
    let V := ℂ × E
    let N := Fintype.card Q
    let D := Module.finrank ℂ V
    ∃ ρ : Q →* Module.End ℂ V,
    let χ := fun g : Q => LinearMap.trace ℂ V (ρ g)
    let eig := fun (g : Q) (z : ℂ) => ∃ x : V, x ≠ 0 ∧ ρ g x = z • x
    let B := fun (m : ℕ) (i j : I) =>
      (Act (fun g => χ g ^ m) (Finsupp.single j 1)) i
    (∀ s : S, ∀ x : V, ρ (π s) x = (x.1, ad s x.2)) ∧
    Function.Injective ρ ∧ 0 < D ∧
    (∀ g : Q, ∀ z : ℂ, eig g z → z ^ N = 1) ∧
    (∀ g : Q, g ≠ 1 →
      (∀ z : ℂ, ∃ x : V, ρ g x ≠ z • x) ∧
      (∃ z w : ℂ, z ≠ w ∧ eig g z ∧ eig g w) ∧ ‖χ g‖ < (D : ℝ)) ∧
    ∃ r : ℝ, IsGreatest (insert 0 {t : ℝ | ∃ g : Q, g ≠ 1 ∧ t = ‖χ g‖ / D}) r ∧
      0 ≤ r ∧ r < 1 ∧ (N = 1 → r = 0) ∧
      (1 < N → r^2 ≤ 1 - 2 * (1 - Real.cos (2 * Real.pi / N)) / (D : ℝ)^2) ∧
      ∃ m : ℕ, 1 ≤ m ∧ N * r ^ m < 1/2 ∧ 0 < 1/2 - N * r ^ m ∧
        (Act 1 = 1 → (∀ l : ℕ, Act (fun g => χ g ^ (l+1)) =
          Act χ * Act (fun g => χ g ^ l)) →
          ∀ i j, B m i j = (((Act χ)^m) (Finsupp.single j 1)) i))) := by
  classical
  intro G Q E I _ _ _ _ _ _ _ S π ad Act sur hp ha V N D
  choose s hs using sur
  have compat (a b : S) (h : π a = π b) : ad a = ad b := by
    have e := (ha _).2 ((hp (a⁻¹ * b)).1 (by rw [map_mul, map_inv, h, inv_mul_cancel]))
    calc
      ad a = ad a * ad (↑(a⁻¹ * b : S) : G) := by rw [e, mul_one]
      _ = ad b := by rw [← map_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  let F (q : Q) : Module.End ℂ V :=
    (LinearMap.id : Module.End ℂ ℂ).prodMap (ad (s q))
  let ρ : Q →* Module.End ℂ V :=
    { toFun := F
      map_one' := by
        have e := (ha _).2 ((hp (s 1)).1 (hs 1))
        apply LinearMap.ext
        intro x
        change (x.1, ad (s 1) x.2) = x
        rw [e]
        rfl
      map_mul' := by
        intro a b
        have e := compat (s (a*b)) (s a * s b) (by rw [hs, map_mul, hs, hs])
        apply LinearMap.ext
        intro x
        change (x.1, ad (s (a*b)) x.2) = (x.1, ad (s a) (ad (s b) x.2))
        rw [e, Subgroup.coe_mul, map_mul]
        rfl }
  refine ⟨ρ, ?_⟩
  intro χ eig B
  have inj : Function.Injective ρ := by
    intro a b h
    have e : ρ (a⁻¹*b) = 1 := by rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]
    have f : ad (s (a⁻¹*b)) = 1 := by
      apply LinearMap.ext
      intro x
      exact congrArg Prod.snd (DFunLike.congr_fun e ((0 : ℂ), x))
    exact inv_mul_eq_one.mp ((hs (a⁻¹*b)).symm.trans ((hp _).2 ((ha _).1 f)))
  have hd : 0 < D := Module.finrank_pos
  have hn : 0 < N := Fintype.card_pos
  have dn : (0 : ℝ) < D := by exact_mod_cast hd
  have nn : (0 : ℝ) < N := by exact_mod_cast hn
  have periodic (g : Q) : ρ g ^ N = 1 := by
    rw [← map_pow, show g ^ N = 1 from pow_card_eq_one, map_one]
  have roots (g : Q) (z : ℂ) (h : eig g z) : z ^ N = 1 := by
    obtain ⟨x,hx,he⟩ := h
    have p (n : ℕ) : (ρ g ^ n) x = z ^ n • x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]
    have t := p N
    rw [periodic, one_apply_eq_self] at t
    exact smul_left_injective ℂ hx (t.symm.trans (one_smul ℂ x).symm)
  refine ⟨?_, inj, hd, roots, ?_⟩
  · intro a x
    change (x.1, ad (s (π a)) x.2) = _
    rw [compat _ a (hs _)]
  let c := Real.cos (2 * Real.pi / N)
  have bounds (g : Q) (hg : g ≠ 1) :
      (∃ z : ℂ, z ≠ 1 ∧ eig g z) ∧ ‖χ g‖ < D ∧
      ‖χ g‖ ^ 2 ≤ (D : ℝ)^2 - 2 * (1-c) := by
    let T := ρ g
    let U := LinearMap.range (T - 1)
    have hu : U ≠ ⊥ := by
      intro h
      have e : T = 1 := sub_eq_zero.mp (LinearMap.range_eq_bot.mp h)
      exact hg (inj (e.trans (map_one ρ).symm))
    letI : Nontrivial U := (Submodule.nontrivial_iff_ne_bot.mpr hu)
    have stable : ∀ x ∈ U, T x ∈ U := by
      rintro _ ⟨x,rfl⟩
      exact ⟨T x, by simp⟩
    obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (T.restrict stable)
    obtain ⟨x,hx,hne⟩ := hz.exists_hasEigenvector
    have ex : T x.val = z • x.val :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
    have nx : x.val ≠ 0 := fun h => hne (Subtype.ext h)
    have ez : eig g z := ⟨_,nx,ex⟩
    have nz : z ≠ 1 := by
      intro h
      rw [h, one_smul] at ex
      obtain ⟨y,hy⟩ := x.property
      change T y - y = x.val at hy
      have p (n : ℕ) : (T ^ n) y = y + n • x.val := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_nsmul, ex,
            succ_nsmul, sub_eq_iff_eq_add.mp hy]
          abel
      have t := p N
      rw [show T ^ N = 1 from periodic g, one_apply_eq_self] at t
      have h0 : N • x.val = 0 := add_left_cancel (t.symm.trans (add_zero y).symm)
      rw [← Nat.cast_smul_eq_nsmul ℂ] at h0
      exact (smul_ne_zero (by exact_mod_cast hn.ne' : (N : ℂ) ≠ 0) nx) h0
    refine ⟨⟨z,nz,ez⟩, ?_⟩
    have zp := roots g z ez
    have zn := Complex.norm_eq_one_of_pow_eq_one zp hn.ne'
    have polar : Complex.exp (z.arg * Complex.I) = z := by
      simpa [zn] using Complex.norm_mul_exp_arg_mul_I z
    have angle : 2 * Real.pi / N ≤ |z.arg| := by
      have ep : Complex.exp ((N : ℂ) * (z.arg * Complex.I)) = 1 := by
        rw [Complex.exp_nat_mul, polar, zp]
      obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp ep
      have eq : (N : ℝ) * z.arg = k * (2 * Real.pi) := by
        simpa using congrArg Complex.im hk
      have kn : k ≠ 0 := by
        intro h
        rw [h, Int.cast_zero, zero_mul] at eq
        have a := (mul_eq_zero.mp eq).resolve_left nn.ne'
        exact nz (by simpa [a] using polar.symm)
      have kl : (1 : ℝ) ≤ |(k : ℝ)| := by
        exact_mod_cast (show (1 : ℤ) ≤ |k| from by have hpos : 0 < |k| := abs_pos.mpr kn; omega)
      apply (div_le_iff₀ nn).2
      rw [mul_comm |z.arg| (N : ℝ), ← abs_of_pos nn, ← abs_mul, eq, abs_mul,
        abs_of_pos (show 0 < 2 * Real.pi by positivity)]
      exact le_mul_of_one_le_left (by positivity) kl
    have re : z.re ≤ c := by
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi z) angle
      rw [Real.cos_abs, Complex.cos_arg (x := z) (by intro e; simp [e] at zn), zn, div_one] at h
      exact h
    have cl : c < 1 := by
      have pos : 0 < 2 * Real.pi / N := by positivity
      simpa [c] using Real.strictAntiOn_cos
        (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
        ⟨pos.le, angle.trans (Complex.abs_arg_le_pi z)⟩ pos
    have pair : ‖1 + z‖ ^ 2 ≤ 2 + 2*c := by
      have a := Complex.sq_norm_sub_sq_re (1+z)
      have b := Complex.sq_norm_sub_sq_re z
      rw [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at a
      rw [zn] at b
      nlinarith
    have split := IsAlgClosed.splits T.charpoly
    have mem (w : ℂ) : w ∈ T.charpoly.roots ↔ eig g w := by
      rw [Polynomial.mem_roots T.charpoly_monic.ne_zero,
        ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      constructor
      · intro h
        obtain ⟨v,hv,h0⟩ := h.exists_hasEigenvector
        exact ⟨v,h0,Module.End.mem_eigenspace_iff.mp hv⟩
      · rintro ⟨v,h0,hv⟩
        exact Module.End.hasEigenvalue_of_hasEigenvector
          (x := v) ⟨Module.End.mem_eigenspace_iff.mpr hv,h0⟩
    have one : eig g 1 := by
      refine ⟨(1,0), fun h => one_ne_zero (α := ℂ) (congrArg Prod.fst h), ?_⟩
      change ((1 : ℂ), ad (s g) 0) = (1 : ℂ) • ((1 : ℂ),(0 : E))
      simp
    obtain ⟨l,hl⟩ := Multiset.exists_cons_of_mem ((mem 1).2 one)
    have mz := (mem z).2 ez
    rw [hl, Multiset.mem_cons] at mz
    obtain ⟨u,hu'⟩ := Multiset.exists_cons_of_mem (mz.resolve_left nz)
    rw [hu'] at hl
    have normsum (v : Multiset ℂ) (h : ∀ w ∈ v, ‖w‖ = 1) :
        ‖v.sum‖ ≤ (v.card : ℝ) := by
      induction v using Multiset.induction_on with
      | empty => simp
      | cons a v ih =>
        rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        have t := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
        have e := h a (by simp)
        linarith [norm_add_le a v.sum]
    have tail := normsum u (by
      intro w hw
      refine Complex.norm_eq_one_of_pow_eq_one (roots g w ((mem w).1 ?_)) hn.ne'
      rw [hl]
      simp [hw])
    have size : (D : ℝ) = u.card + (2 : ℝ) := by
      have h := split.natDegree_eq_card_roots
      rw [LinearMap.charpoly_natDegree, hl, Multiset.card_cons, Multiset.card_cons] at h
      change (Module.finrank ℂ V : ℝ) = _
      rw [h]
      push_cast
      ring
    have tr : χ g = 1 + z + u.sum := by
      change LinearMap.trace ℂ V T = _
      rw [Module.End.trace_eq_sum_roots_charpoly_of_splits split, hl,
        Multiset.sum_cons, Multiset.sum_cons, add_assoc]
    have lt : ‖1+z‖ < 2 := by nlinarith
    have est : ‖χ g‖ ≤ ‖1+z‖ + (u.card : ℝ) := by
      rw [tr]
      exact (norm_add_le _ _).trans (add_le_add le_rfl tail)
    constructor
    · linarith
    · rw [size]
      nlinarith [pow_le_pow_left₀ (norm_nonneg (χ g)) est 2,
        mul_le_mul_of_nonneg_right lt.le (Nat.cast_nonneg (α := ℝ) u.card)]
  have fixed (g : Q) : eig g 1 := by
    refine ⟨(1,0), fun h => one_ne_zero (α := ℂ) (congrArg Prod.fst h), ?_⟩
    change ((1 : ℂ), ad (s g) 0) = (1 : ℂ) • ((1 : ℂ),(0 : E))
    simp
  constructor
  · intro g hg
    obtain ⟨⟨z,nz,hz⟩,lt,_⟩ := bounds g hg
    refine ⟨?_,⟨z,1,nz,hz,fixed g⟩,lt⟩
    intro w
    by_contra! h
    obtain ⟨x,hx,ex⟩ := fixed g
    have e : w = 1 := smul_left_injective ℂ hx ((h x).symm.trans ex)
    apply hg
    apply inj
    rw [map_one]
    exact LinearMap.ext (fun y => by simpa [e] using h y)
  let A : Set ℝ := insert 0 {t : ℝ | ∃ g : Q, g ≠ 1 ∧ t = ‖χ g‖ / D}
  have fin : A.Finite := by
    apply ((Set.finite_range (fun g => ‖χ g‖ / (D : ℝ))).insert 0).subset
    rintro t (h | ⟨g,_,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g,rfl⟩
  obtain ⟨r,gr⟩ := fin.isCompact.exists_isGreatest (show A.Nonempty from ⟨0,Or.inl rfl⟩)
  have nr : 0 ≤ r := gr.2 (Or.inl rfl)
  have lr : r < 1 := by
    rcases gr.1 with h | ⟨g,hg,h⟩
    · rw [show r = 0 from h]; exact zero_lt_one
    · rw [h, div_lt_iff₀ dn, one_mul]
      exact (bounds g hg).2.1
  refine ⟨r,gr,nr,lr,?_,?_,?_⟩
  · intro h
    rcases gr.1 with e | ⟨g,hg,_⟩
    · exact e
    · exact (hg ((pow_one g).symm.trans (by exact (congrArg (fun n : ℕ => g ^ n) h.symm).trans (pow_card_eq_one)))).elim
  · intro h
    have aux (g : Q) (hg : g ≠ 1) :
        (‖χ g‖ / (D : ℝ))^2 ≤ 1 - 2*(1-c)/(D : ℝ)^2 := by
      rw [div_pow, le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity), one_mul, ← le_sub_iff_add_le]
      exact (bounds g hg).2.2
    rcases gr.1 with e | ⟨g,hg,e⟩
    · letI : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp h
      obtain ⟨g,hg⟩ := exists_ne (1 : Q)
      rw [show r = 0 from e,zero_pow (by decide : 2 ≠ 0)]
      exact (sq_nonneg _).trans (aux g hg)
    · rw [e]
      exact aux g hg
  · obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one (show 0 < (1/2 : ℝ)/N by positivity) lr
    have lt : (N : ℝ)*r^(n+1) < 1/2 := by
      rw [mul_comm, ← lt_div_iff₀ nn, pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg nr n) lr.le).trans_lt h
    refine ⟨n+1,by omega,lt,sub_pos.mpr lt,?_⟩
    intro unit step i j
    have eq (k : ℕ) : Act (fun g => χ g ^ k) = (Act χ)^k := by
      induction k with
      | zero =>
        simp only [pow_zero]
        exact unit
      | succ k ih => rw [step,ih,pow_succ']
    unfold B
    rw [eq]
