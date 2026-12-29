import Mathlib

private theorem fjSmooth {H M N : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (J : Subgroup H) (T : TensorProduct ℂ M N →ₗ[ℂ] (H → ℂ))
    (left : ∀ f u h, h ∈ J → ∀ z, T (TensorProduct.tmul ℂ f u) (h*z) =
      T (TensorProduct.tmul ℂ f u) z)
    (right : ∀ f u, ∃ K : Subgroup H, IsOpen (K : Set H) ∧ IsCompact (K : Set H) ∧
      ∀ h ∈ K, ∀ z, T (TensorProduct.tmul ℂ f u) (z*h) = T (TensorProduct.tmul ℂ f u) z)
    (w : TensorProduct ℂ M N) :
    (∀ h ∈ J, ∀ z, T w (h*z) = T w z) ∧ IsLocallyConstant (T w) ∧
      ∃ K : Subgroup H, IsOpen (K : Set H) ∧ IsCompact (K : Set H) ∧
        ∀ h ∈ K, ∀ z, T w (z*h) = T w z := by
  have aux : (∀ h ∈ J, ∀ z, T w (h*z) = T w z) ∧
      ∃ K : Subgroup H, IsOpen (K : Set H) ∧ IsCompact (K : Set H) ∧
        ∀ h ∈ K, ∀ z, T w (z*h) = T w z := by
    induction w using TensorProduct.induction_on with
    | zero =>
      obtain ⟨K, ho, hc, _⟩ := right 0 0
      exact ⟨by simp, K, ho, hc, by simp⟩
    | tmul f u => exact ⟨left f u, right f u⟩
    | add a b ha hb =>
      obtain ⟨la, K, ko, kc, ka⟩ := ha
      obtain ⟨lb, U, uo, _, ub⟩ := hb
      rw [map_add]
      refine ⟨?_, K ⊓ U, ko.inter uo, kc.inter_right (U.isClosed_of_isOpen uo), ?_⟩
      · intro h hh z
        exact congrArg₂ (· + ·) (la h hh z) (lb h hh z)
      · intro h hh z
        exact congrArg₂ (· + ·) (ka h hh.1 z) (ub h hh.2 z)
  refine ⟨aux.1, ?_, aux.2⟩
  obtain ⟨K, ho, _, hk⟩ := aux.2
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro z
  have op := ho.preimage (continuous_const.mul continuous_id : Continuous (fun y : H => z⁻¹*y))
  have hz : z ∈ (fun y : H => z⁻¹*y) ⁻¹' (K : Set H) := by simp
  exact Filter.Eventually.mono (op.mem_nhds hz) fun y hy => by
    simpa using hk (z⁻¹*y) hy z

theorem Conjectures.LanglandsBridges.FourierJacobiAutomorphicCoinvariants : (by
  classical
  exact
    ∀ (G H V W A Q S : Type) [Group G]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
      [AddCommGroup W] [AddCommGroup A] [MeasurableSpace Q]
      [AddCommGroup S] [Module ℂ S]
      (j : H →* G) (i : V →* G) (C : H → MulAut V)
      (J : Subgroup H) (D : Subgroup V)
      (sec : Q → V) (μ : MeasureTheory.Measure Q) [MeasureTheory.IsProbabilityMeasure μ]
      (χ : V →* ℂˣ) (ψ : A → ℂ) (B : W →+ (W →+ A))
      (x y : V → W) (t : V → A) (L : AddSubgroup W)
      (val : S →ₗ[ℂ] (W → ℂ)) (ρ : V → Module.End ℂ S)
      (ω : H →* Module.End ℂ S)
      (F : Submodule ℂ (G → ℂ)) (R : G →* Module.End ℂ ↥F),
      let lat := fun u : S => ∑ᶠ a : ↥L, val u a.val
      let invD := fun f : V → ℂ => ∀ d ∈ D, ∀ v, f (d*v) = f v
      let av := fun f : V → ℂ => MeasureTheory.integral μ (f ∘ sec)
      let kernel := fun (f : ↥F) (u : S) (h : H) (v : V) =>
        f.val (i v * j h) * ((χ v : ℂ)⁻¹) * lat (ρ v (ω h u))
      let tm := fun (f : ↥F) (u : S) => TensorProduct.tmul ℂ f u
      (∀ h v, j h * i v = i (C h v) * j h) →
      (∀ h v, χ (C h v) = χ v) → (∀ d ∈ D, χ d = 1) →
      IsLocallyConstant (fun v => (χ v : ℂ)) →
      (∀ a, ∃ q : Q, ∃ d ∈ D, a = d * sec q) →
      (∀ f : V → ℂ, (IsLocallyConstant f → invD f →
        MeasureTheory.Integrable (f ∘ sec) μ ∧
        (∀ z, av (fun v => f (v*z)) = av f) ∧
        ∀ h ∈ J, av (fun v => f (C h v)) = av f)) →
      ψ 0 = 1 → (∀ a b, ψ (a+b) = ψ a * ψ b) →
      (∀ v w, x (v*w) = x v + x w ∧ y (v*w) = y v + y w ∧
        t (v*w) = t v + t w - B (y v) (x w)) →
      (∀ d ∈ D, x d ∈ L ∧ ∀ a ∈ L, ψ (t d + B (y d) a) = 1) →
      Function.Injective val → (∀ u, {a : ↥L | val u a.val ≠ 0}.Finite) →
      (∀ v u a, val (ρ v u) a =
        ψ (t v + B (y v) (a+x v)) * val u (a+x v)) →
      (∀ u, IsLocallyConstant (fun v => ρ v u)) →
      (∀ h v u, ω h (ρ v u) = ρ (C h v) (ω h u)) →
      (∀ h ∈ J, ∀ u, lat (ω h u) = lat u) →
      (∀ u, ∃ K : Subgroup H, IsOpen (K : Set H) ∧ IsCompact (K : Set H) ∧
        ∀ h ∈ K, ω h u = u) →
      (∀ g f z, (R g f).val z = f.val (z*g)) →
      (∀ (f : ↥F) g, IsLocallyConstant (fun v => f.val (i v*g))) →
      (∀ (f : ↥F) g, (∀ h ∈ J, f.val (j h*g) = f.val g) ∧
        (∀ d ∈ D, f.val (i d*g) = f.val g)) →
      (∀ f, ∃ K : Subgroup H, IsOpen (K : Set H) ∧ IsCompact (K : Set H) ∧
        ∀ h ∈ K, R (j h) f = f) →
      (∀ f u h, invD (kernel f u h) ∧
        MeasureTheory.Integrable (kernel f u h ∘ sec) μ) ∧
      ∃ T : TensorProduct ℂ ↥F S →ₗ[ℂ] (H → ℂ),
        (∀ f u h, T (tm f u) h = av (kernel f u h)) ∧
        (∀ f u h z, T (tm (R (j z) f) (ω z u)) h = T (tm f u) (h*z)) ∧
        (∀ v f u, T (tm (R (i v) f) (ρ v u)) = (χ v : ℂ) • T (tm f u)) ∧
        ∀ w, (∀ h ∈ J, ∀ z, T w (h*z) = T w z) ∧ IsLocallyConstant (T w) ∧
          ∃ K : Subgroup H, IsOpen (K : Set H) ∧ IsCompact (K : Set H) ∧
            ∀ h ∈ K, ∀ z, T w (z*h) = T w z) := by
  classical
  intro G H V W A Q S _ _ _ _ _ _ _ _ _ _ _ _ j i C J D sec μ _ χ ψ B x y t L val ρ ω F R
  intro lat invD av kernel tm conjH charH charD charLC _ avg _ psiAdd coords rat inj fin
    act rhoLC cov theta smoothS shift flc autom smoothF
  have prod (v w : V) (u : S) : ρ (v*w) u = ρ v (ρ w u) := by
    apply inj
    funext a
    obtain ⟨hx, hy, ht⟩ := coords v w
    rw [act, act, act, hx, hy, ht, ← mul_assoc, ← psiAdd, add_assoc a (x v) (x w)]
    apply congrArg (fun b => ψ b * val u (a + (x v + x w)))
    simp only [map_add, AddMonoidHom.add_apply]
    abel
  have period (d : V) (hd : d ∈ D) (u : S) : lat (ρ d u) = lat u := by
    obtain ⟨hx, hp⟩ := rat d hd
    let e := Equiv.addRight (⟨x d, hx⟩ : ↥L)
    refine Eq.trans ?_ (finsum_comp_equiv e (f := fun a : ↥L => val u a.val))
    apply finsum_congr
    intro a
    rw [act, hp _ (L.add_mem a.property hx), one_mul]
    rfl
  have invK (f : ↥F) (u : S) (h : H) : invD (kernel f u h) := by
    intro d hd v
    dsimp only [kernel]
    rw [map_mul i, mul_assoc (i d), (autom f _).2 d hd, map_mul χ, charD d hd, one_mul,
      prod, period d hd]
  have lc (f : ↥F) (u : S) (h : H) : IsLocallyConstant (kernel f u h) :=
    ((flc f (j h)).mul charLC.inv).mul ((rhoLC (ω h u)).comp lat)
  have good (f : ↥F) (u : S) (h : H) := avg _ (lc f u h) (invK f u h)
  refine ⟨fun f u h => ⟨invK f u h, (good f u h).1⟩, ?_⟩
  have ladd (u w : S) : lat (u+w) = lat u + lat w := by
    simp only [lat, map_add, Pi.add_apply]
    exact finsum_add_distrib (f := fun a : ↥L => val u a.val)
      (g := fun a : ↥L => val w a.val) (fin u) (fin w)
  have lmul (c : ℂ) (u : S) : lat (c • u) = c * lat u := by
    simp only [lat, map_smul, Pi.smul_apply, smul_eq_mul, mul_finsum]
  have plus (p : V → ℂ) (f g : ↥F) (u w : S) (h : H)
      (eq : ∀ v, p v = kernel f u h v + kernel g w h v) :
      av p = av (kernel f u h) + av (kernel g w h) := by
    rw [show p = kernel f u h + kernel g w h from funext eq]
    exact MeasureTheory.integral_add (good f u h).1 (good g w h).1
  have scale (p q : V → ℂ) (c : ℂ) (eq : ∀ v, p v = c * q v) :
      av p = c * av q := by
    rw [show p = fun v => c * q v from funext eq]
    exact MeasureTheory.integral_const_mul c (q ∘ sec)
  let b := fun (f : ↥F) (u : S) (h : H) => av (kernel f u h)
  have bf (f g : ↥F) (u : S) : b (f+g) u = b f u + b g u := by
    funext h
    refine plus (kernel (f+g) u h) f g u u h ?_
    intro v
    change (f.val (i v * j h) + g.val (i v * j h)) * (χ v : ℂ)⁻¹ * lat (ρ v (ω h u)) = _
    simp only [kernel, add_mul]
  have cf (c : ℂ) (f : ↥F) (u : S) : b (c • f) u = c • b f u := by
    funext h
    refine scale (kernel (c • f) u h) (kernel f u h) c ?_
    intro v
    change (c * f.val (i v * j h)) * (χ v : ℂ)⁻¹ * lat (ρ v (ω h u)) = _
    simp only [kernel, mul_assoc]
  have bu (f : ↥F) (u w : S) : b f (u+w) = b f u + b f w := by
    funext h
    refine plus (kernel f (u+w) h) f f u w h ?_
    intro v
    simp only [kernel, map_add, ladd, mul_add]
  have cu (c : ℂ) (f : ↥F) (u : S) : b f (c • u) = c • b f u := by
    funext h
    refine scale (kernel f (c • u) h) (kernel f u h) c ?_
    intro v
    simp only [kernel, map_smul, lmul]
    ring
  let T := TensorProduct.lift (LinearMap.mk₂ ℂ b bf cf bu cu)
  have pure (f : ↥F) (u : S) (h : H) : T (tm f u) h = av (kernel f u h) := by
    unfold T tm
    rw [TensorProduct.lift.tmul] <;> rfl
  have equiv (f : ↥F) (u : S) (h z : H) :
      T (tm (R (j z) f) (ω z u)) h = T (tm f u) (h*z) := by
    rw [pure, pure]
    apply congrArg av
    funext v
    dsimp only [kernel]
    rw [shift, mul_assoc (i v), map_mul j, map_mul ω] <;> rfl
  refine ⟨T, pure, equiv, ?_, fjSmooth J T ?_ ?_⟩
  · intro v f u
    funext h
    rw [Pi.smul_apply, smul_eq_mul, pure, pure, ← (good f u h).2.1 (C h v)]
    apply scale
    intro a
    dsimp only [kernel]
    rw [shift, mul_assoc (i a), conjH, ← mul_assoc (i a), map_mul i, cov,
      prod, map_mul χ, charH, Units.val_mul, mul_inv_rev]
    have nz : (χ v : ℂ) ≠ 0 := (χ v).ne_zero
    have cancel (p q r : ℂ) :
        p * q * r = (χ v : ℂ) * (p * ((χ v : ℂ)⁻¹ * q) * r) := by
      calc
        _ = ((χ v : ℂ) * (χ v : ℂ)⁻¹) * (p * q * r) := by rw [mul_inv_cancel₀ nz, one_mul]
        _ = _ := by ring
    exact cancel _ _ _
  · intro f u h hh z
    change T (tm f u) (h*z) = T (tm f u) z
    rw [pure, pure, ← (good f u (h*z)).2.2 h hh]
    apply congrArg av
    funext v
    dsimp only [kernel]
    rw [map_mul j, ← mul_assoc (i (C h v)), ← conjH h v, mul_assoc (j h), (autom f _).1 h hh,
      charH, map_mul ω]
    change f.val (i v * j z) * (χ v : ℂ)⁻¹ * lat (ρ (C h v) (ω h (ω z u))) = _
    rw [← cov, theta h hh]
  · intro f u
    obtain ⟨K, ko, kc, kf⟩ := smoothF f
    obtain ⟨U, uo, _, uu⟩ := smoothS u
    refine ⟨K ⊓ U, ko.inter uo, kc.inter_right (U.isClosed_of_isOpen uo), ?_⟩
    intro h hh z
    change T (tm f u) (z*h) = T (tm f u) z
    rw [← equiv, kf h hh.1, uu h hh.2]
