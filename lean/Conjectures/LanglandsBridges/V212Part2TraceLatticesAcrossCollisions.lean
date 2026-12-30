import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

theorem Conjectures.LanglandsBridges.V212Part2TraceLatticesAcrossCollisions : (by
  classical
  exact
    (∀ (R M : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      [AddCommGroup M] [Module R M] [Module.Finite R M]
      (a : R) (r : ℕ) (b : Fin r → M),
      let f := fun x : Fin r → R => ∑ i, x i • b i
      a ∈ IsLocalRing.maximalIdeal R →
      Function.Injective (fun y : M => a • y) →
      (∀ y : M, ∃ x z, y = f x + a • z) →
      (∀ (x : Fin r → R) (z : M), f x = a • z → ∀ i, ∃ c, x i = a*c) →
      Function.Bijective f ∧
      ∃ e : (Fin r → R) ≃ₗ[R] M,
        (∀ x, e x = f x) ∧
        ∃ t : (M →ₗ[R] R) ≃ₗ[R] (Fin r → R), ∀ l i, t l i = l (b i)) ∧
    (∀ (F K P : Type) [Field F] [Field K] [Algebra F K]
      (R : Subring F) (B : Subring K) (d : F) (tr : K →ₗ[F] F)
      (v : P → K → ℤ) (e b : P → ℤ),
      let I := {x : K | ∀ y ∈ B, ∃ a ∈ R, tr (x*y) = d*a}
      d ≠ 0 → (∀ x ∈ B, tr x ∈ R) →
      (∀ p, 0 < e p ∧ 0 ≤ b p ∧ (b p = 0 → e p = 1)) →
      (∀ x : K, x ≠ 0 → (x ∈ B ↔ ∀ p, 0 ≤ v p x)) →
      (∀ x : K, x ≠ 0 →
        (x ∈ I ↔ ∀ p, e p * b p ≤ v p x + e p - 1)) →
      (∀ x ∈ B, d • x ∈ I) ∧ I ⊆ B ∧
      (∃ J : Ideal B, ∀ x : B, (x ∈ J ↔ (x : K) ∈ I)) ∧
      (∀ x : K, x ≠ 0 →
        (x ∈ I ↔ ∀ p, e p * (b p - 1) + 1 ≤ v p x)) ∧
      (∀ p, ∀ (r u : ℤ), 0 < r →
        (e p * (b p - 1) + 1 ≤ u ↔
          (r*e p) * (b p - 1) + 1 ≤ r*u)) ∧
      (∀ p, 0 < b p → ∀ x ∈ I, x ≠ 0 → 0 < v p x)) ∧
    (∀ (R M N : Type) [CommRing R]
      [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (d : R) (a : M →ₗ[R] N) (b : N →ₗ[R] M),
      Function.Injective (fun x : M => d • x) →
      Function.Injective (fun y : N => d • y) →
      (∀ x, b (a x) = d • x) → (∀ y, a (b y) = d • y) →
      Function.Injective a ∧ Function.Injective b) ∧
    ∀ (k A I : Type) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
      [FiniteDimensional k A] [Nonempty I]
      (D : I → Type) [∀ i, CommRing (D i)] [∀ i, IsDomain (D i)]
      [∀ i, Algebra k (D i)]
      (res : ∀ i, A →ₐ[k] D i) (edge : I → I → Prop),
      Function.Injective (fun x : A => fun i => res i x) →
      (∀ u : I → k, (∀ i j, edge i j → u i = u j) → ∀ i j, u i = u j) →
      (∀ i j, edge i j → ∀ (x : A) (a b : k),
        res i x = algebraMap k (D i) a → res j x = algebraMap k (D j) b →
        a = b) →
      Function.Bijective (algebraMap k A)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R M _ _ _ _ _ _ a r b f ha hreg hgen hrel
    let g : (Fin r → R) →ₗ[R] M := (LinearEquiv.piRing R M (Fin r) R).symm b
    have hg (x : Fin r → R) : g x = f x := by
      change g x = ∑ i, x i • b i
      simp only [g, LinearEquiv.piRing_symm_apply]
    let L : Ideal R := Ideal.span {a}
    have haL : a ∈ L := Ideal.subset_span (by simp)
    have hL : L ≤ Ring.jacobson R := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
    have hker : LinearMap.ker g ≤ L • LinearMap.ker g := by
      intro x hx
      have hx0 : g x = 0 := hx
      have hfx : f x = a • (0 : M) := by rw [← hg x, hx0, smul_zero]
      choose c hc using hrel x 0 hfx
      have hxc : x = a • c := by
        funext i
        exact hc i
      have hc0 : g c = 0 := by
        apply hreg
        change a • g c = a • (0 : M)
        rw [smul_zero, ← g.map_smul, ← hxc, hx0]
      rw [hxc]
      exact Submodule.smul_mem_smul haL (show c ∈ LinearMap.ker g from hc0)
    have hinj : Function.Injective g :=
      LinearMap.ker_eq_bot.mp
        (Submodule.eq_bot_of_le_smul_of_le_jacobson L _ (IsNoetherian.noetherian _) hker hL)
    have htop : (⊤ : Submodule R M) ≤ LinearMap.range g ⊔ L • (⊤ : Submodule R M) := by
      intro y _
      obtain ⟨x, z, hz⟩ := hgen y
      refine Submodule.mem_sup.mpr ⟨g x, ⟨x, rfl⟩, a • z, ?_, ?_⟩
      · exact Submodule.smul_mem_smul haL (Submodule.mem_top : z ∈ (⊤ : Submodule R M))
      · rw [hg x]
        exact hz.symm
    have hsurj : Function.Surjective g := LinearMap.range_eq_top.mp
      (top_unique (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hL htop))
    have hbij : Function.Bijective g := ⟨hinj, hsurj⟩
    let E : (Fin r → R) ≃ₗ[R] M := LinearEquiv.ofBijective g hbij
    have hfun : (g : (Fin r → R) → M) = f := funext hg
    have hf : Function.Bijective f := hfun ▸ hbij
    refine ⟨hf, E, hg, E.dualMap.trans (LinearEquiv.piRing R R (Fin r) R), ?_⟩
    intro l i
    rw [LinearEquiv.trans_apply, LinearEquiv.piRing_apply, LinearEquiv.dualMap_apply]
    change l (g (Pi.single i 1)) = l (b i)
    have hi : g (Pi.single i 1) = b i := by
      change (LinearEquiv.piRing R M (Fin r) R) g i = b i
      exact congrFun ((LinearEquiv.piRing R M (Fin r) R).apply_symm_apply b) i
    rw [hi]
  · intro F K P _ _ _ R B d tr v e b I _ htr he hb hv
    have hval (x : K) (hx : x ≠ 0) :
        x ∈ I ↔ ∀ p, e p * (b p - 1) + 1 ≤ v p x := by
      rw [hv x hx]
      constructor
      · intro h p
        have hp := h p
        rw [mul_sub, mul_one]
        omega
      · intro h p
        have hp := h p
        rw [mul_sub, mul_one] at hp
        omega
    have hpos (p : P) (hp : 0 < b p) : 0 < e p * (b p - 1) + 1 := by
      have h := mul_nonneg (he p).1.le (show 0 ≤ b p - 1 by omega)
      omega
    have hzero : (0 : K) ∈ I := by
      intro y hy
      exact ⟨0, R.zero_mem, by simp⟩
    have hadd {x y : K} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I := by
      intro z hz
      obtain ⟨c, hc, hc'⟩ := hx z hz
      obtain ⟨c', hc₁, hc₂⟩ := hy z hz
      let s : R := (⟨c, hc⟩ : R) + ⟨c', hc₁⟩
      refine ⟨(s : F), s.property, ?_⟩
      change tr ((x + y) * z) = d * (c + c')
      rw [add_mul, map_add, hc', hc₂, mul_add]
    have hmul {s x : K} (hs : s ∈ B) (hx : x ∈ I) : s * x ∈ I := by
      intro z hz
      obtain ⟨c, hc, hc'⟩ := hx (s * z) (B.mul_mem hs hz)
      refine ⟨c, hc, ?_⟩
      rw [show (s * x) * z = x * (s * z) by ac_rfl, hc']
    let S : AddSubmonoid B :=
      ⟨⟨{x : B | (x : K) ∈ I}, fun hx hy => hadd hx hy⟩, hzero⟩
    let J : Ideal B :=
      { toAddSubmonoid := S
        smul_mem' := fun s _ hx => hmul s.property hx }
    refine ⟨?_, ?_, ⟨J, fun _ => Iff.rfl⟩, hval, ?_, ?_⟩
    · intro x hx y hy
      refine ⟨tr (x * y), htr _ (B.mul_mem hx hy), ?_⟩
      rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
    · intro x hx
      by_cases h : x = 0
      · exact h.symm ▸ B.zero_mem
      apply (hb x h).2
      intro p
      have hvp := (hval x h).1 hx p
      by_cases hz : b p = 0
      · rw [hz, (he p).2.2 hz] at hvp
        omega
      · exact (hpos p (lt_of_le_of_ne (he p).2.1 (Ne.symm hz))).le.trans hvp
    · intro p r u hr
      rw [mul_assoc]
      constructor
      · intro h
        have hm := mul_lt_mul_of_pos_left (show e p * (b p - 1) < u by omega) hr
        omega
      · intro h
        by_contra hn
        have hm := mul_le_mul_of_nonneg_left (show u ≤ e p * (b p - 1) by omega) hr.le
        omega
    · intro p hp x hx hn
      exact lt_of_lt_of_le (hpos p hp) ((hval x hn).1 hx p)
  · intro R M N _ _ _ _ _ d a b hM hN hab hba
    constructor
    · intro x y h
      apply hM
      exact (hab x).symm.trans ((congrArg b h).trans (hab y))
    · intro x y h
      apply hN
      exact (hba x).symm.trans ((congrArg a h).trans (hba y))
  · intro k A I _ _ _ _ _ _ D _ _ _ res edge hinj hconn hmatch
    let i₀ : I := Classical.choice ‹Nonempty I›
    refine ⟨?_, ?_⟩
    · intro a b h
      apply (algebraMap k (D i₀)).injective
      simpa only [AlgHom.commutes] using congrArg (res i₀) h
    · intro x
      have hscalar (i : I) : ∃ c : k, res i x = algebraMap k (D i) c := by
        let f := res i
        letI : Module.Finite k f.range :=
          Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
        obtain ⟨c, hc⟩ :=
          (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := f.range)).2
            (f.rangeRestrict x)
        exact ⟨c, (congrArg (fun z : f.range => (z : D i)) hc).symm⟩
      choose u hu using hscalar
      have hsame : ∀ i j, u i = u j :=
        hconn u (fun i j hij => hmatch i j hij x (u i) (u j) (hu i) (hu j))
      refine ⟨u i₀, hinj ?_⟩
      funext i
      change res i (algebraMap k A (u i₀)) = res i x
      rw [(res i).commutes, hsame i₀ i, hu i]
