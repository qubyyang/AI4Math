import Mathlib
import Conjectures.GeneralizedRamanujan.StandardQuotientMatching

theorem Conjectures.GeneralizedRamanujan.StandardDegreeRestoration : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F]
    (n m r : ℕ) (v : ResearchSupport.Defs.Ramanujan.Place F)
    (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r)
    (C : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v)
    (S R : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r)
    (L : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p S) (K : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p R) (N : ResearchSupport.Defs.Ramanujan.C3.NestedLevi L K)
    (V W X : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (π : G.group.localPoints v →* Module.End ℂ V) (σ : S.analytic.L →* Module.End ℂ W)
    (τ : R.analytic.L →* Module.End ℂ X)
    (T : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord p.weil K.frame.G K.frame.J → ResearchSupport.Defs.Ramanujan.C3.BernsteinOperator R.analytic.L)
    (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame K.frame) (o : ResearchSupport.Defs.Ramanujan.C3.NormalizedOrders F) (e : ResearchSupport.Defs.Ramanujan.C3.RealExponent S)
    (Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)),
    ResearchSupport.Defs.Ramanujan.C3.StandardDatum N π σ τ T P o e Q →
    ∃ g : B.G, g.val ∈ B.J ∧ ResearchSupport.Defs.Ramanujan.Integration.conjMap g.val P.N = Q.N ∧
      ∀ (η : G.group.adelic →* ℂˣ) (d : ResearchSupport.Defs.Ramanujan.C3.DualDegreeData k D η),
      (∀ a ∈ B.J, Commute d.element a) →
      let z := d.element ^ (ResearchSupport.Defs.Ramanujan.C3.placeDegree k v : ℤ)
      (∀ w, g.val * ((z * ResearchSupport.Defs.Ramanujan.C3.exponentElement e D p) ^ (p.frame.degree w).toAdd * (P.r w).val) *
        g.val⁻¹ = d.weilValue p w * (Q.r w).val) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B)
        (t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ),
        (ResearchSupport.Defs.Ramanujan.C3.TwistedMatch s p t z (fun w => (Q.r w).val) Q.N ↔
        ResearchSupport.Defs.Ramanujan.C3.TwistedMatch s p t (z * ResearchSupport.Defs.Ramanujan.C3.exponentElement e D p) (fun w => (P.r w).val) P.N)) := by
  intro k F _ _ _ _ _ n m r v G B D C p S R L K N V W X _ _ _ _ _ _ π σ τ T P o e Q h
  obtain ⟨g,hg,hw,hn⟩ := ResearchSupport.Defs.Ramanujan.C3.standardDatum_formula N π σ τ T P h
  refine ⟨g,hg,hn,?_⟩
  intro η d hc z
  have he : ResearchSupport.Defs.Ramanujan.C3.exponentElement e D p ∈ B.J := D.target.inside ⟨_,rfl⟩
  have hz : Commute z (ResearchSupport.Defs.Ramanujan.C3.exponentElement e D p) := (hc _ he).zpow_left (ResearchSupport.Defs.Ramanujan.C3.placeDegree k v : ℤ)
  let A := fun w : p.weil => (z * ResearchSupport.Defs.Ramanujan.C3.exponentElement e D p) ^ (p.frame.degree w).toAdd * (P.r w).val
  let U := fun w : p.weil => z ^ (p.frame.degree w).toAdd * (Q.r w).val
  have hr (w : p.weil) : g.val * A w * g.val⁻¹ = U w := by
    have cg : Commute g.val (z ^ (p.frame.degree w).toAdd) :=
      ((hc _ hg).symm.zpow_right (ResearchSupport.Defs.Ramanujan.C3.placeDegree k v : ℤ)).zpow_right _
    unfold A U
    rw [hz.mul_zpow, mul_assoc (z ^ _), ← mul_assoc g.val, cg.eq, ← hw w]
    simp only [mul_assoc]
  constructor
  · intro w
    refine (hr w).trans ?_
    unfold U z
    rw [← zpow_mul]
    first | rfl | rw [Int.mul_comm]; rfl
  intro ℓ _ ι s t
  have hm : ResearchSupport.Defs.Ramanujan.C3.MatrixMatch s p t U Q.N ↔ ResearchSupport.Defs.Ramanujan.C3.MatrixMatch s p t A P.N := by
    refine ⟨ResearchSupport.Defs.Ramanujan.C3.matrix_match_rebase s p t g hg hr hn,?_⟩
    apply ResearchSupport.Defs.Ramanujan.C3.matrix_match_rebase s p t g⁻¹ (B.J.inv_mem hg)
    · intro w
      change g.val⁻¹ * U w * (g.val⁻¹)⁻¹ = A w
      rw [← hr w]
      group
    · rw [← hn]
      exact ResearchSupport.Defs.Ramanujan.C3.conjugate_cancel _ _
  have hf : (p.frame.degree p.geometricFrob).toAdd = 1 := p.frame.degree_frob
  have ha (a : p.frame.degree.ker) : (p.frame.degree a.val).toAdd = 0 :=
    congrArg Multiplicative.toAdd a.property
  unfold ResearchSupport.Defs.Ramanujan.C3.TwistedMatch
  simpa only [ResearchSupport.Defs.Ramanujan.C3.MatrixMatch,U,A,hf,ha,zpow_one,zpow_zero,one_mul] using hm
