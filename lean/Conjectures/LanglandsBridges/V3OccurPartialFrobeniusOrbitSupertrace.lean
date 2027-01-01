import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Trace

theorem Conjectures.LanglandsBridges.V3OccurPartialFrobeniusOrbitSupertrace : (by
  classical
  exact
    ∀ (k A B X Y I J : Type) [Field k] [CharZero k] [Group A] [Group B]
      [MulAction (A × B) X] [MulAction (A × B) Y]
      (σ : MulAut A) (τ : MulAut B) (F : X ≃ X)
      (l : X × Y → I) (r : Y × X → J) (s : I → X × Y) (t : J → Y × X),
    let left := fun (g : A × B) (p : X × Y) => (g • p.1, (σ g.1, g.2) • p.2)
    let right := fun (g : A × B) (p : Y × X) => (g • p.1, (g.1, τ g.2) • p.2)
    let rot := fun p : X × Y => (p.2, F p.1)
    let L := fun p : X × Y => {g : A × B | left g p = p}
    let R := fun p : Y × X => {g : A × B | right g p = p}
    (∀ g : A × B, ∀ x, F (g • x) = (σ g.1, τ g.2) • F x) →
    Function.RightInverse s l → Function.RightInverse t r →
    (∀ p q, l p = l q ↔ ∃ g, left g p = q) →
    (∀ p q, r p = r q ↔ ∃ g, right g p = q) →
    (∀ p, (L p).Finite) →
    ∃ (e : I ≃ J) (T : (I →₀ k) ≃ₗ[k] (J →₀ k)),
      (∀ p, e (l p) = r (rot p)) ∧ (∀ h i, T h (e i) = h i) ∧
      (∀ p, (R p).Finite) ∧
      (∀ p q, e (l p) = r q → ∃ u : ↥(L p) ≃ ↥(R q),
        ∃ a : A × B, right a (rot p) = q ∧
          ∀ g, (u g).val = a * (σ g.val.1, g.val.2) * a⁻¹) ∧
      ∀ (m n : Bool → ℕ)
        (U : ∀ i, A →* Matrix (Fin (m i)) (Fin (m i)) k)
        (V : ∀ i, B →* Matrix (Fin (n i)) (Fin (n i)) k)
        (P : ∀ i, (Matrix (Fin (m i)) (Fin (m i)) k)ˣ)
        (Q : ∀ i, (Matrix (Fin (n i)) (Fin (n i)) k)ˣ)
        (f : ∀ i, X → Matrix (Fin (n i)) (Fin (m i)) k)
        (b : ∀ i, Y → Matrix (Fin (m i)) (Fin (n i)) k),
      let str := fun z : Bool → k => z false - z true
      let S := fun p : X × Y => str fun i =>
        Matrix.trace (((P i)⁻¹).val * b i p.2 * f i p.1)
      let D := fun p : Y × X => str fun i =>
        Matrix.trace (((Q i)⁻¹).val * f i p.2 * b i p.1)
      (∀ i a, (P i).val * U i a = U i (σ a) * (P i).val) →
      (∀ i a, (Q i).val * V i a = V i (τ a) * (Q i).val) →
      (∀ i (g : A × B) x, f i (g • x) * U i g.1 = V i g.2 * f i x) →
      (∀ i (g : A × B) y, b i (g • y) * V i g.2 = U i g.1 * b i y) →
      (∀ i x, f i (F x) * (P i).val = (Q i).val * f i x) →
      (∀ p q, e (l p) = r q → S p = D q) ∧
      ∃! W : Module.Dual k (I →₀ k),
        (∀ p, W (Finsupp.single (l p) 1) = S p / ((L p).ncard : k)) ∧
        ∀ (h : I →₀ k) (M : Finset I) (N : Finset J),
          h.support ⊆ M → (T h).support ⊆ N →
          W h = ∑ i ∈ M, h i * S (s i) / ((L (s i)).ncard : k) ∧
          W h = ∑ j ∈ N, T h j * D (t j) / ((R (t j)).ncard : k)) := by
  classical
  intro k A B X Y I J _ _ _ _ _ _ σ τ F l r s t left right rot L R
    hF hs ht hl hr hfin
  let alpha : A × B ≃ A × B := σ.toEquiv.prodCongr (Equiv.refl B)
  let rho : X × Y ≃ Y × X :=
    { toFun := rot
      invFun := fun q => (F.symm q.2, q.1)
      left_inv := fun p => Prod.ext (F.symm_apply_apply p.1) rfl
      right_inv := fun q => Prod.ext rfl (F.apply_symm_apply q.2) }
  have rotInj : Function.Injective rot := rho.injective
  have rotSurj : Function.Surjective rot := rho.surjective
  have rotAction (g : A × B) (p : X × Y) :
      rot (left g p) = right (alpha g) (rot p) := by
    exact Prod.ext rfl (hF g p.1)
  have orbitLabels (p q : X × Y) : l p = l q ↔ r (rot p) = r (rot q) := by
    constructor
    · intro hpq
      obtain ⟨g, hg⟩ := (hl p q).mp hpq
      exact (hr _ _).mpr
        ⟨alpha g, (rotAction g p).symm.trans (congrArg rot hg)⟩
    · intro hpq
      obtain ⟨g, hg⟩ := (hr _ _).mp hpq
      obtain ⟨a, ha⟩ := alpha.surjective g
      exact (hl _ _).mpr
        ⟨a, rotInj ((rotAction a p).trans ((congrArg (fun z => right z (rot p)) ha).trans hg))⟩
  let label : I → J := fun i => r (rot (s i))
  have labelApply (p : X × Y) : label (l p) = r (rot p) :=
    (orbitLabels (s (l p)) p).mp (hs (l p))
  have labelBij : Function.Bijective label := by
    constructor
    · intro i j hij
      exact (hs i).symm.trans (((orbitLabels (s i) (s j)).mpr hij).trans (hs j))
    · intro j
      obtain ⟨p, hp⟩ := rotSurj (t j)
      exact ⟨l p, (labelApply p).trans ((congrArg r hp).trans (ht j))⟩
  let e : I ≃ J := Equiv.ofBijective label labelBij
  have he (p : X × Y) : e (l p) = r (rot p) := labelApply p
  let T : (I →₀ k) ≃ₗ[k] (J →₀ k) := Finsupp.domLCongr e
  have hT (h : I →₀ k) (i : I) : T h (e i) = h i := by
    change h (e.symm (e i)) = h i
    rw [e.symm_apply_apply]
  have rightOne (p : Y × X) : right 1 p = p := by
    change ((1 : A × B) • p.1, ((1 : A), τ (1 : B)) • p.2) = p
    rw [map_one]
    exact Prod.ext (one_smul (A × B) p.1) (one_smul (A × B) p.2)
  have rightMul (g h : A × B) (p : Y × X) :
      right (g * h) p = right g (right h p) := by
    apply Prod.ext
    · exact mul_smul g h p.1
    · change (g.1 * h.1, τ (g.2 * h.2)) • p.2 =
        (g.1, τ g.2) • ((h.1, τ h.2) • p.2)
      rw [map_mul]
      exact mul_smul (g.1, τ g.2) (h.1, τ h.2) p.2
  have rightCancel (a : A × B) (p : Y × X) : right a⁻¹ (right a p) = p := by
    rw [← rightMul, inv_mul_cancel, rightOne]
  have rightInj (a : A × B) : Function.Injective (right a) := by
    intro p q hpq
    exact (rightCancel a p).symm.trans ((congrArg (right a⁻¹) hpq).trans (rightCancel a q))
  have orbitMove (p : X × Y) (q : Y × X) (hpq : e (l p) = r q) :
      ∃ a : A × B, right a (rot p) = q :=
    (hr _ _).mp ((he p).symm.trans hpq)
  have stabilizer (p : X × Y) (q : Y × X) (hpq : e (l p) = r q) :
      ∃ u : ↥(L p) ≃ ↥(R q), ∃ a : A × B, right a (rot p) = q ∧
        ∀ g, (u g).val = a * (σ g.val.1, g.val.2) * a⁻¹ := by
    obtain ⟨a, ha⟩ := orbitMove p q hpq
    let c := alpha.trans (MulAut.conj a).toEquiv
    have hfix (g : A × B) : g ∈ L p ↔ c g ∈ R q := by
      change left g p = p ↔ right (a * alpha g * a⁻¹) q = q
      have hmove : right (a * alpha g * a⁻¹) q = right a (rot (left g p)) := by
        rw [rightMul, rightMul, ← ha, rightCancel, ← rotAction]
      rw [hmove, ← ha]
      exact ⟨fun h => congrArg (fun x => right a (rot x)) h,
        fun h => rotInj (rightInj a h)⟩
    exact ⟨c.subtypeEquiv hfix, a, ha, fun _ => rfl⟩
  have rightFinite (q : Y × X) : (R q).Finite := by
    obtain ⟨p, hp⟩ := rotSurj q
    obtain ⟨u, _⟩ := stabilizer p q ((he p).trans (congrArg r hp))
    letI : Finite ↥(L p) := (hfin p).to_subtype
    letI : Finite ↥(R q) := Finite.of_injective u.symm u.symm.injective
    exact Set.toFinite _
  have cardMatch (p : X × Y) (q : Y × X) (hpq : e (l p) = r q) :
      (L p).ncard = (R q).ncard := by
    obtain ⟨u, _⟩ := stabilizer p q hpq
    exact Set.ncard_congr' u
  refine ⟨e, T, he, hT, rightFinite, stabilizer, ?_⟩
  intro m n U V P Q f b str S D _ hQ hf hb hFrob
  have inverseFrob (i : Bool) (x : X) :
      ((Q i)⁻¹).val * f i (F x) = f i x * ((P i)⁻¹).val := by
    calc
      ((Q i)⁻¹).val * f i (F x) =
          (((Q i)⁻¹).val * f i (F x)) * ((P i).val * ((P i)⁻¹).val) := by
        rw [(P i).mul_inv, Matrix.mul_one]
      _ = (((Q i)⁻¹).val * (f i (F x) * (P i).val)) * ((P i)⁻¹).val := by
        simp only [Matrix.mul_assoc]
      _ = f i x * ((P i)⁻¹).val := by
        rw [hFrob, ← Matrix.mul_assoc ((Q i)⁻¹).val (Q i).val,
          (Q i).inv_mul, Matrix.one_mul]
  have rotBlock (p : X × Y) (i : Bool) :
      Matrix.trace (((P i)⁻¹).val * b i p.2 * f i p.1) =
        Matrix.trace (((Q i)⁻¹).val * f i (F p.1) * b i p.2) := by
    calc
      Matrix.trace (((P i)⁻¹).val * b i p.2 * f i p.1) =
          Matrix.trace (f i p.1 * (((P i)⁻¹).val * b i p.2)) :=
        Matrix.trace_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc, ← inverseFrob]
  have rotTrace (p : X × Y) : S p = D (rot p) :=
    congrArg₂ (fun x y : k => x - y) (rotBlock p false) (rotBlock p true)
  have rightBlock (g : A × B) (p : Y × X) (i : Bool) :
      Matrix.trace (((Q i)⁻¹).val * f i (right g p).2 * b i (right g p).1) =
        Matrix.trace (((Q i)⁻¹).val * f i p.2 * b i p.1) := by
    let c := V i g.2
    let d := V i g.2⁻¹
    let qi := ((Q i)⁻¹).val
    let z := f i p.2 * b i p.1
    let z' := f i (right g p).2 * b i (right g p).1
    have hcd : c * d = 1 := by
      change V i g.2 * V i g.2⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    have hdc : d * c = 1 := by
      change V i g.2⁻¹ * V i g.2 = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    have hz : z' * c = V i (τ g.2) * z := by
      change (f i ((g.1, τ g.2) • p.2) * b i (g • p.1)) * V i g.2 =
        V i (τ g.2) * (f i p.2 * b i p.1)
      rw [Matrix.mul_assoc, hb i g p.1,
        ← Matrix.mul_assoc (f i ((g.1, τ g.2) • p.2)),
        hf i (g.1, τ g.2) p.2, Matrix.mul_assoc]
    have hqc : qi * V i (τ g.2) = c * qi := by
      calc
        qi * V i (τ g.2) = qi * (V i (τ g.2) * ((Q i).val * qi)) := by
          rw [show (Q i).val * qi = 1 from (Q i).mul_inv, Matrix.mul_one]
        _ = (qi * (V i (τ g.2) * (Q i).val)) * qi := by
          simp only [Matrix.mul_assoc]
        _ = c * qi := by
          rw [← hQ i g.2, ← Matrix.mul_assoc qi (Q i).val,
            show qi * (Q i).val = 1 from (Q i).inv_mul, Matrix.one_mul]
    have hconj : (qi * z') * c = c * (qi * z) := by
      rw [Matrix.mul_assoc qi z' c, hz, ← Matrix.mul_assoc qi (V i (τ g.2)) z,
        hqc, Matrix.mul_assoc]
    have htrace : Matrix.trace (qi * z') = Matrix.trace (qi * z) := by
      calc
        Matrix.trace (qi * z') = Matrix.trace (((qi * z') * c) * d) := by
          rw [Matrix.mul_assoc (qi * z') c d, hcd, Matrix.mul_one]
        _ = Matrix.trace ((c * (qi * z)) * d) := by rw [hconj]
        _ = Matrix.trace (d * (c * (qi * z))) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (qi * z) := by
          rw [← Matrix.mul_assoc d c, hdc, Matrix.one_mul]
    simpa only [qi, z', z, Matrix.mul_assoc] using htrace
  have rightTrace (g : A × B) (p : Y × X) : D (right g p) = D p :=
    congrArg₂ (fun x y : k => x - y) (rightBlock g p false) (rightBlock g p true)
  have traceMatch (p : X × Y) (q : Y × X) (hpq : e (l p) = r q) : S p = D q := by
    obtain ⟨a, ha⟩ := orbitMove p q hpq
    exact (rotTrace p).trans ((rightTrace a (rot p)).symm.trans (congrArg D ha))
  refine ⟨traceMatch, ?_⟩
  let w : I → k := fun i => S (s i) / ((L (s i)).ncard : k)
  let wR : J → k := fun j => D (t j) / ((R (t j)).ncard : k)
  have weightPoint (p : X × Y) : w (l p) = S p / ((L p).ncard : k) := by
    have hp : e (l p) = r (rot p) := he p
    have hs' : e (l (s (l p))) = r (rot p) := (congrArg e (hs (l p))).trans hp
    dsimp only [w]
    rw [traceMatch _ _ hs', traceMatch _ _ hp, cardMatch _ _ hs', cardMatch _ _ hp]
  have weightRight (i : I) : w i = wR (e i) := by
    have hi : e (l (s i)) = r (t (e i)) :=
      (congrArg e (hs i)).trans (ht (e i)).symm
    dsimp only [w, wR]
    rw [traceMatch _ _ hi, cardMatch _ _ hi]
  let W : Module.Dual k (I →₀ k) := Finsupp.lift k k I w
  have sumW (h : I →₀ k) : W h = ∑ i ∈ h.support, h i * w i := by
    change Finsupp.lift k k I w h = _
    rw [Finsupp.lift_apply] <;> rfl
  have extendSum {ι : Type} (h : ι →₀ k) (v : ι → k) (M : Finset ι)
      (hM : h.support ⊆ M) :
      (∑ i ∈ h.support, h i * v i) = ∑ i ∈ M, h i * v i := by
    apply Finset.sum_subset hM
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
  have sumLeft (h : I →₀ k) (M : Finset I) (hM : h.support ⊆ M) :
      W h = ∑ i ∈ M, h i * S (s i) / ((L (s i)).ncard : k) := by
    calc
      W h = ∑ i ∈ h.support, h i * w i := sumW h
      _ = ∑ i ∈ M, h i * w i := extendSum h w M hM
      _ = _ := by simp only [w, mul_div_assoc]
  have sumRight (h : I →₀ k) (N : Finset J) (hN : (T h).support ⊆ N) :
      W h = ∑ j ∈ N, T h j * D (t j) / ((R (t j)).ncard : k) := by
    calc
      W h = ∑ i ∈ h.support, h i * w i := sumW h
      _ = ∑ j ∈ (T h).support, T h j * wR j := by
        apply Finset.sum_equiv e
        · intro i
          simp only [Finsupp.mem_support_iff, hT]
        · intro i _
          rw [hT, weightRight]
      _ = ∑ j ∈ N, T h j * wR j := extendSum (T h) wR N hN
      _ = _ := by simp only [wR, mul_div_assoc]
  refine ⟨W, ⟨?_, fun h M N hM hN => ⟨sumLeft h M hM, sumRight h N hN⟩⟩, ?_⟩
  · intro p
    have hsingle : W (Finsupp.single (l p) 1) = w (l p) := by
      simp only [W, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    exact hsingle.trans (weightPoint p)
  · intro W' hW'
    apply LinearMap.ext
    intro h
    have hM : h.support ⊆ h.support := fun _ hi => hi
    have hN : (T h).support ⊆ (T h).support := fun _ hj => hj
    exact (hW'.2 h h.support (T h).support hM hN).1.trans (sumLeft h h.support hM).symm
