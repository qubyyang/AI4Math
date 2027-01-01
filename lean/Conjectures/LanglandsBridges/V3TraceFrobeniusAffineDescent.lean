import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Descent

open scoped TensorProduct

theorem Conjectures.LanglandsBridges.V3TraceFrobeniusAffineDescent : (by
  classical
  exact
    ∀ (k K A : Type) [Field k] [Fintype k] [Field K] [Algebra k K]
      [Algebra.IsAlgebraic k K] [CommRing A] [Algebra k A]
      (R : Subalgebra K (TensorProduct k K A)),
      let F := Algebra.TensorProduct.map (FiniteField.frobeniusAlgHom k K) (AlgHom.id k A)
      let inc : A →ₐ[k] TensorProduct k K A := Algebra.TensorProduct.includeRight
      let C := (R.restrictScalars k).comap inc
      (∀ x, x ∈ R → F x ∈ R) →
      (∀ z, z ∈ R ∧ F z = z ↔ ∃! a : C, inc a.val = z) ∧
      (∃! B : Subalgebra k A, B.baseChange K = R) ∧
      C.baseChange K = R ∧
      Function.Injective (Algebra.TensorProduct.map (AlgHom.id K K) C.val) ∧
      (Algebra.FiniteType K R → Algebra.FiniteType k C) ∧
      ∀ (A' : Type) [CommRing A'] [Algebra k A'] (f : A →ₐ[k] A'),
        let fK := Algebra.TensorProduct.map (AlgHom.id K K) f
        (C.map f).baseChange K = R.map fK ∧
        ∀ y : A', (Algebra.TensorProduct.includeRight (R := k) (A := K) y ∈ R.map fK ↔ y ∈ C.map f)) := by
  classical
  intro k K A _ _ _ _ _ _ _ R F inc C hR
  let φ := FiniteField.frobeniusAlgHom k K
  have hscalar (x : K) (hx : φ x = x) : ∃ a : k, algebraMap k K a = x := by
    let p : Polynomial k := Polynomial.X ^ Fintype.card k - Polynomial.X
    have hp : p ≠ 0 := Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
    have hd : p.roots.card = p.natDegree := by
      simp [p, FiniteField.roots_X_pow_card_sub_X,
        Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
    have hx' : x ∈ (p.map (algebraMap k K)).roots :=
      (Polynomial.mem_roots_map_of_injective (algebraMap k K).injective hp).2 (by
        change x ^ Fintype.card k = x at hx
        simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
          sub_eq_zero, hx])
    rw [← Polynomial.roots_map_of_injective_of_card_eq_natDegree
      (algebraMap k K).injective hd] at hx'
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hx'
    exact ⟨a, ha⟩
  let b := Module.Free.chooseBasis k A
  let e := b.baseChange K
  let s := fun z : K ⊗[k] A => (e.repr z).support
  have hcoord (z : K ⊗[k] A) (i : Module.Free.ChooseBasisIndex k A) :
      e.repr (F z) i = φ (e.repr z i) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      simp only [F, φ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, e,
        Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, AlgHom.commutes]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  have hinc (a : A) (i : Module.Free.ChooseBasisIndex k A) :
      e.repr (inc a) i = algebraMap k K (b.repr a i) := by
    change (b.baseChange K).repr ((1 : K) ⊗ₜ[k] a) i = _
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  have hfixed (z : K ⊗[k] A) (hz : F z = z) : ∃ a : A, inc a = z := by
    have h : ∀ i, ∃ a : k, algebraMap k K a = e.repr z i := fun i =>
      hscalar _ (by rw [← hcoord, hz])
    choose a ha using h
    let l := Finsupp.onFinset (s z) a (by
      intro i hi
      apply Finsupp.mem_support_iff.2
      rw [← ha i]
      intro hzero
      exact hi ((algebraMap k K).injective (hzero.trans (map_zero _).symm)))
    refine ⟨b.repr.symm l, e.repr.injective (Finsupp.ext fun i => ?_)⟩
    rw [hinc, LinearEquiv.apply_symm_apply]
    exact ha i
  have hinj : Function.Injective inc :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  have hfixed_inc (a : A) : F (inc a) = inc a := by
    apply e.repr.injective
    exact Finsupp.ext fun i => by
      simp only [hcoord, hinc, AlgHom.commutes]
  have hC (a : A) : a ∈ C ↔ inc a ∈ R := Iff.rfl
  have hforward : C.baseChange K ≤ R := by
    rintro z ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      change x ⊗ₜ[k] (a : A) ∈ R
      have ha := R.smul_mem ((hC a).1 a.property) x
      change x • ((1 : K) ⊗ₜ[k] (a : A)) ∈ R at ha
      rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at ha
    | add x y hx hy => simpa only [map_add] using R.add_mem hx hy
  have hsupp (z : K ⊗[k] A) (i : Module.Free.ChooseBasisIndex k A) :
      i ∈ s z ↔ e.repr z i ≠ 0 := Finsupp.mem_support_iff
  have herase (x y : K ⊗[k] A) (c : K) (t : Finset (Module.Free.ChooseBasisIndex k A))
      (j : Module.Free.ChooseBasisIndex k A) (hx : s x ⊆ t) (hy : s y ⊆ t)
      (hj : e.repr x j = c * e.repr y j) : s (x - c • y) ⊆ t.erase j := by
    intro i hi
    have hn := (hsupp _ _).1 hi
    simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hn
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      exact hn (sub_eq_zero.mpr hj)
    · by_contra hit
      have hx0 : e.repr x i = 0 := by
        by_contra h
        exact hit (hx ((hsupp _ _).2 h))
      have hy0 : e.repr y i = 0 := by
        by_contra h
        exact hit (hy ((hsupp _ _).2 h))
      simp [hx0, hy0] at hn
  have hbackward : R ≤ C.baseChange K := by
    have hdesc : ∀ n : ℕ, ∀ z : K ⊗[k] A, (s z).card = n → z ∈ R → z ∈ C.baseChange K := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro z hz hzr
        by_cases hz0 : z = 0
        · rw [hz0]
          exact (C.baseChange K).zero_mem
        have hex : ∃ m : ℕ, ∃ w : K ⊗[k] A,
            w ∈ R ∧ w ≠ 0 ∧ s w ⊆ s z ∧ (s w).card = m :=
          ⟨(s z).card, z, hzr, hz0, fun _ h => h, rfl⟩
        obtain ⟨w, hwr, hw0, hws, hwcard⟩ := Nat.find_spec hex
        have hwrepr : e.repr w ≠ 0 := fun h =>
          hw0 (e.repr.injective (h.trans (map_zero e.repr).symm))
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hwrepr
        have hj0 := (hsupp w j).1 hj
        let v := (e.repr w j)⁻¹ • w
        have hvr : v ∈ R := R.smul_mem hwr _
        have hvs : s v = s w := by
          change (e.repr ((e.repr w j)⁻¹ • w)).support = (e.repr w).support
          rw [map_smul, Finsupp.support_smul_eq (inv_ne_zero hj0)]
        have hvj : e.repr v j = 1 := by
          change e.repr ((e.repr w j)⁻¹ • w) j = 1
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hj0]
        have hFsub : s (F v) ⊆ s v := by
          intro i hi
          apply (hsupp v i).2
          intro h
          exact (hsupp (F v) i).1 hi (by rw [hcoord, h, map_zero])
        have hdiff : s (F v - v) ⊆ (s v).erase j := by
          simpa only [one_smul] using
            herase (F v) v 1 (s v) j hFsub (fun _ h => h) (by
              simp only [hcoord, hvj, map_one, one_mul])
        have hvF : F v = v := by
          apply sub_eq_zero.mp
          by_contra hn
          have hlt : (s (F v - v)).card < Nat.find hex := calc
            _ ≤ ((s v).erase j).card := Finset.card_le_card hdiff
            _ < (s v).card := Finset.card_erase_lt_of_mem (hvs.symm ▸ hj)
            _ = Nat.find hex := by rw [hvs, hwcard]
          refine Nat.find_min hex hlt ⟨F v - v, R.sub_mem (hR _ hvr) hvr, hn, ?_, rfl⟩
          intro i hi
          exact hws (hvs ▸ (Finset.mem_erase.mp (hdiff hi)).2)
        obtain ⟨a, ha⟩ := hfixed v hvF
        have haC : a ∈ C := (hC a).2 (ha.symm ▸ hvr)
        have hvB : v ∈ C.baseChange K := ha ▸
          (Subalgebra.tmul_mem_baseChange haC (1 : K) : inc a ∈ C.baseChange K)
        let u := z - e.repr z j • v
        have hu : s u ⊆ (s z).erase j :=
          herase z v (e.repr z j) (s z) j (fun _ h => h) (hvs.symm ▸ hws) (by
            rw [hvj, mul_one])
        have hult : (s u).card < n := hz ▸
          (Finset.card_le_card hu).trans_lt (Finset.card_erase_lt_of_mem (hws hj))
        have huB := ih _ hult u rfl (R.sub_mem hzr (R.smul_mem hvr (e.repr z j)))
        simpa only [u, sub_add_cancel] using
          (C.baseChange K).add_mem huB ((C.baseChange K).smul_mem hvB (e.repr z j))
    intro z hz
    exact hdesc _ z rfl hz
  have hbase : C.baseChange K = R := le_antisymm hforward hbackward
  have hpull (D : Type) [CommRing D] [Algebra k D] (B : Subalgebra k D) (x : D) :
      Algebra.TensorProduct.includeRight (R := k) (A := K) x ∈ B.baseChange K ↔ x ∈ B := by
    let Q : Submodule k D := ((B.baseChange K).toSubmodule.restrictScalars k).comap
      (TensorProduct.mk k K D 1)
    have hle : Q.baseChange K ≤ B.toSubmodule.baseChange K := by
      change Q.baseChange K ≤ (B.baseChange K).toSubmodule
      exact Submodule.baseChange_le_iff_le_comap.mpr (le_refl Q)
    have hQB : Q ≤ B.toSubmodule := Submodule.baseChange_le_iff.mp hle
    exact ⟨fun hx => hQB (show x ∈ Q from hx),
      fun hx => Subalgebra.tmul_mem_baseChange hx (1 : K)⟩
  have hmap_inj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id K K) C.val) :=
    (Module.FaithfullyFlat.lTensor_injective_iff_injective k K C.val.toLinearMap).2
      Subtype.val_injective
  refine ⟨?_, ?_, hbase, hmap_inj, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨hz, hFz⟩
      obtain ⟨a, ha⟩ := hfixed z hFz
      refine ⟨⟨a, (hC a).2 (ha.symm ▸ hz)⟩, ha, ?_⟩
      intro a' ha'
      exact Subtype.ext (hinj (ha'.trans ha.symm))
    · rintro ⟨a, rfl, _⟩
      exact ⟨(hC a).1 a.property, hfixed_inc a⟩
  · refine ⟨C, hbase, ?_⟩
    intro B hB
    apply SetLike.ext
    intro x
    exact ((hpull A B x).symm.trans (by rw [hB])).trans (hC x).symm
  · intro hft
    let iso : K ⊗[k] C ≃ₐ[K] R :=
      (AlgEquiv.ofInjective _ hmap_inj).trans (Subalgebra.equivOfEq _ _ hbase)
    letI : Algebra.FiniteType K (K ⊗[k] C) := hft.equiv iso.symm
    exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat K
  · intro A' _ _ f fK
    let g : C →ₐ[k] C.map f := (f.comp C.val).codRestrict (C.map f) fun a =>
      Subalgebra.mem_map.mpr ⟨a.val, a.property, rfl⟩
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨a, ha, hay⟩ := Subalgebra.mem_map.mp y.property
      exact ⟨⟨a, ha⟩, Subtype.ext hay⟩
    have hgK : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id K K) g) :=
      (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k K g.toLinearMap).2 hg
    have hcomp :
        fK.comp (Algebra.TensorProduct.map (AlgHom.id K K) C.val) =
          (Algebra.TensorProduct.map (AlgHom.id K K) (C.map f).val).comp
            (Algebra.TensorProduct.map (AlgHom.id K K) g) := by
      change (Algebra.TensorProduct.map (AlgHom.id K K) f).comp _ = _
      rw [← Algebra.TensorProduct.map_id_comp, ← Algebra.TensorProduct.map_id_comp] <;> rfl
    have hmap : (C.map f).baseChange K = R.map fK := by
      rw [← hbase]
      change (Algebra.TensorProduct.map (AlgHom.id K K) (C.map f).val).range =
        (Algebra.TensorProduct.map (AlgHom.id K K) C.val).range.map fK
      rw [← AlgHom.range_comp, hcomp]
      apply SetLike.ext
      intro z
      simp only [AlgHom.mem_range, AlgHom.comp_apply]
      constructor
      · rintro ⟨t, ht⟩
        obtain ⟨u, rfl⟩ := hgK t
        exact ⟨u, ht⟩
      · rintro ⟨u, hu⟩
        exact ⟨_, hu⟩
    exact ⟨hmap, fun y => hmap ▸ hpull A' (C.map f) y⟩
