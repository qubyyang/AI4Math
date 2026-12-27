import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.PGroup

theorem Conjectures.PaperProblems.MarkelDistinctProductOnePairCountEvenGeSix : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G // p.1 * p.2 = 1}) ∧ 6 ≤ Nat.card {p : G × G // p.1 * p.2 = 1}) := by
  classical
  intro G _ _ _ hdistinct
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let pairs : {p : G × G // p.1 * p.2 = 1} ≃ G :=
    { toFun := fun p => p.val.1
      invFun := fun x => ⟨(x, x⁻¹), mul_inv_cancel x⟩
      left_inv := by
        intro p
        apply Subtype.ext
        exact Prod.ext rfl (mul_eq_one_iff_inv_eq.mp p.property)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr pairs]
  have hinv {a b : G} (h : a ∈ (ConjClasses.mk b).carrier) :
      a⁻¹ ∈ (ConjClasses.mk b⁻¹).carrier := by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at h ⊢
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨c, (conj_inv (a := a) (b := c)).symm.trans
      (congrArg (fun x : G => x⁻¹) hc)⟩
  have hEven : Even (Nat.card G) := by
    by_contra hEven
    have hOdd := Nat.not_even_iff_odd.mp hEven
    let e : (ConjClasses.mk g).carrier ≃ (ConjClasses.mk g⁻¹).carrier :=
      { toFun := fun a => ⟨a.val⁻¹, hinv a.property⟩
        invFun := fun a => ⟨a.val⁻¹, by simpa only [inv_inv] using hinv a.property⟩
        left_inv := fun a => Subtype.ext (inv_inv a.val)
        right_inv := fun a => Subtype.ext (inv_inv a.val) }
    have hclass : ConjClasses.mk g = ConjClasses.mk g⁻¹ :=
      hdistinct _ _ (Nat.card_congr e)
    let f : (ConjClasses.mk g).carrier → (ConjClasses.mk g).carrier := fun a =>
      ⟨a.val⁻¹, by
        have ha := hinv a.property
        rwa [← hclass] at ha⟩
    let σ : Equiv.Perm (ConjClasses.mk g).carrier :=
      { toFun := f
        invFun := f
        left_inv := fun a => Subtype.ext (inv_inv a.val)
        right_inv := fun a => Subtype.ext (inv_inv a.val) }
    have hσ : σ ^ (2 : ℕ) ^ (1 : ℕ) = 1 := by
      rw [pow_one, pow_two]
      apply Equiv.ext
      intro a
      change f (f a) = a
      exact Subtype.ext (inv_inv a.val)
    have hdvd : Nat.card (ConjClasses.mk g).carrier ∣ Nat.card G := by
      have hcard := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) g)
      rw [Nat.card_prod, ConjAct.orbit_eq_carrier_conjClasses] at hcard
      exact ⟨_, hcard.symm⟩
    have hoddClass := hOdd.of_dvd_nat hdvd
    have hndvd : ¬ 2 ∣ Fintype.card (ConjClasses.mk g).carrier := by
      rw [← Nat.card_eq_fintype_card]
      exact fun h => Nat.not_even_iff_odd.mpr hoddClass (even_iff_two_dvd.mpr h)
    obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime hndvd hσ
    have hainv : a.val⁻¹ = a.val :=
      congrArg (fun x : (ConjClasses.mk g).carrier => x.val) ha
    have ha2 : a.val ^ 2 = 1 := by
      rw [pow_two]
      exact (congrArg (fun x : G => x * a.val) hainv.symm).trans (inv_mul_cancel a.val)
    have ha1 : a.val = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one ha2) with h | h
      · exact orderOf_eq_one_iff.mp h
      · have hd := orderOf_dvd_natCard a.val
        rw [h] at hd
        exact (hEven (even_iff_two_dvd.mpr hd)).elim
    have ham := ConjClasses.mem_carrier_iff_mk_eq.mp a.property
    rw [ha1] at ham
    exact hg (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ham))
  refine ⟨hEven, ?_⟩
  by_contra hsmall
  have hgt : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨k, hk⟩ := hEven
  have hcases : Nat.card G = 2 ∨ Nat.card G = 4 := by omega
  haveI : IsMulCommutative G := by
    rcases hcases with h | h
    · exact (isCyclic_of_prime_card h).isMulCommutative
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h
  have hsingle (x : G) : Nat.card (ConjClasses.mk x).carrier = 1 := by
    have hs : (ConjClasses.mk x).carrier = ({x} : Set G) := by
      ext y
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        Set.mem_singleton_iff]
      constructor
      · intro h
        obtain ⟨c, hc⟩ := isConj_iff.mp h
        simpa only [mul_comm' c y, mul_assoc, mul_inv_cancel, mul_one] using hc
      · rintro rfl
        exact IsConj.refl _
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hclass := hdistinct (ConjClasses.mk g) (ConjClasses.mk 1)
    ((hsingle g).trans (hsingle 1).symm)
  exact hg (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass))
