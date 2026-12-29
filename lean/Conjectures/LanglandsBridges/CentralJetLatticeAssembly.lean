import Mathlib

theorem Conjectures.LanglandsBridges.CentralJetLatticeAssembly : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [Nontrivial R] (P : Polynomial R),
      P.Monic → 0 < P.natDegree →
      let O := Polynomial R
      let I := Ideal.span ({P} : Set O)
      let K := Ideal.span ({P ^ 2} : Set O)
      let J := O ⧸ I
      let H := O ⧸ K
      let one := Ideal.Quotient.mk I
      let two := Ideal.Quotient.mk K
      let det := fun L : Submodule O (O × O) =>
        Ideal.span {a : O | ∃ x ∈ L, ∃ y ∈ L, a = x.1 * y.2 - x.2 * y.1}
      (∀ L : Submodule O (O × O),
        ((det L = I ∧ ∃ a : O, (a,1) ∈ L) ↔
          ∃! z : O, z.natDegree < P.natDegree ∧
            ∀ x y : O, ((x,y) ∈ L ↔ ∃ u : O, x = P * u + z * y))) ∧
      (∀ z : O,
        let B : Matrix (Fin 2) (Fin 2) O := !![P,z;0,1]
        let D : Matrix (Fin 2) (Fin 2) O := !![P,0;0,1]
        let X : Matrix (Fin 2) (Fin 2) O := !![1,P*z;0,1]
        let T : Matrix (Fin 2) (Fin 2) O := !![P^2,0;0,1]
        D * B = X * T) ∧
      ∃ (red : H →+* J) (high : J →ₗ[R] H),
        (∀ x : O, red (two x) = one x ∧ high (one x) = two (P*x)) ∧
        Function.Injective high ∧
        (∀ x : H, (red x = 0 ↔ ∃ z : J, high z = x)) ∧
        ∀ (V Z A : Type) [AddCommGroup Z] (c : J → H) (f : V × (Fin 56 → J) → Z × H)
          (α : V × (Fin 56 → J) → A),
          (∀ a, red (c a) = a) →
          let G := V × (Fin 56 → J)
          let U := G × Z × J
          let W := G × Z × H
          let assemble := fun (p : U) (z : J) =>
            ((p.1, (p.2.1, c p.2.2 + high z) + f p.1) : W)
          let drop := fun w : W => ((w.1, w.2.1, red w.2.2) : U)
          Function.Bijective (fun p : U × J => assemble p.1 p.2) ∧
          Function.Bijective (fun p : U => drop (assemble p 0)) ∧
          (∀ p z, drop (assemble p z) = drop (assemble p 0) ∧ α (assemble p z).1 = α p.1) ∧
          ∀ w w' : W, (drop w = drop w' ↔
            w.1 = w'.1 ∧ w.2.1 = w'.2.1 ∧ ∃ z, w.2.2 = w'.2.2 + high z)) := by
  classical
  intro R _ _ P hp hd O I K J H one two det
  refine ⟨?_, ?_, ?_⟩
  · intro L
    constructor
    · rintro ⟨he, a, ha⟩
      let axis : Ideal O := L.comap (LinearMap.inl O O O)
      have haxis : det L ≤ axis := by
        apply Ideal.span_le.mpr
        rintro _ ⟨⟨x,y⟩, hx, ⟨s,t⟩, hs, rfl⟩
        change (x*t - y*s, (0 : O)) ∈ L
        have e : (x*t - y*s, (0 : O)) = t • (x,y) - y • (s,t) := by
          ext1 <;> simp [mul_comm]
        rw [e]
        exact L.sub_mem (L.smul_mem t hx) (L.smul_mem y hs)
      have hP : (P, (0 : O)) ∈ L := by
        rw [he] at haxis
        exact haxis (Ideal.subset_span (Set.mem_singleton P))
      let z := Polynomial.modByMonic a P
      let q := Polynomial.divByMonic a P
      have hz : z + P*q = a := Polynomial.modByMonic_add_div a P
      have hzL : (z, (1 : O)) ∈ L := by
        have e : (z, (1 : O)) = (a, (1 : O)) - q • (P, (0 : O)) := by
          ext1
          · change z = a - q*P
            rw [mul_comm q, eq_sub_iff_add_eq]
            exact hz
          · simp
        rw [e]
        exact L.sub_mem ha (L.smul_mem q hP)
      have hzdeg : z.natDegree < P.natDegree :=
        Polynomial.natDegree_modByMonic_lt a hp (by
          intro h
          simp [h] at hd)
      have desc : ∀ x y : O, (x,y) ∈ L ↔ ∃ u : O, x = P*u + z*y := by
        intro x y
        constructor
        · intro h
          have hm : x*1 - y*z ∈ det L :=
            Ideal.subset_span ⟨(x,y), h, (z,1), hzL, rfl⟩
          rw [he, mul_one, mul_comm y] at hm
          obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hm
          exact ⟨u, sub_eq_iff_eq_add.mp hu⟩
        · rintro ⟨u, rfl⟩
          have e : (P*u + z*y, y) = u • (P, (0 : O)) + y • (z, (1 : O)) := by
            ext1 <;> simp [mul_comm]
          rw [e]
          exact L.add_mem (L.smul_mem u hP) (L.smul_mem y hzL)
      refine ⟨z, ⟨hzdeg, desc⟩, ?_⟩
      rintro w ⟨hw, hwL⟩
      have hmem := (hwL w 1).mpr ⟨0, by simp⟩
      obtain ⟨u, hu⟩ := (desc w 1).mp hmem
      rw [mul_one] at hu
      have hsub := sub_eq_iff_eq_add.mpr hu
      have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le w z) (max_lt hw hzdeg)
      rw [hsub] at hlt
      simpa [(hp.mul_natDegree_lt_iff.mp hlt).2] using hu
    · rintro ⟨z, ⟨_, desc⟩, _⟩
      have hz := (desc z 1).mpr ⟨0, by simp⟩
      refine ⟨le_antisymm ?_ ?_, z, hz⟩
      · apply Ideal.span_le.mpr
        rintro _ ⟨⟨x,y⟩, hx, ⟨s,t⟩, hs, rfl⟩
        obtain ⟨u, rfl⟩ := (desc x y).mp hx
        obtain ⟨v, rfl⟩ := (desc s t).mp hs
        apply Ideal.mem_span_singleton.mpr
        refine ⟨u*t-y*v, ?_⟩
        change (P*u + z*y)*t - y*(P*v + z*t) = P*(u*t-y*v)
        ring
      · apply Ideal.span_le.mpr
        rw [Set.singleton_subset_iff]
        have hP := (desc P 0).mpr ⟨1, by simp⟩
        exact Ideal.subset_span ⟨(P,0), hP, (z,1), hz, by simp⟩
  · intro z B D X T
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, D, X, T, Matrix.mul_apply, Fin.sum_univ_two, sq]
  · have hKI : K ≤ I := by
      apply Ideal.span_le.mpr
      rw [Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton.mpr ⟨P, pow_two P⟩
    let red : H →+* J := Ideal.Quotient.factor hKI
    have hr (x : O) : red (two x) = one x := rfl
    have sur : Function.Surjective one := Ideal.Quotient.mk_surjective
    let rep : J → O := fun a => Classical.choose (sur a)
    have hrep (a : J) : one (rep a) = a := Classical.choose_spec (sur a)
    have compat (x y : O) : two (P*x) = two (P*y) ↔ one x = one y := by
      dsimp only [one, two, I, K]
      rw [Ideal.Quotient.eq, Ideal.Quotient.eq, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton, ← mul_sub, sq]
      constructor
      · rintro ⟨u, hu⟩
        rw [mul_assoc] at hu
        exact ⟨u, hp.isRegular.1 hu⟩
      · rintro ⟨u, hu⟩
        exact ⟨u, by rw [hu, mul_assoc]⟩
    let lift : J → H := fun a => two (P * rep a)
    have hl (x : O) : lift (one x) = two (P*x) :=
      (compat _ _).mpr (hrep _)
    have sm1 (r : R) (x : O) : one (r • x) = r • one x := rfl
    have sm2 (r : R) (x : O) : two (r • x) = r • two x := rfl
    let high : J →ₗ[R] H :=
      { toFun := lift
        map_add' := by
          intro a b
          obtain ⟨x, rfl⟩ := sur a
          obtain ⟨y, rfl⟩ := sur b
          rw [← map_add, hl, hl, hl, mul_add, map_add]
        map_smul' := by
          intro r a
          obtain ⟨x, rfl⟩ := sur a
          change lift (r • one x) = r • lift (one x)
          rw [← sm1, hl, hl, mul_smul_comm, sm2] }
    have hh (x : O) : high (one x) = two (P*x) := hl x
    have inj : Function.Injective high := by
      intro a b h
      obtain ⟨x, rfl⟩ := sur a
      obtain ⟨y, rfl⟩ := sur b
      rw [hh, hh] at h
      exact (compat x y).mp h
    have zero (a : J) : red (high a) = 0 := by
      obtain ⟨x, rfl⟩ := sur a
      rw [hh, hr]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)
    have ker (a : H) : red a = 0 ↔ ∃ z : J, high z = a := by
      constructor
      · obtain ⟨x, rfl⟩ := (show Function.Surjective two from Ideal.Quotient.mk_surjective) a
        rw [hr]
        intro h
        have hm : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
        obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hm
        exact ⟨one u, hh u⟩
      · rintro ⟨z, rfl⟩
        exact zero z
    refine ⟨red, high, fun x => ⟨hr x, hh x⟩, inj, ker, ?_⟩
    intro V Z A _ c f α hc G U W assemble drop
    have fiber (x y : H) : red x = red y ↔ ∃ z, x = y + high z := by
      rw [← sub_eq_zero, ← map_sub, ker]
      exact exists_congr fun z => by rw [eq_comm, sub_eq_iff_eq_add, add_comm]
    have reduced (g : G) (b : Z) (a z : J) :
        drop (assemble (g,b,a) z) = (g, b + (f g).1, a + red (f g).2) := by
      simp [drop, assemble, hc, zero]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨⟨g,b,a⟩,z⟩ ⟨⟨g',b',a'⟩,z'⟩ h
      simp only [assemble, Prod.mk.injEq] at h
      obtain ⟨rfl, hsum⟩ := h
      have hpair := add_right_cancel hsum
      have hb : b = b' := congrArg Prod.fst hpair
      have he : c a + high z = c a' + high z' := congrArg Prod.snd hpair
      have ha : a = a' := by simpa [hc, zero] using congrArg red he
      subst b'
      subst a'
      have hz := inj (add_left_cancel he)
      subst z'
      rfl
    · rintro ⟨g,b,x⟩
      let y := x - (f g).2
      obtain ⟨z, hz⟩ := (fiber y (c (red y))).mp (hc _).symm
      refine ⟨((g, b - (f g).1, red y), z), ?_⟩
      change (g, (b - (f g).1, c (red y) + high z) + f g) = (g,b,x)
      rw [← hz]
      exact congrArg (fun p : Z × H => (g,p)) (sub_add_cancel (b,x) (f g))
    · rintro ⟨g,b,a⟩ ⟨g',b',a'⟩ h
      simp only [reduced, Prod.mk.injEq] at h
      obtain ⟨rfl, hb, ha⟩ := h
      rw [add_right_cancel hb, add_right_cancel ha]
    · rintro ⟨g,b,a⟩
      refine ⟨(g, b - (f g).1, a - red (f g).2), ?_⟩
      simp only [reduced, sub_add_cancel]
    · rintro ⟨g,b,a⟩ z
      exact ⟨(reduced g b a z).trans (reduced g b a 0).symm, rfl⟩
    · intro w w'
      simp only [drop, Prod.mk.injEq, fiber]
