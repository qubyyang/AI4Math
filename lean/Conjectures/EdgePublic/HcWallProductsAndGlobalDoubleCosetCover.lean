import Mathlib

theorem Conjectures.EdgePublic.HcWallProductsAndGlobalDoubleCosetCover : (by
  classical
  exact (∀ (G D P X W : Type) [Group G] [Group D] [Group P]
      [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [DecidableEq G] [Fintype W]
      (I N H : Subgroup G) (δ : G →* D) (ν : N →* P)
      (room T : Subgroup N) (s : W → N) (rev : W → W)
      (U V Uplus Opp : W → Subgroup G) (φ : W → G → WithTop ℝ)
      (k : W → ℝ) (pos : N → W → Prop)
      [MulAction N X] (C : Set X) (R : Finset N),
    let dc := fun n : N => {g : G | ∃ a ∈ I, ∃ b ∈ I, g=a*n.val*b}
    let cover := {g : G | ∃ n : N, g ∈ dc n}
    IsOpen (I : Set G) → IsCompact (I : Set G) → H ≤ I → H ≤ N →
    (∀ n : N, n.val ∈ H ↔ ν n=1 ∧ δ n.val=1) →
    (∀ n : N, n.val ∈ I ↔ n.val ∈ H) →
    (∀ h : N, h.val ∈ H → ∀ x : X, h • x=x) →
    (∀ a, s (rev a)=(s a)⁻¹ ∧ ν (s a)*ν (s a)=1 ∧ δ (s a).val=1) →
    (∀ a, U a ≤ I ∧ Uplus a ≤ U a ∧ IsClosed (U a : Set G) ∧
      IsOpen (Subtype.val ⁻¹' (Uplus a : Set G) : Set (U a))) →
    (∀ a u, u ∈ U a → ((k a:WithTop ℝ) ≤ φ a u) ∧
      (u ∈ Uplus a ↔ u=1 ∨ (k a:WithTop ℝ) < φ a u)) →
    (∀ a, (I : Set G) = {g | ∃ u ∈ U a, ∃ h ∈ H, ∃ v ∈ V a, g=u*h*v}) →
    (∀ a, V a ≤ I ∧
      (∀ v ∈ V a, (s a).val⁻¹*v*(s a).val ∈ I) ∧
      (∀ u ∈ Uplus a, (s a).val⁻¹*u*(s a).val ∈ I) ∧
      ∀ v ∈ Opp a, (s a).val⁻¹*v*(s a).val ∈ I) →
    (∀ n a, (pos n a → ∀ u ∈ U a, n.val*u*n.val⁻¹ ∈ I) ∧
      (¬pos n a → ∀ v ∈ Opp a, n.val*v*n.val⁻¹ ∈ I)) →
    (∀ a u, u ∈ U a → φ a u=(k a:WithTop ℝ) →
      ∃ v ∈ Opp a, ∃ w ∈ Opp a, ∃ m : N,
        m.val=v*u*w ∧ ν m=ν (s a) ∧ δ m.val=1) →
    (∀ n ∈ room, n.val ∈ Subgroup.normalizer (I : Set G)) →
    Subgroup.closure ((I : Set G) ∪ Set.range (fun a => (s a).val) ∪
      (N.subtype '' (room : Set N))) = ⊤ →
    (1:N) ∈ R →
    (∀ n : N, ∃ r ∈ R, ∃ t : T, ∃ h ∈ H, n.val=t.val.val*r.val*h) →
    (∀ x : X, ∃ n : N, ∃ c ∈ C, x=n • c) →
    (∀ a, (s a).val^2 ∈ H ∧ (s a).val^2 ∈ I ∧
      ∃ E : Finset G, 1 ∈ E ∧
        (∀ u ∈ E, u ∈ U a ∧ (u≠1 → φ a u=(k a:WithTop ℝ))) ∧
        (∀ g, g ∈ dc (s a) ↔ ∃ u ∈ E, ∃ b ∈ I, g=u*(s a).val*b) ∧
        ∀ u ∈ E, ∀ v ∈ E, u≠v → (u*(s a).val)⁻¹*(v*(s a).val) ∉ I) ∧
    (∀ n a u, u ∈ U a → (u=1 ∨ φ a u=(k a:WithTop ℝ)) →
      (pos n a → n.val*u*n.val⁻¹ ∈ I) ∧
      (¬pos n a → u≠1 → ∃ v ∈ Opp a, ∃ w ∈ Opp a, ∃ m : N,
        m.val=v*u*w ∧
        u*(s a).val=v⁻¹*(m.val*(s a).val)*((s a).val⁻¹*w⁻¹*(s a).val) ∧
        ν (m*s a)=1 ∧ δ (m*s a).val=1 ∧
        n.val*v⁻¹*n.val⁻¹ ∈ I ∧ (s a).val⁻¹*w⁻¹*(s a).val ∈ I) ∧
      (u=1 → n.val*u*(s a).val ∈ cover) ∧
      {g | ∃ b ∈ I, ∃ c ∈ I, g=b*n.val*u*(s a).val*c} ⊆ cover) ∧
    cover=Set.univ ∧
    (∀ g : G, ∃ r ∈ R, ∃ t : T, ∃ a ∈ I, ∃ b ∈ I,
      g=a*t.val.val*r.val*b) ∧
    ∀ x : X, ∃ r ∈ R, ∃ t : T, ∃ c ∈ C, x=t.val • (r • c))) := by
  classical
  intro G D P X W _ _ _ _ _ _ _ _ I N H δ ν room T s rev U V Uplus Opp φ k pos _ C R
  intro dc cover ho hc hi hn ker _ fixH hs hu hf fac conjI signs edge normal gen _ decomp orbit
  have walls : (∀ a, (s a).val^2 ∈ H ∧ (s a).val^2 ∈ I ∧
      ∃ E : Finset G, 1 ∈ E ∧
        (∀ u ∈ E, u ∈ U a ∧ (u≠1 → φ a u=(k a:WithTop ℝ))) ∧
        (∀ g, g ∈ dc (s a) ↔ ∃ u ∈ E, ∃ b ∈ I, g=u*(s a).val*b) ∧
        ∀ u ∈ E, ∀ v ∈ E, u≠v → (u*(s a).val)⁻¹*(v*(s a).val) ∉ I) := by
    intro a
    let z := (s a).val
    have sq : z^2 ∈ H := by
      rw [pow_two]
      apply (ker (s a * s a)).2
      exact ⟨by rw [map_mul, (hs a).2.1], by
        change δ ((s a).val * (s a).val) = 1
        rw [map_mul, (hs a).2.2, one_mul]⟩
    refine ⟨sq, hi sq, ?_⟩
    let L := fun u x : G => (u*z)⁻¹ * (x*z) ∈ I
    have refl (x : G) : L x x := by simp [L]
    have symm {x y} (h : L x y) : L y x := by
      unfold L at h ⊢
      simpa using I.inv_mem h
    have trans {x y t} (h : L x y) (j : L y t) : L x t := by
      unfold L at h j ⊢
      simpa only [mul_assoc, mul_inv_cancel_left] using I.mul_mem h j
    let A := fun u : U a => {x : G | L u.val x}
    have sub : (I : Set G) ⊆ ⋃ u, A u := by
      intro x hx
      rw [fac a] at hx
      obtain ⟨u,hu',h,hh,v,hv,rfl⟩ := hx
      refine Set.mem_iUnion.mpr ⟨⟨u,hu'⟩, ?_⟩
      let d : N := ⟨h, hn hh⟩
      have hd := (ker d).1 hh
      have hj : z⁻¹*h*z ∈ I := by
        apply hi
        apply (ker ((s a)⁻¹*d*s a)).2
        constructor
        · simp [hd.1]
        · change δ (z⁻¹*d.val*z) = 1
          simp [hd.2]
      change (u*z)⁻¹ * (u*h*v*z) ∈ I
      have hprod := I.mul_mem hj ((conjI a).2.1 v hv)
      dsimp [z] at hprod ⊢
      convert hprod using 1 <;> group
    obtain ⟨F,hF⟩ := hc.elim_finite_subcover A
      (fun u => ho.preimage (show Continuous (fun x : G => (u.val*z)⁻¹*(x*z)) by fun_prop)) sub
    have build (B : Finset (U a)) : ∃ E : Finset G, 1 ∈ E ∧
        (∀ u ∈ E, u ∈ U a ∧ (u ≠ 1 → φ a u = (k a : WithTop ℝ))) ∧
        (∀ u ∈ E, ∀ v ∈ E, u ≠ v → ¬ L u v) ∧
        ∀ x ∈ B, ∃ u ∈ E, L u x.val := by
      induction B using Finset.induction_on with
      | empty =>
        refine ⟨{1}, by simp, ?_, ?_, by simp⟩
        · simp
        · simp
      | @insert x B _ ih =>
        obtain ⟨E,e,p,q,r⟩ := ih
        by_cases hit : ∃ u ∈ E, L u x.val
        · refine ⟨E,e,p,q,fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hit
          · exact r y hy
        have low : x.val ∉ Uplus a := by
          intro hx
          apply hit
          refine ⟨1,e,?_⟩
          change (1*z)⁻¹*(x.val*z) ∈ I
          rw [one_mul, ← mul_assoc]
          exact (conjI a).2.2.1 _ hx
        refine ⟨insert x.val E, Finset.mem_insert_of_mem e, ?_, ?_, ?_⟩
        · intro u h
          rcases Finset.mem_insert.mp h with rfl | h
          · exact ⟨x.property, fun _ => le_antisymm
              (le_of_not_gt fun gt => low ((hf a _ x.property).2.mpr (.inr gt)))
              (hf a _ x.property).1⟩
          · exact p u h
        · intro u h v j ne l
          rcases Finset.mem_insert.mp h with h | h <;>
            rcases Finset.mem_insert.mp j with j | j
          · exact ne (h.trans j.symm)
          · subst u
            exact hit ⟨v,j,symm l⟩
          · subst v
            exact hit ⟨u,h,l⟩
          · exact q u h v j ne l
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact ⟨_, Finset.mem_insert_self .., refl _⟩
          obtain ⟨u,h,l⟩ := r y hy
          exact ⟨u,Finset.mem_insert_of_mem h,l⟩
    obtain ⟨E,e,p,q,r⟩ := build F
    refine ⟨E,e,p,?_,q⟩
    intro g
    constructor
    · rintro ⟨x,hx,b,hb,rfl⟩
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hF hx)
      obtain ⟨j,l⟩ := Set.mem_iUnion.mp hy
      obtain ⟨u,h,t⟩ := r y j
      refine ⟨u,h,_,I.mul_mem (trans t (show L y.val x from l)) hb,?_⟩
      dsimp [z]
      group
    · rintro ⟨u,h,b,hb,rfl⟩
      exact ⟨u,(hu a).1 (p u h).1,b,hb,rfl⟩
  have products : (∀ n a u, u ∈ U a → (u=1 ∨ φ a u=(k a:WithTop ℝ)) →
      (pos n a → n.val*u*n.val⁻¹ ∈ I) ∧
      (¬pos n a → u≠1 → ∃ v ∈ Opp a, ∃ w ∈ Opp a, ∃ m : N,
        m.val=v*u*w ∧
        u*(s a).val=v⁻¹*(m.val*(s a).val)*((s a).val⁻¹*w⁻¹*(s a).val) ∧
        ν (m*s a)=1 ∧ δ (m*s a).val=1 ∧
        n.val*v⁻¹*n.val⁻¹ ∈ I ∧ (s a).val⁻¹*w⁻¹*(s a).val ∈ I) ∧
      (u=1 → n.val*u*(s a).val ∈ cover) ∧
      {g | ∃ b ∈ I, ∃ c ∈ I, g=b*n.val*u*(s a).val*c} ⊆ cover) := by
    intro n a u h level
    have neg : (¬pos n a → u≠1 → ∃ v ∈ Opp a, ∃ w ∈ Opp a, ∃ m : N,
        m.val=v*u*w ∧
        u*(s a).val=v⁻¹*(m.val*(s a).val)*((s a).val⁻¹*w⁻¹*(s a).val) ∧
        ν (m*s a)=1 ∧ δ (m*s a).val=1 ∧
        n.val*v⁻¹*n.val⁻¹ ∈ I ∧ (s a).val⁻¹*w⁻¹*(s a).val ∈ I) := by
      intro np ne
      obtain ⟨v,hv,w,hw,m,hm,mν,mδ⟩ := edge a u h (level.resolve_left ne)
      refine ⟨v,hv,w,hw,m,hm,?_,?_,?_,
        (signs n a).2 np _ ((Opp a).inv_mem hv),
        (conjI a).2.2.2 _ ((Opp a).inv_mem hw)⟩
      · rw [hm]
        group
      · rw [map_mul,mν,(hs a).2.1]
      · change δ (m.val*(s a).val) = 1
        rw [map_mul,mδ,(hs a).2.2,one_mul]
    refine ⟨fun hp => (signs n a).1 hp u h,neg,?_,?_⟩
    · intro eq
      exact ⟨n*s a,1,I.one_mem,1,I.one_mem,by simp [eq]⟩
    · rintro g ⟨b,hb,c,hc',rfl⟩
      by_cases eq : u = 1
      · exact ⟨n*s a,b,hb,c,hc',by simp [eq,mul_assoc]⟩
      by_cases hp : pos n a
      · refine ⟨n*s a,_,I.mul_mem hb ((signs n a).1 hp u h),c,hc',?_⟩
        simp [mul_assoc]
      obtain ⟨v,_,w,_,m,_,idn,mν,mδ,hv,hw⟩ := neg hp eq
      have hm : m.val*(s a).val ∈ I := hi ((ker (m*s a)).2 ⟨mν,mδ⟩)
      refine ⟨n,_,I.mul_mem hb hv,_,I.mul_mem hm (I.mul_mem hw hc'),?_⟩
      rw [mul_assoc (b*n.val) u, idn]
      group
  have total (g : G) : g ∈ cover := by
      let S := (I : Set G) ∪ Set.range (fun a => (s a).val) ∪
        (N.subtype '' (room : Set N))
      have step (x y : G) (hy : y ∈ S) (hx : x ∈ cover) : x*y ∈ cover := by
        obtain ⟨n,b,hb,c,hc',rfl⟩ := hx
        rcases hy with (hy | ⟨a,rfl⟩) | ⟨d,hd,rfl⟩
        · exact ⟨n,b,hb,_,I.mul_mem hc' hy,by rw [mul_assoc]⟩
        · obtain ⟨E,_,p,q,_⟩ := (walls a).2.2
          obtain ⟨u,h,t,ht,eq⟩ := (q (c*(s a).val)).mp
            ⟨c,hc',1,I.one_mem,by rw [mul_one]⟩
          have lev : u = 1 ∨ φ a u = (k a : WithTop ℝ) :=
            or_iff_not_imp_left.mpr (p u h).2
          apply (products n a u (p u h).1 lev).2.2.2
          refine ⟨b,hb,t,ht,?_⟩
          rw [mul_assoc (b*n.val),eq]
          simp only [mul_assoc]
        · have inv := (Subgroup.normalizer (I : Set G)).inv_mem (normal d hd)
          have j : d.val⁻¹*c*d.val ∈ I := by
            simpa using ((Subgroup.mem_set_normalizer_iff.mp inv) c).mp hc'
          refine ⟨n*d,b,hb,_,j,?_⟩
          change b*n.val*c*d.val = b*(n.val*d.val)*(d.val⁻¹*c*d.val)
          group
      have hg : g ∈ Subgroup.closure S := by rw [show Subgroup.closure S = ⊤ from gen]; trivial
      refine Subgroup.closure_induction_right (p := fun x _ => x ∈ cover)
        ⟨1,1,I.one_mem,1,I.one_mem,by simp⟩ (fun x _ y hy hx => step x y hy hx) ?_ hg
      intro x _ y hy hx
      refine step x _ ?_ hx
      rcases hy with (hy | ⟨a,rfl⟩) | ⟨d,hd,rfl⟩
      · exact Or.inl (Or.inl (I.inv_mem hy))
      · exact Or.inl (Or.inr ⟨rev a,congrArg (fun d : N => d.val) (hs a).1⟩)
      · exact Or.inr ⟨d⁻¹,room.inv_mem hd,rfl⟩
  refine ⟨walls,products,?_,?_,?_⟩
  · exact Set.eq_univ_of_forall total
  · intro g
    obtain ⟨n,a,ha,b,hb,eq⟩ := total g
    obtain ⟨r,hr,t,h,hh,j⟩ := decomp n
    refine ⟨r,hr,t,a,ha,_,I.mul_mem (hi hh) hb,?_⟩
    rw [eq,j]
    simp only [mul_assoc]
  · intro x
    obtain ⟨n,c,hc',eq⟩ := orbit x
    obtain ⟨r,hr,t,h,hh,j⟩ := decomp n
    let d : N := ⟨h,hn hh⟩
    have e : n = t.val*r*d := Subtype.ext j
    exact ⟨r,hr,t,c,hc',by rw [eq,e,mul_smul,fixH d hh,mul_smul]⟩
