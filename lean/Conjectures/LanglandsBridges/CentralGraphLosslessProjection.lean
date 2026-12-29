import Mathlib

theorem Conjectures.LanglandsBridges.CentralGraphLosslessProjection : (by
  classical
  exact
    ∀ (k : Type) [Field k] (g m q a b n z h j l : ℕ),
      let w := 2 * g - 2
      1 < g → 30 * w + q < m → a + 6 * w = m + g - 1 → b + 10 * w = m + g - 1 →
      let V := Fin n → k
      let U := (Fin a → k) × (Fin b → k)
      let Z := Fin z → k
      let B := Fin h → k
      let W := Fin j → k
      let H := Fin l → k
      let S := Fin m → k
      let D := Fin q → k
      ∀ (σ : Z →ₗ[k] B) (δ : Z →ₗ[k] W) (r : B →ₗ[k] H) (s : W →ₗ[k] H)
        (i : (S × D) →ₗ[k] Z) (u : D →ₗ[k] B) (v : S →ₗ[k] W),
        Function.Surjective σ → Function.Injective u → Function.Injective v →
        r.comp σ = s.comp δ → LinearMap.ker (r.comp σ) = LinearMap.range i →
        (∀ x y, σ (i (x,y)) = u y ∧ δ (i (x,y)) = v x) →
        let K := LinearMap.ker σ
        let J := LinearMap.ker δ
        Module.finrank k ↥K = m ∧ Module.finrank k ↥J = q ∧ K ⊓ J = ⊥ ∧
        Module.finrank k (U × ↥K) + 15 * w = 3 * m ∧
        ∀ (p : V →ₗ[k] U) (F : U → V) (G : U → B),
          (∀ x, p (F x) = x) → F 0 = 0 → G 0 = 0 →
          let graph := fun (x : V) (d : Z) => x = F (p x) ∧ σ d = G (p x)
          (∀ e : Z →ₗ[k] ↥K, (∀ x : ↥K, e x.val = x) →
            ∃ t : B →ₗ[k] Z, (∀ y, σ (t y) = y ∧ e (t y) = 0) ∧
              (∀ x : U, ∀ y : ↥K, graph (F x) (y.val + t (G x)) ∧
                p (F x) = x ∧ e (y.val + t (G x)) = y) ∧
              (∀ x d, graph x d → d = (e d).val + t (G (p x))) ∧
              (∀ x d, graph x d → ((p x = 0 ∧ e d = 0) ↔ x = 0 ∧ d = 0))) ∧
          ∀ (c : ℕ) (Q : Z →ₗ[k] (Fin c → k)), LinearMap.ker Q ⊓ K = ⊥ →
            ∃ (A : (Fin c → k) →ₗ[k] Z) (T : B →ₗ[k] Z),
              (∀ d, A (Q d) + T (σ d) = d) ∧
              ∀ (x : U) (y : Fin c → k),
                let d := A y + T (G x)
                ((∃ z : V × Z, graph z.1 z.2 ∧ p z.1 = x ∧ Q z.2 = y) ↔
                  Q d = y ∧ σ d = G x) ∧
                ∀ z : V × Z, graph z.1 z.2 → p z.1 = x → Q z.2 = y → z = (F x,d)) := by
  classical
  intro k _ g m q a b n z h j l w hg hm ha hb V U Z B W H S D
  intro σ δ r s i u v hσ hu hv comm boundary sides K J
  let L := i.comp (LinearMap.inl k S D)
  let R := i.comp (LinearMap.inr k S D)
  have left (x : S) : δ (L x) = v x := (sides x 0).2
  have right (y : D) : σ (R y) = u y := (sides 0 y).1
  have injL : Function.Injective L := by
    intro x y eq
    apply hv
    rw [← left, ← left, eq]
  have injR : Function.Injective R := by
    intro x y eq
    apply hu
    rw [← right, ← right, eq]
  have hK : K = LinearMap.range L := by
    ext d
    constructor
    · intro hd
      change σ d = 0 at hd
      have hi : d ∈ LinearMap.range i := by
        rw [← boundary, LinearMap.mem_ker, LinearMap.comp_apply, hd, map_zero]
      obtain ⟨⟨x,y⟩, rfl⟩ := hi
      rw [(sides x y).1] at hd
      have hy : y = 0 := hu (hd.trans (map_zero u).symm)
      subst y
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact (sides x 0).1.trans (map_zero u)
  have hJ : J = LinearMap.range R := by
    ext d
    constructor
    · intro hd
      change δ d = 0 at hd
      have hi : d ∈ LinearMap.range i := by
        rw [← boundary, comm, LinearMap.mem_ker, LinearMap.comp_apply, hd, map_zero]
      obtain ⟨⟨x,y⟩, rfl⟩ := hi
      rw [(sides x y).2] at hd
      have hx : x = 0 := hv (hd.trans (map_zero v).symm)
      subst x
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact (sides 0 y).2.trans (map_zero v)
  have dimK : Module.finrank k ↥K = m := by
    rw [hK, LinearMap.finrank_range_of_inj injL]
    simp [S, Module.finrank_pi]
  refine ⟨dimK, ?_, ?_, ?_, ?_⟩
  · rw [hJ, LinearMap.finrank_range_of_inj injR]
    simp [D, Module.finrank_pi]
  · apply eq_bot_iff.mpr
    intro d hd
    obtain ⟨hk, hj⟩ := hd
    rw [hK] at hk
    obtain ⟨x, rfl⟩ := hk
    change δ (L x) = 0 at hj
    rw [left] at hj
    have hx : x = 0 := hv (hj.trans (map_zero v).symm)
    change L x = 0
    rw [hx, map_zero]
  · rw [Module.finrank_prod, dimK]
    unfold U
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin]
    omega
  intro p F G hp hF hG graph
  constructor
  · intro e he
    obtain ⟨f, hf⟩ := σ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hσ)
    have sectionEq : ∀ y, σ (f y) = y := LinearMap.ext_iff.mp hf
    let t := f - K.subtype.comp (e.comp f)
    have ht (y : B) : σ (t y) = y ∧ e (t y) = 0 := by
      change σ (f y - (e (f y)).val) = y ∧ e (f y - (e (f y)).val) = 0
      have hk : σ (e (f y)).val = 0 := (e (f y)).property
      rw [map_sub, sectionEq, hk, sub_zero, map_sub, he, sub_self]
      exact ⟨rfl, rfl⟩
    have recover (x : V) (d : Z) (hd : graph x d) :
        d = (e d).val + t (G (p x)) := by
      let y := G (p x)
      have hk : d - t y ∈ K := by
        change σ (d - t y) = 0
        rw [map_sub, (ht y).1, hd.2]
        exact sub_self y
      have eq : e d = (⟨d - t y, hk⟩ : ↥K) := by
        have h := he ⟨d - t y, hk⟩
        change e (d - t y) = _ at h
        rwa [map_sub, (ht y).2, sub_zero] at h
      exact (sub_eq_iff_eq_add.mp (congrArg Subtype.val eq.symm))
    refine ⟨t, ht, ?_, recover, ?_⟩
    · intro x y
      have hy : σ y.val = 0 := y.property
      simp only [graph, hp, map_add, hy, zero_add, he, (ht (G x)).1,
        (ht (G x)).2, add_zero, and_self]
    · intro x d hd
      constructor
      · rintro ⟨hx, heq⟩
        constructor
        · rw [hd.1, hx, hF]
        · calc
            d = (e d).val + t (G (p x)) := recover x d hd
            _ = 0 := by simp [heq, hx, hG]
      · rintro ⟨rfl, rfl⟩
        exact ⟨map_zero p, map_zero e⟩
  · intro c Q hQ
    have hk : LinearMap.ker (Q.prod σ) = ⊥ := by
      rw [LinearMap.ker_prod]
      exact hQ
    obtain ⟨f, hf⟩ := (Q.prod σ).exists_leftInverse_of_injective hk
    let A := f.comp (LinearMap.inl k (Fin c → k) B)
    let T := f.comp (LinearMap.inr k (Fin c → k) B)
    have splitEq (d : Z) : A (Q d) + T (σ d) = d := by
      change f (Q d, 0) + f (0, σ d) = d
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact LinearMap.ext_iff.mp hf d
    refine ⟨A, T, splitEq, ?_⟩
    intro x y d
    have unique (z : V × Z) (hz : graph z.1 z.2) (hx : p z.1 = x)
        (hy : Q z.2 = y) : z = (F x, d) := by
      apply Prod.ext
      · exact hz.1.trans (congrArg F hx)
      · change z.2 = A y + T (G x)
        exact (splitEq z.2).symm.trans (by rw [hy, hz.2, hx])
    refine ⟨⟨?_, ?_⟩, unique⟩
    · rintro ⟨z, hz, hx, hy⟩
      have eq : z.2 = d := congrArg Prod.snd (unique z hz hx hy)
      rw [← eq, hy, hz.2, hx]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hy, hs⟩
      refine ⟨(F x, d), ?_, hp x, hy⟩
      change F x = F (p (F x)) ∧ σ d = G (p (F x))
      rw [hp]
      exact ⟨rfl, hs⟩
