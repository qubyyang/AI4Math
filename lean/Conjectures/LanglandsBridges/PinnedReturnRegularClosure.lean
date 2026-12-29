import Mathlib

theorem Conjectures.LanglandsBridges.PinnedReturnRegularClosure : (by
  classical
  exact
    ∀ (k I Z J : Type*) [Field k] [CharZero k] [Group Z] [Fintype Z]
      (X : I → Type*) [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
      (n : J → ℕ) (R : ∀ l, Z →* Matrix (Fin (n l)) (Fin (n l)) k)
      (A : ∀ i j, Submodule k (X i →ₗ[k] X j))
      (mu : ∀ i j, (X i →ₗ[k] X j) →ₗ[k] k)
      (H : ∀ i j, (X i →ₗ[k] X j) → ∀ l, Fin (n l) → Fin (n l) → (X i →ₗ[k] X j))
      (eta : I → Z ≃* Z) (U : ∀ i, Z →* (X i ≃ₗ[k] X i)),
      let deg := fun i j (z : Z) (f : X i →ₗ[k] X j) =>
        f ∈ A i j ∧ ∀ l a b, H i j f l a b = R l z a b • f
      let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
      let fixed := fun i m (W : Z → M m) (x : Fin m → X i) =>
        ∀ z a, (∑ b, W z a b • U i z (x b)) = x a
      let legs := fun i m (W : Z → M m) (l : J) (x : Fin (n l) → Fin m → X i) =>
        ∀ z a c, (∑ b, ∑ d, (R l (eta i z) a b * W z c d) • U i z (x b d)) = x a c
      (∀ i, deg i i 1 LinearMap.id ∧ mu i i LinearMap.id = 1) →
      (∀ i j (f : X i →ₗ[k] X j), f ∈ A i j → ∀ (s : k) l a b,
        H i j (s • f) l a b = s • H i j f l a b) →
      (∀ i j h (f : X i →ₗ[k] X j) (g : X j →ₗ[k] X h), f ∈ A i j → g ∈ A j h →
        g.comp f ∈ A i h ∧ mu i h (g.comp f) = mu j h g * mu i j f ∧
        ∀ l a b, H i h (g.comp f) l a b =
          ∑ c, (H j h g l a c).comp (H i j f l c b)) →
      (∀ i j (s : k), ∃! f : X i →ₗ[k] X j, deg i j 1 f ∧ mu i j f = s) →
      (∀ i z, deg i i (eta i z) (U i z).toLinearMap ∧ mu i i (U i z).toLinearMap = 1) →
      ∀ i j,
        let alpha := (eta j).trans (eta i).symm
        ∃ r : X i ≃ₗ[k] X j, deg i j 1 r.toLinearMap ∧ mu i j r.toLinearMap = 1 ∧
          (∀ s : X i ≃ₗ[k] X j, deg i j 1 s.toLinearMap →
            ∃! c : k, c ≠ 0 ∧ s.toLinearMap = c • r.toLinearMap) ∧
          (∀ z x, r (U i z x) = U j (alpha.symm z) (r x)) ∧
          (∀ m (W : Z →* M m),
            (∀ x, (fixed i m W x ↔ fixed j m (fun z => W (alpha z)) (fun a => r (x a)))) ∧
            (∀ l x, (legs i m W l x ↔
              legs j m (fun z => W (alpha z)) l (fun a c => r (x a c))) ∧
              ∀ a c, (∑ b, H i j r.toLinearMap l a b (x b c)) = r (x a c)) ∧
            (∀ m' (W' : Z →* M m') (C : Matrix (Fin m') (Fin m) k),
              (∀ z, C * W z = W' z * C) → ∀ x, fixed i m W x →
              fixed j m' (fun z => W' (alpha z)) (fun a => r (∑ b, C a b • x b)) ∧
              ∀ a, r (∑ b, C a b • x b) = ∑ b, C a b • r (x b))) ∧
          (∀ a (f : Z → X a), ((∀ y z, f (y * z) = U a y (f z)) ↔
            ∀ z, f z = U a z (f 1))) ∧
          (∀ x t, r (U i (alpha t) x) = U j t (r x))) := by
  classical
  intro k I Z J _ _ _ _ X _ _ n R A mu H eta U deg M fixed legs
  intro hid hscale hcomp line act i j alpha
  have compose {a b d : I} {u v : Z} {p : X a →ₗ[k] X b} {q : X b →ₗ[k] X d}
      (hp : deg a b u p ∧ mu a b p = 1) (hq : deg b d v q ∧ mu b d q = 1) :
      deg a d (v * u) (q.comp p) ∧ mu a d (q.comp p) = 1 := by
    obtain ⟨hm, he, hh⟩ := hcomp a b d p q hp.1.1 hq.1.1
    refine ⟨⟨hm, ?_⟩, by rw [he, hp.2, hq.2, one_mul]⟩
    intro l s t
    rw [hh, map_mul, Matrix.mul_apply, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro c _
    rw [hq.1.2, hp.1.2, LinearMap.smul_comp, LinearMap.comp_smul, mul_smul]
  obtain ⟨f, hf, uniq⟩ := line i j 1
  obtain ⟨g, hg, _⟩ := line j i 1
  have fg : f.comp g = LinearMap.id := by
    apply (line j j 1).unique _ (hid j)
    simpa only [one_mul] using compose hg hf
  have gf : g.comp f = LinearMap.id := by
    apply (line i i 1).unique _ (hid i)
    simpa only [one_mul] using compose hf hg
  let r : X i ≃ₗ[k] X j := LinearEquiv.ofLinearMap f g fg gf
  have align (t : Z) : eta i (alpha t) = eta j t :=
    (eta i).apply_symm_apply _
  have inter (t : Z) (x : X i) : r (U i (alpha t) x) = U j t (r x) := by
    have h := compose (compose (act i (alpha t)) hf) (act j t⁻¹)
    rw [one_mul, align, map_inv, inv_mul_cancel] at h
    have e := LinearMap.congr_fun (uniq _ h) x
    change U j t⁻¹ (r (U i (alpha t) x)) = r x at e
    rw [← e, map_inv]
    exact ((U j t).apply_symm_apply (r (U i (alpha t) x))).symm
  have transport (m : ℕ) (W : Z →* M m) (x : Fin m → X i) :
      fixed i m W x ↔ fixed j m (fun z => W (alpha z)) (fun a => r (x a)) := by
    constructor
    · intro hx t a
      simpa only [map_sum, map_smul, inter] using congrArg r (hx (alpha t) a)
    · intro hx z a
      obtain ⟨t, rfl⟩ := alpha.surjective z
      apply r.injective
      simpa only [map_sum, map_smul, inter] using hx t a
  refine ⟨r, hf.1, hf.2, ?_, ?_, ?_, ?_, fun x t => inter t x⟩
  · intro s hs
    let c := mu i j s.toLinearMap
    have norm (d : k) : mu i j (d • f) = d := by
      rw [map_smul, hf.2, smul_eq_mul, mul_one]
    have eq : s.toLinearMap = c • f := by
      apply (line i j c).unique ⟨hs, rfl⟩
      refine ⟨⟨(A i j).smul_mem c hf.1.1, ?_⟩, norm c⟩
      intro l a b
      rw [hscale i j f hf.1.1, hf.1.2, smul_comm]
    refine ⟨c, ⟨?_, eq⟩, ?_⟩
    · intro hc
      rw [hc, zero_smul] at eq
      have hz : f = 0 := by
        ext x
        obtain ⟨y, hy⟩ := s.surjective (f x)
        exact hy.symm.trans (LinearMap.congr_fun eq y)
      have bad := hf.2
      rw [hz, map_zero] at bad
      exact zero_ne_one bad
    · intro d hd
      exact (norm d).symm.trans (congrArg (mu i j) hd.2.symm)
  · intro z x
    simpa only [alpha.apply_symm_apply] using inter (alpha.symm z) x
  · intro m W
    refine ⟨transport m W, ?_, ?_⟩
    · intro l x
      constructor
      · constructor
        · intro hx t a c
          simpa only [map_sum, map_smul, inter, align] using congrArg r (hx (alpha t) a c)
        · intro hx z a c
          obtain ⟨t, rfl⟩ := alpha.surjective z
          apply r.injective
          simpa only [map_sum, map_smul, inter, align] using hx t a c
      · intro a c
        change (∑ b, H i j f l a b (x b c)) = f (x a c)
        rw [Finset.sum_eq_single a]
        · rw [hf.1.2 l a a, map_one, Matrix.one_apply_eq, one_smul]
        · intro b _ hba
          simp only [hf.1.2 l a b, map_one, Matrix.one_apply_ne (Ne.symm hba),
            zero_smul, LinearMap.zero_apply]
        · exact fun h => (h (Finset.mem_univ a)).elim
    · intro m' W' C hC x hx
      refine ⟨(transport m' W' (fun a => ∑ b, C a b • x b)).mp ?_,
        fun a => by simp only [map_sum, map_smul]⟩
      intro z a
      have expand {p : ℕ} (D : Matrix (Fin m') (Fin p) k)
          (E : Matrix (Fin p) (Fin m) k) :
          (∑ d, (D * E) a d • U i z (x d)) =
            ∑ b, D a b • (∑ d, E b d • U i z (x d)) := by
        simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
        exact Finset.sum_comm
      calc
        _ = ∑ b, W' z a b • (∑ d, C b d • U i z (x d)) := by
          apply Finset.sum_congr rfl
          intro b _
          simp only [map_sum, map_smul]
        _ = ∑ d, (W' z * C) a d • U i z (x d) := (expand (W' z) C).symm
        _ = ∑ d, (C * W z) a d • U i z (x d) := by rw [hC z]
        _ = ∑ b, C a b • (∑ d, W z b d • U i z (x d)) := expand C (W z)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hx z b]
  · intro a p
    constructor
    · intro h z
      simpa only [mul_one] using h z 1
    · intro h y z
      rw [h (y * z), map_mul, h z]
      rfl
