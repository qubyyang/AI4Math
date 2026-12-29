import Mathlib

theorem Conjectures.LanglandsBridges.DualNumberPoleObstruction : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
      (P Q u : k → k),
      (∀ r t : k, u (t ^ 6 * r) = t ^ 4 * u r) →
      (∀ r : k, (u r) ^ 3 + P r * u r + Q r = 0 ∧ 3 * (u r) ^ 2 + P r = 0) →
      (∀ r : k, P r = 0 ∧ Q r = 0 ∧ u r = 0 ∧
        (∀ y : k, 3 * y ^ 2 + P r = 0 → y = u r)) ∧
      ∀ (w m : ℕ), 0 < w → 0 < m →
      ∀ (F : Type) [Field F] [Algebra k F] (O : Subalgebra k F)
        (t : F) (κ : k) (A7 A11 : Submodule k (Fin m → F)),
        t ∈ O → t ≠ 0 → t⁻¹ ∉ O → κ ≠ 0 →
        let reg : Submodule k (Fin m → F) :=
          Submodule.pi Set.univ (fun _ => O.toSubmodule)
        let L7 := A7 ⊔ reg
        let L11 := A11 ⊔ reg
        let pole := fun z : Fin m → k => fun i => algebraMap k F (z i) / t
        (∀ a ∈ A7, ∀ i : Fin m, t * a i ∈ O →
          (∀ j, j ≠ i → a j ∈ O) → a i ∈ O) →
        Module.Finite k ((Fin m → F) ⧸ L11) →
        2 * Module.finrank k ((Fin m → F) ⧸ L11) = 23 * w →
        ∀ (ι : Type) [Fintype ι] (j : ι),
          let V := ι → F
          ∀ (Z : Fin m → F → Module.End F V) (v b : Fin m → V)
            (U : Submodule k (Fin m → V)),
            (∀ i x, Z i 0 x = x) →
            (∀ i a h x, Z i (a + h) x = Z i a (Z i h x)) →
            (∀ i l, v i l ∈ O ∧ b i l ∈ O) →
            (∀ i, v i j = 0 ∧ b i j = 1) →
            (∀ i a, Z i a (v i) = v i + (a * algebraMap k F κ) • b i) →
            (∀ i a, Z i a (b i) = b i) →
            (∀ X ∈ U, ∀ i a, Z i a (X i) j = 0) →
            let mul := fun (i : Fin m) (x y : F × V) =>
              (x.1 + y.1, x.2 + Z i x.1 y.2)
            let finite := fun z : Fin m → k => ∀ i, z i ≠ 0
            let iso := fun z l z' l' : Fin m → k =>
              ∃ h ∈ A11, ∃ a ∈ A7, ∃ X ∈ U, ∀ i : Fin m,
                let p := (-pole z' i, (0 : V))
                let q := ((0 : F), -(algebraMap k F (l' i)) • v i)
                let g := (h i, X i + a i • b i)
                let r := ((0 : F), algebraMap k F (l i) • v i)
                let s := (pole z i, (0 : V))
                let y := mul i p (mul i q (mul i g (mul i r s)))
                y.1 ∈ O ∧ ∀ u : ι, y.2 u ∈ O
            (∀ z l z' l' : Fin m → k, finite z → finite z' →
              (iso z l z' l' ↔ pole (z' - z) ∈ L11 ∧ pole (z' * l' - z * l) ∈ L7)) ∧
            (24 * w < m → ∃ z z' l : Fin m → k, finite z ∧ finite z' ∧ z ≠ z' ∧
              pole (z' - z) ∈ L11 ∧ pole (z' * l - z * l) ∉ L7 ∧ ¬iso z l z' l)) := by
  classical
  intro k _ _ _ P Q u weight singular
  constructor
  · intro r
    have three : (3 : k) = 1 := by linear_combination CharP.cast_eq_zero k 2
    letI : NeZero ((3 : ℕ) : k) := ⟨by simp [three]⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 3
    have h6 := (hζ.pow_eq_one_iff_dvd 6).2 (by decide)
    have h4 : ζ ^ 4 ≠ 1 := mt (hζ.pow_eq_one_iff_dvd 4).1 (by decide)
    have he := weight r ζ
    rw [h6, one_mul] at he
    have hu : u r = 0 := by
      by_contra hn
      exact h4 (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))
    obtain ⟨hq, hp⟩ := singular r
    simp [hu] at hq hp
    refine ⟨hp, hq, hu, ?_⟩
    simp [hp, hu, three]
  intro w m hw hm F _ _ O t κ A7 A11 ht ht0 hinv hk reg L7 L11 pole
    singlePole hfin hdim ι _ j V Z v b U hzero _ hreg hj hv hb hU mul finite iso
  letI : Module.Finite k ((Fin m → F) ⧸ L11) := hfin
  have regular (x : Fin m → F) : x ∈ reg ↔ ∀ i, x i ∈ O := by
    rw [show reg = Submodule.pi Set.univ (fun _ : Fin m => O.toSubmodule) from rfl,
      Submodule.mem_pi]
    simp
  have split (A : Submodule k (Fin m → F)) (d : Fin m → F) :
      d ∈ A ⊔ reg ↔ ∃ h ∈ A, ∀ i, h i - d i ∈ O := by
    constructor
    · intro hd
      obtain ⟨h, hh, e, he, rfl⟩ := Submodule.mem_sup.mp hd
      refine ⟨h, hh, fun i => ?_⟩
      simpa using O.neg_mem ((regular e).mp he i)
    · rintro ⟨h, hh, he⟩
      refine Submodule.mem_sup.mpr ⟨h, hh, d - h, (regular _).mpr ?_, by abel⟩
      intro i
      simpa using O.neg_mem (he i)
  have criterion (z l z' l' : Fin m → k) :
      iso z l z' l' ↔ pole (z' - z) ∈ L11 ∧ pole (z' * l' - z * l) ∈ L7 := by
    let D := pole (z' - z)
    let E := pole (z' * l' - z * l)
    let C := (-κ) • E
    have hc : E ∈ L7 ↔ C ∈ L7 := (L7.smul_mem_iff (neg_ne_zero.mpr hk)).symm
    let Y := fun (h a : Fin m → F) (X : Fin m → V) (i : Fin m) =>
      mul i (-pole z' i, 0) (mul i (0, -(algebraMap k F (l' i)) • v i)
        (mul i (h i, X i + a i • b i)
          (mul i (0, algebraMap k F (l i) • v i) (pole z i, 0))))
    have fst (h a : Fin m → F) (X : Fin m → V) (i : Fin m) :
        (Y h a X i).1 = h i - D i := by
      simp only [Y, mul, D, pole, Pi.sub_apply, map_sub]
      ring
    have vec (h a : Fin m → F) (X : Fin m → V) (i : Fin m) :
        (Y h a X i).2 =
          (-algebraMap k F (l' i)) • (v i + (-pole z' i * algebraMap k F κ) • b i) +
          ((Z i (-pole z' i) (X i) + a i • b i) +
            algebraMap k F (l i) • ((v i + (-pole z' i * algebraMap k F κ) • b i) +
              (h i * algebraMap k F κ) • b i)) := by
      simp only [Y, mul, hzero, add_zero, zero_add, map_add, LinearMap.map_smul, hv, hb]
    have snd (h a : Fin m → F) (X : Fin m → V) (i : Fin m) (s : ι) :
        (Y h a X i).2 s = Z i (-pole z' i) (X i) s +
          (algebraMap k F (l i) - algebraMap k F (l' i)) * v i s +
          ((a i - C i) + (h i - D i) * algebraMap k F (l i) * algebraMap k F κ) * b i s := by
      have ci : C i = algebraMap k F (-κ) * E i := Algebra.smul_def (-κ) (E i)
      rw [vec, ci]
      simp only [V, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D, E, pole,
        Pi.sub_apply, Pi.mul_apply, map_neg, map_sub, map_mul]
      ring
    change (∃ h ∈ A11, ∃ a ∈ A7, ∃ X ∈ U, ∀ i,
      (Y h a X i).1 ∈ O ∧ ∀ s, (Y h a X i).2 s ∈ O) ↔ D ∈ L11 ∧ E ∈ L7
    rw [hc, split A11 D, split A7 C]
    constructor
    · rintro ⟨h, hh, a, ha, X, hx, hy⟩
      have hr (i : Fin m) : h i - D i ∈ O := (fst h a X i) ▸ (hy i).1
      refine ⟨⟨h, hh, hr⟩, a, ha, fun i => ?_⟩
      have hyj := (hy i).2 j
      rw [snd, hU X hx i, (hj i).1, (hj i).2, mul_zero, mul_one, zero_add, zero_add] at hyj
      simpa using O.sub_mem hyj
        (O.mul_mem (O.mul_mem (hr i) (O.algebraMap_mem (l i))) (O.algebraMap_mem κ))
    · rintro ⟨⟨h, hh, hr⟩, a, ha, har⟩
      refine ⟨h, hh, a, ha, 0, U.zero_mem, fun i => ?_⟩
      rw [fst]
      refine ⟨hr i, fun s => ?_⟩
      rw [snd, Pi.zero_apply, map_zero, Pi.zero_apply, zero_add]
      exact O.add_mem
        (O.mul_mem (O.sub_mem (O.algebraMap_mem _) (O.algebraMap_mem _)) (hreg i s).1)
        (O.mul_mem (O.add_mem (har i)
          (O.mul_mem (O.mul_mem (hr i) (O.algebraMap_mem _)) (O.algebraMap_mem _))) (hreg i s).2)
  refine ⟨fun z l z' l' _ _ => criterion z l z' l', ?_⟩
  intro bound
  let p : (Fin m → k) →ₗ[k] (Fin m → F) :=
    { toFun := pole
      map_add' := by
        intro x y
        ext i
        simp [pole, add_div]
      map_smul' := by
        intro c x
        ext i
        simp [pole, Algebra.smul_def, mul_div_assoc] }
  let f := L11.mkQ.comp p
  have existsD : ∃ d, f d = 0 ∧ d ≠ 0 := by
    by_contra! hn
    have inj : Function.Injective f := by
      intro x y he
      exact sub_eq_zero.mp (hn (x - y) (by rw [map_sub, he, sub_self]))
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi, Fintype.card_fin] at le
    omega
  obtain ⟨d, hd, hne⟩ := existsD
  have hd11 : pole d ∈ L11 := by
    have hker : pole d ∈ LinearMap.ker L11.mkQ := LinearMap.mem_ker.mpr hd
    rw [Submodule.ker_mkQ] at hker
    exact hker
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (insert (0 : k) (Finset.univ.image (fun s => -d s)))
  let z : Fin m → k := fun _ => c
  let z' := z + d
  let l : Fin m → k := fun s => if s = i then (d i)⁻¹ else 0
  have diff : z' - z = d := by dsimp [z']; abel
  have bad : pole (z' * l - z * l) ∉ L7 := by
    rw [← sub_mul, diff]
    intro he
    obtain ⟨a, ha, hr⟩ := (split A7 _).mp he
    have hri : a i - t⁻¹ ∈ O := by simpa [pole, l, hi] using hr i
    have hai := singlePole a ha i (by
      have htai := O.mul_mem ht hri
      rw [mul_sub, mul_inv_cancel₀ ht0] at htai
      simpa using O.add_mem htai O.one_mem)
      (fun s hs => by simpa [pole, l, hs] using hr s)
    exact hinv (by simpa using O.sub_mem hai hri)
  refine ⟨z, z', l, ?_, ?_, ?_, diff.symm ▸ hd11, bad,
    fun he => bad ((criterion z l z' l).mp he).2⟩
  · intro s he
    exact hc (Finset.mem_insert.mpr (Or.inl he))
  · intro s he
    change c + d s = 0 at he
    exact hc (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left he).symm⟩)))
  · intro he
    exact hne (by rw [← diff, he, sub_self])
