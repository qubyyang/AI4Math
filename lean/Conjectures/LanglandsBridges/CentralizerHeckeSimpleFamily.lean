import Mathlib

namespace HeckeFamilyProof

variable {k I Z : Type*} [Field k] [Group Z] {d : I → ℕ}

abbrev Mat (k : Type*) (a b : ℕ) := Matrix (Fin a) (Fin b) k
abbrev Blocks (k : Type*) {I : Type*} (d : I → ℕ) := ∀ i, Mat k (d i) (d i)

def Simple {m : ℕ} (W : Z →* Mat k m m) :=
  0 < m ∧ ∀ N : Submodule k (Fin m → k),
    (∀ z x, x ∈ N → (W z).mulVec x ∈ N) → N = ⊥ ∨ N = ⊤

def Inter {m n : ℕ} (W : Z →* Mat k m m) (V : Z →* Mat k n n) (B : Mat k m n) :=
  ∀ z, W z * B = B * V z

theorem iso {m n : ℕ} {W : Z →* Mat k m m} {V : Z →* Mat k n n}
    (hw : Simple W) (hv : Simple V) {B : Mat k m n} (hb : B ≠ 0)
    (h : Inter W V B) :
    m = n ∧ ∃ C : Mat k n m, B * C = 1 ∧ C * B = 1 := by
  let L := Matrix.toLin' B
  have nz : L ≠ 0 := by
    intro hl
    apply hb
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact hl
  have eqn (z : Z) (x : Fin n → k) :
      L ((V z).mulVec x) = (W z).mulVec (L x) := by
    simp only [L, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h z]
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine (hv.2 (LinearMap.ker L) ?_).resolve_right ?_
    · intro z x hx
      change L x = 0 at hx
      change L ((V z).mulVec x) = 0
      rw [eqn, hx, Matrix.mulVec_zero]
    · exact fun ht => nz (LinearMap.ker_eq_top.mp ht)
  have hs : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    refine (hw.2 (LinearMap.range L) ?_).resolve_left ?_
    · rintro z _ ⟨x, rfl⟩
      exact ⟨_, eqn z x⟩
    · exact fun ht => nz (LinearMap.range_eq_bot.mp ht)
  let E := LinearEquiv.ofBijective L ⟨hi, hs⟩
  let C : Mat k n m := Matrix.toLin'.symm E.symm.toLinearMap
  refine ⟨by simpa using E.finrank_eq.symm, C, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    unfold C
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    exact E.apply_symm_apply x
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    unfold C
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    exact E.symm_apply_apply x

variable [Fintype Z]

theorem fullSimple {n : ℕ} (V : Z →* Mat k n n) (hn : 0 < n)
    (full : ∀ T : Mat k n n, ∃ c : Z → k, ∑ z, c z • V z = T) :
    Simple V := by
  classical
  refine ⟨hn, fun N hN => ?_⟩
  by_cases h : N = ⊥
  · exact .inl h
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  change x j ≠ 0 at hj
  apply top_unique
  intro y _
  let T : Mat k n n := Matrix.of fun a b => if b = j then y a / x j else 0
  have hy : T.mulVec x = y := by
    funext a
    simp [T, Matrix.mulVec, dotProduct, ite_mul, hj]
  obtain ⟨c,hc⟩ := full T
  rw [← hy, ← hc, Matrix.sum_mulVec]
  apply N.sum_mem
  intro z _
  rw [Matrix.smul_mulVec]
  exact N.smul_mem _ (hN z x hx)

theorem classify {m : ℕ} (W : Z →* Mat k m m) (hw : Simple W)
    (D : ∀ i, Z →* Mat k (d i) (d i)) (hd : ∀ i, Simple (D i))
    (full : ∀ T : Blocks k d, ∃ c : Z → k, ∀ i, ∑ z, c z • D i z = T i)
    (ex : ∃ i, ∃ B : Mat k m (d i), B ≠ 0 ∧ Inter W (D i) B) :
    ∃ i, m = d i ∧
      (∃ (B : Mat k m (d i)) (C : Mat k (d i) m),
        B * C = 1 ∧ C * B = 1 ∧
        ∀ Y, Inter W (D i) Y ↔ ∃ c : k, Y = c • B) ∧
      ∀ j, j ≠ i → (∀ Y, Inter W (D j) Y ↔ Y = 0) := by
  classical
  obtain ⟨i,B,hb,hi⟩ := ex
  obtain ⟨hm,C,hbc,hcb⟩ := iso hw (hd i) hb hi
  have transfer (j : I) (Y : Mat k m (d j)) (hy : Inter W (D j) Y)
      (T : Blocks k d) : T i * (C * Y) = (C * Y) * T j := by
    have hc (z : Z) : D i z * C = C * W z := by
      calc
        _ = C * (B * D i z) * C := by rw [← Matrix.mul_assoc, hcb, Matrix.one_mul]
        _ = _ := by rw [← hi z, Matrix.mul_assoc C (W z * B) C, Matrix.mul_assoc (W z), hbc, Matrix.mul_one]
    obtain ⟨c,ht⟩ := full T
    rw [← ht i, ← ht j, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hc,
      Matrix.mul_assoc C, hy, Matrix.mul_assoc]
  refine ⟨i,hm,⟨B,C,hbc,hcb,?_⟩,?_⟩
  · intro Y
    constructor
    · intro hy
      have comm (X : Mat k (d i) (d i)) : X * (C * Y) = (C * Y) * X := by
        simpa using transfer i Y hy (Pi.single i X)
      obtain ⟨c,hc⟩ := Matrix.mem_range_scalar_of_commute_single
        (M := C * Y) (fun a b _ => comm (Matrix.single a b 1))
      have he : C * Y = c • (1 : Mat k (d i) (d i)) := by
        rw [← hc]
        ext a b
        by_cases hab : a = b <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply,
          Matrix.one_apply, hab]
      refine ⟨c, ?_⟩
      calc
        Y = B * (C * Y) := by rw [← Matrix.mul_assoc,hbc,Matrix.one_mul]
        _ = _ := by rw [he,Matrix.mul_smul,Matrix.mul_one]
    · rintro ⟨c,rfl⟩ z
      rw [Matrix.mul_smul,Matrix.smul_mul,hi]
  · intro j hj Y
    constructor
    · intro hy
      have hz : C * Y = 0 := by
        simpa [Pi.single_eq_of_ne hj] using
          transfer j Y hy (Pi.single i (1 : Mat k (d i) (d i)))
      calc
        Y = B * (C * Y) := by rw [← Matrix.mul_assoc,hbc,Matrix.one_mul]
        _ = 0 := by rw [hz,Matrix.mul_zero]
    · rintro rfl z
      rw [Matrix.mul_zero,Matrix.zero_mul]

theorem independent {A : Type*} [AddCommGroup A] [Module k A] (U : Z → A)
    (nz : ∀ z, U z ≠ 0)
    (sep : ∀ z w, z ≠ w → ∃ (L : A →ₗ[k] A) (r : Z → k),
      r z ≠ r w ∧ ∀ t, L (U t) = r t • U t) : LinearIndependent k U := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc z
  have aux (s : Finset Z) (hz : z ∉ s) (g : Z → k)
      (hg : ∑ t, g t • U t = 0) (hs : ∀ t, t ≠ z → t ∉ s → g t = 0) : g z = 0 := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) (fun t _ ht => by
        rw [hs t ht (Finset.notMem_empty _), zero_smul])] at hg
      exact (smul_eq_zero.mp hg).resolve_right (nz z)
    | @insert w s hw ih =>
      simp only [Finset.mem_insert, not_or] at hz
      obtain ⟨L,r,hr,hl⟩ := sep z w hz.1
      have hsum : ∑ t, (g t * (r t - r w)) • U t = 0 := by
        have he := congrArg L hg
        simp only [map_sum, map_smul, hl, map_zero] at he
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, mul_smul, he]
        have he' : ∑ t, g t • r w • U t = 0 := by
          simp_rw [← mul_smul, mul_comm _ (r w), mul_smul]
          rw [← Finset.smul_sum, hg, smul_zero]
        rw [he', sub_self]
      have hzero := ih hz.2 (fun t => g t * (r t - r w)) hsum (by
        intro t ht hts
        by_cases htw : t = w
        · simp [htw]
        · rw [hs t ht (by simp [htw,hts]),zero_mul])
      exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hr)
  exact aux (Finset.univ.erase z) (by simp) c hc (by intro t ht hn; simp [ht] at hn)

def dual (U : Z →* Blocks k d) (i : I) : Z →* Mat k (d i) (d i) where
  toFun z := (U z⁻¹ i).transpose
  map_one' := by simp
  map_mul' z w := by simp only [mul_inv_rev,map_mul,Pi.mul_apply,Matrix.transpose_mul]

theorem dualFull (U : Z →* Blocks k d)
    (hs : Function.Surjective (fun c : Z → k => ∑ z, c z • U z)) :
    ∀ T : Blocks k d, ∃ c : Z → k, ∀ i, ∑ z, c z • dual U i z = T i := by
  intro T
  obtain ⟨c,hc⟩ := hs (fun i => (T i).transpose)
  refine ⟨fun z => c z⁻¹, fun i => ?_⟩
  have h := congrArg (fun x : Blocks k d => (x i).transpose) hc
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.transpose_sum,
    Matrix.transpose_smul, Matrix.transpose_transpose] at h
  refine Eq.trans ?_ h
  exact Fintype.sum_equiv (Equiv.inv Z) _ _ (fun _ => rfl)

variable {m n : ℕ}

theorem averageInter (W : Z →* Mat k m m) (V : Z →* Mat k n n) (B : Mat k m n) :
    Inter W V (∑ z, W z * B * V z⁻¹) := by
  intro w
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun z => ?_
  change W w * (W z * B * V z⁻¹) = W (w*z) * B * V (w*z)⁻¹ * V w
  rw [Matrix.mul_assoc (W (w*z) * B), ← map_mul, mul_inv_rev,
    mul_assoc, inv_mul_cancel, mul_one, map_mul]
  simp only [Matrix.mul_assoc]

theorem hasInter (U : Z →* Blocks k d) (li : LinearIndependent k (fun z => U z))
    (W : Z →* Mat k m m) (hm : 0 < m) :
    ∃ i, ∃ B : Mat k m (d i), B ≠ 0 ∧ Inter W (dual U i) B := by
  classical
  by_contra! h
  let a : Fin m := ⟨0,hm⟩
  have hz : ∑ z, W z a a • U z = 0 := by
    funext i
    ext b c
    let X : Mat k m (d i) := Matrix.single a c 1
    have he := averageInter W (dual U i) X
    have hh : ∑ z, W z * X * dual U i z⁻¹ = 0 := by
      by_contra hn
      exact h i _ hn he
    have hentry := congrArg (fun Y : Mat k m (d i) => Y a b) hh
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, Matrix.zero_apply]
    simp only [Matrix.sum_apply, Matrix.zero_apply] at hentry
    refine Eq.trans ?_ hentry
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
    · simp [X, Matrix.mul_single_apply_same, dual]
    · intro j _ hj
      rw [show (W z * X) a j = 0 from Matrix.mul_single_apply_of_ne 1 a c a j hj (W z),
        zero_mul]
  have he := Fintype.linearIndependent_iff.mp li (fun z => W z a a) hz 1
  simpa using he

theorem averaging [CharZero k] (W : Z →* Mat k m m) (V : Z →* Mat k n n)
    (B : Mat k m n) :
    let F := fun X : Mat k m n => ∀ z, W z * X * V z⁻¹ = X
    let P := (Fintype.card Z : k)⁻¹ • ∑ z, W z * B * V z⁻¹
    (F B ↔ Inter W V B) ∧ (F B ↔ P = B) ∧ F P := by
  intro F P
  have eqv (X : Mat k m n) : F X ↔ Inter W V X := by
    constructor
    · intro h z
      calc
        _ = W z * X * V z⁻¹ * V z := by
          rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
        _ = _ := by rw [h z]
    · intro h z
      rw [h z, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  have hp : F P := by
    apply (eqv P).mpr
    intro z
    unfold P
    rw [Matrix.mul_smul, Matrix.smul_mul, averageInter W V B z]
  refine ⟨eqv B, ⟨?_, fun h => Eq.mp (congrArg F h) hp⟩, hp⟩
  intro hf
  have hn : (Fintype.card Z : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold P
  simp_rw [show ∀ z, W z * B * V z⁻¹ = B from hf]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hn]

theorem family [CharZero k] (U : Z →* Blocks k d)
    (li : LinearIndependent k (fun z => U z))
    (hs : Function.Surjective (fun c : Z → k => ∑ z, c z • U z))
    (hd : ∀ i, 0 < d i) (p : I) (e : Fin (d p)) (hp : d p = 1)
    (hu : ∀ z, U z p e e = 1) :
    let D := dual U
    let fixed := fun i m (W : Z →* Mat k m m) (B : Mat k m (d i)) =>
      ∀ z, W z * B * (U z i).transpose = B
    let av := fun i m (W : Z →* Mat k m m) (B : Mat k m (d i)) =>
      (Fintype.card Z : k)⁻¹ • ∑ z, W z * B * (U z i).transpose
    (∀ i, Simple (D i)) ∧
    (∀ i m W B, (fixed i m W B ↔ ∀ z, W z * B = B * D i z) ∧
      (fixed i m W B ↔ av i m W B = B) ∧ fixed i m W (av i m W B)) ∧
    (∀ m W B, fixed p m W B ↔
      ∀ z, (W z).mulVec (fun a => B a e) = (fun a => B a e)) ∧
    (∀ m (W : Z →* Mat k m m), Simple W →
      ∃ i, m = d i ∧
        (∃ (B : Mat k m (d i)) (C : Mat k (d i) m),
          B * C = 1 ∧ C * B = 1 ∧
          ∀ Y, fixed i m W Y ↔ ∃ c : k, Y = c • B) ∧
        ∀ j, j ≠ i → (∀ Y, fixed j m W Y ↔ Y = 0)) := by
  classical
  intro D fixed av
  have full := dualFull U hs
  have simple (i : I) : Simple (D i) := by
    apply fullSimple _ (hd i)
    intro T
    obtain ⟨c,hc⟩ := full (Pi.single i T)
    exact ⟨c, by simpa [D] using hc i⟩
  have proj (i : I) (m : ℕ) (W : Z →* Mat k m m) (B : Mat k m (d i)) :
      (fixed i m W B ↔ Inter W (D i) B) ∧
      (fixed i m W B ↔ av i m W B = B) ∧ fixed i m W (av i m W B) := by
    have h (z : Z) : D i z⁻¹ = (U z i).transpose := by simp [D,dual]
    simpa only [h, fixed, av] using averaging W (D i) B
  refine ⟨simple,proj,?_,?_⟩
  · intro m W B
    have uniq (a : Fin (d p)) : a = e := by
      apply Fin.ext
      omega
    have one (z : Z) : D p z = 1 := by
      ext a b
      rw [uniq a, uniq b]
      change U z⁻¹ p e e = (1 : Mat k (d p) (d p)) e e
      simp [hu]
    rw [(proj p m W B).1]
    unfold Inter
    simp_rw [one, Matrix.mul_one]
    constructor
    · intro h z
      funext a
      exact congrArg (fun X : Mat k m (d p) => X a e) (h z)
    · intro h z
      ext a b
      rw [uniq b]
      exact congrFun (h z) a
  · intro m W hw
    have equiv (i : I) (Y : Mat k m (d i)) :
        fixed i m W Y ↔ Inter W (D i) Y := (proj i m W Y).1
    simp_rw [equiv]
    exact classify W hw D simple full (hasInter U li W hw.1)

end HeckeFamilyProof

open HeckeFamilyProof

theorem Conjectures.LanglandsBridges.CentralizerHeckeSimpleFamily : (by
  classical
  exact
    ∀ (k I J Z : Type*) [Field k] [CharZero k] [IsAlgClosed k]
      [Fintype I] [Group Z] [Fintype Z] (d : I → ℕ) (p : I) (e : Fin (d p))
      (n : J → ℕ),
      let M := fun a b : ℕ => Matrix (Fin a) (Fin b) k
      let A := ∀ i, M (d i) (d i)
      let mu := fun f : A => f p e e
      ∀ (R : ∀ l, Z →* M (n l) (n l))
        (H : ∀ l, A →ₐ[k] Matrix (Fin (n l)) (Fin (n l)) A),
        let deg := fun (z : Z) (f : A) =>
          ∀ l a b, H l f a b = R l z a b • f
        let irr := fun m (W : Z →* M m m) =>
          0 < m ∧ ∀ N : Submodule k (Fin m → k),
            (∀ z x, x ∈ N → (W z).mulVec x ∈ N) → N = ⊥ ∨ N = ⊤
        (∀ i, 0 < d i) → d p = 1 →
        (∀ z w : Z, z ≠ w → ∃ l, R l z ≠ R l w) →
        (∀ (z : Z) (c : k), ∃! f : A, deg z f ∧ mu f = c) →
        Submodule.span k {f : A | ∃ z, deg z f} = ⊤ →
        ∃ U : Z →* A,
          (∀ z f, (deg z f ∧ mu f = 1) ↔ f = U z) ∧
          Function.Bijective (fun c : Z → k => ∑ z, c z • U z) ∧
          ∃ D : ∀ i, Z →* M (d i) (d i),
            let fixed := fun i m (W : Z →* M m m) (B : M m (d i)) =>
              ∀ z, W z * B * (U z i).transpose = B
            let av := fun i m (W : Z →* M m m) (B : M m (d i)) =>
              (Fintype.card Z : k)⁻¹ • ∑ z, W z * B * (U z i).transpose
            (∀ i z, D i z = (U z⁻¹ i).transpose) ∧
            (∀ i, irr (d i) (D i)) ∧
            (∀ i m W B, (fixed i m W B ↔ ∀ z, W z * B = B * D i z) ∧
              (fixed i m W B ↔ av i m W B = B) ∧ fixed i m W (av i m W B)) ∧
            (∀ m W B, fixed p m W B ↔
              ∀ z, (W z).mulVec (fun a => B a e) = (fun a => B a e)) ∧
            (∀ m W, irr m W →
              ∃ i, m = d i ∧
                (∃ (B : M m (d i)) (C : M (d i) m),
                  B * C = 1 ∧ C * B = 1 ∧
                  ∀ Y, fixed i m W Y ↔ ∃ c : k, Y = c • B) ∧
                ∀ j, j ≠ i → (∀ Y, fixed j m W Y ↔ Y = 0)) ∧
            (∀ l m (W : Z →* M m m) a b c f,
              H l ((Fintype.card Z : k)⁻¹ • ∑ z, W z c f • U z) a b =
                (Fintype.card Z : k)⁻¹ • ∑ z, (R l z a b * W z c f) • U z)) := by
  classical
  intro k I J Z _ _ _ _ _ _ d p e n M A mu R H deg irr hd hp sep unique span
  choose u hu using fun z => (unique z 1).exists
  have norm (z : Z) (f : A) : (deg z f ∧ mu f = 1) ↔ f = u z := by
    exact ⟨fun h => (unique z 1).unique h (hu z), fun h => h.symm ▸ hu z⟩
  have one : u 1 = 1 := by
    symm
    apply (norm 1 _).mp
    constructor
    · intro l a b
      rw [map_one, map_one]
      change (1 : Matrix (Fin (n l)) (Fin (n l)) A) a b =
        (1 : Matrix (Fin (n l)) (Fin (n l)) k) a b • (1 : A)
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    · change (1 : Matrix (Fin (d p)) (Fin (d p)) k) e e = 1
      exact Matrix.one_apply_eq e
  have prod (z w : Z) : u (z*w) = u z * u w := by
    symm
    apply (norm _ _).mp
    constructor
    · intro l a b
      rw [map_mul, map_mul]
      change (H l (u z) * H l (u w)) a b =
        ((R l z : Matrix (Fin (n l)) (Fin (n l)) k) * R l w) a b • (u z * u w)
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [(hu z).1 l a t, (hu w).1 l t b, smul_mul_assoc, mul_smul_comm, mul_smul]
    · have uniq (a : Fin (d p)) : a = e := by
        apply Fin.ext
        omega
      change (u z p * u w p) e e = 1
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem e (Finset.mem_univ _)
        (fun a _ ha => (ha (uniq a)).elim)]
      change mu (u z) * mu (u w) = 1
      rw [(hu z).2, (hu w).2, one_mul]
  let U : Z →* A := { toFun := u, map_one' := one, map_mul' := prod }
  have hdeg (z : Z) : deg z (U z) := (hu z).1
  have hmu (z : Z) : mu (U z) = 1 := (hu z).2
  have li : LinearIndependent k (fun z => U z) := by
    apply HeckeFamilyProof.independent
    · intro z hz
      have h := hmu z
      rw [hz] at h
      exact zero_ne_one (α := k) h
    · intro z w hzw
      obtain ⟨l,hl⟩ := sep z w hzw
      have diff : ∃ a b, R l z a b ≠ R l w a b := by
        by_contra! he
        exact hl (Matrix.ext he)
      obtain ⟨a,b,hab⟩ := diff
      let L : A →ₗ[k] A :=
        { toFun := fun f => H l f a b
          map_add' := by intro x y; rw [map_add, Matrix.add_apply]
          map_smul' := by intro c x; simp only [map_smul, Matrix.smul_apply, RingHom.id_apply] }
      exact ⟨L, fun t => R l t a b, hab, fun t => hdeg t l a b⟩
  have hs : Function.Surjective (fun c : Z → k => ∑ z, c z • U z) := by
    intro f
    change ∃ c : Z → k, ∑ z, c z • U z = f
    apply (Submodule.mem_span_range_iff_exists_fun (v := fun z => U z) (R := k)).mp
    have hf : f ∈ Submodule.span k {x : A | ∃ z, deg z x} := by rw [span]; exact Submodule.mem_top
    refine (Submodule.span_le.mpr ?_ : Submodule.span k {x : A | ∃ z, deg z x} ≤
      Submodule.span k (Set.range (fun z => U z))) hf
    rintro x ⟨z,hx⟩
    have he : x = mu x • U z := by
      apply (unique z (mu x)).unique ⟨hx,rfl⟩
      constructor
      · intro l a b
        rw [map_smul, Matrix.smul_apply, hdeg z l a b, smul_comm]
      · change mu x * mu (U z) = mu x
        rw [hmu, mul_one]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)
  have hi : Function.Injective (fun c : Z → k => ∑ z, c z • U z) := by
    intro c g h
    exact funext (Fintype.linearIndependent_iffₛ.mp li c g h)
  obtain ⟨simple,proj,vis,cls⟩ := HeckeFamilyProof.family U li hs hd p e hp hmu
  refine ⟨U,norm,⟨hi,hs⟩,dual U,fun _ _ => rfl,simple,proj,vis,cls,?_⟩
  intro l m W a b c f
  simp only [map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply]
  apply congrArg (fun x : A => (Fintype.card Z : k)⁻¹ • x)
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hdeg z l a b, mul_comm, mul_smul]
