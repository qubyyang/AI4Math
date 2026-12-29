import Mathlib

private theorem squareKernel {k F : Type} [Field k] [Field F] [Algebra k F]
    [CharP F 2] (D : Derivation k F F) (perf : ∀ a : k, ∃ b : k, a = b ^ 2)
    (t : F) (ht : D t ≠ 0)
    [FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F]
    (p : F) (hp : D p = 0) : ∃ x : F, x ^ 2 = p := by
  classical
  let K := IntermediateField.adjoin k ({t} : Set F)
  let T : K := ⟨t, IntermediateField.subset_adjoin _ _ (Set.mem_singleton t)⟩
  have split : ∀ x : K, (∃ a b : K, (x : F) = (a : F) ^ 2 + t * (b : F) ^ 2) := by
    rintro ⟨x, hx⟩
    change ∃ a b : K, x = (a : F) ^ 2 + t * (b : F) ^ 2
    change x ∈ IntermediateField.adjoin k ({t} : Set F) at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = t := hx
      exact ⟨0, 1, by simp⟩
    | algebraMap x =>
      obtain ⟨b, rfl⟩ := perf x
      exact ⟨⟨algebraMap k F b, K.algebraMap_mem b⟩, 0, by simp⟩
    | add x y _ _ h g =>
      obtain ⟨a,b,ha⟩ := h
      obtain ⟨c,d,hc⟩ := g
      refine ⟨a+c,b+d,?_⟩
      change x + y = ((a : F) + c)^2 + t * ((b : F) + d)^2
      rw [ha,hc,CharTwo.add_sq,CharTwo.add_sq]
      ring
    | inv x hx h =>
      obtain ⟨a,b,ha⟩ := h
      refine ⟨a / ⟨x,hx⟩, b / ⟨x,hx⟩, ?_⟩
      change x⁻¹ = ((a : F) / x)^2 + t * ((b : F) / x)^2
      rw [div_pow,div_pow,← mul_div_assoc,← add_div,← ha]
      by_cases h : x = 0
      · simp [h]
      · field_simp
    | mul x y _ _ h g =>
      obtain ⟨a,b,ha⟩ := h
      obtain ⟨c,d,hc⟩ := g
      refine ⟨a*c+T*b*d,a*d+b*c,?_⟩
      change x*y = ((a : F)*c+t*b*d)^2 + t*((a : F)*d+b*c)^2
      rw [ha,hc,CharTwo.add_sq,CharTwo.add_sq]
      ring
  have kill (x : F) : D (x ^ 2) = 0 := by
    rw [sq, D.leibniz, CharTwo.add_self_eq_zero]
  have elim (x y : F) (h : D (x^2 + t*y^2) = 0) : y = 0 := by
    rw [map_add, kill, D.leibniz, kill, smul_zero, zero_add, zero_add, smul_eq_mul] at h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right ht)
  let n := Module.finrank K F
  let B := Module.finBasis K F
  have expand (f : Fin n → K) : ∃ a b : Fin n → K,
      (∀ i, (f i : F) = (a i : F)^2 + t*(b i : F)^2) ∧
      (∑ i, f i • (B i)^2) =
        (∑ i, a i • B i)^2 + t*(∑ i, b i • B i)^2 := by
    choose a b hab using fun i => split (f i)
    refine ⟨a,b,hab,?_⟩
    have sums (u : Fin n → F) : (∑ i, u i)^2 = ∑ i, (u i)^2 :=
      map_sum (frobenius F 2) u Finset.univ
    rw [sums,sums,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (f i : F) * (B i)^2 = ((a i : F)*B i)^2 + t*((b i : F)*B i)^2
    rw [hab]
    ring
  have li : LinearIndependent K (fun i : Fin n => (B i)^2) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    obtain ⟨a,b,hf',he⟩ := expand f
    rw [he] at hf
    have hb := elim _ _ (congrArg D hf |>.trans (map_zero D))
    rw [hb,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hf
    have hB := Fintype.linearIndependent_iff.mp B.linearIndependent
    apply Subtype.ext
    change (f i : F) = 0
    rw [hf',hB a (sq_eq_zero_iff.mp hf) i,hB b hb i]
    simp
  let C := basisOfLinearIndependentOfCardEqFinrank' _ li (Fintype.card_fin n)
  obtain ⟨a,b,_,he⟩ := expand (fun i => C.repr p i)
  have hc : (∑ i, C.repr p i • (B i)^2) = p := by
    have hC : ⇑C = fun i => (B i)^2 := coe_basisOfLinearIndependentOfCardEqFinrank' _ li (Fintype.card_fin n)
    have h := C.sum_repr p
    rw [hC] at h
    exact h
  rw [hc] at he
  rw [he] at hp
  rw [elim _ _ hp,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
  exact ⟨_,he.symm⟩

private theorem degreeBound {X : Type} {m w j : ℕ}
    (s : Fin m → X) (hs : Function.Injective s) (u v : X →₀ ℤ)
    (hu : u.sum (fun _ a => a) = 0) (hv : v.sum (fun _ a => a) = (w : ℤ))
    (hn : ∀ x, 0 ≤ u x + (j : ℤ)*v x)
    (hp : ∀ a, 0 < u (s a) + (j : ℤ)*v (s a)) : m ≤ j*w := by
  classical
  let A := Finset.univ.image s
  let L := A ∪ (u.support ∪ v.support)
  have h₁ : u.support ⊆ L := by intro x hx; simp [L,hx]
  have h₂ : v.support ⊆ L := by intro x hx; simp [L,hx]
  rw [Finsupp.sum_of_support_subset _ h₁ _ (by simp)] at hu
  rw [Finsupp.sum_of_support_subset _ h₂ _ (by simp)] at hv
  have h : (m : ℤ) ≤ (j : ℤ)*w := calc
    (m : ℤ) = ∑ _x ∈ A, (1 : ℤ) := by simp [A,Finset.card_image_of_injective _ hs]
    _ ≤ ∑ x ∈ A, (u x + (j : ℤ)*v x) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      have := hp a
      omega
    _ ≤ ∑ x ∈ L, (u x + (j : ℤ)*v x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun x _ _ => hn x)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hu,hv,zero_add]
  exact_mod_cast h

private theorem recoverSection {m : ℕ} {k F : Type} [Field k] [Field F] [Algebra k F]
    (H : ℕ → Submodule k F) (ev : F →ₗ[k] (Fin m → k)) (D : Derivation k F F)
    (mul : ∀ j l, ∀ x ∈ H j, ∀ y ∈ H l, x*y ∈ H (j+l))
    (reg : ∀ x : F, x^2 ∈ H 8 → x ∈ H 4)
    (zero : ∀ j, j ≤ 24 → ∀ x ∈ H j, ev x = 0 → x = 0)
    (prod : ∀ j l, ∀ x ∈ H j, ∀ y ∈ H l, ev (x*y) = ev x * ev y)
    (chars : CharZero k ∨ (CharP k 2 ∧ CharP F 2 ∧ (∀ a : k, ∃ b : k, a = b^2) ∧
      ∃ t : F, D t ≠ 0 ∧ FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F))
    (p q : F) (hp : p ∈ H 8) (hq : q ∈ H 12) (y : Fin m → k)
    (ep : ∀ a, ev p a = -3 * y a ^ 2) (eqn : ∀ a, ev q a = 2 * y a ^ 3)
    (dp : CharP k 2 → D p ∈ H 9 ∧ ∀ a, y a * ev (D p) a = 0) :
    ∃ x ∈ H 4, ev x = y := by
  rcases chars with hc | ⟨hc,hf,perf,t,ht,fd⟩
  · let P := (-3 : k)⁻¹ • p
    let Q := (2 : k)⁻¹ • q
    have hP : P ∈ H 8 := (H 8).smul_mem _ hp
    have hQ : Q ∈ H 12 := (H 12).smul_mem _ hq
    have eP (a) : ev P a = y a ^ 2 := by
      simp only [P,map_smul,Pi.smul_apply,smul_eq_mul,ep]
      field_simp
    have eQ (a) : ev Q a = y a ^ 3 := by
      simp only [Q,map_smul,Pi.smul_apply,smul_eq_mul,eqn]
      field_simp
    have hPP := mul 8 8 P hP P hP
    have rel : Q*Q = P*P*P := by
      apply sub_eq_zero.mp
      apply zero 24 le_rfl _ ((H 24).sub_mem (mul 12 12 Q hQ Q hQ) (mul 16 8 _ hPP P hP))
      rw [map_sub,prod 12 12 Q hQ Q hQ,prod 16 8 _ hPP P hP,prod 8 8 P hP P hP]
      ext a
      simp only [Pi.sub_apply,Pi.mul_apply,Pi.zero_apply,eP,eQ]
      ring
    by_cases h : P = 0
    · refine ⟨0,(H 4).zero_mem,?_⟩
      rw [map_zero]
      funext a
      apply Eq.symm
      apply sq_eq_zero_iff.mp
      rw [← eP,h,map_zero,Pi.zero_apply]
    let x := Q/P
    have hx : x^2 = P := by
      dsimp [x]
      rw [div_pow,sq,rel]
      field_simp
    have hx' : x ∈ H 4 := reg x (hx.symm ▸ hP)
    have hxP : x*P = Q := div_mul_cancel₀ _ h
    refine ⟨x,hx',?_⟩
    funext a
    have hs : ev x a ^ 2 = y a ^ 2 := by
      rw [← eP,← hx,sq x,prod 4 4 x hx' x hx',Pi.mul_apply,sq]
    by_cases hy : y a = 0
    · rw [hy,zero_pow (by decide : 2 ≠ 0)] at hs
      exact (sq_eq_zero_iff.mp hs).trans hy.symm
    apply mul_right_cancel₀ (pow_ne_zero 2 hy)
    calc
      ev x a * y a ^ 2 = ev (x*P) a := by rw [prod 4 8 x hx' P hP,Pi.mul_apply,eP]
      _ = y a * y a ^ 2 := by rw [hxP,eQ]; ring
  · have ep' (a) : ev p a = y a ^ 2 := by
      rw [ep,show (3 : k) = 2+1 by norm_num,CharTwo.two_eq_zero,zero_add,CharTwo.neg_eq,one_mul]
    obtain ⟨hd,he⟩ := dp hc
    have hz : p * D p = 0 := by
      apply zero 17 (by decide) _ (mul 8 9 _ hp _ hd)
      rw [prod 8 9 _ hp _ hd]
      funext a
      rw [Pi.mul_apply,ep',sq,mul_assoc,he,mul_zero,Pi.zero_apply]
    have hdp : D p = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · rw [h,map_zero]
      · exact h
    obtain ⟨x,hx⟩ := squareKernel D perf t ht p hdp
    have hm : x ∈ H 4 := reg x (hx.symm ▸ hp)
    refine ⟨x,hm,?_⟩
    funext a
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [CharTwo.sub_eq_add,CharTwo.add_sq,← ep',← hx,sq x,prod 4 4 x hm x hm,
      Pi.mul_apply,sq,CharTwo.add_self_eq_zero]

private theorem gradedFlag {m : ℕ} {R : Type} [CommRing R]
    (S : ℕ → Submodule R (Fin m → R)) (one : (1 : Fin m → R) ∈ S 0)
    (mul : ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, x*y ∈ S (i+j))
    (y : Fin m → R) (hy : y ∈ S 4)
    (r l d : ℕ) (h : Fin r → ℕ) (v : Fin r → Fin m → R)
    (a : Fin l → R) (b : Fin l → ℕ) (e : Fin l → Fin r → ℕ)
    (hv : ∀ i, v i ∈ S (h i))
    (hd : ∀ j, 4*b j + (∑ i, h i * e j i) = d) :
    (∑ j, a j • (y ^ b j * ∏ i, (v i) ^ e j i)) ∈ S d := by
  have pw (i) (x) (hx : x ∈ S i) (n : ℕ) : x^n ∈ S (i*n) := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ,Nat.mul_succ]; exact mul _ _ _ ih _ hx
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  rw [← hd j]
  refine mul (4*b j) (∑ i, h i * e j i) _ (pw _ _ hy _) _ ?_
  have aux (s : Finset (Fin r)) : (∏ i ∈ s, v i ^ e j i) ∈ S (∑ i ∈ s, h i * e j i) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact mul _ _ _ (pw _ _ (hv i) _) _ ih
  exact aux _

theorem Conjectures.LanglandsBridges.ContactCubicReducedGraph : (by
  classical
  exact
    ∀ (w m : ℕ), 0 < w → 24 * w < m →
      let crit := fun {A : Type} [CommRing A] (P Q dP dQ y : Fin m → A) =>
        y ^ 3 + P * y + Q = 0 ∧ 3 * y ^ 2 + P = 0 ∧ y * dP + dQ = 0
      (∀ (R : Type) [CommRing R] (T dT : Fin m → R),
        crit (-3 * T ^ 2) (2 * T ^ 3) (-6 * T * dT) (6 * T ^ 2 * dT) T) ∧
      (∀ (R : Type) [CommRing R] [CharP R 2] (T dT y : Fin m → R),
        crit (-3 * T ^ 2) (2 * T ^ 3) (-6 * T * dT) (6 * T ^ 2 * dT) y ↔
          ∀ j, (y j - T j) ^ 2 = 0) ∧
      ∀ (R : Type) [CommRing R],
        let V := Fin m → R
        ∀ (S : ℕ → Submodule R V) (π D4 D8 D12 : Matrix (Fin m) (Fin m) R),
          (1 : V) ∈ S 0 →
          (∀ i j : ℕ, ∀ x ∈ S i, ∀ y ∈ S j, x * y ∈ S (i + j)) →
          (∀ y : V, π.mulVec y ∈ S 4) →
          (∀ T ∈ S 4, D8.mulVec (T ^ 2) = 2 * T * D4.mulVec T ∧
            D12.mulVec (T ^ 3) = 3 * T ^ 2 * D4.mulVec T) →
          ∀ (ι : Type) (k F X : ι → Type)
            [∀ i, Field (k i)] [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)]
            (φ : ∀ i, R →+* k i) (site : ∀ i, Fin m → X i)
            (div : ∀ i, F i → (X i →₀ ℤ)) (ω : ∀ i, X i →₀ ℤ)
            (H : ∀ i, ℕ → Submodule (k i) (F i))
            (ev : ∀ i, F i →ₗ[k i] (Fin m → k i))
            (D : ∀ i, Derivation (k i) (F i) (F i)),
            (∀ a : R, (∀ i, φ i a = 0) → a = 0) →
            (∀ i, Function.Injective (site i)) →
            (∀ i, (ω i).sum (fun _ a => a) = (w : ℤ)) →
            (∀ i, ∀ x : F i, x ≠ 0 → (div i x).sum (fun _ a => a) = 0) →
            (∀ i, ∀ x y : F i, x ≠ 0 → y ≠ 0 →
              div i (x * y) = div i x + div i y) →
            (∀ i j, ∀ x : F i, x ≠ 0 →
              (x ∈ H i j ↔ ∀ p, 0 ≤ div i x p + (j : ℤ) * ω i p)) →
            (∀ i j, ∀ x ∈ H i j, x ≠ 0 → ∀ a : Fin m, ev i x a = 0 →
              0 < div i x (site i a) + (j : ℤ) * ω i (site i a)) →
            (∀ i j l, ∀ x ∈ H i j, ∀ y ∈ H i l, ev i (x * y) = ev i x * ev i y) →
            (∀ i, CharZero (k i) ∨
              (CharP (k i) 2 ∧ CharP (F i) 2 ∧ (∀ a : k i, ∃ b : k i, a = b ^ 2) ∧
               ∃ t : F i, D i t ≠ 0 ∧
                FiniteDimensional (IntermediateField.adjoin (k i) ({t} : Set (F i))) (F i))) →
            (∀ i, ∀ x ∈ H i 4, (π.map (φ i)).mulVec (ev i x) = ev i x) →
            (∀ i, ∀ P ∈ S 8, ∃ p ∈ H i 8, ev i p = (fun a => φ i (P a)) ∧
              (CharP (k i) 2 → D i p ∈ H i 9 ∧
                ev i (D i p) = (fun a => φ i (D8.mulVec P a)))) →
            (∀ i, ∀ Q ∈ S 12, ∃ q ∈ H i 12, ev i q = (fun a => φ i (Q a))) →
            let graph := fun T : V => (-3 * T ^ 2, 2 * T ^ 3, T)
            let locus := {z : V × V × V | z.1 ∈ S 8 ∧ z.2.1 ∈ S 12 ∧
              crit z.1 z.2.1 (D8.mulVec z.1) (D12.mulVec z.2.1) z.2.2}
            Function.Injective graph ∧ locus = graph '' (S 4 : Set V) ∧
            ∀ z ∈ locus, ∀ (r l d : ℕ) (h : Fin r → ℕ) (v : Fin r → V)
              (a : Fin l → R) (b : Fin l → ℕ) (e : Fin l → Fin r → ℕ),
              (∀ i, v i ∈ S (h i)) →
              (∀ j, 4 * b j + (∑ i, h i * e j i) = d) →
              (∑ j, a j • (z.2.2 ^ b j * ∏ i, (v i) ^ e j i)) ∈ S d) := by
  classical
  intro w m _ hm crit
  refine ⟨?_,?_,?_⟩
  · intro R _ T dT
    exact ⟨by ring,by ring,by ring⟩
  · intro R _ _ T dT y
    have two : (2 : Fin m → R) = 0 := by ext; simp [CharTwo.two_eq_zero]
    have three : (3 : Fin m → R) = 1 := by
      rw [show (3 : Fin m → R) = 2+1 by ring,two,zero_add]
    have six : (6 : Fin m → R) = 0 := by
      rw [show (6 : Fin m → R) = 2*3 by ring,two,zero_mul]
    dsimp only [crit]
    rw [three,two,six]
    simp only [neg_zero,zero_mul,one_mul,neg_mul,mul_zero,add_zero,eq_self,and_true]
    constructor
    · rintro ⟨_,h⟩ j
      have hh := congrFun h j
      simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply,Pi.zero_apply] at hh
      rw [CharTwo.sub_eq_add,CharTwo.add_sq]
      simpa only [CharTwo.neg_eq] using hh
    · intro h
      have h' : y^2 + -(T^2) = 0 := by
        funext j
        simpa only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply,Pi.zero_apply,
          CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.neg_eq] using h j
      exact ⟨by linear_combination y * h',h'⟩
  intro R _ V S π D4 D8 D12 one mul proj diff ι k F X _ _ _ φ site div ω H ev D
    sep inj deg deg0 dm mem pos prod chars fix liftP liftQ graph locus
  have main : ∀ z ∈ locus, z.2.2 ∈ S 4 ∧ graph z.2.2 = z := by
    rintro ⟨P,Q,y⟩ ⟨hP,hQ,h₁,h₂,h₃⟩
    change y^3 + P*y + Q = 0 at h₁
    change 3*y^2 + P = 0 at h₂
    change y * D8.mulVec P + D12.mulVec Q = 0 at h₃
    have EP : P = -3*y^2 := by linear_combination h₂
    have EQ : Q = 2*y^3 := by linear_combination h₁ - y * h₂
    refine ⟨?_,Prod.ext EP.symm (Prod.ext EQ.symm rfl)⟩
    change y ∈ S 4
    have hy : π.mulVec y = y := by
      funext a
      apply sub_eq_zero.mp
      apply sep
      intro i
      have mulH : ∀ j l, ∀ x ∈ H i j, ∀ u ∈ H i l, x*u ∈ H i (j+l) := by
        intro j l x hx u hu
        by_cases h : x*u = 0
        · rw [h]; exact Submodule.zero_mem _
        obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
        apply (mem i _ _ h).mpr
        intro b
        rw [dm i x u h1 h2,Finsupp.add_apply,Nat.cast_add,add_mul]
        linarith only [(mem i j x h1).mp hx b,(mem i l u h2).mp hu b]
      have reg : ∀ x : F i, x^2 ∈ H i 8 → x ∈ H i 4 := by
        intro x hx
        by_cases h : x = 0
        · rw [h]; exact Submodule.zero_mem _
        apply (mem i _ _ h).mpr
        intro b
        have h' := (mem i 8 _ (pow_ne_zero 2 h)).mp hx b
        rw [sq,dm i x x h h,Finsupp.add_apply] at h'
        norm_num at h' ⊢
        omega
      have zero : ∀ j, j ≤ 24 → ∀ x ∈ H i j, ev i x = 0 → x = 0 := by
        intro j hj x hx he
        by_contra hn
        have le := degreeBound (site i) (inj i) (div i x) (ω i) (deg0 i x hn)
          (deg i) ((mem i j x hn).mp hx) (fun b => pos i j x hx hn b (congrFun he b))
        exact (Nat.not_le_of_gt hm) (le.trans (Nat.mul_le_mul_right w hj))
      obtain ⟨p,hp,ep,dp⟩ := liftP i P hP
      obtain ⟨q,hq,eqn⟩ := liftQ i Q hQ
      have ep' (b) : ev i p b = -3 * (φ i (y b))^2 := by
        refine (congrFun ep b).trans ?_
        change φ i (P b) = _
        rw [EP]
        change φ i ((-3 : R) * y b ^ 2) = _
        rw [map_mul, map_neg, map_ofNat, map_pow]
      have eq' (b) : ev i q b = 2 * (φ i (y b))^3 := by
        refine (congrFun eqn b).trans ?_
        change φ i (Q b) = _
        rw [EQ]
        change φ i ((2 : R) * y b ^ 3) = _
        rw [map_mul, map_ofNat, map_pow]
      have hd : CharP (k i) 2 → D i p ∈ H i 9 ∧ ∀ b, φ i (y b) * ev i (D i p) b = 0 := by
        intro hc
        obtain ⟨hd,he⟩ := dp hc
        refine ⟨hd,?_⟩
        intro b
        have hz : φ i ∘ Q = 0 := by
          funext c
          change φ i (Q c) = 0
          rw [EQ]
          change φ i ((2 : R) * y c ^ 3) = 0
          rw [map_mul, map_ofNat, CharTwo.two_eq_zero, zero_mul]
        have hh := congrArg (φ i) (congrFun h₃ b)
        change φ i (y b * D8.mulVec P b + D12.mulVec Q b) = φ i 0 at hh
        rw [map_add,map_mul,map_zero] at hh
        rw [RingHom.map_mulVec (φ i) D12 Q b,hz,Matrix.mulVec_zero,Pi.zero_apply,add_zero] at hh
        rw [he]
        exact hh
      obtain ⟨x,hx,he⟩ := recoverSection (H i) (ev i) (D i) mulH reg zero (prod i)
        (chars i) p q hp hq (φ i ∘ y) ep' eq' hd
      rw [map_sub,RingHom.map_mulVec]
      apply sub_eq_zero.mpr
      exact congrFun (show (π.map (φ i)).mulVec (φ i ∘ y) = φ i ∘ y by rw [← he,fix i x hx]) a
    simpa only [hy] using proj y
  refine ⟨fun _ _ h => congrArg (fun z : V × V × V => z.2.2) h,?_,?_⟩
  · apply Set.Subset.antisymm
    · intro z hz
      exact ⟨z.2.2,(main z hz).1,(main z hz).2⟩
    · rintro _ ⟨T,hT,rfl⟩
      change T ∈ S 4 at hT
      have h2 : T^2 ∈ S 8 := by rw [sq]; exact mul 4 4 T hT T hT
      have h3 : T^3 ∈ S 12 := by rw [pow_succ]; exact mul 8 4 _ h2 _ hT
      have e2 : -3*T^2 = (-3 : R) • T^2 := by
        funext j
        rfl
      have e3 : 2*T^3 = (2 : R) • T^3 := by
        funext j
        rfl
      change -3*T^2 ∈ S 8 ∧ 2*T^3 ∈ S 12 ∧ crit (-3*T^2) (2*T^3)
        (D8.mulVec (-3*T^2)) (D12.mulVec (2*T^3)) T
      refine ⟨e2.symm ▸ (S 8).smul_mem (-3 : R) h2,e3.symm ▸ (S 12).smul_mem (2 : R) h3,
        by ring,by ring,?_⟩
      rw [e2,e3,Matrix.mulVec_smul,Matrix.mulVec_smul,(diff T hT).1,(diff T hT).2]
      funext j
      change T j * ((-3 : R) * (2 * T j * D4.mulVec T j)) +
        2 * (3 * T j ^ 2 * D4.mulVec T j) = 0
      ring
  · intro z hz
    exact gradedFlag S one mul _ (main z hz).1
