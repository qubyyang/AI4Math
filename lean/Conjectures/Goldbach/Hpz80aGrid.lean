import Mathlib

private theorem hpz_grid {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ ℤ) (hp : p ≠ 0) (B : Finset ℤ) (hB : B.Nonempty) :
    B.card * ((Finset.univ : Finset (σ → ↥B)).filter fun x =>
      MvPolynomial.eval (fun i => (x i).val) p = 0).card ≤
      p.totalDegree * Fintype.card (σ → ↥B) := by
  classical
  let N := Fintype.card σ
  let e : σ ≃ Fin N := Fintype.equivFin σ
  let q := MvPolynomial.rename e p
  have hq : q ≠ 0 := by
    intro h
    apply hp
    exact (MvPolynomial.rename_injective e e.injective) (h.trans (map_zero _).symm)
  let S : Finset (Fin N → ℤ) := Fintype.piFinset (fun _ => B)
  let T := S.filter fun y => MvPolynomial.eval y q = 0
  let U := (Finset.univ : Finset (σ → ↥B)).filter fun x =>
    MvPolynomial.eval (fun i => (x i).val) p = 0
  have heval (x : σ → ↥B) :
      MvPolynomial.eval (fun i => (x (e.symm i)).val) q =
        MvPolynomial.eval (fun i => (x i).val) p := by
    rw [show q = MvPolynomial.rename e p from rfl, MvPolynomial.eval_rename]
    simp [Function.comp_def]
  have hcard : U.card = T.card := by
    apply Finset.card_bij'
      (fun x _ i => (x (e.symm i)).val)
      (fun y hy i => ⟨y (e i), Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1 (e i)⟩)
    case hi =>
      intro x hx
      simp only [T, S, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i => (x (e.symm i)).property,
        (heval x).trans (Finset.mem_filter.mp hx).2⟩
    case hj =>
      intro y hy
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      let x : σ → ↥B := fun i =>
        ⟨y (e i), Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1 (e i)⟩
      change MvPolynomial.eval (fun i => (x i).val) p = 0
      rw [← heval x]
      simpa [x] using (Finset.mem_filter.mp hy).2
    case left_inv =>
      intro x hx
      funext i
      apply Subtype.ext
      exact congrArg (fun j => (x j).val) (e.symm_apply_apply i)
    case right_inv =>
      intro y hy
      funext i
      exact congrArg y (e.apply_symm_apply i)
  have hsize : Fintype.card (σ → ↥B) = B.card ^ N := by
    simp [Fintype.card_pi, N]
  have hbound : (T.card : ℚ≥0) / (B.card : ℚ≥0) ^ N ≤
      (q.totalDegree : ℚ≥0) / (B.card : ℚ≥0) :=
    MvPolynomial.schwartz_zippel_totalDegree hq B
  have hb : (0 : ℚ≥0) < B.card := by
    exact_mod_cast Finset.card_pos.mpr hB
  have hmul := (div_le_div_iff₀ (pow_pos hb N) hb).mp hbound
  have hn : T.card * B.card ≤ q.totalDegree * B.card ^ N := by
    exact_mod_cast hmul
  change B.card * U.card ≤ p.totalDegree * Fintype.card (σ → ↥B)
  rw [hcard, hsize, Nat.mul_comm B.card T.card]
  exact hn.trans (Nat.mul_le_mul_right _ (MvPolynomial.totalDegree_rename_le e p))

private theorem hpz_transfer_degree {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι (MvPolynomial σ ℤ)))
    (hl : ∀ A ∈ l, ∀ i j, (A i j).totalDegree ≤ 1) (i j : ι) :
    (l.prod i j).totalDegree ≤ l.length := by
  induction l generalizing i j with
  | nil =>
      rw [List.prod_nil, Matrix.one_apply, List.length_nil]
      split <;> simp
  | cons A l ih =>
      rw [List.prod_cons, Matrix.mul_apply, List.length_cons]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro q _
      have hA := hl A (List.mem_cons_self ..) i q
      have hl' : ∀ C ∈ l, ∀ a b, (C a b).totalDegree ≤ 1 := fun C hC =>
        hl C (List.mem_cons_of_mem A hC)
      have hq := ih hl' q j
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private theorem hpz_det_degree {σ : Type*} {k d : ℕ}
    (A : Matrix (Fin k) (Fin k) (MvPolynomial σ ℤ))
    (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ k * d := by
  classical
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro π _
  calc
    _ ≤ _ := MvPolynomial.totalDegree_mul _ _
    _ = (∏ i, A (π i) i).totalDegree := by
      rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ),
        MvPolynomial.totalDegree_C, zero_add]
    _ ≤ ∑ i, (A (π i) i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _ : Fin k, d := Finset.sum_le_sum fun i _ => hA (π i) i
    _ = k * d := by simp

private def hpz_skew_matrix {R : Type*} [CommRing R] {n k m : ℕ}
    (A : Matrix (Fin n) (Fin k) R) (z : Fin m → R) (u v : Fin m → Fin n) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => ∑ e : Fin m, z e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)

private theorem hpz_skew_eval {R S : Type*} [CommRing R] [CommRing S] {n k m : ℕ}
    (f : R →+* S) (A : Matrix (Fin n) (Fin k) R) (A' : Matrix (Fin n) (Fin k) S)
    (z : Fin m → R) (z' : Fin m → S) (u v : Fin m → Fin n)
    (hA : ∀ i j, f (A i j) = A' i j) (hz : ∀ e, f (z e) = z' e) :
    f (hpz_skew_matrix A z u v).det = (hpz_skew_matrix A' z' u v).det := by
  rw [f.map_det]
  apply congrArg Matrix.det
  ext i j
  change f (∑ e : Fin m, z e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)) =
    ∑ e : Fin m, z' e * (A' (u e) i * A' (v e) j - A' (v e) i * A' (u e) j)
  simp only [map_sum, map_mul, map_sub, hA, hz]

private theorem hpz_skew_degree {σ : Type*} {n k m h : ℕ}
    (A : Matrix (Fin n) (Fin k) (MvPolynomial σ ℤ)) (z : Fin m → MvPolynomial σ ℤ)
    (u v : Fin m → Fin n) (hA : ∀ i j, (A i j).totalDegree ≤ h)
    (hz : ∀ e, (z e).totalDegree ≤ 1) (i j : Fin k) :
    (hpz_skew_matrix A z u v i j).totalDegree ≤ 2 * h + 1 := by
  have hmul (a b : MvPolynomial σ ℤ) {r s : ℕ}
      (ha : a.totalDegree ≤ r) (hb : b.totalDegree ≤ s) :
      (a * b).totalDegree ≤ r + s := by
    have hab := MvPolynomial.totalDegree_mul a b
    omega
  change (∑ e : Fin m, z e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)).totalDegree ≤
    2 * h + 1
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e _
  have hleft := hmul _ _ (hA (u e) i) (hA (v e) j)
  have hright := hmul _ _ (hA (v e) i) (hA (u e) j)
  have hskew : (A (u e) i * A (v e) j - A (v e) i * A (u e) j).totalDegree ≤ h + h :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hleft hright)
  exact (hmul _ _ (hz e) hskew).trans (by omega)

theorem Conjectures.Goldbach.Hpz80aGrid : (by
  classical
  exact
    ∀ (n h k : ℕ) (E : Fin h → Finset (Fin n × Fin n)) (t : Fin k → Fin n),
      let M := fun x : Fin h → Fin n → Fin n → ℤ =>
        (List.ofFn fun d : Fin h => Matrix.of fun i j : Fin n =>
          if (i,j) ∈ E d then x d i j else (0 : ℤ)).prod
      ∀ (m : ℕ) (u v : Fin m → Fin n),
      let D := fun (A : Matrix (Fin n) (Fin k) ℤ) (z : Fin m → ℤ) =>
        (Matrix.of fun i j : Fin k => ∑ e : Fin m,
          z e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)).det
      let F := fun x z => D ((M x).submatrix id t) z
      (∃ x z, F x z ≠ 0) → ∀ B : Finset ℤ, B.Nonempty →
        let W := (Fin h → Fin n → Fin n → ↥B) × (Fin m → ↥B)
        let bad := (Finset.univ : Finset W).filter fun w =>
          F (fun d i j => (w.1 d i j).val) (fun e => (w.2 e).val) = 0
        B.card * bad.card ≤ k * (2*h+1) * Fintype.card W) := by
  classical
  intro n h k E t M m u v D F hex B hB W bad
  let σ := (Fin h × Fin n × Fin n) ⊕ Fin m
  let P := MvPolynomial σ ℤ
  let layer (d : Fin h) : Matrix (Fin n) (Fin n) P :=
    Matrix.of fun i j => if (i, j) ∈ E d then MvPolynomial.X (.inl (d, i, j)) else 0
  let A := (List.ofFn layer).prod.submatrix id t
  let Z (e : Fin m) : P := MvPolynomial.X (.inr e)
  let C := hpz_skew_matrix A Z u v
  let p := C.det
  have hLayer (d : Fin h) (i j : Fin n) : (layer d i j).totalDegree ≤ 1 := by
    change (if (i, j) ∈ E d then (MvPolynomial.X (.inl (d, i, j)) : P)
      else 0).totalDegree ≤ 1
    split <;> simp [MvPolynomial.totalDegree_X]
  have hA (i : Fin n) (j : Fin k) : (A i j).totalDegree ≤ h := by
    change ((List.ofFn layer).prod i (t j)).totalDegree ≤ h
    simpa only [List.length_ofFn] using
      hpz_transfer_degree (List.ofFn layer) (List.forall_mem_ofFn_iff.mpr hLayer) i (t j)
  have hZ (e : Fin m) : (Z e).totalDegree ≤ 1 := (MvPolynomial.totalDegree_X _).le
  have hdegree : p.totalDegree ≤ k * (2 * h + 1) :=
    hpz_det_degree C (hpz_skew_degree A Z u v hA hZ)
  have heval (y : σ → ℤ) :
      MvPolynomial.eval y p =
        F (fun d i j => y (.inl (d, i, j))) (fun e => y (.inr e)) := by
    let f := MvPolynomial.eval y
    let A' := (M (fun d i j => y (.inl (d, i, j)))).submatrix id t
    have hprod : f.mapMatrix (List.ofFn layer).prod =
        M (fun d i j => y (.inl (d, i, j))) := by
      rw [map_list_prod f.mapMatrix, List.map_ofFn]
      apply congrArg (fun g : Fin h → Matrix (Fin n) (Fin n) ℤ => (List.ofFn g).prod)
      funext d
      ext i j
      change f (if (i, j) ∈ E d then MvPolynomial.X (.inl (d, i, j)) else 0) =
        if (i, j) ∈ E d then y (.inl (d, i, j)) else 0
      split <;> simp only [f, MvPolynomial.eval_X, map_zero]
    have hentry (i : Fin n) (j : Fin k) : f (A i j) = A' i j :=
      congrArg (fun Q : Matrix (Fin n) (Fin n) ℤ => Q i (t j)) hprod
    have hz (e : Fin m) : f (Z e) = y (.inr e) := MvPolynomial.eval_X (f := y) _
    exact hpz_skew_eval f A A' Z (fun e => y (.inr e)) u v hentry hz
  have hp : p ≠ 0 := by
    obtain ⟨x, z, hx⟩ := hex
    intro hz
    have he := heval (Sum.elim (fun a : Fin h × Fin n × Fin n => x a.1 a.2.1 a.2.2) z)
    rw [hz, map_zero] at he
    exact hx he.symm
  let e : W ≃ (σ → ↥B) :=
    { toFun := fun w => Sum.elim (fun a => w.1 a.1 a.2.1 a.2.2) w.2
      invFun := fun y => (fun d i j => y (.inl (d, i, j)), fun j => y (.inr j))
      left_inv := by intro w; rfl
      right_inv := by
        intro y
        funext a
        rcases a with ⟨d, i, j⟩ | j <;> rfl }
  let roots := (Finset.univ : Finset (σ → ↥B)).filter fun y =>
    MvPolynomial.eval (fun a => (y a).val) p = 0
  have hroots : bad.card = roots.card := by
    apply Finset.card_equiv e
    intro w
    simp only [bad, roots, Finset.mem_filter, Finset.mem_univ, true_and, heval]
    rfl
  rw [hroots, Fintype.card_congr e]
  exact (hpz_grid p hp B hB).trans (Nat.mul_le_mul_right _ hdegree)
