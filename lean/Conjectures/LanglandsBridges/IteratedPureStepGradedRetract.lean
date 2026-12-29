import Mathlib

theorem Conjectures.LanglandsBridges.IteratedPureStepGradedRetract : (by
  classical
  exact
    ∀ (k X I : Type) [Field k] [CharZero k] [Infinite X] [Fintype I]
      (n : ℕ) (A : I → Type) [∀ i, Fintype (A i)]
      (follow : ∀ i, A i → I) (wt : ∀ i, A i → ℤ)
      (V : List X → I → ℤ → Type) (D : ℕ → I → ℤ → Type)
      [∀ w i j, AddCommGroup (V w i j)] [∀ w i j, Module k (V w i j)]
      [∀ r i j, AddCommGroup (D r i j)] [∀ r i j, Module k (D r i j)],
      let E := fun (w : List X) (i : I) (j : ℤ) =>
        (a : A i) → V w (follow i a) (j - wt i a)
      let P := fun (r : ℕ) (i : I) (j : ℤ) =>
        (a : A i) → D r (follow i a) (j - wt i a)
      ∀ (base : ∀ i j, D 0 i j ≃ₗ[k] V [] i j)
        (decomp : ∀ r i j, D (r+1) i j ≃ₗ[k] P r i j)
        (u : ∀ (w : List X) (x : X) (i : I) (j : ℤ), E w i j →ₗ[k] V (x::w) i j)
        (p : ∀ (w : List X) (x : X) (i : I) (j : ℤ), V (x::w) i j →ₗ[k] E w i j),
        (∀ (w : List X) (i : I), (w.Nodup → w.length < n → ∃ B : Finset X,
          ∀ x : X, (x ∉ B → x ∉ w → ∀ j t, p w x i j (u w x i j t) = t))) →
        ∃ (U : Set (List X))
          (F : ∀ (w : List X) (i : I) (j : ℤ), D w.length i j →ₗ[k] V w i j)
          (G : ∀ (w : List X) (i : I) (j : ℤ), V w i j →ₗ[k] D w.length i j),
          [] ∈ U ∧ (∀ w ∈ U, w.Nodup ∧ w.length ≤ n) ∧
          (∀ w ∈ U, (w.length < n → {x : X | x::w ∉ U}.Finite)) ∧
          (∀ (B : Finset X) (r : ℕ), (r ≤ n → ∃ w ∈ U, w.length = r ∧ ∀ x ∈ w, x ∉ B)) ∧
          (∀ i j x, F [] i j x = base i j x) ∧
          (∀ w ∈ U, ∀ i j x, G w i j (F w i j x) = x) ∧
          ∀ (w : List X) (x : X), (x::w ∈ U → w ∈ U ∧
            ∀ i j,
              (∀ v, F (x::w) i j v =
                u w x i j (fun a => F w (follow i a) (j - wt i a) (decomp w.length i j v a))) ∧
              (∀ y a, decomp w.length i j (G (x::w) i j y) a =
                G w (follow i a) (j - wt i a) (p w x i j y a)))) := by
  classical
  intro k X I _ _ _ _ n A _ follow wt V D _ _ _ _ E P base decomp u p h
  let U : Set (List X) := {l : List X |
    List.rec (motive := fun _ : List X => Prop) True
      (fun x w prev => prev ∧ x ∉ w ∧ w.length < n ∧
        ∀ i j t, p w x i j (u w x i j t) = t) l}
  have step (w : List X) (x : X) : x :: w ∈ U ↔
      w ∈ U ∧ x ∉ w ∧ w.length < n ∧ ∀ i j t, p w x i j (u w x i j t) = t :=
    Iff.rfl
  have valid : ∀ w ∈ U, w.Nodup ∧ w.length ≤ n := by
    intro w
    induction w with
    | nil => exact fun _ => ⟨List.nodup_nil, Nat.zero_le _⟩
    | cons x w ih =>
      intro hx
      obtain ⟨hw, fresh, lt, _⟩ := (step w x).mp hx
      exact ⟨List.nodup_cons.mpr ⟨fresh, (ih hw).1⟩, lt⟩
  have finiteBad (w : List X) (hw : w ∈ U) (lt : w.length < n) :
      {x : X | x :: w ∉ U}.Finite := by
    choose B hB using fun i => h w i (valid w hw).1 lt
    apply (w.finite_toSet.union (Finset.univ.biUnion B).finite_toSet).subset
    intro x hx
    by_contra outside
    have fresh : x ∉ w := fun mem => outside (Or.inl mem)
    apply hx
    refine (step w x).mpr ⟨hw, fresh, lt, fun i => hB i x ?_ fresh⟩
    exact fun mem => outside (Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem⟩))
  let F := List.rec (motive := fun w : List X =>
      ∀ i j, D w.length i j →ₗ[k] V w i j)
    (fun i j => (base i j).toLinearMap)
    (fun x w prev i j =>
      let m : P w.length i j →ₗ[k] E w i j :=
        LinearMap.piMap (fun a : A i => prev (follow i a) (j - wt i a))
      (u w x i j).comp (m.comp (decomp w.length i j).toLinearMap))
  let G := List.rec (motive := fun w : List X =>
      ∀ i j, V w i j →ₗ[k] D w.length i j)
    (fun i j => (base i j).symm.toLinearMap)
    (fun x w prev i j =>
      let m : E w i j →ₗ[k] P w.length i j :=
        LinearMap.piMap (fun a : A i => prev (follow i a) (j - wt i a))
      (decomp w.length i j).symm.toLinearMap.comp (m.comp (p w x i j)))
  have forward (w : List X) (x : X) (i : I) (j : ℤ) (v : D (x::w).length i j) :
      F (x::w) i j v =
        u w x i j (fun a => F w (follow i a) (j - wt i a) (decomp w.length i j v a)) :=
    rfl
  have backward (w : List X) (x : X) (i : I) (j : ℤ) (y : V (x::w) i j) (a : A i) :
      decomp w.length i j (G (x::w) i j y) a =
        G w (follow i a) (j - wt i a) (p w x i j y a) := by
    let t : P w.length i j := fun b => G w (follow i b) (j - wt i b) (p w x i j y b)
    exact congrFun ((decomp w.length i j).apply_symm_apply t) a
  refine ⟨U, F, G, trivial, valid, finiteBad, ?_, fun _ _ _ => rfl, ?_, ?_⟩
  · intro B r
    induction r with
    | zero => exact fun _ => ⟨[], trivial, rfl, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨w, hw, len, avoid⟩ := ih (Nat.le_of_succ_le hr)
      obtain ⟨x, hx⟩ := ((finiteBad w hw (by omega)).union B.finite_toSet).exists_notMem
      refine ⟨x :: w, Classical.byContradiction ?_, by simp [len], ?_⟩
      · exact fun bad => hx (Or.inl bad)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · exact fun hB => hx (Or.inr hB)
        · exact avoid y mem
  · intro w
    induction w with
    | nil => exact fun _ i j v => (base i j).symm_apply_apply v
    | cons x w ih =>
      intro hx i j v
      obtain ⟨hw, _, _, splitMap⟩ := (step w x).mp hx
      apply (decomp w.length i j).injective
      funext a
      rw [backward, forward, splitMap i j]
      exact ih hw _ _ _
  · intro w x hx
    exact ⟨((step w x).mp hx).1, fun i j => ⟨forward w x i j, backward w x i j⟩⟩
