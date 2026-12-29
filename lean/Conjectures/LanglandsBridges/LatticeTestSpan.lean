import Mathlib

theorem Conjectures.LanglandsBridges.LatticeTestSpan : (by
  classical
  exact
    ∀ (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
      (ι β : Type*) [Fintype ι] [Fintype β] (χ : ι → List Rˣ)
      (f : β → (ι → ℤ) → V),
      let diff := fun (g : ℤ → V) (u : Rˣ) (k : ℤ) => g (k + 1) - (u : R) • g k
      let M := Submodule.span R (Set.range (fun p : β × (ι → ℤ) => f p.1 p.2))
      (∀ (b : β) (z : ι → ℤ) (i : ι),
        (χ i).foldl diff (fun k => f b (Function.update z i k)) = 0) →
      M = Submodule.span R (Set.range
        (fun p : β × ((i : ι) → Fin (χ i).length) =>
          f p.1 (fun i => ((p.2 i).val : ℤ)))) ∧
      Module.Finite R M) := by
  classical
  intro R V rR aV mV ι β fi fb χ f diff M h
  let box (p : β × ((i : ι) → Fin (χ i).length)) : V :=
    f p.1 (fun i => ((p.2 i).val : ℤ))
  let N := Submodule.span R (Set.range box)
  change M = N ∧ Module.Finite R M
  have line (l : List Rˣ) (g : ℤ → V)
      (hg : l.foldl diff g = 0)
      (hinit : ∀ k : ℤ, 0 ≤ k → k < (l.length : ℤ) → g k ∈ N) :
      ∀ k : ℤ, g k ∈ N := by
    induction l generalizing g with
    | nil =>
        change g = 0 at hg
        intro k
        have hk : g k = 0 := congrFun hg k
        rw [hk]
        exact N.zero_mem
    | cons u l ih =>
        change l.foldl diff (diff g u) = 0 at hg
        have hd : ∀ k : ℤ, diff g u k ∈ N := by
          apply ih (diff g u) hg
          intro k hk0 hk
          have hlen : ((u :: l).length : ℤ) = (l.length : ℤ) + 1 := by
            simp
          exact N.sub_mem (hinit (k + 1) (by omega) (by omega))
            (N.smul_mem (u : R) (hinit k hk0 (by omega)))
        intro k
        refine Int.induction_on (motive := fun j => g j ∈ N) k ?_ ?_ ?_
        · apply hinit 0 (by omega)
          simp
        · intro n hn
          exact (N.sub_mem_iff_left (N.smul_mem (u : R) hn)).mp (hd (n : ℤ))
        · intro n hn
          let j : ℤ := -(n : ℤ) - 1
          change g j ∈ N
          have hj : j + 1 = -(n : ℤ) := by dsimp [j]; omega
          have hnext : g (j + 1) ∈ N := by simpa only [hj] using hn
          have hu : (u : R) • g j ∈ N :=
            (N.sub_mem_iff_right hnext).mp (hd j)
          have hv := N.smul_mem ((u⁻¹ : Rˣ) : R) hu
          rwa [smul_smul, Units.inv_mul, one_smul] at hv
  have free (s : Finset ι) :
      ∀ (b : β) (z : ι → ℤ),
        (∀ i, i ∉ s → 0 ≤ z i ∧ z i < ((χ i).length : ℤ)) → f b z ∈ N := by
    induction s using Finset.induction_on with
    | empty =>
        intro b z hz
        have hb (i : ι) := hz i (by simp)
        have hc (i : ι) : ((z i).toNat : ℤ) = z i :=
          Int.toNat_of_nonneg (hb i).1
        let t (i : ι) : Fin (χ i).length :=
          ⟨(z i).toNat, by
            have hi := (hb i).2
            rw [← hc i] at hi
            exact_mod_cast hi⟩
        apply Submodule.subset_span
        refine ⟨(b, t), ?_⟩
        change f b (fun i => ((t i).val : ℤ)) = f b z
        exact congrArg (f b) (funext hc)
    | insert i s his ih =>
        intro b z hz
        have hline := line (χ i) (fun k => f b (Function.update z i k)) (h b z i)
          (by
            intro k hk0 hk
            apply ih b (Function.update z i k)
            intro j hj
            by_cases hji : j = i
            · subst j
              rw [Function.update_self]
              exact ⟨hk0, hk⟩
            · rw [Function.update_of_ne hji]
              exact hz j (fun hj' => (Finset.mem_insert.mp hj').elim hji hj))
        simpa only [Function.update_eq_self] using hline (z i)
  have hMN : M = N := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨b, z⟩, rfl⟩
      exact free Finset.univ b z (by simp)
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨b, t⟩, rfl⟩
      exact Submodule.subset_span ⟨(b, fun i => ((t i).val : ℤ)), rfl⟩
  refine ⟨hMN, ?_⟩
  rw [hMN]
  exact Module.Finite.span_of_finite R (Set.finite_range box)
