import Mathlib

private theorem compact_map_fold {R D A B : Type} [CommRing R] [Add D]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (g : A →ₗ[R] B) (l : List (D × R)) (v : D → A) (z : D) :
    g (l.foldl (fun (h : D → A) p t => h (t + p.1) - p.2 • h t) v z) =
      l.foldl (fun (h : D → B) p t => h (t + p.1) - p.2 • h t)
        (fun t => g (v t)) z := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons, ih, map_sub, map_smul]

private theorem compact_cover {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    {d n : ℕ} (c : Fin n → (Fin d → ℤ) → Rˣ) (v : (Fin d → ℤ) → A)
    (hv : ∀ (a : Fin n → Fin d → ℤ) (z : Fin d → ℤ),
      (List.ofFn (fun j => (a j, (c j (a j) : R)))).foldl
        (fun (h : (Fin d → ℤ) → A) p t => h (t + p.1) - p.2 • h t) v z = 0) :
    ∃ M : Submodule R A, M.FG ∧ ∀ z, v z ∈ M := by
  classical
  induction n generalizing v with
  | zero =>
    refine ⟨⊥, Submodule.fg_bot, fun z => ?_⟩
    simpa using hv (fun _ => 0) z
  | succ n ih =>
    let e : Fin d → Fin d → ℤ := fun i => Pi.single i 1
    let u := fun i => c 0 (e i)
    have aux (i : Fin d) : ∃ M : Submodule R A, M.FG ∧
        ∀ z, v (z + e i) - (u i : R) • v z ∈ M := by
      apply ih (fun j => c j.succ) (fun z => v (z + e i) - (u i : R) • v z)
      intro a z
      have h := hv (Fin.cons (e i) a) z
      rw [List.ofFn_succ, List.foldl_cons] at h
      simpa only [Fin.cons_zero, Fin.cons_succ] using h
    choose M hM hm using aux
    let W := Submodule.span R ({v 0} : Set A) ⊔ ⨆ i, M i
    have h0 : v 0 ∈ W :=
      (show Submodule.span R ({v 0} : Set A) ≤ W from le_sup_left)
        (Submodule.subset_span (Set.mem_singleton _))
    have step (z : Fin d → ℤ) (i : Fin d) : v (z + e i) ∈ W ↔ v z ∈ W := by
      have h : v (z + e i) - (u i : R) • v z ∈ W :=
        (show M i ≤ W from le_trans (le_iSup M i) le_sup_right) (hm i z)
      constructor
      · intro hz
        have ht := W.smul_mem (↑(u i)⁻¹ : R) (W.sub_mem hz h)
        simpa only [sub_sub_cancel, smul_smul, Units.inv_mul, one_smul] using ht
      · intro hz
        simpa using W.add_mem h (W.smul_mem (u i : R) hz)
    refine ⟨W, (Submodule.fg_span_singleton _).sup (Submodule.fg_iSup M hM), ?_⟩
    intro z
    let T := fun t : Fin d → ℤ => ∀ y, v y ∈ W → v (y + t) ∈ W
    have coord (i : Fin d) (m : ℤ) : T (Pi.single i m) := by
      intro y hy
      induction m using Int.induction_on with
      | zero => simpa using hy
      | succ k hk =>
        rw [Pi.single_add, ← add_assoc]
        exact (step _ i).2 hk
      | pred k hk =>
        apply (step _ i).1
        dsimp only [e]
        rw [add_assoc, ← Pi.single_add]
        convert hk using 3
        congr 1
        omega
    have hz : T z := by
      rw [← Finset.univ_sum_single z]
      refine Finset.sum_induction _ T ?_ ?_ (fun i _ => coord i (z i))
      · intro a b ha hb y hy
        rw [← add_assoc]
        exact hb _ (ha _ hy)
      · intro y hy
        simpa using hy
    simpa using hz 0 h0

theorem Conjectures.LanglandsBridges.CompactTestsUniversalModule : (by
  classical
  exact
    ∀ (R L X Q : Type) [CommRing R] [IsDomain R] [Field L] [Algebra R L]
      [IsFractionRing R L] [Fintype Q] (r b s : Q → ℕ),
      let Z := fun q : Q => Fin (r q) → ℤ
      ∀ (θ : (q : Q) → Fin (b q) → Z q → (X →₀ R))
        (χ : (q : Q) → Fin (s q) → (Multiplicative (Z q) →* Rˣ)),
        Submodule.span R {v : X →₀ R | ∃ (q : Q) (i : Fin (b q)) (z : Z q),
          θ q i z = v} = ⊤ →
        let P : {A : Type} → [AddCommGroup A] → [Module R A] → (q : Q) →
            (Fin (s q) → Z q) → (Z q → A) → Z q → A :=
          fun {A} [_] [_] q a v =>
            (List.ofFn (fun j : Fin (s q) =>
              (a j, (χ q j (Multiplicative.ofAdd (a j)) : R)))).foldl
              (fun (h : Z q → A) (p : Z q × R) (z : Z q) => h (z + p.1) - p.2 • h z) v
        let N := Submodule.span R {v : X →₀ R |
          ∃ (q : Q) (i : Fin (b q)) (a : Fin (s q) → Z q) (z : Z q),
            P q a (θ q i) z = v}
        let solves : {A : Type} → [AddCommGroup A] → [Module R A] → (X → A) → Prop :=
          fun {_} [_] [_] f =>
            ∀ (q : Q) (i : Fin (b q)) (a : Fin (s q) → Z q) (z : Z q),
              P q a (fun u => Finsupp.linearCombination R f (θ q i u)) z = 0
        Module.Finite R ((X →₀ R) ⧸ N) ∧
        (∀ (B : Type) [AddCommGroup B] [Module R B],
          let Φ := fun (g : ((X →₀ R) ⧸ N) →ₗ[R] B) (x : X) =>
            g (N.mkQ (Finsupp.single x 1))
          Function.Injective Φ ∧ Set.range Φ = {f : X → B | solves f}) ∧
        ∀ f : X → L, solves f →
          Module.Finite R (Submodule.span R (Set.range f)) ∧
          ∃ p : R, p ≠ 0 ∧ ∀ x : X, ∃ c : R, algebraMap R L c = algebraMap R L p * f x) := by
  classical
  intro R L X Q _ _ _ _ _ _ r b s Z θ χ hspan P N solves
  have desc {B : Type} [AddCommGroup B] [Module R B] (g : (X →₀ R) →ₗ[R] B) :
      N ≤ LinearMap.ker g ↔ ∀ q i a z, P q a (fun u => g (θ q i u)) z = 0 := by
    unfold N
    rw [Submodule.span_le]
    constructor
    · intro h q i a z
      have he : g (P q a (θ q i) z) = 0 := h ⟨q, i, a, z, rfl⟩
      unfold P at he ⊢
      rw [compact_map_fold] at he
      exact he
    · rintro h _ ⟨q, i, a, z, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      unfold P
      rw [compact_map_fold]
      exact h q i a z
  have finiteQ : Module.Finite R ((X →₀ R) ⧸ N) := by
    have hq := (desc N.mkQ).mp (by rw [Submodule.ker_mkQ])
    have covers (q : Q) (i : Fin (b q)) :
        ∃ M : Submodule R ((X →₀ R) ⧸ N), M.FG ∧ ∀ z, N.mkQ (θ q i z) ∈ M :=
      compact_cover (d := r q) (n := s q)
        (fun j a => χ q j (Multiplicative.ofAdd a)) (fun z => N.mkQ (θ q i z)) (hq q i)
    choose M hM hm using covers
    let W := ⨆ q, ⨆ i, M q i
    have hw : W.FG := Submodule.fg_iSup _ fun q => Submodule.fg_iSup (M q) (hM q)
    have hc : ⊤ ≤ W.comap N.mkQ := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨q, i, z, rfl⟩
      exact (show M q i ≤ W from le_iSup_of_le q (le_iSup (M q) i)) (hm q i z)
    have he : W = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      exact hc (Submodule.mem_top (R := R) (x := x))
    exact Module.finite_def.mpr (he ▸ hw)
  refine ⟨finiteQ, ?_, ?_⟩
  · intro B _ _ Φ
    have pair (g : ((X →₀ R) ⧸ N) →ₗ[R] B) :
        Finsupp.linearCombination R (Φ g) = g.comp N.mkQ := by
      apply Finsupp.lhom_ext
      intro x c
      rw [Finsupp.linearCombination_single]
      change c • (g.comp N.mkQ) (Finsupp.single x 1) = _
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    constructor
    · intro g h e
      have he : g.comp N.mkQ = h.comp N.mkQ := by rw [← pair, ← pair, e]
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      exact LinearMap.congr_fun he x
    · ext f
      constructor
      · rintro ⟨g, rfl⟩
        apply (desc (Finsupp.linearCombination R (Φ g))).mp
        rw [pair]
        intro x hx
        have hz : N.mkQ x = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
        rw [LinearMap.mem_ker, LinearMap.comp_apply, hz, map_zero]
      · intro hf
        have h := (desc (Finsupp.linearCombination R f)).mpr hf
        refine ⟨N.liftQ _ h, ?_⟩
        funext x
        change Finsupp.linearCombination R f (Finsupp.single x 1) = f x
        rw [Finsupp.linearCombination_single, one_smul]
  · intro f hf
    have h := (desc (Finsupp.linearCombination R f)).mpr hf
    let g := N.liftQ (Finsupp.linearCombination R f) h
    have hg : (Submodule.span R (Set.range f)).FG := by
      rw [← Finsupp.range_linearCombination, ← N.liftQ_mkQ (Finsupp.linearCombination R f) h,
        LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.mpr N.mkQ_surjective)]
      have ht := (Module.finite_def.mp finiteQ).map g
      rwa [Submodule.map_top] at ht
    refine ⟨Module.Finite.iff_fg.mpr hg, ?_⟩
    obtain ⟨p, hp, hp'⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R) hg
    refine ⟨p, nonZeroDivisors.ne_zero hp, fun x => ?_⟩
    have hx := hp' (f x) (Submodule.subset_span (Set.mem_range_self x))
    rw [Algebra.smul_def] at hx
    obtain ⟨c, hc⟩ := hx
    exact ⟨c, hc⟩
