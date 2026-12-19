import Mathlib

private theorem hpz_sigma_fiber {α : Type} [Fintype α]
    (f : α → ℕ) (a : α) [DecidableEq α] :
    (Finset.univ.filter fun u : Σ i, Fin (f i) => u.1 = a).card = f a := by
  classical
  have heq : (Finset.univ.filter fun u : Σ i, Fin (f i) => u.1 = a) =
      Finset.univ.image (@Sigma.mk α (fun i => Fin (f i)) a) := by
    ext ⟨i, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      change i = a at hi
      subst i
      exact ⟨v, rfl⟩
    · rintro ⟨w, hw⟩
      exact (congrArg Sigma.fst hw).symm
  rw [heq, Finset.card_image_of_injective _ sigma_mk_injective, Finset.card_univ,
    Fintype.card_fin]

private theorem hpz_transport {α β : Type} [Fintype α] [Fintype β]
    (f : α → ℕ) (g : β → ℕ) (h : (∑ a, f a) = ∑ b, g b) :
    ∃ y : α × β → ℕ, (∀ a, (∑ b, y (a,b)) = f a) ∧ (∀ b, (∑ a, y (a,b)) = g b) := by
  classical
  let A := Σ a, Fin (f a)
  let B := Σ b, Fin (g b)
  have he : Fintype.card A = Fintype.card B := by
    simpa only [A, B, Fintype.card_sigma, Fintype.card_fin] using h
  let e : A ≃ B := Fintype.equivOfCardEq he
  let row (u : A) : α := u.1
  let col (u : A) : β := (e u).1
  let y (p : α × β) : ℕ :=
    (Finset.univ.filter fun u : A => row u = p.1 ∧ col u = p.2).card
  refine ⟨y, ?_, ?_⟩
  · intro a
    have hs := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter fun u : A => row u = a) Finset.univ col
    simp only [Finset.mem_univ, Finset.filter_filter, and_true] at hs
    exact hs.trans (hpz_sigma_fiber f a)
  · intro b
    have hs := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ.filter fun u : A => col u = b) Finset.univ row
    simp only [Finset.mem_univ, Finset.filter_filter, and_true] at hs
    have hf :
        (Finset.univ.filter fun u : A => col u = b).card =
          (Finset.univ.filter fun v : B => v.1 = b).card := by
      apply Finset.card_equiv e
      intro u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, col]
    calc
      (∑ a, y (a,b)) =
          ∑ a : α, (Finset.univ.filter fun u : A => col u = b ∧ row u = a).card := by
        simp only [y, and_comm]
      _ = _ := hs.trans (hf.trans (hpz_sigma_fiber g b))

private theorem hpz_positive_matching {α β : Type} [Fintype α] [Fintype β]
    (d : ℕ) (hd : 0 < d) (y : α × β → ℕ)
    (hcard : Fintype.card α = Fintype.card β)
    (hr : ∀ a, (∑ b, y (a,b)) = d)
    (hc : ∀ b, (∑ a, y (a,b)) = d) :
    ∃ e : α ≃ β, ∀ a, 0 < y (a, e a) := by
  classical
  let neighbors (a : α) : Finset β := Finset.univ.filter fun b => 0 < y (a,b)
  have hall (s : Finset α) : s.card ≤ (s.biUnion neighbors).card := by
    let N := s.biUnion neighbors
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      s.card * d = ∑ a ∈ s, ∑ b, y (a,b) :=
        (Finset.sum_const_nat fun a _ => hr a).symm
      _ = ∑ a ∈ s, ∑ b ∈ N, y (a,b) := by
        apply Finset.sum_congr rfl
        intro a ha
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hb
        apply Nat.eq_zero_of_not_pos
        intro hpos
        apply hb
        exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
      _ = ∑ b ∈ N, ∑ a ∈ s, y (a,b) := Finset.sum_comm
      _ ≤ ∑ b ∈ N, ∑ a, y (a,b) := by
        apply Finset.sum_le_sum
        intro b _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          Nat.zero_le _
      _ = N.card * d := Finset.sum_const_nat fun b _ => hc b
  obtain ⟨f, hf, hfn⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hall
  let e : α ≃ β := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩)
  exact ⟨e, fun a => (Finset.mem_filter.mp (hfn a)).2⟩

private theorem hpz_regular {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (d : ℕ) (y : α × β → ℕ) (hcard : Fintype.card α = Fintype.card β)
    (hr : ∀ a, (∑ b, y (a,b)) = d)
    (hc : ∀ b, (∑ a, y (a,b)) = d) :
    ∃ E : Fin d → (α ≃ β), ∀ a b, (Finset.univ.filter fun t => E t a = b).card = y (a,b) := by
  induction d generalizing y with
  | zero =>
    refine ⟨Fin.elim0, fun a b => ?_⟩
    have hy : y (a,b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp (hr a) b (Finset.mem_univ _)
    simp [hy]
  | succ d ih =>
    obtain ⟨e, he⟩ := hpz_positive_matching (d+1) (Nat.succ_pos _) y hcard hr hc
    let single (a : α) (b : β) : ℕ := if e a = b then 1 else 0
    let z (p : α × β) := y p - single p.1 p.2
    have hy (a : α) (b : β) : z (a,b) + single a b = y (a,b) := by
      apply Nat.sub_add_cancel
      change (if e a = b then 1 else 0) ≤ y (a,b)
      split
      next hab => subst b; exact he a
      next => exact Nat.zero_le _
    have hsr (a : α) : (∑ b, single a b) = 1 := by
      rw [Finset.sum_eq_single (e a)]
      · simp [single]
      · intro b _ hb
        simp [single, Ne.symm hb]
      · simp
    have hsc (b : β) : (∑ a, single a b) = 1 := by
      rw [Finset.sum_eq_single (e.symm b)]
      · simp [single]
      · intro a _ ha
        have hn : e a ≠ b := fun h => ha (e.injective (h.trans (e.apply_symm_apply b).symm))
        simp [single, hn]
      · simp
    have hzr (a : α) : (∑ b, z (a,b)) = d := by
      apply Nat.add_right_cancel (m := 1)
      calc
        (∑ b, z (a,b)) + 1 = ∑ b, (z (a,b) + single a b) := by
          rw [Finset.sum_add_distrib, hsr]
        _ = ∑ b, y (a,b) := Finset.sum_congr rfl fun b _ => hy a b
        _ = d + 1 := hr a
    have hzc (b : β) : (∑ a, z (a,b)) = d := by
      apply Nat.add_right_cancel (m := 1)
      calc
        (∑ a, z (a,b)) + 1 = ∑ a, (z (a,b) + single a b) := by
          rw [Finset.sum_add_distrib, hsc]
        _ = ∑ a, y (a,b) := Finset.sum_congr rfl fun a _ => hy a b
        _ = d + 1 := hc b
    obtain ⟨E, hE⟩ := ih z hzr hzc
    refine ⟨Fin.cases (motive := fun _ => α ≃ β) e E, fun a b => ?_⟩
    rw [Fin.card_filter_univ_succ']
    change single a b + (Finset.univ.filter fun t => E t a = b).card = y (a,b)
    rw [hE]
    exact (Nat.add_comm _ _).trans (hy a b)

private theorem hpz_extract {m n k : ℕ} (hk : k ≤ n)
    (E : (Fin m ⊕ Fin (n - k)) ≃ (Fin n ⊕ Fin (m - k)))
    (he : ∀ a b, E (Sum.inr a) ≠ Sum.inr b) :
    ∃ s : Finset (Fin m × Fin n),
      (∀ i j, (i,j) ∈ s ↔ E (Sum.inl i) = Sum.inl j) ∧ s.card = k ∧
      Set.InjOn Prod.fst (↑s : Set (Fin m × Fin n)) ∧
      Set.InjOn Prod.snd (↑s : Set (Fin m × Fin n)) := by
  classical
  let s : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun p => E (Sum.inl p.1) = Sum.inl p.2
  have hs (p : Fin m × Fin n) : p ∈ s ↔ E (Sum.inl p.1) = Sum.inl p.2 :=
    Finset.mem_filter_univ _
  have hfst : Set.InjOn Prod.fst (↑s : Set (Fin m × Fin n)) := by
    rintro ⟨i, j⟩ hi ⟨i', j'⟩ hi' (h : i = i')
    subst i'
    have hj : j = j' := Sum.inl_injective
      (((hs (i, j)).mp hi).symm.trans ((hs (i, j')).mp hi'))
    cases hj
    rfl
  have hsnd : Set.InjOn Prod.snd (↑s : Set (Fin m × Fin n)) := by
    rintro ⟨i, j⟩ hi ⟨i', j'⟩ hi' (h : j = j')
    subst j'
    have hi_eq : i = i' := Sum.inl_injective (E.injective
      (((hs (i, j)).mp hi).trans ((hs (i', j)).mp hi').symm))
    cases hi_eq
    rfl
  refine ⟨s, fun i j => hs (i,j), ?_, hfst, hsnd⟩
  have hDummy (a : Fin (n - k)) : ∃ j : Fin n, E (Sum.inr a) = Sum.inl j := by
    cases h : E (Sum.inr a) with
    | inl j => exact ⟨j, rfl⟩
    | inr b => exact (he a b h).elim
  let f (a : Fin (n - k)) : Fin n := (hDummy a).choose
  have hf (a : Fin (n - k)) : E (Sum.inr a) = Sum.inl (f a) :=
    (hDummy a).choose_spec
  let g : s ⊕ Fin (n - k) → Fin n := Sum.elim (fun p => p.val.2) f
  have hg : Function.Bijective g := by
    constructor
    · intro u v h
      cases u with
      | inl p =>
        cases v with
        | inl q =>
          exact congrArg Sum.inl (Subtype.ext (hsnd p.property q.property h))
        | inr b =>
          change p.val.2 = f b at h
          have hEq := ((hs p.val).mp p.property).trans
            ((congrArg Sum.inl h).trans (hf b).symm)
          exact nomatch E.injective hEq
      | inr a =>
        cases v with
        | inl q =>
          change f a = q.val.2 at h
          have hEq := (hf a).trans ((congrArg Sum.inl h).trans
            ((hs q.val).mp q.property).symm)
          exact nomatch E.injective hEq
        | inr b =>
          change f a = f b at h
          exact congrArg Sum.inr (Sum.inr_injective
            (E.injective ((hf a).trans ((congrArg Sum.inl h).trans (hf b).symm))))
    · intro j
      obtain ⟨a, ha⟩ := E.surjective (Sum.inl j)
      cases a with
      | inl i => exact ⟨Sum.inl ⟨(i,j), (hs (i,j)).mpr ha⟩, rfl⟩
      | inr a => exact ⟨Sum.inr a, Sum.inl_injective ((hf a).symm.trans ha)⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective g hg)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

theorem Conjectures.Goldbach.Hpz77sSplit : (by
  classical
  exact
    ∀ (m n d k : ℕ) (x : Fin m × Fin n → ℕ),
      (∑ p, x p) = d*k →
      (∀ i, (∑ j, x (i,j)) ≤ d) → (∀ j, (∑ i, x (i,j)) ≤ d) →
      ∃ L : Fin d → Finset (Fin m × Fin n),
        (∀ t, (L t).card = k ∧ Set.InjOn Prod.fst (↑(L t) : Set (Fin m × Fin n)) ∧
          Set.InjOn Prod.snd (↑(L t) : Set (Fin m × Fin n))) ∧
        ∀ p, (Finset.univ.filter fun t => p ∈ L t).card = x p) := by
  classical
  intro m n d k x htotal hrow hcol
  by_cases hd : d = 0
  · subst d
    refine ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, ?_⟩
    intro p
    have hzero : x p = 0 := by
      have hp : x p ≤ ∑ q, x q :=
        Finset.single_le_sum (fun q _ => Nat.zero_le (x q)) (Finset.mem_univ p)
      simpa [htotal] using hp
    simp [hzero]
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  have hsrow : (∑ i, ∑ j, x (i,j)) = d * k :=
    (Fintype.sum_prod_type x).symm.trans htotal
  have hscol : (∑ j, ∑ i, x (i,j)) = d * k :=
    (Fintype.sum_prod_type_right x).symm.trans htotal
  have hkm : k ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hdpos
    calc
      d * k = (∑ i, ∑ j, x (i,j)) := hsrow.symm
      _ ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ => hrow i
      _ = d * m := by simp [Nat.mul_comm]
  have hkn : k ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hdpos
    calc
      d * k = (∑ j, ∑ i, x (i,j)) := hscol.symm
      _ ≤ ∑ _j : Fin n, d := Finset.sum_le_sum fun j _ => hcol j
      _ = d * n := by simp [Nat.mul_comm]
  -- Fill each original row deficit using the extra columns.
  obtain ⟨u, hurow, hucol⟩ := hpz_transport
    (fun i => d - ∑ j, x (i,j)) (fun _ : Fin (m - k) => d) (by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hrow i), hsrow]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
        Nat.sub_mul, Nat.mul_comm d k])
  -- Fill each original column deficit using the extra rows.
  obtain ⟨v, hvrow, hvcol⟩ := hpz_transport
    (fun _ : Fin (n - k) => d) (fun j => d - ∑ i, x (i,j)) (by
      rw [Finset.sum_tsub_distrib _ (fun j _ => hcol j), hscol]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
        Nat.sub_mul, Nat.mul_comm d k])
  let A := Fin m ⊕ Fin (n - k)
  let B := Fin n ⊕ Fin (m - k)
  let y : A × B → ℕ
    | (Sum.inl i, Sum.inl j) => x (i,j)
    | (Sum.inl i, Sum.inr b) => u (i,b)
    | (Sum.inr a, Sum.inl j) => v (a,j)
    | (Sum.inr _, Sum.inr _) => 0
  have hcard : Fintype.card A = Fintype.card B := by
    simp only [A, B, Fintype.card_sum, Fintype.card_fin]
    omega
  have hyrow (a : A) : (∑ b, y (a,b)) = d := by
    change (∑ b : Fin n ⊕ Fin (m - k), y (a,b)) = d
    rw [Fintype.sum_sum_type]
    cases a with
    | inl i =>
      change (∑ j, x (i,j)) + (∑ b, u (i,b)) = d
      rw [hurow, Nat.add_comm, Nat.sub_add_cancel (hrow i)]
    | inr a =>
      change (∑ j, v (a,j)) + (∑ _b : Fin (m - k), 0) = d
      simp [hvrow]
  have hycol (b : B) : (∑ a, y (a,b)) = d := by
    change (∑ a : Fin m ⊕ Fin (n - k), y (a,b)) = d
    rw [Fintype.sum_sum_type]
    cases b with
    | inl j =>
      change (∑ i, x (i,j)) + (∑ a, v (a,j)) = d
      rw [hvcol, Nat.add_comm, Nat.sub_add_cancel (hcol j)]
    | inr b =>
      change (∑ i, u (i,b)) + (∑ _a : Fin (n - k), 0) = d
      simp [hucol]
  obtain ⟨E, hE⟩ := hpz_regular d y hcard hyrow hycol
  have havoid (t : Fin d) (a : Fin (n - k)) (b : Fin (m - k)) :
      E t (Sum.inr a) ≠ Sum.inr b := by
    intro h
    have ht : t ∈ Finset.univ.filter (fun s => E s (Sum.inr a) = Sum.inr b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩
    have hp := Finset.card_pos.mpr ⟨t, ht⟩
    rw [hE (Sum.inr a) (Sum.inr b)] at hp
    exact Nat.lt_irrefl 0 hp
  let L : Fin d → Finset (Fin m × Fin n) :=
    fun t => Classical.choose (hpz_extract hkn (E t) (havoid t))
  have hL (t : Fin d) := Classical.choose_spec (hpz_extract hkn (E t) (havoid t))
  refine ⟨L, fun t => (hL t).2, ?_⟩
  rintro ⟨i, j⟩
  change (Finset.univ.filter fun t => (i,j) ∈ L t).card = y (Sum.inl i, Sum.inl j)
  rw [← hE (Sum.inl i) (Sum.inl j)]
  apply congrArg Finset.card
  exact Finset.filter_congr fun t _ => (hL t).1 i j
