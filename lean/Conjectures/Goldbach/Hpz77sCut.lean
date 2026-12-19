import Mathlib

open scoped BigOperators

-- The list records the vertices visited before the endpoint.
private inductive hpz_Path {V : Type*} (edge : V → V → Prop) (start : V) :
    List V → V → Prop where
  | base : hpz_Path edge start [] start
  | step {path : List V} {p q : V} : hpz_Path edge start path p →
      edge p q → q ∉ p :: path → hpz_Path edge start (p :: path) q

private theorem hpz_path_mem {V : Type*} {edge : V → V → Prop} {s p q : V}
    {path : List V} (hp : hpz_Path edge s path p) (hq : q ∈ p :: path) :
    ∃ l, hpz_Path edge s l q := by
  induction hp with
  | base =>
      simp only [List.mem_singleton] at hq
      subst q
      exact ⟨[], hpz_Path.base⟩
  | @step path p r hp he hnew ih =>
      rcases List.mem_cons.mp hq with h | h
      · subst q
        exact ⟨p :: path, hpz_Path.step hp he hnew⟩
      · exact ih h

private theorem hpz_path_extend {V : Type*} {edge : V → V → Prop} {s p q : V}
    (hp : ∃ l, hpz_Path edge s l p) (he : edge p q) : ∃ l, hpz_Path edge s l q := by
  classical
  obtain ⟨l, hp⟩ := hp
  by_cases hq : q ∈ p :: l
  · exact hpz_path_mem hp hq
  · exact ⟨p :: l, hpz_Path.step hp he hq⟩

private def hpz_edges {m n : ℕ} (c x : Fin m × Fin n → ℕ) :
    Sum (Fin m) (Fin n) → Sum (Fin m) (Fin n) → Prop
  | .inl i, .inr j => x (i,j) < c (i,j)
  | .inr j, .inl i => 0 < x (i,j)
  | _, _ => False

private theorem hpz_sum_update {α : Type*} [DecidableEq α] [Fintype α]
    (f : α → ℕ) (a : α) (v : ℕ) :
    (∑ p, Function.update f a v p) + f a = (∑ p, f p) + v := by
  have ha : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have h₁ := Finset.sum_erase_add Finset.univ (Function.update f a v) ha
  have h₂ := Finset.sum_erase_add Finset.univ f ha
  have h₃ : (∑ p ∈ Finset.univ.erase a, Function.update f a v p) =
      ∑ p ∈ Finset.univ.erase a, f p := Finset.sum_congr rfl (fun p hp =>
    Function.update_of_ne (Finset.ne_of_mem_erase hp) v f)
  rw [h₃, Function.update_self] at h₁
  omega

private theorem hpz_row_update {m n : ℕ} (y : Fin m × Fin n → ℕ)
    (a i : Fin m) (b : Fin n) (v : ℕ) :
    (∑ j, Function.update y (a,b) v (i,j)) + (if i = a then y (a,b) else 0) =
    (∑ j, y (i,j)) + (if i = a then v else 0) := by
  by_cases hi : i = a
  · subst i
    have he : (fun j => Function.update y (a,b) v (a,j)) =
        Function.update (fun j => y (a,j)) b v := by
      funext j
      by_cases hj : j = b
      · subst j
        simp
      · simp [Function.update_of_ne, hj]
    simp only
    rw [he]
    exact hpz_sum_update (fun j => y (a,j)) b v
  · simp only [ite_eq_right hi, Nat.add_zero]
    exact Finset.sum_congr rfl (fun j _ =>
      Function.update_of_ne (fun h => hi (congrArg Prod.fst h)) v y)

private theorem hpz_col_update {m n : ℕ} (y : Fin m × Fin n → ℕ)
    (a : Fin m) (b j : Fin n) (v : ℕ) :
    (∑ i, Function.update y (a,b) v (i,j)) + (if j = b then y (a,b) else 0) =
    (∑ i, y (i,j)) + (if j = b then v else 0) := by
  by_cases hj : j = b
  · subst j
    have he : (fun i => Function.update y (a,b) v (i,b)) =
        Function.update (fun i => y (i,b)) a v := by
      funext i
      by_cases hi : i = a
      · subst i
        simp
      · simp [Function.update_of_ne, hi]
    simp only
    rw [he]
    exact hpz_sum_update (fun i => y (i,b)) a v
  · simp only [ite_eq_right hj, Nat.add_zero]
    exact Finset.sum_congr rfl (fun i _ =>
      Function.update_of_ne (fun h => hj (congrArg Prod.snd h)) v y)

private theorem hpz_update_ok {m n : ℕ} (c x y : Fin m × Fin n → ℕ)
    (a : Fin m) (b : Fin n) (v : ℕ) (p q : Sum (Fin m) (Fin n))
    (path : List (Sum (Fin m) (Fin n)))
    (hy : ∀ t, y t ≤ c t)
    (hu : ∀ i j, Sum.inl i ∉ p :: path ∨ Sum.inr j ∉ p :: path → y (i,j) = x (i,j))
    (ha : Sum.inl a ∈ q :: p :: path) (hb : Sum.inr b ∈ q :: p :: path)
    (hv : v ≤ c (a,b)) :
    (∀ t, Function.update y (a,b) v t ≤ c t) ∧
    (∀ i j, Sum.inl i ∉ q :: p :: path ∨ Sum.inr j ∉ q :: p :: path →
      Function.update y (a,b) v (i,j) = x (i,j)) := by
  constructor
  · intro t
    by_cases ht : t = (a,b)
    · subst t
      simpa only [Function.update_self] using hv
    · rw [Function.update_of_ne ht]
      exact hy t
  · intro i j h
    have ht : (i,j) ≠ (a,b) := by
      intro he
      have hi : i = a := congrArg Prod.fst he
      have hj : j = b := congrArg Prod.snd he
      subst i
      subst j
      exact h.elim (fun hi => hi ha) (fun hj => hj hb)
    rw [Function.update_of_ne ht]
    exact hu i j (h.imp (fun hi hm => hi (List.mem_cons_of_mem _ hm))
      (fun hj hm => hj (List.mem_cons_of_mem _ hm)))

-- Along a residual path, only the starting row and the current endpoint can change their totals.
private theorem hpz_path_update {m n : ℕ} (c x : Fin m × Fin n → ℕ)
    (hx : ∀ p, x p ≤ c p) (s : Fin m) {v : Sum (Fin m) (Fin n)} {path}
    (hp : hpz_Path (hpz_edges c x) (Sum.inl s) path v) :
    ∃ y : Fin m × Fin n → ℕ, (∀ t, y t ≤ c t) ∧
      (∀ i j, Sum.inl i ∉ v :: path ∨ Sum.inr j ∉ v :: path → y (i,j) = x (i,j)) ∧
      (∀ i, (∑ j, y (i,j)) + (if v = Sum.inl i then 1 else 0) =
        (∑ j, x (i,j)) + (if s = i then 1 else 0)) ∧
      (∀ j, (∑ i, y (i,j)) = (∑ i, x (i,j)) + (if v = Sum.inr j then 1 else 0)) := by
  induction hp with
  | base => exact ⟨x, hx, fun _ _ _ => rfl, by simp, by simp⟩
  | @step path p q hp he hnew ih =>
      obtain ⟨y, hy, hu, hr, hc⟩ := ih
      cases p with
      | inl a =>
        cases q with
        | inl b => exact False.elim he
        | inr b =>
          change x (a,b) < c (a,b) at he
          have heq := hu a b (Or.inr hnew)
          let w := y (a,b) + 1
          have hw : w ≤ c (a,b) := by dsimp [w]; omega
          have hok := hpz_update_ok c x y a b w (.inl a) (.inr b) path hy hu
            (by simp) (by simp) hw
          refine ⟨Function.update y (a,b) w, hok.1, hok.2, ?_, ?_⟩
          · intro i
            have h := hpz_row_update y a i b w
            have hprev := hr i
            dsimp only [w] at h ⊢
            by_cases hi : i = a
            · subst i
              simp at h hprev ⊢
              omega
            · simp [hi, Ne.symm hi] at h hprev ⊢
              omega
          · intro j
            have h := hpz_col_update y a b j w
            have hprev := hc j
            dsimp only [w] at h ⊢
            by_cases hj : j = b
            · subst j
              simp at h hprev ⊢
              omega
            · simp [hj, Ne.symm hj] at h hprev ⊢
              omega
      | inr b =>
        cases q with
        | inr a => exact False.elim he
        | inl a =>
          change 0 < x (a,b) at he
          have heq := hu a b (Or.inl hnew)
          let w := y (a,b) - 1
          have hw : w ≤ c (a,b) := by have := hy (a,b); dsimp [w]; omega
          have hok := hpz_update_ok c x y a b w (.inr b) (.inl a) path hy hu
            (by simp) (by simp) hw
          refine ⟨Function.update y (a,b) w, hok.1, hok.2, ?_, ?_⟩
          · intro i
            have h := hpz_row_update y a i b w
            have hprev := hr i
            dsimp only [w] at h ⊢
            by_cases hi : i = a
            · subst i
              simp at h hprev ⊢
              omega
            · simp [hi, Ne.symm hi] at h hprev ⊢
              omega
          · intro j
            have h := hpz_col_update y a b j w
            have hprev := hc j
            dsimp only [w] at h ⊢
            by_cases hj : j = b
            · subst j
              simp at h hprev ⊢
              omega
            · simp [hj, Ne.symm hj] at h hprev ⊢
              omega

private theorem hpz_augment {m n : ℕ} (d : ℕ) (c : Fin m × Fin n → ℕ) :
    ∃ (x : Fin m × Fin n → ℕ) (A : Finset (Fin m)) (B : Finset (Fin n)),
      (∀ p, x p ≤ c p) ∧ (∀ i, (∑ j, x (i,j)) ≤ d) ∧ (∀ j, (∑ i, x (i,j)) ≤ d) ∧
      (∀ i ∈ A, (∑ j, x (i,j)) = d) ∧ (∀ j ∈ B, (∑ i, x (i,j)) = d) ∧
      (∀ i ∈ A, ∀ j ∈ B, x (i,j) = 0) ∧ (∀ i ∉ A, ∀ j ∉ B, x (i,j) = c (i,j)) := by
  classical
  let feasible (x : Fin m × Fin n → ℕ) :=
    (∀ p, x p ≤ c p) ∧ (∀ i, (∑ j, x (i,j)) ≤ d) ∧ (∀ j, (∑ i, x (i,j)) ≤ d)
  let cand := (Finset.range ((∑ p, c p) + 1)).filter (fun t =>
    ∃ x, feasible x ∧ (∑ p, x p) = t)
  have hne : cand.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
    exact ⟨fun _ => 0, by simp [feasible], by simp⟩
  obtain ⟨x, hx, htotal⟩ := (Finset.mem_filter.mp (Finset.max'_mem cand hne)).2
  have hmax (y : Fin m × Fin n → ℕ) (hy : feasible y) : (∑ p, y p) ≤ ∑ p, x p := by
    have hbound : (∑ p, y p) ≤ ∑ p, c p :=
      Finset.sum_le_sum (fun p _ => hy.1 p)
    rw [htotal]
    exact Finset.le_max' cand _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hbound), y, hy, rfl⟩)
  let reach (v : Sum (Fin m) (Fin n)) : Prop :=
    ∃ s : Fin m, (∑ j, x (s,j)) < d ∧ ∃ l, hpz_Path (hpz_edges c x) (.inl s) l v
  have hreach {v w : Sum (Fin m) (Fin n)} (hv : reach v) (he : hpz_edges c x v w) : reach w := by
    obtain ⟨s, hs, hp⟩ := hv
    exact ⟨s, hs, hpz_path_extend hp he⟩
  have hcol (t : Fin n) (ht : reach (.inr t)) : (∑ i, x (i,t)) = d := by
    by_contra hne'
    have ht' : (∑ i, x (i,t)) < d := lt_of_le_of_ne (hx.2.2 t) hne'
    obtain ⟨s, hs, l, hp⟩ := ht
    obtain ⟨y, hy, _, hr, hc⟩ := hpz_path_update c x hx.1 s hp
    have hrow (i : Fin m) : (∑ j, y (i,j)) = (∑ j, x (i,j)) + (if s = i then 1 else 0) := by
      simpa using hr i
    have hyv : feasible y := by
      refine ⟨hy, ?_, ?_⟩
      · intro i
        rw [hrow]
        split
        · rename_i he
          subst i
          omega
        · simpa using hx.2.1 i
      · intro j
        rw [hc]
        simp only [Sum.inr.injEq]
        split
        · rename_i he
          subst j
          omega
        · simpa using hx.2.2 j
    have hbetter : (∑ p, y p) = (∑ p, x p) + 1 := by
      simp only [Fintype.sum_prod_type, hrow, Finset.sum_add_distrib]
      congr 1
      simp
    have hn := hmax y hyv
    omega
  -- Unreachable rows and reachable columns form the tight cut.
  let A := Finset.univ.filter (fun i : Fin m => ¬reach (.inl i))
  let B := Finset.univ.filter (fun j : Fin n => reach (.inr j))
  have hA (i : Fin m) : i ∈ A ↔ ¬reach (.inl i) := by simp [A]
  have hB (j : Fin n) : j ∈ B ↔ reach (.inr j) := by simp [B]
  refine ⟨x, A, B, hx.1, hx.2.1, hx.2.2, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_contra hn
    have hi' := lt_of_le_of_ne (hx.2.1 i) hn
    exact (hA i).mp hi ⟨i, hi', [], hpz_Path.base⟩
  · intro j hj
    exact hcol j ((hB j).mp hj)
  · intro i hi j hj
    by_contra hn
    have hp : hpz_edges c x (.inr j) (.inl i) := Nat.pos_of_ne_zero hn
    exact (hA i).mp hi (hreach ((hB j).mp hj) hp)
  · intro i hi j hj
    by_contra hn
    have hp : hpz_edges c x (.inl i) (.inr j) := lt_of_le_of_ne (hx.1 (i,j)) hn
    have hi' : reach (.inl i) := not_not.mp (fun h => hi ((hA i).mpr h))
    exact hj ((hB j).mpr (hreach hi' hp))

private theorem hpz_sum_cut {m n : ℕ} (x : Fin m × Fin n → ℕ)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    (∑ p, x p) = (∑ i ∈ A, ∑ j, x (i,j)) +
      (∑ j ∈ B, ∑ i ∈ Aᶜ, x (i,j)) + (∑ p ∈ Aᶜ ×ˢ Bᶜ, x p) := by
  calc
    (∑ p, x p) = (∑ i, ∑ j, x (i,j)) := Fintype.sum_prod_type x
    _ = (∑ i ∈ A, ∑ j, x (i,j)) + ∑ i ∈ Aᶜ, ∑ j, x (i,j) :=
      (Finset.sum_add_sum_compl A _).symm
    _ = (∑ i ∈ A, ∑ j, x (i,j)) +
          ((∑ i ∈ Aᶜ, ∑ j ∈ B, x (i,j)) + ∑ i ∈ Aᶜ, ∑ j ∈ Bᶜ, x (i,j)) := by
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl B _).symm
    _ = _ := by
      rw [Finset.sum_product, add_assoc]
      rw [Finset.sum_comm (s := Aᶜ) (t := B)]

private theorem hpz_cut_bound {m n d : ℕ} (cap x : Fin m × Fin n → ℕ)
    (hcap : ∀ p, x p ≤ cap p) (hrow : ∀ i, (∑ j, x (i,j)) ≤ d)
    (hcol : ∀ j, (∑ i, x (i,j)) ≤ d) (A : Finset (Fin m)) (B : Finset (Fin n)) :
    (∑ p, x p) ≤ d * (A.card + B.card) + (∑ p ∈ Aᶜ ×ˢ Bᶜ, cap p) := by
  have hr : (∑ i ∈ A, ∑ j, x (i,j)) ≤ ∑ _i ∈ A, d :=
    Finset.sum_le_sum fun i _ => hrow i
  have hc : (∑ j ∈ B, ∑ i ∈ Aᶜ, x (i,j)) ≤ ∑ _j ∈ B, d := by
    apply Finset.sum_le_sum
    intro j _
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _) (f := fun i => x (i,j))).trans (hcol j)
  have he : (∑ p ∈ Aᶜ ×ˢ Bᶜ, x p) ≤ ∑ p ∈ Aᶜ ×ˢ Bᶜ, cap p :=
    Finset.sum_le_sum fun p _ => hcap p
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm A.card] at hr
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm B.card] at hc
  rw [hpz_sum_cut x A B, Nat.mul_add]
  omega

private theorem hpz_cut_eq {m n d : ℕ} (cap x : Fin m × Fin n → ℕ)
    (A : Finset (Fin m)) (B : Finset (Fin n))
    (hrow : ∀ i ∈ A, (∑ j, x (i,j)) = d) (hcol : ∀ j ∈ B, (∑ i, x (i,j)) = d)
    (hzero : ∀ i ∈ A, ∀ j ∈ B, x (i,j) = 0)
    (hcap : ∀ i ∉ A, ∀ j ∉ B, x (i,j) = cap (i,j)) :
    (∑ p, x p) = d * (A.card + B.card) + (∑ p ∈ Aᶜ ×ˢ Bᶜ, cap p) := by
  have hr : (∑ i ∈ A, ∑ j, x (i,j)) = ∑ _i ∈ A, d :=
    Finset.sum_congr rfl hrow
  have hc : (∑ j ∈ B, ∑ i ∈ Aᶜ, x (i,j)) = ∑ _j ∈ B, d := by
    apply Finset.sum_congr rfl
    intro j hj
    have hz : (∑ i ∈ A, x (i,j)) = 0 := Finset.sum_eq_zero fun i hi => hzero i hi j hj
    have hs := Finset.sum_add_sum_compl A (fun i => x (i,j))
    simpa [hz, hcol j hj] using hs
  have he : (∑ p ∈ Aᶜ ×ˢ Bᶜ, x p) = ∑ p ∈ Aᶜ ×ˢ Bᶜ, cap p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hm := Finset.mem_product.mp hp
    exact hcap p.1 (Finset.mem_compl.mp hm.1) p.2 (Finset.mem_compl.mp hm.2)
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm A.card] at hr
  rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm B.card] at hc
  rw [hpz_sum_cut x A B, hr, hc, he, Nat.mul_add]

-- Choose the requested number of highest-capacity cells, allowing ties.
private theorem hpz_largest {α : Type*} [DecidableEq α] (c : α → ℕ)
    (k : ℕ) (R : Finset α) (hk : k ≤ R.card) :
    ∃ D : Finset α, D ⊆ R ∧ D.card = k ∧
      ∀ p ∈ R \ D, ∀ q ∈ D, c p ≤ c q := by
  induction k generalizing R with
  | zero =>
      exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
      have hR : R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image R c hR
      have herase : (R.erase a).card = R.card - 1 := Finset.card_erase_of_mem ha
      obtain ⟨E, hE, hcard, horder⟩ := ih (R.erase a) (by omega)
      have haE : a ∉ E := fun h => (Finset.mem_erase.mp (hE h)).1 rfl
      refine ⟨insert a E, ?_, ?_, ?_⟩
      · exact Finset.insert_subset ha (hE.trans (Finset.erase_subset _ _))
      · rw [Finset.card_insert_of_notMem haE, hcard]
      · intro p hp q hq
        obtain ⟨hpR, hpE⟩ := Finset.mem_sdiff.mp hp
        rcases Finset.mem_insert.mp hq with rfl | hqE
        · exact hamax _ hpR
        · have hpa : p ≠ a := fun h => hpE (Finset.mem_insert.mpr (Or.inl h))
          have hpE' : p ∉ E := fun h => hpE (Finset.mem_insert.mpr (Or.inr h))
          exact horder _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hpa, hpR⟩, hpE'⟩) _ hqE

private theorem hpz_clip {α : Type*} [Fintype α] [DecidableEq α]
    (R : Finset α) (c : α → ℕ) (z : ℕ) :
    (∀ D : Finset α, D.card ≤ z →
      (Finset.range ((∑ p, c p) + 1)).sup (fun h => (∑ p ∈ R, min h (c p)) - z*h)
        ≤ ∑ p ∈ R \ D, c p) ∧
    ∃ D : Finset α, D.card ≤ z ∧
      (∑ p ∈ R \ D, c p) ≤
        (Finset.range ((∑ p, c p) + 1)).sup (fun h => (∑ p ∈ R, min h (c p)) - z*h) := by
  constructor
  · intro D hD
    apply Finset.sup_le
    intro h _
    have hdiff : R \ (R ∩ D) = R \ D := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hsplit :
        (∑ p ∈ R \ D, min h (c p)) + (∑ p ∈ R ∩ D, min h (c p)) =
          ∑ p ∈ R, min h (c p) := by
      rw [← hdiff]
      exact Finset.sum_sdiff (Finset.inter_subset_left : R ∩ D ⊆ R)
    have hkept : (∑ p ∈ R \ D, min h (c p)) ≤ ∑ p ∈ R \ D, c p :=
      Finset.sum_le_sum fun p _ => min_le_right h (c p)
    have hdeleted : (∑ p ∈ R ∩ D, min h (c p)) ≤ z*h := calc
      _ ≤ ∑ _p ∈ R ∩ D, h := Finset.sum_le_sum fun p _ => min_le_left h (c p)
      _ = (R ∩ D).card*h := by simp
      _ ≤ z*h := Nat.mul_le_mul_right h
        ((Finset.card_le_card (Finset.inter_subset_right : R ∩ D ⊆ D)).trans hD)
    omega
  · by_cases hz : R.card ≤ z
    · refine ⟨R, hz, ?_⟩
      simp
    · obtain ⟨D, hD, hcard, horder⟩ := hpz_largest c z R (by omega)
      have hdiff : (R \ D).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff_of_subset hD, hcard]
        omega
      obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (R \ D) c hdiff
      let h := c a
      have hH : h ≤ ∑ p, c p := Finset.single_le_sum (fun p _ => Nat.zero_le (c p))
        (Finset.mem_univ a)
      have hkept : (∑ p ∈ R \ D, min h (c p)) = ∑ p ∈ R \ D, c p :=
        Finset.sum_congr rfl fun p hp => min_eq_right (hamax _ hp)
      have hdeleted : (∑ p ∈ D, min h (c p)) = z*h := calc
        _ = ∑ _p ∈ D, h := Finset.sum_congr rfl fun p hp => min_eq_left (horder _ ha _ hp)
        _ = z*h := by simp [hcard]
      have hsplit := Finset.sum_sdiff (f := fun p => min h (c p)) hD
      rw [hkept, hdeleted] at hsplit
      refine ⟨D, hcard.le, ?_⟩
      have hsup : ((∑ p ∈ R, min h (c p)) - z*h) ≤
        (Finset.range ((∑ p, c p) + 1)).sup (fun t => (∑ p ∈ R, min t (c p)) - z*t) :=
        Finset.le_sup (f := fun t : ℕ => (∑ p ∈ R, min t (c p)) - z*t)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hH))
      omega

theorem Conjectures.Goldbach.Hpz77sCut : (by
  classical
  exact
    ∀ (m n d z : ℕ) (c : Fin m × Fin n → ℕ),
      let R := fun (A : Finset (Fin m)) (B : Finset (Fin n)) => Aᶜ ×ˢ Bᶜ
      let H := ∑ p, c p
      let pay := fun (A : Finset (Fin m)) (B : Finset (Fin n)) => d*(A.card+B.card) +
        (Finset.range (H+1)).sup (fun h => (∑ p ∈ R A B, min h (c p)) - z*h)
      let ok := fun (D : Finset (Fin m × Fin n)) (x : Fin m × Fin n → ℕ) =>
        (∀ p, x p ≤ c p ∧ (p ∈ D → x p = 0)) ∧
        (∀ i, (∑ j, x (i,j)) ≤ d) ∧ (∀ j, (∑ i, x (i,j)) ≤ d)
      ∃ A B, (∀ U V, pay A B ≤ pay U V) ∧
        (∀ D : Finset (Fin m × Fin n), D.card ≤ z → ∃ x, ok D x ∧ pay A B ≤ ∑ p, x p) ∧
        ∃ D : Finset (Fin m × Fin n), D.card ≤ z ∧ ∀ x, ok D x → (∑ p, x p) ≤ pay A B) := by
  classical
  intro m n d z c R H pay ok
  let cap (D : Finset (Fin m × Fin n)) (p : Fin m × Fin n) :=
    if p ∈ D then 0 else c p
  have sum_cap (D S : Finset (Fin m × Fin n)) :
      (∑ p ∈ S, cap D p) = ∑ p ∈ S \ D, c p := by
    have hfilter : S \ D = S.filter (· ∉ D) := by
      ext p
      simp
    rw [hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ D <;> simp [cap, hp]
  have cap_ok (D : Finset (Fin m × Fin n)) (x : Fin m × Fin n → ℕ) :
      ok D x ↔ (∀ p, x p ≤ cap D p) ∧
        (∀ i, (∑ j, x (i,j)) ≤ d) ∧ (∀ j, (∑ i, x (i,j)) ≤ d) := by
    change ((∀ p, x p ≤ c p ∧ (p ∈ D → x p = 0)) ∧ _) ↔ _
    constructor
    · rintro ⟨hx, hr, hc⟩
      refine ⟨fun p => ?_, hr, hc⟩
      by_cases hp : p ∈ D
      · simp [cap, hp, (hx p).2 hp]
      · simpa [cap, hp] using (hx p).1
    · rintro ⟨hx, hr, hc⟩
      refine ⟨fun p => ?_, hr, hc⟩
      by_cases hp : p ∈ D
      · have hz : x p = 0 := by simpa [cap, hp] using hx p
        simp [hz]
      · simpa [cap, hp] using hx p
  obtain ⟨⟨A, B⟩, _, hmin⟩ :=
    (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).exists_min_image
      (fun pair => pay pair.1 pair.2) ⟨(∅, ∅), Finset.mem_univ _⟩
  have hleast (U : Finset (Fin m)) (V : Finset (Fin n)) : pay A B ≤ pay U V :=
    hmin (U, V) (Finset.mem_univ _)
  refine ⟨A, B, hleast, ?_, ?_⟩
  · intro D hD
    obtain ⟨x, U, V, hx, hr, hc, hur, hvc, hz, hcap⟩ := hpz_augment d (cap D)
    refine ⟨x, (cap_ok D x).2 ⟨hx, hr, hc⟩, ?_⟩
    calc
      pay A B ≤ pay U V := hleast U V
      _ ≤ d * (U.card + V.card) + ∑ p ∈ R U V \ D, c p := by
        have hcost := (hpz_clip (R U V) c z).1 D hD
        dsimp only [pay, H]
        omega
      _ = ∑ p, x p := by
        rw [← sum_cap]
        exact (hpz_cut_eq (cap D) x U V hur hvc hz hcap).symm
  · obtain ⟨D, hD, hcost⟩ := (hpz_clip (R A B) c z).2
    refine ⟨D, hD, fun x hx => ?_⟩
    obtain ⟨hx, hr, hc⟩ := (cap_ok D x).1 hx
    calc
      (∑ p, x p) ≤ d * (A.card + B.card) + ∑ p ∈ R A B, cap D p :=
        hpz_cut_bound (cap D) x hx hr hc A B
      _ ≤ pay A B := by
        rw [sum_cap]
        dsimp only [pay, H]
        omega
