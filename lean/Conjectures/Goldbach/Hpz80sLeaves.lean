import Mathlib

open scoped BigOperators

-- Degree zero means constant, and each translation difference lowers the degree.
private def hpzDegree {V : Type*} [AddCommGroup V] : ℕ → (V → ZMod 2) → Prop
  | 0, f => ∀ v x, f (x + v) = f x
  | d + 1, f => ∀ v, hpzDegree d (fun x => f (x + v) + f x)

private theorem hpzDegreeConst {V : Type*} [AddCommGroup V] (d : ℕ) (a : ZMod 2) :
    hpzDegree d (fun _ : V => a) := by
  induction d generalizing a with
  | zero => intro v x; rfl
  | succ d ih => intro v; exact ih (a + a)

private theorem hpzDegreeNext {V : Type*} [AddCommGroup V] {d : ℕ} {f : V → ZMod 2}
    (h : hpzDegree d f) : hpzDegree (d + 1) f := by
  induction d generalizing f with
  | zero =>
    intro v
    have he : (fun x => f (x + v) + f x) = (fun _ => 0) := by
      funext x
      rw [h v x, CharTwo.add_self_eq_zero]
    rw [he]
    exact hpzDegreeConst 0 0
  | succ d ih =>
    intro v
    exact ih (h v)

private theorem hpzDegreeMono {V : Type*} [AddCommGroup V] {a b : ℕ} {f : V → ZMod 2}
    (hab : a ≤ b) (h : hpzDegree a f) : hpzDegree b f := by
  induction hab with
  | refl => exact h
  | step _ ih => exact hpzDegreeNext ih

private theorem hpzDegreeAdd {V : Type*} [AddCommGroup V] {d : ℕ} {f g : V → ZMod 2}
    (hf : hpzDegree d f) (hg : hpzDegree d g) : hpzDegree d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero =>
    intro v x
    change f (x + v) + g (x + v) = f x + g x
    rw [hf v x, hg v x]
  | succ d ih =>
    intro v
    have he :
        (fun x => (f (x + v) + g (x + v)) + (f x + g x)) =
        (fun x => (f (x + v) + f x) + (g (x + v) + g x)) := by
      funext x
      ac_rfl
    rw [he]
    exact ih (hf v) (hg v)

private theorem hpzDegreeTranslate {V : Type*} [AddCommGroup V] {d : ℕ} {f : V → ZMod 2}
    (w : V) (h : hpzDegree d f) : hpzDegree d (fun x => f (x + w)) := by
  induction d generalizing f with
  | zero =>
    intro v x
    change f (x + v + w) = f (x + w)
    rw [add_right_comm x v w]
    exact h v (x + w)
  | succ d ih =>
    intro v
    have he :
        (fun x => f (x + v + w) + f (x + w)) =
        (fun x => f (x + w + v) + f (x + w)) := by
      funext x
      rw [add_right_comm x v w]
    rw [he]
    exact ih (h v)

private theorem hpzDegreeMulInvariant {V : Type*} [AddCommGroup V] {d : ℕ} {f g : V → ZMod 2}
    (hf : hpzDegree 0 f) (hg : hpzDegree d g) : hpzDegree d (fun x => f x * g x) := by
  induction d generalizing g with
  | zero =>
    intro v x
    change f (x + v) * g (x + v) = f x * g x
    rw [hf v x, hg v x]
  | succ d ih =>
    intro v
    have he :
        (fun x => f (x + v) * g (x + v) + f x * g x) =
        (fun x => f x * (g (x + v) + g x)) := by
      funext x
      rw [hf v x, mul_add]
    rw [he]
    exact ih (hg v)

private theorem hpzDegreeMul {V : Type*} [AddCommGroup V] {a b : ℕ} {f g : V → ZMod 2}
    (hf : hpzDegree a f) (hg : hpzDegree b g) : hpzDegree (a + b) (fun x => f x * g x) := by
  induction a generalizing b f g with
  | zero => simpa only [Nat.zero_add] using hpzDegreeMulInvariant hf hg
  | succ a iha =>
    induction b generalizing f g with
    | zero => simpa only [Nat.add_zero, mul_comm] using hpzDegreeMulInvariant hg hf
    | succ b ihb =>
      rw [Nat.succ_add a (b + 1)]
      change ∀ v, hpzDegree (a + b + 1) (fun x => f (x + v) * g (x + v) + f x * g x)
      intro v
      have hl : hpzDegree (a + b + 1) (fun x => (f (x + v) + f x) * g (x + v)) :=
        iha (hf v) (hpzDegreeTranslate v hg)
      have hr := ihb hf (hg v)
      rw [Nat.succ_add] at hr
      have he :
          (fun x => (f (x + v) + f x) * g (x + v) + f x * (g (x + v) + g x)) =
          (fun x => f (x + v) * g (x + v) + f x * g x) := by
        funext x
        calc
          _ = f (x + v) * g (x + v) + f x * g x +
                (f x * g (x + v) + f x * g (x + v)) := by ring
          _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
      rw [← he]
      exact hpzDegreeAdd hl hr

private theorem hpzDegreeSum {V ι : Type*} [AddCommGroup V] (s : Finset ι) {d : ℕ}
    (f : ι → V → ZMod 2) (h : ∀ i ∈ s, hpzDegree d (f i)) :
    hpzDegree d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (hpzDegreeConst d 0 : hpzDegree d (fun _ : V => 0))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact hpzDegreeAdd (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem hpzDegreeProd {V ι : Type*} [AddCommGroup V] (s : Finset ι) (d : ι → ℕ)
    (f : ι → V → ZMod 2) (h : ∀ i ∈ s, hpzDegree (d i) (f i)) :
    hpzDegree (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using
      (hpzDegreeConst 0 1 : hpzDegree 0 (fun _ : V => 1))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact hpzDegreeMul (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem hpzDegreeCoord {n : ℕ} (i : Fin n) : hpzDegree 1 (fun x : Fin n → ZMod 2 => x i) := by
  intro v
  have he : (fun x : Fin n → ZMod 2 => (x + v) i + x i) = (fun _ => v i) := by
    funext x
    change (x i + v i) + x i = v i
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  rw [he]
  exact hpzDegreeConst 0 (v i)

private theorem hpzRecordDegree {n D q : ℕ} (d : Fin q → ℕ) (c : Fin q → Finset (Fin n) → ZMod 2)
    (hD : (∑ j, d j) ≤ D)
    (hc : ∀ j (I : Finset (Fin n)), d j < I.card → c j I = 0) :
    hpzDegree D (fun x : Fin n → ZMod 2 =>
      ∏ j, (1 + ∑ I : Finset (Fin n), c j I * ∏ i ∈ I, x i)) := by
  classical
  apply hpzDegreeMono hD
  apply hpzDegreeProd
  intro j _
  apply hpzDegreeAdd (hpzDegreeConst (d j) 1)
  apply hpzDegreeSum
  intro I _
  by_cases hi : I.card ≤ d j
  · apply hpzDegreeMono hi
    have hm : hpzDegree I.card (fun x : Fin n → ZMod 2 => ∏ i ∈ I, x i) := by
      simpa using hpzDegreeProd I (fun _ => 1) (fun i (x : Fin n → ZMod 2) => x i) (fun i _ => hpzDegreeCoord i)
    exact hpzDegreeMulInvariant (hpzDegreeConst 0 (c j I)) hm
  · simpa only [hc j I (Nat.lt_of_not_ge hi), zero_mul] using
      (hpzDegreeConst (d j) 0 : hpzDegree (d j) (fun _ : Fin n → ZMod 2 => 0))

private theorem hpzBitCases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hb := a.val_lt
  have hv : a.val = 0 ∨ a.val = 1 := by omega
  exact hv.imp (a.val_eq_zero.mp) ((ZMod.val_eq_one (by decide) a).mp)

private theorem hpzRecordOneAddNeZero (a : ZMod 2) : 1 + a ≠ 0 ↔ a = 0 := by
  rcases hpzBitCases a with h | h
  · simp [h]
  · rw [h, CharTwo.add_self_eq_zero]
    simp

private theorem hpzRecordProductNeZero {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    (∏ j, (1 + f j)) ≠ 0 ↔ ∀ j, f j = 0 := by
  constructor
  · intro hp j
    apply (hpzRecordOneAddNeZero (f j)).mp
    intro hz
    exact hp (Finset.prod_eq_zero (Finset.mem_univ j) hz)
  · intro hj
    have hp : (∏ j, (1 + f j)) = 1 :=
      Finset.prod_eq_one (fun j _ => by rw [hj j, add_zero])
    rw [hp]
    exact one_ne_zero

private def hpzIns {n : ℕ} (i : Fin (n+1)) (b : ZMod 2)
    (x : Fin n → ZMod 2) : Fin (n+1) → ZMod 2 :=
  Fin.insertNth (α := fun _ => ZMod 2) i b x

private def hpzDrop {n : ℕ} (i : Fin (n+1))
    (x : Fin (n+1) → ZMod 2) : Fin n → ZMod 2 :=
  Fin.removeNth i x

private theorem hpzInsAt {n : ℕ} (i : Fin (n+1)) (b : ZMod 2)
    (x : Fin n → ZMod 2) : hpzIns i b x i = b :=
  Fin.insertNth_apply_same (α := fun _ => ZMod 2) i b x

private theorem hpzInsDrop {n : ℕ} (i : Fin (n+1))
    (x : Fin (n+1) → ZMod 2) : hpzIns i (x i) (hpzDrop i x) = x :=
  Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩

private theorem hpzInsAdd {n : ℕ} (i : Fin (n+1)) (b c : ZMod 2)
    (x y : Fin n → ZMod 2) :
    hpzIns i (b+c) (x+y) = hpzIns i b x + hpzIns i c y :=
  Fin.insertNth_binop (α := fun _ => ZMod 2) (fun _ a d => a + d) i b c x y

private theorem hpzInsInj {n : ℕ} (i : Fin (n+1)) (b : ZMod 2) :
    Function.Injective (hpzIns i b) :=
  Fin.insertNth_right_injective (α := fun _ => ZMod 2) (p := i) b

private theorem hpzSliceCard {n : ℕ} (i : Fin (n+1))
    (f : (Fin (n+1) → ZMod 2) → ZMod 2) :
    (Finset.univ.filter fun x => f x ≠ 0).card =
      (Finset.univ.filter fun x => f (hpzIns i 0 x) ≠ 0).card +
      (Finset.univ.filter fun x => f (hpzIns i 1 x) ≠ 0).card := by
  classical
  let s (b : ZMod 2) := Finset.univ.filter fun x => f (hpzIns i b x) ≠ 0
  let e (b : ZMod 2) : (Fin n → ZMod 2) ↪ (Fin (n+1) → ZMod 2) :=
    ⟨hpzIns i b, hpzInsInj i b⟩
  have hm (b : ZMod 2) (x : Fin (n+1) → ZMod 2) :
      x ∈ (s b).map (e b) ↔ x i = b ∧ f x ≠ 0 := by
    constructor
    · rintro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
      exact ⟨hpzInsAt i b y, (Finset.mem_filter.mp hy).2⟩
    · rintro ⟨hx, hfx⟩
      have heq : hpzIns i b (hpzDrop i x) = x := by rw [← hx, hpzInsDrop]
      exact Finset.mem_map.mpr ⟨hpzDrop i x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hfx⟩, heq⟩
  have hu : (Finset.univ.filter fun x => f x ≠ 0) =
      (s 0).map (e 0) ∪ (s 1).map (e 1) := by
    ext x
    rw [Finset.mem_union, hm, hm]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => (hpzBitCases (x i)).elim (fun h => Or.inl ⟨h, hx⟩)
      (fun h => Or.inr ⟨h, hx⟩), fun h => h.elim And.right And.right⟩
  have hd : Disjoint ((s 0).map (e 0)) ((s 1).map (e 1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact zero_ne_one (((hm 0 x).mp hx).1.symm.trans ((hm 1 x).mp hy).1)
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]

private def hpzSupp {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun x => f x ≠ 0)

private theorem hpzMemSupp {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} {x : Fin n → ZMod 2} :
    x ∈ hpzSupp f ↔ f x ≠ 0 := by
  simp only [hpzSupp, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem hpzDegreeSlice {n d : ℕ} {f : (Fin (n+1) → ZMod 2) → ZMod 2}
    (hf : hpzDegree d f) (i : Fin (n+1)) (b : ZMod 2) :
    hpzDegree d (fun x => f (hpzIns i b x)) := by
  induction d generalizing f with
  | zero =>
    intro v x
    simpa only [← hpzInsAdd, add_zero] using hf (hpzIns i 0 v) (hpzIns i b x)
  | succ d ih =>
    intro v
    have hh := ih (hf (hpzIns i 0 v))
    simpa only [← hpzInsAdd, add_zero] using hh

private theorem hpzFullSupport {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (h : ∀ v x, f (x+v) = f x) (hne : (hpzSupp f).Nonempty) :
    (hpzSupp f).card = 2^n := by
  obtain ⟨a, ha⟩ := hne
  have he : hpzSupp f = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    apply hpzMemSupp.mpr
    have hx := h (x-a) a
    rw [add_comm a, sub_add_cancel] at hx
    rw [hx]
    exact hpzMemSupp.mp ha
  rw [he, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private theorem hpzSelfSum {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  rw [← two_mul]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_mul]

private theorem hpzShiftTwice {n : ℕ} (x v : Fin n → ZMod 2) : x + v + v = x := by
  rw [add_assoc, hpzSelfSum, add_zero]

-- A translation difference is supported on the points lost under the shift and their translates.
private theorem hpzDifferenceBound {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (T : Finset (Fin n → ZMod 2)) (v : Fin n → ZMod 2)
    (hsub : T ⊆ hpzSupp f) (hstay : ∀ x ∈ T, x + v ∈ T) :
    (hpzSupp (fun x => f (x + v) + f x)).card ≤ 2 * ((hpzSupp f).card - T.card) := by
  let S := hpzSupp f
  let L := S.filter (fun x => f (x + v) = 0)
  let R := L.image (fun x => x + v)
  have hL : L ⊆ S \ T := by
    intro x hx
    obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨hxS, fun hxT => ?_⟩
    have hs := hsub (hstay x hxT)
    exact (Finset.mem_filter.mp hs).2 hx0
  have hrc : R.card = L.card :=
    Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)
  have hcov : hpzSupp (fun x => f (x + v) + f x) ⊆ L ∪ R := by
    intro x hx
    have hne := (Finset.mem_filter.mp hx).2
    change f (x + v) + f x ≠ 0 at hne
    rcases hpzBitCases (f x) with hzero | hone
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨x + v, Finset.mem_filter.mpr ⟨?_, ?_⟩, hpzShiftTwice x v⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hzero, add_zero] using hne⟩
      · rwa [hpzShiftTwice]
    · have hzero' : f (x + v) = 0 := by
        rcases hpzBitCases (f (x + v)) with h | h
        · exact h
        · exact False.elim (hne (by rw [h, hone, CharTwo.add_self_eq_zero]))
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hone.trans_ne one_ne_zero⟩, hzero'⟩
  have hcount := (Finset.card_le_card hcov).trans (Finset.card_union_le L R)
  have hcountL := Finset.card_le_card hL
  rw [Finset.card_sdiff_of_subset hsub] at hcountL
  rw [hrc] at hcount
  omega

private theorem hpzWeightLower {n D : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : hpzDegree D f) (hne : (hpzSupp f).Nonempty) :
    2^(n-D) ≤ (hpzSupp f).card := by
  classical
  induction D generalizing f with
  | zero =>
    simpa only [Nat.sub_zero, hpzFullSupport hf hne] using (le_refl (2^n : ℕ))
  | succ d ih =>
    by_cases hdn : d+1 ≤ n
    · by_cases hconst : ∀ v x, f (x+v) = f x
      · rw [hpzFullSupport hconst hne]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      · obtain ⟨v, hv⟩ := not_forall.mp hconst
        obtain ⟨x, hx⟩ := not_forall.mp hv
        have hg : (hpzSupp (fun x => f (x+v) + f x)).Nonempty :=
          ⟨x, hpzMemSupp.mpr (fun hz => hx (CharTwo.add_eq_zero.mp hz))⟩
        have hdiff := hpzDifferenceBound f ∅ v (Finset.empty_subset _) (by simp)
        rw [Finset.card_empty, Nat.sub_zero] at hdiff
        have hsum := (ih (hf v) hg).trans hdiff
        have he : n-d = (n-(d+1))+1 := by omega
        rw [he, pow_succ] at hsum
        omega
    · have he : n-(d+1) = 0 := by omega
      rw [he, pow_zero]
      exact hne.card_pos

-- A ternary-closed subset forces a small support invariant under its pairwise sums
-- to be the union of two of its translates.
private theorem hpzTwoCosets {V : Type*} [AddCommGroup V] [DecidableEq V]
    (hself : ∀ v : V, v + v = 0) (S T : Finset V) (a : V) (ha : a ∈ T)
    (hsub : T ⊆ S) (hclosed : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + y + z ∈ T)
    (hperiod : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ S, z + (x + y) ∈ S)
    (hlo : 2 * T.card ≤ S.card) (hhi : S.card < 3 * T.card) :
    S.card = 2 * T.card ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z ∈ S := by
  let C (x : V) : Finset V := T.image (fun t => x + a + t)
  have hcard (x : V) : (C x).card = T.card :=
    Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hCs {x : V} (hx : x ∈ S) : C x ⊆ S := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    simpa only [add_assoc] using hperiod a ha t ht x hx
  have hCa : C a = T := by
    ext t
    constructor
    · intro ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      simpa only [hself, zero_add] using hu
    · intro ht
      exact Finset.mem_image.mpr ⟨t, ht, by simp only [hself, zero_add]⟩
  have hmeet {x y p : V} (hp : p ∈ C x) (hq : p ∈ C y) : x ∈ C y := by
    obtain ⟨t, ht, htp⟩ := Finset.mem_image.mp hp
    obtain ⟨u, hu, hup⟩ := Finset.mem_image.mp hq
    refine Finset.mem_image.mpr ⟨a + u + t, hclosed a ha u hu t ht, ?_⟩
    calc
      y + a + (a + u + t) = y + a + u + (a + t) := by abel
      _ = x + a + t + (a + t) := by rw [hup, ← htp]
      _ = x := by rw [add_assoc x a t, add_assoc x, hself, add_zero]
  have hdis {x y : V} (h : x ∉ C y) : Disjoint (C x) (C y) :=
    Finset.disjoint_left.mpr (fun _ hp hq => h (hmeet hp hq))
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hb : ∃ b ∈ S, b ∉ T := by
    by_contra! hall
    have hle : S.card ≤ T.card := Finset.card_le_card hall
    omega
  obtain ⟨b, hb, hbt⟩ := hb
  have hba : Disjoint (C b) (C a) := hdis (by simpa only [hCa] using hbt)
  have hcover : S = C a ∪ C b := by
    apply Finset.Subset.antisymm _ (Finset.union_subset (hCs (hsub ha)) (hCs hb))
    intro z hz
    by_contra hn
    have hza := hdis (fun h : z ∈ C a => hn (Finset.mem_union_left _ h))
    have hzb := hdis (fun h : z ∈ C b => hn (Finset.mem_union_right _ h))
    have hzu : Disjoint (C z) (C a ∪ C b) := by
      rw [Finset.disjoint_left]
      intro p hp hpu
      rcases Finset.mem_union.mp hpu with hpa | hpb
      · exact Finset.disjoint_left.mp hza hp hpa
      · exact Finset.disjoint_left.mp hzb hp hpb
    have hcount := Finset.card_le_card
      (Finset.union_subset (hCs hz) (Finset.union_subset (hCs (hsub ha)) (hCs hb)))
    rw [Finset.card_union_of_disjoint hzu, Finset.card_union_of_disjoint hba.symm,
      hcard, hcard, hcard] at hcount
    omega
  have hpair {c x y z : V} (hx : x ∈ C c) (hy : y ∈ C c) (hz : z ∈ S) :
      z + (x + y) ∈ S := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have he : c + a + t + (c + a + u) = t + u := by
      calc
        _ = (c + a + (c + a)) + (t + u) := by abel
        _ = t + u := by rw [hself, zero_add]
    rw [he]
    exact hperiod t ht u hu z hz
  refine ⟨?_, ?_⟩
  · rw [hcover, Finset.card_union_of_disjoint hba.symm, hcard, hcard]
    omega
  · intro x hx y hy z hz
    have hx' := Finset.mem_union.mp (hcover ▸ hx)
    have hy' := Finset.mem_union.mp (hcover ▸ hy)
    have hz' := Finset.mem_union.mp (hcover ▸ hz)
    rcases hx' with hxa | hxb <;> rcases hy' with hya | hyb
    · simpa only [add_comm z] using hpair hxa hya hz
    · rcases hz' with hza | hzb
      · rw [show x + y + z = y + (x + z) by abel]
        exact hpair hxa hza hy
      · rw [add_assoc]
        exact hpair hyb hzb hx
    · rcases hz' with hza | hzb
      · rw [add_assoc]
        exact hpair hya hza hx
      · rw [show x + y + z = y + (x + z) by abel]
        exact hpair hxb hzb hy
    · simpa only [add_comm z] using hpair hxb hyb hz

private theorem hpzSupportPeriod {n D : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hD : D ≤ n) (hf : hpzDegree D f) (T : Finset (Fin n → ZMod 2))
    (hsub : T ⊆ hpzSupp f) (hhi : (hpzSupp f).card < 2^(n-D) + T.card)
    (v : Fin n → ZMod 2) (hstay : ∀ x ∈ T, x + v ∈ T) :
    ∀ x, f (x + v) = f x := by
  cases D with
  | zero => exact hf v
  | succ d =>
    intro x
    by_contra h
    have hnonzero : f (x + v) + f x ≠ 0 := fun hz => h (CharTwo.add_eq_zero.mp hz)
    have hne : (hpzSupp (fun y => f (y + v) + f y)).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonzero⟩⟩
    have hlo := hpzWeightLower (hf v) hne
    have hdiff := hpzDifferenceBound f T v hsub hstay
    have hsubcard := Finset.card_le_card hsub
    rw [show n - d = (n - (d+1)) + 1 by omega, pow_succ] at hlo
    omega

private theorem hpzSingletonShape {n : ℕ} {S : Finset (Fin n → ZMod 2)} (h : S.card = 1) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z ∈ S := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
  intro x hx y hy z hz
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hz,
    hpzSelfSum, zero_add]
  exact Finset.mem_singleton_self a

-- A support below the second weight has a minimal coordinate slice.
-- The pairwise sums of that slice preserve the whole support.
private theorem hpzWeightShape {n D : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hD : D ≤ n) (hf : hpzDegree D f) (hne : (hpzSupp f).Nonempty)
    (hsmall : 2 * (hpzSupp f).card < 3 * 2^(n-D)) :
    (hpzSupp f).card = 2^(n-D) ∧
      ∀ x ∈ hpzSupp f, ∀ y ∈ hpzSupp f, ∀ z ∈ hpzSupp f, x + y + z ∈ hpzSupp f := by
  induction n generalizing D with
  | zero =>
    have hc := Finset.card_pos.mpr hne
    simp only [Nat.zero_sub, pow_zero] at hsmall ⊢
    have h : (hpzSupp f).card = 1 := by omega
    exact ⟨h, hpzSingletonShape h⟩
  | succ n ih =>
    have hlo := hpzWeightLower hf hne
    by_cases hsingle : (hpzSupp f).card = 1
    · have hpow : 0 < (2 : ℕ)^(n+1-D) := Nat.pow_pos (by decide)
      exact ⟨by omega, hpzSingletonShape hsingle⟩
    have htwo : 1 < (hpzSupp f).card := by
      have := Finset.card_pos.mpr hne
      omega
    have hDn : D ≤ n := by
      by_contra! h
      have he : n + 1 - D = 0 := by omega
      rw [he, pow_zero] at hsmall
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
    have hd : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hd
    let g (b : ZMod 2) (z : Fin n → ZMod 2) := f (hpzIns i b z)
    have hins {z : Fin (n+1) → ZMod 2} (hz : z ∈ hpzSupp f) :
        hpzDrop i z ∈ hpzSupp (g (z i)) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa only [g, hpzInsDrop] using (Finset.mem_filter.mp hz).2⟩
    have hne0 : (hpzSupp (g 0)).Nonempty := by
      rcases hpzBitCases (x i) with hx0 | hx1
      · exact ⟨hpzDrop i x, hx0 ▸ hins hx⟩
      · rcases hpzBitCases (y i) with hy0 | hy1
        · exact ⟨hpzDrop i y, hy0 ▸ hins hy⟩
        · exact (hi (hx1.trans hy1.symm)).elim
    have hne1 : (hpzSupp (g 1)).Nonempty := by
      rcases hpzBitCases (x i) with hx0 | hx1
      · rcases hpzBitCases (y i) with hy0 | hy1
        · exact (hi (hx0.trans hy0.symm)).elim
        · exact ⟨hpzDrop i y, hy1 ▸ hins hy⟩
      · exact ⟨hpzDrop i x, hx1 ▸ hins hx⟩
    have hsplit : (hpzSupp f).card = (hpzSupp (g 0)).card + (hpzSupp (g 1)).card :=
      hpzSliceCard i f
    have hpow : (2 : ℕ)^(n+1-D) = 2 * 2^(n-D) := by
      rw [show n + 1 - D = n - D + 1 by omega, pow_succ, Nat.mul_comm]
    have hg (b : ZMod 2) : hpzDegree D (g b) := hpzDegreeSlice hf i b
    have hchoose : ∃ b, (hpzSupp (g b)).Nonempty ∧
        2 * (hpzSupp (g b)).card < 3 * 2^(n-D) := by
      by_cases h : 2 * (hpzSupp (g 0)).card < 3 * 2^(n-D)
      · exact ⟨0, hne0, h⟩
      · refine ⟨1, hne1, ?_⟩
        omega
    obtain ⟨b, hb, hbs⟩ := hchoose
    obtain ⟨hbc, hbclosed⟩ := ih hDn (hg b) hb hbs
    let T := (hpzSupp (g b)).image (hpzIns i b)
    have hTc : T.card = 2^(n-D) :=
      (Finset.card_image_of_injective _ (hpzInsInj i b)).trans hbc
    have hTn : T.Nonempty := hb.image _
    have hsub : T ⊆ hpzSupp f := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    have hTclosed : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + y + z ∈ T := by
      intro v hv w hw z hz
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨v₀ + w₀ + z₀, hbclosed v₀ hv₀ w₀ hw₀ z₀ hz₀, ?_⟩
      conv_lhs =>
        rw [← show b + b + b = b by rw [CharTwo.add_self_eq_zero, zero_add]]
        rw [hpzInsAdd, hpzInsAdd]
    have hp : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ hpzSupp f, z + (x + y) ∈ hpzSupp f := by
      intro x hx y hy z hz
      have hstay : ∀ w ∈ T, w + (x + y) ∈ T := by
        intro w hw
        rw [← add_assoc]
        exact hTclosed w hw x hx y hy
      have he := hpzSupportPeriod hD hf T hsub (by omega) (x + y) hstay z
      exact hpzMemSupp.mpr (by simpa only [he] using hpzMemSupp.mp hz)
    obtain ⟨a, ha⟩ := hTn
    obtain ⟨hc, hclosed⟩ :=
      hpzTwoCosets hpzSelfSum (hpzSupp f) T a ha hsub hTclosed hp (by omega) (by omega)
    exact ⟨by omega, hclosed⟩

private theorem hpzPartition {X : Type*} [Fintype X] (F : Finset (Finset X))
    (good : Finset X → Prop) [DecidablePred good] (b : ℕ)
    (hcover : ∀ x : X, ∃! A, A ∈ F ∧ x ∈ A)
    (hlower : ∀ A ∈ F, b ≤ A.card)
    (hgap : ∀ A ∈ F, good A ∨ 3 * b ≤ 2 * A.card) :
    (∑ A ∈ F.filter (fun A => ¬ good A), A.card) + 3 * F.card * b ≤
      3 * Fintype.card X := by
  classical
  have hdisj : (F : Set (Finset X)).PairwiseDisjoint id := by
    intro A hA B hB hne
    change Disjoint A B
    refine Finset.disjoint_left.mpr ?_
    intro x hxA hxB
    obtain ⟨C, _, huniq⟩ := hcover x
    exact hne ((huniq A ⟨hA, hxA⟩).trans (huniq B ⟨hB, hxB⟩).symm)
  have hUnion : F.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨A, hA, _⟩ := hcover x
    exact Finset.mem_biUnion.mpr ⟨A, hA.1, hA.2⟩
  have hTotal : (∑ A ∈ F, A.card) = Fintype.card X := by
    simpa only [hUnion, Finset.card_univ, id_eq] using (Finset.card_biUnion hdisj).symm
  have hSum := Finset.sum_le_sum (s := F) (f := fun A =>
      (if ¬ good A then A.card else 0) + 3 * b) (g := fun A => 3 * A.card)
      (fun A hA => by
        by_cases h : good A
        · simp only [h, not_true_eq_false, ite_false, zero_add]
          have := hlower A hA
          omega
        · simp only [h, not_false_eq_true, ite_true]
          have := (hgap A hA).resolve_left h
          omega)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl),
    ← Finset.mul_sum, hTotal] at hSum
  calc
    _ = (∑ A ∈ F.filter (fun A => ¬ good A), A.card) + F.card * (3 * b) := by ac_rfl
    _ ≤ _ := hSum

theorem Conjectures.Goldbach.Hpz80sLeaves : (by
  classical
  exact
    ∀ (n D : ℕ), D ≤ n →
    let X := Fin n → ZMod 2
    let record := fun (A : Finset X) =>
      ∃ (q : ℕ) (d : Fin q → ℕ) (c : Fin q → Finset (Fin n) → ZMod 2),
        (∑ j, d j) ≤ D ∧
        (∀ j (I : Finset (Fin n)), d j < I.card → c j I = 0) ∧
        (∀ x : X, x ∈ A ↔ ∀ j, (∑ I : Finset (Fin n), c j I * ∏ i ∈ I, x i) = 0)
    let flat := fun (A : Finset X) => A.card = 2^(n-D) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z ∈ A
    ∀ F : Finset (Finset X), (∀ A ∈ F, A.Nonempty ∧ record A) →
      (∀ x : X, ∃! A, A ∈ F ∧ x ∈ A) →
      (∑ A ∈ F.filter (fun A => ¬ flat A), A.card) + 3 * F.card * 2^(n-D) ≤ 3 * 2^n) := by
  classical
  intro n D hD
  dsimp only
  intro F hF hcover
  let good (A : Finset (Fin n → ZMod 2)) : Prop :=
    A.card = 2^(n-D) ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z ∈ A
  have hclass (A : Finset (Fin n → ZMod 2)) (hA : A ∈ F) :
      2^(n-D) ≤ A.card ∧ (good A ∨ 3 * 2^(n-D) ≤ 2 * A.card) := by
    obtain ⟨hne, q, d, c, hbound, hcoeff, hzero⟩ := hF A hA
    let f (x : Fin n → ZMod 2) : ZMod 2 :=
      ∏ j, (1 + ∑ I : Finset (Fin n), c j I * ∏ i ∈ I, x i)
    have hf : hpzDegree D f := hpzRecordDegree d c hbound hcoeff
    have he : A = hpzSupp f := by
      ext x
      rw [hzero x, hpzMemSupp]
      exact (hpzRecordProductNeZero (fun j => ∑ I : Finset (Fin n), c j I * ∏ i ∈ I, x i)).symm
    have hn : (hpzSupp f).Nonempty := he ▸ hne
    refine ⟨by simpa only [he] using hpzWeightLower hf hn, ?_⟩
    by_cases hlarge : 3 * 2^(n-D) ≤ 2 * A.card
    · exact Or.inr hlarge
    · apply Or.inl
      have hsmall : 2 * (hpzSupp f).card < 3 * 2^(n-D) := by
        rw [← he]
        omega
      simpa only [good, he] using hpzWeightShape hD hf hn hsmall
  have hcard : Fintype.card (Fin n → ZMod 2) = 2^n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have h := hpzPartition F good (2^(n-D)) hcover
    (fun A hA => (hclass A hA).1) (fun A hA => (hclass A hA).2)
  rw [hcard] at h
  exact h
