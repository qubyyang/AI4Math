import Mathlib

private theorem orbitBound {n : ℕ} (f : Fin n → Fin n) (x : Fin n) (k : ℕ) :
    ∃ i ∈ Finset.range (n+1), f^[i] x = f^[k] x := by
  obtain ⟨a,b,hab,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n+1) => f^[i.val] x) (by simp)
  have pair : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ f^[i] x = f^[j] x := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,b,h,Nat.le_of_lt_succ b.isLt,e⟩
    · exact ⟨b,a,h,Nat.le_of_lt_succ a.isLt,e.symm⟩
  obtain ⟨i,j,hij,hj,he⟩ := pair
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ n
    · exact ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
    obtain ⟨t,ht,et⟩ := ih (k-j+i) (by omega)
    refine ⟨t,ht,et.trans ?_⟩
    rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega : j ≤ k)]

private theorem localSwap {α : Type} [DecidableEq α] {m : ℕ}
    (a b : Fin m → α) (w : Fin m → Bool) (v : α) (j : Fin m)
    (hv : v = a j ∨ v = b j)
    (hd : ∀ i, i ≠ j → ∀ u, u = a j ∨ u = b j → u ≠ a i ∧ u ≠ b i) :
    ((List.finRange m).map (fun i => if w i then Equiv.swap (a i) (b i)
      else (1 : Equiv.Perm α))).prod v =
      (if w j then Equiv.swap (a j) (b j) else (1 : Equiv.Perm α)) v := by
  let g := fun i => if w i then Equiv.swap (a i) (b i) else (1 : Equiv.Perm α)
  have fix (i) (hi : i ≠ j) (u) (hu : u = a j ∨ u = b j) : g i u = u := by
    obtain ⟨ha,hb⟩ := hd i hi u hu
    cases e : w i <;> simp [g,e, Equiv.swap_apply_def, ha,hb]
  have hp : g j v = a j ∨ g j v = b j := by
    rcases hv with rfl | rfl <;> cases hw : w j <;> simp [g,hw]
  have aux (l : List (Fin m)) (hl : l.Nodup) :
      (l.map g).prod v = if j ∈ l then g j v else v := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih hl]
      by_cases e : i = j
      · subst i
        simp [hi]
      · by_cases h : j ∈ l <;> simp [h,Ne.symm e,fix i e _ hp,fix i e _ hv]
  simpa using aux (List.finRange m) (List.nodup_finRange m)

private theorem cylinder {m : ℕ} (J : Finset (Fin m)) (w : Fin m → Bool)
    (p r : Fin m → ℝ) :
    (∑ u : Fin m → Bool, if ∀ j ∈ J, u j = w j then
      (∏ j ∈ Finset.univ \ J, if u j then p j else 1-p j) * (∏ j ∈ J, r j)
      else 0) = ∏ j ∈ J, r j := by
  classical
  let g := fun (j : Fin m) (b : Bool) => if j ∈ J then
    (if b = w j then r j else 0) else if b then p j else 1-p j
  trans ∑ u : Fin m → Bool, ∏ j, g j (u j)
  · apply Finset.sum_congr rfl
    intro u _
    split_ifs with h
    · rw [← Finset.prod_sdiff (Finset.subset_univ J) (f := fun j => g j (u j))]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => by simp [g,(Finset.mem_sdiff.mp hj).2]
      · exact Finset.prod_congr rfl fun j hj => by simp [g,hj,h j hj]
    · push Not at h
      obtain ⟨j,hj,ne⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g,hj,ne])).symm
  · rw [← Fintype.prod_sum g, ← Fintype.prod_ite_mem J r]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j ∈ J <;> cases e : w j <;> simp [g,h,e]

theorem Conjectures.EdgePublic.TothSoftPinsAndCompleteExposure : (by
  classical
  exact (∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (x : Fin n) (q : ℝ),
    0 ≤ q → q ≤ 1 →
    let V := Fin n
    let Ω := V → Bool
    let C := Finset.univ.filter (fun y : V => decide
      (∃ k ∈ Finset.range (n+1), ((fun z => π z)^[k]) x = y))
    let aux := fun ω : Ω => (π.sumCongr (Equiv.refl V)) *
      ((List.finRange n).map (fun i => if ω i then
        Equiv.swap (Sum.inl i : V ⊕ V) (Sum.inr i) else 1)).prod
    let avoid := fun ω : Ω => ∀ k : ℕ,
      ((fun z => aux ω z)^[k]) (Sum.inl x) ∉ Set.range (Sum.inr : V → V ⊕ V)
    (∀ ω : Ω, avoid ω ↔ ∀ y ∈ C, ω y = false) ∧
    (∑ ω : Ω, if avoid ω then (∏ i, if ω i then q else 1-q) else 0) =
      (1-q)^C.card) ∧
  ∀ (n m : ℕ) (base : Equiv.Perm (Fin n))
    (a b : Fin m → Fin n) (p : Fin m → ℝ) (P : Finset (Fin n)),
    Function.Injective (fun z : Fin m × Bool => if z.2 then b z.1 else a z.1) →
    (∀ j, 0 ≤ p j ∧ p j ≤ 1) →
    let Ω := Fin m → Bool
    let net := fun ω : Ω => base * ((List.finRange m).map
      (fun j => if ω j then Equiv.swap (a j) (b j) else 1)).prod
    let mass := fun ω : Ω => ∏ j, if ω j then p j else 1-p j
    let blocked := fun ω : Ω => Finset.univ.filter (fun v : Fin n => decide
      (∀ k ∈ Finset.range (n+1), ((fun z => net ω z)^[k]) v ∉ P))
    let used := fun B : Finset (Fin n) => Finset.univ.filter
      (fun j : Fin m => decide (a j ∈ B ∨ b j ∈ B))
    let exposure := fun ω : Ω => (blocked ω,
      (used (blocked ω)).image (fun j => (j,ω j)))
    ∀ ω₀ : Ω,
    let B := blocked ω₀
    let J := used B
    let agree := fun ω : Ω => ∀ j ∈ J, ω j = ω₀ j
    let allhit := fun ω : Ω => ∀ v : Fin n, v ∉ B →
      ∃ k ∈ Finset.range (n+1), ((fun z => net ω z)^[k]) v ∈ P
    let residual := fun ω : Ω => if agree ω then
      (∏ j ∈ (Finset.univ \ J), if ω j then p j else 1-p j) else 0
    let Z := ∑ ω : Ω, if exposure ω = exposure ω₀ then mass ω else 0
    0 < Z →
    (∀ ω : Ω, exposure ω = exposure ω₀ ↔ agree ω ∧ allhit ω) ∧
    (∀ ω : Ω, agree ω → ∀ j ∈ J, ∀ v : Fin n,
      (v = a j ∨ v = b j) → net ω v = net ω₀ v) ∧
    (∑ ω : Ω, residual ω) = 1 ∧
    0 < (∑ ω : Ω, if allhit ω then residual ω else 0) ∧
    ∀ ω : Ω,
      (if exposure ω = exposure ω₀ then mass ω else 0) / Z =
      (if allhit ω then residual ω else 0) /
        (∑ ξ : Ω, if allhit ξ then residual ξ else 0)) := by
  classical
  constructor
  · intro n π x q _ _ V Ω C aux avoid
    have spec (w : Ω) : avoid w ↔ ∀ y ∈ C, w y = false := by
      have step (y : V) : aux w (.inl y) =
          if w y then Sum.inr y else Sum.inl (π y) := by
        unfold aux
        rw [Equiv.Perm.mul_apply, localSwap (Sum.inl : V → V ⊕ V) Sum.inr w
          _ y (Or.inl rfl) (by
            intro i hi u hu
            rcases hu with rfl | rfl <;> simp [Ne.symm hi])]
        cases e : w y <;> simp [e]
      have mem (k : ℕ) : π^[k] x ∈ C := by
        simpa [C] using orbitBound π x k
      constructor
      · intro h
        have off (k : ℕ) (e : (aux w)^[k] (.inl x) = .inl (π^[k] x)) :
            w (π^[k] x) = false := by
          cases hw : w (π^[k] x) with
          | false => rfl
          | true =>
            exfalso
            apply h (k+1)
            refine ⟨π^[k] x, ?_⟩
            change Sum.inr _ = (aux w)^[k+1] (Sum.inl x)
            rw [Function.iterate_succ_apply',e,step,if_pos hw]
        intro y hy
        simp [C] at hy
        obtain ⟨k,hk,rfl⟩ := hy
        clear hk
        apply off k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply',ih,step,off k ih,Function.iterate_succ_apply']
          rfl
      · intro h k
        have e : (aux w)^[k] (.inl x) = .inl (π^[k] x) := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply',ih,step,h _ (mem k),Function.iterate_succ_apply']
            rfl
        change (aux w)^[k] (.inl x) ∉ _
        rw [e]
        simp
    refine ⟨spec, ?_⟩
    have hc := cylinder C (fun _ => false) (fun _ => q) (fun _ => 1-q)
    trans ∏ _i ∈ C, (1-q)
    · refine Eq.trans ?_ hc
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : avoid w
      · have hh := (spec w).mp h
        rw [if_pos h, if_pos hh, ← Finset.prod_sdiff (Finset.subset_univ C)
          (f := fun i => if w i then q else 1-q)]
        exact congrArg (fun t : ℝ => (∏ i ∈ Finset.univ \ C, if w i then q else 1-q) * t)
          (Finset.prod_congr rfl fun i hi => by simp [hh i hi])
      · rw [if_neg h, if_neg (mt (spec w).mpr h)]
    · simp
  · intro n m base a b p P inj hp Ω net mass blocked used exposure w₀ B J agree allhit residual Z hz
    have endpoints (w : Ω) (hw : agree w) (j) (hj : j ∈ J) (v)
        (hv : v = a j ∨ v = b j) : net w v = net w₀ v := by
      have hd : ∀ i, i ≠ j → ∀ u, u = a j ∨ u = b j → u ≠ a i ∧ u ≠ b i := by
        intro i hi u hu
        have ne (s t : Bool) : (if s then a j else b j) ≠ (if t then a i else b i) := by
          intro e
          apply hi
          have eq : (j,!s) = (i,!t) := inj (by cases s <;> cases t <;> simpa using e)
          exact (congrArg Prod.fst eq).symm
        rcases hu with rfl | rfl
        · exact ⟨ne true true, ne true false⟩
        · exact ⟨ne false true, ne false false⟩
      unfold net
      rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,localSwap a b w v j hv hd,
        localSwap a b w₀ v j hv hd, hw j hj]
    have mb (w : Ω) (v : Fin n) : v ∈ blocked w ↔
        ∀ k ∈ Finset.range (n+1), (net w)^[k] v ∉ P := by simp [blocked]
    have keep (w : Ω) (hw : agree w) : B ⊆ blocked w := by
      have same (v) (hv : v ∈ B) : net w v = net w₀ v := by
        by_cases h : ∃ j, v = a j ∨ v = b j
        · obtain ⟨j,hj⟩ := h
          refine endpoints w hw j ?_ v hj
          rcases hj with rfl | rfl <;> simp [J,used,hv]
        push Not at h
        have fix (u : Ω) (l : List (Fin m)) :
            (l.map (fun j => if u j then Equiv.swap (a j) (b j)
              else (1 : Equiv.Perm (Fin n)))).prod v = v := by
          induction l with
          | nil => simp
          | cons i l ih =>
            rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih]
            cases e : u i <;> simp [e,Equiv.swap_apply_def,(h i).1,(h i).2]
        unfold net
        rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,fix,fix]
      intro v hv
      have hn := (mb w₀ v).mp hv
      have inside (k : ℕ) : (net w₀)^[k] v ∈ B := by
        apply (mb w₀ _).mpr
        intro t _
        obtain ⟨i,hi,e⟩ := orbitBound (net w₀) v (t+k)
        rw [← Function.iterate_add_apply,← e]
        exact hn i hi
      apply (mb w v).mpr
      intro k hk
      have e : (net w)^[k] v = (net w₀)^[k] v := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (net w₀),
            ih (by simp at hk ⊢; omega),same _ (inside k)]
      rw [e]
      exact hn k hk
    have spec (w : Ω) : exposure w = exposure w₀ ↔ agree w ∧ allhit w := by
      change (blocked w, (used (blocked w)).image (fun j => (j,w j))) =
        (B,J.image (fun j => (j,w₀ j))) ↔ _
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨he,hi⟩
        rw [he] at hi
        constructor
        · intro j hj
          have hm : (j,w j) ∈ (used B).image (fun i => (i,w i)) :=
            Finset.mem_image.mpr ⟨j,hj,rfl⟩
          rw [hi] at hm
          obtain ⟨i,_,e⟩ := Finset.mem_image.mp hm
          obtain ⟨rfl,e⟩ := Prod.mk.inj e
          exact e.symm
        · intro v hv
          rw [← he,mb] at hv
          push Not at hv
          exact hv
      · rintro ⟨ha,hh⟩
        have he : blocked w = B := by
          apply Finset.Subset.antisymm _ (keep w ha)
          intro v hv
          by_contra hn
          obtain ⟨k,hk,hp'⟩ := hh v hn
          exact (mb w v).mp hv k hk hp'
        refine ⟨he,?_⟩
        rw [he]
        exact Finset.image_congr fun j hj => congrArg (Prod.mk j) (ha j hj)
    refine ⟨spec,endpoints,?_,?_⟩
    · simpa [residual,agree] using cylinder J w₀ p (fun _ => 1)
    let c := ∏ j ∈ J, if w₀ j then p j else 1-p j
    let R := ∑ w : Ω, if allhit w then residual w else 0
    have factor (w : Ω) : (if exposure w = exposure w₀ then mass w else 0) =
        (if allhit w then residual w else 0) * c := by
      by_cases ha : agree w
      · by_cases hh : allhit w
        · rw [if_pos ((spec w).mpr ⟨ha,hh⟩),if_pos hh]
          unfold residual mass
          rw [if_pos ha,← Finset.prod_sdiff (Finset.subset_univ J)
            (f := fun i => if w i then p i else 1-p i)]
          exact congrArg (fun t : ℝ =>
            (∏ i ∈ Finset.univ \ J, if w i then p i else 1-p i) * t)
            (Finset.prod_congr rfl fun i hi => by rw [ha i hi])
        · simp [spec,hh]
      · simp [spec,ha,residual]
    have ez : Z = R * c := by
      unfold Z R
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => factor w
    have hc : 0 ≤ c := by
      apply Finset.prod_nonneg
      intro j _
      split
      · exact (hp j).1
      · exact sub_nonneg.mpr (hp j).2
    have hr : 0 < R := by
      by_contra! h
      exact (not_le.mpr hz) (ez.trans_le (mul_nonpos_of_nonpos_of_nonneg h hc))
    refine ⟨hr,?_⟩
    intro w
    rw [factor,div_eq_div_iff hz.ne' hr.ne',ez]
    change _ * R = _ * (R * c)
    ring
