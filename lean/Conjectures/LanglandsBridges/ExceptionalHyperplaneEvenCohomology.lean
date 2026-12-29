import Mathlib

private theorem smallSquare (t : ℤ) (h : t^2 ≤ 8) : -2 ≤ t ∧ t ≤ 2 := by
  constructor
  · by_contra! hn
    have ht : t ≤ -3 := by omega
    nlinarith
  · by_contra! hn
    have ht : 3 ≤ t := by omega
    nlinarith

private theorem armBound (z u : ℤ)
    (h : (4 - 3*z)^2 + 3*(z - 2*u)^2 ≤ 8) :
    z = 1 ∨ 2*z - 2 - u = 1 := by
  have hb := smallSquare (4 - 3*z) (by linarith [sq_nonneg (z - 2*u)])
  have hc : (z - 2*u)^2 ≤ 2 := by
    have := sq_nonneg (4 - 3*z)
    omega
  have hd : -1 ≤ z - 2*u ∧ z - 2*u ≤ 1 := by
    constructor
    · by_contra! hn
      have : z - 2*u ≤ -2 := by omega
      nlinarith
    · by_contra! hn
      have : 2 ≤ z - 2*u := by omega
      nlinarith
  omega

private theorem descentNumbers (x y z u v w : ℤ) (hx : 0 ≤ x) (hx' : x ≤ 3)
    (hy : 0 < y)
    (h : (2*x - 3*y)^2 + 3*y^2 + (2*x - 3*z)^2 + 3*(z - 2*u)^2 +
      (2*x - 3*v)^2 + 3*(v - 2*w)^2 = 12) :
    (x = 0 ∧ y = 1 ∧ z = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0) ∨
    2*x - (y + z + v) = 1 ∨ 2*y - x = 1 ∨
    2*z - x - u = 1 ∨ 2*v - x - w = 1 := by
  have ha := sq_nonneg (2*x - 3*y)
  have hb := sq_nonneg (2*x - 3*z)
  have hc := sq_nonneg (z - 2*u)
  have hd := sq_nonneg (2*x - 3*v)
  have he := sq_nonneg (v - 2*w)
  have yy : y^2 ≤ 4 := by omega
  have yl := smallSquare y (by omega)
  by_cases h2 : y = 2
  · subst y
    have : 2*x - 3*2 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith
    omega
  have hy1 : y = 1 := by omega
  subst y
  by_cases h1 : x = 1
  · omega
  by_cases h2 : x = 2
  · subst x
    norm_num at h hb hd
    have a := armBound z u (by omega)
    have b := armBound v w (by omega)
    omega
  have ht : (2*x - 3*1)^2 = 9 := by
    rcases (show x = 0 ∨ x = 3 by omega) with rfl | rfl <;> norm_num
  have ez : 2*x - 3*z = 0 := sq_eq_zero_iff.mp (by linarith)
  have eu : z - 2*u = 0 := sq_eq_zero_iff.mp (by linarith)
  have ev : 2*x - 3*v = 0 := sq_eq_zero_iff.mp (by linarith)
  have ew : v - 2*w = 0 := sq_eq_zero_iff.mp (by linarith)
  omega

private theorem evenTower (A : List (ℤ → ℕ)) (C delta : ℕ → ℤ → ℕ)
    (hz : C 0 = 0)
    (step : ∀ i : ℕ, i < A.length → ∀ j : ℤ,
      let U := A.getD i (0 : ℤ → ℕ)
      delta i j ≤ C i j ∧ delta i j ≤ U (j + 1) ∧
      C (i + 1) j + delta i j + delta i (j - 1) = C i j + U j)
    (he : ∀ f ∈ A, ∀ j : ℤ, Odd j → f j = 0) :
    C A.length = A.sum ∧ ∀ j : ℤ, Odd j → C A.length j = 0 := by
  suffices h : ∀ n ≤ A.length, C n = (A.take n).sum ∧
      ∀ j : ℤ, Odd j → C n j = 0 by
    simpa using h A.length le_rfl
  intro n
  induction n with
  | zero => simp [hz]
  | succ i ih =>
    intro hi
    have hil : i < A.length := hi
    obtain ⟨hs, ho⟩ := ih hil.le
    have hu := he A[i] (List.getElem_mem hil)
    have st := step i hil
    simp only [List.getD_eq_getElem _ _ hil] at st
    have dz (j : ℤ) : delta i j = 0 := by
      obtain ⟨a,b,_⟩ := st j
      by_cases hj : Odd j
      · exact Nat.eq_zero_of_le_zero (a.trans_eq (ho j hj))
      · have hj' : Odd (j+1) := by
          obtain ⟨k,hk⟩ := (Int.even_or_odd j).resolve_right hj
          exact ⟨k, by omega⟩
        exact Nat.eq_zero_of_le_zero (b.trans_eq (hu _ hj'))
    have eq : C (i+1) = C i + A[i] := by
      funext j
      simpa only [dz, add_zero, Pi.add_apply] using (st j).2.2
    rw [eq, List.sum_take_succ A i hil]
    exact ⟨by rw [hs], fun j hj => by simp [ho j hj, hu j hj]⟩

private theorem sixZero (f : Fin 6 → ℤ) :
    f = 0 ↔ f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨a,b,c,d,e,g⟩
    funext i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact g

private theorem middleSum (p : ℕ → ℕ → (ℤ → ℕ)) (full : Bool) :
    ((Finset.univ : Finset (Fin 6)).toList.map fun i =>
      let u := if full then (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) i
        else (![0, 4, 5, 1, 2, 3] : Fin 6 → Fin 6) i
      let N := fun x : Fin 6 → ℤ =>
        ![0, if full then x 0 else 0, x 1, x 2, x 3, if full then x 4 else 0]
      p (6 + i.val) (if N (Pi.single u (1 : ℤ)) = 0 then 4 else 3)).sum =
    p 6 4 + p 7 (if full then 3 else 4) + p 8 (if full then 3 else 4) +
      p 9 3 + p 10 3 + p 11 3 := by
  rw [Finset.sum_map_toList, Fin.sum_univ_six]
  have empty : (![] : Fin 0 → ℤ) = 0 := by
    funext i
    exact Fin.elim0 i
  cases full <;> norm_num [sixZero, Pi.single_apply, empty]

private theorem shiftPair (a b : Fin 6 → ℤ) :
    let P := fun x y : Fin 6 → ℤ =>
      2 * (∑ j, x j * y j) -
      x 0 * (y 1 + y 2 + y 4) - y 0 * (x 1 + x 2 + x 4) -
      x 2 * y 3 - y 2 * x 3 - x 4 * y 5 - y 4 * x 5
    P (a-b) (a-b) = P a a - 2 * P a b + P b b := by
  simp only [Fin.sum_univ_six, Pi.sub_apply]
  ring

theorem Conjectures.LanglandsBridges.ExceptionalHyperplaneEvenCohomology : (by
  classical
  exact
    ∀ (m : ℕ) (Hreg H Z : ℤ → ℕ),
      let R := Fin 6 → ℤ
      let V := ℤ → ℕ
      let e := fun i : Fin 6 => (Pi.single i (1 : ℤ) : R)
      let pair := fun a b : R =>
        2 * (∑ j, a j * b j) -
        a 0 * (b 1 + b 2 + b 4) - b 0 * (a 1 + a 2 + a 4) -
        a 2 * b 3 - b 2 * a 3 - a 4 * b 5 - b 4 * a 5
      let pt := fun d : ℕ => fun j : ℤ => if j = 2 * (d : ℤ) then 1 else (0 : ℕ)
      let tower := fun (L : List V) (out : V) =>
        ∃ (C delta : ℕ → V),
          C 0 = 0 ∧ C L.length = out ∧
          ∀ (i : ℕ), i < L.length → ∀ j : ℤ,
            let U := L.getD i (0 : V)
            delta i j ≤ C i j ∧ delta i j ≤ U (j + 1) ∧
            C (i + 1) j + delta i j + delta i (j - 1) = C i j + U j
      let flag := fun (L : List V) (out : V) =>
        ∃ A : List V, A.Perm L ∧ tower A out
      let projective := fun (a n : ℕ) => ∑ j ∈ Finset.range (n + 1), pt (a + j)
      let middle := fun (full : Bool) =>
        (Finset.univ : Finset (Fin 6)).toList.map fun i =>
          let u := if full then (![5, 0, 1, 2, 3, 4] : Fin 6 → Fin 6) i
            else (![0, 4, 5, 1, 2, 3] : Fin 6 → Fin 6) i
          let N := fun x : R =>
            ![0, if full then x 0 else 0, x 1, x 2, x 3, if full then x 4 else 0]
          projective (6 + i.val) (if N (e u) = 0 then 4 else 3)
      let hyper := fun (roots : Finset R) (full : Bool) (out : V) =>
        let support := fun i : Fin 6 => full = true ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4
        let outside := (roots.filter (fun a => a 1 ≠ 0)).toList
        ∃ cell : R → V,
          (∀ a ∈ roots, a 1 ≠ 0 →
            let d := (roots.filter fun b => (∀ i, 0 ≤ b i) ∧ 0 < pair a b).card
            (a 1 < 0 → cell a = pt d) ∧
            (a = e 1 → cell a = 0) ∧
            (0 < a 1 → a ≠ e 1 →
              (∃ i : Fin 6, support i ∧ a - e i ∈ roots ∧ pair a (e i) = 1) →
                cell a = pt (d - 1))) ∧
          flag (outside.map cell ++ middle full) out
      1 ≤ m →
      ∀ roots : Finset R,
        (∀ a : R, a ∈ roots ↔ pair a a = 2 ∧
          ((∀ i, 0 ≤ a i ∧ a i ≤ 3) ∨ (∀ i, -3 ≤ a i ∧ a i ≤ 0))) →
        hyper roots true Hreg → hyper roots false H →
        flag (if m = 1 then [projective 0 1, projective 1 1]
          else [projective 0 1, projective 1 1, projective 2 1]) Z →
        (∀ j : ℤ, Odd j → Hreg j = 0 ∧ H j = 0 ∧ Z j = 0) ∧
        H = Hreg + pt 11 + pt 12 ∧
        Z = if m = 1 then pt 0 + (2 : ℕ) • pt 1 + pt 2
            else pt 0 + (2 : ℕ) • pt 1 + (2 : ℕ) • pt 2 + pt 3) := by
  classical
  intro m Hreg H Z R V e pair pt tower flag projective middle hyper _ roots hr hreg hh hz
  have pivot (a : R) (ha : a ∈ roots) (hp : 0 < a 1) (hne : a ≠ e 1) :
      ∃ i : Fin 6, (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4) ∧
        a - e i ∈ roots ∧ pair a (e i) = 1 := by
    obtain ⟨hq, hb⟩ := (hr a).mp ha
    have b := hb.resolve_right (fun hn => (not_lt_of_ge (hn 1).2) hp)
    have make (i : Fin 6) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4)
        (pos : 0 < a i) (one : pair a (e i) = 1) :
        a - e i ∈ roots := by
      have self : pair (e i) (e i) = 2 := by
        rcases hi with rfl | rfl | rfl | rfl <;>
          norm_num [pair, e, Fin.sum_univ_six, Pi.single_apply]
      apply (hr _).mpr
      refine ⟨?_, Or.inl ?_⟩
      · have eq : pair (a - e i) (a - e i) =
            pair a a - 2 * pair a (e i) + pair (e i) (e i) := shiftPair a (e i)
        rw [eq, hq, one, self]
        norm_num
      · intro j
        change 0 ≤ a j - (Pi.single i (1 : ℤ) : Fin 6 → ℤ) j ∧ a j - (Pi.single i (1 : ℤ) : Fin 6 → ℤ) j ≤ 3
        by_cases hji : j = i
        · subst j
          have := b i
          simp only [Pi.single_eq_same]
          omega
        · simpa [Pi.single_apply, hji, Ne.symm hji] using b j
    have b0 := b 0
    have b2 := b 2
    have b3 := b 3
    have b4 := b 4
    have b5 := b 5
    have casesA := descentNumbers (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
      b0.1 b0.2 hp (by
        simp only [pair, Fin.sum_univ_six] at hq
        linear_combination 6 * hq)
    rcases casesA with hs | h | h | h | h
    · exfalso
      apply hne
      obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hs
      funext i
      fin_cases i <;> norm_num [e, Pi.single_apply, h0,h1,h2,h3,h4,h5]
    · have one : pair a (e 0) = 1 := by
        norm_num [pair, e, Fin.sum_univ_six, Pi.single_apply] <;> linarith only [h]
      exact ⟨0, by decide, make 0 (by decide) (by omega) one, one⟩
    · have one : pair a (e 1) = 1 := by
        norm_num [pair, e, Fin.sum_univ_six, Pi.single_apply] <;> linarith only [h]
      exact ⟨1, by decide, make 1 (by decide) (by omega) one, one⟩
    · have one : pair a (e 2) = 1 := by
        norm_num [pair, e, Fin.sum_univ_six, Pi.single_apply] <;> linarith only [h]
      exact ⟨2, by decide, make 2 (by decide) (by omega) one, one⟩
    · have one : pair a (e 4) = 1 := by
        norm_num [pair, e, Fin.sum_univ_six, Pi.single_apply] <;> linarith only [h]
      exact ⟨4, by decide, make 4 (by decide) (by omega) one, one⟩
  let evenV := fun f : V => ∀ j : ℤ, Odd j → f j = 0
  have ep (d : ℕ) : evenV (pt d) := by
    rintro j ⟨k,hk⟩
    have hn : j ≠ 2 * (d : ℤ) := by omega
    simp [pt, hn]
  have ej (a n : ℕ) : evenV (projective a n) := by
    intro j hj
    simp only [projective, Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => ep _ j hj)
  have total (L : List V) (out : V) (hf : flag L out) (he : ∀ f ∈ L, evenV f) :
      out = L.sum ∧ evenV out := by
    obtain ⟨A, perm, C, delta, h0, hout, step⟩ := hf
    obtain ⟨hs,ho⟩ := evenTower A C delta h0 step
      (fun f h => he f (perm.mem_iff.mp h))
    rw [← hout]
    exact ⟨hs.trans perm.sum_eq, ho⟩
  let outside := (roots.filter (fun a => a 1 ≠ 0)).toList
  let outer := fun a : R =>
    let d := (roots.filter fun b => (∀ i, 0 ≤ b i) ∧ 0 < pair a b).card
    if a 1 < 0 then pt d else if a = e 1 then (0 : V) else pt (d-1)
  have calcH (full : Bool) (out : V) (hf : hyper roots full out) :
      out = (outside.map outer).sum + (middle full).sum ∧ evenV out := by
    obtain ⟨cell, hc, hf⟩ := hf
    have eq : outside.map cell = outside.map outer := by
      apply List.map_congr_left
      intro a ha
      obtain ⟨hr',hn⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
      obtain ⟨neg,simple,pos⟩ := hc a hr' hn
      dsimp only [outer]
      split
      · exact neg ‹_›
      · split
        · exact simple ‹_›
        · have hp : 0 < a 1 := by omega
          obtain ⟨i, hi, hm, ho⟩ := pivot a hr' hp ‹a ≠ e 1›
          exact pos hp ‹a ≠ e 1› ⟨i, Or.inr hi, hm, ho⟩
    change flag (outside.map cell ++ middle full) out at hf
    rw [eq] at hf
    rw [← List.sum_append]
    apply total _ _ hf
    intro f h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      dsimp only [outer]
      split
      · exact ep _
      · split
        · exact fun _ _ => rfl
        · exact ep _
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ej _ _
  obtain ⟨er,or'⟩ := calcH true Hreg hreg
  obtain ⟨eh,oh⟩ := calcH false H hh
  obtain ⟨ez,oz⟩ := total _ _ hz (by
    intro f hf
    split at hf <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    · rcases hf with rfl | rfl <;> exact ej _ _
    · rcases hf with rfl | rfl | rfl <;> exact ej _ _)
  refine ⟨fun j hj => ⟨or' j hj, oh j hj, oz j hj⟩, ?_, ?_⟩
  · have ms (b : Bool) : (middle b).sum =
        projective 6 4 + projective 7 (if b then 3 else 4) +
        projective 8 (if b then 3 else 4) + projective 9 3 +
        projective 10 3 + projective 11 3 := middleSum projective b
    have extra (a : ℕ) : projective a 4 = projective a 3 + pt (a+4) :=
      Finset.sum_range_succ _ 4
    rw [eh, er, ms false, ms true]
    simp only [Bool.false_eq_true, ↓reduceIte, extra 7, extra 8, show 7 + 4 = 11 by rfl, show 8 + 4 = 12 by rfl]
    ac_rfl
  · rw [ez]
    have line (a : ℕ) : projective a 1 = pt a + pt (a+1) := by
      unfold projective
      rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.add_zero]
    split_ifs <;>
      simp only [List.sum_cons, List.sum_nil, add_zero, line, two_nsmul,
        show (0 : ℕ) + 1 = 1 by rfl, show (1 : ℕ) + 1 = 2 by rfl,
        show (2 : ℕ) + 1 = 3 by rfl] <;> ac_rfl
