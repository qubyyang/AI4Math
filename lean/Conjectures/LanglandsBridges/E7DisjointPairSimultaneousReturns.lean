import Mathlib

theorem Conjectures.LanglandsBridges.E7DisjointPairSimultaneousReturns : (by
  classical
  exact
    ∀ (E C Z : Type) [Field E] [CharZero E] [CategoryTheory.Category.{0} C],
      let J := Fin 1596
      let A := Fin 133
      let H := fun X Y : C => Quiver.Hom X Y
      let idC : ∀ X : C, H X X := fun X => CategoryTheory.CategoryStruct.id X
      let c : {X Y W : C} → H X Y → H Y W → H X W :=
        fun {X Y W} f g => CategoryTheory.CategoryStruct.comp f g
      ∀ (ι : A → J) (V : Z → C → Type)
        [∀ z X, AddCommGroup (V z X)] [∀ z X, Module E (V z X)]
        (h : ∀ z X Y, H X Y → (V z X →ₗ[E] V z Y)),
        Function.Injective ι →
        (∀ z X, h z X X (idC X) = LinearMap.id) →
        (∀ z X Y W f g, h z X W (c (X := X) (Y := Y) (W := W) f g) =
          (h z Y W g).comp (h z X Y f)) →
        ∀ (K : ℕ → C)
          (a : ∀ i, J → H (K i) (K (i+1)))
          (b : ∀ i, A → H (K (i+1)) (K i)),
          (∀ i z j l, h z (K i) (K i) (c (a i j) (b i l)) =
            if j = ι l then LinearMap.id else 0) →
          ∃ (P : ∀ n, (Fin n → J) → H (K 0) (K n))
            (R : ∀ n, (Fin n → A) → H (K n) (K 0)),
            (∀ x, P 0 x = idC (K 0)) ∧ (∀ x, R 0 x = idC (K 0)) ∧
            (∀ (n : ℕ) (x : Fin (n+1) → J), P (n+1) x =
              c (P n (fun i : Fin n => x i.succ)) (a n (x 0))) ∧
            (∀ (n : ℕ) (x : Fin (n+1) → A), R (n+1) x =
              c (b n (x 0)) (R n (fun i : Fin n => x i.succ))) ∧
            ∀ n z,
              (∀ x y, h z (K 0) (K 0) (c (P n x) (R n y)) =
                if x = ι ∘ y then LinearMap.id else 0) ∧
              (∀ u : (Fin n → A) → V z (K 0),
                ((∑ y, h z (K 0) (K n) (P n (ι ∘ y)) (u y)) = 0 → u = 0))) := by
  classical
  intro E C Z _ _ _ J A H idC c ι V _ _ h hinj hid hc K a b hab
  let P : ∀ n, (Fin n → J) → H (K 0) (K n) :=
    Nat.rec (motive := fun n => (Fin n → J) → H (K 0) (K n))
      (fun _ => idC (K 0))
      (fun n p x => c (p (fun i => x i.succ)) (a n (x 0)))
  let R : ∀ n, (Fin n → A) → H (K n) (K 0) :=
    Nat.rec (motive := fun n => (Fin n → A) → H (K n) (K 0))
      (fun _ => idC (K 0))
      (fun n r y => c (b n (y 0)) (r (fun i => y i.succ)))
  have hp : ∀ n (x : Fin (n+1) → J),
      P (n+1) x = c (P n (fun i => x i.succ)) (a n (x 0)) := fun _ _ => rfl
  have hr : ∀ n (y : Fin (n+1) → A),
      R (n+1) y = c (b n (y 0)) (R n (fun i => y i.succ)) := fun _ _ => rfl
  refine ⟨P, R, fun _ => rfl, fun _ => rfl, hp, hr, ?_⟩
  intro n z
  have pair : ∀ (m : ℕ) (x : Fin m → J) (y : Fin m → A),
      h z (K 0) (K 0) (c (P m x) (R m y)) =
        if x = ι ∘ y then LinearMap.id else 0 := by
    intro m
    induction m with
    | zero =>
      intro x y
      have he : x = ι ∘ y := funext fun i => Fin.elim0 i
      rw [if_pos he, hc]
      change (h z _ _ (idC (K 0))).comp (h z _ _ (idC (K 0))) = _
      rw [hid]
      rfl
    | succ m ih =>
      intro x y
      let xs : Fin m → J := fun i => x i.succ
      let ys : Fin m → A := fun i => y i.succ
      have he : x = ι ∘ y ↔ x 0 = ι (y 0) ∧ xs = ι ∘ ys := by
        constructor
        · intro e
          exact ⟨congrFun e 0, funext fun i => congrFun e i.succ⟩
        · rintro ⟨e, es⟩
          funext i
          exact Fin.cases e (fun j => congrFun es j) i
      have step := hab m z (x 0) (y 0)
      rw [hc] at step
      have tail := ih xs ys
      rw [hc] at tail
      rw [hp, hr, hc, hc, hc]
      apply LinearMap.ext
      intro v
      have mid := LinearMap.congr_fun step (h z _ _ (P m xs) v)
      simp only [LinearMap.comp_apply] at mid ⊢
      rw [mid]
      by_cases e : x 0 = ι (y 0)
      · rw [if_pos e, LinearMap.id_apply]
        simpa only [he, e, true_and, LinearMap.comp_apply, xs, ys] using
          LinearMap.congr_fun tail v
      · simp [he, e]
  refine ⟨pair n, ?_⟩
  intro u hu
  funext y
  have row := congrArg (h z _ _ (R n y)) hu
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem y (Finset.mem_univ y)] at row
  · have diag := pair n (ι ∘ y) y
    rw [hc, if_pos rfl] at diag
    rw [← LinearMap.comp_apply, diag, LinearMap.id_apply] at row
    exact row
  · intro w _ hw
    have ne : ι ∘ w ≠ ι ∘ y := fun e =>
      hw (funext fun i => hinj (congrFun e i))
    have off := pair n (ι ∘ w) y
    rw [hc, if_neg ne] at off
    rw [← LinearMap.comp_apply, off, LinearMap.zero_apply]
