import Mathlib

theorem Conjectures.LanglandsBridges.AllFurtherContactFlagsHeckeProjectionFiltration : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E],
      let cnt := fun (s : Finset ℕ) (h : ℕ) => (s.filter (fun e => h ≤ e)).card
      let c := cnt {1,7,11,13,17,19,23,29}
      let d := cnt {1,5,7,9,11,13,17}
      let Y := fun j : ℕ => c (if j < 29 then 29-j else j-28)
      let M := fun j : Fin 58 => min (Y j.val) (Y (j.val+1))
      let X := fun j : ℕ => if j > 27 then 0 else
        if j < 5 ∨ 22 < j then 1 else if j < 9 ∨ 18 < j then 2 else 3
      let H₇ := fun j : ℕ => d (if j ≤ 16 then 17-j else j-15)
      let H := fun i : Fin 58 =>
        let j := i.val
        (if j = 0 ∨ j = 29 ∨ j = 56 then 1 else 0) +
        (if 1 ≤ j then X (j-1) else 0) +
        (if 29 ≤ j then X (j-28) else 0) +
        (if 12 ≤ j then H₇ (j-12) else 0)
      let vec := fun n : ℕ => Fin n → E
      ∀ (res : ∀ j, vec (M j) →ₗ[E] vec (H j))
        (push : ∀ j, vec (H j) →ₗ[E] vec (Y (j.val+1))),
        (∀ j, Function.Injective ((push j).comp (res j))) →
        let q := fun j => Module.finrank E (vec (H j) ⧸ LinearMap.range (res j))
        let one := fun j : Fin 58 => if j.val = 29 then 1 else 0
        q = one ∧
        ∀ (I C : Type) [CategoryTheory.Category.{0} C] (O : C)
          (cone : ∀ {A B : C}, Quiver.Hom A B → C)
          (S : C → C) (T : I → C → C) (R : List I → C)
          (coeff : C → (Fin 58 → ℕ) → C)
          (lift : ∀ (A : C) (x y : Fin 58 → ℕ),
            (∀ j, vec (x j) →ₗ[E] vec (y j)) →
            Quiver.Hom (coeff A x) (coeff A y))
          (raw : I → List I → C)
          (gysin : ∀ i l, Quiver.Hom (coeff (R l) H) (raw i l)),
          let tri := fun A B D : C => ∃ f : Quiver.Hom A B, cone f = D
          let fil := fun (l : List C) =>
            l.foldr (fun A (P : C → Prop) B => ∃ D, tri A B D ∧ P D) (fun B => B = O)
          let pieces := fun l : List I =>
            l.foldr (fun i (p : List C) => p.map (T i) ++ p.map S) [R []]
          (∀ A, tri A A O) →
          (∀ A B, (tri O A B → A = B)) →
          S O = O → (∀ i, T i O = O) →
          (∀ A B D, (tri A B D → tri (S A) (S B) (S D) ∧
            ∀ i, tri (T i A) (T i B) (T i D))) →
          (∀ A B D, (tri (S (S A)) B D → tri B D (S A))) →
          (∀ A B D X₁ X₂, (tri A X₁ B → tri X₁ X₂ D →
            ∃ Y₁, tri B Y₁ D ∧ tri A X₂ Y₁)) →
          (∀ (A B D : C) (f : Quiver.Hom A B) (g : Quiver.Hom B D),
            tri (cone f) (cone (CategoryTheory.CategoryStruct.comp f g)) (cone g)) →
          (∀ A, coeff A one = S (S A)) →
          (∀ (A : C) (x y : Fin 58 → ℕ) (u : ∀ j, vec (x j) →ₗ[E] vec (y j)),
            ((∀ j, Function.Injective (u j)) →
              cone (lift A x y u) =
                coeff A (fun j => Module.finrank E (vec (y j) ⧸ LinearMap.range (u j))))) →
          (∀ (i : I) (l : List I), ((i::l).Nodup →
            cone (gysin i l) = R (i::l) ∧
            cone (CategoryTheory.CategoryStruct.comp (lift (R l) M H res) (gysin i l)) =
              T i (R l))) →
          (∀ (i : I) (l : List I), ((i::l).Nodup →
            tri (T i (R l)) (R (i::l)) (S (R l)))) ∧
          (∀ l : List I, (l.Nodup → fil (pieces l) (R l))) ∧
          ∀ (b : C → ℤ → ℕ) (rank : I → ℕ)
            (coh : ∀ {A B : C}, Quiver.Hom A B →
              ∀ j : ℤ, vec (b A j) →ₗ[E] vec (b B j)),
            (∀ A j, b (S A) j = b A (j-1)) →
            (∀ i A j, b (T i A) j = rank i * b A j) →
            (∀ (A B : C) (f : Quiver.Hom A B) (j : ℤ),
              b B j ≤ b A j + b (cone f) j ∧
              b A j ≤ b (cone f) (j-1) + b B j ∧
              (b (cone f) (j-1) = 0 → Function.Injective (coh f j))) →
            (∀ (i : I) (l : List I), ((i::l).Nodup →
              ∃ f : Quiver.Hom (T i (R l)) (R (i::l)), cone f = S (R l) ∧
                ∀ h : ℤ, ((∀ j < h, b (R l) j = 0) → Function.Bijective (coh f h)))) ∧
            ∀ l : List I, (l.Nodup →
              ((∀ j, b (R []) j = 0) → ∀ j, b (R l) j = 0) ∧
              ∀ h : ℤ, ((∀ j < h, b (R []) j = 0) →
                (∀ j < h, b (R l) j = 0) ∧
                b (R l) h = (l.map rank).prod * b (R []) h))) := by
  classical
  intro E _ _ cnt c d Y M X H₇ H vec res push hinj q one
  have hr : ∀ j, Function.Injective (res j) := by
    intro j x y e
    exact hinj j (congrArg (push j) e)
  have dim : ∀ n, Module.finrank E (vec n) = n := by
    intro n
    simp only [vec, Module.finrank_pi, Fintype.card_fin]
  have hq : q = one := by
    have counts : ∀ j, one j + M j = H j := by
      unfold one M H H₇ X Y d c cnt
      decide +kernel
    funext j
    have e := (LinearMap.range (res j)).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj (hr j), dim, dim] at e
    exact Nat.add_right_cancel (e.trans (counts j).symm)
  refine ⟨hq, ?_⟩
  intro I C _ O cone S T R coeff lift raw gysin tri fil pieces
    hid hzero hs ht hmap rot splice oct hcoeff hlift hg
  have step : ∀ i l, (i :: l).Nodup → tri (T i (R l)) (R (i :: l)) (S (R l)) := by
    intro i l nd
    have e : cone (lift (R l) M H res) = coeff (R l) q := hlift _ _ _ _ hr
    rw [hq, hcoeff] at e
    have t := oct _ _ _ (lift (R l) M H res) (gysin i l)
    rw [e, (hg i l nd).2, (hg i l nd).1] at t
    exact rot _ _ _ t
  refine ⟨step, ?_, ?_⟩
  · have transport (F : C → C) (fo : F O = O)
        (fm : ∀ A B D, tri A B D → tri (F A) (F B) (F D))
        (p : List C) (B : C) (hp : fil p B) : fil (p.map F) (F B) := by
      induction p generalizing B with
      | nil =>
        change B = O at hp
        exact (congrArg F hp).trans fo
      | cons A p ih =>
        change ∃ D, tri A B D ∧ fil p D at hp
        obtain ⟨D, t, hd⟩ := hp
        change ∃ Z, tri (F A) (F B) Z ∧ fil (p.map F) Z
        exact ⟨F D, fm _ _ _ t, ih D hd⟩
    have joinFil (p r : List C) (A B D : C) (t : tri A B D)
        (hp : fil p A) (hd : fil r D) : fil (p ++ r) B := by
      induction p generalizing A B with
      | nil =>
        change A = O at hp
        subst A
        have eq := hzero B D t
        subst B
        exact hd
      | cons U p ih =>
        change ∃ V, tri U A V ∧ fil p V at hp
        obtain ⟨V, tv, hv⟩ := hp
        obtain ⟨W, tw, tu⟩ := splice _ _ _ _ _ tv t
        change ∃ Z, tri U B Z ∧ fil (p ++ r) Z
        exact ⟨W, tu, ih V W tw hv⟩
    intro l
    induction l with
    | nil =>
      intro _
      change ∃ D, tri (R []) (R []) D ∧ D = O
      exact ⟨O, hid _, rfl⟩
    | cons i l ih =>
      intro nd
      have hp := ih (List.nodup_cons.mp nd).2
      exact joinFil ((pieces l).map (T i)) ((pieces l).map S) _ _ _ (step i l nd)
        (transport (T i) (ht i) (fun A B D t => (hmap A B D t).2 i) _ _ hp)
        (transport S hs (fun A B D t => (hmap A B D t).1) _ _ hp)
  · intro b rank coh bs bt bounds
    have equal (A B D : C) (f : Quiver.Hom A B) (e : cone f = S D)
        (h : ℤ) (van : ∀ j < h, b D j = 0) :
        b B h = b A h ∧ Function.Bijective (coh f h) := by
      have z : b (cone f) h = 0 := by
        rw [e, bs]
        exact van _ (by omega)
      have zp : b (cone f) (h-1) = 0 := by
        rw [e, bs]
        exact van _ (by omega)
      obtain ⟨u, v, inj⟩ := bounds A B f h
      rw [z, Nat.add_zero] at u
      rw [zp, Nat.zero_add] at v
      have eq := le_antisymm u v
      have fd : Module.finrank E (vec (b A h)) = Module.finrank E (vec (b B h)) := by
        rw [eq]
      exact ⟨eq, inj zp,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank fd).mp (inj zp)⟩
    constructor
    · intro i l nd
      obtain ⟨f, e⟩ := step i l nd
      exact ⟨f, e, fun h van => (equal _ _ _ f e h van).2⟩
    · intro l
      induction l with
      | nil =>
        intro _
        exact ⟨fun v => v, fun h v => ⟨v, by simp⟩⟩
      | cons i l ih =>
        intro nd
        obtain ⟨allZero, low⟩ := ih (List.nodup_cons.mp nd).2
        obtain ⟨f, e⟩ := step i l nd
        have formula (h : ℤ) (v : ∀ j < h, b (R l) j = 0) :
            b (R (i :: l)) h = rank i * b (R l) h :=
          (equal _ _ _ f e h v).1.trans (bt i (R l) h)
        constructor
        · intro v j
          rw [formula j (fun k _ => allZero v k), allZero v j, mul_zero]
        · intro h v
          obtain ⟨vl, eq⟩ := low h v
          constructor
          · intro j hj
            rw [formula j (fun k hk => vl k (lt_trans hk hj)), vl j hj, mul_zero]
          · rw [formula h vl, eq, List.map_cons, List.prod_cons, mul_assoc]
