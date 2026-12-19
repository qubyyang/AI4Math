import Mathlib

theorem Conjectures.Goldbach.Hpz75aSplit : (by
  classical
  exact
    ∀ (G K : Type) [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]
      (h : G) (B : Finset (G × K)),
      h ≠ 0 → 4 ≤ Fintype.card G →
      let m := Fintype.card G
      let A := (Finset.univ : Finset (G × K)).filter fun x =>
        x.2 = 0 ∧ x.1 ≠ 0 ∧ x.1 ≠ h
      let S := fun j : K => (Finset.univ : Finset G).filter fun x => (x,j) ∈ B
      let R := fun x : G × K => ((A ×ˢ B).filter fun p => p.1 + p.2 = x).card
      (∑ x, (R x)^2) = ∑ j : K,
        ((m-4)*(S j).card^2 + 2*(S j).card + 2*((S j).filter fun x => x+h ∈ S j).card)) := by
  classical
  intro G K _ _ _ _ h B hh hm m A S R
  have hrep (x : G) (j : K) :
      R (x,j) = ((S j).filter fun y => y ≠ x ∧ y ≠ x - h).card := by
    change ((A ×ˢ B).filter fun p => p.1 + p.2 = (x,j)).card =
      ((S j).filter fun y => y ≠ x ∧ y ≠ x - h).card
    have hzero (y : G) : x - y ≠ 0 ↔ y ≠ x :=
      not_congr (sub_eq_zero.trans eq_comm)
    have hhole (y : G) : x - y ≠ h ↔ y ≠ x - h := by
      apply not_congr
      rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq', eq_comm (a := x)]
    symm
    refine Finset.card_nbij (fun y : G => ((x - y, (0 : K)), (y, j))) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
      exact ⟨⟨⟨(hzero y).mpr hy.2.1, (hhole y).mpr hy.2.2⟩, hy.1⟩,
        Prod.ext (sub_add_cancel x y) (zero_add j)⟩
    · intro y _ z _ hyz
      exact congrArg (fun p : (G × K) × (G × K) => p.2.1) hyz
    · rintro ⟨⟨a, b⟩, ⟨y, k⟩⟩ hp
      simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Prod.mk_add_mk, Prod.mk.injEq] at hp
      rcases hp with ⟨⟨⟨rfl, ha, hah⟩, hy⟩, hx, hk⟩
      rw [zero_add] at hk
      subst k
      have ha' : a = x - y := eq_sub_iff_add_eq.mpr hx
      subst a
      refine ⟨y, ?_, rfl⟩
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy, (hzero y).mp ha, (hhole y).mp hah⟩
  have hdelete (T : Finset G) (a b : G) (hab : a ≠ b) :
      ((T.filter fun y => y ≠ a ∧ y ≠ b).card : ℤ) =
        (T.card : ℤ) - (if a ∈ T then 1 else 0) - (if b ∈ T then 1 else 0) := by
    have castErase (U : Finset G) (z : G) :
        ((U.erase z).card : ℤ) = (U.card : ℤ) - (if z ∈ U then 1 else 0) := by
      by_cases hz : z ∈ U
      · have hc := Finset.card_erase_add_one hz
        rw [ite_eq_left hz]
        omega
      · rw [Finset.erase_eq_of_notMem hz, ite_eq_right hz]
        omega
    have hfilter : (T.filter fun y => y ≠ a ∧ y ≠ b) = (T.erase a).erase b := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    have hb : b ∈ T.erase a ↔ b ∈ T := by
      simp [Finset.mem_erase, hab.symm]
    rw [hfilter, castErase, castErase]
    simp only [hb]
  have hcount (x : G) (j : K) :
      (R (x,j) : ℤ) = ((S j).card : ℤ) -
        (if x ∈ S j then 1 else 0) - (if x - h ∈ S j then 1 else 0) := by
    have hdistinct : x ≠ x - h := by
      intro heq
      have he : x = x + h := sub_eq_iff_eq_add.mp heq.symm
      exact hh (add_left_cancel (he.symm.trans (add_zero x).symm))
    rw [hrep]
    exact hdelete (S j) x (x - h) hdistinct
  have rowEnergy (T : Finset G) :
      let b : ℤ := T.card
      let f : G → ℤ := fun x => if x ∈ T then 1 else 0
      (∑ x : G, (b - f x - f (x - h))^2) =
        ((Fintype.card G : ℤ) - 4) * b^2 + 2 * b +
          2 * ((T.filter fun x => x + h ∈ T).card : ℤ) := by
    intro b f
    have hsum : (∑ x : G, f x) = b := by
      dsimp [f, b]
      rw [Finset.sum_boole, Finset.filter_mem_eq_of_subset (Finset.subset_univ T)]
    have hshift : (∑ x : G, f (x - h)) = b :=
      (Equiv.subRight h).sum_comp f |>.trans hsum
    have hproduct : (∑ x : G, f x * f (x - h)) =
        ((T.filter fun x => x + h ∈ T).card : ℤ) := by
      calc
        (∑ x : G, f x * f (x - h)) = ∑ x : G, f (x + h) * f x :=
          Fintype.sum_equiv (Equiv.subRight h) _ _ (fun x => by simp)
        _ = ∑ x : G, if x ∈ T ∧ x + h ∈ T then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x ∈ T <;> by_cases hy : x + h ∈ T <;> simp [f, hx, hy]
        _ = _ := by
          rw [Finset.sum_boole]
          congr 2
          ext x
          simp
    calc
      (∑ x : G, (b - f x - f (x - h))^2) =
          ∑ x : G, (b^2 + (1 - 2*b) * f x + (1 - 2*b) * f (x-h) +
            2 * (f x * f (x-h))) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ T <;> by_cases hy : x-h ∈ T <;>
          simp only [f, hx, hy, ite_true, ite_false] <;> ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hshift, hproduct,
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ring
  have hcast : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 :=
    Int.natCast_sub (show 4 ≤ m from hm)
  apply Int.ofNat_inj.mp
  push_cast
  rw [hcast, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hcount]
  exact rowEnergy (S j)
