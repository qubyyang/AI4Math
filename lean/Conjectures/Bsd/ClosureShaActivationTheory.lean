import Mathlib
import Conjectures.Bsd.ClosureExportNsaShaMega

open Conjectures.Bsd.NsaShaMega
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness

theorem Conjectures.Bsd.ClosureShaActivationTheory : (∀ [Conjectures.Bsd.NsaShaMega.TapeTheory] [Conjectures.Bsd.SeedC03.ShaFiniteness.FlagTheory.{1}] [Conjectures.Bsd.NsaShaMega.PriceTheory], Conjectures.Bsd.NsaShaMega.ActivationTheory) := by
  intro _ _ _
  have impossible : ∀ {X : Type 1} [Flags X] (m : Meter X), rate X = 1 → False := by
    intro X _ m hr
    let swapBits (a b : ℕ) : Gate :=
      { perm :=
          { toFun := fun x i => x (Equiv.swap a b i)
            invFun := fun x i => x ((Equiv.swap a b).symm i)
            left_inv := fun x => funext fun i =>
              congrArg x ((Equiv.swap a b).apply_symm_apply i)
            right_inv := fun x => funext fun i =>
              congrArg x ((Equiv.swap a b).symm_apply_apply i) }
        finite := by
          refine ⟨{a, b}, ?_, ?_⟩
          · intro x i hi
            change x (Equiv.swap a b i) = x i
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
          · intro x y hxy i hi
            apply hxy (Equiv.swap a b i)
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            rcases hi with rfl | rfl
            · exact Or.inr (Equiv.swap_apply_left _ _)
            · exact Or.inl (Equiv.swap_apply_right _ _) }
    have agree_one (i : ℕ) (x y : TapeBits) :
        Agree (↑({i} : Finset ℕ)) x y ↔ x i = y i := by
      simp [Agree]
    have move (k : Gate) (i j : ℕ) (hk : ∀ x : TapeBits, k x j = x i) :
        gateAct m.action k (m.dial (ones {i})) = m.dial (ones {j}) := by
      apply m.pos
      intro x y
      rw [agree_one, agree_one, hk, hk]
    have compose (g h : Gate) (x : X) :
        gateAct m.action (g * h) x = gateAct m.action g (gateAct m.action h x) := by
      unfold gateAct
      rw [map_mul]
      exact (m.action h).toPush.push_comp (Y := X) (Z := X) (m.action g).toPush x
    let g := swapBits 0 1
    let h := swapBits 1 2
    have eq := move (g * h) 0 2 (fun _ => rfl)
    rw [compose, move h 0 0 (fun _ => rfl), move g 0 1 (fun _ => rfl)] at eq
    have hd := m.dial_dist_sq (ones {1}) (ones {2})
    rw [eq, dist_self, hr, one_mul, zero_pow (by decide : 2 ≠ 0)] at hd
    have hv : 0 < varianceBits (ones {1} - ones {2}) := by
      have hval : (ones {1} - ones {2}) 1 = 1 := by
        simp [ones, Finsupp.single_apply]
      unfold varianceBits
      refine mul_pos (Real.log_pos (by norm_num)) (Finset.sum_pos'
        (fun _ _ => sq_nonneg _) ⟨1, Finsupp.mem_support_iff.mpr ?_, ?_⟩)
      · rw [hval]
        exact one_ne_zero
      · rw [hval, one_pow]
        exact one_pos
    exact hv.ne hd
  constructor
  intro E
  refine Filter.Eventually.of_forall fun u d => ?_
  let ac : Account d :=
    { bill := fun _ _ => 0
      isFee := fun _ => by
        constructor
        · intros
          exact le_rfl
        · intros
          exact le_rfl
        · intros
          exact (add_zero (0 : ℝ)).symm.le
        · intros
          exact (mul_zero _).symm
      congr := by intros; rfl
      opening := by intros; exact zero_le_one }
  refine ⟨ac, ?_⟩
  intro c _ _
  letI := d.nf
  letI := d.gal
  let s := c.S.site d.arena.unram targetMenu
  letI := s.rankLat
  exact (impossible s.meter ((rate_F (L := s.L)).trans s.total_one)).elim
