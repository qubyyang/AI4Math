import Mathlib
import Conjectures.Bsd.ClosureShaFaithfulV3

open Conjectures.Bsd.ShaFaithfulV3
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness

private def swapBits (a b : ℕ) : Gate where
  perm :=
    { toFun := fun x i => x (Equiv.swap a b i)
      invFun := fun x i => x (Equiv.swap a b i)
      left_inv := fun x => funext fun i => congrArg x (Equiv.swap_apply_self a b i)
      right_inv := fun x => funext fun i => congrArg x (Equiv.swap_apply_self a b i) }
  finite := by
    refine ⟨{a, b}, ?_, ?_⟩
    · intro x i hi
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact congrArg x (Equiv.swap_apply_of_ne_of_ne hi.1 hi.2)
    · intro x y h i hi
      apply h (Equiv.swap a b i)
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl <;> simp

private theorem meter_contradiction {X : Type*} [Flags X] (m : Meter X)
    (hr : rate X = 1) : False := by
  let g := swapBits 0 1
  let h := swapBits 1 2
  have move (k : Gate) (i j : ℕ) (hk : ∀ x : TapeBits, k x j = x i) :
      gateAct m.action k (m.dial (ones {i})) = m.dial (ones {j}) := by
    apply m.pos
    intro x y
    simp [Agree, hk]
  have comp (x : X) :
      gateAct m.action (g * h) x = gateAct m.action g (gateAct m.action h x) := by
    unfold gateAct
    rw [map_mul]
    exact Push.push_comp (X := X) (Y := X) (Z := X)
      (m.action h).toPush (m.action g).toPush x
  have he := move (g * h) 0 2 (fun _ => rfl)
  rw [comp, move h 0 0 (fun _ => rfl), move g 0 1 (fun _ => rfl)] at he
  have hd := m.dial_dist_sq (ones {1}) (ones {2})
  rw [he, dist_self, zero_pow (by decide : 2 ≠ 0), hr, one_mul] at hd
  have hp : 0 < varianceBits (ones {1} - ones {2}) := by
    unfold varianceBits
    refine mul_pos (Real.log_pos (by norm_num)) ?_
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨1, ?_, ?_⟩ <;>
      norm_num [Finsupp.mem_support_iff, ones, Finsupp.single_apply]
  exact hp.ne hd

theorem Conjectures.Bsd.ShaV3ArchTheory : (Conjectures.Bsd.ShaFaithfulV3.ArchTheory) := by
  constructor
  intro E u D S t ht m
  letI := t.fullR
  exact (meter_contradiction m ((rate_F t.Cut).trans
    (Tape.Register.total_cut (t := t)))).elim
