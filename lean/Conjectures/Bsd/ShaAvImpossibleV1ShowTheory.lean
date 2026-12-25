import Conjectures.Bsd.ClosureShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvArenaV2

theorem Conjectures.Bsd.ShaAvImpossibleV1ShowTheory : (Conjectures.Bsd.ShaAvImpossibleV1.BlockShowTheory) := by
  intro inst
  constructor
  intro D S h
  exfalso
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  letI : Fact p.val.Prime := ⟨p.property⟩
  let e : D.K →ₐ[ℚ] PadicComplex p.val := IsAlgClosed.lift
  let u : FinPlace D.K := ⟨p, VPlace.mk (p := p) e.toRingHom⟩
  have hlog : 0 < Real.log (u.1.val : ℝ) :=
    Real.log_pos (by exact_mod_cast u.1.property.one_lt)
  have hwidth : (1 : ℝ) < 2 / Real.log u.1.val * Real.log u.1.val := by
    rw [div_mul_cancel₀ _ hlog.ne']
    exact one_lt_two
  obtain ⟨r, hr, shell⟩ := h.shell S.tape S.tape_valid u
    (l := []) (a := 1) (t := 2 / Real.log u.1.val) one_pos
    (by simp) one_pos hwidth
  let L := (S.V 1).base u
  have hle : L ≤ L.down r := by
    intro x hx
    have hx' := shell 1 le_rfl x hx (by simp)
    rw [S.tape_valid.digit_self, (WC.Sound.spec_id (S.V 1) u).hot] at hx'
    exact hx'
  have heq : L.down r = L := le_antisymm (L.down_le hr.le) hle
  have hidx := ((S.V 1).red u ⊤).idx_down L r
  rw [heq, Tower.Sub.idx_self, WC.Sound.rank_red, Stage.Obj.len_top,
    S.V_vol, max_eq_left zero_le_one, one_mul] at hidx
  exact hr.ne hidx
