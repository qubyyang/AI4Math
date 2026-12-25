import Conjectures.Bsd.ClosureExportRadcomBook2Keep

open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)

theorem Conjectures.Bsd.ClosureBook2PageTransportTheory : (Conjectures.Bsd.Book2Keep.PageTransportTheory.{0}) := by
  classical
  constructor
  · intro A X Y _ _ p q P f hz hd law ok
    have add := similarity_cadd (c := 1) hz (by simpa only [one_mul] using hd)
    have zeroLaw (α : Type) (x : X) (h : displ 0 x = readLaw α) :
        displ 0 (f x) = readLaw α := by
      simpa only [hz] using law 0 x (Real.log (Nat.card α)).toNNReal h
    refine ⟨⟨fun {_} r => f (P.read r), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro α β r hr e
      exact congrArg f (P.read_map hr e)
    · intro α β r s h
      exact (congrArg f (P.read_joint h)).trans (add _ _)
    · intro α r h
      exact ok _ (P.read_ok h)
    · intro α r h
      exact zeroLaw α _ (P.displ_zero h)
    · intro α r h
      obtain ⟨x, hx, hl, ho⟩ := P.opp h
      refine ⟨f x, ok x hx, zeroLaw α x hl, ?_⟩
      exact (add (P.read r) x).symm.trans ((congrArg f ho).trans hz)
    · intro α β r s hr hs
      rw [hd]
      exact law _ _ _ (P.displ_read hr hs)
    · intro α _ r s hr hs
      rw [hd]
      exact P.dist_le_info hr hs
    · intro α r
      rfl
  · intro A _ _ X Y _ _ p q P f hz hd law ok
    have inj : Function.Injective f := (isometry_iff_dist_eq.mpr hd).injective
    have add := similarity_cadd (c := 1) hz (by simpa only [one_mul] using hd)
    let back (y : Y) : X := if h : q y then Classical.choose (ok y h) else 0
    have spec (y : Y) (h : q y) : p (back y) ∧ f (back y) = y := by
      unfold back
      rw [dif_pos h]
      exact Classical.choose_spec (ok y h)
    have liftRead {α : Type} {r : A → α} (h : Uniform r) :
        f (back (P.read r)) = P.read r := (spec _ (P.read_ok h)).2
    have relabel {α β : Type} {r : A → α} (h : Uniform r) (e : α ≃ β) :
        Uniform (fun a => e (r a)) := by
      intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      have he : {a // e (r a) = e i} ≃ {a // r a = i} :=
        Equiv.subtypeEquivRight fun a => e.injective.eq_iff
      rw [Nat.card_congr he, ← Nat.card_congr e]
      exact h i
    have marginal {α β : Type} (r : A → α) (s : A → β)
        (h : Uniform (fun a => (r a, s a))) : Uniform r := by
      intro i
      let a₀ : A := Classical.arbitrary A
      have hb : Nat.card β ≠ 0 := by
        intro hzero
        have ha := h (r a₀, s a₀)
        rw [Nat.card_prod, hzero, mul_zero, mul_zero] at ha
        exact (Nat.card_pos (α := A)).ne' ha.symm
      letI : Finite β := Nat.finite_of_card_ne_zero hb
      letI : Fintype β := Fintype.ofFinite β
      let split : {a // r a = i} ≃ (Σ j : β, {a // (r a, s a) = (i, j)}) :=
        { toFun := fun a => ⟨s a.val, a.val, Prod.ext a.property rfl⟩
          invFun := fun b => ⟨b.2.val, congrArg Prod.fst b.2.property⟩
          left_inv := fun _ => rfl
          right_inv := by
            rintro ⟨j, a, ha⟩
            have hj : s a = j := congrArg Prod.snd ha
            subst j
            rfl }
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb)
      rw [Nat.card_congr split, Nat.card_sigma, Nat.mul_assoc, ← Nat.card_prod,
        Finset.sum_mul]
      calc
        _ = ∑ _j : β, Nat.card A := Finset.sum_congr rfl fun j _ => h (i, j)
        _ = Nat.card A * Nat.card β := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Nat.card_eq_fintype_card, Nat.mul_comm]
    refine ⟨⟨fun {_} r => back (P.read r), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro α β r hr e
      exact congrArg back (P.read_map hr e)
    · intro α β r s h
      have hr := marginal r s h
      have hs := marginal s r (relabel h (Equiv.prodComm α β))
      apply inj
      rw [liftRead h, add, liftRead hr, liftRead hs, P.read_joint h]
    · intro α r h
      exact (spec _ (P.read_ok h)).1
    · intro α r h
      rw [← law, hz, liftRead h, P.displ_zero h]
    · intro α r h
      obtain ⟨y, hy, hl, ho⟩ := P.opp h
      obtain ⟨x, hx, hxy⟩ := ok y hy
      refine ⟨x, hx, ?_, ?_⟩
      · rw [← law, hz, hxy, hl]
      · apply inj
        rw [add, liftRead h, hxy, hz, ho]
    · intro α β r s hr hs
      rw [← law, ← hd, liftRead hr, liftRead hs, P.displ_read hr hs]
    · intro α _ r s hr hs
      rw [← hd, liftRead hr, liftRead hs]
      exact P.dist_le_info hr hs
    · intro α r h
      exact liftRead h
