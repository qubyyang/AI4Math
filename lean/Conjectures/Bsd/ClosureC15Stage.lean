import Conjectures.Bsd.ClosureExportRadcomC07C15Sig

noncomputable section

namespace C15BookProof

open MeasureTheory ProbabilityTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC02.BookData Conjectures.Bsd.SeedC03.HeckeWeil.Information

private def cnot2 : Equiv.Perm (Wire 2) where
  toFun w i := if i = 0 then w 0 else xor (w 0) (w 1)
  invFun w i := if i = 0 then w 0 else xor (w 0) (w 1)
  left_inv w := by
    funext i
    fin_cases i
    · rfl
    · change (if (1 : Fin 2) = 0 then w 0 else xor (w 0) (xor (w 0) (w 1))) = w 1
      cases h0 : w 0 <;> cases h1 : w 1 <;> decide
  right_inv w := by
    funext i
    fin_cases i
    · rfl
    · change (if (1 : Fin 2) = 0 then w 0 else xor (w 0) (xor (w 0) (w 1))) = w 1
      cases h0 : w 0 <;> cases h1 : w 1 <;> decide

private def pL : Equiv.Perm (Wire 4) :=
  Wire.par (show 2 + 2 = 4 by rfl) cnot2 (Equiv.refl (Wire 2))

private def pR : Equiv.Perm (Wire 4) :=
  Wire.par (show 2 + 2 = 4 by rfl) (Equiv.refl (Wire 2)) cnot2

private def bit1 : Wire 4 → Bool := fun w => w ⟨1, by decide⟩

private lemma bit1_comp_pR : bit1 ∘ pR = bit1 := by
  funext w
  change (Wire.par (show 2 + 2 = 4 by rfl) (Equiv.refl (Wire 2)) cnot2 w) ⟨1, by decide⟩ = w ⟨1, by decide⟩
  simp [Wire.par, Wire.zip, Fin.appendEquiv, Fin.append]
  rfl

private lemma uniform_bit1 : Uniform bit1 := by
  intro b
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  revert b
  decide

private lemma uniform_joint : Uniform (fun w : Wire 4 => (bit1 w, (bit1 ∘ pL) w)) := by
  intro p
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  revert p
  decide

private lemma arr_map_comp_eq {C : Sheet} (g f : C.Arr) (U : C.Cut) :
    (Arr.comp g f).map U = g.map (f.map U) := by
  apply Cut.sg_injective
  ext x
  change x ∈ U.sg.map (g.run.comp f.run) ↔ x ∈ (U.sg.map f.run).map g.run
  rw [AddSubgroup.mem_map, AddSubgroup.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f.run a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

private lemma arr_id_map_eq {C : Sheet} (X : C.Ob) {U : C.Cut} (hU : U ≤ X.full) :
    X.id.map U = U := by
  apply Cut.sg_injective
  ext x
  change x ∈ U.sg.map (X.id).run ↔ x ∈ U.sg
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have haX : a ∈ X.full := hU ha
    have hid : (X.id).run a = a := C.pr_self X haX
    rwa [hid]
  · intro hx
    have hxX : x ∈ X.full := hU hx
    exact ⟨x, hx, C.pr_self X hxX⟩

private lemma not_bookable (W : Coh) [W.Core] : ¬ W.Bookable := by
  rintro ⟨B⟩
  have hperm_eq : B.perm pL = B.perm pR := by
    have hL : B.perm pL = Arr.comp (B.perm cnot2) (B.perm (Equiv.refl (Wire 2))) :=
      B.perm_par (show 2 + 2 = 4 by rfl) cnot2 (Equiv.refl (Wire 2))
    have hR : B.perm pR = Arr.comp (B.perm (Equiv.refl (Wire 2))) (B.perm cnot2) :=
      B.perm_par (show 2 + 2 = 4 by rfl) (Equiv.refl (Wire 2)) cnot2
    have hL' : Arr.comp (B.perm cnot2) (B.perm (Equiv.refl (Wire 2))) = B.perm cnot2 := by
      rw [← B.perm_trans (Equiv.refl (Wire 2)) cnot2, Equiv.refl_trans]
    have hR' : Arr.comp (B.perm (Equiv.refl (Wire 2))) (B.perm cnot2) = B.perm cnot2 := by
      rw [← B.perm_trans cnot2 (Equiv.refl (Wire 2)), Equiv.trans_refl]
    rw [hL, hL', hR, hR']
  have hread_eq : (B.page 4).read (bit1 ∘ pL) = (B.page 4).read bit1 := by
    apply atCut_ext
    intro t
    have h1 := B.perm_read pL uniform_bit1 t
    have h2 := B.perm_read pR uniform_bit1 t
    rw [bit1_comp_pR] at h2
    rw [hperm_eq] at h1
    have hmap_eq : (W.η.arr (B.perm pR)).map (((B.page 4).read (bit1 ∘ pL)).atCut t) =
        (W.η.arr (B.perm pR)).map (((B.page 4).read bit1).atCut t) := h1.trans h2.symm
    have hinv : Arr.comp (W.η.arr (B.perm pR.symm)) (W.η.arr (B.perm pR)) =
        (W.η.ob (B.bit ^ 4)).id := by
      have hsrc1 : (B.perm pR).tgt = (B.perm pR.symm).src := by
        rw [(B.perm_on pR).tgt, (B.perm_on pR.symm).src]
      rw [← W.η.arr_comp' (B.perm pR.symm) (B.perm pR) hsrc1
            (Map.Total.all _) (Map.Total.all _) (Map.Total.all _),
          ← B.perm_trans pR pR.symm, Equiv.self_trans_symm, B.perm_refl 4,
          W.η.arr_id' (B.bit ^ 4) (Map.Total.all _)]
    have happly := congrArg (W.η.arr (B.perm pR.symm)).map hmap_eq
    rw [← arr_map_comp_eq, ← arr_map_comp_eq, hinv] at happly
    rw [arr_id_map_eq (W.η.ob (B.bit ^ 4)) (((B.page 4).read (bit1 ∘ pL)).atCut_le t),
        arr_id_map_eq (W.η.ob (B.bit ^ 4)) (((B.page 4).read bit1).atCut_le t)] at happly
    exact happly
  set x := (B.page 4).read bit1
  have hjoint_eq : (B.page 4).read (fun w => (bit1 w, (bit1 ∘ pL) w)) = dil 2 x := by
    rw [(B.page 4).read_joint uniform_joint, hread_eq, cadd_self]
  have hd_x : displ 0 x = readLaw Bool := (B.page 4).displ_zero uniform_bit1
  have hd_2x : displ 0 (dil 2 x) = readLaw (Bool × Bool) := by
    rw [← hjoint_eq]
    exact (B.page 4).displ_zero uniform_joint
  have hsq_x : size x ^ 2 = Real.log 2 := by
    have h1 := displ_second (bt_tight (0 : (W.η.ob (B.bit ^ 4)).Flag)) (bt_tight x)
    rw [dist_origin_left, hd_x] at h1
    have hvar : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 (Real.log 2).toNNReal) = Real.log 2 := by
      have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := (Real.log 2).toNNReal)
      rw [ProbabilityTheory.variance_eq_integral (by fun_prop)] at hv
      have hmean : ∫ t : ℝ, t ∂(gaussianReal 0 (Real.log 2).toNNReal) = 0 := by simp
      have hv' : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 (Real.log 2).toNNReal) = ↑(Real.log 2).toNNReal := by
        simpa [hmean] using hv
      rw [hv', Real.coe_toNNReal _ (Real.log_nonneg (by norm_num))]
    have hcard : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
    unfold readLaw at h1
    rw [hcard] at h1
    exact h1.symm.trans hvar
  have hsq_2x : size (dil 2 x) ^ 2 = Real.log 4 := by
    have h1 := displ_second (bt_tight (0 : (W.η.ob (B.bit ^ 4)).Flag)) (bt_tight (dil 2 x))
    rw [dist_origin_left, hd_2x] at h1
    have hvar : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 (Real.log 4).toNNReal) = Real.log 4 := by
      have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := (Real.log 4).toNNReal)
      rw [ProbabilityTheory.variance_eq_integral (by fun_prop)] at hv
      have hmean : ∫ t : ℝ, t ∂(gaussianReal 0 (Real.log 4).toNNReal) = 0 := by simp
      have hv' : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 (Real.log 4).toNNReal) = ↑(Real.log 4).toNNReal := by
        simpa [hmean] using hv
      rw [hv', Real.coe_toNNReal _ (Real.log_nonneg (by norm_num))]
    have hcard : Nat.card (Bool × Bool) = 4 := by rw [Nat.card_eq_fintype_card]; decide
    unfold readLaw at h1
    rw [hcard] at h1
    exact h1.symm.trans hvar
  have hdil : size (dil 2 x) ^ 2 = 4 * size x ^ 2 := by
    rw [size_dil (by norm_num)]
    ring
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end C15BookProof

end

theorem Conjectures.Bsd.ClosureC15Stage : (Conjectures.Bsd.C07C15Sig.C15Stage) := by
  constructor
  intro T _ _ _ W _ _ _ Ps a M h
  exact (C15BookProof.not_bookable W h.book).elim
