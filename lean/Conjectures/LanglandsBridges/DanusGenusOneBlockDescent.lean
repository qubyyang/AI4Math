import Mathlib.Algebra.Group.End
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

theorem Conjectures.LanglandsBridges.DanusGenusOneBlockDescent : (by
  classical
  exact
    ∀ (n : ℕ) (w : Equiv.Perm (Fin (n+1))) (b : Fin (n+1) → ℕ),
      Monotone b → (∀ i j, i < j → b i = b j → w i < w j) → w ≠ 1 →
      ∃ i : Fin n, w.symm i.succ < w.symm i.castSucc ∧
        b (w.symm i.succ) < b (w.symm i.castSucc)) := by
  classical
  intro n w b hb horder hw
  have hdescent : ∃ i : Fin n, w.symm i.succ < w.symm i.castSucc := by
    by_contra h
    apply hw
    have hmono : StrictMono (w.symm : Fin (n + 1) → Fin (n + 1)) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun hi => h ⟨i, hi⟩)
      · intro he
        exact (ne_of_lt (Fin.castSucc_lt_succ_iff.mpr (le_refl i))) (w.symm.injective he)
    apply Equiv.ext
    intro x
    simpa only [Equiv.symm_apply_apply, Equiv.Perm.one_apply] using
      (hmono.apply_eq (x := w x)).symm
  obtain ⟨i, hi⟩ := hdescent
  refine ⟨i, hi, lt_of_le_of_ne (hb hi.le) ?_⟩
  intro he
  have hlt : i.succ < i.castSucc := by
    simpa only [Equiv.apply_symm_apply] using horder _ _ hi he
  exact (not_lt_of_ge (Fin.castSucc_le_succ i)) hlt
