import Conjectures.Bsd.ClosureExportRadcomC07C15Sig

open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.TowerUnified

theorem Conjectures.Bsd.ClosureC13Stage : (∀ [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.C07C15Sig.C13Stage) := by
  classical
  intro eval
  constructor
  intro T laws levels bridge W D wh dh wt dt ws ds P G i ih Y R K n hp ha
  have scales (k : Fin n) : ∃ X : D.C.Ob, D.r X = (k.val : ℝ) + 1 := by
    obtain ⟨X, _, _, _, _, hr, _⟩ :=
      Conjectures.Bsd.SeedC03.Coh.Scaled.exists_scale (W := D)
        ((k.val : ℝ) + 1) (by positivity)
    exact ⟨X, hr⟩
  choose X hX using scales
  let d : HMat ℕ := HMat.diagId {0}
  have hd : d ≠ 0 := by
    intro h
    have he := congrArg (fun A : HMat ℕ => A.mat 0 0) h
    simp [d, QMat.diagId_apply] at he
  have hw : d.Width {0} := by
    refine ⟨HMat.Graded.diagId _, ?_, ?_⟩
    · intro a b hab
      by_contra h
      exact hab (by simp [d, QMat.diagId_apply, h])
    · intro a b hab
      by_contra h
      by_cases e : a = b
      · exact h (e ▸ (show a ∈ ({0} : Finset ℕ) from by
          by_contra hn
          exact hab (by simp [d, QMat.diagId_apply, hn])))
      · exact hab (by simp [d, QMat.diagId_apply, e])
  have zero_target (f : D.C.Arr) (h : f.tgt = 0) : f = f.src.zero f.tgt := by
    have hr : f.run = 0 := by
      apply AddMonoidHom.ext
      intro x
      have hx := D.C.tgt_rule f.good x
      rw [h, show D.C.fiber (0 : D.C.Ob) = ⊥ from D.C.fiber_zero] at hx
      exact (AddSubgroup.mem_bot.mp hx)
    cases f with
    | mk a b g hg =>
      change g = 0 at hr
      subst g
      rfl
  -- The action is required only at d, leaving the value at zero free.
  let obj (k : Fin n) (u : HMat ℕ) : D.C.Ob := if u = 0 then X k else 0
  let pen (k : Fin n) : Pen T D.C :=
    { supp := {0}
      dom := {d}
      obj := obj k
      map := fun u v _ => (obj k u).zero (obj k v)
      map_on := fun _ _ _ => ⟨rfl, rfl⟩ }
  have vanishes (k : Fin n) {u : HMat ℕ} (hu : u ∈ (pen k).dom) : obj k u = 0 := by
    have e : u = d := Set.mem_singleton_iff.mp hu
    simp [obj, e, hd]
  refine ⟨⟨pen, ?_, fun _ => ⟨d, Set.mem_singleton d⟩, ?_⟩⟩
  · intro k
    refine { width := ?_, map_one := ?_, map_add := ?_, map_comp := ?_ }
    · intro u hu
      have e : u = d := Set.mem_singleton_iff.mp hu
      subst u
      exact hw
    · intro u hu
      symm
      exact zero_target _ (vanishes k hu)
    · intro u v s t hu hv hs ht
      symm
      exact zero_target _ (vanishes k hv)
    · intro u v w s t hu hv hw' hs ht
      exact zero_target _ (vanishes k hw')
  · intro j k hjk he
    have eq : X j = X k := by simpa [pen, obj] using he
    have hr := congrArg D.r eq
    rw [hX, hX] at hr
    apply hjk
    apply Fin.ext
    exact_mod_cast add_right_cancel hr
