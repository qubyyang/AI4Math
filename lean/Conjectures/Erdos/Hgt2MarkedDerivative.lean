import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

theorem Conjectures.Erdos.Hgt2MarkedDerivative : (∀ (E V : Type) [DecidableEq E] [DecidableEq V],
  ∀ (S : Finset E) (B : E → Finset V) (z d : E → ℂ),
  let Z := fun (T : Finset E) (w : E → ℂ) =>
    ∑ X ∈ T.powerset, if (∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (B i) (B j))
      then ∏ i ∈ X, w i else 0
  HasDerivAt (fun t : ℂ => Z S (fun i => z i + t * d i))
    (∑ i ∈ S, d i * Z (S.filter (fun j => j ≠ i ∧ Disjoint (B i) (B j))) z) 0) := by
  intro E V instE instV S B z d Z
  let M := fun (T : Finset E) => T.powerset.filter (fun X =>
    ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (B i) (B j))
  have memM (T X : Finset E) : X ∈ M T ↔
      X ⊆ T ∧ (∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (B i) (B j)) := by
    simp only [M, Finset.mem_filter, Finset.mem_powerset]
  have hZ (T : Finset E) (w : E → ℂ) :
      Z T w = ∑ X ∈ M T, ∏ i ∈ X, w i := by
    unfold M
    rw [Finset.sum_filter]
  have hlin (i : E) : HasDerivAt (fun t : ℂ => z i + t * d i) (d i) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℂ)).mul_const (d i)).const_add (z i))
  have hprod (X : Finset E) :
      HasDerivAt (fun t : ℂ => ∏ i ∈ X, (z i + t * d i))
        (∑ i ∈ X, (∏ j ∈ X.erase i, z j) * d i) 0 := by
    simpa only [zero_mul, add_zero, smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := X) (f := fun i t => z i + t * d i)
        (f' := d) (x := (0 : ℂ)) (fun i _ => hlin i))
  let marked := fun i : E => (M S).filter (fun X => i ∈ X)
  have swap (X : Finset E) (i : E) :
      X ∈ M S ∧ i ∈ X ↔ X ∈ marked i ∧ i ∈ S := by
    constructor
    · rintro ⟨hX, hi⟩
      exact ⟨Finset.mem_filter.mpr ⟨hX, hi⟩, ((memM S X).mp hX).1 hi⟩
    · exact fun h => Finset.mem_filter.mp h.1
  have reindex :
      (∑ X ∈ M S, ∑ i ∈ X, (∏ j ∈ X.erase i, z j) * d i) =
        ∑ i ∈ S, d i * (∑ Y ∈ M (S.filter (fun j => j ≠ i ∧ Disjoint (B i) (B j))),
          ∏ j ∈ Y, z j) := by
    rw [Finset.sum_comm' (t := fun X : Finset E => X) (s' := marked) swap]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [mul_comm (d i), Finset.sum_mul]
    refine Finset.sum_bij (fun X _ => X.erase i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro X hX
      obtain ⟨hM, hiX⟩ := Finset.mem_filter.mp hX
      obtain ⟨hsub, hgood⟩ := (memM S X).mp hM
      refine (memM _ _).mpr ⟨?_, ?_⟩
      · intro j hj
        obtain ⟨hne, hjX⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_filter.mpr ⟨hsub hjX, hne, hgood i hiX j hjX hne.symm⟩
      · intro a ha b hb hab
        exact hgood a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab
    · intro X hX Y hY heq
      have hix : i ∈ X := (Finset.mem_filter.mp hX).2
      have hiy : i ∈ Y := (Finset.mem_filter.mp hY).2
      simpa only [Finset.insert_erase hix, Finset.insert_erase hiy] using
        congrArg (fun T : Finset E => insert i T) heq
    · intro Y hY
      obtain ⟨hsub, hgood⟩ := (memM _ Y).mp hY
      have hy (j : E) (hj : j ∈ Y) : j ∈ S ∧ j ≠ i ∧ Disjoint (B i) (B j) :=
        Finset.mem_filter.mp (hsub hj)
      have hnot : i ∉ Y := fun h => (hy i h).2.1 rfl
      refine ⟨insert i Y, ?_, Finset.erase_insert hnot⟩
      refine Finset.mem_filter.mpr ⟨(memM S _).mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjY
        · exact hji.symm ▸ hi
        · exact (hy j hjY).1
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hai | haY
        · subst a
          rcases Finset.mem_insert.mp hb with hbi | hbY
          · exact (hab hbi.symm).elim
          · exact (hy b hbY).2.2
        · rcases Finset.mem_insert.mp hb with hbi | hbY
          · subst b
            exact (hy a haY).2.2.symm
          · exact hgood a haY b hbY hab
  simp only [hZ]
  rw [← reindex]
  exact HasDerivAt.fun_sum (u := M S)
    (A := fun X t => ∏ i ∈ X, (z i + t * d i))
    (A' := fun X => ∑ i ∈ X, (∏ j ∈ X.erase i, z j) * d i) (fun X _ => hprod X)
