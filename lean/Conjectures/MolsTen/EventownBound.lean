import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Order

open scoped BigOperators

theorem Conjectures.MolsTen.EventownBound : (∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ A ∈ F, Even A.card) → (∀ A ∈ F, ∀ B ∈ F, Even (A ∩ B).card) → F.card ≤ 2 ^ (n / 2)) := by
  classical
  intro n F _ hpair
  let K := ZMod 2
  let V := Fin n → K
  let D : LinearMap.BilinForm K V := dotProductBilin K K
  let v (A : Finset (Fin n)) : V := fun i => if i ∈ A then 1 else 0
  have hmem (A : Finset (Fin n)) (i : Fin n) : v A i = 1 ↔ i ∈ A := by
    by_cases hi : i ∈ A <;> simp [v, hi]
  have hv : Function.Injective v := by
    intro A B h
    apply Finset.ext
    intro i
    rw [← hmem A i, ← hmem B i, congrFun h i]
  have hdot (A B : Finset (Fin n)) :
      D (v A) (v B) = ((A ∩ B).card : K) := by
    change (∑ i : Fin n, v A i * v B i) = _
    calc
      _ = ∑ i : Fin n, (if i ∈ A ∩ B then (1 : K) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
          simp [v, Finset.mem_inter, ha, hb]
      _ = _ := by rw [Finset.sum_boole, Finset.filter_univ_mem]
  have hD : D.Nondegenerate := by
    constructor
    · intro x hx
      funext i
      have hi := hx (Pi.single i (1 : K))
      change dotProduct x (Pi.single i (1 : K)) = 0 at hi
      rw [dotProduct_single_one] at hi
      exact hi
    · intro x hx
      funext i
      have hi := hx (Pi.single i (1 : K))
      change dotProduct (Pi.single i (1 : K)) x = 0 at hi
      rw [single_one_dotProduct] at hi
      exact hi
  let u : F → V := fun A => v A.val
  let W : Submodule K V := Submodule.span K (Set.range u)
  have hW : W ≤ D.orthogonal W := by
    change Submodule.span K (Set.range u) ≤ D.orthogonal W
    apply Submodule.span_le.mpr
    rintro _ ⟨A, rfl⟩
    change u A ∈ (Submodule.span K (Set.range u)).orthogonalBilin D
    rw [Submodule.mem_orthogonalBilin_span]
    rintro _ ⟨B, rfl⟩
    change D (v B.val) (v A.val) = 0
    rw [hdot]
    exact (hpair B.val B.property A.val A.property).natCast_zmod_two
  have hdim : Module.finrank K W ≤ n / 2 := by
    have hle := Submodule.finrank_mono hW
    rw [LinearMap.BilinForm.finrank_orthogonal hD, Module.finrank_pi,
      Fintype.card_fin] at hle
    omega
  let e : F → W := fun A => ⟨u A, Submodule.subset_span ⟨A, rfl⟩⟩
  have he : Function.Injective e := by
    intro A B h
    apply Subtype.ext
    apply hv
    exact congrArg (fun x : W => (x : V)) h
  letI : Fintype W := Fintype.ofFinite W
  calc
    F.card = Fintype.card F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card W := Fintype.card_le_of_injective e he
    _ = 2 ^ Module.finrank K W := by
      rw [Module.card_eq_pow_finrank (K := K), show Fintype.card K = 2 from ZMod.card 2]
    _ ≤ 2 ^ (n / 2) := pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) hdim
