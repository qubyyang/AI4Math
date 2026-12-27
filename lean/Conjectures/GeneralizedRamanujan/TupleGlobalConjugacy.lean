import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-- The tuple-conjugacy step for C3 in the manuscript's local parameters section
(`02-local-parameters/paper.md`, line 456 at revision `9eae387a`).
A finite spanning family of image matrices detects the centralizer of the whole tuple. -/
theorem Conjectures.GeneralizedRamanujan.TupleGlobalConjugacy : (by
  classical
  exact ∀ (G : Type) [Group G] (I : Type) (f h : I → G) (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ), Function.Injective ρ → (∀ s : Finset I, ∃ a : G, ∀ i ∈ s, a*f i*a⁻¹=h i) → ∃ a : G, ∀ i, a*f i*a⁻¹=h i) := by
  classical
  intro G _ I f h n ρ hρ hlocal
  let M := Matrix (Fin n) (Fin n) ℂ
  let F : I → M := fun j => ρ (f j)
  obtain ⟨t, ht, _, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range F)
  have hpre (x : ↥(t : Set M)) : ∃ j, F j = (x : M) := ht x.property
  let index (x : ↥(t : Set M)) : I := Classical.choose (hpre x)
  have hindex (x : ↥(t : Set M)) : F (index x) = (x : M) :=
    Classical.choose_spec (hpre x)
  let s : Finset I := Finset.univ.image index
  obtain ⟨a, ha⟩ := hlocal s
  refine ⟨a, fun i => ?_⟩
  obtain ⟨b, hb⟩ := hlocal (insert i s)
  let c := b⁻¹ * a
  have hb' : b * f i = h i * b :=
    mul_inv_eq_iff_eq_mul.mp (hb i (Finset.mem_insert_self i s))
  have hcomm (j : I) (hj : j ∈ s) : c * f j = f j * c := by
    have haj : a * f j = h j * a := mul_inv_eq_iff_eq_mul.mp (ha j hj)
    have hbj : b * f j = h j * b :=
      mul_inv_eq_iff_eq_mul.mp (hb j (Finset.mem_insert_of_mem hj))
    have hmove : b⁻¹ * h j = f j * b⁻¹ := by
      apply inv_mul_eq_iff_eq_mul.mpr
      rw [← mul_assoc, hbj, mul_inv_cancel_right]
    calc
      c * f j = b⁻¹ * (a * f j) := mul_assoc _ _ _
      _ = b⁻¹ * (h j * a) := by rw [haj]
      _ = f j * c := by rw [← mul_assoc, hmove, mul_assoc]
  have hi : F i ∈ Submodule.span ℂ (t : Set M) := by
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hmatrix : ρ c * F i = F i * ρ c := by
    refine Submodule.span_induction (p := fun x _ => ρ c * x = x * ρ c)
      ?_ ?_ ?_ ?_ hi
    · intro x hx
      let y : ↥(t : Set M) := ⟨x, hx⟩
      have hy : index y ∈ s := Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
      have hm : ρ c * F (index y) = F (index y) * ρ c := by
        simpa only [F, map_mul] using congrArg ρ (hcomm (index y) hy)
      simpa only [hindex y] using hm
    · simp
    · intro x y _ _ hx hy
      rw [mul_add, add_mul, hx, hy]
    · intro r x _ hx
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]
  have hci : c * f i = f i * c := by
    apply hρ
    simpa only [F, map_mul] using hmatrix
  apply mul_inv_eq_iff_eq_mul.mpr
  calc
    a * f i = b * (c * f i) := by
      change a * f i = b * ((b⁻¹ * a) * f i)
      rw [← mul_assoc b, mul_inv_cancel_left]
    _ = b * (f i * c) := by rw [hci]
    _ = h i * a := by
      change b * (f i * (b⁻¹ * a)) = h i * a
      rw [← mul_assoc b, hb', mul_assoc, mul_inv_cancel_left]
