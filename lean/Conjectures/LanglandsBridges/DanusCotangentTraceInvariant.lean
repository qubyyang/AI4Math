import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

theorem Conjectures.LanglandsBridges.DanusCotangentTraceInvariant : (by
  classical
  exact
    ∀ (k A : Type) [Field k] [Ring A] [Algebra k A]
      (T : A →ₗ[k] k) (x : A) (C : Fin 2 → A),
      (∀ a b, T (a*b) = T (b*a)) →
      (∀ i, Commute x (C i)) → (∀ i, T (x * C i) = 0) →
      let N := Submodule.span k {z | ∃ a : A, ∃ t : k, z = a*x - x*a + t • x}
      ∃! f : (A ⧸ N) →ₗ[k] (Fin 2 → k), ∀ y i, f (N.mkQ y) i = T (y * C i)) := by
  classical
  intro k A _ _ _ T x C htrace hcomm horth N
  let g : A →ₗ[k] (Fin 2 → k) :=
    LinearMap.pi (fun i => T.comp (LinearMap.mulRight k (C i)))
  have hN : N ≤ LinearMap.ker g := by
    dsimp only [N]
    apply Submodule.span_le.mpr
    rintro z ⟨a, t, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change T ((a * x - x * a + t • x) * C i) = 0
    have hcancel : T ((a * x) * C i) = T ((x * a) * C i) := by
      calc
        T ((a * x) * C i) = T ((a * C i) * x) :=
          congrArg (fun b : A => T b) ((hcomm i).right_comm a)
        _ = T (x * (a * C i)) := htrace (a * C i) x
        _ = T ((x * a) * C i) := by rw [mul_assoc]
    simp only [add_mul, sub_mul, Algebra.smul_mul_assoc, map_add, map_sub,
      T.map_smul, hcancel, horth i, sub_self, smul_zero, add_zero]
  let f : (A ⧸ N) →ₗ[k] (Fin 2 → k) := N.liftQ g hN
  have hf : ∀ y i, f (N.mkQ y) i = T (y * C i) := by
    intro y i
    calc
      f (N.mkQ y) i = g y i := congrFun (N.liftQ_apply g (h := hN) y) i
      _ = T (y * C i) := rfl
  refine ⟨f, hf, ?_⟩
  intro f' hf'
  apply LinearMap.ext
  intro q
  obtain ⟨y, rfl⟩ := N.mkQ_surjective q
  funext i
  exact (hf' y i).trans (hf y i).symm
