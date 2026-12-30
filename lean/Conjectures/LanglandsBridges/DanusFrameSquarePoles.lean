import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Subring.Defs

theorem Conjectures.LanglandsBridges.DanusFrameSquarePoles : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharP K 2] (R : Subring K) (t α : K) (m : ℕ),
      t ∈ R → α ∈ R →
      let allowed := fun x z : K => t^(m/2)*x ∈ R ∧ t^m*z ∈ R
      let T := fun p : K × K => (p.1, p.2 + α*p.1^2)
      (∀ p q : K × K,
        (allowed (p.1-q.1) (p.2-q.2) ↔
         allowed ((T p).1-(T q).1) ((T p).2-(T q).2))) ∧
      Function.Involutive T) := by
  intro K hField hChar R t α m ht hα
  let allowed : K → K → Prop :=
    fun x z => t ^ (m / 2) * x ∈ R ∧ t ^ m * z ∈ R
  let T : K × K → K × K := fun p => (p.1, p.2 + α * p.1 ^ 2)
  change (∀ p q : K × K,
    allowed (p.1 - q.1) (p.2 - q.2) ↔
      allowed ((T p).1 - (T q).1) ((T p).2 - (T q).2)) ∧ Function.Involutive T
  have hT : Function.Involutive T := by
    intro p
    apply Prod.ext
    · rfl
    · change p.2 + α * p.1 ^ 2 + α * p.1 ^ 2 = p.2
      exact CharTwo.add_cancel_right _ _
  have hpow : t ^ (m % 2) * (t ^ (m / 2)) ^ 2 = t ^ m := by
    rw [← pow_mul' t 2 (m / 2), ← pow_add, Nat.mod_add_div]
  have hcorrection (x : K) (hx : t ^ (m / 2) * x ∈ R) :
      t ^ m * (α * x ^ 2) ∈ R := by
    have heq : t ^ m * (α * x ^ 2) =
        (t ^ (m % 2) * α) * (t ^ (m / 2) * x) ^ 2 := by
      rw [mul_pow, ← hpow]
      exact mul_mul_mul_comm _ _ _ _
    rw [heq]
    exact R.mul_mem (R.mul_mem (R.pow_mem ht (m % 2)) hα) (R.pow_mem hx 2)
  have hforward (p q : K × K) (hpq : allowed (p.1 - q.1) (p.2 - q.2)) :
      allowed ((T p).1 - (T q).1) ((T p).2 - (T q).2) := by
    change t ^ (m / 2) * (p.1 - q.1) ∈ R ∧
      t ^ m * ((p.2 + α * p.1 ^ 2) - (q.2 + α * q.1 ^ 2)) ∈ R
    refine ⟨hpq.1, ?_⟩
    have hdiff : (p.2 + α * p.1 ^ 2) - (q.2 + α * q.1 ^ 2) =
        (p.2 - q.2) + α * (p.1 - q.1) ^ 2 := by
      simpa only [CharTwo.sub_eq_add, CharTwo.add_sq, mul_add] using
        (add_add_add_comm p.2 (α * p.1 ^ 2) q.2 (α * q.1 ^ 2))
    rw [hdiff, mul_add]
    exact R.add_mem hpq.2 (hcorrection _ hpq.1)
  refine ⟨?_, hT⟩
  intro p q
  refine ⟨hforward p q, ?_⟩
  intro hpq
  simpa only [hT p, hT q] using hforward (T p) (T q) hpq
