import Mathlib

theorem Conjectures.LanglandsBridges.E7MovingCartanLineOccurrence : (by
  classical
  exact
    ∀ (k E R X I V : Type) [Field k] [CharP k 2] [IsAlgClosed k]
      [Field E] [CharZero E] (c : R → X → PowerSeries k)
      (T : R → ℤ → Type) [∀ r i, AddCommGroup (T r i)] [∀ r i, Module E (T r i)]
      (L : ℕ → ℕ → Type) [∀ a b, AddCommGroup (L a b)] [∀ a b, Module E (L a b)]
      (w : ∀ a b, L a b) (Y : R → X → ℕ → ℕ → ℤ → Type)
      [∀ r x a b i, AddCommGroup (Y r x a b i)] [∀ r x a b i, Module E (Y r x a b i)]
      (ev : ∀ r x a b i, TensorProduct E (T r i) (L a b) →ₗ[E] Y r x a b i)
      (F : ℕ → Type) [∀ m, AddCommGroup (F m)] [∀ m, Module E (F m)]
      (op : ∀ m, I → Module.End E (F m)) (e : I → E)
      (P : ℕ → Type) (S : V → Type) (target : ∀ v, S v) (sat : ∀ m, P m → ∀ v, S v),
      let occ := ∃ m : ℕ, 1 ≤ m ∧
        (∃ f : F m, f ≠ 0 ∧ ∀ j, op m j f = e j • f) ∧
        (∃ π : P m, ∀ v, sat m π v = target v)
      let step := fun (j : Fin 3) (z : PowerSeries k) (p : Fin 4 → PowerSeries k) =>
        fun i : Fin 4 => if i = 3 then p 3 + z * p j.castSucc
          else if i = j.castSucc then p i else p i + z
      let norm := fun (u : PowerSeries k) (s : k) =>
        let z := PowerSeries.C s
        step 2 z (step 1 z (step 0 z ![0,0,0,u]))
      let good := fun p : Fin 4 → PowerSeries k =>
        p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 ∧
        PowerSeries.coeff 0 (p 3) = 0 ∧ PowerSeries.coeff 1 (p 3) ≠ 0
      ((∀ r i, Subsingleton (T r i)) → occ) →
      (∀ a b, 1 ≤ a → 1 ≤ b → w a b ≠ 0) →
      (∀ r x a b, 1 ≤ a → 1 ≤ b → (∃ s, good (norm (c r x) s)) →
        ∀ i, Function.Injective (ev r x a b i)) →
      (∀ r, ∃ x a b, 1 ≤ a ∧ 1 ≤ b ∧ PowerSeries.coeff 1 (c r x) ≠ 0 ∧
        ∀ i (v : T r i), ev r x a b i (TensorProduct.tmul E v (w a b)) = 0) →
      (∀ r x, PowerSeries.coeff 1 (c r x) ≠ 0 →
        ∃ s, good (norm (c r x) s)) ∧
      (∀ r i, Subsingleton (T r i)) ∧ occ) := by
  classical
  intro k E R X I V _ _ _ _ _ c T _ _ L _ _ w Y _ _ ev F _ _ op e P S target sat
  intro occ step norm good hocc hw hinj hsite
  have normalize : ∀ r x, PowerSeries.coeff 1 (c r x) ≠ 0 →
      ∃ s, good (norm (c r x) s) := by
    intro r x hx
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff 0 (c r x)) zero_lt_two
    rw [pow_two] at hs
    let z : PowerSeries k := PowerSeries.C s
    have hz : z + z = 0 := by
      rw [show z = PowerSeries.C s from rfl, ← map_add, CharTwo.add_self_eq_zero, map_zero]
    refine ⟨s, ?_⟩
    have last : norm (c r x) s 3 = c r x + z * z := by
      change c r x + z * 0 + z * (0 + z) + z * (0 + z + z) = _
      rw [mul_zero, add_zero, zero_add, hz, mul_zero, add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 + z + z = 0
      rwa [zero_add]
    · change 0 + z + z = 0
      rwa [zero_add]
    · change 0 + z + z = 0
      rwa [zero_add]
    · rw [last, map_add]
      simp [z, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, hs, CharTwo.add_self_eq_zero]
    · rw [last, map_add]
      simpa [z, PowerSeries.coeff_C_mul, PowerSeries.coeff_C] using hx
  have trivialT : ∀ r i, Subsingleton (T r i) := by
    intro r
    obtain ⟨x, a, b, ha, hb, hx, vanish⟩ := hsite r
    have injective := hinj r x a b ha hb (normalize r x hx)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one E (hw a b ha hb)
    intro i
    have zero : ∀ v : T r i, v = 0 := by
      intro v
      have ht : TensorProduct.tmul E v (w a b) = 0 :=
        injective i ((vanish i v).trans (map_zero (ev r x a b i)).symm)
      have h := congrArg (TensorProduct.map (LinearMap.id : T r i →ₗ[E] T r i) φ) ht
      have h' := congrArg (TensorProduct.rid E (T r i)) h
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply, hφ,
        TensorProduct.rid_tmul, one_smul, map_zero] using h'
    exact ⟨fun v u => (zero v).trans (zero u).symm⟩
  exact ⟨normalize, trivialT, hocc trivialT⟩
