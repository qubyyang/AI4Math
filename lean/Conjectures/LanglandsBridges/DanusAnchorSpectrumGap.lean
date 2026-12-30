import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusAnchorSpectrumGap : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [CharZero k] [Fintype I]
      [AddCommGroup V] [Module k V] (A : I → Module.End k V),
      4 ≤ Fintype.card I →
      (∀ i x t, x ≠ 0 → A i x = t • x → ∃ n : ℤ, t = (n:k)) →
      ∀ x : V, (∀ s : Finset I, s.card = 3 → ∑ i ∈ s, A i x = (8:k) • x) → x = 0) := by
  classical
  intro k I V _ _ _ _ _ A hcard hintegral x hsum
  by_contra hx
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := I)
    (by simpa only [Fintype.card_fin] using hcard)
  have triple (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      A (e i) x + (A (e j) x + A (e l) x) = (8 : k) • x := by
    have hj : e j ∉ ({e l} : Finset I) :=
      Finset.notMem_singleton.mpr (e.injective.ne hjl)
    have hi : e i ∉ ({e j, e l} : Finset I) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim (e.injective.ne hij) (e.injective.ne hil)
    have hc : ({e i, e j, e l} : Finset I).card = 3 := by
      rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj,
        Finset.card_singleton]
    simpa only [Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_singleton]
      using hsum ({e i, e j, e l} : Finset I) hc
  have eq_of_add_eq {a b c : V} (h : a + c = b + c) : a = b := by
    simpa only [add_assoc, add_neg_cancel, add_zero] using
      congrArg (fun v : V => v + (-c)) h
  have h0 : A (e 0) x = A (e 3) x :=
    eq_of_add_eq ((triple 0 1 2 (by decide) (by decide) (by decide)).trans
      (triple 3 1 2 (by decide) (by decide) (by decide)).symm)
  have h1 : A (e 1) x = A (e 3) x :=
    eq_of_add_eq ((triple 1 0 2 (by decide) (by decide) (by decide)).trans
      (triple 3 0 2 (by decide) (by decide) (by decide)).symm)
  have h2 : A (e 2) x = A (e 3) x :=
    eq_of_add_eq ((triple 2 0 1 (by decide) (by decide) (by decide)).trans
      (triple 3 0 1 (by decide) (by decide) (by decide)).symm)
  have hmul : (3 : k) • A (e 3) x = (8 : k) • x := by
    calc
      (3 : k) • A (e 3) x = ((1 : k) + (1 + 1)) • A (e 3) x := by norm_num
      _ = A (e 3) x + (A (e 3) x + A (e 3) x) := by
        simp only [add_smul, one_smul]
      _ = (8 : k) • x := by
        simpa only [h0, h1, h2] using triple 0 1 2 (by decide) (by decide) (by decide)
  have hthree : (3 : k) ≠ 0 := by norm_num
  have heig : A (e 3) x = ((8 : k) / 3) • x := by
    rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hthree]
    exact hmul
  obtain ⟨n, hn⟩ := hintegral (e 3) x ((8 : k) / 3) hx heig
  have hcast : ((n * 3 : ℤ) : k) = ((8 : ℤ) : k) := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using ((div_eq_iff hthree).mp hn).symm
  have hint : n * 3 = 8 := Int.cast_injective hcast
  have hnot : ¬ ((3 : ℤ) ∣ 8) := by norm_num
  exact hnot ⟨n, hint.symm.trans (mul_comm n 3)⟩
