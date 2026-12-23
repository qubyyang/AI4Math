import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExplorepGCycleApex : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ S : Finset ℕ, S ⊆ V → S.image f = S → ∀ q ∈ S, (∀ x ∈ S, x ≤ q) → N % q ∈ S ∧ f (N % q) = q ∧ (∀ x ∈ S, f x = q → x = N % q)) := by
  classical
  intro N _hN _hEven V f S hSV himg q hq hmax
  have huniq : ∀ x ∈ S, f x = q → x = N % q := by
    intro x hx hfx
    have hxV := hSV hx
    have hqV := hSV hq
    simp only [V, Finset.mem_filter, Finset.mem_range] at hxV hqV
    have hx_le_q : x ≤ q := hmax x hx
    have hq_dvd_Nx : q ∣ N - x := by have := Nat.minFac_dvd (N - x); change f x ∣ N - x at this; rwa [hfx] at this
    have hx_ltN : x < N := by nlinarith [hxV.2.1.two_le]
    have hx_ne_q : x ≠ q := by
      intro heq; subst heq
      have hdN : x ∣ N := by
        have := Nat.dvd_add hq_dvd_Nx (dvd_refl x)
        rwa [Nat.sub_add_cancel hx_ltN.le] at this
      exact hxV.2.2.2 hdN
    have hx_lt_q : x < q := lt_of_le_of_ne hx_le_q hx_ne_q
    obtain ⟨t, ht⟩ := hq_dvd_Nx
    have hN_eq : N = x + q * t := by omega
    rw [hN_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx_lt_q]
  have hq_mem : q ∈ S.image f := himg.symm ▸ hq
  obtain ⟨x, hxS, hfx⟩ := Finset.mem_image.mp hq_mem
  have hx_eq : x = N % q := huniq x hxS hfx
  exact ⟨hx_eq ▸ hxS, hx_eq ▸ hfx, huniq⟩
