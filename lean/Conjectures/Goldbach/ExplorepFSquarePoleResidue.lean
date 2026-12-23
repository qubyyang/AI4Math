import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExplorepFSquarePoleResidue : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    let S := A.filter (fun m => ∃ p : ℕ, p.Prime ∧ m = p^2)
    Filter.Tendsto (fun t : ℝ => (t+1) * ∑ m ∈ A, (1:ℝ)/(t+x m))
      (nhdsWithin (-1) ({-1}ᶜ : Set ℝ)) (nhds (S.card : ℝ))) := by
  classical
  intro N _hN _hEven A _B d x S
  have hdiv_pair : ∀ a b : ℕ, a.Prime → b.Prime →
      (Finset.Ico 2 (a * b)).filter (fun j => j ∣ a * b) = {a, b} := by
    intro a b ha hb
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hj2, hjlt⟩, hdvd⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨u, v, hu, hv, rfl⟩
      rcases ha.eq_one_or_self_of_dvd u hu with rfl | rfl <;>
        rcases hb.eq_one_or_self_of_dvd v hv with rfl | rfl
      · omega
      · right; omega
      · left; omega
      · omega
    · rintro (rfl | rfl)
      · exact ⟨⟨ha.two_le, lt_mul_of_one_lt_right ha.pos hb.one_lt⟩, dvd_mul_right j b⟩
      · exact ⟨⟨hb.two_le, lt_mul_of_one_lt_left hb.pos ha.one_lt⟩, dvd_mul_left j a⟩
  have hdiv_prime : ∀ m : ℕ, m.Prime →
      (Finset.Ico 2 m).filter (fun j => j ∣ m) = ∅ := by
    intro m hm
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hj2, hjlt⟩, hdvd⟩
    rcases hm.eq_one_or_self_of_dvd j hdvd with rfl | rfl <;> omega
  have hx_eq_one_iff : ∀ m ∈ A, x m = 1 ↔ ∃ p : ℕ, p.Prime ∧ m = p^2 := by
    intro m hm
    have htype := (Finset.mem_filter.mp hm).2.2.2.2
    rcases htype with hp | ⟨a, b, ha, hb, rfl⟩
    · constructor
      · intro hx1
        have hd0 : d m = 0 := by simp [d, hdiv_prime m hp]
        simp [x, hd0] at hx1
      · rintro ⟨p, hp', hmp⟩
        exfalso
        have hpd : p ∣ m := by rw [hmp, sq]; exact dvd_mul_right p p
        rcases hp.eq_one_or_self_of_dvd p hpd with h1 | h2
        · exact hp'.ne_one h1
        · rw [hmp, sq] at h2
          nlinarith [hp'.one_lt]
    · by_cases hab : a = b
      · subst hab
        have hset : (Finset.Ico 2 (a * a)).filter (fun j => j ∣ a * a) = {a} := by
          rw [hdiv_pair a a ha ha]; simp
        have hda : d (a * a) = a := by simp [d, hset]
        have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne_zero
        have hx1 : x (a * a) = 1 := by
          dsimp [x]
          rw [hda]
          push_cast
          field_simp [ha_ne]
        exact ⟨fun _ => ⟨a, ha, by rw [sq]⟩, fun _ => hx1⟩
      · have hda : d (a * b) = a + b := by
          simp [d, hdiv_pair a b ha hb, Finset.sum_pair hab]
        have hge : 4 ≤ x (a * b) := by
          dsimp [x]
          rw [hda]
          have hpos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos ha.pos hb.pos
          rw [le_div_iff₀ hpos]
          push_cast
          nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
        constructor
        · intro hx1; linarith
        · rintro ⟨p, hp', heq⟩
          exfalso
          have hpa : p ∣ a * b := by rw [heq, sq]; exact dvd_mul_right p p
          rcases hp'.dvd_mul.mp hpa with h1 | h2
          · have hp_a : p = a := (ha.eq_one_or_self_of_dvd p h1).resolve_left hp'.ne_one
            subst hp_a
            have hp_b : p = b := Nat.mul_left_cancel hp'.pos (by rw [← sq, ← heq])
            exact hab hp_b
          · have hp_b : p = b := (hb.eq_one_or_self_of_dvd p h2).resolve_left hp'.ne_one
            subst hp_b
            have hp_a : p = a := Nat.mul_right_cancel hp'.pos (by rw [← sq, ← heq])
            exact hab hp_a.symm
  have hS_eq : (S.card : ℝ) = ∑ m ∈ A, if m ∈ S then (1 : ℝ) else 0 := by
    simp only [Finset.sum_boole, Nat.cast_inj]
    congr 1
    ext m
    simp [S]
  rw [hS_eq]
  have hfun : (fun t : ℝ => (t + 1) * ∑ m ∈ A, (1 : ℝ) / (t + x m)) =
      fun t : ℝ => ∑ m ∈ A, (t + 1) / (t + x m) := by
    ext t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hfun]
  have hterm : ∀ m ∈ A, Filter.Tendsto (fun t : ℝ => (t + 1) / (t + x m))
      (nhdsWithin (-1) ({-1}ᶜ : Set ℝ)) (nhds (if m ∈ S then (1 : ℝ) else 0)) := by
    intro m hm
    by_cases hmS : m ∈ S
    · simp only [hmS, ↓reduceIte]
      have hx1 : x m = 1 := (hx_eq_one_iff m hm).mpr (Finset.mem_filter.mp hmS).2
      rw [hx1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htne : t + 1 ≠ 0 := by
        intro h
        exact ht (Set.mem_singleton_iff.mpr (by linarith))
      exact (div_self htne).symm
    · simp only [hmS, ↓reduceIte]
      have hxne : x m ≠ 1 := by
        intro hx1
        exact hmS (Finset.mem_filter.mpr ⟨hm, (hx_eq_one_iff m hm).mp hx1⟩)
      have hid : Filter.Tendsto (fun t : ℝ => t)
          (nhdsWithin (-1) ({-1}ᶜ : Set ℝ)) (nhds (-1)) :=
        Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      have hnum : Filter.Tendsto (fun t : ℝ => t + 1)
          (nhdsWithin (-1) ({-1}ᶜ : Set ℝ)) (nhds 0) := by
        simpa using hid.add (tendsto_const_nhds (x := (1 : ℝ)))
      have hden : Filter.Tendsto (fun t : ℝ => t + x m)
          (nhdsWithin (-1) ({-1}ᶜ : Set ℝ)) (nhds (-1 + x m)) := by
        exact hid.add (tendsto_const_nhds (x := x m))
      have hlim := hnum.div hden (by intro h; exact hxne (by linarith))
      simpa only [Pi.div_def, zero_div] using hlim
  have hsum : ∀ T : Finset ℕ,
      (∀ m ∈ T, Filter.Tendsto (fun t : ℝ => (t + 1) / (t + x m))
        (nhdsWithin (-1) ({-1}ᶜ : Set ℝ)) (nhds (if m ∈ S then (1 : ℝ) else 0))) →
      Filter.Tendsto (fun t : ℝ => ∑ m ∈ T, (t + 1) / (t + x m))
        (nhdsWithin (-1) ({-1}ᶜ : Set ℝ)) (nhds (∑ m ∈ T, if m ∈ S then (1 : ℝ) else 0)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s ha ih =>
      intro hT
      simp_rw [Finset.sum_insert ha]
      exact (hT a (Finset.mem_insert_self a s)).add
        (ih (fun m hm => hT m (Finset.mem_insert_of_mem hm)))
  exact hsum A hterm
