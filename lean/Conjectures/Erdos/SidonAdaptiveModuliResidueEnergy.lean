import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic

open Finset
open scoped BigOperators

namespace Conjectures.Erdos

private noncomputable def overlap (H x y : ℕ) : ℝ :=
  ((Ico x (x + H) ∩ Ico y (y + H)).card : ℝ)

private theorem overlap_comm (H x y : ℕ) : overlap H x y = overlap H y x := by
  simp only [overlap, inter_comm]

private theorem overlap_of_le {H x y : ℕ} (h : x ≤ y) :
    overlap H x y = ((H - (y - x) : ℕ) : ℝ) := by
  have he : Ico x (x + H) ∩ Ico y (y + H) = Ico y (x + H) := by
    ext t
    simp only [mem_inter, mem_Ico]
    omega
  rw [overlap, he, Nat.card_Ico]
  congr 1
  omega

private theorem window_energy {S : Finset ℕ} {a L H : ℕ}
    (hS : S ⊆ Ioc a (a + L)) (hL : 0 < L) (hH : 0 < H) :
    (H : ℝ)^2 * (S.card : ℝ)^2 / ((L : ℝ) + H - 1) ≤
      ∑ p ∈ S ×ˢ S, overlap H p.1 p.2 := by
  classical
  let T := Ico (a + 1) (a + L + H)
  let e (t x : ℕ) : ℝ := if t ∈ Ico x (x + H) then 1 else 0
  let w (t : ℕ) : ℝ := ∑ x ∈ S, e t x
  have hsub (x : ℕ) (hx : x ∈ S) : Ico x (x + H) ⊆ T := by
    have hx' := mem_Ioc.mp (hS hx)
    intro t ht
    have ht' := mem_Ico.mp ht
    apply mem_Ico.mpr
    omega
  have hcard : (T.card : ℝ) = (L : ℝ) + H - 1 := by
    have hNat : T.card = L + H - 1 := by
      dsimp only [T]
      rw [Nat.card_Ico]
      omega
    rw [hNat, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hsum : ∑ t ∈ T, w t = (H : ℝ) * S.card := by
    calc
      ∑ t ∈ T, w t = ∑ x ∈ S, ∑ t ∈ T, e t x := sum_comm
      _ = ∑ _x ∈ S, (H : ℝ) := by
        apply sum_congr rfl
        intro x hx
        have hf : T.filter (fun t => t ∈ Ico x (x + H)) = Ico x (x + H) := by
          ext t
          simp only [mem_filter]
          exact ⟨And.right, fun ht => ⟨hsub x hx ht, ht⟩⟩
        simp only [e, ← sum_filter, hf, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,
          Nat.add_sub_cancel_left]
      _ = _ := by simp [mul_comm]
  have hpair (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) :
      ∑ t ∈ T, e t x * e t y = overlap H x y := by
    let U := Ico x (x + H) ∩ Ico y (y + H)
    have hf : T.filter (fun t => t ∈ U) = U := by
      ext t
      simp only [mem_filter]
      exact ⟨And.right, fun ht => ⟨hsub x hx (mem_inter.mp ht).1, ht⟩⟩
    calc
      ∑ t ∈ T, e t x * e t y = ∑ t ∈ T, (if t ∈ U then (1 : ℝ) else 0) := by
        apply sum_congr rfl
        intro t _
        by_cases hx' : t ∈ Ico x (x + H) <;>
          by_cases hy' : t ∈ Ico y (y + H) <;> simp [e, U, hx', hy', -mem_Ico]
      _ = _ := by rw [← sum_filter, hf]; simp [overlap, U]
  have hsq : ∑ t ∈ T, w t ^ 2 = ∑ p ∈ S ×ˢ S, overlap H p.1 p.2 := by
    calc
      ∑ t ∈ T, w t ^ 2 = ∑ t ∈ T, ∑ x ∈ S, ∑ y ∈ S, e t x * e t y := by
        apply sum_congr rfl
        intro t _
        simp only [w]
        rw [pow_two, sum_mul]
        simp only [mul_sum]
      _ = ∑ x ∈ S, ∑ t ∈ T, ∑ y ∈ S, e t x * e t y := sum_comm
      _ = ∑ x ∈ S, ∑ y ∈ S, ∑ t ∈ T, e t x * e t y := by
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := by
        rw [sum_product]
        exact sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => hpair x hx y hy))
  have h := sq_sum_le_card_mul_sum_sq (s := T) (f := w)
  rw [hsum, hcard, hsq] at h
  have hpos : 0 < (L : ℝ) + H - 1 := by
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    exact sub_pos.mpr (hL'.trans_lt (lt_add_of_pos_right _ hH'))
  apply (div_le_iff₀ hpos).2
  rw [mul_comm (∑ p ∈ S ×ˢ S, overlap H p.1 p.2), ← mul_pow]
  exact h

private theorem pair_energy (H : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S ×ˢ S, overlap H p.1 p.2) =
      (H : ℝ) * S.card +
        2 * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), overlap H p.1 p.2 := by
  let U (x y : ℕ) : ℝ := if x < y then overlap H x y else 0
  let E (x y : ℕ) : ℝ := if x = y then H else 0
  have hsplit (x y : ℕ) : overlap H x y = E x y + U x y + U y x := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [E, U, h, h.ne, not_lt_of_ge h.le]
    · simp [E, U, overlap_of_le (le_refl x)]
    · simp [E, U, h, h.ne.symm, not_lt_of_ge h.le, overlap_comm H x y]
  have hd : ∑ x ∈ S, ∑ y ∈ S, E x y = (H : ℝ) * S.card := by
    calc
      _ = ∑ _x ∈ S, (H : ℝ) := by
        apply sum_congr rfl
        intro x hx
        simp [E, hx]
      _ = _ := by simp [mul_comm]
  have hu : ∑ x ∈ S, ∑ y ∈ S, U x y =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), overlap H p.1 p.2 := by
    rw [sum_filter, sum_product]
  calc
    _ = (∑ x ∈ S, ∑ y ∈ S, E x y) + (∑ x ∈ S, ∑ y ∈ S, U x y) +
        (∑ x ∈ S, ∑ y ∈ S, U y x) := by
      simp only [sum_product, hsplit, sum_add_distrib]
    _ = _ := by
      rw [hd, hu, sum_comm (s := S) (t := S) (f := fun x y => U y x), hu]
      ring

private theorem block_energy {S : Finset ℕ} {a L H q : ℕ}
    (hS : S ⊆ Ioc a (a + L)) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (hSid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
        b - a = d - c → a = c ∧ b = d) :
    (H : ℝ)^2 * (∑ r ∈ range q, ((S.filter (fun x => x % q = r)).card : ℝ)^2) /
        ((L : ℝ) + H - 1) ≤
      (H : ℝ) * S.card + 2 * ∑ d ∈ Ico 1 H, ((H : ℝ) - d) *
        (if q ∣ d ∧ d ∈ ((S ×ˢ S).filter (fun p => p.1 < p.2)).image
          (fun p => p.2 - p.1) then 1 else 0) := by
  classical
  let F (r : ℕ) := S.filter (fun x => x % q = r)
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let C := P.filter (fun p => p.1 % q = p.2 % q)
  let D := P.image (fun p => p.2 - p.1)
  change (H : ℝ)^2 * (∑ r ∈ range q, ((F r).card : ℝ)^2) /
      ((L : ℝ) + H - 1) ≤
    (H : ℝ) * S.card + 2 * ∑ d ∈ Ico 1 H, ((H : ℝ) - d) *
      (if q ∣ d ∧ d ∈ D then 1 else 0)
  have hcard : ∑ r ∈ range q, ((F r).card : ℝ) = S.card := by
    exact_mod_cast (sum_card_fiberwise_eq_card_filter (s := S) (t := range q)
      (g := fun x => x % q)).trans (by simp [Nat.mod_lt _ hq])
  have hC (r : ℕ) : C.filter (fun p => p.1 % q = r) =
      (F r ×ˢ F r).filter (fun p => p.1 < p.2) := by
    ext p
    simp only [C, P, F, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨⟨hx, hy⟩, hlt⟩, he⟩, hr⟩
      exact ⟨⟨⟨hx, hr⟩, ⟨hy, he.symm.trans hr⟩⟩, hlt⟩
    · rintro ⟨⟨⟨hx, hr⟩, ⟨hy, hs⟩⟩, hlt⟩
      exact ⟨⟨⟨⟨hx, hy⟩, hlt⟩, hr.trans hs.symm⟩, hr⟩
  have hsum : (∑ r ∈ range q, ∑ p ∈ (F r ×ˢ F r).filter
      (fun p => p.1 < p.2), overlap H p.1 p.2) =
      ∑ p ∈ C, overlap H p.1 p.2 := by
    simp only [← hC]
    exact sum_fiberwise_of_maps_to (fun p _ => mem_range.mpr (Nat.mod_lt p.1 hq)) _
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) C := by
    intro p hp z hz he
    obtain ⟨⟨⟨hpx, hpy⟩, hpl⟩, _⟩ := (by
      simpa only [C, P, mem_coe, mem_filter, mem_product] using hp :
        ((p.1 ∈ S ∧ p.2 ∈ S) ∧ p.1 < p.2) ∧ p.1 % q = p.2 % q)
    obtain ⟨⟨⟨hzx, hzy⟩, hzl⟩, _⟩ := (by
      simpa only [C, P, mem_coe, mem_filter, mem_product] using hz :
        ((z.1 ∈ S ∧ z.2 ∈ S) ∧ z.1 < z.2) ∧ z.1 % q = z.2 % q)
    exact Prod.ext (hSid _ hpx _ hpy _ hzx _ hzy hpl hzl he).1
      (hSid _ hpx _ hpy _ hzx _ hzy hpl hzl he).2
  have himage : C.image (fun p => p.2 - p.1) = D.filter (fun d => q ∣ d) := by
    ext d
    simp only [C, D, mem_image, mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, he⟩, rfl⟩
      have hlt := (mem_filter.mp hp).2
      exact ⟨⟨p, hp, rfl⟩, (Nat.modEq_iff_dvd' hlt.le).mp he⟩
    · rintro ⟨⟨p, hp, rfl⟩, hd⟩
      have hlt := (mem_filter.mp hp).2
      exact ⟨p, ⟨hp, (Nat.modEq_iff_dvd' hlt.le).mpr hd⟩, rfl⟩
  have hdiff : (∑ p ∈ C, overlap H p.1 p.2) =
      ∑ d ∈ Ico 1 H, ((H : ℝ) - d) * (if q ∣ d ∧ d ∈ D then 1 else 0) := by
    let A := C.image (fun p => p.2 - p.1)
    have hA (d : ℕ) : d ∈ A ↔ q ∣ d ∧ d ∈ D := by
      change d ∈ C.image (fun p => p.2 - p.1) ↔ _
      rw [himage, mem_filter, and_comm]
    have hpos (d : ℕ) (hd : d ∈ A) : 1 ≤ d := by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
      have hlt := (mem_filter.mp (mem_filter.mp hp).1).2
      omega
    calc
      _ = ∑ p ∈ C, ((H - (p.2 - p.1) : ℕ) : ℝ) := by
        apply sum_congr rfl
        intro p hp
        exact overlap_of_le (mem_filter.mp (mem_filter.mp hp).1).2.le
      _ = ∑ d ∈ A, ((H - d : ℕ) : ℝ) := (sum_image (f := fun d => ((H - d : ℕ) : ℝ)) hinj).symm
      _ = ∑ d ∈ A.filter (fun d => d ∈ Ico 1 H), ((H - d : ℕ) : ℝ) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro d hd hn
        have hge : H ≤ d := by
          have hp := hpos d hd
          simp only [mem_filter, hd, true_and, mem_Ico] at hn
          omega
        simp [Nat.sub_eq_zero_of_le hge]
      _ = ∑ d ∈ (Ico 1 H).filter (fun d => d ∈ A), ((H : ℝ) - d) := by
        rw [show A.filter (fun d => d ∈ Ico 1 H) =
            (Ico 1 H).filter (fun d => d ∈ A) by ext d; simp [and_comm]]
        apply sum_congr rfl
        intro d hd
        exact Nat.cast_sub (mem_Ico.mp (mem_filter.mp hd).1).2.le
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro d _
        by_cases hd : d ∈ A
        · simp only [ite_eq_left hd, ite_eq_left ((hA d).mp hd), mul_one]
        · have hf := fun hp => hd ((hA d).mpr hp)
          simp only [ite_eq_right hd, ite_eq_right hf, mul_zero]
  calc
    _ = ∑ r ∈ range q, (H : ℝ)^2 * ((F r).card : ℝ)^2 /
        ((L : ℝ) + H - 1) := by simp only [div_eq_mul_inv, mul_sum, sum_mul]
    _ ≤ ∑ r ∈ range q, ∑ p ∈ F r ×ˢ F r, overlap H p.1 p.2 := by
      exact sum_le_sum (fun r _ => window_energy ((filter_subset _ _).trans hS) hL hH)
    _ = _ := by
      simp only [pair_energy, sum_add_distrib, ← mul_sum, hcard, hsum, hdiff]

private theorem charge_moduli {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (q : ι → ℕ) (Q : ℕ) (hq : ∀ i ∈ s, q i ≤ Q) :
    (∑ i ∈ s, (q i : ℝ)) ≤ (↑(t.sup q) : ℝ) + Q * (s.card.choose 2 : ℝ) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hi' : (q i : ℝ) ≤ (↑(t.sup q) : ℝ) := by
      exact_mod_cast le_sup (f := q) (hst hi)
    have hb : (∑ j ∈ s.erase i, (q j : ℝ)) ≤ (s.erase i).card * (Q : ℝ) := by
      calc
        _ ≤ ∑ _j ∈ s.erase i, (Q : ℝ) := by
          apply sum_le_sum
          intro j hj
          exact_mod_cast hq j (mem_of_mem_erase hj)
        _ = _ := by simp
    have hc : ((s.erase i).card : ℝ) ≤ (s.card.choose 2 : ℝ) := by
      rw [card_erase_of_mem hi]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr ⟨i, hi⟩)
      rw [hk, Nat.choose_succ_succ, Nat.choose_one_right]
      simp
    have he := mul_le_mul_of_nonneg_right hc (show 0 ≤ (Q : ℝ) by positivity)
    rw [← sum_erase_add s (fun j => (q j : ℝ)) hi]
    rw [mul_comm (Q : ℝ), add_comm (↑(t.sup q) : ℝ)]
    gcongr
    exact hb.trans he
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

end Conjectures.Erdos

theorem Conjectures.Erdos.SidonAdaptiveModuliResidueEnergy : (by
  classical
  exact
    let sid := fun S : Finset ℕ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
        b - a = d - c → a = c ∧ b = d
    let D := fun S : Finset ℕ =>
      (S ×ˢ S).filter (fun p => p.1 < p.2) |>.image (fun p => p.2 - p.1)
    ∀ (n H Q : ℕ) (B : Fin n → Finset ℕ) (a L q : Fin n → ℕ),
    0 < H → (∀ i, 0 < L i ∧ 0 < q i ∧ q i ≤ Q) →
    (∀ i, sid (B i) ∧ B i ⊆ Finset.Ioc (a i) (a i + L i)) →
    let R := fun d : ℕ => (Finset.univ.filter (fun i => q i ∣ d ∧ d ∈ D (B i))).card
    let M := fun d : ℕ => (Finset.univ.filter (fun i => q i ∣ d)).sup q
    let u := fun i r => ((B i).filter (fun x => x % q i = r)).card
    (∑ i, (q i : ℝ) * (H : ℝ)^2 * (∑ r ∈ Finset.range (q i), (u i r : ℝ)^2) /
        ((L i : ℝ) + H - 1)) ≤
      (Q : ℝ) * H * (∑ i, ((B i).card : ℝ)) +
      2 * ∑ d ∈ Finset.Ico 1 H, ((H : ℝ) - d) *
        ((M d : ℝ) + Q * (Nat.choose (R d) 2 : ℝ))) := by
  classical
  intro sid D n H Q B a L q hH hLq hB
  let A (d : ℕ) := univ.filter (fun i : Fin n => q i ∣ d ∧ d ∈ D (B i))
  let T (d : ℕ) := univ.filter (fun i : Fin n => q i ∣ d)
  let E (i : Fin n) (d : ℕ) : ℝ := if i ∈ A d then 1 else 0
  let N (i : Fin n) : ℝ :=
    (H : ℝ)^2 * (∑ r ∈ range (q i), (((B i).filter (fun x => x % q i = r)).card : ℝ)^2) /
      ((L i : ℝ) + H - 1)
  change (∑ i, (q i : ℝ) * (H : ℝ)^2 *
      (∑ r ∈ range (q i), (((B i).filter (fun x => x % q i = r)).card : ℝ)^2) /
        ((L i : ℝ) + H - 1)) ≤
    (Q : ℝ) * H * (∑ i, ((B i).card : ℝ)) +
      2 * ∑ d ∈ Ico 1 H, ((H : ℝ) - d) * ((↑((T d).sup q) : ℝ) + Q * ((A d).card.choose 2 : ℝ))
  have hblock (i : Fin n) :
      N i ≤ (H : ℝ) * (B i).card +
        2 * ∑ d ∈ Ico 1 H, ((H : ℝ) - d) * E i d := by
    simpa only [N, E, A, D, mem_filter, mem_univ, true_and] using
      (Conjectures.Erdos.block_energy (hB i).2 (hLq i).1 hH (hLq i).2.1 (hB i).1)
  have hcharge (d : ℕ) :
      (∑ i : Fin n, (q i : ℝ) * E i d) ≤ (↑((T d).sup q) : ℝ) + Q * ((A d).card.choose 2 : ℝ) := by
    have hsub : A d ⊆ T d := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
    have he : (∑ i : Fin n, (q i : ℝ) * E i d) = ∑ i ∈ A d, (q i : ℝ) := by
      rw [show A d = univ.filter (fun i => i ∈ A d) by ext i; simp]
      rw [sum_filter]
      exact sum_congr rfl (fun i _ => by by_cases hi : i ∈ A d <;> simp [E, hi])
    rw [he]
    exact Conjectures.Erdos.charge_moduli hsub q Q (fun i _ => (hLq i).2.2)
  calc
    _ = ∑ i, (q i : ℝ) * N i := by
      apply sum_congr rfl
      intro i _
      simp only [N, mul_div_assoc, mul_assoc]
    _ ≤ ∑ i, (q i : ℝ) * ((H : ℝ) * (B i).card +
        2 * ∑ d ∈ Ico 1 H, ((H : ℝ) - d) * E i d) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hblock i) (by positivity))
    _ = (∑ i, (q i : ℝ) * H * (B i).card) +
        2 * ∑ d ∈ Ico 1 H, ((H : ℝ) - d) * ∑ i, (q i : ℝ) * E i d := by
      simp only [mul_add, sum_add_distrib, ← mul_assoc (q _ : ℝ) (H : ℝ)]
      congr 1
      calc
        (∑ i : Fin n, (q i : ℝ) * (2 * ∑ d ∈ Ico 1 H, ((H : ℝ) - d) * E i d)) =
            ∑ i : Fin n, ∑ d ∈ Ico 1 H,
              2 * (((H : ℝ) - d) * ((q i : ℝ) * E i d)) := by
          apply sum_congr rfl
          intro i _
          rw [← mul_assoc, mul_sum]
          exact sum_congr rfl (fun d _ => by ring)
        _ = _ := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ _ := by
      have hdiag : (∑ i, (q i : ℝ) * H * (B i).card) ≤
          (Q : ℝ) * H * (∑ i, ((B i).card : ℝ)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        have hi : (q i : ℝ) ≤ Q := by exact_mod_cast (hLq i).2.2
        gcongr
      have hoff : (∑ d ∈ Ico 1 H, ((H : ℝ) - d) * ∑ i, (q i : ℝ) * E i d) ≤
          ∑ d ∈ Ico 1 H, ((H : ℝ) - d) * ((↑((T d).sup q) : ℝ) + Q * ((A d).card.choose 2 : ℝ)) := by
        apply sum_le_sum
        intro d hd
        have hd' : (d : ℝ) ≤ H := by exact_mod_cast (mem_Ico.mp hd).2.le
        exact mul_le_mul_of_nonneg_left (hcharge d) (sub_nonneg.mpr hd')
      gcongr
