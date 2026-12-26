import Mathlib

open Finset
open scoped Matrix

namespace RoughTraceProof

noncomputable section

variable {N : ℕ}

private def seg (N a c : ℕ) : Finset (Fin N) :=
  univ.filter fun r => a ≤ r.val ∧ r.val < c

private theorem inside (a c : ℕ) (i : Fin N) :
    i ∈ seg N a c ↔ a ≤ i.val ∧ i.val < c := by
  simp [seg]

private def gap (w : Fin N → ℝ) (a c : ℕ) : ℝ :=
  ∑ i ∈ seg N a c, w i

private theorem gap_empty (w : Fin N → ℝ) {a c : ℕ} (h : c ≤ a) :
    gap w a c = 0 := by
  have hz : seg N a c = ∅ := by
    ext i
    simp only [inside, notMem_empty, iff_false]
    omega
  simp [gap, hz]

private theorem gap_split (w : Fin N → ℝ) {a m c : ℕ} (h : a ≤ m) (g : m ≤ c) :
    gap w a c = gap w a m + gap w m c := by
  have hu : seg N a c = seg N a m ∪ seg N m c := by
    ext i
    simp only [mem_union, inside]
    omega
  have hd : Disjoint (seg N a m) (seg N m c) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rw [inside] at hi hj
    omega
  unfold gap
  rw [hu, sum_union hd]

private theorem gap_bound (w : Fin N → ℝ) {a i j c : ℕ} (h : a ≤ i) (g : j ≤ c) :
    |gap w i j| ≤ gap (fun r => |w r|) a c := by
  refine (abs_sum_le_sum_abs w (seg N i j)).trans ?_
  unfold gap
  apply sum_le_sum_of_subset_of_nonneg
  · intro r hr
    rw [inside] at hr ⊢
    omega
  · intros
    exact abs_nonneg _

private theorem frob (A : Fin N → Fin N → ℝ) (d : ℝ) (hn : 1 ≤ N)
    (hu : ∀ i j : Fin N, j.val ≤ i.val → A i j = 0)
    (hb : ∀ i j : Fin N, i.val < j.val → |A i j| ≤ 1 / (N : ℝ) * d) :
    (∑ i, ∑ j, (A i j) ^ 2) ≤ (1 / 2 : ℝ) * d ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h : ∀ i j, (A i j) ^ 2 + (A j i) ^ 2 ≤ (1 / (N : ℝ) * d) ^ 2 := by
    intro i j
    rcases lt_trichotomy i.val j.val with h | h | h
    · rw [hu j i h.le, zero_pow (by decide : 2 ≠ 0), add_zero, ← sq_abs (A i j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb i j h) 2
    · rw [hu i j h.ge, hu j i h.le]
      simpa using sq_nonneg (1 / (N : ℝ) * d)
    · rw [hu i j h.le, zero_pow (by decide : 2 ≠ 0), zero_add, ← sq_abs (A j i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb j i h) 2
  have hs : (∑ i : Fin N, ∑ j : Fin N, ((A i j) ^ 2 + (A j i) ^ 2)) ≤ d ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 / (N : ℝ) * d) ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
      _ = d ^ 2 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  simp only [sum_add_distrib] at hs
  have hs' : (∑ i, ∑ j, (A j i) ^ 2) = ∑ i, ∑ j, (A i j) ^ 2 := sum_comm
  rw [hs'] at hs
  linarith

private def len (u : Fin N → ℝ) := Real.sqrt (∑ i, u i ^ 2)

private def Cover (A : Fin N → Fin N → ℝ) (C : ℝ) : Prop :=
  ∃ (ι : Type) (_inst : Fintype ι) (u v : ι → Fin N → ℝ),
    (∀ i j, A i j = ∑ t, u t i * v t j) ∧ (∑ t, len (u t) * len (v t)) ≤ C

private theorem relax {A : Fin N → Fin N → ℝ} {C B : ℝ}
    (h : Cover A C) (hb : C ≤ B) : Cover A B := by
  obtain ⟨ι, inst, u, v, he, hc⟩ := h
  exact ⟨ι, inst, u, v, he, hc.trans hb⟩

private theorem combine {A B : Fin N → Fin N → ℝ} {C E : ℝ}
    (h : Cover A C) (g : Cover B E) :
    Cover (fun i j => A i j + B i j) (C + E) := by
  obtain ⟨ι, inst, u, v, he, hc⟩ := h
  obtain ⟨κ, inst', x, y, hf, hd⟩ := g
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim u x, Sum.elim v y, ?_, ?_⟩
  · intro i j
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (fun p q : ℝ => p + q) (he i j) (hf i j)
  · rw [Fintype.sum_sum_type]
    exact add_le_add hc hd

private theorem rankOne (u v : Fin N → ℝ) {C : ℝ} (hc : len u * len v ≤ C) :
    Cover (fun i j => u i * v j) C := by
  refine ⟨Unit, inferInstance, fun _ => u, fun _ => v, ?_, ?_⟩
  · simp
  · simpa using hc

private def cut (S : Finset (Fin N)) (u : Fin N → ℝ) (i : Fin N) :=
  if i ∈ S then u i else 0

private theorem len_cut (S : Finset (Fin N)) (u : Fin N → ℝ) {L d : ℝ}
    (hl : (S.card : ℝ) ≤ L) (hd : 0 ≤ d) (hu : ∀ i ∈ S, |u i| ≤ d) :
    len (cut S u) ≤ Real.sqrt L * d := by
  have hL : 0 ≤ L := le_trans (by positivity : (0 : ℝ) ≤ S.card) hl
  calc
    _ = Real.sqrt (∑ i ∈ S, u i ^ 2) := by
      simp only [len, cut, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter,
        filter_mem_eq_inter, univ_inter]
    _ ≤ Real.sqrt (L * d ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ _i ∈ S, d ^ 2 := by
          refine sum_le_sum fun i hi => ?_
          rw [← sq_abs (u i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hu i hi) 2
        _ = (S.card : ℝ) * d ^ 2 := by simp
        _ ≤ L * d ^ 2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hL, Real.sqrt_sq hd]

private theorem rectangle {S T : Finset (Fin N)} {u v : Fin N → ℝ} {L d e : ℝ}
    (hs : (S.card : ℝ) ≤ L) (ht : (T.card : ℝ) ≤ L)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : ∀ i ∈ S, |u i| ≤ d) (hv : ∀ j ∈ T, |v j| ≤ e) :
    Cover (fun i j => cut S u i * cut T v j) (L * (d * e)) := by
  apply rankOne
  have hL : 0 ≤ L := le_trans (by positivity : (0 : ℝ) ≤ S.card) hs
  calc
    _ ≤ (Real.sqrt L * d) * (Real.sqrt L * e) :=
      mul_le_mul (len_cut S u hs hd hu) (len_cut T v ht he hv)
        (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt L) ^ 2 * (d * e) := by ring
    _ = _ := by rw [Real.sq_sqrt hL]

private def block (w : Fin N → ℝ) (a c : ℕ) (i j : Fin N) :=
  if i ∈ seg N a c ∧ j ∈ seg N a c then gap w i.val j.val else 0

private theorem block_eq (w : Fin N → ℝ) {a m c : ℕ} (ham : a ≤ m) (hmc : m ≤ c) :
    block w a c = fun i j =>
      (block w a m i j + block w m c i j) +
      (cut (seg N a m) (fun r => gap w r.val m) i * cut (seg N m c) (fun _ => 1) j +
       cut (seg N a m) (fun _ => 1) i * cut (seg N m c) (fun r => gap w m r.val) j) := by
  funext i j
  have cases_mem (r : Fin N) :
      (r ∈ seg N a c ∧ r ∈ seg N a m ∧ r ∉ seg N m c) ∨
      (r ∈ seg N a c ∧ r ∉ seg N a m ∧ r ∈ seg N m c) ∨
      (r ∉ seg N a c ∧ r ∉ seg N a m ∧ r ∉ seg N m c) := by
    simp only [inside]
    omega
  rcases cases_mem i with ⟨hi, il, ir⟩ | ⟨hi, il, ir⟩ | ⟨hi, il, ir⟩
  · rcases cases_mem j with ⟨hj, jl, jr⟩ | ⟨hj, jl, jr⟩ | ⟨hj, jl, jr⟩
    · simp [block, cut, hi, hj, il, ir, jl, jr]
    · have h := gap_split w ((inside a m i).mp il).2.le ((inside m c j).mp jr).1
      simp [block, cut, hi, hj, il, ir, jl, jr, h]
    · simp [block, cut, hi, hj, il, ir, jl, jr]
  · rcases cases_mem j with ⟨hj, jl, jr⟩ | ⟨hj, jl, jr⟩ | ⟨hj, jl, jr⟩
    · have h := gap_empty w (((inside a m j).mp jl).2.le.trans ((inside m c i).mp ir).1)
      simp [block, cut, hi, hj, il, ir, jl, jr, h]
    · simp [block, cut, hi, hj, il, ir, jl, jr]
    · simp [block, cut, hi, hj, il, ir, jl, jr]
  · simp [block, cut, hi, il, ir]

private theorem seg_size (N a c : ℕ) :
    ((seg N a c).card : ℝ) ≤ ((c - a : ℕ) : ℝ) := by
  have h : (seg N a c).card ≤ (Finset.Ico a c).card := by
    apply card_le_card_of_injOn Fin.val
    · intro i hi
      exact Finset.mem_Ico.mpr ((inside a c i).mp hi)
    · intro i _ j _ h
      exact Fin.ext h
  rw [Nat.card_Ico] at h
  exact_mod_cast h

private theorem merge (w : Fin N → ℝ) {a m c : ℕ} {L A B p q : ℝ}
    (ham : a ≤ m) (hmc : m ≤ c)
    (hl : ((m - a : ℕ) : ℝ) ≤ L) (hr : ((c - m : ℕ) : ℝ) ≤ L)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : ∀ i ∈ seg N a m, |gap w i.val m| ≤ p)
    (hj : ∀ j ∈ seg N m c, |gap w m j.val| ≤ q)
    (ha : Cover (block w a m) A) (hb : Cover (block w m c) B) :
    Cover (block w a c) (A + B + (L * p + L * q)) := by
  have hs := (seg_size N a m).trans hl
  have ht := (seg_size N m c).trans hr
  have h1 := rectangle (u := fun i => gap w i.val m) (v := fun _ => 1)
    hs ht hp (by norm_num : (0 : ℝ) ≤ 1) hi (by simp)
  have h2 := rectangle (u := fun _ => 1) (v := fun j => gap w m j.val)
    hs ht (by norm_num : (0 : ℝ) ≤ 1) hq (by simp) hj
  rw [mul_one] at h1
  rw [one_mul] at h2
  rw [block_eq w ham hmc]
  exact combine (combine ha hb) (combine h1 h2)

private theorem variation_nonneg (w : Fin N → ℝ) (a c : ℕ) :
    0 ≤ gap (fun r => |w r|) a c :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem small_scale {x L V d : ℝ} (hx : 1 ≤ x) (hx' : x < 2)
    (hl : 0 ≤ L) (hv : 0 ≤ V) (hd : 0 ≤ d) :
    L * V ≤ L * (2 * d * Real.log x + 2 * V / x) := by
  apply mul_le_mul_of_nonneg_left _ hl
  have h : V ≤ 2 * V / x := by
    rw [le_div_iff₀ (by linarith : 0 < x)]
    exact (mul_le_mul_of_nonneg_left hx'.le hv).trans_eq (mul_comm V 2)
  exact h.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.log_nonneg hx)))

private theorem large_scale {x L A B d : ℝ} (hx : 2 ≤ x) (hl : 0 ≤ L) (hd : 0 ≤ d) :
    L * (2 * d * Real.log (x / 2) + 2 * A / (x / 2)) +
    L * (2 * d * Real.log (x / 2) + 2 * B / (x / 2)) + (L * d + L * d) ≤
    L * 2 * (2 * d * Real.log x + 2 * (A + B) / x) := by
  rw [Real.log_div (by linarith : x ≠ 0) (by norm_num)]
  have ht : 0 ≤ 2 * Real.log 2 - 1 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have he : ∀ z : ℝ, 2 * z / (x / 2) = 4 * z / x := by
    intro z
    rw [div_div_eq_mul_div]
    ring
  rw [he, he]
  rw [← sub_nonneg]
  have hh := mul_nonneg (mul_nonneg hl hd) ht
  calc
    0 ≤ 2 * (L * d * (2 * Real.log 2 - 1)) := mul_nonneg (by norm_num) hh
    _ = _ := by ring

private theorem zero_cover {C : ℝ} (hc : 0 ≤ C) :
    Cover (fun _ _ : Fin N => (0 : ℝ)) C := by
  refine ⟨Unit, inferInstance, fun _ _ => 0, fun _ _ => 0, ?_, ?_⟩
  · simp
  · simpa [len] using hc

private theorem dyadic (w : Fin N → ℝ) (d : ℝ) (hd : 0 < d)
    (hw : ∀ a c : ℕ, a ≤ c → c ≤ N → |gap w a c| ≤ d)
    (b a c : ℕ) (hc : c = a + 2 ^ b) (hcN : c ≤ N) :
    Cover (block w a c) (((2 ^ b : ℕ) : ℝ) * gap (fun r => |w r|) a c) ∧
    ∀ x : ℝ, 1 ≤ x → Cover (block w a c)
      (((2 ^ b : ℕ) : ℝ) * (2 * d * Real.log x + 2 * gap (fun r => |w r|) a c / x)) := by
  induction b generalizing a c with
  | zero =>
    simp only [pow_zero] at hc
    have hz : block w a c = fun _ _ => 0 := by
      funext i j
      unfold block
      split
      · rename_i h
        simp only [inside] at h
        exact gap_empty w (by omega)
      · rfl
    have hv := variation_nonneg w a c
    rw [hz]
    constructor
    · apply zero_cover
      positivity
    · intro x hx
      have hlog := Real.log_nonneg hx
      have hx0 : 0 < x := by linarith
      apply zero_cover
      positivity
  | succ b ih =>
    let m := a + 2 ^ b
    have ham : a ≤ m := Nat.le_add_right _ _
    have hcm : c = m + 2 ^ b := by
      dsimp [m]
      rw [hc, pow_succ]
      omega
    have hmc : m ≤ c := by omega
    have hl : ((m - a : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
      exact_mod_cast (show m - a ≤ 2 ^ b by omega)
    have hr : ((c - m : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
      exact_mod_cast (show c - m ≤ 2 ^ b by omega)
    obtain ⟨ha, fa⟩ := ih a m rfl (hmc.trans hcN)
    obtain ⟨hb, fb⟩ := ih m c hcm hcN
    have hv := gap_split (fun r => |w r|) ham hmc
    have he : ((2 ^ (b + 1) : ℕ) : ℝ) = ((2 ^ b : ℕ) : ℝ) * 2 := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have coarse : Cover (block w a c)
        (((2 ^ (b + 1) : ℕ) : ℝ) * gap (fun r => |w r|) a c) := by
      have h := merge w ham hmc hl hr (variation_nonneg w a m) (variation_nonneg w m c)
        (fun i hi => gap_bound w ((inside a m i).mp hi).1 le_rfl)
        (fun j hj => gap_bound w le_rfl ((inside m c j).mp hj).2.le) ha hb
      apply relax h
      rw [hv, he]
      exact le_of_eq (by ring)
    refine ⟨coarse, fun x hx => ?_⟩
    by_cases hx' : x < 2
    · exact relax coarse (small_scale hx hx' (by positivity) (variation_nonneg w a c) hd.le)
    have hy : 1 ≤ x / 2 := by linarith
    have h := merge w ham hmc hl hr hd.le hd.le
      (fun i hi => hw i.val m ((inside a m i).mp hi).2.le (hmc.trans hcN))
      (fun j hj => hw m j.val ((inside m c j).mp hj).1 (((inside m c j).mp hj).2.le.trans hcN))
      (fa _ hy) (fb _ hy)
    apply relax h
    rw [hv, he]
    exact large_scale (le_of_not_gt hx') (by positivity) hd.le

private theorem rescale {A : Fin N → Fin N → ℝ} {C t : ℝ} (h : Cover A C) (ht : 0 ≤ t) :
    ∃ (R : ℕ) (u v : Fin R → Fin N → ℝ),
      (∀ i j, t * A i j = ∑ r, u r i * v r j) ∧
      (∑ r, len (u r) * len (v r)) ≤ t * C := by
  obtain ⟨ι, inst, u, v, he, hc⟩ := h
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun r i => t * u (e r) i, fun r => v (e r), ?_, ?_⟩
  · intro i j
    rw [he, mul_sum]
    refine Fintype.sum_equiv e.symm _ _ ?_
    intro r
    change t * (u r i * v r j) = t * u (e (e.symm r)) i * v (e (e.symm r)) j
    rw [Equiv.apply_symm_apply, mul_assoc]
  · have hs (z : Fin N → ℝ) : len (fun i => t * z i) = t * len z := by
      unfold len
      simp only [mul_pow, ← mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
    calc
      _ = ∑ r : ι, t * (len (u r) * len (v r)) := by
        refine Fintype.sum_equiv e _ _ ?_
        intro r
        change len (fun i => t * u (e r) i) * len (v (e r)) =
          t * (len (u (e r)) * len (v (e r)))
        rw [hs, mul_assoc]
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc ht

private theorem transfer (w : Fin N → ℝ) (d : ℝ) (hd : 0 < d)
    (hw : ∀ a c : ℕ, a ≤ c → c ≤ N → |gap w a c| ≤ d)
    (b : ℕ) (hN : N = 2 ^ b)
    (V : ℝ) (hV : V = ∑ r, |w r|) (hdV : d ≤ V) :
    ∃ (R : ℕ) (u v : Fin R → Fin N → ℝ),
      (∀ i j : Fin N, (if i.val < j.val then 1 / (N : ℝ) * gap w i.val j.val else 0) =
        ∑ r, u r i * v r j) ∧
      (∑ r, len (u r) * len (v r)) ≤ 2 * d * (1 + Real.log (V / d)) := by
  have hn : (0 : ℝ) < N := by rw [hN]; positivity
  have hv : 0 < V := hd.trans_le hdV
  have hall : seg N 0 N = univ := by
    ext i
    simp [inside, i.isLt]
  have he : gap (fun r => |w r|) 0 N = V := by rw [gap, hall, hV]
  have h := (dyadic w d hd hw b 0 N (by omega) le_rfl).2 (V / d)
    ((le_div_iff₀ hd).mpr (by simpa using hdV))
  rw [he, ← hN] at h
  obtain ⟨R, u, v, hu, hc⟩ := rescale h (by positivity : 0 ≤ 1 / (N : ℝ))
  refine ⟨R, u, v, ?_, hc.trans (le_of_eq ?_)⟩
  · intro i j
    rw [← hu, block, hall, ite_eq_left (And.intro (mem_univ i) (mem_univ j))]
    split
    · rfl
    · rename_i hij
      rw [gap_empty w (le_of_not_gt hij), mul_zero]
  · rw [← mul_assoc, one_div, inv_mul_cancel₀ hn.ne', one_mul, div_div_eq_mul_div,
      mul_right_comm (2 : ℝ) V d, mul_div_cancel_right₀ _ hv.ne']
    ring

private def upper (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val ≤ j.val then 1 else 0

private def diff (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i.val = j.val then 1 else 0) -
    (if j.val = i.val + 1 then 1 else 0)

private theorem pickBack (i : Fin N) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ r : Fin N, if i.val = r.val + 1 then f (r.val + 1) else 0) = f i.val := by
  by_cases h : i.val = 0
  · simp [h, hf]
  let k : Fin N := ⟨i.val - 1, by omega⟩
  have hk : i.val = k.val + 1 := by dsimp [k]; omega
  rw [sum_eq_single_of_mem k (mem_univ k)]
  · rw [ite_eq_left hk, ← hk]
  · intro r _ hr
    exact ite_eq_right fun he => hr (Fin.ext (by omega))

private theorem pickNext (i : Fin N) (f : ℕ → ℝ) (hf : f N = 0) :
    (∑ r : Fin N, if r.val = i.val + 1 then f r.val else 0) = f (i.val + 1) := by
  by_cases h : i.val + 1 < N
  · let k : Fin N := ⟨i.val + 1, h⟩
    rw [sum_eq_single_of_mem k (mem_univ k)]
    · exact ite_eq_left (show k.val = i.val + 1 from rfl)
    · intro r _ hr
      exact ite_eq_right fun he => hr (Fin.ext he)
  · have he : i.val + 1 = N := by omega
    rw [he, hf]
    exact sum_eq_zero fun r _ => ite_eq_right (ne_of_lt r.isLt)

private theorem column (i : Fin N) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ r : Fin N, diff N r i * f (r.val + 1)) = f (i.val + 1) - f i.val := by
  simp only [diff, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
  rw [pickBack i f hf]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [ite_eq_left rfl]
  · intro r _ hr
    exact ite_eq_right (fun h => hr (Fin.ext h))

private theorem row (i : Fin N) (f : ℕ → ℝ) (hf : f N = 0) :
    (∑ r : Fin N, diff N i r * f r.val) = f i.val - f (i.val + 1) := by
  simp only [diff, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
  rw [pickNext i f hf]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [ite_eq_left rfl]
  · intro r _ hr
    exact ite_eq_right (fun h => hr (Fin.ext h.symm))

private theorem inverse_diff (n : ℕ) : upper n * diff n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let f : ℕ → ℝ := fun r => if i.val < r then 1 else 0
  calc
    _ = ∑ r : Fin n, diff n r j * f (r.val + 1) := by
      refine sum_congr rfl fun r _ => ?_
      rw [mul_comm]
      simp [upper, f, Nat.lt_succ_iff]
    _ = f (j.val + 1) - f j.val := column j f (by simp [f])
    _ = _ := by
      rcases lt_trichotomy i.val j.val with h | h | h
      · have hn : i ≠ j := fun he => h.ne (congrArg Fin.val he)
        simp [f, h, Nat.lt_succ_of_lt h, hn]
      · have he : i = j := Fin.ext h
        subst j
        simp [f]
      · have hn : i ≠ j := fun he => h.ne (congrArg Fin.val he.symm)
        have ha : ¬ i.val < j.val + 1 := by omega
        have hb : ¬ i.val < j.val := by omega
        simp only [f, ite_eq_right ha, ite_eq_right hb, ite_eq_right hn, sub_self]

private def angle (k : Fin N) : ℝ :=
  ((2 * k.val + 1 : ℕ) : ℝ) * Real.pi / ((2 * N + 1 : ℕ) : ℝ)

private def wave (k j : Fin N) : ℝ :=
  Real.cos (((j.val : ℝ) + 1 / 2) * angle k)

private def freq (k : Fin N) : ℝ := 2 * Real.sin (angle k / 2)

private theorem angle_range (k : Fin N) : 0 < angle k ∧ angle k < Real.pi := by
  unfold angle
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast (show 2 * k.val + 1 < 2 * N + 1 by omega)

private theorem freq_pos (k : Fin N) : 0 < freq k := by
  obtain ⟨ha, hb⟩ := angle_range k
  unfold freq
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (half_pos ha) (by linarith))

private theorem freq_sq_inj (n : ℕ) : Function.Injective (fun k : Fin n => freq k ^ 2) := by
  have h : StrictMono (fun k : Fin n => freq k ^ 2) := by
    intro i j hij
    have ht : angle i < angle j := by
      unfold angle
      apply div_lt_div_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_right _ Real.pi_pos
      have hv : i.val < j.val := hij
      exact_mod_cast (show 2 * i.val + 1 < 2 * j.val + 1 by omega)
    have hf : freq i < freq j := by
      obtain ⟨hi, _⟩ := angle_range i
      obtain ⟨_, hj⟩ := angle_range j
      unfold freq
      apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 2)
      apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
    change freq i ^ 2 < freq j ^ 2
    nlinarith only [mul_pos (sub_pos.mpr hf) (add_pos (freq_pos j) (freq_pos i))]
  exact h.injective

private theorem wave_ne (k : Fin N) : wave k ≠ 0 := by
  let j : Fin N := ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩
  have he : wave k j = Real.cos (angle k / 2) := by
    change Real.cos ((((0 : ℕ) : ℝ) + 1 / 2) * angle k) = _
    apply congrArg Real.cos
    rw [Nat.cast_zero]
    ring
  obtain ⟨ha, hb⟩ := angle_range k
  have hp : 0 < wave k j := by
    rw [he]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith
  intro hz
  exact hp.ne' (congrFun hz j)

private theorem wave_end (k : Fin N) :
    Real.cos (((N : ℝ) + 1 / 2) * angle k) = 0 := by
  have he : ((N : ℝ) + 1 / 2) * angle k = (k.val : ℝ) * Real.pi + Real.pi / 2 := by
    unfold angle
    rw [← mul_div_assoc, div_eq_iff (by positivity : ((2 * N + 1 : ℕ) : ℝ) ≠ 0)]
    push_cast
    ring
  rw [he, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

private theorem forward_wave (k : Fin N) :
    diff N *ᵥ wave k = fun r => freq k * Real.sin (((r.val + 1 : ℕ) : ℝ) * angle k) := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  let f : ℕ → ℝ := fun t => Real.cos (((t : ℝ) + 1 / 2) * angle k)
  change (∑ r : Fin N, diff N i r * f r.val) = _
  rw [row i f (wave_end k)]
  dsimp only [f, freq]
  push_cast
  rw [Real.cos_sub_cos]
  have he : (((i.val : ℝ) + 1 / 2) * angle k + ((i.val : ℝ) + 1 + 1 / 2) * angle k) / 2 =
      ((i.val : ℝ) + 1) * angle k := by ring
  have hg : (((i.val : ℝ) + 1 / 2) * angle k - ((i.val : ℝ) + 1 + 1 / 2) * angle k) / 2 =
      -(angle k / 2) := by ring
  rw [he, hg, Real.sin_neg]
  ring

private theorem eigen_wave (k : Fin N) :
    (diff N)ᵀ *ᵥ (diff N *ᵥ wave k) = (freq k ^ 2) • wave k := by
  rw [forward_wave]
  funext i
  rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul]
  let f : ℕ → ℝ := fun t => freq k * Real.sin ((t : ℝ) * angle k)
  change (∑ r : Fin N, diff N r i * f (r.val + 1)) = _
  rw [column i f (by simp [f])]
  dsimp only [f, wave]
  rw [← mul_sub, Real.sin_sub_sin]
  push_cast
  have he : (((i.val : ℝ) + 1) * angle k - i.val * angle k) / 2 = angle k / 2 := by ring
  have hg : (((i.val : ℝ) + 1) * angle k + i.val * angle k) / 2 =
      ((i.val : ℝ) + 1 / 2) * angle k := by ring
  rw [he, hg]
  unfold freq
  ring

private theorem oddHarmonicBound (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ) / Real.pi * (∑ k : Fin n, 1 / ((2 * k.val + 1 : ℕ) : ℝ)) ≤
      ∑ k : Fin n, 1 / freq k := by
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  calc
    _ = 1 / angle k := by
      unfold angle
      rw [div_mul_div_comm, mul_one, one_div, inv_div, mul_comm Real.pi]
    _ ≤ 1 / freq k := by
      apply one_div_le_one_div_of_le (freq_pos k)
      unfold freq
      have h := Real.sin_le (half_pos (angle_range k).1).le
      linarith

private theorem dot_nonneg (v : Fin N → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem bessel (e : Fin N → Fin N → ℝ)
    (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) (v : Fin N → ℝ) :
    (∑ k, (e k ⬝ᵥ v) ^ 2) ≤ ∑ i, v i ^ 2 := by
  let p := ∑ k, (e k ⬝ᵥ v) • e k
  have hp (k : Fin N) : e k ⬝ᵥ p = e k ⬝ᵥ v := by
    unfold p
    rw [dotProduct_sum]
    simp only [dotProduct_smul, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq]
  have hpv : p ⬝ᵥ v = ∑ k, (e k ⬝ᵥ v) ^ 2 := by
    unfold p
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul, sq]
  have hpp : p ⬝ᵥ p = ∑ k, (e k ⬝ᵥ v) ^ 2 := by
    change (∑ k, (e k ⬝ᵥ v) • e k) ⬝ᵥ p = _
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul, hp, sq]
  have h := dot_nonneg (v - p)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v p, hpv, hpp] at h
  have hv : v ⬝ᵥ v = ∑ i, v i ^ 2 := by simp only [dotProduct, sq]
  rw [hv] at h
  linarith

private theorem frames (n : ℕ) :
    ∃ e f : Fin n → Fin n → ℝ,
      (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
      (∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0) ∧
      (∀ i, upper n *ᵥ f i = (1 / freq i) • e i) := by
  let z (i : Fin n) := Real.sqrt (wave i ⬝ᵥ wave i)
  let e (i : Fin n) := (z i)⁻¹ • wave i
  let f (i : Fin n) := (1 / freq i) • (diff n *ᵥ e i)
  have unit (i : Fin n) : e i ⬝ᵥ e i = 1 := by
    have h : 0 < wave i ⬝ᵥ wave i := by
      refine (dot_nonneg (wave i)).lt_of_ne ?_
      intro hzero
      exact wave_ne i (dotProduct_self_eq_zero.mp hzero.symm)
    have hz : 0 < z i := Real.sqrt_pos.2 h
    have hs : z i ^ 2 = wave i ⬝ᵥ wave i := Real.sq_sqrt h.le
    unfold e
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← hs]
    field_simp
  have eig (i : Fin n) : (diff n)ᵀ *ᵥ (diff n *ᵥ e i) = (freq i ^ 2) • e i := by
    unfold e
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, eigen_wave]
    exact smul_comm ((z i)⁻¹) (freq i ^ 2) (wave i)
  have gram (i j : Fin n) :
      (diff n *ᵥ e i) ⬝ᵥ (diff n *ᵥ e j) = freq j ^ 2 * (e i ⬝ᵥ e j) := by
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec (diff n) (e i) (diff n *ᵥ e j),
      eig, dotProduct_smul, smul_eq_mul]
  have he (i j : Fin n) : e i ⬝ᵥ e j = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, unit]
    rw [ite_eq_right hij]
    have hg := gram j i
    rw [dotProduct_comm (diff n *ᵥ e j), gram i j, dotProduct_comm (e j)] at hg
    have hz : (freq j ^ 2 - freq i ^ 2) * (e i ⬝ᵥ e j) = 0 := by
      rw [sub_mul, hg, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ((freq_sq_inj n).ne (Ne.symm hij)))
  refine ⟨e, f, he, ?_, ?_⟩
  · intro i j
    unfold f
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, gram, he]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hp := freq_pos i
      field_simp
    · simp [h]
  · intro i
    unfold f
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, inverse_diff, Matrix.one_mulVec]

private theorem pairing {R : ℕ} (a b : Fin R → Fin N → ℝ)
    (hu : ∀ i j, upper N i j = ∑ t, a t i * b t j) (x y : Fin N → ℝ) :
    x ⬝ᵥ (upper N *ᵥ y) = ∑ t, (x ⬝ᵥ a t) * (y ⬝ᵥ b t) := by
  have hy : upper N *ᵥ y = ∑ t, (y ⬝ᵥ b t) • a t := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum, Finset.sum_apply]
    simp only [hu, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, dotProduct]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    exact sum_congr rfl fun j _ => by ring
  rw [hy, dotProduct_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]

private theorem trace_lower {R : ℕ} (a b : Fin R → Fin N → ℝ)
    (hu : ∀ i j, upper N i j = ∑ t, a t i * b t j) :
    (∑ k : Fin N, 1 / freq k) ≤ ∑ t, len (a t) * len (b t) := by
  obtain ⟨e, f, he, hf, huf⟩ := frames N
  have h (k : Fin N) : 1 / freq k = ∑ t, (e k ⬝ᵥ a t) * (f k ⬝ᵥ b t) := by
    rw [← pairing a b hu (e k) (f k), huf, dotProduct_smul, he, ite_eq_left rfl, smul_eq_mul, mul_one]
  simp_rw [h]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun k => e k ⬝ᵥ a t)
    (fun k => f k ⬝ᵥ b t)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (bessel e he (a t)))
    (Real.sqrt_le_sqrt (bessel f hf (b t))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end

end RoughTraceProof

open RoughTraceProof

theorem Conjectures.Goldbach.RoughCentralDiscrepancyTraceAndToeplitzSharpness : (by
  classical
  exact
    (∀ (M : ℕ) (w : Fin M → ℝ) (d : ℝ),
      1 ≤ M → 0 ≤ d →
      (∀ a c : ℕ, a ≤ c → c ≤ M →
        |∑ r ∈ Finset.univ.filter (fun r : Fin M => a ≤ r.val ∧ r.val < c), w r| ≤ d) →
      let K : Fin M → Fin M → ℝ := fun i j =>
        if i.val < j.val then
          (1 / (M : ℝ)) * ∑ r ∈ Finset.univ.filter (fun r : Fin M => i.val ≤ r.val ∧ r.val < j.val), w r
        else 0
      (∑ i : Fin M, ∑ j : Fin M, (K i j) ^ 2) ≤ (1 / 2 : ℝ) * d ^ 2) ∧
    (∀ (b : ℕ) (w : Fin (2 ^ b) → ℝ) (d : ℝ),
      1 ≤ b → 0 < d →
      let M : ℕ := 2 ^ b
      let V : ℝ := ∑ r : Fin M, |w r|
      d ≤ V →
      (∀ a c : ℕ, a ≤ c → c ≤ M →
        |∑ r ∈ Finset.univ.filter (fun r : Fin M => a ≤ r.val ∧ r.val < c), w r| ≤ d) →
      let K : Fin M → Fin M → ℝ := fun i j =>
        if i.val < j.val then
          (1 / (M : ℝ)) * ∑ r ∈ Finset.univ.filter (fun r : Fin M => i.val ≤ r.val ∧ r.val < j.val), w r
        else 0
      ∃ (R : ℕ) (u v : Fin R → Fin M → ℝ),
        (∀ i j : Fin M, K i j = ∑ t : Fin R, u t i * v t j) ∧
        (∑ t : Fin R,
          Real.sqrt (∑ i : Fin M, (u t i) ^ 2) * Real.sqrt (∑ j : Fin M, (v t j) ^ 2)) ≤
          2 * d * (1 + Real.log (V / d))) ∧
    (∀ (n : ℕ), 1 ≤ n →
      let U : Fin n → Fin n → ℝ := fun i j => if i.val ≤ j.val then 1 else 0
      let D : Fin n → Fin n → ℝ := fun i j =>
        (if i.val = j.val then (1 : ℝ) else 0) - (if j.val = i.val + 1 then (1 : ℝ) else 0)
      let θ : Fin n → ℝ := fun k => ((2 * k.val + 1 : ℕ) : ℝ) * Real.pi / ((2 * n + 1 : ℕ) : ℝ)
      let ev : Fin n → Fin n → ℝ := fun k j => Real.cos (((j.val : ℝ) + 1 / 2) * θ k)
      (∀ i j : Fin n, (∑ r : Fin n, U i r * D r j) = if i = j then 1 else 0) ∧
      (∀ k i : Fin n,
        (∑ j : Fin n, (∑ r : Fin n, D r i * D r j) * ev k j) =
          4 * (Real.sin (θ k / 2)) ^ 2 * ev k i) ∧
      (∀ (R : ℕ) (a b : Fin R → Fin n → ℝ),
        (∀ i j : Fin n, U i j = ∑ t : Fin R, a t i * b t j) →
        ((2 * n + 1 : ℕ) : ℝ) / Real.pi * (∑ k : Fin n, 1 / ((2 * k.val + 1 : ℕ) : ℝ)) ≤
          ∑ k : Fin n, 1 / (2 * Real.sin (θ k / 2)) ∧
        ∑ k : Fin n, 1 / (2 * Real.sin (θ k / 2)) ≤
          ∑ t : Fin R,
            Real.sqrt (∑ i : Fin n, (a t i) ^ 2) * Real.sqrt (∑ j : Fin n, (b t j) ^ 2)))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro M w d hM _hd hw K
    apply frob K d hM
    · intro i j h
      exact ite_eq_right (not_lt.mpr h)
    · intro i j h
      dsimp only [K]
      rw [ite_eq_left h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (M : ℝ))]
      exact mul_le_mul_of_nonneg_left (hw i.val j.val h.le j.isLt.le) (by positivity)
  · intro b w d _hb hd M V hdV hw K
    exact transfer w d hd hw b rfl V rfl hdV
  · intro n _hn U D θ ev
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) (inverse_diff n)
      change (upper n * diff n) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j at h
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact h
    · intro k i
      have h := eigen_wave k
      rw [Matrix.mulVec_mulVec] at h
      have hi := congrFun h i
      rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, freq, mul_pow,
        show (2 : ℝ) ^ 2 = 4 by norm_num] at hi
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hi
      exact hi
    · intro R a b hu
      exact ⟨oddHarmonicBound n, trace_lower a b hu⟩
