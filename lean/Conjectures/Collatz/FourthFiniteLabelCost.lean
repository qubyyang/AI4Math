import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators

private def labelIndicator (i : Fin 2) (x : ZMod 9) : ℕ :=
  if x = 0 ∨ x = (if i = 0 then 1 else 3) then 1 else 0

private def labelCount (t : ZMod 9) : ℕ :=
  if t = 0 then 4 else if t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3 then 1 else 0

private theorem labelIndicator_sum :
    ∀ i : Fin 2, (∑ x : ZMod 9, labelIndicator i x) = 2 := by
  decide

private theorem labelCount_eq :
    ∀ t : ZMod 9,
      (∑ i : Fin 2, ∑ x : ZMod 9, labelIndicator i (x + t) * labelIndicator i x) =
        labelCount t := by
  decide

private def missingLabel (t : ZMod 9) : Prop :=
  t ≠ 0 ∧ ¬ (t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3)

private instance (t : ZMod 9) : Decidable (missingLabel t) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem missingLabel_cross :
    ∀ x y : ZMod 9, missingLabel (x - y) ∨ missingLabel ((x + 1) - y) ∨
      missingLabel (x - (y + 3)) ∨ missingLabel ((x + 1) - (y + 3)) := by
  decide

theorem Conjectures.Collatz.FourthFiniteLabelCost : (by
  classical
  exact (let IsMix : (ZMod 9 → ℝ) → Prop := fun P => ∃ (w : Fin 2 → ℝ) (f : Fin 2 → ZMod 9 → ℝ),
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i x, 0 ≤ f i x) ∧ (∀ i, ∑ x, f i x = 1) ∧
  (∀ t, P t = ∑ i, w i * ∑ x, f i (x+t) * f i x)
let P : ZMod 9 → ℝ := fun t => if t = 0 then 1 / 2 else
  if t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3 then 1 / 8 else 0
IsMix P ∧ (∀ (n : ℕ) [NeZero n] (p : ZMod n × ZMod 9 → ℝ),
    (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
    let F : ZMod 9 → ℝ := fun t =>
      ∑ a : ZMod n × ZMod 9, ∑ b : ZMod n × ZMod 9, ∑ c : ZMod n × ZMod 9, ∑ d : ZMod n × ZMod 9,
        if a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t then p a * p b * p c * p d else 0; let Z := ∑ t, F t; 0 < Z ∧ 1 / ((144 : ℝ)^4 * (n : ℝ)^5) ≤ (∑ t, |F t / Z - P t|) / 2))) := by
  classical
  dsimp only
  let P : ZMod 9 → ℝ := fun t => if t = 0 then 1 / 2 else
    if t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3 then 1 / 8 else 0
  constructor
  · let w : Fin 2 → ℝ := fun _ => 1 / 2
    let f : Fin 2 → ZMod 9 → ℝ := fun i x => (labelIndicator i x : ℝ) / 2
    refine ⟨w, f, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      norm_num [w]
    · norm_num [Fin.sum_univ_two, w]
    · intro i x
      dsimp [f]
      positivity
    · intro i
      calc
        (∑ x, f i x) = ((∑ x, labelIndicator i x : ℕ) : ℝ) * (1 / 2) := by
          rw [Nat.cast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          simp [f, div_eq_mul_inv]
        _ = 1 := by norm_num [labelIndicator_sum]
    · intro t
      change P t = _
      calc
        P t = (labelCount t : ℝ) * (1 / 8) := by
          unfold P labelCount
          split_ifs <;> norm_num
        _ = ∑ i : Fin 2, ((∑ x : ZMod 9,
            labelIndicator i (x + t) * labelIndicator i x : ℕ) : ℝ) * (1 / 8) := by
          rw [← labelCount_eq t, Nat.cast_sum, Finset.sum_mul]
        _ = ∑ i, w i * ∑ x, f i (x + t) * f i x := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          dsimp [f, w]
          ring
  · intro n hn p hp hmass
    let A := ZMod n × ZMod 9
    let R (t : ZMod 9) (a b c d : A) : Prop :=
      a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t
    let F (t : ZMod 9) : ℝ :=
      ∑ a : A, ∑ b : A, ∑ c : A, ∑ d : A,
        if R t a b c d then p a * p b * p c * p d else 0
    let Z := ∑ t, F t
    let delta : ℝ := 1 / ((144 : ℝ)^4 * (n : ℝ)^5)
    let V := (∑ t, |F t / Z - P t|) / 2
    change 0 < Z ∧ delta ≤ V
    have hmassA : (∑ x : A, p x) = 1 := hmass
    have hscale (q : ℝ) : (∑ x : A, q * p x) = q := by
      rw [← Finset.mul_sum, hmassA, mul_one]
    let Q (s : ZMod n) : ℝ :=
      ∑ a : A, ∑ b : A, if a.1 + b.1 = s then p a * p b else 0
    have hQ : (∑ s, Q s) = 1 := by
      unfold Q
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod n)))
        (t := (Finset.univ : Finset A))]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simpa only [hscale] using hmassA
    have hZQ : Z = ∑ s, Q s ^ 2 := by
      unfold Z F Q
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod 9)))
        (t := (Finset.univ : Finset A))]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod n)))
        (t := (Finset.univ : Finset A))]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single_of_mem (a.2 - c.2) (Finset.mem_univ _)
        (fun t _ ht => ite_eq_right (fun h => ht h.2.symm))]
      rw [Finset.sum_eq_single_of_mem (a.1 + b.1) (Finset.mem_univ _)
        (fun s _ hs => by simp [hs.symm])]
      by_cases h : a.1 + b.1 = c.1 + d.1
      · simp [R, h, mul_assoc]
      · simp [R, h, Ne.symm h]
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n)))
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
    have hZlower : 1 / (n : ℝ) ≤ Z := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Q (fun _ => (1 : ℝ))
      simp only [mul_one, hQ, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, ← hZQ] at h
      rw [div_le_iff₀ hnpos]
      simpa using h
    have hZ : 0 < Z := lt_of_lt_of_le (by positivity) hZlower
    refine ⟨hZ, ?_⟩
    by_contra! hsmall
    have hdelta : delta ≤ 1 / 32 := by
      have hpow : (1 : ℝ) ≤ (n : ℝ)^5 := one_le_pow₀ hn1
      calc
        delta ≤ 1 / (144 : ℝ)^4 :=
          one_div_le_one_div_of_le (by norm_num)
            (by simpa using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (144 : ℝ)^4))
        _ ≤ 1 / 32 := by norm_num
    have hclose (t : ZMod 9) : |F t / Z - P t| < 1 / 16 := by
      have hsingle := Finset.single_le_sum
        (f := fun s : ZMod 9 => |F s / Z - P s|)
        (fun s _ => abs_nonneg _) (Finset.mem_univ t)
      dsimp only [V] at hsmall
      linarith
    let k := Z / 32
    have hk : 0 ≤ k := div_nonneg hZ.le (by norm_num)
    have hthree (a b c : A) : 0 ≤ p a * p b * p c :=
      mul_nonneg (mul_nonneg (hp a) (hp b)) (hp c)
    have hfour (a b c d : A) : 0 ≤ p a * p b * p c * p d :=
      mul_nonneg (hthree a b c) (hp d)
    have hsumA (t : ZMod 9) (b c d : A) (K : ℝ) (hK : 0 ≤ K) :
        (∑ a : A, if R t a b c d then K else 0) ≤ K := by
      let a₀ : A := (c.1 + d.1 - b.1, t + c.2)
      rw [Finset.sum_eq_single_of_mem a₀ (Finset.mem_univ _)]
      · split_ifs
        · exact le_rfl
        · exact hK
      · intro a _ ha
        apply ite_eq_right
        intro h
        apply ha
        exact Prod.ext (eq_sub_iff_add_eq.mpr h.1) (sub_eq_iff_eq_add.mp h.2)
    have hsumC (t : ZMod 9) (a b d : A) (K : ℝ) (hK : 0 ≤ K) :
        (∑ c : A, if R t a b c d then K else 0) ≤ K := by
      let c₀ : A := (a.1 + b.1 - d.1, a.2 - t)
      rw [Finset.sum_eq_single_of_mem c₀ (Finset.mem_univ _)]
      · split_ifs
        · exact le_rfl
        · exact hK
      · intro c _ hc
        apply ite_eq_right
        intro h
        apply hc
        refine Prod.ext (eq_sub_iff_add_eq.mpr h.1.symm) (eq_sub_iff_add_eq.mpr ?_)
        simpa [add_comm] using (sub_eq_iff_eq_add.mp h.2).symm
    have hpair (t : ZMod 9) (ht : P t = 1 / 8) :
        ∃ a c : A, a.2 - c.2 = t ∧ k ≤ p a ∧ k ≤ p c := by
      have hlarge : Z / 16 < F t := by
        have hlow := (abs_lt.mp (hclose t)).1
        rw [ht] at hlow
        have hratio : (1 : ℝ) / 16 < F t / Z := by linarith
        have h := (lt_div_iff₀ hZ).mp hratio
        linarith
      by_contra hnone
      let U (a b c d : A) : ℝ := if R t a b c d then k * p b * p c * p d else 0
      let W (a b c d : A) : ℝ := if R t a b c d then k * p a * p b * p d else 0
      have hU : (∑ a, ∑ b, ∑ c, ∑ d, U a b c d) ≤ k := by
        calc
          (∑ a, ∑ b, ∑ c, ∑ d, U a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, U a b c d := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
          _ ≤ ∑ b : A, ∑ c : A, ∑ d : A, k * p b * p c * p d := by
            refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
              Finset.sum_le_sum fun d _ => ?_
            exact hsumA t b c d _ (mul_nonneg (mul_nonneg (mul_nonneg hk (hp b)) (hp c)) (hp d))
          _ = k := by simp only [hscale]
      have hW : (∑ a, ∑ b, ∑ c, ∑ d, W a b c d) ≤ k := by
        calc
          (∑ a, ∑ b, ∑ c, ∑ d, W a b c d) = ∑ a, ∑ b, ∑ d, ∑ c, W a b c d := by
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_comm
          _ ≤ ∑ a : A, ∑ b : A, ∑ d : A, k * p a * p b * p d := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              Finset.sum_le_sum fun d _ => ?_
            exact hsumC t a b d _ (mul_nonneg (mul_nonneg (mul_nonneg hk (hp a)) (hp b)) (hp d))
          _ = k := by simp only [hscale]
      have hbound : F t ≤ ∑ a, ∑ b, ∑ c, ∑ d, (U a b c d + W a b c d) := by
        unfold F
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
        by_cases h : R t a b c d
        · simp only [U, W, ite_eq_left h]
          by_cases ha : k ≤ p a
          · have hc : p c ≤ k := le_of_not_ge (fun hpc => hnone ⟨a, c, h.2, ha, hpc⟩)
            calc
              p a * p b * p c * p d = p c * (p a * p b * p d) := by ring
              _ ≤ k * (p a * p b * p d) := mul_le_mul_of_nonneg_right hc (hthree a b d)
              _ = k * p a * p b * p d := by ring
              _ ≤ _ := le_add_of_nonneg_left
                (mul_nonneg (mul_nonneg (mul_nonneg hk (hp b)) (hp c)) (hp d))
          · calc
              p a * p b * p c * p d = p a * (p b * p c * p d) := by ring
              _ ≤ k * (p b * p c * p d) :=
                mul_le_mul_of_nonneg_right (le_of_not_ge ha) (hthree b c d)
              _ = k * p b * p c * p d := by ring
              _ ≤ _ := le_add_of_nonneg_right
                (mul_nonneg (mul_nonneg (mul_nonneg hk (hp a)) (hp b)) (hp d))
        · simp [U, W, h]
      simp only [Finset.sum_add_distrib] at hbound
      have htotal : F t ≤ k + k := hbound.trans (add_le_add hU hW)
      have hkk : k + k = Z / 16 := by
        dsimp only [k]
        ring
      rw [hkk] at htotal
      exact (not_lt_of_ge htotal) hlarge
    have hPval (t : ZMod 9) (h0 : t ≠ 0)
        (ht : t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3) : P t = 1 / 8 := by
      simp [P, h0, ht]
    obtain ⟨a, c, hac, ha, hc⟩ := hpair 1 (hPval 1 (by decide) (Or.inl rfl))
    obtain ⟨b, d, hbd, hb, hd⟩ :=
      hpair 3 (hPval 3 (by decide) (Or.inr (Or.inr (Or.inl rfl))))
    have hac' : a.2 = c.2 + 1 := by
      simpa [add_comm] using sub_eq_iff_eq_add.mp hac
    have hbd' : b.2 = d.2 + 3 := by
      simpa [add_comm] using sub_eq_iff_eq_add.mp hbd
    have hmiss : ∃ u v : A, k ≤ p u ∧ k ≤ p v ∧ missingLabel (u.2 - v.2) := by
      rcases missingLabel_cross c.2 d.2 with h | h | h | h
      · exact ⟨c, d, hc, hd, h⟩
      · exact ⟨a, d, ha, hd, by simpa only [hac'] using h⟩
      · exact ⟨c, b, hc, hb, by simpa only [hbd'] using h⟩
      · exact ⟨a, b, ha, hb, by simpa only [hac', hbd'] using h⟩
    obtain ⟨u, v, hu, hv, hm⟩ := hmiss
    let t := u.2 - v.2
    have hPt : P t = 0 := by
      change missingLabel t at hm
      have h0 : t ≠ 0 := hm.1
      have hs : ¬ (t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3) := hm.2
      simp [P, h0, hs]
    have hterm : p u * p v * p v * p u ≤ F t := by
      let T (a b c d : A) : ℝ := if R t a b c d then p a * p b * p c * p d else 0
      have hT (a b c d : A) : 0 ≤ T a b c d := by
        by_cases h : R t a b c d
        · simpa [T, h] using hfour a b c d
        · simp [T, h]
      have hR : R t u v v u := ⟨add_comm _ _, rfl⟩
      calc
        p u * p v * p v * p u = T u v v u := by simp [T, hR]
        _ ≤ ∑ d, T u v v d :=
          Finset.single_le_sum (fun d _ => hT u v v d) (Finset.mem_univ u)
        _ ≤ ∑ c, ∑ d, T u v c d :=
          Finset.single_le_sum (fun c _ => Finset.sum_nonneg fun d _ => hT u v c d)
            (Finset.mem_univ v)
        _ ≤ ∑ b, ∑ c, ∑ d, T u b c d :=
          Finset.single_le_sum
            (fun b _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => hT u b c d)
            (Finset.mem_univ v)
        _ ≤ F t :=
          Finset.single_le_sum
            (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
              Finset.sum_nonneg fun d _ => hT a b c d) (Finset.mem_univ u)
    have hkF : k^4 ≤ F t := by
      apply le_trans _ hterm
      calc
        k^4 = k * k * k * k := by ring
        _ ≤ p u * p v * p v * p u :=
          mul_le_mul
            (mul_le_mul (mul_le_mul hu hv hk (hp u)) hv hk (mul_nonneg (hp u) (hp v)))
            hu hk (hthree u v v)
    have hcoord : F t / Z ≤ ∑ s, |F s / Z - P s| := by
      calc
        F t / Z ≤ |F t / Z - P t| := by simpa [hPt] using le_abs_self (F t / Z)
        _ ≤ _ :=
          Finset.single_le_sum (f := fun s : ZMod 9 => |F s / Z - P s|)
            (fun s _ => abs_nonneg (F s / Z - P s)) (Finset.mem_univ t)
    apply hsmall.not_ge
    calc
      delta ≤ 1 / ((144 : ℝ)^4 * (n : ℝ)^3) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by decide)) (by positivity)
      _ = (1 / (n : ℝ))^3 / (144 : ℝ)^4 := by
        simp only [div_pow, one_pow, div_div, mul_comm]
      _ ≤ Z^3 / (144 : ℝ)^4 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hZlower 3) (by positivity)
      _ ≤ Z^3 / (2 * (32 : ℝ)^4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      _ = k^4 / Z / 2 := by
        dsimp only [k]
        field_simp [hZ.ne'] <;> ring
      _ ≤ F t / Z / 2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hkF hZ.le) (by norm_num)
      _ ≤ V := div_le_div_of_nonneg_right hcoord (by norm_num)
