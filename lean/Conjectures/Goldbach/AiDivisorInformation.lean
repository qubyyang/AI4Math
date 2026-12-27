import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

theorem Conjectures.Goldbach.AiDivisorInformation : (by
  classical
  exact ∀ N D : ℕ, 4 ≤ N → Even N → 1 ≤ D →
    let S := Finset.Icc 2 (N - 2)
    let H := fun (w : ℕ → ℝ) (d : ℕ) => ∑ y ∈ S, if d ∣ y then w y else 0
    let R := fun w : ℕ → ℝ => ∑ y ∈ S, if Nat.Prime y then w y else 0
    let f := fun (t : ℝ) (y : ℕ) => if y = 1 then t else if Nat.Prime y then (1 : ℝ) else 0
    ((∀ u v : ℕ → ℝ, (∀ y ∈ S, 0 ≤ u y ∧ 0 ≤ v y) →
      (∀ d ∈ Finset.Icc 1 D, H u d = H v d) → R u = R v) ↔
      ∃ t : ℝ, ∀ d ∈ Finset.Ioc D (N - 2),
        (∑ e ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius e.1 : ℝ) * f t e.2) = 0)) := by
  classical
  intro N D hN hEven hD S H R f
  let T := Finset.Icc 1 D
  let M := N - 2
  let p : ℕ → ℝ := fun y => if Nat.Prime y then 1 else 0
  let q : ℕ → ℕ → ℝ := fun d y => if d ∣ y then 1 else 0
  have invert (a g : ℕ → ℝ) :
      (∀ n > 0, n ≤ M → (∑ d ∈ n.divisors, a d) = g n) ↔
        ∀ n > 0, n ≤ M →
          (∑ e ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.moebius e.1 : ℝ) * g e.2) = a n := by
    have hclosed (m n : ℕ) (hmn : m ∣ n) (hn : n ∈ Set.Ioc 0 M) :
        m ∈ Set.Ioc 0 M :=
      ⟨Nat.pos_of_dvd_of_pos hmn hn.1, (Nat.le_of_dvd hn.1 hmn).trans hn.2⟩
    have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
      (f := a) (g := g) (Set.Ioc 0 M) hclosed
    exact ⟨fun hsum n hn hnM => h.mp (fun k hk hkM => hsum k hk hkM.2) n hn ⟨hn, hnM⟩,
      fun hinv n hn hnM => h.mpr (fun k hk hkM => hinv k hk hkM.2) n hn ⟨hn, hnM⟩⟩
  have divsum (a : ℕ → ℝ) (ha : ∀ d ∉ T, a d = 0) (y : ℕ) (hy : 0 < y) :
      (∑ d ∈ T, a d * q d y) = ∑ d ∈ y.divisors, a d := by
    calc
      (∑ d ∈ T, a d * q d y) = ∑ d ∈ T.filter (fun d => d ∣ y), a d := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d hd
        by_cases h : d ∣ y <;> simp [q, h]
      _ = ∑ d ∈ y.divisors, a d := by
        apply Finset.sum_subset
        · intro d hd
          exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hy.ne'⟩
        · intro d hd hnot
          apply ha
          intro hdT
          exact hnot (Finset.mem_filter.mpr ⟨hdT, (Nat.mem_divisors.mp hd).1⟩)
  constructor
  · intro h
    let form (k : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w => ∑ y ∈ S, k y * w y
        map_add' := by
          intro u v
          change (∑ y ∈ S, k y * (u y + v y)) = _
          simp only [mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro r w
          change (∑ y ∈ S, k y * (r * w y)) = r * ∑ y ∈ S, k y * w y
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          ring }
    let L : T → (ℕ → ℝ) →ₗ[ℝ] ℝ := fun d => form (q d)
    let K := form p
    have hL (w : ℕ → ℝ) (d : T) : L d w = H w d := by
      change (∑ y ∈ S, q d y * w y) = ∑ y ∈ S, if (d : ℕ) ∣ y then w y else 0
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hd : (d : ℕ) ∣ y <;> simp [q, hd]
    have hK (w : ℕ → ℝ) : K w = R w := by
      change (∑ y ∈ S, p y * w y) = ∑ y ∈ S, if Nat.Prime y then w y else 0
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hp : Nat.Prime y <;> simp [p, hp]
    have hker : (⨅ d, LinearMap.ker (L d)) ≤ LinearMap.ker K := by
      intro w hw
      have hz (d : T) : L d w = 0 :=
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw d)
      let u : ℕ → ℝ := fun y => max (w y) 0
      let v : ℕ → ℝ := fun y => max (-w y) 0
      have huv : u - v = w := by
        funext y
        change max (w y) 0 - max (-w y) 0 = w y
        by_cases hy : 0 ≤ w y
        · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
        · have hy' := le_of_lt (lt_of_not_ge hy)
          rw [max_eq_right hy', max_eq_left (neg_nonneg.mpr hy'), zero_sub, neg_neg]
      have heq : R u = R v := h u v
        (fun y _ => ⟨le_max_right _ _, le_max_right _ _⟩) (by
          intro d hd
          let i : T := ⟨d, hd⟩
          have hi := hz i
          rw [← huv, map_sub, hL, hL] at hi
          exact sub_eq_zero.mp hi)
      apply LinearMap.mem_ker.mpr
      rw [← huv, map_sub, hK, hK, heq, sub_self]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (mem_span_of_iInf_ker_le_ker hker)
    let a : ℕ → ℝ := fun d => if hd : d ∈ T then c ⟨d, hd⟩ else 0
    have ha (d : ℕ) (hd : d ∉ T) : a d = 0 := by simp [a, hd]
    have asub (d : T) : a d = c d := by simp [a, d.property]
    have hpoint (y : ℕ) (hy : y ∈ S) : (∑ d ∈ T, a d * q d y) = p y := by
      let w : ℕ → ℝ := fun x => if x = y then 1 else 0
      have eval (k : ℕ → ℝ) : form k w = k y := by
        change (∑ x ∈ S, k x * w x) = k y
        rw [Finset.sum_eq_single_of_mem y hy (by
          intro x hx hxy
          simp [w, hxy])]
        simp [w]
      have he := congrArg (fun l : (ℕ → ℝ) →ₗ[ℝ] ℝ => l w) hc
      change (∑ d : T, c d • L d) w = K w at he
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, L, K, eval] at he
      calc
        (∑ d ∈ T, a d * q d y) = ∑ d : T, a d * q d y :=
          (Finset.sum_coe_sort T (fun d => a d * q d y)).symm
        _ = p y := by simpa only [asub] using he
    refine ⟨a 1, ?_⟩
    have hrecon : ∀ n > 0, n ≤ M → (∑ d ∈ n.divisors, a d) = f (a 1) n := by
      intro n hn hnM
      by_cases hn1 : n = 1
      · subst n
        simp [Nat.divisors_one, f]
      · have hnS : n ∈ S := Finset.mem_Icc.mpr ⟨by omega, hnM⟩
        rw [← divsum a ha n hn, hpoint n hnS]
        simp [f, p, hn1]
    intro d hd
    obtain ⟨hdD, hdM⟩ := Finset.mem_Ioc.mp hd
    have hdpos : 0 < d := by omega
    have hdT : d ∉ T := fun ht => (not_le_of_gt hdD) (Finset.mem_Icc.mp ht).2
    exact ((invert a (f (a 1))).mp hrecon d hdpos hdM).trans (ha d hdT)
  · rintro ⟨t, ht⟩
    let a : ℕ → ℝ := fun d =>
      ∑ e ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius e.1 : ℝ) * f t e.2
    have hrecon := (invert a (f t)).mpr (fun _ _ _ => rfl)
    let b : ℕ → ℝ := fun d => if d ∈ T then a d else 0
    have hb (d : ℕ) (hd : d ∉ T) : b d = 0 := by simp [b, hd]
    have hpoint (y : ℕ) (hy : y ∈ S) : (∑ d ∈ T, b d * q d y) = p y := by
      obtain ⟨hy2, hyM⟩ := Finset.mem_Icc.mp hy
      have hypos : 0 < y := by omega
      have hy1 : y ≠ 1 := by omega
      rw [divsum b hb y hypos, ← show f t y = p y by simp [f, p, hy1],
        ← hrecon y hypos hyM]
      apply Finset.sum_congr rfl
      intro d hd
      have hdy := (Nat.mem_divisors.mp hd).1
      have hdpos := Nat.pos_of_dvd_of_pos hdy hypos
      have hdM := (Nat.le_of_dvd hypos hdy).trans hyM
      by_cases hdD : d ≤ D
      · have hdT : d ∈ T := Finset.mem_Icc.mpr ⟨by omega, hdD⟩
        simp [b, hdT]
      · have hdT : d ∉ T := fun hmem => hdD (Finset.mem_Icc.mp hmem).2
        exact (hb d hdT).trans (ht d (Finset.mem_Ioc.mpr ⟨by omega, hdM⟩)).symm
    have hrep (w : ℕ → ℝ) : R w = ∑ d ∈ T, b d * H w d := by
      calc
        R w = ∑ y ∈ S, p y * w y := by
          apply Finset.sum_congr rfl
          intro y hy
          by_cases hp : Nat.Prime y <;> simp [p, hp]
        _ = ∑ y ∈ S, ∑ d ∈ T, b d * (if d ∣ y then w y else 0) := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [← hpoint y hy, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro d hd
          by_cases hdy : d ∣ y <;> simp [q, hdy, mul_assoc]
        _ = ∑ d ∈ T, ∑ y ∈ S, b d * (if d ∣ y then w y else 0) := Finset.sum_comm
        _ = ∑ d ∈ T, b d * H w d := by simp only [H, Finset.mul_sum]
    intro u v _ huv
    rw [hrep u, hrep v]
    exact Finset.sum_congr rfl (fun d hd => congrArg (b d * ·) (huv d hd))
