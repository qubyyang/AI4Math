import Mathlib

theorem Conjectures.SampleCompression.LabeledDiscountDuality : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let covers (X : Type) [Fintype X] (H : Set (X → Bool)) (r : ℕ) (z : ℝ) : Prop :=
    ∃ q : Finset (X × Bool) → (X → Bool) → ℝ,
      (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1) ∧
      ∀ S, real X H S →
        z^r ≤ ∑ T ∈ S.powerset, z^T.card *
          (∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0)
  let Fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) :=
    ∀ x b, (x,b) ∈ S → f x = b
  let Dual (X : Type) [Fintype X] (F : Finset (Finset (X × Bool)))
      (p U : Finset (X × Bool) → ℝ) :=
    (∀ S ∈ F, 0 ≤ p S) ∧ ∀ T : Finset (X × Bool), ∀ f : X → Bool,
      (∑ S ∈ F, if T ⊆ S ∧ Fits f S then p S else 0) ≤ U T
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ) (z : ℝ),
    0 < z → z < 1 →
    (covers X H k z ↔
      ∀ (F : Finset (Finset (X × Bool))) (p U : Finset (X × Bool) → ℝ),
        (∀ S ∈ F, real X H S) → Dual X F p U →
        (∑ S ∈ F, p S) * z^k ≤ ∑ T : Finset (X × Bool), z^T.card * U T)) := by
  classical
  intro real covers Fits Dual X inst H k z hz _
  let A := Finset (X × Bool)
  let B := X → Bool
  let R (S : A) := ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let C (T S : A) (f : B) := T ⊆ S ∧ ∀ x b, (x,b) ∈ S → f x = b
  let score (q : A → B → ℝ) (S : A) :=
    ∑ T : A, z^T.card * ∑ f : B, if C T S f then q T f else 0
  have formula (q : A → B → ℝ) (S : A) :
      score q S = ∑ T ∈ S.powerset, z^T.card *
        ∑ f : B, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0 := by
    unfold score
    rw [← Finset.sum_subset (f := fun T : A => z^T.card * ∑ f : B, if C T S f then q T f else 0) (Finset.subset_univ S.powerset)
      (fun T _ ht => by simp [C, show ¬ T ⊆ S from mt Finset.mem_powerset.mpr ht])]
    exact Finset.sum_congr rfl fun T ht => by simp [C, Finset.mem_powerset.mp ht]
  let gain (F : Finset A) (p : A → ℝ) (T : A) (f : B) :=
    ∑ S ∈ F, if C T S f then p S else 0
  have swap (F : Finset A) (p : A → ℝ) (q : A → B → ℝ) :
      ∑ S ∈ F, p S * score q S =
        ∑ T : A, z^T.card * ∑ f : B, q T f * gain F p T f := by
    simp only [score, gain, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun S _ => ?_
    by_cases h : C T S f <;> simp [h] <;> ring
  constructor
  · rintro ⟨q, hq, hn, hc⟩ F p U hr ⟨hp, hu⟩
    rw [Finset.sum_mul]
    apply le_trans (b := ∑ S ∈ F, p S * score q S)
    · refine Finset.sum_le_sum fun S hs => mul_le_mul_of_nonneg_left ?_ (hp S hs)
      rw [formula]
      exact hc S (hr S hs)
    rw [swap]
    refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz.le _)
    calc
      _ ≤ ∑ f : B, q T f * U T :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hu T f) (hq T f)
      _ = U T := by rw [← Finset.sum_mul, hn, one_mul]
  intro dual
  let F := Finset.univ.filter R
  let Q : Set (A → B → ℝ) := Set.univ.pi fun _ => stdSimplex ℝ B
  let L : (A → B → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun q S => if S ∈ F then score q S else 0
      map_add' := by
        intro q r
        funext S
        by_cases hs : S ∈ F
        · simp only [hs, if_true, Pi.add_apply, score, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun f _ => ?_
          by_cases h : C T S f <;> simp [h, mul_add]
        · simp [hs]
      map_smul' := by
        intro a q
        funext S
        by_cases hs : S ∈ F
        · simp only [hs, if_true, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
            score, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun f _ => ?_
          by_cases h : C T S f <;> simp [h] <;> ring
        · simp [hs] }
  let d : A → ℝ := fun S => if S ∈ F then z^k else 0
  by_contra hn
  have dis : Disjoint (L '' Q) (Set.Ici d) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hd
    apply hn
    refine ⟨q, fun T => (hq T trivial).1, fun T => (hq T trivial).2, ?_⟩
    intro S hs
    have hm : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    have h : d S ≤ (if S ∈ F then score q S else 0) := (show d ≤ L q from hd) S
    simp only [d, hm, if_true] at h
    exact h.trans_eq (formula q S)
  have cv : Convex ℝ Q := by
    intro q hq r hr a b ha hb hab T ht
    exact convex_stdSimplex ℝ B (hq T ht) (hr T ht) ha hb hab
  have cp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ B
  obtain ⟨l,u,v,lo,uv,hi⟩ := geometric_hahn_banach_compact_closed
    (cv.linear_image L) (cp.image L.continuous_of_finiteDimensional)
    (convex_Ici d) isClosed_Ici dis
  let e (S : A) : A → ℝ := fun i => if S = i then 1 else 0
  let p (S : A) := l (e S)
  have hd := hi d (show d ≤ d from le_rfl)
  have hp (S : A) : 0 ≤ p S := by
    by_contra! h
    let a := (l d - v) / (-p S)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hd.le) (by linarith)
    have hmem : d + a • e S ∈ Set.Ici d := by
      show d ≤ _
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg ha (by unfold e; split <;> norm_num))
    have hlt := hi _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have he : a * (-p S) = l d - v := div_mul_cancel₀ _ (by linarith)
    change v < l d + a * p S at hlt
    linarith
  have expand (w : A → ℝ) : l w = ∑ S : A, p S * w S := by
    have he : (∑ S : A, w S • e S) = w := by
      funext i
      simp [Finset.sum_apply, e]
    calc
      l w = l (∑ S : A, w S • e S) := congrArg l he.symm
      _ = _ := by simp [map_sum, p, mul_comm]
  have maxes (T : A) : ∃ f : B, ∀ g, gain F p T g ≤ gain F p T f := by
    obtain ⟨f, _, hf⟩ := Finset.exists_max_image Finset.univ (gain F p T)
      Finset.univ_nonempty
    exact ⟨f, fun g => hf g (Finset.mem_univ _)⟩
  choose m hm using maxes
  let q (T : A) (f : B) : ℝ := if f = m T then 1 else 0
  have hq : q ∈ Q := by
    intro T _
    exact ⟨fun f => by unfold q; split <;> norm_num, by simp [q]⟩
  have hlow := lo _ ⟨q, hq, rfl⟩
  have bound := dual F p (fun T => gain F p T (m T))
    (fun S hs => (Finset.mem_filter.mp hs).2) ⟨fun S _ => hp S, hm⟩
  have de : l d = (∑ S ∈ F, p S) * z^k := by
    rw [expand, Finset.sum_mul]
    simp only [d, mul_ite, mul_zero, ← Finset.sum_filter]
    all_goals simp
  have qe : l (L q) = ∑ T : A, z^T.card * gain F p T (m T) := by
    rw [expand]
    change (∑ S : A, p S * (if S ∈ F then score q S else 0)) = _
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun S => S ∈ F) = F by ext; simp, swap]
    simp [q, ite_mul]
  exact (not_lt_of_ge (de.le.trans (bound.trans qe.ge))) (hlow.trans (uv.trans hd))
