import Mathlib

open scoped BigOperators

namespace Hpz80s

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def mono {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ZMod 2 :=
  ∏ i ∈ S, x i

def polynomial {n : ℕ} (D : ℕ) (f : Cube n → ZMod 2) : Prop :=
  ∃ c : Finset (Fin n) → ZMod 2,
    (∀ S, D < S.card → c S = 0) ∧
    ∀ x, f x = ∑ S : Finset (Fin n), c S * mono S x

def difference {n : ℕ} (a : Cube n) (f : Cube n → ZMod 2) : Cube n → ZMod 2 :=
  fun x => f x + f (x + a)

def degree {n : ℕ} : ℕ → (Cube n → ZMod 2) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ a, degree d (difference a f)

noncomputable def indicator {n : ℕ} (A : Finset (Cube n)) (x : Cube n) : ZMod 2 := by
  classical
  exact if x ∈ A then 1 else 0

noncomputable def support {n : ℕ} (f : Cube n → ZMod 2) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ 0

end Hpz80s

namespace Hpz80s

open scoped BigOperators

private theorem face_bit (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem face_bit_cancel (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private noncomputable def faceVec {n : ℕ} (s : Finset (Fin n)) : Cube n :=
  fun i => if i ∈ s then 1 else 0

private noncomputable def faceSupp {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = 1

private theorem faceVec_supp {n : ℕ} (x : Cube n) : faceVec (faceSupp x) = x := by
  classical
  funext i
  rcases face_bit (x i) with h | h <;> simp [faceVec, faceSupp, h]

private theorem faceVec_inj {n : ℕ} : Function.Injective (@faceVec n) := by
  classical
  intro s t h
  ext i
  have hi : faceVec s i = faceVec t i := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [faceVec]

private theorem faceVec_insert {n : ℕ} {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    faceVec (insert i s) = faceVec s + faceVec {i} := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [faceVec, Pi.add_apply, hi]
  · simp [faceVec, Pi.add_apply, h]

private theorem face_vec_cancel {n : ℕ} (x y : Cube n) : x + y + y = x := by
  funext i
  change (x i + y i) + y i = x i
  simp [add_assoc, face_bit_cancel]

private noncomputable def faceTransform {n : ℕ} (s : Finset (Fin n))
    (f : Finset (Fin n) → ZMod 2) : ZMod 2 :=
  ∑ t ∈ s.powerset, f t

private theorem faceTransform_insert {n : ℕ} {s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ s) (f : Finset (Fin n) → ZMod 2) :
    faceTransform (insert i s) f = faceTransform s f + faceTransform s (fun t => f (insert i t)) := by
  classical
  have hd : Disjoint s.powerset (s.powerset.image (insert i)) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'
    exact hi (Finset.mem_powerset.mp ht (Finset.mem_insert_self i u))
  unfold faceTransform
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image]
  intro t ht u hu h
  have ht' := Finset.notMem_of_mem_powerset_of_notMem ht hi
  have hu' := Finset.notMem_of_mem_powerset_of_notMem hu hi
  simpa [Finset.erase_insert, ht', hu'] using congrArg (fun a => a.erase i) h

private theorem faceTransform_twice {n : ℕ} (s : Finset (Fin n))
    (f : Finset (Fin n) → ZMod 2) :
    faceTransform s (fun t => faceTransform t f) = f s := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [faceTransform]
  | @insert i s hi ih =>
    rw [faceTransform_insert hi, ih]
    have hsplit : faceTransform s (fun t => faceTransform (insert i t) f) =
        faceTransform s (fun t => faceTransform t f) +
          faceTransform s (fun t => faceTransform t (fun u => f (insert i u))) := by
      unfold faceTransform
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t ht =>
        faceTransform_insert (Finset.notMem_of_mem_powerset_of_notMem ht hi) f
    rw [hsplit, ih, ih]
    simp [← add_assoc, face_bit_cancel]

private theorem face_sum_indicator {n : ℕ} (A : Finset (Cube n)) (s : Finset (Fin n)) (x : Cube n) :
    faceTransform s (fun t => indicator A (x + faceVec t)) =
      ((A.filter fun y => ∀ i, i ∉ s → y i = x i).card : ZMod 2) := by
  classical
  let B := (Finset.univ : Finset (Cube n)).filter fun y => ∀ i, i ∉ s → y i = x i
  have hbij : faceTransform s (fun t => indicator A (x + faceVec t)) = ∑ y ∈ B, indicator A y := by
    unfold faceTransform
    refine Finset.sum_nbij (fun t => x + faceVec t) ?_ ?_ ?_ (by simp)
    · intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i hi
      have hit := Finset.notMem_of_mem_powerset_of_notMem ht hi
      simp [faceVec, Pi.add_apply, hit]
    · intro t _ u _ h
      exact faceVec_inj (add_left_cancel h)
    · intro y hy
      have hy' := (Finset.mem_filter.mp (show y ∈ B from hy)).2
      refine ⟨faceSupp (y + x), ?_, ?_⟩
      · apply Finset.mem_powerset.mpr
        intro i hi
        by_contra his
        have h := hy' i his
        simp [faceSupp, Pi.add_apply, h, face_bit_cancel] at hi
      · change x + faceVec (faceSupp (y + x)) = y
        rw [faceVec_supp, ← add_assoc, add_comm x y, face_vec_cancel]
  rw [hbij]
  simp only [indicator]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  apply congrArg (fun T : Finset (Cube n) => (T.card : ZMod 2))
  ext y
  simp [B, and_comm]

private theorem face_sum_zero {n D : ℕ} (A : Finset (Cube n))
    (he : ∀ (S : Finset (Fin n)), S.card = D + 1 →
      ∀ x : Cube n, Even (A.filter fun y => ∀ i, i ∉ S → y i = x i).card)
    (s : Finset (Fin n)) (hs : D < s.card) (x : Cube n) :
    faceTransform s (fun t => indicator A (x + faceVec t)) = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases hcard : s.card = D
    · rw [face_sum_indicator, ZMod.natCast_eq_zero_iff_even]
      exact he _ (by simp [Finset.card_insert_of_notMem hi, hcard]) x
    · have hs' : D < s.card := by
        rw [Finset.card_insert_of_notMem hi] at hs
        omega
      rw [faceTransform_insert hi, ih hs' x]
      have hr : faceTransform s (fun t => indicator A (x + faceVec (insert i t))) =
          faceTransform s (fun t => indicator A ((x + faceVec {i}) + faceVec t)) := by
        unfold faceTransform
        refine Finset.sum_congr rfl fun t ht => ?_
        change indicator A (x + faceVec (insert i t)) =
          indicator A ((x + faceVec {i}) + faceVec t)
        congr 1
        rw [faceVec_insert (Finset.notMem_of_mem_powerset_of_notMem ht hi)]
        ac_rfl
      rw [hr, ih hs', zero_add]

theorem face_polynomial {n D : ℕ} (A : Finset (Cube n))
    (he : ∀ (S : Finset (Fin n)), S.card = D + 1 →
      ∀ x : Cube n, Even (A.filter fun y => ∀ i, i ∉ S → y i = x i).card) :
    polynomial D (indicator A) := by
  classical
  let c := fun s => faceTransform s fun t => indicator A (faceVec t)
  refine ⟨c, ?_, ?_⟩
  · intro s hs
    simpa [c] using face_sum_zero A he s hs 0
  · intro x
    have hmono (s : Finset (Fin n)) : mono s x = if s ⊆ faceSupp x then 1 else 0 := by
      unfold mono
      split
      · apply Finset.prod_eq_one
        intro i hi
        have h := ‹s ⊆ faceSupp x› hi
        simpa [faceSupp] using h
      · obtain ⟨i, hi, hnot⟩ := Finset.not_subset.mp ‹¬ s ⊆ faceSupp x›
        apply Finset.prod_eq_zero hi
        rcases face_bit (x i) with h | h
        · exact h
        · exact False.elim (hnot (by simp [faceSupp, h]))
    simp only [hmono, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hset : (Finset.univ.filter fun s => s ⊆ faceSupp x) = (faceSupp x).powerset := by
      ext s
      simp
    rw [hset]
    change indicator A x = faceTransform (faceSupp x) c
    rw [faceTransform_twice, faceVec_supp]

end Hpz80s

open scoped BigOperators

namespace Hpz80s

private theorem polynomial_mono_shift {n : ℕ} (x a : Cube n) (S : Finset (Fin n)) :
    mono S x + mono S (x + a) =
      ∑ T : Finset (Fin n),
        (if T ⊂ S then ∏ i ∈ S \ T, a i else 0) * mono T x := by
  classical
  have hsum : mono S (x + a) =
      (∑ T ∈ S.powerset.erase S, mono T x * (∏ i ∈ S \ T, a i)) + mono S x := by
    calc
      mono S (x + a) =
          ∑ T ∈ S.powerset, mono T x * (∏ i ∈ S \ T, a i) := by
        simpa only [mono, Pi.add_apply] using Finset.prod_add x a S
      _ = _ := by
        have h := Finset.sum_erase_add
          (s := S.powerset) (f := fun T => mono T x * (∏ i ∈ S \ T, a i))
          (Finset.mem_powerset_self S)
        simpa only [Finset.sdiff_self, Finset.prod_empty, mul_one] using h.symm
  have hchar : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [hsum, add_left_comm, hchar, add_zero]
  have hfilter : S.powerset.erase S =
      Finset.univ.filter (fun T : Finset (Fin n) => T ⊂ S) := by
    ext T
    simp [Finset.ssubset_iff_subset_ne, and_comm]
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro T _
  by_cases hT : T ⊂ S <;> simp [hT, mul_comm]

private theorem polynomial_shift {n D : ℕ} {f : Cube n → ZMod 2}
    (hf : polynomial (D + 1) f) (a : Cube n) :
    polynomial D (fun x => f x + f (x + a)) := by
  classical
  rcases hf with ⟨c, hc, hf⟩
  let g := fun (S T : Finset (Fin n)) =>
    if T ⊂ S then ∏ i ∈ S \ T, a i else 0
  refine ⟨fun T => ∑ S, c S * g S T, ?_, ?_⟩
  · intro T hT
    refine Finset.sum_eq_zero ?_
    intro S _
    by_cases h : T ⊂ S
    · have hTS := Finset.card_lt_card h
      rw [hc S (by omega), zero_mul]
    · simp [g, h]
  · intro x
    change f x + f (x + a) = _
    rw [hf x, hf (x + a), ← Finset.sum_add_distrib]
    calc
      (∑ S, (c S * mono S x + c S * mono S (x + a))) =
          ∑ S, ∑ T, (c S * g S T) * mono T x := by
        refine Finset.sum_congr rfl ?_
        intro S _
        rw [← mul_add, polynomial_mono_shift, Finset.mul_sum]
        simp only [g, mul_assoc]
      _ = ∑ T, (∑ S, c S * g S T) * mono T x := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]

private theorem polynomial_constant {n : ℕ} {f : Cube n → ZMod 2}
    (hf : polynomial 0 f) (x y : Cube n) : f x = f y := by
  classical
  rcases hf with ⟨c, hc, hf⟩
  rw [hf x, hf y]
  refine Finset.sum_congr rfl ?_
  intro S _
  by_cases hS : S = ∅
  · simp [hS, mono]
  · rw [hc S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]
    simp

theorem polynomial_degree {n D : ℕ} {f : Cube n → ZMod 2}
    (hf : polynomial D f) : degree D f := by
  induction D generalizing f with
  | zero =>
    exact polynomial_constant hf
  | succ D ih =>
    intro a
    exact ih (polynomial_shift hf a)

end Hpz80s

namespace Hpz80s

private theorem gap_bits (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem gap_bit_eq {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) : a = b :=
  ((gap_bits a).resolve_left ha).trans ((gap_bits b).resolve_left hb).symm

private theorem gap_self {n : ℕ} (x : Cube n) : x + x = 0 := by
  funext i
  exact ZModModule.add_self (x i)

private theorem gap_toggle {n : ℕ} (x v : Cube n) : x + v + v = x := by
  rw [add_assoc, gap_self, add_zero]

private theorem gap_sum_zero {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = (a + b) + b := by rw [add_assoc, ZModModule.add_self, add_zero]
      _ = b := by rw [h, zero_add]
  · rintro rfl
    exact ZModModule.add_self _

private theorem gap_mem {n : ℕ} {f : Cube n → ZMod 2} {x : Cube n} :
    x ∈ support f ↔ f x ≠ 0 := by
  classical
  simp [support]

private theorem gap_diff_mem {n : ℕ} {f : Cube n → ZMod 2} {x v : Cube n} :
    x ∈ support (difference v f) ↔ f x ≠ f (x + v) :=
  gap_mem.trans (not_congr gap_sum_zero)

private theorem gap_diff_split {n : ℕ} {f : Cube n → ZMod 2} {x v : Cube n} :
    x ∈ support (difference v f) ↔
      (x ∈ support f ∧ x + v ∉ support f) ∨
      (x ∉ support f ∧ x + v ∈ support f) := by
  rw [gap_diff_mem]
  simp only [gap_mem]
  rcases gap_bits (f x) with h | h <;>
    rcases gap_bits (f (x + v)) with h' | h' <;> simp [h, h']

private theorem gap_shift_injective {n : ℕ} (v : Cube n) :
    Function.Injective (fun x => x + v) := fun _ _ h => add_right_cancel h

private theorem gap_shift_bijective {n : ℕ} (v : Cube n) :
    Function.Bijective (fun x => x + v) :=
  ⟨gap_shift_injective v, fun y => ⟨y + v, gap_toggle y v⟩⟩

private theorem gap_halves {n : ℕ} (f : Cube n → ZMod 2) (v : Cube n) :
    (support f ∩ support (difference v f)).card =
      (support (difference v f) \ support f).card := by
  classical
  apply Finset.card_bijective (fun x => x + v) (gap_shift_bijective v)
  intro x
  simp only [Finset.mem_inter, Finset.mem_sdiff, gap_diff_split, gap_toggle]
  tauto

private theorem gap_diff_card_le {n : ℕ} (f : Cube n → ZMod 2) (v : Cube n)
    (F : Finset (Cube n)) (hF : ∀ x, x ∈ F ↔ x + v ∈ F) :
    (support (difference v f) \ F).card ≤ 2 * (support f \ F).card := by
  classical
  let R := support f \ F
  have hsub : support (difference v f) \ F ⊆ R ∪ R.image (fun x => x + v) := by
    intro x hx
    obtain ⟨hxd, hxf⟩ := Finset.mem_sdiff.mp hx
    apply Finset.mem_union.mpr
    rcases gap_diff_split.mp hxd with h | h
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨h.1, hxf⟩)
    · exact Or.inr (Finset.mem_image.mpr
        ⟨x + v, Finset.mem_sdiff.mpr ⟨h.2, fun hv => hxf ((hF x).mpr hv)⟩,
          gap_toggle x v⟩)
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le R (R.image fun x => x + v)
  have h₃ : (R.image fun x => x + v).card ≤ R.card := Finset.card_image_le
  change (support (difference v f) \ F).card ≤ 2 * R.card
  omega

private def GapClosed {n : ℕ} (F : Finset (Cube n)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y + z ∈ F

private theorem gap_shift_of_closed {n : ℕ} {F : Finset (Cube n)} (hF : GapClosed F)
    {a b : Cube n} (ha : a ∈ F) (hb : b ∈ F) (z : Cube n) :
    z ∈ F ↔ z + (a + b) ∈ F := by
  have h : ∀ t ∈ F, t + (a + b) ∈ F := by
    intro t ht
    simpa only [add_assoc] using hF t ht a ha b hb
  exact ⟨h z, fun hz => by simpa only [gap_toggle] using h _ hz⟩

private theorem gap_subset_of_half {n : ℕ} {B F : Finset (Cube n)}
    (hB : GapClosed B) (hF : GapClosed F) (h : 2 * (B \ F).card < B.card) :
    B ⊆ F := by
  classical
  intro p hp
  by_contra hpF
  have hparts := Finset.card_sdiff_add_card_inter B F
  obtain ⟨q, hq⟩ : (B ∩ F).Nonempty := Finset.card_pos.mp (by omega)
  have hqB := (Finset.mem_inter.mp hq).1
  have hqF := (Finset.mem_inter.mp hq).2
  have hcard : (B ∩ F).card ≤ (B \ F).card := by
    apply Finset.card_le_card_of_injOn (fun x => x + (q + p)) _ (gap_shift_injective _).injOn
    intro x hx
    change x ∈ B ∩ F at hx
    obtain ⟨hxB, hxF⟩ := Finset.mem_inter.mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨(gap_shift_of_closed hB hqB hp x).mp hxB, ?_⟩
    intro hx'
    apply hpF
    apply (gap_shift_of_closed hF hxF hqF p).mpr
    rwa [show p + (x + q) = x + (q + p) by ac_rfl]
  omega

private theorem gap_univ_card (n : ℕ) : (Finset.univ : Finset (Cube n)).card = 2 ^ n := by
  classical
  simp [Cube, ZMod.card]

private theorem gap_all_support {n : ℕ} {f : Cube n → ZMod 2}
    (hf : ∀ x y, f x = f y) (hn : (support f).Nonempty) : support f = Finset.univ := by
  obtain ⟨p, hp⟩ := hn
  ext x
  rw [gap_mem, hf x p]
  simpa only [Finset.mem_univ, iff_true] using gap_mem.mp hp

theorem support_gap {n d : ℕ} (hd : d ≤ n) (f : Cube n → ZMod 2)
    (hf : degree d f) (hn : (support f).Nonempty) :
    ((support f).card = 2^(n-d) ∧ GapClosed (support f)) ∨
      3 * 2^(n-d) ≤ 2 * (support f).card := by
  classical
  induction d generalizing f with
  | zero =>
    left
    rw [gap_all_support hf hn, Nat.sub_zero, gap_univ_card]
    exact ⟨rfl, fun _ _ _ _ _ _ => Finset.mem_univ _⟩
  | succ d ih =>
    by_cases hbig : 3 * 2^(n-(d+1)) ≤ 2 * (support f).card
    · exact Or.inr hbig
    let m := 2^(n-(d+1))
    have hpow : 2^(n-d) = 2*m := by
      have he : n-d = n-(d+1)+1 := by omega
      rw [he, pow_succ, Nat.mul_comm]
    have hsmall : 2 * (support f).card < 3*m := by
      exact Nat.lt_of_not_ge hbig
    have hmin (v : Cube n) (hv : (support (difference v f)).Nonempty) :
        (support (difference v f)).card = 2*m ∧
          GapClosed (support (difference v f)) := by
      have hcard : (support (difference v f)).card ≤ 2 * (support f).card := by
        simpa only [Finset.sdiff_empty] using
          gap_diff_card_le f v ∅ (fun _ => by simp)
      rcases ih (by omega) (difference v f) (hf v) hv with hflat | hlarge
      · simpa only [hpow] using hflat
      · rw [hpow] at hlarge
        omega
    by_cases hex : ∃ v, (support (difference v f)).Nonempty
    · obtain ⟨v, hv⟩ := hex
      let F := support (difference v f)
      obtain ⟨hFcard, hF⟩ : F.card = 2*m ∧ GapClosed F := hmin v hv
      have hAinter : (support f ∩ F).card = m := by
        have h₁ := gap_halves f v
        change (support f ∩ F).card = (F \ support f).card at h₁
        have h₂ := Finset.card_sdiff_add_card_inter F (support f)
        rw [Finset.inter_comm] at h₂
        omega
      have hRsmall : 2 * (support f \ F).card < m := by
        have hparts := Finset.card_sdiff_add_card_inter (support f) F
        omega
      have hsubset {a b : Cube n} (ha : a ∈ F) (hb : b ∈ F) :
          support (difference (a+b) f) ⊆ F := by
        by_cases hnab : (support (difference (a+b) f)).Nonempty
        · obtain ⟨hBcard, hB⟩ := hmin (a+b) hnab
          have hout := gap_diff_card_le f (a+b) F (gap_shift_of_closed hF ha hb)
          apply gap_subset_of_half hB hF
          omega
        · simpa only [Finset.not_nonempty_iff_eq_empty.mp hnab] using Finset.empty_subset F
      have hA : support f ⊆ F := by
        intro p hp
        by_contra hpF
        obtain ⟨q, hq⟩ := hv
        have hcard : F.card ≤ (support f \ F).card := by
          apply Finset.card_le_card_of_injOn (fun x => x + (p + q)) _ (gap_shift_injective _).injOn
          intro x hx
          change x ∈ F at hx
          change x + (p + q) ∈ support f \ F
          rw [show x+(p+q) = p+(x+q) by ac_rfl]
          have heq : f p = f (p+(x+q)) := by
            by_contra hn'
            exact hpF (hsubset hx hq (gap_diff_mem.mpr hn'))
          exact Finset.mem_sdiff.mpr
            ⟨gap_mem.mpr (heq ▸ gap_mem.mp hp),
              fun h => hpF ((gap_shift_of_closed hF hx hq p).mpr h)⟩
        omega
      left
      constructor
      · simpa only [Finset.inter_eq_left.mpr hA] using hAinter
      · intro x hx y hy z hz
        have hBempty : ¬ (support (difference (x+y) f)).Nonempty := by
          intro hBn
          have hBcard := (hmin (x+y) hBn).1
          have hBeq : support (difference (x+y) f) = F :=
            Finset.eq_of_subset_of_card_le (hsubset (hA hx) (hA hy)) (by omega)
          have hxB : x ∈ support (difference (x+y) f) := hBeq ▸ hA hx
          have hxy : x+(x+y) = y := by
            rw [← add_assoc, gap_self, zero_add]
          have hxyf : f x = f (x+(x+y)) := by
            rw [hxy]
            exact gap_bit_eq (gap_mem.mp hx) (gap_mem.mp hy)
          exact gap_diff_mem.mp hxB hxyf
        have heq : f z = f (z+(x+y)) := by
          by_contra hneq
          exact hBempty ⟨z, gap_diff_mem.mpr hneq⟩
        rw [show x+y+z = z+(x+y) by ac_rfl, gap_mem, ← heq]
        exact gap_mem.mp hz
    · have hconst : ∀ x y : Cube n, f x = f y := by
        intro x y
        by_contra hne
        apply hex
        refine ⟨x+y, x, gap_diff_mem.mpr ?_⟩
        rwa [← add_assoc, gap_self, zero_add]
      have hfull : (support f).card = 2^n := by
        rw [gap_all_support hconst hn, gap_univ_card]
      have hbound := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.sub_le n d)
      rw [hpow] at hbound
      omega

end Hpz80s

theorem Conjectures.Goldbach.Hpz80sGap : (by
  classical
  exact
    ∀ (n D : ℕ), D ≤ n →
    let X := Fin n → ZMod 2
    let evenFace := fun (A : Finset X) => ∀ (S : Finset (Fin n)), S.card = D+1 →
      ∀ x : X, Even (A.filter fun y => ∀ i, i ∉ S → y i = x i).card
    let flat := fun (A : Finset X) => A.card = 2^(n-D) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z ∈ A
    ∀ A : Finset X, A.Nonempty → evenFace A →
      (flat A ∨ 3 * 2^(n-D) ≤ 2 * A.card)) := by
  classical
  intro n D hD
  dsimp only
  intro A hA hEven
  have hs : Hpz80s.support (Hpz80s.indicator A) = A := by
    ext x
    by_cases hx : x ∈ A <;> simp [Hpz80s.support, Hpz80s.indicator, hx]
  have hf := Hpz80s.polynomial_degree (Hpz80s.face_polynomial A hEven)
  have hn : (Hpz80s.support (Hpz80s.indicator A)).Nonempty := by
    simpa only [hs] using hA
  simpa only [hs, Hpz80s.GapClosed] using Hpz80s.support_gap hD (Hpz80s.indicator A) hf hn
