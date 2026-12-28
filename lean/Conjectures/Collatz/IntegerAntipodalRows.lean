import Mathlib

open Finset
open scoped BigOperators

namespace IntegerAntipodalRowsProof

variable {n : ℕ} {R : Type*}

private def projection (J : Finset (Fin n)) (x : Fin n → Fin 2) :=
  J.filter fun i => x i ≠ 1

private def cell (S : Finset (Fin n → Fin 2)) (J A : Finset (Fin n)) :=
  S.filter fun x => projection J x = A

private lemma projection_subset (J : Finset (Fin n)) (x : Fin n → Fin 2) :
    projection J x ⊆ J := filter_subset _ _

private lemma cell_test (S : Finset (Fin n → Fin 2)) (J A : Finset (Fin n))
    (x : Fin n → Fin 2) (hA : A ⊆ J) :
    x ∈ cell S J A ↔ x ∈ S ∧ ∀ i ∈ J, (x i ≠ 1 ↔ i ∈ A) := by
  simp only [cell, mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    rw [← h]
    simp [projection, hi]
  · intro h
    ext i
    by_cases hi : i ∈ J
    · simp [projection, hi, h i hi]
    · simp [projection, hi, show i ∉ A from fun hx => hi (hA hx)]

private def mass [AddCommMonoid R] (S : Finset (Fin n → Fin 2))
    (v : (Fin n → Fin 2) → R) (J A : Finset (Fin n)) :=
  ∑ x ∈ cell S J A, v x

private lemma mass_empty [AddCommMonoid R] (S : Finset (Fin n → Fin 2))
    (v : (Fin n → Fin 2) → R) (J : Finset (Fin n)) :
    mass S v J ∅ = ∑ x ∈ S.filter (fun x => ∀ i ∈ J, x i = 1), v x := by
  unfold mass
  congr 1
  ext x
  simp [cell_test, empty_subset]

private lemma mass_split [AddCommMonoid R] (S : Finset (Fin n → Fin 2))
    (v : (Fin n → Fin 2) → R) (J A : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ J) (hA : A ⊆ J.erase i) :
    mass S v J A + mass S v J (insert i A) = mass S v (J.erase i) A := by
  have hAJ : A ⊆ J := hA.trans (erase_subset _ _)
  have hIA : insert i A ⊆ J := insert_subset hi hAJ
  have hn : i ∉ A := fun ha => (mem_erase.mp (hA ha)).1 rfl
  have h₀ : (cell S (J.erase i) A).filter (fun x => x i = 1) = cell S J A := by
    ext x
    simp only [mem_filter, cell_test S _ _ _ hA, cell_test S _ _ _ hAJ, mem_erase]
    constructor
    · rintro ⟨⟨hx, h⟩, hb⟩
      refine ⟨hx, fun j hj => ?_⟩
      by_cases e : j = i
      · subst j
        simp [hb, hn]
      · exact h j ⟨e, hj⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, fun j hj => h j hj.2⟩, by simpa [hn] using h i hi⟩
  have h₁ : (cell S (J.erase i) A).filter (fun x => x i ≠ 1) =
      cell S J (insert i A) := by
    ext x
    simp only [mem_filter, cell_test S _ _ _ hA, cell_test S _ _ _ hIA, mem_erase,
      mem_insert]
    constructor
    · rintro ⟨⟨hx, h⟩, hb⟩
      refine ⟨hx, fun j hj => ?_⟩
      by_cases e : j = i
      · subst j
        simp [hb]
      · simpa [e] using h j ⟨e, hj⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, fun j hj => by simpa [hj.1] using h j hj.2⟩, (h i hi).2 (Or.inl rfl)⟩
  unfold mass
  rw [← h₀, ← h₁]
  exact sum_filter_add_sum_filter_not _ _ _

private lemma alternating [CommRing R] (S : Finset (Fin n → Fin 2))
    (v : (Fin n → Fin 2) → R) (J : Finset (Fin n))
    (h : ∀ K ⊆ J, K.card < J.card → mass S v K ∅ = 0) :
    ∀ A ⊆ J, mass S v J A = (-1 : R) ^ A.card * mass S v J ∅ := by
  suffices hall : ∀ m : ℕ, ∀ L : Finset (Fin n), L.card = m →
      (∀ K ⊆ L, K.card < L.card → mass S v K ∅ = 0) →
      ∀ A ⊆ L, mass S v L A = (-1 : R) ^ A.card * mass S v L ∅ from
    hall J.card J rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L hc hL A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ha =>
      intro hIA
      have hiJ : i ∈ L := hIA (mem_insert_self _ _)
      have hAJ : A ⊆ L := (subset_insert _ _).trans hIA
      have hAE : A ⊆ L.erase i := by
        intro j hj
        exact mem_erase.mpr ⟨fun e => hi (e ▸ hj), hAJ hj⟩
      have hlt : (L.erase i).card < m := by
        rw [← hc, card_erase_of_mem hiJ]
        have := card_pos.mpr ⟨i, hiJ⟩
        omega
      have hz : mass S v (L.erase i) ∅ = 0 :=
        hL _ (erase_subset _ _) (by omega)
      have he := ih _ hlt (L.erase i) rfl (fun K hK hltK =>
        hL K (hK.trans (erase_subset _ _)) (by omega)) A hAE
      rw [hz, mul_zero] at he
      have hs := mass_split S v L A i hiJ hAE
      rw [he, ha hAJ] at hs
      rw [card_insert_of_notMem hi, pow_succ]
      linear_combination hs

private lemma affine_mass [CommRing R] (S : Finset (Fin n → Fin 2))
    (v : (Fin n → Fin 2) → R) (J : Finset (Fin n))
    (h : ∀ K ⊆ J, K.card + 1 < J.card → mass S v K ∅ = 0) :
    ∀ A ⊆ J, mass S v J A =
      (-1 : R) ^ A.card * (mass S v J ∅ - ∑ i ∈ A, mass S v (J.erase i) ∅) := by
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ha =>
    intro hIA
    have hiJ : i ∈ J := hIA (mem_insert_self _ _)
    have hAJ : A ⊆ J := (subset_insert _ _).trans hIA
    have hAE : A ⊆ J.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => hi (e ▸ hj), hAJ hj⟩
    have he := alternating S v (J.erase i) (fun K hK hk =>
      h K (hK.trans (erase_subset _ _)) (by rw [card_erase_of_mem hiJ] at hk; omega)) A hAE
    have hs := mass_split S v J A i hiJ hAE
    rw [he, ha hAJ] at hs
    rw [card_insert_of_notMem hi, pow_succ, sum_insert hi]
    linear_combination hs

private lemma least_moment [AddCommMonoid R] (S : Finset (Fin n → Fin 2))
    (v : (Fin n → Fin 2) → R) (hs : S.Nonempty) (hv : ∀ x ∈ S, v x ≠ 0) :
    ∃ J : Finset (Fin n), mass S v J ∅ ≠ 0 ∧
      ∀ K : Finset (Fin n), K.card < J.card → mass S v K ∅ = 0 := by
  classical
  let ones (x : Fin n → Fin 2) := univ.filter fun i => x i = 1
  obtain ⟨x, hx, hmax⟩ := exists_max_image S (fun y => (ones y).card) hs
  have hh : mass S v (ones x) ∅ ≠ 0 := by
    rw [mass_empty]
    have he : S.filter (fun y => ∀ i ∈ ones x, y i = 1) = {x} := by
      ext y
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hy, hj⟩
        have hs' : ones x ⊆ ones y := by
          intro i hi
          simp [ones, hj i hi]
        have eq := eq_of_subset_of_card_le hs' (hmax y hy)
        funext i
        have hbit : x i = 1 ↔ y i = 1 := by
          have h := Finset.ext_iff.mp eq i
          simpa [ones] using h
        have hb (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases hb (x i) with h₁ | h₁ <;> rcases hb (y i) with h₂ | h₂ <;>
          simp_all
      · rintro rfl
        exact ⟨hx, fun i hi => (mem_filter.mp hi).2⟩
    rw [he, sum_singleton]
    exact hv x hx
  have hex : ∃ k : ℕ, ∃ J : Finset (Fin n), J.card = k ∧ mass S v J ∅ ≠ 0 :=
    ⟨_, ones x, rfl, hh⟩
  obtain ⟨J, hJ, hn⟩ := Nat.find_spec hex
  exact ⟨J, hn, fun K hK => by
    by_contra hne
    exact Nat.find_min hex (show K.card < Nat.find hex by rw [← hJ]; exact hK)
      ⟨K, rfl, hne⟩⟩

private lemma card_cells (S : Finset (Fin n → Fin 2)) (J : Finset (Fin n)) :
    ∑ A ∈ J.powerset, (cell S J A).card = S.card := by
  unfold cell
  rw [sum_card_fiberwise_eq_card_filter]
  exact congrArg Finset.card (filter_true_of_mem
    (fun x _ => mem_powerset.mpr (projection_subset J x)))

private lemma support_bound [Field R] (S : Finset (Fin n → Fin 2))
    (v : (Fin n → Fin 2) → R) (hs : S.Nonempty) (hv : ∀ x ∈ S, v x ≠ 0)
    (k : ℕ) (h : ∀ J : Finset (Fin n), J.card < k → mass S v J ∅ = 0) :
    2 ^ k ≤ S.card := by
  obtain ⟨J, hJ, hmin⟩ := least_moment S v hs hv
  have hk : k ≤ J.card := le_of_not_gt fun hh => hJ (h J hh)
  have hcell : ∀ A ∈ J.powerset, 1 ≤ (cell S J A).card := by
    intro A hA
    rw [one_le_card]
    by_contra hne
    have e := alternating S v J (fun K _ => hmin K) A (mem_powerset.mp hA)
    have hz : mass S v J A = 0 := by simp [mass, not_nonempty_iff_eq_empty.mp hne]
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hJ) (e.symm.trans hz)
  calc
    2 ^ k ≤ 2 ^ J.card := Nat.pow_le_pow_right (by decide) hk
    _ = ∑ A ∈ J.powerset, 1 := by simp
    _ ≤ ∑ A ∈ J.powerset, (cell S J A).card := sum_le_sum hcell
    _ = S.card := card_cells S J

private lemma affine_const {ι F : Type*} [DecidableEq ι] [AddMonoid F]
    (g : Finset ι → F) (b : ι → F) (J K : Finset ι) (hK : K ⊆ J)
    (step : ∀ i ∈ J, ∀ A ⊆ J.erase i, g (insert i A) = g A + b i)
    (hz : ∀ i ∈ K, b i = 0) : ∀ A ⊆ K, g A = g ∅ := by
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    intro hA
    have hiK := hA (mem_insert_self _ _)
    have hs := (subset_insert i A).trans hA
    rw [step i (hK hiK) A (fun j hj => mem_erase.mpr
      ⟨fun e => hi (e ▸ hj), hK (hs hj)⟩), hz i hiK, add_zero, ih hs]

private lemma affine_shape {ι F : Type*} [DecidableEq ι] [Field F]
    (J : Finset ι) (G H : Finset (Finset ι)) (N : ℕ)
    (g : Finset ι → F) (b : ι → F) (h₂ : (2 : F) ≠ 0)
    (hsize : J.powerset.card = 4 * N)
    (hhalf : ∀ i ∈ J, (J.erase i).powerset.card = 2 * N)
    (hG : G ⊆ J.powerset) (hH : H ⊆ J.powerset) (hcH : 2 * N ≤ H.card)
    (hcE : (J.powerset \ G).card ≤ N)
    (bits : ∀ A ∈ G, g A = 0 ∨ g A = 1)
    (zeros : ∀ A ∈ H, g A = 0)
    (op : ∀ A ⊆ J, g (J \ A) = -g A)
    (step : ∀ i ∈ J, ∀ A ⊆ J.erase i, g (insert i A) = g A + b i)
    (hv : ∃ i ∈ J, b i ≠ 0) :
    (J.powerset \ G).card = N ∧
      ∀ A ∈ J.powerset \ G, g A = -1 ∧ g (J \ A) = 1 := by
  classical
  obtain ⟨i, hi, hbi⟩ := hv
  let Z := J.powerset.filter fun A => g A = 0
  have hHZ : H ⊆ Z := fun A hA => mem_filter.mpr ⟨hH hA, zeros A hA⟩
  have split (A : Finset ι) (hA : A ⊆ J) :
      A = A.erase i ∨ A = insert i (A.erase i) := by
    by_cases hiA : i ∈ A
    · exact Or.inr (insert_erase hiA).symm
    · exact Or.inl (erase_eq_of_notMem hiA).symm
  have eraseSub (A : Finset ι) (hA : A ⊆ J) : A.erase i ⊆ J.erase i :=
    fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1, hA (mem_erase.mp hj).2⟩
  have inj : Set.InjOn (fun A : Finset ι => A.erase i) (Z : Set (Finset ι)) := by
    intro A hA B hB he
    change A.erase i = B.erase i at he
    have ha := mem_filter.mp (show A ∈ Z from hA)
    have hb := mem_filter.mp (show B ∈ Z from hB)
    have hsa := mem_powerset.mp ha.1
    have hsb := mem_powerset.mp hb.1
    have st := step i hi _ (eraseSub A hsa)
    rcases split A hsa with ea | ea <;> rcases split B hsb with eb | eb
    · exact ea.trans (he.trans eb.symm)
    · have et := (congrArg (insert i) he).trans eb.symm
      rw [et, ← ea, ha.2, hb.2, zero_add] at st
      exact (hbi st.symm).elim
    · have et := he.trans eb.symm
      rw [← ea, et, ha.2, hb.2, zero_add] at st
      exact (hbi st.symm).elim
    · exact ea.trans ((congrArg (insert i) he).trans eb.symm)
  have him : Z.image (fun A => A.erase i) ⊆ (J.erase i).powerset := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
    exact mem_powerset.mpr (eraseSub B (mem_powerset.mp (mem_filter.mp hB).1))
  have hZi : (Z.image (fun A => A.erase i)).card = Z.card := card_image_of_injOn inj
  have hcardZ : Z.card = 2 * N := by
    have hl := card_le_card hHZ
    have hu := card_le_card him
    rw [hZi, hhalf i hi] at hu
    omega
  have himEq : Z.image (fun A => A.erase i) = (J.erase i).powerset :=
    eq_of_subset_of_card_le him (by rw [hZi, hcardZ, hhalf i hi])
  have two (A : Finset ι) (hA : A ⊆ J.erase i) : g A = 0 ∨ g A = -b i := by
    have hmem : A ∈ Z.image (fun B => B.erase i) := by
      rw [himEq]
      exact mem_powerset.mpr hA
    obtain ⟨B, hB, he⟩ := mem_image.mp hmem
    have hb := mem_filter.mp hB
    rcases split B (mem_powerset.mp hb.1) with e | e
    · exact Or.inl ((congrArg g (e.trans he)).symm.trans hb.2)
    · have hh := step i hi A hA
      rw [← he, ← e, hb.2, he] at hh
      exact Or.inr (by linear_combination -hh)
  have vals (A : Finset ι) (hA : A ⊆ J) : g A = 0 ∨ g A = b i ∨ g A = -b i := by
    rcases split A hA with e | e
    · rw [e]
      exact (two _ (eraseSub A hA)).imp_right fun h => Or.inr h
    · rw [e, step i hi _ (eraseSub A hA)]
      rcases two _ (eraseSub A hA) with hz | hz
      · exact Or.inr (Or.inl (by rw [hz, zero_add]))
      · exact Or.inl (by rw [hz, neg_add_cancel])
  let P := J.powerset.filter fun A => g A = b i
  let M := J.powerset.filter fun A => g A = -b i
  have hpm : b i ≠ -b i := by
    intro he
    exact (mul_ne_zero h₂ hbi) (by linear_combination he)
  have hmap : ∀ A ∈ P, J \ A ∈ M := by
    intro A hA
    obtain ⟨ha, hv⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, by rw [op A (mem_powerset.mp ha), hv]⟩
  have hmap' : ∀ A ∈ M, J \ A ∈ P := by
    intro A hA
    obtain ⟨ha, hv⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
      by rw [op A (mem_powerset.mp ha), hv, neg_neg]⟩
  have hopinj (T : Finset (Finset ι)) (ht : T ⊆ J.powerset) :
      Set.InjOn (fun A => J \ A) (T : Set (Finset ι)) := by
    intro A ha B hb e
    have ee := congrArg (fun C => J \ C) e
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (ht ha)),
      Finset.sdiff_sdiff_eq_self (mem_powerset.mp (ht hb))] using ee
  have hcPM : P.card = M.card :=
    le_antisymm (card_le_card_of_injOn _ hmap (hopinj P (filter_subset _ _)))
      (card_le_card_of_injOn _ hmap' (hopinj M (filter_subset _ _)))
  have dPM : Disjoint P M := by
    refine disjoint_left.mpr fun A ha hb => ?_
    exact hpm ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have dZ : Disjoint Z (P ∪ M) := by
    refine disjoint_left.mpr fun A ha hb => ?_
    rcases mem_union.mp hb with hb | hb
    · exact hbi ((mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2)
    · exact (neg_ne_zero.mpr hbi) ((mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2)
  have hparts : Z ∪ (P ∪ M) = J.powerset := by
    ext A
    constructor
    · intro hA
      rcases mem_union.mp hA with ha | ha
      · exact (mem_filter.mp ha).1
      · rcases mem_union.mp ha with ha | ha <;> exact (mem_filter.mp ha).1
    · intro hA
      rcases vals A (mem_powerset.mp hA) with h | h | h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hA, h⟩))
      · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hA, h⟩))))
      · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hA, h⟩))))
  have hcP : P.card = N := by
    have e := congrArg Finset.card hparts
    rw [card_union_of_disjoint dZ, card_union_of_disjoint dPM, hsize, hcardZ, ← hcPM] at e
    omega
  have hb₁ : b i = 1 ∨ -b i = 1 := by
    by_contra h
    push_neg at h
    have hs : P ∪ M ⊆ J.powerset \ G := by
      intro A ha
      rcases mem_union.mp ha with ha | ha
      · obtain ⟨hu, hg⟩ := mem_filter.mp ha
        exact mem_sdiff.mpr ⟨hu, fun hg' => (bits A hg').elim
          (fun he => hbi (hg.symm.trans he)) (fun he => h.1 (hg.symm.trans he))⟩
      · obtain ⟨hu, hg⟩ := mem_filter.mp ha
        exact mem_sdiff.mpr ⟨hu, fun hg' => (bits A hg').elim
          (fun he => (neg_ne_zero.mpr hbi) (hg.symm.trans he)) (fun he => h.2 (hg.symm.trans he))⟩
    have e := card_le_card hs
    rw [card_union_of_disjoint dPM, ← hcPM, hcP] at e
    have hpos : 0 < N := by
      have t := card_powerset J
      rw [hsize] at t
      have hp : 0 < 2 ^ J.card := by positivity
      omega
    omega
  have hnZ : ∀ A ∈ J.powerset, g A = -1 → A ∈ J.powerset \ G := by
    intro A ha he
    refine mem_sdiff.mpr ⟨ha, fun hh => ?_⟩
    rcases bits A hh with hh | hh
    · exact (neg_ne_zero.mpr one_ne_zero) (he.symm.trans hh)
    · exact h₂ (by have e := he.symm.trans hh; linear_combination -e)
  have hE : ∃ T : Finset (Finset ι), T.card = N ∧
      T ⊆ J.powerset \ G ∧ ∀ A ∈ T, g A = -1 := by
    rcases hb₁ with hb | hb
    · have hh : ∀ A ∈ M, g A = -1 := fun A ha => by rw [(mem_filter.mp ha).2, hb]
      exact ⟨M, hcPM.symm.trans hcP, fun A ha => hnZ A (mem_filter.mp ha).1 (hh A ha), hh⟩
    · have hh : ∀ A ∈ P, g A = -1 := fun A ha => by
        rw [(mem_filter.mp ha).2]
        linear_combination -hb
      exact ⟨P, hcP, fun A ha => hnZ A (mem_filter.mp ha).1 (hh A ha), hh⟩
  obtain ⟨T, hcT, ht, hnT⟩ := hE
  have he := eq_of_subset_of_card_le ht (hcT.symm ▸ hcE)
  rw [← he]
  exact ⟨hcT, fun A ha => ⟨hnT A ha, by
    rw [op A (mem_powerset.mp (mem_sdiff.mp (ht ha)).1), hnT A ha, neg_neg]⟩⟩

private def bit {F : Type*} [Zero F] [One F] (a : Fin 2) : F :=
  if a = 1 then 1 else 0

private lemma bit_cases {F : Type*} [Zero F] [One F] (a : Fin 2) :
    (bit a : F) = 0 ∨ (bit a : F) = 1 := by
  by_cases h : a = 1 <;> simp [bit, h]

private lemma pair_endpoint {F : Type*} [Field F]
    {u v m x y c : F} (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hc : c = 0 ∨ c = 1)
    (hm : u + v = m) (he : u * x + v * y = m * c) (hn : m ≠ 0) :
    x = c ∧ y = c := by
  rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact (hv (by linear_combination he)).elim
  · exact (hu (by linear_combination he)).elim
  · exact (hn (by linear_combination he - hm)).elim
  · exact (hn (by linear_combination -he)).elim
  · exact (hu (by linear_combination hm - he)).elim
  · exact (hv (by linear_combination hm - he)).elim
  · exact ⟨rfl, rfl⟩

private lemma pair_exception {F : Type*} [Field F]
    {u v m x y c : F} (h₂ : (2 : F) ≠ 0) (hn : m ≠ 0)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hc : c = 0 ∨ c = 1)
    (hm : u + v = m) (he : u * x + v * y = m * (3 * c - 1)) :
    (x = c ∧ u = 2 * m ∧ v = -m) ∨ (y = c ∧ v = 2 * m ∧ u = -m) := by
  have h₂m := mul_ne_zero h₂ hn
  rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hn (by linear_combination he)).elim
  · exact Or.inl ⟨rfl, by linear_combination hm - he, by linear_combination he⟩
  · exact Or.inr ⟨rfl, by linear_combination hm - he, by linear_combination he⟩
  · exact (h₂m (by linear_combination he - hm)).elim
  · exact (h₂m (by linear_combination -he)).elim
  · exact Or.inr ⟨rfl, by linear_combination he, by linear_combination hm - he⟩
  · exact Or.inl ⟨rfl, by linear_combination he, by linear_combination hm - he⟩
  · exact (hn (by linear_combination hm - he)).elim

private lemma weighted_mass [CommRing R] (S : Finset (Fin n → Fin 2))
    (w : (Fin n → Fin 2) → R) (J A : Finset (Fin n)) (j : Fin n) :
    mass S (fun x => w x * bit (x j)) J A =
      mass (S.filter fun x => x j = 1) w J A := by
  classical
  unfold mass
  calc
    ∑ x ∈ cell S J A, w x * bit (x j) =
        ∑ x ∈ cell S J A, (if x j = 1 then w x else 0) := by
      apply sum_congr rfl
      intro x hx
      by_cases h : x j = 1 <;> simp [bit, h]
    _ = ∑ x ∈ (cell S J A).filter (fun x => x j = 1), w x := by rw [sum_filter]
    _ = _ := by
      congr 1
      ext x
      simp only [cell, mem_filter]
      tauto

private lemma slice_moment [AddCommMonoid R] (S : Finset (Fin n → Fin 2))
    (w : (Fin n → Fin 2) → R) (K : Finset (Fin n)) (j : Fin n) :
    mass (S.filter fun x => x j = 1) w K ∅ = mass S w (insert j K) ∅ := by
  rw [mass_empty, mass_empty]
  congr 1
  ext x
  simp only [mem_filter, forall_mem_insert]
  tauto

private lemma slice_zero [AddCommGroup R] (S : Finset (Fin n → Fin 2))
    (w : (Fin n → Fin 2) → R) (K : Finset (Fin n)) (j : Fin n)
    (h₀ : mass S w K ∅ = 0) (h₁ : mass S w (insert j K) ∅ = 0) :
    mass (S.filter fun x => x j ≠ 1) w K ∅ = 0 := by
  have he := sum_filter_add_sum_filter_not
    (cell S K ∅) (fun x => x j = 1) w
  have hfilter (P : (Fin n → Fin 2) → Prop) [DecidablePred P] :
      (cell S K ∅).filter P = cell (S.filter P) K ∅ := by
    ext x
    simp only [cell, mem_filter]
    tauto
  rw [hfilter, hfilter] at he
  change mass (S.filter fun x => x j = 1) w K ∅ + _ = mass S w K ∅ at he
  rw [slice_moment, h₁, h₀, zero_add] at he
  exact he

end IntegerAntipodalRowsProof

open IntegerAntipodalRowsProof

theorem Conjectures.Collatz.IntegerAntipodalRows : (by
  classical
  exact (∀ (p d n : ℕ) (S : Finset (Fin n → Fin 2)) (w : (Fin n → Fin 2) → ZMod p),
      Nat.Prime p → 5 ≤ p → 1 ≤ d → S.Nonempty → S.card ≤ 5 * 2^(d-1) →
      (∀ x ∈ S, w x ≠ 0) →
      (∀ J : Finset (Fin n), J.card ≤ d →
        (∑ x ∈ S.filter (fun x => ∀ i ∈ J, x i = 1), w x) = 0) →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∀ i : Fin n,
        (∃ u ∈ S, ∃ v ∈ S, u i ≠ v i) → x i ≠ y i)) := by
  classical
  intro p d n S w hp hp5 hd hS hcard hw hm
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let F := ZMod p
  have htwo : (2 : F) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro hz
    have hh := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    omega
  have hthree : (3 : F) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    intro hz
    have hh := Nat.le_of_dvd (by decide : 0 < (3 : ℕ)) ((ZMod.natCast_eq_zero_iff 3 p).mp hz)
    omega
  have mom (K : Finset (Fin n)) (hk : K.card ≤ d) : mass S w K ∅ = 0 := by
    rw [mass_empty]
    exact hm K hk
  obtain ⟨J, hC, hmin⟩ := least_moment S w hS hw
  let C := mass S w J ∅
  let U := J.powerset
  let m := mass S w J
  let N := 2 ^ (d - 1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hpow : (2 : ℕ) ^ (d + 1) = 4 * N := by
    rw [show d + 1 = d - 1 + 2 by omega, pow_add]
    change N * 4 = 4 * N
    ac_rfl
  have hpow' : (2 : ℕ) ^ (d + 2) = 8 * N := by
    rw [show d + 2 = d + 1 + 1 by omega, pow_succ, hpow]
    omega
  have hc₁ : d + 1 ≤ J.card := by
    by_contra h
    exact hC (mom J (by omega))
  have hne (A : Finset (Fin n)) (hA : A ∈ U) : m A ≠ 0 := by
    change mass S w J A ≠ 0
    rw [alternating S w J (fun K _ => hmin K) A (mem_powerset.mp hA)]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hC
  have hcell (A : Finset (Fin n)) (hA : A ∈ U) : (cell S J A).Nonempty := by
    by_contra hn
    exact hne A hA (by simp [m, mass, not_nonempty_iff_eq_empty.mp hn])
  have hsum : ∑ A ∈ U, (cell S J A).card = S.card := card_cells S J
  have hUS : U.card ≤ S.card := by
    rw [← hsum, card_eq_sum_ones]
    exact sum_le_sum fun A hA => (hcell A hA).card_pos
  have hJ : J.card = d + 1 := by
    by_contra hh
    have hb := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show d + 2 ≤ J.card by omega)
    rw [hpow', ← card_powerset] at hb
    change 8 * N ≤ U.card at hb
    change S.card ≤ 5 * N at hcard
    omega
  have hU : U.card = 4 * N := by rw [show U.card = 2 ^ J.card from card_powerset J, hJ, hpow]
  have hhalf (i : Fin n) (hi : i ∈ J) : (J.erase i).powerset.card = 2 * N := by
    rw [card_powerset, card_erase_of_mem hi, hJ, show d + 1 - 1 = d - 1 + 1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  let G := U.filter fun A => (cell S J A).card = 1
  let E := U \ G
  let H := G.filter fun A => J \ A ∈ G
  have hGU : G ⊆ U := filter_subset _ _
  have hHU : H ⊆ U := (filter_subset _ _).trans hGU
  have hEU : E ⊆ U := sdiff_subset
  have hGE : E.card + G.card = U.card := card_sdiff_add_card_eq_card hGU
  have hextra (A : Finset (Fin n)) (hA : A ∈ U) :
      1 + (if A ∈ E then 1 else 0) ≤ (cell S J A).card := by
    by_cases he : A ∈ E
    · have hg := (mem_sdiff.mp he).2
      have h₀ := (hcell A hA).card_pos
      have h₁ : (cell S J A).card ≠ 1 := fun e => hg (mem_filter.mpr ⟨hA, e⟩)
      simp only [if_pos he]
      omega
    · simpa [he] using (hcell A hA).card_pos
  let count (A : Finset (Fin n)) : ℕ := 1 + if A ∈ E then 1 else 0
  have countSum : ∑ A ∈ U, count A = U.card + E.card := by
    have hfilter : U.filter (fun A => A ∈ E) = E := by
      rw [filter_mem_eq_inter, inter_eq_right.mpr hEU]
    calc
      ∑ A ∈ U, count A =
          (∑ _ ∈ U, 1) + ∑ A ∈ U, (if A ∈ E then 1 else 0) := by
        exact sum_add_distrib
      _ = U.card + E.card := by
        rw [← sum_filter, hfilter, ← card_eq_sum_ones, ← card_eq_sum_ones]
  have hSE : U.card + E.card ≤ S.card := by
    rw [← countSum, ← hsum]
    exact sum_le_sum hextra
  change S.card ≤ 5 * N at hcard
  have hE : E.card ≤ N := by omega
  have opp (A : Finset (Fin n)) : J \ A ∈ U := mem_powerset.mpr sdiff_subset
  have invo (A : Finset (Fin n)) (hA : A ∈ U) : J \ (J \ A) = A :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA)
  have hHG : H ⊆ G := filter_subset _ _
  have hH : 2 * N ≤ H.card := by
    have he := card_sdiff_add_card_eq_card hHG
    have hle : (G \ H).card ≤ E.card := by
      refine card_le_card_of_injOn (fun A => J \ A) (fun A hA => ?_) ?_
      · obtain ⟨ha, hh⟩ := mem_sdiff.mp (show A ∈ G \ H from hA)
        exact mem_sdiff.mpr ⟨opp A, fun hc => hh (mem_filter.mpr ⟨ha, hc⟩)⟩
      · intro A ha B hb heq
        have hh := congrArg (fun A => J \ A) heq
        simpa only [invo _ (hGU (mem_sdiff.mp ha).1), invo _ (hGU (mem_sdiff.mp hb).1)] using hh
    omega
  obtain ⟨A₀, hA₀⟩ : H.Nonempty := card_pos.mp (by omega)
  have good (A : Finset (Fin n)) (hA : A ∈ G) : ∃ x, cell S J A = {x} :=
    card_eq_one.mp (mem_filter.mp hA).2
  let v (j : Fin n) (x : Fin n → Fin 2) : F := w x * bit (x j)
  let a (j : Fin n) : F := mass S (v j) J ∅ / C
  let b (j i : Fin n) : F := -(mass S (v j) (J.erase i) ∅) / C
  let f (j : Fin n) (A : Finset (Fin n)) : F := a j + ∑ i ∈ A, b j i
  let ctr (j : Fin n) : F := 2 * a j + ∑ i ∈ J, b j i
  have avg (j : Fin n) (hj : j ∉ J) (A : Finset (Fin n)) (hA : A ∈ U) :
      mass S (v j) J A = m A * f j A := by
    have hl (K : Finset (Fin n)) (hK : K ⊆ J) (hk : K.card + 1 < J.card) :
        mass S (v j) K ∅ = 0 := by
      rw [show mass S (v j) K ∅ = mass (S.filter fun x => x j = 1) w K ∅
        from weighted_mass S w K ∅ j, slice_moment]
      exact mom _ (by rw [card_insert_of_notMem (fun h => hj (hK h))]; omega)
    change mass S (v j) J A = mass S w J A * f j A
    rw [affine_mass S (v j) J hl A (mem_powerset.mp hA),
      alternating S w J (fun K _ => hmin K) A (mem_powerset.mp hA)]
    dsimp only [f, a, b]
    rw [← sum_div, sum_neg_distrib, ← add_div]
    have hnC : C ≠ 0 := hC
    change _ = (-1 : F) ^ A.card * C * _
    rw [mul_assoc, mul_div_cancel₀ _ hnC] <;> simp only [sub_eq_add_neg]
  have step (j i : Fin n) (hi : i ∈ J) (A : Finset (Fin n)) (hA : A ⊆ J.erase i) :
      f j (insert i A) = f j A + b j i := by
    dsimp only [f]
    rw [sum_insert (fun he => (mem_erase.mp (hA he)).1 rfl)]
    ring
  have opposite (j : Fin n) (A : Finset (Fin n)) (hA : A ∈ U) :
      f j A + f j (J \ A) = ctr j := by
    dsimp only [f, ctr]
    have he := Finset.sum_sdiff (f := b j) (mem_powerset.mp hA)
    linear_combination he
  have goodVal (j : Fin n) (hj : j ∉ J) (A : Finset (Fin n)) (hA : A ∈ U)
      (x : Fin n → Fin 2) (hx : cell S J A = {x}) :
      f j A = bit (x j) := by
    have he := avg j hj A hA
    have hmx : m A = w x := by simp [m, mass, hx]
    have hnx : w x ≠ 0 := by simpa only [hmx] using hne A hA
    rw [hmx] at he
    change (∑ z ∈ cell S J A, v j z) = _ at he
    simp only [hx, sum_singleton, v] at he
    exact (mul_left_cancel₀ hnx he).symm
  have goodBits (j : Fin n) (hj : j ∉ J) (A : Finset (Fin n)) (hA : A ∈ G) :
      f j A = 0 ∨ f j A = 1 := by
    obtain ⟨x, hx⟩ := good A hA
    rw [goodVal j hj A (hGU hA) x hx]
    exact bit_cases _
  have centerBits (j : Fin n) (hj : j ∉ J) : ctr j = 0 ∨ ctr j = 1 ∨ ctr j = 2 := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hA₀
    have he := opposite j A₀ (hGU h₁)
    rcases goodBits j hj A₀ h₁ with e₁ | e₁ <;>
      rcases goodBits j hj _ h₂ with e₂ | e₂ <;> rw [e₁, e₂] at he
    · exact Or.inl (by simpa using he.symm)
    · exact Or.inr (Or.inl (by simpa using he.symm))
    · exact Or.inr (Or.inl (by simpa using he.symm))
    · exact Or.inr (Or.inr (by linear_combination -he))
  have constColumn (j : Fin n) (hj : j ∉ J) (hconst : ∀ i ∈ J, b j i = 0) :
      ∀ x ∈ S, ∀ y ∈ S, x j = y j := by
    have const (A : Finset (Fin n)) (hA : A ∈ U) : f j A = f j ∅ :=
      affine_const (f j) (b j) J J (Subset.rfl) (step j) hconst A (mem_powerset.mp hA)
    have hzeroone : f j ∅ = 0 ∨ f j ∅ = 1 := by
      rw [← const A₀ (hHU hA₀)]
      exact goodBits j hj A₀ (hHG hA₀)
    let T := S.filter fun x => (bit (x j) : F) = f j ∅
    let W := S.filter fun x => (bit (x j) : F) ≠ f j ∅
    have ht (A : Finset (Fin n)) (hA : A ∈ U) : (cell T J A).Nonempty := by
      by_contra h
      have allWrong (x : Fin n → Fin 2) (hx : x ∈ cell S J A) :
          (bit (x j) : F) ≠ f j ∅ := by
        intro he
        exact h ⟨x, by
          have h₁ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₁.1, he⟩, h₁.2⟩⟩
      have he := avg j hj A hA
      rw [const A hA] at he
      change (∑ x ∈ cell S J A, w x * bit (x j)) = m A * f j ∅ at he
      rcases hzeroone with h₀ | h₁
      · rw [h₀, mul_zero] at he
        apply hne A hA
        calc
          m A = ∑ x ∈ cell S J A, w x * bit (x j) := by
            apply sum_congr rfl
            intro x hx
            have hb := (bit_cases (F := F) (x j)).resolve_left (by simpa only [h₀] using allWrong x hx)
            simp [hb]
          _ = 0 := he
      · rw [h₁, mul_one] at he
        apply hne A hA
        rw [← he]
        apply sum_eq_zero
        intro x hx
        have hb := (bit_cases (F := F) (x j)).resolve_right (by simpa only [h₁] using allWrong x hx)
        simp [hb]
    have hT : U.card ≤ T.card := by
      rw [← card_cells T J]
      calc
        U.card = ∑ A ∈ U, 1 := card_eq_sum_ones _
        _ ≤ _ := sum_le_sum fun A hA => (ht A hA).card_pos
    have hTW : T.card + W.card = S.card :=
      card_filter_add_card_filter_not (s := S) (fun x => (bit (x j) : F) = f j ∅)
    have hW : ¬ W.Nonempty := by
      intro hWN
      have hWM (K : Finset (Fin n)) (hK : K.card < d) : mass W w K ∅ = 0 := by
        have hK' : (insert j K).card ≤ d := by
          by_cases hjK : j ∈ K
          · rw [insert_eq_of_mem hjK]
            omega
          · rw [card_insert_of_notMem hjK]
            omega
        rcases hzeroone with h₀ | h₁
        · have hW' : W = S.filter (fun x => x j = 1) := by
            ext x
            by_cases h : x j = 1 <;> simp [W, bit, h, h₀]
          rw [hW', slice_moment]
          exact mom _ hK'
        · have hW' : W = S.filter (fun x => x j ≠ 1) := by
            ext x
            by_cases h : x j = 1 <;> simp [W, bit, h, h₁]
          rw [hW']
          exact slice_zero S w K j (mom K (by omega)) (mom _ hK')
      have hlow := support_bound W w hWN (fun x hx => hw x (mem_filter.mp hx).1) d hWM
      rw [show d = d - 1 + 1 by omega, pow_succ] at hlow
      change N * 2 ≤ W.card at hlow
      omega
    intro x hx y hy
    have hvx : (bit (x j) : F) = f j ∅ := by
      by_contra he
      exact hW ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
    have hvy : (bit (y j) : F) = f j ∅ := by
      by_contra he
      exact hW ⟨y, mem_filter.mpr ⟨hy, he⟩⟩
    have he := hvx.trans hvy.symm
    have hb (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases hb (x j) with e₁ | e₁ <;> rcases hb (y j) with e₂ | e₂ <;>
      simp [e₁, e₂, bit] at he ⊢
  have shape (j : Fin n) (hj : j ∉ J) (hv : ∃ i ∈ J, b j i ≠ 0)
      (hc : ctr j ≠ 1) :
      ∃ c : F, (c = 0 ∨ c = 1) ∧ E.card = N ∧
        ∀ A ∈ E, f j A = 3 * c - 1 ∧ f j (J \ A) = 1 - c := by
    have shape₀ (g : Finset (Fin n) → F) (β : Fin n → F)
        (hg : ∀ A ∈ G, g A = 0 ∨ g A = 1)
        (ho : ∀ A ⊆ J, g (J \ A) = -g A)
        (hs : ∀ i ∈ J, ∀ A ⊆ J.erase i, g (insert i A) = g A + β i)
        (hv' : ∃ i ∈ J, β i ≠ 0) :
        E.card = N ∧ ∀ A ∈ E, g A = -1 ∧ g (J \ A) = 1 := by
      apply affine_shape J G H N g β htwo hU hhalf hGU hHU hH hE hg _ ho hs hv'
      intro A hA
      obtain ⟨h₀, h₁⟩ := mem_filter.mp hA
      have ee := ho A (mem_powerset.mp (hGU h₀))
      rcases hg A h₀ with h | h
      · exact h
      · rcases hg (J \ A) h₁ with e | e <;> rw [h, e] at ee
        · exact (one_ne_zero (by linear_combination ee : (1 : F) = 0)).elim
        · exact (htwo (by linear_combination ee)).elim
    rcases centerBits j hj with he | he | he
    · have ho (A : Finset (Fin n)) (hA : A ⊆ J) : f j (J \ A) = -f j A := by
        have hh := opposite j A (mem_powerset.mpr hA)
        rw [he] at hh
        linear_combination hh
      obtain ⟨hce, hval⟩ := shape₀ (f j) (b j) (goodBits j hj) ho (step j) hv
      exact ⟨0, Or.inl rfl, hce, fun A hA => by simpa using hval A hA⟩
    · exact (hc he).elim
    · have hg (A : Finset (Fin n)) (hA : A ∈ G) :
          1 - f j A = 0 ∨ 1 - f j A = 1 := by
        rcases goodBits j hj A hA with e | e <;> simp [e]
      have ho (A : Finset (Fin n)) (hA : A ⊆ J) :
          1 - f j (J \ A) = -(1 - f j A) := by
        have hh := opposite j A (mem_powerset.mpr hA)
        rw [he] at hh
        linear_combination -hh
      have hs (i : Fin n) (hi : i ∈ J) (A : Finset (Fin n)) (hA : A ⊆ J.erase i) :
          1 - f j (insert i A) = 1 - f j A + -b j i := by
        rw [step j i hi A hA]
        ring
      obtain ⟨i, hi, hbi⟩ := hv
      obtain ⟨hce, hval⟩ := shape₀ (fun A => 1 - f j A) (fun i => -b j i)
        hg ho hs ⟨i, hi, neg_ne_zero.mpr hbi⟩
      refine ⟨1, Or.inr rfl, hce, fun A hA => ?_⟩
      obtain ⟨h₀, h₁⟩ := hval A hA
      exact ⟨by linear_combination -h₀, by linear_combination -h₁⟩
  have cardTwo (hce : E.card = N) (A : Finset (Fin n)) (hA : A ∈ E) :
      (cell S J A).card = 2 := by
    have hAU := hEU hA
    have he := sum_erase_add U count hAU
    have hm' := sum_erase_add U (fun B => (cell S J B).card) hAU
    have hl : ∑ B ∈ U.erase A, count B ≤ ∑ B ∈ U.erase A, (cell S J B).card :=
      sum_le_sum fun B hb => hextra B (mem_erase.mp hb).2
    rw [countSum] at he
    rw [hsum] at hm'
    have hcnt : count A = 2 := by simp [count, hA]
    rw [hcnt] at he
    have hh := hextra A hAU
    rw [if_pos hA] at hh
    omega
  have projOpp (A : Finset (Fin n)) (hA : A ∈ U) (x y : Fin n → Fin 2)
      (hx : x ∈ cell S J A) (hy : y ∈ cell S J (J \ A)) :
      ∀ i ∈ J, x i ≠ y i := by
    intro i hi he
    have h₀ := ((cell_test S J A x (mem_powerset.mp hA)).mp hx).2 i hi
    have h₁ := ((cell_test S J (J \ A) y sdiff_subset).mp hy).2 i hi
    rw [he] at h₀
    have hz : i ∈ A ↔ i ∉ A := by
      simpa [hi] using h₀.symm.trans h₁
    exact (em (i ∈ A)).elim (fun hh => hz.mp hh hh) (fun hh => hh (hz.mpr hh))
  have jNonempty : J.Nonempty := card_pos.mp (by omega)
  have rowMem (A : Finset (Fin n)) (x : Fin n → Fin 2) (hx : x ∈ cell S J A) :
      x ∈ S := (mem_filter.mp hx).1
  have fromSingle (A : Finset (Fin n)) (x : Fin n → Fin 2) (e : cell S J A = {x}) :
      x ∈ cell S J A := by simp [e]
  have twoAvg (j : Fin n) (hj : j ∉ J) (A : Finset (Fin n)) (hA : A ∈ U)
      (x z : Fin n → Fin 2) (hxz : x ≠ z) (e : cell S J A = {x, z}) :
      w x + w z = m A ∧ w x * bit (x j) + w z * bit (z j) = m A * f j A := by
    have hm' : m A = w x + w z := by
      change (∑ t ∈ cell S J A, w t) = _
      rw [e, sum_insert (by simpa using hxz), sum_singleton]
    have he := avg j hj A hA
    change (∑ t ∈ cell S J A, v j t) = _ at he
    rw [e, sum_insert (by simpa using hxz), sum_singleton] at he
    exact ⟨hm'.symm, he⟩
  by_cases special : ∃ j ∉ J, (∃ i ∈ J, b j i ≠ 0) ∧ ctr j ≠ 1
  · obtain ⟨j, hj, hvj, hcj⟩ := special
    obtain ⟨c, hcb, hce, hshape⟩ := shape j hj hvj hcj
    obtain ⟨A, hA⟩ : E.Nonempty := card_pos.mp (by omega)
    have hAU := hEU hA
    have hoG : J \ A ∈ G := by
      by_contra hn
      have hh : J \ A ∈ E := mem_sdiff.mpr ⟨opp A, hn⟩
      obtain ⟨_, h₁⟩ := hshape A hA
      obtain ⟨h₂, _⟩ := hshape (J \ A) hh
      have he := h₁.symm.trans h₂
      rcases hcb with h | h <;> rw [h] at he
      · exact htwo (by linear_combination he)
      · exact htwo (by linear_combination -he)
    obtain ⟨y, hy⟩ := good (J \ A) hoG
    have hyc := fromSingle _ y hy
    obtain ⟨x₁, x₂, hx₁₂, he⟩ := card_eq_two.mp (cardTwo hce A hA)
    have hpairs := twoAvg j hj A hAU x₁ x₂ hx₁₂ he
    have pick := pair_exception htwo (hne A hAU) (bit_cases (F := F) (x₁ j))
      (bit_cases (F := F) (x₂ j)) hcb hpairs.1 (by rw [← (hshape A hA).1]; exact hpairs.2)
    have ordered : ∃ x z, x ≠ z ∧ cell S J A = {x, z} ∧
        w x = 2 * m A ∧ w z = -m A := by
      rcases pick with ⟨_, h₁, h₂⟩ | ⟨_, h₁, h₂⟩
      · exact ⟨x₁, x₂, hx₁₂, he, h₁, h₂⟩
      · exact ⟨x₂, x₁, hx₁₂.symm, he.trans (pair_comm _ _), h₁, h₂⟩
    obtain ⟨x, z, hxz, hxze, hwx, hwz⟩ := ordered
    have hxc : x ∈ cell S J A := by simp [hxze]
    have hzc : z ∈ cell S J A := by simp [hxze]
    refine ⟨x, rowMem _ _ hxc, y, rowMem _ _ hyc, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := jNonempty
      exact fun e => projOpp A hAU x y hxc hyc i hi (congrFun e i)
    · intro i hvar
      by_cases hi : i ∈ J
      · exact projOpp A hAU x y hxc hyc i hi
      by_cases hv : ∃ k ∈ J, b i k ≠ 0
      · have hp := twoAvg i hi A hAU x z hxz hxze
        have hybit := goodVal i hi (J \ A) (opp A) y hy
        by_cases hc : ctr i = 1
        · have hcom : f i A = 1 - (bit (y i) : F) := by
            have hh := opposite i A hAU
            rw [hc, hybit] at hh
            linear_combination hh
          have hbit : (1 - (bit (y i) : F) = 0) ∨ (1 - (bit (y i) : F) = 1) := by
            rcases bit_cases (F := F) (y i) with h | h <;> simp [h]
          have hpair := pair_endpoint (hw x (rowMem _ _ hxc)) (hw z (rowMem _ _ hzc))
            (bit_cases (F := F) (x i)) (bit_cases (F := F) (z i)) hbit hp.1
            (by simpa only [hcom] using hp.2) (hne A hAU)
          intro ee
          have hbad := hpair.1
          rw [ee] at hbad
          rcases bit_cases (F := F) (y i) with h | h <;> rw [h] at hbad
          · exact (one_ne_zero (by linear_combination -hbad : (1 : F) = 0))
          · exact (one_ne_zero (by linear_combination hbad : (1 : F) = 0))
        · obtain ⟨c', hbc', _, hvals⟩ := shape i hi hv hc
          obtain ⟨hval, hopp⟩ := hvals A hA
          have hpick := pair_exception htwo (hne A hAU) (bit_cases (F := F) (x i))
            (bit_cases (F := F) (z i)) hbc' hp.1 (by simpa only [hval] using hp.2)
          have hwi : (bit (x i) : F) = c' := by
            rcases hpick with h | ⟨_, _, hh⟩
            · exact h.1
            · exact ((mul_ne_zero hthree (hne A hAU)) (by linear_combination hh - hwx)).elim
          intro ee
          have hb := hybit.symm.trans hopp
          rw [ee, hb] at hwi
          rcases hbc' with h | h <;> rw [h] at hwi
          · exact one_ne_zero (by linear_combination hwi)
          · exact one_ne_zero (by linear_combination -hwi)
      · push_neg at hv
        obtain ⟨u, hu, t, ht, hne'⟩ := hvar
        exact (hne' (constColumn i hi hv u hu t ht)).elim
  · obtain ⟨h₀, h₁⟩ := mem_filter.mp hA₀
    obtain ⟨x, hx⟩ := good A₀ h₀
    obtain ⟨y, hy⟩ := good (J \ A₀) h₁
    have hxc := fromSingle _ x hx
    have hyc := fromSingle _ y hy
    have hAU := hHU hA₀
    refine ⟨x, rowMem _ _ hxc, y, rowMem _ _ hyc, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := jNonempty
      exact fun e => projOpp A₀ hAU x y hxc hyc i hi (congrFun e i)
    · intro i hvar
      by_cases hi : i ∈ J
      · exact projOpp A₀ hAU x y hxc hyc i hi
      by_cases hv : ∃ k ∈ J, b i k ≠ 0
      · have hc : ctr i = 1 := by
          by_contra hn
          exact special ⟨i, hi, hv, hn⟩
        have he := opposite i A₀ hAU
        rw [hc, goodVal i hi _ hAU x hx, goodVal i hi _ (opp A₀) y hy] at he
        intro ee
        rw [ee] at he
        rcases bit_cases (F := F) (y i) with h | h <;> rw [h] at he
        · exact one_ne_zero (by linear_combination -he)
        · exact one_ne_zero (by linear_combination he)
      · push_neg at hv
        obtain ⟨u, hu, t, ht, hne'⟩ := hvar
        exact (hne' (constColumn i hi hv u hu t ht)).elim
