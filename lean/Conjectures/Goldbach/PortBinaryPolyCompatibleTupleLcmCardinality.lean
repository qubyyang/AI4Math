import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open scoped BigOperators
open Finset Polynomial UniqueFactorizationMonoid

namespace PortBinaryPolyCompatibleTupleLcmCardinality

private abbrev BinaryPoly := Polynomial (ZMod 2)

private noncomputable def pairs {ι : Type*} [LinearOrder ι] (s : Finset ι) :
    Finset (ι × ι) :=
  (s ×ˢ s).filter (fun p => p.1 < p.2)

/-- Charge each summand other than a maximum to its pair with that maximum. -/
private theorem sum_le_sup_add_pairs {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (v : ι → ℕ) :
    ∑ i ∈ s, v i ≤ s.sup v + ∑ p ∈ pairs s, min (v p.1) (v p.2) := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [pairs]
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup s hs v
  let pair : ι → ι × ι := fun i => if i < m then (i, m) else (m, i)
  have member : ∀ i ∈ s.erase m, pair i ∈ pairs s := by
    intro i hi
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [pairs, pair, hlt, hi, hm]
    · simp [pairs, pair, hgt.not_gt, hgt, hi, hm]
  have inj : ∀ i ∈ s.erase m, ∀ j ∈ s.erase m, pair i = pair j → i = j := by
    intro i hi j hj hij
    by_cases hi' : i < m <;> by_cases hj' : j < m
    · exact congrArg Prod.fst (by simpa only [pair, ite_eq_left hi', ite_eq_left hj'] using hij)
    · have he : i = m := congrArg Prod.fst (by simpa only [pair, ite_eq_left hi', ite_eq_right hj'] using hij)
      exact (hi'.ne he).elim
    · have he : m = j := congrArg Prod.fst (by simpa only [pair, ite_eq_right hi', ite_eq_left hj'] using hij)
      exact (hj'.ne he.symm).elim
    · exact congrArg Prod.snd (by simpa only [pair, ite_eq_right hi', ite_eq_right hj'] using hij)
  have charge : ∑ i ∈ s.erase m, v i ≤ ∑ p ∈ pairs s, min (v p.1) (v p.2) := calc
    _ = ∑ i ∈ s.erase m, min (v (pair i).1) (v (pair i).2) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : v i ≤ v m := hmax ▸ Finset.le_sup (f := v) (Finset.mem_of_mem_erase hi)
      by_cases hlt : i < m <;> simp [pair, hlt, min_eq_left hle, min_eq_right hle]
    _ = ∑ p ∈ (s.erase m).image pair, min (v p.1) (v p.2) :=
      (Finset.sum_image (f := fun p => min (v p.1) (v p.2)) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (by simpa only [Finset.image_subset_iff] using member)
  rw [← Finset.sum_erase_add _ _ hm, hmax]
  omega

private theorem degree_eq_sum_count (f : BinaryPoly) :
    f.natDegree = by
      classical
      exact ∑ P ∈ (normalizedFactors f).toFinset,
        (normalizedFactors f).count P * P.natDegree := by
  classical
  rw [← Polynomial.sum_natDegree_normalizedFactors f, Finset.sum_multiset_map_count]
  simp

private theorem sum_count_eq_degree_of_subset (f : BinaryPoly) (S : Finset BinaryPoly)
    (hS : (normalizedFactors f).toFinset ⊆ S) :
    (by
      classical
      exact ∑ P ∈ S, (normalizedFactors f).count P * P.natDegree) = f.natDegree := by
  classical
  rw [degree_eq_sum_count f]
  symm
  refine Finset.sum_subset hS fun P _ hP => ?_
  rw [Multiset.count_eq_zero.mpr (fun hp => hP (Multiset.mem_toFinset.mpr hp)), zero_mul]

private theorem sum_count_le_degree (f : BinaryPoly) (S : Finset BinaryPoly) :
    (by
      classical
      exact ∑ P ∈ S, (normalizedFactors f).count P * P.natDegree) ≤ f.natDegree := by
  classical
  rw [← sum_count_eq_degree_of_subset f (S ∪ (normalizedFactors f).toFinset)
    Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset Finset.subset_union_left

private theorem pow_dvd_iff_le_count {P f : BinaryPoly} (hP : Irreducible P)
    (hPn : normalize P = P) (hf : f ≠ 0) (n : ℕ) :
    P ^ n ∣ f ↔ (by classical exact n ≤ (normalizedFactors f).count P) := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hP.ne_zero) hf,
    normalizedFactors_of_irreducible_pow hP, hPn, Multiset.le_iff_count]
  constructor
  · intro h
    simpa only [Multiset.count_replicate_self] using h P
  · intro h Q
    by_cases hQP : Q = P
    · subst Q
      simpa only [Multiset.count_replicate_self] using h
    · simp [Multiset.count_replicate, Ne.symm hQP]

private theorem twice_min_count_le {a b x y r P : BinaryPoly}
    (ha : a ≠ 0) (hb : b ≠ 0) (hxy : x + y ≠ 0)
    (hax : a ^ 2 ∣ r + x) (hby : b ^ 2 ∣ r + y) :
    (by
      classical
      exact 2 * min ((normalizedFactors a).count P) ((normalizedFactors b).count P) ≤
        (normalizedFactors (x + y)).count P) := by
  classical
  let m := min ((normalizedFactors a).count P) ((normalizedFactors b).count P)
  change 2 * m ≤ _
  by_cases hm : m = 0
  · simp [hm]
  have hPa : P ∈ normalizedFactors a :=
    Multiset.count_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero hm) (min_le_left _ _))
  have hP := irreducible_of_normalized_factor P hPa
  have hn := normalize_normalized_factor P hPa
  have da := (pow_dvd_iff_le_count hP hn ha m).2 (min_le_left _ _)
  have db := (pow_dvd_iff_le_count hP hn hb m).2 (min_le_right _ _)
  have dx : P ^ (2 * m) ∣ r + x := by
    rw [Nat.mul_comm, pow_mul]
    exact (pow_dvd_pow_of_dvd da 2).trans hax
  have dy : P ^ (2 * m) ∣ r + y := by
    rw [Nat.mul_comm, pow_mul]
    exact (pow_dvd_pow_of_dvd db 2).trans hby
  have hsum : (r + x) + (r + y) = x + y := by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
  exact (pow_dvd_iff_le_count hP hn hxy _).1 (hsum ▸ dvd_add dx dy)

private theorem pair_degree_bound {a b x y r : BinaryPoly} (ha : a ≠ 0) (hb : b ≠ 0)
    (hxy : x + y ≠ 0) (hax : a ^ 2 ∣ r + x) (hby : b ^ 2 ∣ r + y)
    (S : Finset BinaryPoly) :
    (by
      classical
      exact ∑ P ∈ S, min ((normalizedFactors a).count P) ((normalizedFactors b).count P) *
        P.natDegree) ≤ (x + y).natDegree / 2 := by
  classical
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  rw [Nat.mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun P _ => ?_).trans (sum_count_le_degree (x + y) S)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (twice_min_count_le ha hb hxy hax hby)

private theorem tuple_degree_bound {L : ℕ} {h : Fin L → BinaryPoly}
    (hh : Function.Injective h) {d : Fin L → BinaryPoly} (hd : ∀ i, (d i).Monic)
    {r : BinaryPoly} (hr : ∀ i, (d i) ^ 2 ∣ r + h i) :
    (∑ i, (d i).natDegree) ≤ (by
      classical
      exact
        (∏ P ∈ (Finset.univ : Finset (Fin L)).biUnion
          (fun i => (normalizedFactors (d i)).toFinset),
          P ^ ((Finset.univ : Finset (Fin L)).sup
            (fun i => (normalizedFactors (d i)).count P))).natDegree +
        ∑ p ∈ pairs (Finset.univ : Finset (Fin L)), (h p.1 + h p.2).natDegree / 2) := by
  classical
  let I : Finset (Fin L) := Finset.univ
  let S := I.biUnion (fun i => (normalizedFactors (d i)).toFinset)
  let v (i : Fin L) (P : BinaryPoly) := (normalizedFactors (d i)).count P
  have hdeg (i : Fin L) : (d i).natDegree = ∑ P ∈ S, v i P * P.natDegree :=
    (sum_count_eq_degree_of_subset (d i) S
      (fun P hP => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hP⟩)).symm
  have hprod : (∏ P ∈ S, P ^ I.sup (fun i => v i P)).natDegree =
      ∑ P ∈ S, I.sup (fun i => v i P) * P.natDegree := by
    rw [Polynomial.natDegree_prod]
    · simp only [Polynomial.natDegree_pow]
    · intro P hP
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hP
      exact pow_ne_zero _ (ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hi))
  change (∑ i ∈ I, (d i).natDegree) ≤
    (∏ P ∈ S, P ^ I.sup (fun i => v i P)).natDegree +
      ∑ p ∈ pairs I, (h p.1 + h p.2).natDegree / 2
  simp_rw [hdeg]
  rw [hprod, Finset.sum_comm (s := I) (t := S)]
  calc
    _ = ∑ P ∈ S, (∑ i ∈ I, v i P) * P.natDegree := by simp only [Finset.sum_mul]
    _ ≤ ∑ P ∈ S,
        (I.sup (fun i => v i P) + ∑ p ∈ pairs I, min (v p.1 P) (v p.2 P)) *
          P.natDegree :=
      Finset.sum_le_sum fun P _ => Nat.mul_le_mul_right _ (sum_le_sup_add_pairs I _)
    _ = (∑ P ∈ S, I.sup (fun i => v i P) * P.natDegree) +
        ∑ p ∈ pairs I, ∑ P ∈ S, min (v p.1 P) (v p.2 P) * P.natDegree := by
      simp_rw [Nat.add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      exact Finset.sum_comm
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum fun p hp => by
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : h p.1 + h p.2 ≠ 0 := fun he => hlt.ne (hh (CharTwo.add_eq_zero.mp he))
      exact pair_degree_bound (hd p.1).ne_zero (hd p.2).ne_zero hne (hr p.1) (hr p.2) S) _

/-- A degree profile and the coefficients below the leading terms encode the tuple. -/
private theorem card_le_of_degree_sum {L N : ℕ} {T : Type*} (d : T → Fin L → BinaryPoly)
    (hinj : Function.Injective d) (hm : ∀ t i, (d t i).Monic)
    (hdeg : ∀ t, ∑ i, (d t i).natDegree ≤ N) :
    Nat.card T ≤ (N + 1) ^ L * 2 ^ N := by
  classical
  let Profile := {a : Fin L → Fin (N + 1) // ∑ i, (a i : ℕ) ≤ N}
  let : Fintype Profile := Fintype.ofFinite _
  let Bits (a : Profile) := (i : Fin L) → Fin (a.1 i : ℕ) → ZMod 2
  let (a : Profile) : Fintype (Bits a) := by unfold Bits; infer_instance
  let profile (t : T) : Profile :=
    ⟨fun i => ⟨(d t i).natDegree, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ => Nat.zero_le (d t j).natDegree) (Finset.mem_univ i)).trans
        (hdeg t))⟩, hdeg t⟩
  let encode (t : T) : Sigma Bits := ⟨profile t, fun i j => (d t i).coeff j⟩
  have hencode : Function.Injective encode := by
    intro t u he
    change (⟨profile t, _⟩ : Sigma Bits) = ⟨profile u, _⟩ at he
    have hp := Sigma.mk.inj_iff.mp he
    apply hinj
    funext i
    have hdi : (d t i).natDegree = (d u i).natDegree :=
      congrArg (fun a : Profile => (a.1 i : ℕ)) hp.1
    ext n
    rcases lt_trichotomy n (d t i).natDegree with hn | hn | hn
    · have coeff_eq (a b : Profile) (f : Bits a) (g : Bits b)
          (hab : a = b) (hfg : HEq f g) (ht : n < (a.1 i : ℕ))
          (hu : n < (b.1 i : ℕ)) : f i ⟨n, ht⟩ = g i ⟨n, hu⟩ := by
        subst b
        cases hfg
        rfl
      exact coeff_eq _ _ _ _ hp.1 hp.2 hn (show n < (d u i).natDegree from hdi ▸ hn)
    · rw [hn, (hm t i).coeff_natDegree, hdi, (hm u i).coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt hn, coeff_eq_zero_of_natDegree_lt (hdi ▸ hn)]
  have profile_card : Fintype.card Profile ≤ (N + 1) ^ L := by
    simpa [Fintype.card_fun] using
      (Fintype.card_le_of_injective (fun a : Profile => a.1) Subtype.val_injective)
  have bits_card (a : Profile) : Fintype.card (Bits a) ≤ 2 ^ N := by
    have heq : Fintype.card (Bits a) = 2 ^ (∑ i, (a.1 i : ℕ)) := by
      unfold Bits
      rw [Fintype.card_pi]
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Finset.prod_pow_eq_pow_sum]
    rw [heq]
    exact Nat.pow_le_pow_right (by decide) a.2
  calc
    Nat.card T ≤ Nat.card (Sigma Bits) := Nat.card_le_card_of_injective encode hencode
    _ = ∑ a : Profile, Fintype.card (Bits a) := by rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ ≤ ∑ _a : Profile, 2 ^ N := Finset.sum_le_sum fun a _ => bits_card a
    _ = Fintype.card Profile * 2 ^ N := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ profile_card

end PortBinaryPolyCompatibleTupleLcmCardinality

open PortBinaryPolyCompatibleTupleLcmCardinality in
theorem Conjectures.Goldbach.PortBinaryPolyCompatibleTupleLcmCardinality : (by
  classical
  exact
    ∀ (L : ℕ) (h : Fin L → Polynomial (ZMod 2)), Function.Injective h → ∀ k : ℕ,
      let indices : Finset (Fin L) := Finset.univ
      let support := fun f : Polynomial (ZMod 2) => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
      let mult := fun f P : Polynomial (ZMod 2) => (UniqueFactorizationMonoid.normalizedFactors f).count P
      let tupleLcm := fun d : Fin L → Polynomial (ZMod 2) =>
        ∏ P ∈ indices.biUnion (fun i => support (d i)), P ^ (indices.sup (fun i => mult (d i) P))
      let B := ∑ p ∈ (indices ×ˢ indices).filter (fun p => p.1 < p.2),
        (h p.1 + h p.2).natDegree / 2
      Nat.card {d : Fin L → Polynomial (ZMod 2) //
        ((∀ i, (d i).Monic) ∧ ∃ r : Polynomial (ZMod 2), ∀ i, (d i) ^ 2 ∣ r + h i) ∧
          (tupleLcm d).natDegree = k} ≤
        (k + B + 1) ^ L * 2 ^ (k + B)) := by
  classical
  intro L h hh k
  dsimp only
  refine card_le_of_degree_sum Subtype.val Subtype.val_injective
    (fun t => t.property.1.1) ?_
  intro t
  obtain ⟨r, hr⟩ := t.property.1.2
  have hbound := tuple_degree_bound hh t.property.1.1 hr
  rw [t.property.2] at hbound
  exact hbound
