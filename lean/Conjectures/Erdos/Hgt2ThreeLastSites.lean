import Mathlib

namespace ThreeLastSites

open Finset

variable {n : ℕ}

private def topAt (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ w ∈ S, π w ≤ π v

private noncomputable def events (P : Equiv.Perm (Fin n) → Prop) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact univ.filter P

private theorem in_events {P : Equiv.Perm (Fin n) → Prop} {π} :
    π ∈ events P ↔ P π := by
  classical
  simp [events]

private noncomputable def total (P : Equiv.Perm (Fin n) → Prop) : ℝ :=
  (events P).card

-- Move one rank to another, keeping the remaining ranks in their original order.
private theorem moveRank (T : Finset (Fin n)) (a b : Fin n) (ha : a ∈ T) (hb : b ∈ T) :
    ∃ e : Equiv.Perm (Fin n), e a = b ∧ (∀ u ∈ T, e u ∈ T) ∧
      ∀ u ∈ T, u ≠ a → ∀ v ∈ T, v ≠ a → u ≤ v → e u ≤ e v := by
  classical
  let A : T := ⟨a, ha⟩
  let B : T := ⟨b, hb⟩
  have sz (c : T) : Fintype.card {u : T // ¬ u = c} = Fintype.card T - 1 := by
    rw [Fintype.card_subtype_compl (fun u : T => u = c), Fintype.card_subtype_eq]
  let i := (Fintype.orderIsoFinOfCardEq _ (sz A)).symm.trans
    (Fintype.orderIsoFinOfCardEq _ (sz B))
  let f : Equiv.Perm T := Equiv.extendSubtype (p := fun u : T => ¬ u = A)
    (q := fun u : T => ¬ u = B) i.toEquiv
  have hf : f A = B := by
    exact Classical.byContradiction
      (Equiv.extendSubtype_not_mem (p := fun u : T => ¬ u = A)
        (q := fun u : T => ¬ u = B) i.toEquiv A (not_not.mpr rfl))
  let e := Equiv.Perm.ofSubtype (p := fun u => u ∈ T) f
  have he (u : Fin n) (hu : u ∈ T) : e u = (f ⟨u, hu⟩).val :=
    Equiv.Perm.ofSubtype_apply_of_mem f hu
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [he a ha]
    exact congrArg Subtype.val hf
  · intro u hu
    rw [he u hu]
    exact (f ⟨u, hu⟩).property
  · intro u hu hua v hv hva huv
    have hu' : (⟨u, hu⟩ : T) ≠ A := fun h => hua (congrArg Subtype.val h)
    have hv' : (⟨v, hv⟩ : T) ≠ A := fun h => hva (congrArg Subtype.val h)
    rw [he u hu, he v hv]
    change f ⟨u, hu⟩ ≤ f ⟨v, hv⟩
    have h (w : T) (hw : w ≠ A) : f w = (i ⟨w, hw⟩).val :=
      Equiv.extendSubtype_apply_of_mem (p := fun u : T => ¬ u = A)
        (q := fun u : T => ¬ u = B) i.toEquiv w hw
    rw [h _ hu', h _ hv']
    exact i.monotone (show (⟨⟨u, hu⟩, hu'⟩ : {w : T // ¬ w = A}) ≤
      ⟨⟨v, hv⟩, hv'⟩ from huv)

private def Preserves (S : Finset (Fin n)) (x : Fin n)
    (π ρ : Equiv.Perm (Fin n)) : Prop :=
  ∀ u ∈ S, u ≠ x → ∀ v ∈ S, v ≠ x → π u ≤ π v → ρ u ≤ ρ v

private theorem keepTop {S R : Finset (Fin n)} {x y : Fin n}
    {π ρ : Equiv.Perm (Fin n)} (h : Preserves S x π ρ)
    (sub : R ⊆ S) (hx : x ∉ R) (hy : y ∈ R) (ht : topAt π R y) : topAt ρ R y := by
  intro w hw
  exact h w (sub hw) (ne_of_mem_of_not_mem hw hx) y (sub hy)
    (ne_of_mem_of_not_mem hy hx) (ht w hw)

private theorem uniform (S : Finset (Fin n)) (x : Fin n) (hx : x ∈ S)
    (P : Equiv.Perm (Fin n) → Prop)
    (stable : ∀ π ρ, Preserves S x π ρ → P π → P ρ) :
    total (fun π => topAt π S x ∧ P π) * S.card = total P := by
  classical
  let F := fun π : Equiv.Perm (Fin n) => S.image π
  let D := univ.image F
  let W := events (fun π => topAt π S x ∧ P π)
  have hd (π : Equiv.Perm (Fin n)) : F π ∈ D := mem_image_of_mem F (mem_univ π)
  have hc (π : Equiv.Perm (Fin n)) : (F π).card = S.card :=
    card_image_of_injective S π.injective
  have hm (π : Equiv.Perm (Fin n)) (w) (hw : w ∈ S) : π w ∈ F π :=
    mem_image_of_mem π hw
  have main : (events P).card = W.card * S.card := by
    rw [card_eq_sum_card_fiberwise (f := F) (t := D) (s := events P) (fun π _ => hd π),
      card_eq_sum_card_fiberwise (f := F) (t := D) (s := W) (fun π _ => hd π), sum_mul]
    apply sum_congr rfl
    intro T hT
    obtain ⟨σ, _, hσ⟩ := mem_image.mp hT
    have size : T.card = S.card := hσ ▸ hc σ
    have nonempty : T.Nonempty := ⟨σ x, hσ ▸ hm σ x hx⟩
    let m := T.max' nonempty
    have mm : m ∈ T := T.max'_mem nonempty
    let L := (events P).filter (fun π => F π = T)
    let K := fun a : Fin n => L.filter (fun π => π x = a)
    have rank (π : Equiv.Perm (Fin n)) (hπ : F π = T) (w) (hw : w ∈ S) :
        π w ∈ T := hπ ▸ hm π w hw
    have bound (a b : Fin n) (ha : a ∈ T) (hb : b ∈ T) : (K a).card ≤ (K b).card := by
      obtain ⟨e, he, heT, ho⟩ := moveRank T a b ha hb
      refine card_le_card_of_injOn (fun π : Equiv.Perm (Fin n) => π.trans e) ?_ ?_
      · intro π hπ
        obtain ⟨hl, hax⟩ := mem_filter.mp hπ
        obtain ⟨hp, ht⟩ := mem_filter.mp hl
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨in_events.mpr
          (stable π (π.trans e) ?_ (in_events.mp hp)), ?_⟩, ?_⟩
        · intro u hu hux v hv hvx huv
          exact ho _ (rank π ht u hu) (hax ▸ π.injective.ne hux)
            _ (rank π ht v hv) (hax ▸ π.injective.ne hvx) huv
        · apply eq_of_subset_of_card_le
          · intro t ht'
            obtain ⟨w, hw, rfl⟩ := mem_image.mp ht'
            exact heT _ (rank π ht w hw)
          · exact le_of_eq (size.trans (hc (π.trans e)).symm)
        · change e (π x) = b
          rw [hax, he]
      · intro π _ ρ _ h
        exact Equiv.ext fun w => e.injective (Equiv.congr_fun h w)
    have lastFiber : W.filter (fun π => F π = T) = K m := by
      ext π
      simp only [W, K, L, mem_filter, in_events]
      constructor
      · rintro ⟨⟨ht, hp⟩, hf⟩
        refine ⟨⟨hp, hf⟩, le_antisymm (T.le_max' _ (rank π hf x hx)) ?_⟩
        have hmem : m ∈ F π := hf.symm ▸ mm
        obtain ⟨w, hw, hw'⟩ := mem_image.mp hmem
        exact hw' ▸ ht w hw
      · rintro ⟨⟨hp, hf⟩, he⟩
        refine ⟨⟨?_, hp⟩, hf⟩
        intro w hw
        rw [he]
        exact T.le_max' _ (rank π hf w hw)
    rw [lastFiber, mul_comm, ← size]
    change L.card = T.card * (K m).card
    rw [card_eq_sum_card_fiberwise (s := L) (t := T) (f := fun π => π x)
      (fun π hπ => rank π (mem_filter.mp hπ).2 x hx)]
    apply sum_const_nat
    intro a ha
    exact le_antisymm (bound a m ha mm) (bound m a mm ha)
  unfold total
  exact_mod_cast main.symm

private theorem splitCount (P Q R : Equiv.Perm (Fin n) → Prop)
    (cover : ∀ π, P π ↔ Q π ∨ R π) (sep : ∀ π, Q π → R π → False) :
    total P = total Q + total R := by
  have he : events P = events Q ∪ events R := by
    ext π
    simp only [mem_union, in_events, cover]
  have hd : Disjoint (events Q) (events R) := by
    exact disjoint_left.mpr fun π hq hr => sep π (in_events.mp hq) (in_events.mp hr)
  unfold total
  rw [he, card_union_of_disjoint hd, Nat.cast_add]

private theorem uniqueTop {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) (h : x ≠ y) (tx : topAt π S x) (ty : topAt π S y) :
    False :=
  h (π.injective (le_antisymm (ty x hx) (tx y hy)))

private theorem singleCount (A : Finset (Fin n)) (x : Fin n) (hx : x ∈ A) :
    total (fun π => topAt π A x) = (n.factorial : ℝ) * (A.card : ℝ)⁻¹ := by
  have h := uniform A x hx (fun _ => True) (fun _ _ _ _ => trivial)
  have all : total (fun _ : Equiv.Perm (Fin n) => True) = (n.factorial : ℝ) := by
    classical
    simp [total, events, Fintype.card_perm]
  simp only [and_true, all] at h
  have pos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
  rw [← div_eq_mul_inv]
  exact (eq_div_iff pos.ne').mpr h

private theorem pairCount (A B : Finset (Fin n)) (x y : Fin n)
    (hx : x ∈ A) (hy : y ∈ B) (hxb : x ∉ B) (hya : y ∉ A) :
    total (fun π => topAt π A x ∧ topAt π B y) =
      (n.factorial : ℝ) * (((A.card : ℝ)⁻¹ + (B.card : ℝ)⁻¹) / (A ∪ B).card) := by
  let S := A ∪ B
  have sa : A ⊆ S := fun _ hw => mem_union_left B hw
  have sb : B ⊆ S := fun _ hw => mem_union_right A hw
  have ux := uniform S x (sa hx) (fun π => topAt π B y)
    (fun _ _ h => keepTop h sb hxb hy)
  have uy := uniform S y (sb hy) (fun π => topAt π A x)
    (fun _ _ h => keepTop h sa hya hx)
  have split := splitCount (fun π => topAt π A x ∧ topAt π B y)
    (fun π => topAt π S x ∧ topAt π B y) (fun π => topAt π S y ∧ topAt π A x)
    (by
      intro π
      constructor
      · rintro ⟨ta, tb⟩
        rcases le_total (π x) (π y) with h | h
        · right
          refine ⟨?_, ta⟩
          intro w hw
          exact (mem_union.mp hw).elim (fun ha => (ta w ha).trans h) (tb w)
        · left
          refine ⟨?_, tb⟩
          intro w hw
          exact (mem_union.mp hw).elim (ta w) (fun hb => (tb w hb).trans h)
      · rintro (⟨t, tb⟩ | ⟨t, ta⟩)
        · exact ⟨fun w hw => t w (sa hw), tb⟩
        · exact ⟨ta, fun w hw => t w (sb hw)⟩)
    (fun _ p q => uniqueTop (sa hx) (sb hy) (ne_of_mem_of_not_mem hx hya) p.1 q.1)
  have pos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨x, sa hx⟩
  rw [split, ← mul_div_assoc]
  apply (eq_div_iff pos.ne').mpr
  rw [add_mul, ux, uy, singleCount A x hx, singleCount B y hy, mul_add, add_comm]

private theorem tripleCount (A B C : Finset (Fin n)) (x y z : Fin n)
    (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C)
    (hxb : x ∉ B) (hxc : x ∉ C) (hya : y ∉ A) (hyc : y ∉ C)
    (hza : z ∉ A) (hzb : z ∉ B) :
    total (fun π => topAt π A x ∧ topAt π B y ∧ topAt π C z) * (A ∪ B ∪ C).card =
      total (fun π => topAt π A x ∧ topAt π B y) +
      total (fun π => topAt π A x ∧ topAt π C z) +
      total (fun π => topAt π B y ∧ topAt π C z) := by
  let S := A ∪ B ∪ C
  have sa : A ⊆ S := fun _ hw => mem_union_left C (mem_union_left B hw)
  have sb : B ⊆ S := fun _ hw => mem_union_left C (mem_union_right A hw)
  have sc : C ⊆ S := fun _ hw => mem_union_right _ hw
  let X := fun π => topAt π S x ∧ topAt π B y ∧ topAt π C z
  let Y := fun π => topAt π S y ∧ topAt π A x ∧ topAt π C z
  let Z := fun π => topAt π S z ∧ topAt π A x ∧ topAt π B y
  have ux : total X * S.card = total (fun π => topAt π B y ∧ topAt π C z) :=
    uniform S x (sa hx) _ fun _ _ h p =>
      ⟨keepTop h sb hxb hy p.1, keepTop h sc hxc hz p.2⟩
  have uy : total Y * S.card = total (fun π => topAt π A x ∧ topAt π C z) :=
    uniform S y (sb hy) _ fun _ _ h p =>
      ⟨keepTop h sa hya hx p.1, keepTop h sc hyc hz p.2⟩
  have uz : total Z * S.card = total (fun π => topAt π A x ∧ topAt π B y) :=
    uniform S z (sc hz) _ fun _ _ h p =>
      ⟨keepTop h sa hza hx p.1, keepTop h sb hzb hy p.2⟩
  have yz := splitCount (fun π => Y π ∨ Z π) Y Z (fun _ => Iff.rfl)
    (fun _ p q => uniqueTop (sb hy) (sc hz) (ne_of_mem_of_not_mem hy hzb) p.1 q.1)
  have split := splitCount (fun π => topAt π A x ∧ topAt π B y ∧ topAt π C z)
    X (fun π => Y π ∨ Z π)
    (by
      intro π
      constructor
      · rintro ⟨ta, tb, tc⟩
        obtain ⟨w, hw, ht⟩ := exists_max_image S π ⟨x, sa hx⟩
        rcases mem_union.mp hw with hab | hc
        · rcases mem_union.mp hab with ha | hb
          · exact Or.inl ⟨fun u hu => (ht u hu).trans (ta w ha), tb, tc⟩
          · exact Or.inr (Or.inl ⟨fun u hu => (ht u hu).trans (tb w hb), ta, tc⟩)
        · exact Or.inr (Or.inr ⟨fun u hu => (ht u hu).trans (tc w hc), ta, tb⟩)
      · rintro (⟨t, tb, tc⟩ | ⟨t, ta, tc⟩ | ⟨t, ta, tb⟩)
        · exact ⟨fun w hw => t w (sa hw), tb, tc⟩
        · exact ⟨ta, fun w hw => t w (sb hw), tc⟩
        · exact ⟨ta, tb, fun w hw => t w (sc hw)⟩)
    (by
      rintro π p (q | q)
      · exact uniqueTop (sa hx) (sb hy) (ne_of_mem_of_not_mem hx hya) p.1 q.1
      · exact uniqueTop (sa hx) (sc hz) (ne_of_mem_of_not_mem hx hza) p.1 q.1)
  rw [split, yz, add_mul, add_mul, ux, uy, uz]
  ac_rfl

end ThreeLastSites

open ThreeLastSites in
theorem Conjectures.Erdos.Hgt2ThreeLastSites : (∀ (n : ℕ) (A B C : Finset (Fin n)) (x y z : Fin n),
  x ∈ A → y ∈ B → z ∈ C → x ∉ B ∪ C → y ∉ A ∪ C → z ∉ A ∪ B →
  let last := fun (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (v : Fin n) =>
    ∀ w ∈ S, π w ≤ π v
  let wins := Finset.univ.filter fun π => last π A x ∧ last π B y ∧ last π C z
  let pair := fun R T : Finset (Fin n) =>
    ((R.card:ℝ)⁻¹ + (T.card:ℝ)⁻¹) / (R ∪ T).card
  (wins.card:ℝ) * (A ∪ B ∪ C).card =
    n.factorial * (pair A B + pair A C + pair B C)) := by
  intro n A B C x y z hx hy hz hX hY hZ last wins pair
  simp only [Finset.mem_union, not_or] at hX hY hZ
  have hw : wins = events (fun π => topAt π A x ∧ topAt π B y ∧ topAt π C z) := by
    ext π
    simp only [wins, Finset.mem_filter, Finset.mem_univ, true_and, in_events, last, topAt]
  rw [hw]
  change total (fun π => topAt π A x ∧ topAt π B y ∧ topAt π C z) *
    ((A ∪ B ∪ C).card : ℝ) = _
  rw [tripleCount A B C x y z hx hy hz hX.1 hX.2 hY.1 hY.2 hZ.1 hZ.2,
    pairCount A B x y hx hy hX.1 hY.1, pairCount A C x z hx hz hX.2 hZ.1,
    pairCount B C y z hy hz hY.2 hZ.2, mul_add, mul_add]
