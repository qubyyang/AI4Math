import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FinCases

namespace MolsOrbitReduction

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Cell := Fin 9
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label

private def value (x : Cell) : Axis → Label :=
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def line (x : Cell) : Fin 3 :=
  ⟨(x.val / 3 + 2 * (x.val % 3)) % 3, Nat.mod_lt _ (by decide)⟩

private def strip (r : Fin 3) : Finset Cell := Finset.univ.filter (fun x => line x = r)

private theorem mem_strip (x : Cell) (r : Fin 3) : x ∈ strip r ↔ line x = r := by
  simp [strip]

private theorem strip_size : ∀ r : Fin 3, (strip r).card = 3 := by decide

private theorem same_line :
    ∀ x y : Cell, value x 0 ≠ value y 0 → value x 1 ≠ value y 1 →
      value x 2 ≠ value y 2 → line x = line y := by decide

private def block66 : Cell → Point := ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]
private def block56 : Cell → Point := ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]

private def scale (s : Bool) : ℕ := if s then 2 else 1

private def move (s : Bool) (i j : Fin 3) (x : Cell) : Cell :=
  ⟨3 * ((scale s * (x.val / 3) + i.val) % 3) +
    (scale s * (x.val % 3) + j.val) % 3, by omega⟩

private def shift (s : Bool) (t : Fin 3) (v : Label) : Label :=
  if v.val < 3 then ⟨(scale s * v.val + t.val) % 3, by omega⟩ else v

private theorem shift_inj (s : Bool) (t : Fin 3) : Function.Injective (shift s t) := by
  have h : ∀ (s : Bool) (t : Fin 3) (a b : Label), shift s t a = shift s t b → a = b := by decide
  exact h s t

private theorem move_values (s : Bool) (i j : Fin 3) (x : Cell) (a : Axis) :
    value (move s i j x) a = shift s (![i,j,i+j] a) (value x a) := by
  have h : ∀ (s : Bool) (i j : Fin 3) (x : Cell) (a : Axis),
      value (move s i j x) a = shift s (![i,j,i+j] a) (value x a) := by decide
  exact h s i j x a

private def tripleRel (r : Fin 3) (x y : Cell) : Prop :=
  x = y ∨ (line x = r ∧ line y = r)

private def pairRel (r : Fin 3) (o x y : Cell) : Prop :=
  tripleRel r x y ∨ (line x = line o ∧ line y = line o ∧ x ≠ o ∧ y ≠ o)

private instance (r : Fin 3) (x y : Cell) : Decidable (tripleRel r x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance (r : Fin 3) (o x y : Cell) : Decidable (pairRel r o x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

-- The first block has distinct full transversals for its row and column triples.
private theorem orbit66 : ∀ r c : Fin 3, r ≠ c →
    ∃ (s : Bool) (i j : Fin 3), ∀ x y : Cell,
      ((block66 x).1 = (block66 y).1 ↔ tripleRel r (move s i j x) (move s i j y)) ∧
      ((block66 x).2 = (block66 y).2 ↔ tripleRel c (move s i j x) (move s i j y)) := by
  decide

-- The row pair occupies the third transversal with its cell o omitted.
private theorem orbit56 : ∀ (r c : Fin 3) (o : Cell), r ≠ c → line o ≠ r → line o ≠ c →
    ∃ (s : Bool) (i j : Fin 3), ∀ x y : Cell,
      ((block56 x).1 = (block56 y).1 ↔ pairRel r o (move s i j x) (move s i j y)) ∧
      ((block56 x).2 = (block56 y).2 ↔ tripleRel c (move s i j x) (move s i j y)) := by
  decide


private def fiber (f : Cell → Label) (b : Label) : Finset Cell :=
  Finset.univ.filter (fun x => f x = b)

private theorem mem_fiber (f : Cell → Label) (b : Label) (x : Cell) :
    x ∈ fiber f b ↔ f x = b := by simp [fiber]

private theorem fiber_strip (f : Cell → Label)
    (hf : ∀ x y, f x = f y → line x = line y) {b : Label} (hb : 0 < (fiber f b).card) :
    ∃ r, fiber f b ⊆ strip r := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hb
  exact ⟨line x, fun y hy => (mem_strip _ _).mpr
    (hf y x ((mem_fiber _ _ _).mp hy |>.trans ((mem_fiber _ _ _).mp hx).symm))⟩

private theorem fiber_bound (f : Cell → Label)
    (hf : ∀ x y, f x = f y → line x = line y) (b : Label) : (fiber f b).card ≤ 3 := by
  by_cases hb : 0 < (fiber f b).card
  · obtain ⟨r, hr⟩ := fiber_strip f hf hb
    exact (Finset.card_le_card hr).trans (strip_size r).le
  · omega

private theorem full_fiber (f : Cell → Label)
    (hf : ∀ x y, f x = f y → line x = line y) {b : Label} (hb : (fiber f b).card = 3) :
    ∃ r, ∀ x, f x = b ↔ line x = r := by
  obtain ⟨r, hr⟩ := fiber_strip f hf (by omega : 0 < (fiber f b).card)
  have he : fiber f b = strip r :=
    Finset.eq_of_subset_of_card_le hr (by rw [strip_size, hb])
  exact ⟨r, fun x => by rw [← mem_fiber, he, mem_strip]⟩

private theorem double_fiber (f : Cell → Label)
    (hf : ∀ x y, f x = f y → line x = line y) {b : Label} (hb : (fiber f b).card = 2) :
    ∃ o, ∀ x, f x = b ↔ line x = line o ∧ x ≠ o := by
  obtain ⟨r, hr⟩ := fiber_strip f hf (by omega : 0 < (fiber f b).card)
  have hc : (strip r \ fiber f b).card = 1 := by
    rw [Finset.card_sdiff_of_subset hr, strip_size, hb]
  obtain ⟨o, ho⟩ := Finset.card_eq_one.mp hc
  have hom : o ∈ strip r \ fiber f b := by rw [ho]; simp
  have hor := (mem_strip _ _).mp (Finset.mem_sdiff.mp hom).1
  refine ⟨o, fun x => ?_⟩
  rw [hor, ← mem_strip, ← mem_fiber]
  constructor
  · intro hx
    exact ⟨hr hx, fun e => (Finset.mem_sdiff.mp hom).2 (e ▸ hx)⟩
  · rintro ⟨hx, hne⟩
    by_contra h
    have hh := Finset.mem_sdiff.mpr ⟨hx, h⟩
    rw [ho, Finset.mem_singleton] at hh
    exact hne hh

private def sizeCount (f : Cell → Label) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun b => (fiber f b).card = k)).card

private theorem unique_size (f : Cell → Label) (k : ℕ) (h : sizeCount f k = 1) :
    ∃ b, ∀ c, (fiber f c).card = k ↔ c = b := by
  classical
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h
  exact ⟨b, fun c => by
    have hc := congrArg (fun s : Finset Label => c ∈ s) hb
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using Iff.of_eq hc⟩

private theorem no_size (f : Cell → Label) (k : ℕ) (h : sizeCount f k = 0) (b : Label) :
    (fiber f b).card ≠ k := by
  intro hb
  have hmem : b ∈ Finset.univ.filter (fun c => (fiber f c).card = k) := by simp [hb]
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨b, hmem⟩)) h

private theorem large_fiber (f : Cell → Label) {x y : Cell} (hne : x ≠ y) (he : f x = f y) :
    1 < (fiber f (f x)).card :=
  Finset.one_lt_card_iff.mpr ⟨x, y, (mem_fiber _ _ _).mpr rfl,
    (mem_fiber _ _ _).mpr he.symm, hne⟩

private theorem triple_kernel (f : Cell → Label)
    (hf : ∀ x y, f x = f y → line x = line y)
    {b : Label} {r : Fin 3} (h3 : ∀ c, (fiber f c).card = 3 ↔ c = b)
    (h2 : sizeCount f 2 = 0) (hr : ∀ x, f x = b ↔ line x = r) (x y : Cell) :
    f x = f y ↔ tripleRel r x y := by
  constructor
  · intro he
    by_cases hn : x = y
    · exact Or.inl hn
    · have hlarge := large_fiber f hn he
      have hbound := fiber_bound f hf (f x)
      have htwo := no_size f 2 h2 (f x)
      have hb := (h3 (f x)).mp (by omega)
      exact Or.inr ⟨(hr x).mp hb, (hr y).mp (he.symm.trans hb)⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact ((hr x).mpr hx).trans ((hr y).mpr hy).symm

private theorem pair_kernel (f : Cell → Label)
    (hf : ∀ x y, f x = f y → line x = line y)
    {b d : Label} {r : Fin 3} {o : Cell}
    (h3 : ∀ c, (fiber f c).card = 3 ↔ c = b)
    (h2 : ∀ c, (fiber f c).card = 2 ↔ c = d)
    (hr : ∀ x, f x = b ↔ line x = r)
    (ho : ∀ x, f x = d ↔ line x = line o ∧ x ≠ o) (x y : Cell) :
    f x = f y ↔ pairRel r o x y := by
  constructor
  · intro he
    by_cases hn : x = y
    · exact Or.inl (Or.inl hn)
    · have hlarge := large_fiber f hn he
      have hbound := fiber_bound f hf (f x)
      by_cases ht : (fiber f (f x)).card = 3
      · have hb := (h3 (f x)).mp ht
        exact Or.inl (Or.inr ⟨(hr x).mp hb, (hr y).mp (he.symm.trans hb)⟩)
      · have hd := (h2 (f x)).mp (by omega)
        obtain ⟨hx, hxo⟩ := (ho x).mp hd
        obtain ⟨hy, hyo⟩ := (ho y).mp (he.symm.trans hd)
        exact Or.inr ⟨hx, hy, hxo, hyo⟩
  · rintro ((rfl | ⟨hx, hy⟩) | ⟨hx, hy, hxo, hyo⟩)
    · rfl
    · exact ((hr x).mpr hx).trans ((hr y).mpr hy).symm
    · exact ((ho x).mpr ⟨hx, hxo⟩).trans ((ho y).mpr ⟨hy, hyo⟩).symm

private theorem separates (f g : Cell → Label)
    (h : Function.Injective fun x => (f x, g x)) {b d : Label} {r t : Fin 3}
    (hr : ∀ x, f x = b ↔ line x = r) (ht : ∀ x, g x = d → line x = t)
    (hd : 1 < (fiber g d).card) : r ≠ t := by
  rintro rfl
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp hd
  have hxg := (mem_fiber _ _ _).mp hx
  have hyg := (mem_fiber _ _ _).mp hy
  exact hxy (h (Prod.ext (((hr x).mpr (ht x hxg)).trans ((hr y).mpr (ht y hyg)).symm)
    (hxg.trans hyg.symm)))

-- Equal coordinate relations give a bijection on used labels, which extends to all labels.
private theorem extend_coords (f g : Cell → Label) (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ σ : Equiv.Perm Label, ∀ x, σ (f x) = g x := by
  classical
  let pick (v : Set.range f) : Cell := Classical.choose v.property
  have hp (v : Set.range f) : f (pick v) = v := Classical.choose_spec v.property
  let map (v : Set.range f) : Set.range g := ⟨g (pick v), ⟨pick v, rfl⟩⟩
  have hm (x : Cell) : map ⟨f x, ⟨x, rfl⟩⟩ = ⟨g x, ⟨x, rfl⟩⟩ :=
    Subtype.ext ((h _ _).mp (hp _))
  have hb : Function.Bijective map := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      have he := (h (pick u) (pick v)).mpr (congrArg Subtype.val huv)
      exact Subtype.ext ((hp u).symm.trans (he.trans (hp v)))
    · rintro ⟨_, x, rfl⟩
      exact ⟨⟨f x, ⟨x, rfl⟩⟩, hm x⟩
  let e := Equiv.ofBijective map hb
  exact ⟨e.extendSubtype, fun x =>
    (e.extendSubtype_apply_of_mem _ ⟨x, rfl⟩).trans (congrArg Subtype.val (hm x))⟩


private def arrayLaw (L : Levels) : Prop :=
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private theorem swapped_array (L : Levels) (h : arrayLaw L) :
    arrayLaw (fun a p => L a p.swap) := by
  let E := Equiv.prodComm Label Label
  exact ⟨fun a => (h.2.1 a).comp E.bijective, fun a => (h.1 a).comp E.bijective,
    fun a e hae => (h.2.2 a e hae).comp E.bijective⟩

private theorem realize (L : Levels) (h : arrayLaw L) (P B : Cell → Point)
    (hv : ∀ x a, L a (P x) = value x a) (s : Bool) (i j : Fin 3)
    (hr : ∀ x y, (B x).1 = (B y).1 ↔ (P (move s i j x)).1 = (P (move s i j y)).1)
    (hc : ∀ x y, (B x).2 = (B y).2 ↔ (P (move s i j x)).2 = (P (move s i j y)).2) :
    ∃ L' : Levels, arrayLaw L' ∧ ∀ x a, L' a (B x) = value x a := by
  obtain ⟨ρ, hρ⟩ := extend_coords _ _ hr
  obtain ⟨κ, hκ⟩ := extend_coords _ _ hc
  let E := ρ.prodCongr κ
  let σ (a : Axis) : Equiv.Perm Label :=
    Equiv.ofBijective (shift s (![i,j,i+j] a))
      (Finite.injective_iff_bijective.mp (shift_inj s _))
  let L' (a : Axis) (p : Point) := (σ a).symm (L a (E p))
  refine ⟨L', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    simpa only [Function.comp_def, Equiv.prodCongr_apply, Prod.map, E, Equiv.symm_apply_apply, L'] using
      ((ρ.symm.prodCongr (σ a).symm).bijective.comp ((h.1 a).comp E.bijective))
  · intro a
    simpa only [Function.comp_def, Equiv.prodCongr_apply, Prod.map, E, Equiv.symm_apply_apply, L'] using
      ((κ.symm.prodCongr (σ a).symm).bijective.comp ((h.2.1 a).comp E.bijective))
  · intro a e hae
    exact (((σ a).symm.prodCongr (σ e).symm).bijective.comp ((h.2.2 a e hae).comp E.bijective))
  · intro x a
    have he : E (B x) = P (move s i j x) := Prod.ext (hρ x) (hκ x)
    apply (σ a).injective
    calc
      (σ a) (L' a (B x)) = L a (E (B x)) := (σ a).apply_symm_apply _
      _ = value (move s i j x) a := he ▸ hv _ _
      _ = (σ a) (value x a) := move_values s i j x a

private theorem normalize (L : Levels) (h : arrayLaw L) (P : Cell → Point)
    (hinj : Function.Injective P) (hv : ∀ x a, L a (P x) = value x a) (d : Bool)
    (hr3 : sizeCount (fun x => (P x).1) 3 = 1)
    (hc3 : sizeCount (fun x => (P x).2) 3 = 1)
    (hr2 : sizeCount (fun x => (P x).1) 2 = if d then 1 else 0)
    (hc2 : sizeCount (fun x => (P x).2) 2 = 0) :
    ∃ L' : Levels, arrayLaw L' ∧ ∀ x a,
      L' a ((if d then block56 else block66) x) = value x a := by
  let f (x : Cell) := (P x).1
  let g (x : Cell) := (P x).2
  have hf (x y : Cell) (he : f x = f y) : line x = line y := by
    by_cases hxy : x = y
    · rw [hxy]
    · have hn (a : Axis) : value x a ≠ value y a := by
        intro hh
        rw [← hv, ← hv] at hh
        exact hxy (hinj ((h.1 a).injective (Prod.ext he hh)))
      exact same_line x y (hn 0) (hn 1) (hn 2)
  have hg (x y : Cell) (he : g x = g y) : line x = line y := by
    by_cases hxy : x = y
    · rw [hxy]
    · have hn (a : Axis) : value x a ≠ value y a := by
        intro hh
        rw [← hv, ← hv] at hh
        exact hxy (hinj ((h.2.1 a).injective (Prod.ext he hh)))
      exact same_line x y (hn 0) (hn 1) (hn 2)
  obtain ⟨b, hb⟩ := unique_size f 3 hr3
  obtain ⟨e, he⟩ := unique_size g 3 hc3
  have hb3 := (hb b).mpr rfl
  have he3 := (he e).mpr rfl
  obtain ⟨r, hr⟩ := full_fiber f hf hb3
  obtain ⟨c, hc⟩ := full_fiber g hg he3
  have hj : Function.Injective (fun x => (g x, f x)) :=
    (Equiv.prodComm Label Label).injective.comp hinj
  have hrc : r ≠ c :=
    separates f g hinj hr (fun x hx => (hc x).mp hx) (by omega)
  have hcol := triple_kernel g hg he hc2 hc
  cases d
  · obtain ⟨s, i, j, hm⟩ := orbit66 r c hrc
    have hrow := triple_kernel f hf hb hr2 hr
    exact realize L h P block66 hv s i j
      (fun x y => (hm x y).1.trans (hrow _ _).symm)
      (fun x y => (hm x y).2.trans (hcol _ _).symm)
  · obtain ⟨u, hu⟩ := unique_size f 2 hr2
    have hu2 := (hu u).mpr rfl
    obtain ⟨o, ho⟩ := double_fiber f hf hu2
    have hor : line o ≠ r := by
      intro hh
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (fiber f u).card by omega)
      have hxu := (mem_fiber _ _ _).mp hx
      have hxb := (hr x).mpr (((ho x).mp hxu).1.trans hh)
      have hub : u = b := hxu.symm.trans hxb
      rw [hub, hb3] at hu2
      contradiction
    have hoc : line o ≠ c :=
      (separates g f hj hc (fun x hx => ((ho x).mp hx).1) (by omega)).symm
    obtain ⟨s, i, j, hm⟩ := orbit56 r c o hrc hor hoc
    have hrow := pair_kernel f hf hb hu hr ho
    exact realize L h P block56 hv s i j
      (fun x y => (hm x y).1.trans (hrow _ _).symm)
      (fun x y => (hm x y).2.trans (hcol _ _).symm)

private theorem pair_value_inj : ∀ x y : Cell,
    value x 0 = value y 0 → value x 1 = value y 1 → x = y := by decide

private theorem block_marked : ∀ x : Cell, (value x 0).val < 3 ∧ (value x 1).val < 3 := by decide

private theorem value_cyclic (x : Cell) :
    (value x 2).val = ((value x 0).val + (value x 1).val) % 3 := rfl

private theorem enumerate (L : Levels) (h : arrayLaw L) (S : Finset Point) (hS : S.card = 9)
    (hmem : ∀ p : Point, (L 0 p).val < 3 → (L 1 p).val < 3 → p ∈ S)
    (hz : ∀ p ∈ S, (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 3) :
    ∃ P : Cell → Point, Function.Injective P ∧
      (∀ x a, L a (P x) = value x a) ∧ Finset.univ.image P = S := by
  classical
  have hs (x : Cell) : ∃ p : Point, (L 0 p, L 1 p) = (value x 0, value x 1) :=
    (h.2.2 0 1 (by decide)).surjective _
  choose P hp using hs
  have h0 (x : Cell) : L 0 (P x) = value x 0 := congrArg Prod.fst (hp x)
  have h1 (x : Cell) : L 1 (P x) = value x 1 := congrArg Prod.snd (hp x)
  have hm (x : Cell) : P x ∈ S :=
    hmem (P x) (by rw [h0]; exact (block_marked x).1)
      (by rw [h1]; exact (block_marked x).2)
  have h2 (x : Cell) : L 2 (P x) = value x 2 := by
    apply Fin.ext
    rw [hz _ (hm x), h0 x, h1 x, value_cyclic]
  have hi : Function.Injective P := by
    intro x y he
    apply pair_value_inj x y
    · exact (h0 x).symm.trans ((congrArg (L 0) he).trans (h0 y))
    · exact (h1 x).symm.trans ((congrArg (L 1) he).trans (h1 y))
  refine ⟨P, hi, ?_, ?_⟩
  · intro x a
    fin_cases a
    · exact h0 x
    · exact h1 x
    · exact h2 x
  · apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      exact hm x
    · rw [Finset.card_image_of_injective _ hi, hS]
      decide

private theorem transfer_card (P : Cell → Point) (hi : Function.Injective P)
    (S : Finset Point) (hS : Finset.univ.image P = S) (q : Point → Label) (b : Label) :
    (fiber (q ∘ P) b).card = (S.filter (fun p => q p = b)).card := by
  classical
  have he : (fiber (q ∘ P) b).image P = S.filter (fun p => q p = b) := by
    ext p
    rw [← hS]
    simp only [fiber, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, hx, rfl⟩
  rw [← he, Finset.card_image_of_injective _ hi]

end MolsOrbitReduction

open MolsOrbitReduction

theorem Conjectures.MolsTen.S3ExtremalOrbitReduction : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock3 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
      (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
      (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3))
  let Blk3 : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3)
  let tB3 : Levels → Label → ℕ := fun L b =>
    ((Blk3 L).filter (fun p : Point => p.1 = b)).card
  let tC3 : Levels → Label → ℕ := fun L c =>
    ((Blk3 L).filter (fun p : Point => p.2 = c)).card
  let Prof3 : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 0)).card,
     (Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card)
  let IsZ3Block : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk3 L → (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 3
  let z3Val : Fin 9 → Axis → Label := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let s3Block66 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]
  let s3Block56 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]
  exact ((∀ L : Levels, IsArray L → HasBlock3 L → (Blk3 L).card = 9 → IsZ3Block L →
      Prof3 (tB3 L) = (3, 6, 0, 1) → Prof3 (tC3 L) = (3, 6, 0, 1) →
      ∃ L' : Levels, IsArray L' ∧ ∀ x : Fin 9, ∀ a : Axis, L' a (s3Block66 x) = z3Val x a) ∧
    (∀ L : Levels, IsArray L → HasBlock3 L → (Blk3 L).card = 9 → IsZ3Block L →
      ((Prof3 (tB3 L) = (4, 4, 1, 1) ∧ Prof3 (tC3 L) = (3, 6, 0, 1)) ∨
       (Prof3 (tB3 L) = (3, 6, 0, 1) ∧ Prof3 (tC3 L) = (4, 4, 1, 1))) →
      ∃ L' : Levels, IsArray L' ∧ ∀ x : Fin 9, ∀ a : Axis, L' a (s3Block56 x) = z3Val x a))) := by
  classical
  intro Label Axis Point Levels IsArray HasBlock3 Blk3 tB3 tC3 Prof3 IsZ3Block
    z3Val s3Block66 s3Block56
  have recover (L : Levels) (h : IsArray L) (hc : HasBlock3 L)
      (hn : (Blk3 L).card = 9) (hz : IsZ3Block L) :
      ∃ P : Cell → Point, Function.Injective P ∧ (∀ x a, L a (P x) = value x a) ∧
        (∀ k, sizeCount (fun x => (P x).1) k =
          (Finset.univ.filter (fun b => tB3 L b = k)).card) ∧
        (∀ k, sizeCount (fun x => (P x).2) k =
          (Finset.univ.filter (fun c => tC3 L c = k)).card) := by
    have hmem (p : Point) (h0 : (L 0 p).val < 3) (h1 : (L 1 p).val < 3) : p ∈ Blk3 L :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, (hc p).1 ⟨h0, h1⟩⟩
    obtain ⟨P, hi, hv, hs⟩ := enumerate L h (Blk3 L) hn hmem hz
    refine ⟨P, hi, hv, ?_, ?_⟩
    · intro k
      have ht (b : Label) : (fiber (fun x => (P x).1) b).card = tB3 L b :=
        transfer_card P hi (Blk3 L) hs Prod.fst b
      unfold sizeCount
      apply congrArg Finset.card
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht]
    · intro k
      have ht (c : Label) : (fiber (fun x => (P x).2) c).card = tC3 L c :=
        transfer_card P hi (Blk3 L) hs Prod.snd c
      unfold sizeCount
      apply congrArg Finset.card
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht]
  have counts (f : Cell → Label) (t : Label → ℕ)
      (hf : ∀ k, sizeCount f k = (Finset.univ.filter (fun b => t b = k)).card)
      (q : ℕ × ℕ × ℕ × ℕ) (hq : Prof3 t = q) :
      sizeCount f 3 = q.2.2.2 ∧ sizeCount f 2 = q.2.2.1 := by
    exact ⟨(hf 3).trans (congrArg (fun v => v.2.2.2) hq),
      (hf 2).trans (congrArg (fun v => v.2.2.1) hq)⟩
  constructor
  · intro L h hc hn hz hb hd
    obtain ⟨P, hi, hv, hB, hC⟩ := recover L h hc hn hz
    obtain ⟨hB3, hB2⟩ := counts _ _ hB _ hb
    obtain ⟨hC3, hC2⟩ := counts _ _ hC _ hd
    exact normalize L h P hi hv false hB3 hC3 hB2 hC2
  · intro L h hc hn hz hprof
    obtain ⟨P, hi, hv, hB, hC⟩ := recover L h hc hn hz
    rcases hprof with ⟨hb, hd⟩ | ⟨hb, hd⟩
    · obtain ⟨hB3, hB2⟩ := counts _ _ hB _ hb
      obtain ⟨hC3, hC2⟩ := counts _ _ hC _ hd
      exact normalize L h P hi hv true hB3 hC3 hB2 hC2
    · obtain ⟨hB3, hB2⟩ := counts _ _ hB _ hb
      obtain ⟨hC3, hC2⟩ := counts _ _ hC _ hd
      let E := Equiv.prodComm Label Label
      exact normalize (fun a p => L a p.swap) (swapped_array L h)
        (fun x => (P x).swap) (E.injective.comp hi)
        (fun x a => by simpa only [Prod.swap_swap] using hv x a)
        true hC3 hB3 hC2 hB2
