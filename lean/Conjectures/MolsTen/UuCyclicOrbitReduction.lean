import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

namespace UuCyclic

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label
private abbrev Index := Fin 16

private def IsArray (L : Levels) : Prop :=
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private def value (x : Index) : Axis → Label :=
  ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
    ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def rep0 : Index → Point :=
  ![(4,1),(0,4),(5,0),(1,5),(1,6),(2,3),(0,7),(3,2),(0,8),(6,1),(1,9),(7,0),(2,2),(8,0),(3,3),(9,1)]

private def rep1 : Index → Point :=
  ![(4,0),(0,4),(1,5),(2,3),(5,1),(2,2),(0,6),(1,7),(0,8),(6,0),(7,1),(3,2),(1,9),(3,3),(8,0),(9,1)]

private def Extends (p : Index → Point) : Prop :=
  ∃ L : Levels, IsArray L ∧ ∀ i a, L a (p i) = value i a

private def swapPoint (s : Bool) (p : Point) : Point :=
  if s then p.swap else p

private theorem extendsSwap (s : Bool) (p : Index → Point) (h : Extends p) :
    Extends (swapPoint s ∘ p) := by
  cases s
  · exact h
  · obtain ⟨L, hL, hv⟩ := h
    let e : Point ≃ Point := Equiv.prodComm _ _
    refine ⟨fun a q => L a (e q), ⟨?_, ?_, ?_⟩, hv⟩
    · intro a
      exact (hL.2.1 a).comp e.bijective
    · intro a
      exact (hL.1 a).comp e.bijective
    · intro a b hab
      exact (hL.2.2 a b hab).comp e.bijective

private def permAxis (k : Fin 6) (a : Axis) : Axis :=
  (![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]] :
    Fin 6 → Axis → Axis) k a

private def small (i : Index) (a : Axis) : Fin 4 :=
  ⟨(value i a).val, by
    fin_cases a
    · change i.val / 4 < 4
      omega
    · change i.val % 4 < 4
      omega
    · change (i.val / 4 + i.val % 4) % 4 < 4
      omega⟩

private structure Move where
  axes : Fin 6
  neg : Bool
  dr : Fin 4
  dc : Fin 4
  deriving DecidableEq

-- The signed coordinates satisfy x + y - z = 0 in Fin 4.
private def moveSmall (m : Move) (a : Axis) (v : Fin 4) : Fin 4 :=
  (if xor m.neg (xor (a == 2) (permAxis m.axes a == 2)) then -v else v) +
    (![m.dr, m.dc, m.dr + m.dc] : Axis → Fin 4) a

private def moveLabel (m : Move) (a : Axis) (v : Label) : Label :=
  if h : v.val < 4 then Fin.castLE (by decide) (moveSmall m a ⟨v.val, h⟩) else v

private def moveIndex (m : Move) (i : Index) : Index :=
  let r := moveSmall m 0 (small i (permAxis m.axes 0))
  let c := moveSmall m 1 (small i (permAxis m.axes 1))
  ⟨4 * r.val + c.val, by omega⟩

private def Valid (m : Move) : Prop :=
  Function.Injective (moveIndex m) ∧ Function.Injective (permAxis m.axes) ∧
  (∀ a, Function.Injective (moveLabel m a)) ∧
  ∀ i a, moveLabel m a (value i (permAxis m.axes a)) = value (moveIndex m i) a

private instance (m : Move) : Decidable (Valid m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private noncomputable def indexEquiv (m : Move) (h : Valid m) : Index ≃ Index :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h.1)

private theorem extendsMove (m : Move) (hm : Valid m) (p : Index → Point) (hp : Extends p) :
    Extends (p ∘ (indexEquiv m hm).symm) := by
  obtain ⟨L, hL, hv⟩ := hp
  let f (a : Axis) := Finite.injective_iff_bijective.mp (hm.2.2.1 a)
  let idLabel := Equiv.refl Label
  let equiv (a : Axis) := Equiv.ofBijective _ (f a)
  refine ⟨fun a q => moveLabel m a (L (permAxis m.axes a) q), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    exact (idLabel.prodCongr (equiv a)).bijective.comp (hL.1 (permAxis m.axes a))
  · intro a
    exact (idLabel.prodCongr (equiv a)).bijective.comp (hL.2.1 (permAxis m.axes a))
  · intro a b hab
    exact ((equiv a).prodCongr (equiv b)).bijective.comp
      (hL.2.2 _ _ (fun he => hab (hm.2.1 he)))
  · intro i a
    let e := indexEquiv m hm
    change moveLabel m a (L (permAxis m.axes a) (p (e.symm i))) = value i a
    rw [hv]
    exact (hm.2.2.2 (e.symm i) a).trans (congrArg (fun j => value j a) (e.apply_symm_apply i))

private def Same (p q : Index → Point) : Prop :=
  (∀ i j, (p i).1 = (p j).1 ↔ (q i).1 = (q j).1) ∧
  ∀ i j, (p i).2 = (p j).2 ↔ (q i).2 = (q j).2

private theorem extendsRelabel (p q : Index → Point) (hp : Extends p) (h : Same p q)
    (hs₁ : Function.Surjective (Prod.fst ∘ q)) (hs₂ : Function.Surjective (Prod.snd ∘ q)) :
    Extends q := by
  classical
  have transfer (u v : Index → Label)
      (hs : Function.Surjective v) (he : ∀ i j, u i = u j ↔ v i = v j) :
      ∃ e : Label ≃ Label, ∀ i, e (v i) = u i := by
    let f (x : Label) := u (Classical.choose (hs x))
    have hf (i : Index) : f (v i) = u i :=
      (he _ _).mpr (Classical.choose_spec (hs (v i)))
    have hi : Function.Injective f := by
      intro x y hxy
      obtain ⟨i, rfl⟩ := hs x
      obtain ⟨j, rfl⟩ := hs y
      exact (he i j).mp ((hf i).symm.trans (hxy.trans (hf j)))
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi), hf⟩
  obtain ⟨r, hr⟩ := transfer _ _ hs₁ h.1
  obtain ⟨c, hc⟩ := transfer _ _ hs₂ h.2
  obtain ⟨L, hL, hv⟩ := hp
  let e := r.prodCongr c
  refine ⟨fun a pt => L a (e pt), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    simpa only [Function.comp_def, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply, Prod.map, e] using
      (r.symm.prodCongr (Equiv.refl Label)).bijective.comp ((hL.1 a).comp e.bijective)
  · intro a
    simpa only [Function.comp_def, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply, Prod.map, e] using
      (c.symm.prodCongr (Equiv.refl Label)).bijective.comp ((hL.2.1 a).comp e.bijective)
  · intro a b hab
    exact (hL.2.2 a b hab).comp e.bijective
  · intro i a
    have he : e (q i) = p i := Prod.ext (hr i) (hc i)
    change L a (e (q i)) = value i a
    rw [he, hv]

private theorem bitRepSurj (k : Bool) :
    Function.Surjective (Prod.fst ∘ (if k then rep1 else rep0)) ∧
    Function.Surjective (Prod.snd ∘ (if k then rep1 else rep0)) := by
  cases k <;> decide +kernel

private theorem applyMove (m : Move) (s k : Bool) (hm : Valid m)
    (p : Index → Point) (hp : Extends p)
    (h : Same (swapPoint s ∘ p) ((if k then rep1 else rep0) ∘ moveIndex m)) :
    Extends (if k then rep1 else rep0) := by
  let e := indexEquiv m hm
  have hs := bitRepSurj k
  refine extendsRelabel _ _ (extendsMove m hm _ (extendsSwap s p hp)) ⟨?_, ?_⟩ hs.1 hs.2
  · intro i j
    simpa only [Function.comp_apply, show moveIndex m = (e : Index → Index) from rfl,
      Equiv.apply_symm_apply] using h.1 (e.symm i) (e.symm j)
  · intro i j
    simpa only [Function.comp_apply, show moveIndex m = (e : Index → Index) from rfl,
      Equiv.apply_symm_apply] using h.2 (e.symm i) (e.symm j)

private def originMove (i : Index) : Move := ⟨0, false, -small i 0, -small i 1⟩

private theorem originMoveValid (i : Index) :
    Valid (originMove i) ∧ moveIndex (originMove i) i = 0 := by
  fin_cases i <;> decide +kernel

end UuCyclic

namespace UuCyclic

private def Unlinked (i j : Index) : Prop := ∀ a, value i a ≠ value j a

private instance (i j : Index) : Decidable (Unlinked i j) :=
  inferInstanceAs (Decidable (∀ a : Axis, value i a ≠ value j a))

private theorem coordinatesInjective :
    Function.Injective (fun i => (value i 0, value i 1)) := by
  intro i j h
  have h₁ := congrArg (fun p : Label × Label => p.1.val) h
  have h₂ := congrArg (fun p : Label × Label => p.2.val) h
  change i.val / 4 = j.val / 4 at h₁
  change i.val % 4 = j.val % 4 at h₂
  exact Fin.ext (by omega)

private theorem extendsInj (p : Index → Point) (h : Extends p) : Function.Injective p := by
  obtain ⟨L, _, hv⟩ := h
  intro i j hij
  apply coordinatesInjective
  exact Prod.ext ((hv i 0).symm.trans (hij ▸ hv j 0))
    ((hv i 1).symm.trans (hij ▸ hv j 1))

private theorem rowUnlinked (p : Index → Point) (h : Extends p) (i j : Index) (hn : i ≠ j)
    (hr : (p i).1 = (p j).1) : Unlinked i j := by
  have hi := extendsInj p h
  obtain ⟨L, hL, hv⟩ := h
  intro a he
  exact hn (hi ((hL.1 a).1 (Prod.ext hr ((hv i a).trans (he.trans (hv j a).symm)))))

private theorem colUnlinked (p : Index → Point) (h : Extends p) (i j : Index) (hn : i ≠ j)
    (hc : (p i).2 = (p j).2) : Unlinked i j := by
  exact rowUnlinked _ (extendsSwap true p h) i j hn hc

private def neighborMove (i : Index) : Move :=
  if i = 6 then ⟨1, false, 0, 0⟩ else
  if i = 9 then ⟨3, false, 0, 0⟩ else
  if i = 11 then ⟨3, true, 0, 0⟩ else
  if i = 14 then ⟨1, true, 0, 0⟩ else
  ⟨0, i == 15, 0, 0⟩

private theorem neighborMoveValid (i : Index) : Unlinked 0 i →
    Valid (neighborMove i) ∧ moveIndex (neighborMove i) 0 = 0 ∧
      moveIndex (neighborMove i) i = 5 := by
  fin_cases i <;> decide +kernel

private theorem normalize (p : Index → Point) (hp : Extends p) (i j : Index)
    (hne : i ≠ j) (hr : (p i).1 = (p j).1) :
    ∃ e : Index ≃ Index, Extends (p ∘ e) ∧ e 0 = i ∧ e 5 = j := by
  obtain ⟨hm, hm0⟩ := originMoveValid i
  let e := indexEquiv (originMove i) hm
  have he0 : e i = 0 := hm0
  have hu : Unlinked 0 (e j) := by
    apply rowUnlinked (p ∘ e.symm) (extendsMove (originMove i) hm p hp)
    · rw [← he0]
      exact fun he => hne (e.injective he)
    · rw [← he0]
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hr
  obtain ⟨hn, hn0, hn5⟩ := neighborMoveValid (e j) hu
  let f := indexEquiv (neighborMove (e j)) hn
  have hf0 : f 0 = 0 := hn0
  have hf5 : f (e j) = 5 := hn5
  refine ⟨f.symm.trans e.symm, ?_, ?_, ?_⟩
  · exact extendsMove (neighborMove (e j)) hn (p ∘ e.symm) (extendsMove (originMove i) hm p hp)
  · change e.symm (f.symm 0) = i
    rw [← hf0, Equiv.symm_apply_apply, ← he0, Equiv.symm_apply_apply]
  · change e.symm (f.symm 5) = j
    rw [← hf5, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private structure Pattern where
  b : Index
  c : Index
  r₀ : List Index
  r₁ : List Index
  c₀ : List Index
  c₁ : List Index
  deriving DecidableEq

private structure Certificate where
  pat : Pattern
  move : Move
  swap : Bool
  second : Bool

-- Each normalized pattern records a cyclic symmetry, an optional coordinate swap, and a target.
private def cert0 : Certificate := ⟨⟨15, 10, [1, 6, 8], [2, 11, 12], [3, 4, 13], [7, 9, 14]⟩, ⟨4, false, 3, 0⟩, false, false⟩
private def cert1 : Certificate := ⟨⟨15, 10, [1, 6, 8], [3, 4, 13], [2, 11, 12], [7, 9, 14]⟩, ⟨3, false, 0, 3⟩, false, true⟩
private def cert2 : Certificate := ⟨⟨15, 10, [1, 6, 8], [7, 9, 14], [2, 11, 12], [3, 4, 13]⟩, ⟨1, false, 1, 1⟩, true, true⟩
private def cert3 : Certificate := ⟨⟨15, 10, [2, 11, 12], [3, 4, 13], [1, 6, 8], [7, 9, 14]⟩, ⟨1, false, 3, 1⟩, true, true⟩
private def cert4 : Certificate := ⟨⟨15, 10, [2, 11, 12], [7, 9, 14], [1, 6, 8], [3, 4, 13]⟩, ⟨3, false, 2, 3⟩, false, true⟩
private def cert5 : Certificate := ⟨⟨15, 10, [3, 4, 13], [7, 9, 14], [1, 6, 8], [2, 11, 12]⟩, ⟨4, true, 1, 1⟩, false, false⟩
private def cert6 : Certificate := ⟨⟨15, 10, [1, 7, 12],
   [2, 4, 9], [3, 8, 14], [6, 11, 13]⟩, ⟨1, false, 0, 3⟩, false, true⟩
private def cert7 : Certificate := ⟨⟨15, 10, [1, 7, 12], [3, 8, 14],
   [2, 4, 9], [6, 11, 13]⟩, ⟨3, false, 3, 1⟩, true, true⟩
private def cert8 : Certificate := ⟨⟨15, 10, [1, 7, 12], [6, 11, 13],
   [2, 4, 9], [3, 8, 14]⟩, ⟨4, true, 3, 0⟩, true, false⟩
private def cert9 : Certificate := ⟨⟨15, 10, [2, 4, 9], [3, 8, 14], [1, 7, 12], [6, 11, 13]⟩, ⟨4, false, 1, 1⟩, true, false⟩
private def cert10 : Certificate := ⟨⟨15, 10, [2, 4, 9], [6, 11, 13], [1, 7, 12], [3, 8, 14]⟩, ⟨3, false, 1, 1⟩, true, true⟩
private def cert11 : Certificate := ⟨⟨15, 10, [3, 8, 14], [6, 11, 13], [1, 7, 12],
   [2, 4, 9]⟩, ⟨1, false, 2, 3⟩, false, true⟩
private def certificates : List Certificate := [cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11]
private def triples : List (List Index) :=
  [[0, 5, 11], [0, 5, 14], [0, 6, 11], [0, 6, 15], [0, 9, 14], [0, 9, 15], [1, 6, 8],
   [1, 6, 15], [1, 7, 8], [1, 7, 12], [1, 10, 12], [1, 10, 15],
   [2, 4, 9], [2, 4, 13], [2, 7, 9], [2, 7, 12], [2, 11, 12], [2, 11, 13],
   [3, 4, 10], [3, 4, 13], [3, 5, 10], [3, 5, 14], [3, 8, 13], [3, 8, 14],
   [4, 9, 15], [4, 10, 15], [5, 10, 12], [5, 11, 12],
   [6, 8, 13], [6, 11, 13], [7, 8, 14], [7, 9, 14]]

private theorem tripleComplete (i j k : Index) :
    i < j → j < k → Unlinked i j → Unlinked i k → Unlinked j k →
    [i, j, k] ∈ triples := by
  revert j k
  fin_cases i <;> decide +kernel

private def rowGroups (p : Pattern) : List (List Index) := [[0, 5], [p.b, p.c], p.r₀, p.r₁]
private def colGroups (p : Pattern) : List (List Index) := [[0, p.b], [5, p.c], p.c₀, p.c₁]

private def Grouped (gs : List (List Index)) (i j : Index) : Prop :=
  i = j ∨ ∃ g ∈ gs, i ∈ g ∧ j ∈ g

private instance (gs : List (List Index)) (i j : Index) : Decidable (Grouped gs i j) :=
  inferInstanceAs (Decidable (_ ∨ ∃ g ∈ gs, i ∈ g ∧ j ∈ g))

private def Matches (c : Certificate) : Prop :=
  let target := fun i => swapPoint c.swap ((if c.second then rep1 else rep0) (moveIndex c.move i))
  (∀ i j, Grouped (rowGroups c.pat) i j ↔ (target i).1 = (target j).1) ∧
  (∀ i j, Grouped (colGroups c.pat) i j ↔ (target i).2 = (target j).2)

private instance (c : Certificate) : Decidable (Matches c) := by
  unfold Matches
  infer_instance

private theorem useCertificate (c : Certificate) (hvalid : Valid c.move) (hm : Matches c)
    (p : Index → Point) (hp : Extends p)
    (hr : ∀ i j, (p i).1 = (p j).1 ↔ Grouped (rowGroups c.pat) i j)
    (hc : ∀ i j, (p i).2 = (p j).2 ↔ Grouped (colGroups c.pat) i j) :
    Extends (if c.second then rep1 else rep0) := by
  apply applyMove c.move c.swap c.second hvalid p hp
  unfold Matches at hm
  cases hs : c.swap
  · exact ⟨fun i j => (hr i j).trans (by simpa [hs, swapPoint, Function.comp_apply, Prod.swap] using hm.1 i j),
      fun i j => (hc i j).trans (by simpa [hs, swapPoint, Function.comp_apply, Prod.swap] using hm.2 i j)⟩
  · exact ⟨fun i j => (hc i j).trans (by simpa [hs, swapPoint, Function.comp_apply, Prod.swap] using hm.2 i j),
      fun i j => (hr i j).trans (by simpa [hs, swapPoint, Function.comp_apply, Prod.swap] using hm.1 i j)⟩

private theorem checkCert0 : Valid cert0.move ∧ Matches cert0 := by decide +kernel
private theorem checkCert1 : Valid cert1.move ∧ Matches cert1 := by decide +kernel
private theorem checkCert2 : Valid cert2.move ∧ Matches cert2 := by decide +kernel
private theorem checkCert3 : Valid cert3.move ∧ Matches cert3 := by decide +kernel
private theorem checkCert4 : Valid cert4.move ∧ Matches cert4 := by decide +kernel
private theorem checkCert5 : Valid cert5.move ∧ Matches cert5 := by decide +kernel
private theorem checkCert6 : Valid cert6.move ∧ Matches cert6 := by decide +kernel
private theorem checkCert7 : Valid cert7.move ∧ Matches cert7 := by decide +kernel
private theorem checkCert8 : Valid cert8.move ∧ Matches cert8 := by decide +kernel
private theorem checkCert9 : Valid cert9.move ∧ Matches cert9 := by decide +kernel
private theorem checkCert10 : Valid cert10.move ∧ Matches cert10 := by decide +kernel
private theorem checkCert11 : Valid cert11.move ∧ Matches cert11 := by decide +kernel

private theorem checkedCertificate (c : Certificate) (h : c ∈ certificates) :
    Valid c.move ∧ Matches c := by
  simp only [certificates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [checkCert0, checkCert1, checkCert2, checkCert3, checkCert4, checkCert5,
    checkCert6, checkCert7, checkCert8, checkCert9, checkCert10, checkCert11]

private def available (used : List Index) : List (List Index) :=
  triples.filter (fun t => t.all fun x => !used.contains x)

private theorem memAvailable (used t : List Index) (h : t ∈ triples)
    (hd : ∀ x ∈ t, x ∉ used) : t ∈ available used := by
  exact List.mem_filter.mpr ⟨h, List.all_eq_true.mpr (by simpa using hd)⟩

private theorem availableDisjoint {used t : List Index} (h : t ∈ available used)
    (i : Index) (hi : i ∈ t) : i ∉ used := by
  simpa using List.all_eq_true.mp (List.mem_filter.mp h).2 i hi

private def rectangle (b c : Index) : Prop :=
  [0, 5, b, c].Nodup ∧ Unlinked 0 b ∧ Unlinked 5 c ∧ Unlinked b c

private instance (b c : Index) : Decidable (rectangle b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

-- The rectangle uses 0 and 5 on its first row. The four triples use disjoint indices.
private def enumerate (b : Index) : List Pattern := do
  let c ← List.finRange 16
  if rectangle b c then
    let rect := [0, 5, b, c]
    let r₀ ← available rect
    let r₁ ← (available (r₀ ++ rect)).filter (fun r => r₀.headD 0 < r.headD 0)
    let c₀ ← available (r₁ ++ (r₀ ++ rect))
    let c₁ ← (available (c₀ ++ (r₁ ++ (r₀ ++ rect)))).filter (fun c => c₀.headD 0 < c.headD 0)
    pure ⟨b, c, r₀, r₁, c₀, c₁⟩
  else []

private theorem enumerationChecked (b : Index) :
    (enumerate b).all (fun p => decide (p ∈ certificates.map Certificate.pat)) = true := by
  fin_cases b <;> decide +kernel

private theorem findCertificate (p : Pattern) (h : p ∈ enumerate p.b) :
    ∃ c ∈ certificates, c.pat = p := by
  have hmem := List.all_eq_true.mp (enumerationChecked p.b) _ h
  exact List.mem_map.mp (of_decide_eq_true hmem)

end UuCyclic

namespace UuCyclic

private def fibre (u : Index → Label) (x : Label) : Finset Index :=
  Finset.univ.filter (fun i => u i = x)

private abbrev degree (u : Index → Label) (x : Label) : ℕ := (fibre u x).card

private def IsFibre (u : Index → Label) (x : Label) (s : List Index) : Prop :=
  ∀ i, i ∈ s ↔ u i = x

private theorem twoLabels (u : Index → Label) (n : ℕ)
    (h : (Finset.univ.filter (fun x => degree u x = n)).card = 2)
    (x y : Label) (hne : x ≠ y) (hx : degree u x = n) (hy : degree u y = n) :
    ∀ z, degree u z = n ↔ z = x ∨ z = y := by
  have he : ({x, y} : Finset Label) = Finset.univ.filter (fun z => degree u z = n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hx, hy]
    · simp [h, hne]
  intro z
  have hm := congrArg (fun s : Finset Label => z ∈ s) he
  simpa using hm.symm

private theorem pairFibre (u : Index → Label) (i j : Index) (hne : i ≠ j)
    (he : u j = u i) (h : degree u (u i) = 2) : IsFibre u (u i) [i, j] := by
  have hs : ({i, j} : Finset Index) = fibre u (u i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [fibre, he]
    · simp [h, hne]
  intro k
  have hm := congrArg (fun s : Finset Index => k ∈ s) hs
  simpa [fibre] using hm

private theorem partner (u : Index → Label) (x : Label) (h : degree u x = 2)
    (i : Index) (hi : u i = x) : ∃ j, j ≠ i ∧ u j = x := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp h
  have hi' : i = a ∨ i = b := by
    have hm : i ∈ fibre u x := by simp [fibre, hi]
    simpa [hset] using hm
  rcases hi' with rfl | rfl
  · exact ⟨b, hab.symm, by simpa [fibre] using (show b ∈ fibre u x by simp [hset])⟩
  · exact ⟨a, hab, by simpa [fibre] using (show a ∈ fibre u x by simp [hset])⟩

private theorem tripleFibre (u : Index → Label)
    (hu : ∀ i j, i ≠ j → u i = u j → Unlinked i j)
    (x : Label) (h : degree u x = 3) :
    ∃ s : List Index, s ∈ triples ∧ IsFibre u x s ∧ s.headD 0 ∈ s := by
  let s := (fibre u x).sort
  have hl : s.length = 3 := (Finset.length_sort _).trans h
  obtain ⟨i, j, k, he⟩ := List.length_eq_three.mp hl
  have hs : IsFibre u x s := by
    intro z
    simp [s, fibre]
  have hlt : s.Pairwise (· < ·) := (Finset.sortedLT_sort (fibre u x)).pairwise
  rw [he] at hs hlt
  have h₁ := (hs i).1 (by simp)
  have h₂ := (hs j).1 (by simp)
  have h₃ := (hs k).1 (by simp)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const] at hlt
  exact ⟨[i, j, k], tripleComplete i j k hlt.1.1 hlt.2
    (hu _ _ hlt.1.1.ne (h₁.trans h₂.symm))
    (hu _ _ hlt.1.2.ne (h₁.trans h₃.symm))
    (hu _ _ hlt.2.ne (h₂.trans h₃.symm)), hs, by simp⟩

private structure TriplePair (u : Index → Label) where
  x : Label
  y : Label
  first : List Index
  second : List Index
  firstMem : first ∈ triples
  secondMem : second ∈ triples
  firstFibre : IsFibre u x first
  secondFibre : IsFibre u y second
  distinct : x ≠ y
  firstDegree : degree u x = 3
  secondDegree : degree u y = 3
  ordered : first.headD 0 < second.headD 0

private theorem triplePair (u : Index → Label)
    (hu : ∀ i j, i ≠ j → u i = u j → Unlinked i j)
    (h : (Finset.univ.filter (fun x => degree u x = 3)).card = 2) :
    Nonempty (TriplePair u) := by
  obtain ⟨x, y, hne, hset⟩ := Finset.card_eq_two.mp h
  have hx : degree u x = 3 := by
    have hm : x ∈ Finset.univ.filter (fun z => degree u z = 3) := by simp [hset]
    simpa using hm
  have hy : degree u y = 3 := by
    have hm : y ∈ Finset.univ.filter (fun z => degree u z = 3) := by simp [hset]
    simpa using hm
  obtain ⟨r, hr, hfr, hheadr⟩ := tripleFibre u hu x hx
  obtain ⟨s, hs, hfs, hheads⟩ := tripleFibre u hu y hy
  have hheadsNe : r.headD 0 ≠ s.headD 0 := by
    intro he
    exact hne (((hfr _).1 hheadr).symm.trans (he ▸ (hfs _).1 hheads))
  rcases lt_or_gt_of_ne hheadsNe with hlt | hgt
  · exact ⟨⟨x, y, r, s, hr, hs, hfr, hfs, hne, hx, hy, hlt⟩⟩
  · exact ⟨⟨y, x, s, r, hs, hr, hfs, hfr, hne.symm, hy, hx, hgt⟩⟩

private theorem tripleDisjoint {u : Index → Label} (p : TriplePair u) (i : Index)
    (hi : i ∈ p.second) : i ∉ p.first := by
  intro hj
  exact p.distinct (((p.firstFibre _).1 hj).symm.trans ((p.secondFibre _).1 hi))

private theorem groupedCorrect (u : Index → Label) (gs : List (List Index))
    (hf : ∀ s ∈ gs, ∃ x, IsFibre u x s)
    (hc : ∀ x, 2 ≤ degree u x → ∃ s ∈ gs, IsFibre u x s) (i j : Index) :
    u i = u j ↔ Grouped gs i j := by
  constructor
  · intro he
    by_cases hn : i = j
    · exact Or.inl hn
    have hsub : ({i, j} : Finset Index) ⊆ fibre u (u i) := by
      intro k hk
      rcases (show k = i ∨ k = j by simpa using hk) with rfl | rfl <;> simp [fibre, he]
    have hdeg : 2 ≤ degree u (u i) := by
      simpa [hn] using Finset.card_le_card hsub
    obtain ⟨s, hs, hfs⟩ := hc (u i) hdeg
    exact Or.inr ⟨s, hs, (hfs i).2 rfl, (hfs j).2 he.symm⟩
  · rintro (rfl | ⟨s, hs, hi, hj⟩)
    · rfl
    · obtain ⟨x, hx⟩ := hf s hs
      exact ((hx i).1 hi).trans ((hx j).1 hj).symm

private theorem fourGroups (u : Index → Label) (r s : List Index) (x y : Label)
    (hr : IsFibre u x r) (hs : IsFibre u y s) (t : TriplePair u)
    (hdeg : ∀ z, degree u z = 1 ∨ degree u z = 2 ∨ degree u z = 3)
    (htwo : ∀ z, degree u z = 2 ↔ z = x ∨ z = y)
    (hthree : (Finset.univ.filter (fun x => degree u x = 3)).card = 2) :
    ∀ i j, u i = u j ↔ Grouped [r, s, t.first, t.second] i j := by
  apply groupedCorrect
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    exacts [⟨x, hr⟩, ⟨y, hs⟩, ⟨t.x, t.firstFibre⟩, ⟨t.y, t.secondFibre⟩]
  · intro z hz
    rcases hdeg z with h | h | h
    · omega
    · rcases (htwo z).1 h with rfl | rfl
      · exact ⟨r, by simp, hr⟩
      · exact ⟨s, by simp, hs⟩
    · rcases (twoLabels u 3 hthree t.x t.y t.distinct t.firstDegree t.secondDegree z).1 h with
        rfl | rfl
      · exact ⟨t.first, by simp, t.firstFibre⟩
      · exact ⟨t.second, by simp, t.secondFibre⟩

private theorem degreeOfTriple {u : Index → Label} (t : TriplePair u) (i : Index) :
    i ∈ t.first ∨ i ∈ t.second → degree u (u i) = 3 := by
  rintro (h | h)
  · rw [(t.firstFibre i).1 h, t.firstDegree]
  · rw [(t.secondFibre i).1 h, t.secondDegree]

end UuCyclic

namespace UuCyclic

-- Count points with three unmarked values in each row and column to force the block fibres.
private theorem forcedStructure : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock4 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
  let Blk : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    ProfOf (tB L) = (6, 2, 2, 0) → ProfOf (tC L) = (6, 2, 2, 0) →
    (∀ b, tB L b = 1 ∨ tB L b = 2 ∨ tB L b = 3) ∧
    (∀ c, tC L c = 1 ∨ tC L c = 2 ∨ tC L c = 3) ∧
    (∀ p ∈ Blk L, ((tB L p.1 = 3) → tC L p.2 = 1) ∧ ((tC L p.2 = 3) → tB L p.1 = 1) ∧
      ((tB L p.1 = 2) ↔ (tC L p.2 = 2))))) := by
  classical
  dsimp only
  intro L hArray hBlock _ hProfileB hProfileC
  let BlockPoint (p : Fin 10 × Fin 10) :=
    (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4
  let FarPoint (p : Fin 10 × Fin 10) :=
    4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val
  have fibre (index : Fin 10 × Fin 10 → Fin 10)
      (hIndex : ∀ a : Fin 3, Function.Bijective (fun p => (index p, L a p)))
      (i : Fin 10) :
      1 ≤ ((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card ∧
      ((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card ≤ 4 ∧
      ((Finset.univ.filter FarPoint).filter (fun p => index p = i)).card =
        2 * (((Finset.univ.filter BlockPoint).filter (fun p => index p = i)).card - 1) := by
    let S := Finset.univ.filter (fun p => index p = i)
    have memS (p) : p ∈ S ↔ index p = i := by simp [S]
    have cardOn (a : Fin 3) (T : Finset (Fin 10)) :
        (S.filter (fun p => L a p ∈ T)).card = T.card := by
      refine Finset.card_bij (fun p _ => L a p) ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro p hp q hq he
        have hp' := (memS p).mp (Finset.mem_filter.mp hp).1
        have hq' := (memS q).mp (Finset.mem_filter.mp hq).1
        exact (hIndex a).1 (Prod.ext (hp'.trans hq'.symm) he)
      · intro v hv
        obtain ⟨p, hp⟩ := (hIndex a).2 (i, v)
        have hpi : index p = i := congrArg Prod.fst hp
        have hpv : L a p = v := congrArg Prod.snd hp
        exact ⟨p, Finset.mem_filter.mpr ⟨(memS p).mpr hpi, hpv ▸ hv⟩, hpv⟩
    have size : S.card = 10 := by
      simpa using cardOn 0 Finset.univ
    have markedSize (a : Fin 3) : (S.filter (fun p => (L a p).val < 4)).card = 4 := by
      simpa [Finset.mem_Iio, Fin.lt_def] using cardOn a (Finset.Iio (4 : Fin 10))
    have pointCount (p : Fin 10 × Fin 10) :
        (if FarPoint p then 1 else 0) +
          (if (L 0 p).val < 4 then 1 else 0) +
          (if (L 1 p).val < 4 then 1 else 0) +
          (if (L 2 p).val < 4 then 1 else 0) =
          1 + 2 * (if BlockPoint p then 1 else 0 : ℕ) := by
      have saturated := hBlock p
      simp only [FarPoint, BlockPoint, ← Nat.not_lt]
      by_cases h0 : (L 0 p).val < 4 <;>
        by_cases h1 : (L 1 p).val < 4 <;>
        by_cases h2 : (L 2 p).val < 4 <;>
        simp [h0, h1, h2] at saturated ⊢
    have summed :=
      Finset.sum_congr (s₁ := S) rfl (fun p _ => pointCount p)
    have count :
        (S.filter FarPoint).card + (S.filter (fun p => (L 0 p).val < 4)).card +
          (S.filter (fun p => (L 1 p).val < 4)).card +
          (S.filter (fun p => (L 2 p).val < 4)).card =
        S.card + 2 * (S.filter BlockPoint).card := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using summed
    have upper : (S.filter BlockPoint).card ≤ 4 := by
      calc
        (S.filter BlockPoint).card ≤ (S.filter (fun p => (L 0 p).val < 4)).card :=
          Finset.card_le_card (fun p hp =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
        _ = 4 := markedSize 0
    rw [size, markedSize 0, markedSize 1, markedSize 2] at count
    rw [Finset.filter_comm Finset.univ (p := BlockPoint) (q := fun p => index p = i),
      Finset.filter_comm Finset.univ (p := FarPoint) (q := fun p => index p = i)]
    change 1 ≤ (S.filter BlockPoint).card ∧ (S.filter BlockPoint).card ≤ 4 ∧
      (S.filter FarPoint).card = 2 * ((S.filter BlockPoint).card - 1)
    omega
  let B := Finset.univ.filter BlockPoint
  let F := Finset.univ.filter FarPoint
  let t (i : Fin 10 × Fin 10 → Fin 10) (x : Fin 10) :=
    (B.filter (fun p => i p = x)).card
  let labels (P : Fin 10 → Prop) [DecidablePred P] := Finset.univ.filter P
  have memLabels (P : Fin 10 → Prop) [DecidablePred P] (x : Fin 10) : x ∈ labels P ↔ P x := by
    simp [labels]
  let singles (i : Fin 10 × Fin 10 → Fin 10) := labels (fun x => t i x = 1)
  let multis (i : Fin 10 × Fin 10 → Fin 10) := labels (fun x => 2 ≤ t i x)
  let triples (i : Fin 10 × Fin 10 → Fin 10) := labels (fun x => t i x = 3)
  have degreeB := fibre Prod.fst hArray.1
  have degreeC := fibre Prod.snd hArray.2.1
  have profile (i : Fin 10 × Fin 10 → Fin 10)
      (bounds : ∀ x, 1 ≤ t i x ∧ t i x ≤ 4)
      (hProf : ((singles i).card, (labels (fun x => t i x = 2)).card,
        (triples i).card, (labels (fun x => t i x = 4)).card) = (6, 2, 2, 0)) :
      (∀ x, t i x = 1 ∨ t i x = 2 ∨ t i x = 3) ∧
        (singles i).card = 6 ∧ (multis i).card = 4 ∧ (triples i).card = 2 := by
    have one : (singles i).card = 6 := congrArg Prod.fst hProf
    have three : (triples i).card = 2 := congrArg (fun p => p.2.2.1) hProf
    have four : (labels (fun x => t i x = 4)).card = 0 :=
      congrArg (fun p => p.2.2.2) hProf
    have values (x : Fin 10) : t i x = 1 ∨ t i x = 2 ∨ t i x = 3 := by
      have hx : t i x ≠ 4 := by
        intro he
        have hp : 0 < (labels (fun y => t i y = 4)).card :=
          Finset.card_pos.mpr ⟨x, (memLabels _ _).2 he⟩
        omega
      have hb := bounds x
      omega
    have complement : labels (fun x => ¬ t i x = 1) = multis i := by
      ext x
      change x ∈ labels _ ↔ x ∈ labels _
      rw [memLabels, memLabels]
      have hb := bounds x
      omega
    have partition : (singles i).card + (labels (fun x => ¬ t i x = 1)).card = 10 := by
      simpa only [singles, labels, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10)))
          (fun x => t i x = 1)
    rw [complement] at partition
    exact ⟨values, one, by omega, three⟩
  obtain ⟨valuesB, singlesB, multisB, triplesB⟩ :=
    profile Prod.fst (fun x => ⟨(degreeB x).1, (degreeB x).2.1⟩) hProfileB
  obtain ⟨valuesC, singlesC, multisC, triplesC⟩ :=
    profile Prod.snd (fun x => ⟨(degreeC x).1, (degreeC x).2.1⟩) hProfileC
  let farFibre (i : Fin 10 × Fin 10 → Fin 10) (x : Fin 10) :=
    F.filter (fun p => i p = x)
  have farMulti (i : Fin 10 × Fin 10 → Fin 10)
      (degree : ∀ x, (farFibre i x).card = 2 * (t i x - 1))
      (p : Fin 10 × Fin 10) (hp : p ∈ F) : 2 ≤ t i (i p) := by
    have hmem : p ∈ farFibre i (i p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
    have hdeg := degree (i p)
    omega
  have farMultiB := farMulti Prod.fst (fun x => (degreeB x).2.2)
  have farMultiC := farMulti Prod.snd (fun x => (degreeC x).2.2)
  have farThree (i j : Fin 10 × Fin 10 → Fin 10)
      (joint : Function.Injective (fun p => (i p, j p)))
      (degree : ∀ x, (farFibre i x).card = 2 * (t i x - 1))
      (multi : ∀ p ∈ F, 2 ≤ t j (j p))
      (size : (multis j).card = 4)
      (p : Fin 10 × Fin 10) (hp : t i (i p) = 3) (hq : 2 ≤ t j (j p)) : p ∈ F := by
    let S := farFibre i (i p)
    have hinj : Set.InjOn j S := by
      intro a ha b hb he
      exact joint (Prod.ext
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he)
    have image : S.image j = multis j := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hx
        exact (memLabels _ _).2 (multi q (Finset.mem_filter.mp hqS).1)
      · rw [Finset.card_image_of_injOn hinj, size]
        change 4 ≤ (farFibre i (i p)).card
        rw [degree, hp]
    have hjp : j p ∈ S.image j := by
      rw [image]
      exact (memLabels _ _).2 hq
    obtain ⟨q, hqS, hjq⟩ := Finset.mem_image.mp hjp
    obtain ⟨hqF, hiq⟩ := Finset.mem_filter.mp hqS
    have he : q = p := joint (Prod.ext hiq hjq)
    exact he ▸ hqF
  have jointBC : Function.Injective (fun p : Fin 10 × Fin 10 => (p.1, p.2)) :=
    fun _ _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have jointCB : Function.Injective (fun p : Fin 10 × Fin 10 => (p.2, p.1)) :=
    fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have farThreeB :=
    farThree Prod.fst Prod.snd jointBC (fun x => (degreeB x).2.2) farMultiC multisC
  have farThreeC :=
    farThree Prod.snd Prod.fst jointCB (fun x => (degreeC x).2.2) farMultiB multisB
  have blockSingle (i j : Fin 10 × Fin 10 → Fin 10)
      (values : ∀ x, t j x = 1 ∨ t j x = 2 ∨ t j x = 3)
      (force : ∀ p, t i (i p) = 3 → 2 ≤ t j (j p) → p ∈ F)
      (p : Fin 10 × Fin 10) (hp : p ∈ B) (hi : t i (i p) = 3) : t j (j p) = 1 := by
    have hno : ¬ 2 ≤ t j (j p) := by
      intro hj
      have hFar : FarPoint p := (Finset.mem_filter.mp (force p hi hj)).2
      have hBlk : BlockPoint p := (Finset.mem_filter.mp hp).2
      exact (Nat.not_lt_of_ge hFar.1) hBlk.1
    rcases values (j p) with h | h | h <;> omega
  have blockSingleB := blockSingle Prod.fst Prod.snd valuesC farThreeB
  have blockSingleC := blockSingle Prod.snd Prod.fst valuesB farThreeC
  have singleOccupied (i j : Fin 10 × Fin 10 → Fin 10)
      (size3 : (triples i).card = 2) (size1 : (singles j).card = 6)
      (support : ∀ p ∈ B, t i (i p) = 3 → t j (j p) = 1)
      (p : Fin 10 × Fin 10) (hp : p ∈ B) (hj : t j (j p) = 1) : t i (i p) = 3 := by
    let S := B.filter (fun q => t i (i q) = 3)
    have unique (q r : Fin 10 × Fin 10) (hq : q ∈ B) (hr : r ∈ B)
        (he : j q = j r) (hsize : t j (j q) = 1) : q = r := by
      have hle : (B.filter (fun a => j a = j q)).card ≤ 1 := hsize.le
      exact Finset.card_le_one.mp hle q (Finset.mem_filter.mpr ⟨hq, rfl⟩)
        r (Finset.mem_filter.mpr ⟨hr, he.symm⟩)
    have hinj : Set.InjOn j S := by
      intro q hq r hr he
      obtain ⟨hqB, hq3⟩ := Finset.mem_filter.mp hq
      exact unique q r hqB (Finset.mem_filter.mp hr).1 he (support q hqB hq3)
    have hcard : S.card = 6 := by
      have hsum := Finset.sum_card_fiberwise_eq_card_filter B (triples i) i
      have hfilter : B.filter (fun q => i q ∈ triples i) = S := by
        ext q
        simp only [S, Finset.mem_filter, triples, memLabels]
      rw [hfilter] at hsum
      rw [← hsum]
      calc
        (∑ x ∈ triples i, (B.filter (fun q => i q = x)).card) =
            ∑ _x ∈ triples i, (3 : ℕ) :=
          Finset.sum_congr rfl (fun x hx => (memLabels _ _).1 hx)
        _ = 6 := by simp [size3]
    have image : S.image j = singles j := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hqB, hq3⟩ := Finset.mem_filter.mp hqS
        exact (memLabels _ _).2 (support q hqB hq3)
      · rw [Finset.card_image_of_injOn hinj, size1, hcard]
    have hjp : j p ∈ S.image j := by
      rw [image]
      exact (memLabels _ _).2 hj
    obtain ⟨q, hqS, he⟩ := Finset.mem_image.mp hjp
    obtain ⟨hqB, hq3⟩ := Finset.mem_filter.mp hqS
    have hpq : p = q := unique p q hp hqB he.symm hj
    exact hpq.symm ▸ hq3
  have occupiedC := singleOccupied Prod.fst Prod.snd triplesB singlesC blockSingleB
  have occupiedB := singleOccupied Prod.snd Prod.fst triplesC singlesB blockSingleC
  refine ⟨valuesB, valuesC, ?_⟩
  change ∀ p ∈ B, (t Prod.fst p.1 = 3 → t Prod.snd p.2 = 1) ∧
    (t Prod.snd p.2 = 3 → t Prod.fst p.1 = 1) ∧
    (t Prod.fst p.1 = 2 ↔ t Prod.snd p.2 = 2)
  intro p hp
  refine ⟨blockSingleB p hp, blockSingleC p hp, ?_, ?_⟩
  · intro hb
    rcases valuesC p.2 with hc | hc | hc
    · have := occupiedC p hp hc
      omega
    · exact hc
    · have := blockSingleC p hp hc
      omega
  · intro hc
    rcases valuesB p.1 with hb | hb | hb
    · have := occupiedB p hp hb
      omega
    · exact hb
    · have := blockSingleB p hp hb
      omega

end UuCyclic

namespace UuCyclic

private theorem classify (p : Index → Point) (hp : Extends p)
    (hrow : (p 0).1 = (p 5).1)
    (hzero : degree (Prod.fst ∘ p) (p 0).1 = 2)
    (rValues : ∀ x, degree (Prod.fst ∘ p) x = 1 ∨ degree (Prod.fst ∘ p) x = 2 ∨
      degree (Prod.fst ∘ p) x = 3)
    (cValues : ∀ x, degree (Prod.snd ∘ p) x = 1 ∨ degree (Prod.snd ∘ p) x = 2 ∨
      degree (Prod.snd ∘ p) x = 3)
    (rTwo : (Finset.univ.filter (fun x => degree (Prod.fst ∘ p) x = 2)).card = 2)
    (cTwo : (Finset.univ.filter (fun x => degree (Prod.snd ∘ p) x = 2)).card = 2)
    (rThree : (Finset.univ.filter (fun x => degree (Prod.fst ∘ p) x = 3)).card = 2)
    (cThree : (Finset.univ.filter (fun x => degree (Prod.snd ∘ p) x = 3)).card = 2)
    (hshape : ∀ i, let r := degree (Prod.fst ∘ p) (p i).1
                   let c := degree (Prod.snd ∘ p) (p i).2
                   (r = 3 → c = 1) ∧ (c = 3 → r = 1) ∧ (r = 2 ↔ c = 2)) :
    Extends rep0 ∨ Extends rep1 := by
  let u := Prod.fst ∘ p
  let v := Prod.snd ∘ p
  have hi := extendsInj p hp
  change u 0 = u 5 at hrow
  change degree u (u 0) = 2 at hzero
  have h5 : degree u (u 5) = 2 := hrow ▸ hzero
  have hv0 : degree v (v 0) = 2 := (hshape 0).2.2.1 hzero
  have hv5 : degree v (v 5) = 2 := (hshape 5).2.2.1 h5
  have h05 : (0 : Index) ≠ 5 := by decide
  have colNe : v 0 ≠ v 5 := fun h => h05 (hi (Prod.ext hrow h))
  obtain ⟨b, hb0, hb⟩ := partner v (v 0) hv0 0 rfl
  obtain ⟨c, hc5, hc⟩ := partner v (v 5) hv5 5 rfl
  have hb5 : b ≠ 5 := fun h => colNe (h ▸ hb.symm)
  have hc0 : c ≠ 0 := fun h => colNe (h ▸ hc)
  have hbc : b ≠ c := fun h => colNe (hb.symm.trans ((congrArg v h).trans hc))
  have hbrow : u b ≠ u 0 := fun h => hb0 (hi (Prod.ext h hb))
  have hcrow : u c ≠ u 0 := fun h => hc5 (hi (Prod.ext (h.trans hrow) hc))
  have hbdeg : degree u (u b) = 2 := (hshape b).2.2.2 (show degree v (v b) = 2 by rw [hb]; exact hv0)
  have hcdeg : degree u (u c) = 2 := (hshape c).2.2.2 (show degree v (v c) = 2 by rw [hc]; exact hv5)
  have hrowTwo := twoLabels u 2 rTwo (u 0) (u b) hbrow.symm hzero hbdeg
  have hcolTwo := twoLabels v 2 cTwo (v 0) (v 5) colNe hv0 hv5
  have hcbrow : u c = u b := ((hrowTwo _).1 hcdeg).resolve_left hcrow
  have hrect : rectangle b c := by
    refine ⟨?_, colUnlinked p hp 0 b hb0.symm hb.symm,
      colUnlinked p hp 5 c hc5.symm hc.symm, rowUnlinked p hp b c hbc hcbrow.symm⟩
    simp [List.nodup_cons, h05, hb0.symm, hb5.symm, hc0.symm, hc5.symm, hbc]
  obtain ⟨rt⟩ := triplePair u (rowUnlinked p hp) rThree
  obtain ⟨ct⟩ := triplePair v (colUnlinked p hp) cThree
  let pat : Pattern := ⟨b, c, rt.first, rt.second, ct.first, ct.second⟩
  have rowOk := fourGroups u [0, 5] [b, c] (u 0) (u b)
    (pairFibre u 0 5 h05 hrow.symm hzero) (pairFibre u b c hbc hcbrow hbdeg)
    rt rValues hrowTwo rThree
  have colOk := fourGroups v [0, b] [5, c] (v 0) (v 5)
    (pairFibre v 0 b hb0.symm hb hv0) (pairFibre v 5 c hc5.symm hc hv5)
    ct cValues hcolTwo cThree
  have rectDegree (i : Index) (h : i ∈ [0, 5, b, c]) : degree u (u i) = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [hzero, h5, hbdeg, hcdeg]
  have rowAvailable (s : List Index) (hs : s ∈ triples) (hpart : s = rt.first ∨ s = rt.second) :
      s ∈ available [0, 5, b, c] := by
    apply memAvailable _ _ hs
    intro i hi' hrect'
    have hdeg := rectDegree i hrect'
    have hthree := degreeOfTriple rt i (by rcases hpart with rfl | rfl <;> tauto)
    omega
  have colAvailable (s : List Index) (hs : s ∈ triples) (hpart : s = ct.first ∨ s = ct.second) :
      s ∈ available (rt.second ++ (rt.first ++ [0, 5, b, c])) := by
    apply memAvailable _ _ hs
    intro i hi' hused
    have hthree := degreeOfTriple ct i (by rcases hpart with rfl | rfl <;> tauto)
    have hone : degree u (u i) = 1 := (hshape i).2.1 hthree
    simp only [List.mem_append] at hused
    rcases hused with h | h | h
    · have := degreeOfTriple rt i (Or.inr h)
      omega
    · have := degreeOfTriple rt i (Or.inl h)
      omega
    · have := rectDegree i h
      omega
  have hr₀ := rowAvailable rt.first rt.firstMem (Or.inl rfl)
  have hr₁ : rt.second ∈ available (rt.first ++ [0, 5, b, c]) := by
    apply memAvailable _ _ rt.secondMem
    intro i hi' hused
    rcases List.mem_append.mp hused with h | h
    · exact tripleDisjoint rt i hi' h
    · exact availableDisjoint (rowAvailable rt.second rt.secondMem (Or.inr rfl)) i hi' h
  have hc₀ := colAvailable ct.first ct.firstMem (Or.inl rfl)
  have hc₁ : ct.second ∈ available (ct.first ++ (rt.second ++ (rt.first ++ [0, 5, b, c]))) := by
    apply memAvailable _ _ ct.secondMem
    intro i hi' hused
    rcases List.mem_append.mp hused with h | h
    · exact tripleDisjoint ct i hi' h
    · exact availableDisjoint (colAvailable ct.second ct.secondMem (Or.inr rfl)) i hi' h
  have hmem : pat ∈ enumerate b := by
    unfold enumerate
    apply List.mem_flatMap.mpr
    refine ⟨c, List.mem_finRange _, ?_⟩
    simp only [ite_eq_left hrect]
    apply List.mem_flatMap.mpr
    refine ⟨rt.first, hr₀, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨rt.second, List.mem_filter.mpr ⟨hr₁, decide_eq_true rt.ordered⟩, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨ct.first, hc₀, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨ct.second, List.mem_filter.mpr ⟨hc₁, decide_eq_true ct.ordered⟩, ?_⟩
    exact List.mem_singleton.mpr rfl
  obtain ⟨cert, hcert, hpat⟩ := findCertificate pat hmem
  obtain ⟨hm, hmatch⟩ := checkedCertificate cert hcert
  have result := useCertificate cert hm hmatch p hp
    (by rw [hpat]; exact rowOk) (by rw [hpat]; exact colOk)
  cases h : cert.second
  · exact Or.inl (by simpa only [h, Bool.false_eq_true, ite_false] using result)
  · exact Or.inr (by simpa only [h, ite_true] using result)

private def Closed (L : Levels) : Prop :=
  ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
    (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
    (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))

private def block (L : Levels) : Finset Point :=
  Finset.univ.filter (fun p : Point => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)

private def trace (L : Levels) (u : Point → Label) (x : Label) : ℕ :=
  ((block L).filter (fun p => u p = x)).card

private def profile (t : Label → ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((Finset.univ.filter (fun x : Label => t x = 1)).card,
   (Finset.univ.filter (fun x : Label => t x = 2)).card,
   (Finset.univ.filter (fun x : Label => t x = 3)).card,
   (Finset.univ.filter (fun x : Label => t x = 4)).card)

private theorem sample (L : Levels) (hL : IsArray L) (hC : Closed L)
    (hcyc : ∀ p ∈ block L, (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 4) :
    ∃ p : Index → Point, Extends p ∧ ∀ q, q ∈ block L ↔ ∃ i, p i = q := by
  classical
  have h01 := hL.2.2 0 1 (by decide)
  let p (i : Index) := Classical.choose (h01.2 (value i 0, value i 1))
  have hv (i : Index) : (L 0 (p i), L 1 (p i)) = (value i 0, value i 1) :=
    Classical.choose_spec (h01.2 (value i 0, value i 1))
  have h0 (i : Index) : L 0 (p i) = value i 0 := congrArg Prod.fst (hv i)
  have h1 (i : Index) : L 1 (p i) = value i 1 := congrArg Prod.snd (hv i)
  have marked (i : Index) (a : Axis) : (value i a).val < 4 := (small i a).isLt
  have hmem (i : Index) : p i ∈ block L := by
    have h₀ : (L 0 (p i)).val < 4 := (h0 i).symm ▸ marked i 0
    have h₁ : (L 1 (p i)).val < 4 := (h1 i).symm ▸ marked i 1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, h₁, (hC (p i)).1 ⟨h₀, h₁⟩⟩
  have h2 (i : Index) : L 2 (p i) = value i 2 := by
    apply Fin.ext
    rw [hcyc _ (hmem i), h0, h1]
    rfl
  refine ⟨p, ⟨L, hL, ?_⟩, ?_⟩
  · intro i a
    fin_cases a
    exacts [h0 i, h1 i, h2 i]
  · intro q
    constructor
    · intro hq
      obtain ⟨_, hq₀, hq₁, _⟩ := Finset.mem_filter.mp hq
      let i : Index := ⟨4 * (L 0 q).val + (L 1 q).val, by omega⟩
      refine ⟨i, h01.1 ((hv i).trans (Prod.ext ?_ ?_))⟩
      · apply Fin.ext
        change (4 * (L 0 q).val + (L 1 q).val) / 4 = (L 0 q).val
        omega
      · apply Fin.ext
        change (4 * (L 0 q).val + (L 1 q).val) % 4 = (L 1 q).val
        omega
    · rintro ⟨i, rfl⟩
      exact hmem i

private theorem degreeTrace (L : Levels) (p : Index → Point) (hp : Extends p)
    (hmem : ∀ q, q ∈ block L ↔ ∃ i, p i = q) (u : Point → Label) (x : Label) :
    degree (u ∘ p) x = trace L u x := by
  apply Finset.card_bij (fun i _ => p i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(hmem _).2 ⟨i, rfl⟩, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact extendsInj p hp h
  · intro q hq
    obtain ⟨hq', hqx⟩ := Finset.mem_filter.mp hq
    obtain ⟨i, rfl⟩ := (hmem _).1 hq'
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx⟩, rfl⟩

private theorem reduce (L : Levels) (hL : IsArray L) (hC : Closed L)
    (hcard : (block L).card = 16)
    (hcyc : ∀ p ∈ block L, (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 4)
    (hR : profile (trace L Prod.fst) = (6, 2, 2, 0))
    (hS : profile (trace L Prod.snd) = (6, 2, 2, 0)) :
    Extends rep0 ∨ Extends rep1 := by
  obtain ⟨rValues, cValues, shape⟩ := forcedStructure L hL hC hcard hR hS
  obtain ⟨p, hp, hmem⟩ := sample L hL hC hcyc
  have rTwo : (Finset.univ.filter (fun x => trace L Prod.fst x = 2)).card = 2 :=
    congrArg (fun z => z.2.1) hR
  have hex : ∃ x, trace L Prod.fst x = 2 := by
    have hpos : 0 < (Finset.univ.filter (fun x => trace L Prod.fst x = 2)).card := by
      rw [rTwo]
      decide
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  obtain ⟨x, hx⟩ := hex
  have hdeg : degree (Prod.fst ∘ p) x = 2 := (degreeTrace L p hp hmem _ _).trans hx
  obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.mp hdeg
  have hi : (p i).1 = x := by
    have hm : i ∈ fibre (Prod.fst ∘ p) x := by simp [hset]
    exact (Finset.mem_filter.mp hm).2
  have hj : (p j).1 = x := by
    have hm : j ∈ fibre (Prod.fst ∘ p) x := by simp [hset]
    exact (Finset.mem_filter.mp hm).2
  obtain ⟨e, he, hei, hej⟩ := normalize p hp i j hij (hi.trans hj.symm)
  let q := p ∘ e
  have hqmem (pt : Point) : pt ∈ block L ↔ ∃ a, q a = pt := by
    rw [hmem]
    exact ⟨fun ⟨a, ha⟩ => ⟨e.symm a, by simpa [q] using ha⟩,
      fun ⟨a, ha⟩ => ⟨e a, ha⟩⟩
  have dr := degreeTrace L q he hqmem Prod.fst
  have dc := degreeTrace L q he hqmem Prod.snd
  have hcTwo : (Finset.univ.filter (fun x => trace L Prod.snd x = 2)).card = 2 :=
    congrArg (fun z => z.2.1) hS
  have hrThree : (Finset.univ.filter (fun x => trace L Prod.fst x = 3)).card = 2 :=
    congrArg (fun z => z.2.2.1) hR
  have hcThree : (Finset.univ.filter (fun x => trace L Prod.snd x = 3)).card = 2 :=
    congrArg (fun z => z.2.2.1) hS
  refine classify q he ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [q, hei, hej] using hi.trans hj.symm
  · rw [dr, show (q 0).1 = x by simpa [q, hei] using hi]
    exact hx
  · intro y
    simpa only [dr, trace, block] using rValues y
  · intro y
    simpa only [dc, trace, block] using cValues y
  · simpa only [dr] using rTwo
  · simpa only [dc] using hcTwo
  · simpa only [dr] using hrThree
  · simpa only [dc] using hcThree
  · intro a
    simpa only [dr, dc, trace, block] using shape (q a) ((hqmem _).2 ⟨a, rfl⟩)

end UuCyclic

theorem Conjectures.MolsTen.UuCyclicOrbitReduction : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock4 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
  let Blk : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  let IsCyclicBlock : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk L → (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 4
  let cyclicVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let cyclic0 : Fin 16 → Point := ![(4,1),(0,4),(5,0),(1,5),(1,6),(2,3),(0,7),(3,2),(0,8),(6,1),(1,9),(7,0),(2,2),(8,0),(3,3),(9,1)]
  let cyclic1 : Fin 16 → Point := ![(4,0),(0,4),(1,5),(2,3),(5,1),(2,2),(0,6),(1,7),(0,8),(6,0),(7,1),(3,2),(1,9),(3,3),(8,0),(9,1)]
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    IsCyclicBlock L → ProfOf (tB L) = (6, 2, 2, 0) → ProfOf (tC L) = (6, 2, 2, 0) →
    ∃ L' : Levels, IsArray L' ∧
      ((∀ x : Fin 16, ∀ a : Axis, L' a (cyclic0 x) = cyclicVal x a) ∨
       (∀ x : Fin 16, ∀ a : Axis, L' a (cyclic1 x) = cyclicVal x a)))) := by
  classical
  dsimp only
  intro L hL hC hcard hcyc hR hS
  rcases UuCyclic.reduce L hL hC hcard hcyc hR hS with ⟨L', hL', hv⟩ | ⟨L', hL', hv⟩
  · exact ⟨L', hL', Or.inl hv⟩
  · exact ⟨L', hL', Or.inr hv⟩
