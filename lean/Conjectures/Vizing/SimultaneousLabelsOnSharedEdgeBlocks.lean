import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

open Finset
open scoped Classical

namespace VizingShared

variable {V : Type}

private def closed (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

private def cov (G : SimpleGraph V) (X : Finset V) (v : V) : Prop :=
  ∃ x ∈ X, closed G x v

private theorem closed_symm {G : SimpleGraph V} {x y : V} :
    closed G x y → closed G y x :=
  fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

private theorem cov_mono {G : SimpleGraph V} {X Y : Finset V} {v : V}
    (h : X ⊆ Y) : cov G X v → cov G Y v :=
  fun ⟨x,hx,hv⟩ => ⟨x,h hx,hv⟩

variable [DecidableEq V]

private theorem outside_pair {X : Finset V} (hX : 3 ≤ X.card) (a b : V) :
    ∃ x ∈ X, x ≠ a ∧ x ≠ b := by
  by_contra! h
  have hsub : X ⊆ {a,b} := fun x hx => by
    by_cases he : x = a
    · simp [he]
    · simp [h x hx he]
  have hle := card_le_card hsub
  have ht : ({a,b} : Finset V).card ≤ 2 := by
    simpa using card_insert_le a ({b} : Finset V)
  omega

private theorem two_of_card {X : Finset V} (h : X.card = 2) :
    ∃ a b, a ≠ b ∧ X = {a,b} := by
  simpa [and_comm] using (Finset.card_eq_two.mp h)

private structure Block (G : SimpleGraph V) (A B T : Finset V) (c d : V)
    (e : V → Finset V) : Prop where
  large : 3 ≤ A.card
  ab : ∀ ⦃x⦄, x ∈ A → x ∉ B
  tb : T ⊆ B
  cd : c ≠ d
  ca : c ∉ A
  cb : c ∉ B
  da : d ∉ A
  db : d ∉ B
  idx : ∀ b ∈ B, e b ⊆ A ∧ (e b).card = 2
  edges : ∀ Z : Finset V, Z ⊆ A → Z.card = 2 → ∃! b, b ∈ B ∧ e b = Z
  meets : ∀ a ∈ A, ∃ b ∈ T, a ∈ e b
  minimal : ∀ b ∈ T, ¬ (∀ a ∈ A, ∃ t ∈ T.erase b, a ∈ e t)
  atC : ∀ x, closed G x c ↔ x = c ∨ x ∈ A
  atD : ∀ x, closed G x d ↔ x = d ∨ x ∈ A
  atA : ∀ a ∈ A, ∀ x, closed G x a ↔ x = a ∨ x = c ∨ x = d ∨ x ∈ B ∧ a ∉ e x
  atB : ∀ b ∈ B, ∀ x ∈ A ∪ {c,d} ∪ B,
    closed G x b ↔ x ∈ B ∨ x ∈ A ∧ x ∉ e b
  atT : ∀ b ∈ T, ∀ x, closed G x b ↔ x ∈ B ∨ x ∈ A ∧ x ∉ e b

namespace Block

variable {G : SimpleGraph V} {A B T : Finset V} {c d : V} {e : V → Finset V}
variable (K : Block G A B T c d e)
include K

private theorem indexPair {a u : V} (ha : a ∈ A) (hu : u ∈ A) (hh : a ≠ u) :
    ∃ b ∈ B, e b = {a,u} := by
  obtain ⟨b,hb,_⟩ := K.edges {a,u} (by simp [insert_subset,ha,hu]) (by simp [hh])
  exact ⟨b,hb⟩

private theorem indexAvoid {a : V} (_ha : a ∈ A) : ∃ b ∈ B, a ∉ e b := by
  obtain ⟨u,hu,hua,_⟩ := outside_pair K.large a a
  obtain ⟨v,hv,hva,hvu⟩ := outside_pair K.large a u
  obtain ⟨b,hb,he⟩ := K.indexPair hv hu hvu
  exact ⟨b,hb,by simp [he,hva.symm,hua.symm]⟩

private theorem tNonempty : T.Nonempty := by
  obtain ⟨a,ha,_,_⟩ := outside_pair K.large c c
  obtain ⟨b,hb,_⟩ := K.meets a ha
  exact ⟨b,hb⟩

private theorem freeNonempty : (B \ T).Nonempty := by
  obtain ⟨a,ha,_,_⟩ := outside_pair K.large c c
  obtain ⟨u,hu,hua,_⟩ := outside_pair K.large a a
  obtain ⟨v,hv,hva,hvu⟩ := outside_pair K.large a u
  obtain ⟨b,hb,he⟩ := K.indexPair ha hu hua.symm
  obtain ⟨t,ht,hf⟩ := K.indexPair ha hv hva.symm
  obtain ⟨w,hw,hg⟩ := K.indexPair hu hv hvu.symm
  by_contra hn
  have all : B ⊆ T := by
    intro x hx
    by_contra hx'
    exact hn ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩
  have hbt : b ≠ t := by
    intro h
    have : u ∈ e t := h ▸ (by simp [he] : u ∈ e b)
    simp [hf,hua,hvu.symm] at this
  have hbw : b ≠ w := by
    intro h
    have : a ∈ e w := h ▸ (by simp [he] : a ∈ e b)
    simp [hg,hua.symm,hva.symm] at this
  apply K.minimal b (all hb)
  intro x hx
  obtain ⟨z,hz,hxz⟩ := K.meets x hx
  by_cases hz' : z = b
  · subst z
    simp [he] at hxz
    rcases hxz with rfl|rfl
    · exact ⟨t,mem_erase.mpr ⟨hbt.symm,all ht⟩,by simp [hf]⟩
    · exact ⟨w,mem_erase.mpr ⟨hbw.symm,all hw⟩,by simp [hg]⟩
  · exact ⟨z,mem_erase.mpr ⟨hz',hz⟩,hxz⟩

private theorem localC {X : Finset V} :
    cov G X c ↔ c ∈ X ∨ ∃ a ∈ X, a ∈ A := by
  constructor
  · rintro ⟨x,hx,h⟩
    rcases (K.atC _).mp h with rfl|ha
    · exact Or.inl hx
    · exact Or.inr ⟨x,hx,ha⟩
  · rintro (h|⟨x,hx,ha⟩)
    · exact ⟨c,h,(K.atC _).mpr (Or.inl rfl)⟩
    · exact ⟨x,hx,(K.atC _).mpr (Or.inr ha)⟩

private theorem localD {X : Finset V} :
    cov G X d ↔ d ∈ X ∨ ∃ a ∈ X, a ∈ A := by
  constructor
  · rintro ⟨x,hx,h⟩
    rcases (K.atD _).mp h with rfl|ha
    · exact Or.inl hx
    · exact Or.inr ⟨x,hx,ha⟩
  · rintro (h|⟨x,hx,ha⟩)
    · exact ⟨d,h,(K.atD _).mpr (Or.inl rfl)⟩
    · exact ⟨x,hx,(K.atD _).mpr (Or.inr ha)⟩

private theorem needsThree {X : Finset V}
    (hc : cov G X c) (hd : cov G X d)
    (ht : (∃ t ∈ T, t ∈ X) ∨ ∀ t ∈ T, cov G X t)
    (ha : ∀ a ∈ A, cov G X a) : 3 ≤ X.card := by
  classical
  by_contra! hcard
  have two {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) :
      ∀ x ∈ X, x = a ∨ x = b := by
    have hsub : {a,b} ⊆ X := by simp [insert_subset,ha,hb]
    have hce : ({a,b} : Finset V).card = 2 := by simp [hne]
    have he := eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    simpa [← he] using hx
  have pickT {a : V} (haa : a ∈ A) :
      ∃ b ∈ X, b ≠ a ∧ (b ∈ B ∨ b ∈ A) := by
    obtain ⟨t,htt,hat⟩ := K.meets a haa
    rcases ht with ⟨b,hbt,hbx⟩|ht
    · exact ⟨b,hbx,fun h => K.ab haa (h ▸ K.tb hbt),Or.inl (K.tb hbt)⟩
    · obtain ⟨b,hbx,hbt⟩ := ht t htt
      have hf := (K.atT t htt b).mp hbt
      exact ⟨b,hbx,by rintro rfl; exact hf.elim (K.ab haa) (fun h => h.2 hat),
        hf.imp_right And.left⟩
  by_cases hx : ∃ a ∈ X, a ∈ A
  · obtain ⟨a,hax,haa⟩ := hx
    obtain ⟨b,hbx,hba,hb⟩ := pickT haa
    have only := two hax hbx hba.symm
    rcases hb with hb|hb
    · obtain ⟨u,v,huv,he⟩ := two_of_card (K.idx b hb).2
      have hu : u ∈ e b := by simp [he]
      have hv : v ∈ e b := by simp [he]
      obtain ⟨w,hw,hwa⟩ : ∃ w ∈ e b, w ≠ a := by
        by_cases h : u = a
        · exact ⟨v,hv,fun h' => huv (h.trans h'.symm)⟩
        · exact ⟨u,hu,h⟩
      obtain ⟨x,hxx,hxw⟩ := ha w ((K.idx b hb).1 hw)
      rcases only x hxx with h|h
      · subst x
        rcases (K.atA w ((K.idx b hb).1 hw) _).mp hxw with h|h|h|h
        · exact hwa h.symm
        · exact K.ca (h ▸ haa)
        · exact K.da (h ▸ haa)
        · exact K.ab haa h.1
      · subst x
        rcases (K.atA w ((K.idx b hb).1 hw) _).mp hxw with h|h|h|h
        · exact K.ab ((K.idx b hb).1 hw) (h ▸ hb)
        · exact K.cb (h ▸ hb)
        · exact K.db (h ▸ hb)
        · exact h.2 hw
    · obtain ⟨w,hw,hwa,hwb⟩ := outside_pair K.large a b
      obtain ⟨x,hxx,hxw⟩ := ha w hw
      have hh : x ∈ A := (only x hxx).elim (fun h => h.symm ▸ haa) (fun h => h.symm ▸ hb)
      have hn : x ≠ w := fun h => (only x hxx).elim
        (fun h' => hwa (h.symm.trans h')) (fun h' => hwb (h.symm.trans h'))
      rcases (K.atA w hw x).mp hxw with h|h|h|h
      · exact hn h
      · exact K.ca (h ▸ hh)
      · exact K.da (h ▸ hh)
      · exact K.ab hh h.1
  · have hcx := (K.localC.mp hc).resolve_right hx
    have hdx := (K.localD.mp hd).resolve_right hx
    have only := two hcx hdx K.cd
    rcases ht with ⟨t,htt,htx⟩|ht
    · exact (only t htx).elim (fun h => K.cb (h ▸ K.tb htt)) (fun h => K.db (h ▸ K.tb htt))
    · obtain ⟨t,htt⟩ := K.tNonempty
      obtain ⟨x,hxx,hxt⟩ := ht t htt
      rcases only x hxx with h|h
      · subst x
        exact ((K.atT t htt c).mp hxt).elim K.cb (fun h => K.ca h.1)
      · subst x
        exact ((K.atT t htt d).mp hxt).elim K.db (fun h => K.da h.1)

end Block

private def bd (A B : Finset V) (c d : V) := A ∪ {c,d} ∪ B

private theorem bd_mem {A B : Finset V} {c d x : V} :
    x ∈ bd A B c d ↔ x ∈ A ∨ x = c ∨ x = d ∨ x ∈ B := by
  simp only [bd,mem_union,mem_insert,mem_singleton]
  tauto

private theorem bdA {A B : Finset V} {c d x : V} (h : x ∈ A) : x ∈ bd A B c d :=
  bd_mem.mpr (Or.inl h)

private theorem bdB {A B : Finset V} {c d x : V} (h : x ∈ B) : x ∈ bd A B c d :=
  bd_mem.mpr (Or.inr (Or.inr (Or.inr h)))

private theorem bdC (A B : Finset V) (c d : V) : c ∈ bd A B c d :=
  bd_mem.mpr (Or.inr (Or.inl rfl))

private theorem bdD (A B : Finset V) (c d : V) : d ∈ bd A B c d :=
  bd_mem.mpr (Or.inr (Or.inr (Or.inl rfl)))

private def allow {r : ℕ} (B T : Fin r → Finset V) (x y : V) :=
  ∃ j k, j ≠ k ∧ x ∈ B j \ T j ∧ y ∈ B k \ T k

private def directs {r : ℕ} (p q : V) (A B T : Fin r → Finset V) (c d : Fin r → V)
    (e : Fin r → V → Finset V) (x y : V) :=
  (x = p ∧ y = q) ∨ ∃ j : Fin r,
    (x = q ∧ y ∈ B j \ T j) ∨ (x ∈ A j ∧ (y = c j ∨ y = d j)) ∨
    (x ∈ A j ∧ y ∈ B j ∧ x ∉ e j y) ∨ (x ∈ B j ∧ y ∈ B j ∧ x ≠ y)

private structure Shared {r : ℕ} (G : SimpleGraph V) (p q : V)
    (A B T : Fin r → Finset V) (c d : Fin r → V) (e : Fin r → V → Finset V) : Prop where
  pq : p ≠ q
  all : ∀ x, x = p ∨ x = q ∨ ∃ j, x ∈ bd (A j) (B j) (c j) (d j)
  localData : ∀ j, 3 ≤ (A j).card ∧ Disjoint (A j) (B j) ∧ T j ⊆ B j ∧
      c j ≠ d j ∧ c j ∉ A j ∪ B j ∧ d j ∉ A j ∪ B j ∧
      p ∉ bd (A j) (B j) (c j) (d j) ∧ q ∉ bd (A j) (B j) (c j) (d j) ∧
      (∀ k, j ≠ k → Disjoint (bd (A j) (B j) (c j) (d j)) (bd (A k) (B k) (c k) (d k))) ∧
      (∀ b ∈ B j, e j b ⊆ A j ∧ (e j b).card = 2) ∧
      (∀ Z : Finset V, Z ⊆ A j → Z.card = 2 → ∃! b, b ∈ B j ∧ e j b = Z) ∧
      (∀ a ∈ A j, ∃ b ∈ T j, a ∈ e j b) ∧
      (∀ b ∈ T j, ¬ (∀ a ∈ A j, ∃ t ∈ (T j).erase b, a ∈ e j t))
  adj : ∀ x y, ¬ allow B T x y →
    (G.Adj x y ↔ directs p q A B T c d e x y ∨ directs p q A B T c d e y x)

namespace Shared

variable {r : ℕ} {G : SimpleGraph V} {p q : V} {A B T : Fin r → Finset V}
variable {c d : Fin r → V} {e : Fin r → V → Finset V}
variable (K : Shared G p q A B T c d e)
include K

private theorem noP (j : Fin r) : p ∉ bd (A j) (B j) (c j) (d j) :=
  (K.localData j).2.2.2.2.2.2.1

private theorem noQ (j : Fin r) : q ∉ bd (A j) (B j) (c j) (d j) :=
  (K.localData j).2.2.2.2.2.2.2.1

private theorem disj {j k : Fin r} (h : j ≠ k) :
    Disjoint (bd (A j) (B j) (c j) (d j)) (bd (A k) (B k) (c k) (d k)) :=
  (K.localData j).2.2.2.2.2.2.2.2.1 k h

private theorem uniqueBlock {j k : Fin r} {x : V}
    (hj : x ∈ bd (A j) (B j) (c j) (d j)) (hk : x ∈ bd (A k) (B k) (c k) (d k)) : j = k :=
  by_contra fun h => Finset.disjoint_left.mp (K.disj h) hj hk

private theorem ab {j : Fin r} {x : V} (ha : x ∈ A j) : x ∉ B j :=
  fun hb => Finset.disjoint_left.mp (K.localData j).2.1 ha hb

private theorem cb (j : Fin r) : c j ∉ B j :=
  fun h => (K.localData j).2.2.2.2.1 (mem_union_right _ h)

private theorem db (j : Fin r) : d j ∉ B j :=
  fun h => (K.localData j).2.2.2.2.2.1 (mem_union_right _ h)

omit K in
private theorem allowSymm {x y : V} : allow B T x y → allow B T y x :=
  fun ⟨j,k,h,hj,hk⟩ => ⟨k,j,h.symm,hk,hj⟩

omit K in
private theorem noAllow {x : V} (h : ∀ j, x ∉ B j \ T j) (y : V) :
    ¬ allow B T x y := fun ⟨j,_,_,hj,_⟩ => h j hj

private theorem notFreeA {j : Fin r} {a : V} (ha : a ∈ A j) :
    ∀ k, a ∉ B k \ T k := by
  intro k h
  have hb := (mem_sdiff.mp h).1
  have he := K.uniqueBlock (bdA ha) (bdB hb : a ∈ bd (A k) (B k) (c k) (d k))
  subst k
  exact K.ab ha hb

private theorem notFreeC (j : Fin r) : ∀ k, c j ∉ B k \ T k := by
  intro k h
  have hb := (mem_sdiff.mp h).1
  have he := K.uniqueBlock (bdC (A j) (B j) (c j) (d j))
    (bdB hb : c j ∈ bd (A k) (B k) (c k) (d k))
  subst k
  exact K.cb j hb

private theorem notFreeD (j : Fin r) : ∀ k, d j ∉ B k \ T k := by
  intro k h
  have hb := (mem_sdiff.mp h).1
  have he := K.uniqueBlock (bdD (A j) (B j) (c j) (d j))
    (bdB hb : d j ∈ bd (A k) (B k) (c k) (d k))
  subst k
  exact K.db j hb

private theorem notFreeT {j : Fin r} {b : V} (ht : b ∈ T j) :
    ∀ k, b ∉ B k \ T k := by
  intro k h
  have hh := mem_sdiff.mp h
  have he := K.uniqueBlock (bdB ((K.localData j).2.2.1 ht) :
    b ∈ bd (A j) (B j) (c j) (d j)) (bdB hh.1 : b ∈ bd (A k) (B k) (c k) (d k))
  subst k
  exact hh.2 ht

private theorem notFreeP (j : Fin r) : p ∉ B j \ T j :=
  fun h => K.noP j (bdB (mem_sdiff.mp h).1)

private theorem notFreeQ (j : Fin r) : q ∉ B j \ T j :=
  fun h => K.noQ j (bdB (mem_sdiff.mp h).1)

private def inner (j : Fin r) (x y : V) : Prop :=
  (x ∈ A j ∧ (y = c j ∨ y = d j)) ∨
  (x ∈ A j ∧ y ∈ B j ∧ x ∉ e j y) ∨ (x ∈ B j ∧ y ∈ B j ∧ x ≠ y)

omit K in
private theorem innerBd {j : Fin r} {x y : V} (h : inner (A := A) (B := B) (c := c) (d := d) (e := e) j x y) :
    x ∈ bd (A j) (B j) (c j) (d j) ∧ y ∈ bd (A j) (B j) (c j) (d j) := by
  rcases h with ⟨hx,rfl|rfl⟩|⟨hx,hy,_⟩|⟨hx,hy,_⟩
  · exact ⟨bdA hx,bdC ..⟩
  · exact ⟨bdA hx,bdD ..⟩
  · exact ⟨bdA hx,bdB hy⟩
  · exact ⟨bdB hx,bdB hy⟩

private theorem arcs {x y : V} (hf : ¬ allow B T x y) :
    G.Adj x y ↔ (x = p ∧ y = q) ∨ (y = p ∧ x = q) ∨
      (x = q ∧ ∃ j, y ∈ B j \ T j) ∨ (y = q ∧ ∃ j, x ∈ B j \ T j) ∨
      ∃ j, inner (A := A) (B := B) (c := c) (d := d) (e := e) j x y ∨
           inner (A := A) (B := B) (c := c) (d := d) (e := e) j y x := by
  rw [K.adj _ _ hf]
  constructor
  · rintro (h|h)
    · rcases h with h|⟨j,h|h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨h.1,j,h.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,Or.inl h⟩)))
    · rcases h with h|⟨j,h|h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,j,h.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,Or.inr h⟩)))
  · rintro (h|h|⟨h,j,hj⟩|⟨h,j,hj⟩|⟨j,h|h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨j,Or.inl ⟨h,hj⟩⟩)
    · exact Or.inr (Or.inr ⟨j,Or.inl ⟨h,hj⟩⟩)
    · exact Or.inl (Or.inr ⟨j,Or.inr h⟩)
    · exact Or.inr (Or.inr ⟨j,Or.inr h⟩)

private theorem adjP (x : V) : G.Adj x p ↔ x = q := by
  rw [K.arcs (fun h => noAllow K.notFreeP _ (allowSymm h))]
  constructor
  · rintro (⟨_,hp⟩|⟨_,h⟩|⟨_,j,h⟩|⟨hp,_⟩|⟨j,h|h⟩)
    · exact (K.pq hp).elim
    · exact h
    · exact (K.notFreeP j h).elim
    · exact (K.pq hp).elim
    · exact (K.noP j (innerBd h).2).elim
    · exact (K.noP j (innerBd h).1).elim
  · exact fun h => Or.inr (Or.inl ⟨rfl,h⟩)

private theorem adjQ (x : V) : G.Adj x q ↔ x = p ∨ ∃ j, x ∈ B j \ T j := by
  rw [K.arcs (fun h => noAllow K.notFreeQ _ (allowSymm h))]
  constructor
  · rintro (⟨h,_⟩|⟨hq,_⟩|⟨_,j,h⟩|⟨_,h⟩|⟨j,h|h⟩)
    · exact Or.inl h
    · exact (K.pq hq.symm).elim
    · exact (K.notFreeQ j h).elim
    · exact Or.inr h
    · exact (K.noQ j (innerBd h).2).elim
    · exact (K.noQ j (innerBd h).1).elim
  · rintro (h|h)
    · exact Or.inl ⟨h,rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩)))

private theorem localAdj {j : Fin r} {x y : V}
    (hy : y ∈ bd (A j) (B j) (c j) (d j))
    (hx : x ≠ q ∨ ∀ k, y ∉ B k \ T k) (hf : ¬ allow B T x y) :
    G.Adj x y ↔ inner (A := A) (B := B) (c := c) (d := d) (e := e) j x y ∨
      inner (A := A) (B := B) (c := c) (d := d) (e := e) j y x := by
  have hnp : y ≠ p := fun h => K.noP j (h ▸ hy)
  have hnq : y ≠ q := fun h => K.noQ j (h ▸ hy)
  rw [K.arcs hf]
  constructor
  · rintro (⟨_,h⟩|⟨h,_⟩|⟨h,k,hk⟩|⟨h,_⟩|⟨k,h|h⟩)
    · exact (hnq h).elim
    · exact (hnp h).elim
    · exact (hx.elim (fun hh => hh h) (fun hh => hh k hk)).elim
    · exact (hnq h).elim
    · have he := K.uniqueBlock hy (innerBd h).2
      exact Or.inl (he.symm ▸ h)
    · have he := K.uniqueBlock hy (innerBd h).1
      exact Or.inr (he.symm ▸ h)
  · exact fun h => Or.inr (Or.inr (Or.inr (Or.inr ⟨j,h⟩)))

private theorem sameNotFree {j : Fin r} {x y : V}
    (hx : x ∈ bd (A j) (B j) (c j) (d j)) (hy : y ∈ bd (A j) (B j) (c j) (d j)) :
    ¬ allow B T x y := by
  rintro ⟨s,t,hst,hs,ht⟩
  exact hst ((K.uniqueBlock hx (bdB (mem_sdiff.mp hs).1)).symm.trans
    (K.uniqueBlock hy (bdB (mem_sdiff.mp ht).1)))

private theorem piece (j : Fin r) : Block G (A j) (B j) (T j) (c j) (d j) (e j) := by
  obtain ⟨ha,hab,ht,hcd,hc,hd,_,_,_,hi,he,hm,hn⟩ := K.localData j
  have hca : c j ∉ A j := fun h => hc (mem_union_left _ h)
  have hda : d j ∉ A j := fun h => hd (mem_union_left _ h)
  refine ⟨ha,(fun _ hh => K.ab hh),ht,hcd,hca,K.cb j,hda,K.db j,hi,he,hm,hn,?_,?_,?_,?_,?_⟩
  · intro x
    have hf := K.notFreeC j
    rw [closed,K.localAdj (bdC ..) (Or.inr hf) (fun h => noAllow hf x (allowSymm h))]
    simp [inner,hca,K.cb j,hcd]
  · intro x
    have hf := K.notFreeD j
    rw [closed,K.localAdj (bdD ..) (Or.inr hf) (fun h => noAllow hf x (allowSymm h))]
    simp [inner,hda,K.db j,hcd.symm]
  · intro a ha x
    have hf := K.notFreeA ha
    have hbc : a ≠ c j := fun h => hca (h ▸ ha)
    have hbd : a ≠ d j := fun h => hda (h ▸ ha)
    rw [closed,K.localAdj (bdA ha) (Or.inr hf) (fun h => noAllow hf x (allowSymm h))]
    simp [inner,K.ab ha,hbc,hbd,ha,or_assoc]
  · intro b hb x hx
    have hba : b ∉ A j := fun h => K.ab h hb
    have hbc : b ≠ c j := fun h => K.cb j (h ▸ hb)
    have hbd : b ≠ d j := fun h => K.db j (h ▸ hb)
    rw [closed,K.localAdj (bdB hb) (Or.inl (fun h => K.noQ j (h ▸ hx))) (K.sameNotFree hx (bdB hb))]
    simp only [inner,hbc,hbd,hba,hb,false_or,or_false,true_and,and_false,false_and]
    by_cases hxb : x = b
    · subst x
      simp [hb]
    · simp only [hxb,false_or]
      tauto
  · intro b hbt x
    have hb := ht hbt
    have hba : b ∉ A j := fun h => K.ab h hb
    have hbc : b ≠ c j := fun h => K.cb j (h ▸ hb)
    have hbd : b ≠ d j := fun h => K.db j (h ▸ hb)
    have hf := K.notFreeT hbt
    rw [closed,K.localAdj (bdB hb) (Or.inr hf) (fun h => noAllow hf x (allowSymm h))]
    simp only [inner,hbc,hbd,hba,hb,false_or,or_false,true_and,and_false,false_and]
    by_cases hxb : x = b
    · subst x
      simp [hb]
    · simp only [hxb,false_or]
      tauto

end Shared

namespace Block

variable {G : SimpleGraph V} {A B T : Finset V} {c d : V} {e : V → Finset V}
variable (K : Block G A B T c d e)
include K

private theorem aC {a : V} (ha : a ∈ A) : closed G a c := (K.atC _).mpr (Or.inr ha)
private theorem aD {a : V} (ha : a ∈ A) : closed G a d := (K.atD _).mpr (Or.inr ha)
private theorem cA {a : V} (ha : a ∈ A) : closed G c a := closed_symm (K.aC ha)
private theorem dA {a : V} (ha : a ∈ A) : closed G d a := closed_symm (K.aD ha)
private theorem bB {b z : V} (hb : b ∈ B) (hz : z ∈ B) : closed G b z :=
  (K.atB z hz _ (bdB hb)).mpr (Or.inl hb)
private theorem bA {b a : V} (hb : b ∈ B) (ha : a ∈ A) (he : a ∉ e b) : closed G b a :=
  (K.atA _ ha _).mpr (Or.inr (Or.inr (Or.inr ⟨hb,he⟩)))

private theorem triple (x : V) (hx : x ∈ bd A B c d) :
    ∃ X : Finset V, X ⊆ bd A B c d ∧ X.card ≤ 3 ∧ x ∈ X ∧
      ∀ t ∈ bd A B c d, cov G X t := by
  have mk (a b z : V) (ha : a ∈ A) (hb : b ∈ B) (hz : z = c ∨ z = d) :
      {a,b,z} ⊆ bd A B c d ∧ ({a,b,z} : Finset V).card ≤ 3 ∧
        ∀ t ∈ bd A B c d, cov G {a,b,z} t := by
    have hzb : z ∈ bd A B c d := bd_mem.mpr (Or.inr (hz.imp_right Or.inl))
    refine ⟨by simp [insert_subset,bdA ha,bdB hb,hzb], ?_,?_⟩
    · have h₁ := card_insert_le a ({b,z} : Finset V)
      have h₂ := card_insert_le b ({z} : Finset V)
      simp at h₂
      omega
    · intro t ht
      rcases bd_mem.mp ht with ht|rfl|rfl|ht
      · exact ⟨z,by simp,hz.elim (fun h => h.symm ▸ K.cA ht) (fun h => h.symm ▸ K.dA ht)⟩
      · exact ⟨a,by simp,K.aC ha⟩
      · exact ⟨a,by simp,K.aD ha⟩
      · exact ⟨b,by simp,K.bB hb ht⟩
  obtain ⟨a,ha,_,_⟩ := outside_pair K.large c d
  obtain ⟨b,hbt⟩ := K.tNonempty
  have hb := K.tb hbt
  rcases bd_mem.mp hx with hx|rfl|rfl|hx
  · obtain ⟨h₁,h₂,h₃⟩ := mk x b c hx hb (Or.inl rfl)
    exact ⟨_,h₁,h₂,by simp,h₃⟩
  · obtain ⟨h₁,h₂,h₃⟩ := mk a b x ha hb (Or.inl rfl)
    exact ⟨_,h₁,h₂,by simp,h₃⟩
  · obtain ⟨h₁,h₂,h₃⟩ := mk a b x ha hb (Or.inr rfl)
    exact ⟨_,h₁,h₂,by simp,h₃⟩
  · obtain ⟨h₁,h₂,h₃⟩ := mk a x c ha hx (Or.inl rfl)
    exact ⟨_,h₁,h₂,by simp,h₃⟩

private theorem omitA {u : V} (hu : u ∈ A) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ u ∧ e b = {a,u} ∧
      ∀ t ∈ bd A B c d, t ≠ u → cov G {a,b} t := by
  obtain ⟨a,ha,hau,_⟩ := outside_pair K.large u u
  obtain ⟨b,hb,hbe⟩ := K.indexPair ha hu hau
  refine ⟨a,ha,b,hb,hau,hbe,?_⟩
  intro t ht htu
  rcases bd_mem.mp ht with ht|rfl|rfl|ht
  · by_cases hta : t = a
    · exact ⟨a,by simp,Or.inl hta.symm⟩
    · exact ⟨b,by simp,K.bA hb ht (by simp [hbe,hta,htu])⟩
  · exact ⟨a,by simp,K.aC ha⟩
  · exact ⟨a,by simp,K.aD ha⟩
  · exact ⟨b,by simp,K.bB hb ht⟩

private theorem omitT {b : V} (hb : b ∈ T) :
    ∃ a ∈ A, a ∈ e b ∧ ∀ t ∈ bd A T c d, t ≠ b → cov G {c,a} t := by
  have h := K.minimal b hb
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  have hab : a ∈ e b := by
    obtain ⟨t,ht,he⟩ := K.meets a ha
    by_cases h : t = b
    · exact h ▸ he
    · exact (hn t (mem_erase.mpr ⟨h,ht⟩) he).elim
  refine ⟨a,ha,hab,?_⟩
  intro t ht htb
  rcases bd_mem.mp ht with ht|rfl|rfl|ht
  · exact ⟨c,by simp,K.cA ht⟩
  · exact ⟨_,by simp,Or.inl rfl⟩
  · exact ⟨a,by simp,K.aD ha⟩
  · have hno : a ∉ e t := by
      intro he
      have hpriv : ∀ w ∈ T, a ∈ e w → w = b := by
        intro w hw he
        by_contra hn'
        exact hn w (mem_erase.mpr ⟨hn',hw⟩) he
      exact (htb (hpriv t ht he)).elim
    exact ⟨a,by simp,closed_symm (K.bA (K.tb ht) ha hno)⟩

end Block

omit [DecidableEq V] in
private theorem closed_lift {G : SimpleGraph V} {a b x y : V}
    (h : closed G a b) : closed (G ⊔ SimpleGraph.edge x y) a b :=
  h.elim Or.inl (fun h => Or.inr ((SimpleGraph.sup_adj ..).mpr (Or.inl h)))

omit [DecidableEq V] in
private theorem closed_edge {G : SimpleGraph V} {x y : V} (h : x ≠ y) :
    closed (G ⊔ SimpleGraph.edge x y) x y :=
  Or.inr ((SimpleGraph.sup_adj ..).mpr (Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h⟩)))

omit [DecidableEq V] in
private theorem cov_lift {G : SimpleGraph V} {X : Finset V} {v x y : V}
    (h : cov G X v) : cov (G ⊔ SimpleGraph.edge x y) X v :=
  let ⟨a,ha,hab⟩ := h
  ⟨a,ha,closed_lift hab⟩

namespace Block

variable {G : SimpleGraph V} {A B T : Finset V} {c d : V} {e : V → Finset V}
variable (K : Block G A B T c d e)
include K

private theorem omitC {b : V} (hb : b ∈ B) :
    ∀ t ∈ bd A B c d, t ≠ c → cov G {d,b} t := by
  intro t ht htc
  rcases bd_mem.mp ht with ht|h|rfl|ht
  · exact ⟨d,by simp,K.dA ht⟩
  · exact (htc h).elim
  · exact ⟨_,by simp,Or.inl rfl⟩
  · exact ⟨b,by simp,K.bB hb ht⟩

private theorem omitD {b : V} (hb : b ∈ B) :
    ∀ t ∈ bd A B c d, t ≠ d → cov G {c,b} t := by
  intro t ht htd
  rcases bd_mem.mp ht with ht|rfl|h|ht
  · exact ⟨c,by simp,K.cA ht⟩
  · exact ⟨_,by simp,Or.inl rfl⟩
  · exact (htd h).elim
  · exact ⟨b,by simp,K.bB hb ht⟩

private theorem omitProtected {u : V} (hu : u ∈ bd A T c d) :
    ∃ X : Finset V, X ⊆ bd A B c d ∧ X.card ≤ 2 ∧
      ∀ t ∈ bd A T c d, t ≠ u → cov G X t := by
  have sub : bd A T c d ⊆ bd A B c d := by
    intro x hx
    exact bd_mem.mpr ((bd_mem.mp hx).imp_right (Or.imp_right (Or.imp_right (fun h => K.tb h))))
  obtain ⟨b,hbt⟩ := K.tNonempty
  have hb := K.tb hbt
  have count (x y : V) : ({x,y} : Finset V).card ≤ 2 := by
    simpa using card_insert_le x ({y} : Finset V)
  rcases bd_mem.mp hu with hu|rfl|rfl|hu
  · obtain ⟨a,ha,b,hb,_,_,hh⟩ := K.omitA hu
    exact ⟨{a,b},by simp [insert_subset,bdA ha,bdB hb],count ..,fun t ht => hh t (sub ht)⟩
  · exact ⟨{d,b},by simp [insert_subset,bdD,bdB hb],count ..,fun t ht => K.omitC hb t (sub ht)⟩
  · exact ⟨{c,b},by simp [insert_subset,bdC,bdB hb],count ..,fun t ht => K.omitD hb t (sub ht)⟩
  · obtain ⟨a,ha,_,hh⟩ := K.omitT hu
    exact ⟨{c,a},by simp [insert_subset,bdC,bdA ha],count ..,hh⟩

private theorem critical {x y : V} (hx : x ∈ bd A B c d) (hy : y ∈ bd A B c d)
    (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    ∃ X : Finset V, X ⊆ bd A B c d ∧ X.card ≤ 2 ∧
      ∀ t ∈ bd A B c d, cov (G ⊔ SimpleGraph.edge x y) X t := by
  have complete {a b u v : V} (ha : a ∈ bd A B c d) (hb : b ∈ bd A B c d)
      (hv : v ∈ ({a,b} : Finset V)) (hedge : closed (G ⊔ SimpleGraph.edge x y) v u)
      (hcover : ∀ t ∈ bd A B c d, t ≠ u → cov G {a,b} t) :
      ∃ X : Finset V, X ⊆ bd A B c d ∧ X.card ≤ 2 ∧
        ∀ t ∈ bd A B c d, cov (G ⊔ SimpleGraph.edge x y) X t := by
    refine ⟨{a,b},by simp [insert_subset,ha,hb],by simpa using card_insert_le a ({b} : Finset V),?_⟩
    intro t ht
    by_cases he : t = u
    · exact ⟨v,hv,he.symm ▸ hedge⟩
    · exact cov_lift (hcover t ht he)
  have idxcase {a u b : V} (ha : a ∈ A) (_hu : u ∈ A) (hb : b ∈ B) (hbe : e b = {a,u}) :
      ∀ t ∈ bd A B c d, t ≠ u → cov G {a,b} t := by
    intro t ht htu
    rcases bd_mem.mp ht with ht|rfl|rfl|ht
    · by_cases hta : t = a
      · exact ⟨a,by simp,Or.inl hta.symm⟩
      · exact ⟨b,by simp,K.bA hb ht (by simp [hbe,hta,htu])⟩
    · exact ⟨a,by simp,K.aC ha⟩
    · exact ⟨a,by simp,K.aD ha⟩
    · exact ⟨b,by simp,K.bB hb ht⟩
  have mixed {u b : V} (hu : u ∈ A) (hb : b ∈ B) (hno : ¬ G.Adj u b)
      (hedge : closed (G ⊔ SimpleGraph.edge x y) b u) :
      ∃ X : Finset V, X ⊆ bd A B c d ∧ X.card ≤ 2 ∧
        ∀ t ∈ bd A B c d, cov (G ⊔ SimpleGraph.edge x y) X t := by
    have he : u ∈ e b := by
      by_contra hh
      exact hno ((K.bA hb hu hh).elim (fun h => (K.ab hu (h ▸ hb)).elim) (fun h => h.symm))
    obtain ⟨i,k,hik,heq⟩ := two_of_card (K.idx b hb).2
    have hpair : ∃ a, a ≠ u ∧ e b = {a,u} := by
      rw [heq] at he
      rcases (show u = i ∨ u = k by simpa using he) with h|h
      · exact ⟨k,h ▸ hik.symm,by rw [h,heq,pair_comm]⟩
      · exact ⟨i,h ▸ hik,by rw [h,heq]⟩
    obtain ⟨a,_,hea⟩ := hpair
    have haa : a ∈ A := (K.idx b hb).1 (by simp [hea])
    exact complete (bdA haa) (bdB hb) (by simp) hedge (idxcase haa hu hb hea)
  obtain ⟨b,hbt⟩ := K.tNonempty
  have hb := K.tb hbt
  have hxy := closed_edge (G := G) hne
  have hyx := closed_symm hxy
  rcases bd_mem.mp hx with hxa|hxc|hxd|hxb <;>
    rcases bd_mem.mp hy with hya|hyc|hyd|hyb
  · obtain ⟨z,hz,he⟩ := K.indexPair hxa hya hne
    exact complete (bdA hxa) (bdB hz) (by simp) hxy (idxcase hxa hya hz he)
  · exact (hn (hyc.symm ▸ (K.aC hxa).resolve_left (hyc ▸ hne))).elim
  · exact (hn (hyd.symm ▸ (K.aD hxa).resolve_left (hyd ▸ hne))).elim
  · exact mixed hxa hyb hn hyx
  · subst x
    exact (hn ((K.cA hya).resolve_left hne)).elim
  · exact (hne (hxc.trans hyc.symm)).elim
  · subst x
    subst y
    exact complete (bdC ..) (bdB hb) (by simp) hxy (K.omitD hb)
  · subst x
    exact complete (bdD ..) (bdB hyb) (by simp) hyx (K.omitC hyb)
  · subst x
    exact (hn ((K.dA hya).resolve_left hne)).elim
  · subst x
    subst y
    exact complete (bdC ..) (bdB hb) (by simp) hyx (K.omitD hb)
  · exact (hne (hxd.trans hyd.symm)).elim
  · subst x
    exact complete (bdC ..) (bdB hyb) (by simp) hyx (K.omitD hyb)
  · exact mixed hya hxb (fun h => hn h.symm) hxy
  · subst y
    exact complete (bdD ..) (bdB hxb) (by simp) hxy (K.omitC hxb)
  · subst y
    exact complete (bdC ..) (bdB hxb) (by simp) hxy (K.omitD hxb)
  · exact (hn ((K.bB hxb hyb).resolve_left hne)).elim

end Block

private def minimum [Fintype V] (G : SimpleGraph V) (n : ℕ) :=
  IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ (univ : Finset V), cov G X v} n

omit [DecidableEq V] in
private theorem min_of_bounds [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (upper : ∃ X : Finset V, X.card ≤ n ∧ ∀ v, cov G X v)
    (lower : ∀ X : Finset V, (∀ v, cov G X v) → n ≤ X.card) : minimum G n := by
  obtain ⟨X,hX,hcov⟩ := upper
  exact ⟨⟨X,le_antisymm hX (lower X hcov),fun v _ => hcov v⟩,
    fun k ⟨Y,hY,hy⟩ => hY ▸ lower Y (fun v => hy v (mem_univ _))⟩

private def packing (G : SimpleGraph V) (P : Finset V) :=
  ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ x, closed G u x → ¬ closed G v x

private theorem card_partition_le {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → Finset V)
    (X : Finset V) (dis : (s : Set ι).PairwiseDisjoint F) :
    (∑ i ∈ s, (X ∩ F i).card) ≤ X.card := by
  rw [← card_biUnion (t := fun i => X ∩ F i)]
  · exact card_le_card (fun x hx => by obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx; exact (mem_inter.mp hi).1)
  · intro i hi j hj hij
    exact (dis hi hj hij).mono (inter_subset_right) (inter_subset_right)

namespace Shared

variable {r : ℕ} {G : SimpleGraph V} {p q : V} {A B T : Fin r → Finset V}
variable {c d : Fin r → V} {e : Fin r → V → Finset V}
variable (K : Shared G p q A B T c d e)
include K

private def zone (p q : V) (A B : Fin r → Finset V) (c d : Fin r → V) :
    Option (Fin r) → Finset V
  | none => {p,q}
  | some j => bd (A j) (B j) (c j) (d j)

private theorem zoneDis : ((univ : Finset (Option (Fin r))) : Set (Option (Fin r))).PairwiseDisjoint
    (zone p q A B c d) := by
  intro i _ j _ hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      change x ∈ ({p,q} : Finset V) at hx
      rcases (show x = p ∨ x = q by simpa using hx) with rfl|rfl
      · exact K.noP j hx'
      · exact K.noQ j hx'
  | some i =>
    cases j with
    | none =>
      apply Disjoint.symm
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      change x ∈ ({p,q} : Finset V) at hx
      rcases (show x = p ∨ x = q by simpa using hx) with rfl|rfl
      · exact K.noP i hx'
      · exact K.noQ i hx'
    | some j => exact K.disj (fun h => hij (congrArg some h))

private theorem targetSub (j : Fin r) :
    bd (A j) (T j) (c j) (d j) ⊆ bd (A j) (B j) (c j) (d j) := by
  intro x hx
  exact bd_mem.mpr ((bd_mem.mp hx).imp_right (Or.imp_right (Or.imp_right (fun h => (K.piece j).tb h))))

private theorem targetLocal {j : Fin r} {x v : V} (hv : v ∈ bd (A j) (T j) (c j) (d j)) :
    closed G x v → x ∈ bd (A j) (B j) (c j) (d j) := by
  let L := K.piece j
  rcases bd_mem.mp hv with ha|rfl|rfl|hb
  · intro h
    rcases (L.atA _ ha _).mp h with rfl|rfl|rfl|⟨hh,_⟩
    · exact bdA ha
    · exact bdC ..
    · exact bdD ..
    · exact bdB hh
  · exact fun h => ((L.atC _).mp h).elim (fun h => h.symm ▸ bdC ..) bdA
  · exact fun h => ((L.atD _).mp h).elim (fun h => h.symm ▸ bdD ..) bdA
  · exact fun h => ((L.atT _ hb _).mp h).elim bdB (fun h => bdA h.1)

private theorem pLocal {x : V} : closed G x p ↔ x ∈ ({p,q} : Finset V) := by
  simp [closed,K.adjP]

private theorem sumZones (X : Finset V) :
    (X ∩ {p,q}).card + ∑ j : Fin r, (X ∩ bd (A j) (B j) (c j) (d j)).card ≤ X.card := by
  simpa [Fintype.sum_option,zone] using
    card_partition_le univ (zone p q A B c d) X K.zoneDis

private theorem cost (X : Finset V) (hp : cov G X p)
    (hX : ∀ j, ∀ v ∈ bd (A j) (T j) (c j) (d j), cov G X v) : 3*r+1 ≤ X.card := by
  have hp' : 1 ≤ (X ∩ {p,q}).card := by
    obtain ⟨a,ha,h⟩ := hp
    exact card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,K.pLocal.mp h⟩⟩
  have hj (j : Fin r) : 3 ≤ (X ∩ bd (A j) (B j) (c j) (d j)).card := by
    have loc {v} (hv : v ∈ bd (A j) (T j) (c j) (d j)) :
        cov G (X ∩ bd (A j) (B j) (c j) (d j)) v := by
      obtain ⟨a,ha,h⟩ := hX j v hv
      exact ⟨a,mem_inter.mpr ⟨ha,K.targetLocal hv h⟩,h⟩
    exact (K.piece j).needsThree (loc (bdC ..)) (loc (bdD ..))
      (Or.inr (fun _ h => loc (bdB h))) (fun _ h => loc (bdA h))
  have hs := Finset.sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => hj j)
  have hh := K.sumZones X
  simp at hs
  omega

private theorem targetImage [Fintype V] (j : Fin r) :
    (univ.filter fun x => cov G (bd (A j) (T j) (c j) (d j)) x) =
      bd (A j) (B j) (c j) (d j) := by
  classical
  ext x
  simp only [mem_filter,mem_univ,true_and]
  let L := K.piece j
  constructor
  · rintro ⟨a,ha,h⟩
    exact K.targetLocal ha (closed_symm h)
  · intro hx
    rcases bd_mem.mp hx with hx|rfl|rfl|hx
    · exact ⟨c j,bdC ..,L.cA hx⟩
    · exact ⟨c j,bdC ..,Or.inl rfl⟩
    · exact ⟨d j,bdD ..,Or.inl rfl⟩
    · obtain ⟨t,ht⟩ := L.tNonempty
      exact ⟨t,bdB ht,L.bB (L.tb ht) hx⟩

private theorem freeCovered {F : SimpleGraph V} (hle : G ≤ F) {X : Finset V}
    (hq : q ∈ X) {j : Fin r} {v : V} (hv : v ∈ B j \ T j) : cov F X v :=
  ⟨q,hq,Or.inr (hle ((K.adjQ _).mpr (Or.inr ⟨j,hv⟩)).symm)⟩

omit K in
private theorem outsideTarget {j : Fin r} {v : V}
    (hv : v ∈ bd (A j) (B j) (c j) (d j)) (hn : v ∉ bd (A j) (T j) (c j) (d j)) :
    v ∈ B j \ T j := by
  rcases bd_mem.mp hv with h|rfl|rfl|h
  · exact (hn (bdA h)).elim
  · exact (hn (bdC ..)).elim
  · exact (hn (bdD ..)).elim
  · exact mem_sdiff.mpr ⟨h,fun ht => hn (bdB ht)⟩

private theorem connected : G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have toReach {a b : V} : closed G a b → G.Reachable a b :=
    fun h => h.elim (fun h => h ▸ SimpleGraph.Reachable.refl _) SimpleGraph.Adj.reachable
  refine ⟨q,fun x => ?_⟩
  rcases K.all x with rfl|rfl|⟨j,hj⟩
  · exact ((K.adjP _).mpr rfl).reachable
  · exact SimpleGraph.Reachable.refl _
  · let L := K.piece j
    obtain ⟨b,hbf⟩ := L.freeNonempty
    have hb := (mem_sdiff.mp hbf).1
    have hr := ((K.adjQ _).mpr (Or.inr ⟨j,hbf⟩)).symm.reachable
    have hrB (z : V) (hz : z ∈ B j) : G.Reachable q z := hr.trans (toReach (L.bB hb hz))
    have hrA (a : V) (ha : a ∈ A j) : G.Reachable q a := by
      obtain ⟨z,hz,hn⟩ := L.indexAvoid ha
      exact (hrB z hz).trans (toReach (L.bA hz ha hn))
    rcases bd_mem.mp hj with ha|rfl|rfl|hz
    · exact hrA _ ha
    · obtain ⟨a,ha,_,_⟩ := outside_pair L.large p q
      exact (hrA _ ha).trans (toReach (L.aC ha))
    · obtain ⟨a,ha,_,_⟩ := outside_pair L.large p q
      exact (hrA _ ha).trans (toReach (L.aD ha))
    · exact hrB _ hz

end Shared

namespace Shared

variable {r : ℕ} {G : SimpleGraph V} {p q : V} {A B T : Fin r → Finset V}
variable {c d : Fin r → V} {e : Fin r → V → Finset V}
variable (K : Shared G p q A B T c d e)
include K

private theorem collect {F : SimpleGraph V} (Q : Finset V) (X : Fin r → Finset V)
    (hp : cov F (Q ∪ univ.biUnion X) p) (hq : cov F (Q ∪ univ.biUnion X) q)
    (hX : ∀ j, ∀ v ∈ bd (A j) (B j) (c j) (d j), cov F (Q ∪ univ.biUnion X) v) :
    ∃ Y : Finset V, Y.card ≤ Q.card + ∑ j, (X j).card ∧ ∀ v, cov F Y v := by
  refine ⟨_,(card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _),?_⟩
  intro v
  rcases K.all v with rfl|rfl|⟨j,hj⟩
  · exact hp
  · exact hq
  · exact hX j v hj

omit K in
private theorem put {Q : Finset V} {X : Fin r → Finset V} {j : Fin r} :
    X j ⊆ Q ∪ univ.biUnion X :=
  fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)

private theorem upper : ∃ X : Finset V, X.card ≤ 3*r+1 ∧ ∀ v, cov G X v := by
  choose X _ hcard _ hX using fun j => (K.piece j).triple (c j) (bdC ..)
  let Q : Finset V := {q}
  have hq : q ∈ Q ∪ univ.biUnion X := mem_union_left _ (mem_singleton_self _)
  obtain ⟨Y,hY,hcov⟩ := K.collect Q X
    ⟨q,hq,Or.inr ((K.adjP _).mpr rfl)⟩ ⟨q,hq,Or.inl rfl⟩
    (fun j v h => cov_mono put (hX j v h))
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => hcard j)
  simp at hsum
  have hQ : Q.card = 1 := card_singleton _
  exact ⟨Y,by omega,hcov⟩

private theorem domination [Fintype V] : minimum G (3*r+1) :=
  min_of_bounds K.upper (fun X h => K.cost X (h p) (fun _ v _ => h v))

private theorem newLower [Fintype V] {x y : V} (hf : allow B T x y) :
    minimum (G ⊔ SimpleGraph.edge x y) (3*r+1) := by
  apply min_of_bounds
  · obtain ⟨X,hX,h⟩ := K.upper
    exact ⟨X,hX,fun v => cov_lift (h v)⟩
  · intro X h
    have hh {v : V} (hnx : v ≠ x) (hny : v ≠ y) : cov G X v := by
      obtain ⟨a,ha,hav⟩ := h v
      refine ⟨a,ha,hav.elim Or.inl (fun ha => ?_)⟩
      rcases (SimpleGraph.sup_adj ..).mp ha with ha|ha
      · exact Or.inr ha
      · rcases ((SimpleGraph.edge_adj ..).mp ha).1 with h|h
        · exact (hny h.2).elim
        · exact (hnx h.2).elim
    obtain ⟨j,k,_,hj,hk⟩ := hf
    refine K.cost X (hh (fun h => K.notFreeP j (h.symm ▸ hj))
      (fun h => K.notFreeP k (h.symm ▸ hk))) ?_
    intro i v hv
    have hnf (l : Fin r) : v ∉ B l \ T l := by
      rcases bd_mem.mp hv with h|rfl|rfl|h
      · exact K.notFreeA h l
      · exact K.notFreeC i l
      · exact K.notFreeD i l
      · exact K.notFreeT h l
    exact hh (fun h => hnf j (h.symm ▸ hj)) (fun h => hnf k (h.symm ▸ hk))

private theorem allNewLower {x y : V} (X : Finset V)
    (h : ∀ v, cov (G ⊔ SimpleGraph.edge x y) X v) : 3*r ≤ X.card := by
  have fix {u : V} (hn : u ∉ X) (hx : x = u ∨ y = u) :
      ∀ t, cov G (insert u X) t := by
    intro t
    by_cases ht : t = u
    · exact ⟨u,by simp,Or.inl ht.symm⟩
    obtain ⟨a,ha,hat⟩ := h t
    refine ⟨a,mem_insert_of_mem ha,hat.elim Or.inl (fun he => ?_)⟩
    rcases (SimpleGraph.sup_adj ..).mp he with he|he
    · exact Or.inr he
    · exfalso
      rcases ((SimpleGraph.edge_adj ..).mp he).1 with ⟨ha',ht'⟩|⟨ha',ht'⟩
      · rcases hx with h|h
        · exact hn ((ha'.trans h) ▸ ha)
        · exact ht (ht'.trans h)
      · rcases hx with h|h
        · exact ht (ht'.trans h)
        · exact hn ((ha'.trans h) ▸ ha)
  by_cases hx : x ∈ X
  · by_cases hy : y ∈ X
    · have hh : ∀ v, cov G X v := by
        intro v
        obtain ⟨a,ha,he⟩ := h v
        rcases he with he|he
        · exact ⟨a,ha,Or.inl he⟩
        · rcases (SimpleGraph.sup_adj ..).mp he with he|he
          · exact ⟨a,ha,Or.inr he⟩
          · rcases ((SimpleGraph.edge_adj ..).mp he).1 with hh|hh
            · exact ⟨y,hy,Or.inl hh.2.symm⟩
            · exact ⟨x,hx,Or.inl hh.2.symm⟩
      have hz := K.cost X (hh p) (fun _ v _ => hh v)
      omega
    · have hh := fix hy (Or.inr rfl)
      have hz := K.cost (insert y X) (hh p) (fun _ v _ => hh v)
      rw [card_insert_of_notMem hy] at hz
      omega
  · have hh := fix hx (Or.inl rfl)
    have hz := K.cost (insert x X) (hh p) (fun _ v _ => hh v)
    rw [card_insert_of_notMem hx] at hz
    omega

end Shared

namespace Block

variable {G : SimpleGraph V} {A B T : Finset V} {c d : V} {e : V → Finset V}
variable (K : Block G A B T c d e)
include K

private theorem withFree {x : V} (hx : x ∈ bd A B c d) :
    ∃ X : Finset V, X.card ≤ 3 ∧ x ∈ X ∧ (∃ b ∈ B \ T, b ∈ X) ∧
      ∀ t ∈ bd A B c d, cov G X t := by
  obtain ⟨b,hbf⟩ := K.freeNonempty
  have hb := (mem_sdiff.mp hbf).1
  obtain ⟨a,ha,_,_⟩ := outside_pair K.large c d
  have count (a b z : V) : ({a,b,z} : Finset V).card ≤ 3 := by
    have h₁ := card_insert_le a ({b,z} : Finset V)
    have h₂ := card_insert_le b ({z} : Finset V)
    simp at h₂
    omega
  have base {a z : V} (ha : a ∈ A) (hz : z = c ∨ z = d) :
      ∀ t ∈ bd A B c d, cov G {a,b,z} t := by
    intro t ht
    rcases bd_mem.mp ht with ht|rfl|rfl|ht
    · exact ⟨z,by simp,hz.elim (fun h => h.symm ▸ K.cA ht) (fun h => h.symm ▸ K.dA ht)⟩
    · exact ⟨a,by simp,K.aC ha⟩
    · exact ⟨a,by simp,K.aD ha⟩
    · exact ⟨b,by simp,K.bB hb ht⟩
  rcases bd_mem.mp hx with hx|h|h|hx
  · exact ⟨{x,b,c},count ..,by simp,⟨b,hbf,by simp⟩,base hx (Or.inl rfl)⟩
  · subst x
    exact ⟨{a,b,c},count ..,by simp,⟨b,hbf,by simp⟩,base ha (Or.inl rfl)⟩
  · subst x
    exact ⟨{a,b,d},count ..,by simp,⟨b,hbf,by simp⟩,base ha (Or.inr rfl)⟩
  · by_cases hxf : x ∈ B \ T
    · obtain ⟨X,_,hX,hx',hc⟩ := K.triple x (bdB hx)
      exact ⟨X,hX,hx',⟨x,hxf,hx'⟩,hc⟩
    have hxb : x ≠ b := fun h => hxf (h.symm ▸ hbf)
    have he : e x ≠ e b := by
      intro he
      obtain ⟨z,_,hz⟩ := K.edges (e b) (K.idx _ hb).1 (K.idx _ hb).2
      exact hxb ((hz x ⟨hx,he⟩).trans (hz b ⟨hb,rfl⟩).symm)
    have hup : (e x ∩ e b).card ≤ 1 := by
      by_contra! h
      have h1 := card_le_card (inter_subset_left : e x ∩ e b ⊆ e x)
      have h2 := card_le_card (inter_subset_right : e x ∩ e b ⊆ e b)
      have h3 := (K.idx _ hx).2
      have h4 := (K.idx _ hb).2
      exact he ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have hchoose : ∃ u ∈ A, ∀ v ∈ e x ∩ e b, v = u := by
      by_cases h : (e x ∩ e b).Nonempty
      · obtain ⟨u,hu⟩ := h
        exact ⟨u,(K.idx _ hx).1 (mem_inter.mp hu).1,fun v hv => card_le_one.mp hup v hv u hu⟩
      · exact ⟨a,ha,fun v hv => (h ⟨v,hv⟩).elim⟩
    obtain ⟨u,hu,honly⟩ := hchoose
    refine ⟨{u,x,b},count ..,by simp,⟨b,hbf,by simp⟩,?_⟩
    intro t ht
    rcases bd_mem.mp ht with ht|rfl|rfl|ht
    · by_cases h₁ : t ∈ e x
      · by_cases h₂ : t ∈ e b
        · exact ⟨u,by simp,Or.inl (honly _ (mem_inter.mpr ⟨h₁,h₂⟩)).symm⟩
        · exact ⟨b,by simp,K.bA hb ht h₂⟩
      · exact ⟨x,by simp,K.bA hx ht h₁⟩
    · exact ⟨u,by simp,K.aC hu⟩
    · exact ⟨u,by simp,K.aD hu⟩
    · exact ⟨b,by simp,K.bB hb ht⟩

end Block

namespace Shared

variable {r : ℕ} {G : SimpleGraph V} {p q : V} {A B T : Fin r → Finset V}
variable {c d : Fin r → V} {e : Fin r → V → Finset V}
variable (K : Shared G p q A B T c d e)
include K

private theorem newUpper {x y : V} (hne : x ≠ y) (hn : ¬ G.Adj x y) (hf : ¬ allow B T x y) :
    ∃ X : Finset V, X.card ≤ 3*r ∧ ∀ v, cov (G ⊔ SimpleGraph.edge x y) X v := by
  let F := G ⊔ SimpleGraph.edge x y
  have lift : G ≤ F := le_sup_left
  have hxy : closed F x y := closed_edge hne
  have hyx := closed_symm hxy
  have fill (f : Fin r → V) (hf : ∀ j, f j ∈ bd (A j) (B j) (c j) (d j)) :
      ∃ X : Fin r → Finset V, ∀ j, (X j).card ≤ 3 ∧ f j ∈ X j ∧
        ∀ t ∈ bd (A j) (B j) (c j) (d j), cov F (X j) t := by
    choose X _ hc hm hv using fun j => (K.piece j).triple (f j) (hf j)
    exact ⟨X,fun j => ⟨hc j,hm j,fun t ht => cov_lift (hv j t ht)⟩⟩
  have saveBlock (s : Fin r) (Q : Finset V) (Xm : Finset V)
      (hQ : Q.card + Xm.card ≤ 3) (f : Fin r → V)
      (hf : ∀ j, f j ∈ bd (A j) (B j) (c j) (d j))
      (good : ∀ U : Finset V, Q ⊆ U → Xm ⊆ U → (∀ j, j ≠ s → f j ∈ U) →
        cov F U p ∧ cov F U q ∧ ∀ v ∈ bd (A s) (B s) (c s) (d s), cov F U v) :
      ∃ X : Finset V, X.card ≤ 3*r ∧ ∀ v, cov F X v := by
    obtain ⟨Z,hZ⟩ := fill f hf
    let X (j : Fin r) := if j = s then Xm else Z j
    let U := Q ∪ univ.biUnion X
    have hsub (j : Fin r) : X j ⊆ U := put
    have hXm : X s = Xm := by simp [X]
    have hpq := good U subset_union_left (hXm ▸ hsub s) (fun j hj => hsub j (by simpa [X,hj] using (hZ j).2.1))
    obtain ⟨Y,hY,hYcov⟩ := K.collect Q X hpq.1 hpq.2.1 (fun j v hv => by
      by_cases hj : j = s
      · subst j
        exact hpq.2.2 v hv
      · exact cov_mono (hsub j) (by simpa [X,hj] using (hZ j).2.2 v hv))
    have hs : (∑ j ∈ univ.erase s, (X j).card) ≤ 3*(r-1) := by
      calc
        _ ≤ ∑ _ ∈ univ.erase s, 3 := Finset.sum_le_sum fun j hj => by
          simpa [X,(mem_erase.mp hj).1] using (hZ j).1
        _ = _ := by simp [card_erase_of_mem (mem_univ s),Nat.mul_comm]
    have he := Finset.sum_erase_add (s := (univ : Finset (Fin r))) (fun j => (X j).card) (mem_univ s)
    have hr : 0 < r := Nat.zero_lt_of_lt s.isLt
    rw [hXm] at he
    exact ⟨Y,by omega,hYcov⟩
  have pCase {u : V} (s : Fin r) (hu : u ∈ bd (A s) (B s) (c s) (d s))
      (hup : closed F u p) : ∃ X : Finset V, X.card ≤ 3*r ∧ ∀ v, cov F X v := by
    obtain ⟨Xm,hm,hum,⟨b,hbf,hbm⟩,hcov⟩ := (K.piece s).withFree hu
    refine saveBlock s ∅ Xm (by simpa using hm) c (fun j => bdC ..) ?_
    intro U _ hU _
    exact ⟨⟨u,hU hum,hup⟩,⟨b,hU hbm,Or.inr (lift ((K.adjQ _).mpr (Or.inr ⟨s,hbf⟩)))⟩,
      fun t ht => cov_mono hU (cov_lift (hcov t ht))⟩
  have qCase {u : V} (s : Fin r) (hu : u ∈ bd (A s) (B s) (c s) (d s))
      (hnu : ¬ G.Adj u q) (hqu : closed F q u) :
      ∃ X : Finset V, X.card ≤ 3*r ∧ ∀ v, cov F X v := by
    have hut : u ∈ bd (A s) (T s) (c s) (d s) := by
      by_contra hh
      exact hnu ((K.adjQ _).mpr (Or.inr ⟨s,outsideTarget hu hh⟩))
    obtain ⟨Xm,_,hm,hcov⟩ := (K.piece s).omitProtected hut
    refine saveBlock s {q} Xm (by simpa using Nat.add_le_add_left hm 1) c (fun j => bdC ..) ?_
    intro U hQ hU _
    have hq := hQ (mem_singleton_self q)
    refine ⟨⟨q,hq,Or.inr (lift ((K.adjP _).mpr rfl))⟩,⟨q,hq,Or.inl rfl⟩,?_⟩
    intro t ht
    by_cases htu : t = u
    · exact ⟨q,hq,htu.symm ▸ hqu⟩
    by_cases htt : t ∈ bd (A s) (T s) (c s) (d s)
    · exact cov_mono hU (cov_lift (hcov t htt htu))
    · exact K.freeCovered lift hq (outsideTarget ht htt)
  have cross {u v : V} {s k : Fin r} (hsk : s ≠ k)
      (hu : u ∈ bd (A s) (T s) (c s) (d s)) (hv : v ∈ bd (A k) (B k) (c k) (d k))
      (hvu : closed F v u) : ∃ X : Finset V, X.card ≤ 3*r ∧ ∀ v, cov F X v := by
    obtain ⟨Xm,_,hm,hcov⟩ := (K.piece s).omitProtected hu
    let f (j : Fin r) := if j = k then v else c j
    have hfk : f k = v := by simp [f]
    refine saveBlock s {q} Xm (by simpa using Nat.add_le_add_left hm 1) f ?_ ?_
    · intro j
      by_cases h : j = k
      · subst j
        simpa [hfk] using hv
      · simpa [f,h] using bdC (A j) (B j) (c j) (d j)
    · intro U hQ hU hF
      have hq := hQ (mem_singleton_self q)
      refine ⟨⟨q,hq,Or.inr (lift ((K.adjP _).mpr rfl))⟩,⟨q,hq,Or.inl rfl⟩,?_⟩
      intro t ht
      by_cases htu : t = u
      · exact ⟨v,hfk ▸ hF k hsk.symm,htu.symm ▸ hvu⟩
      by_cases htt : t ∈ bd (A s) (T s) (c s) (d s)
      · exact cov_mono hU (cov_lift (hcov t htt htu))
      · exact K.freeCovered lift hq (outsideTarget ht htt)
  rcases K.all x with hxp|hxq|⟨s,hxs⟩ <;> rcases K.all y with hyp|hyq|⟨k,hyk⟩
  · exact (hne (hxp.trans hyp.symm)).elim
  · exact (hn (hxp.symm ▸ hyq.symm ▸ (K.adjQ p).mpr (Or.inl rfl))).elim
  · exact pCase k hyk (hxp ▸ hyx)
  · exact (hn (hyp.symm ▸ hxq.symm ▸ (K.adjP q).mpr rfl)).elim
  · exact (hne (hxq.trans hyq.symm)).elim
  · exact qCase k hyk (fun h => hn (hxq.symm ▸ h.symm)) (hxq ▸ hxy)
  · exact pCase s hxs (hyp ▸ hxy)
  · exact qCase s hxs (fun h => hn (hyq.symm ▸ h)) (hyq ▸ hyx)
  · by_cases hsk : s = k
    · subst k
      obtain ⟨Xm,_,hm,hcov⟩ := (K.piece s).critical hxs hyk hne hn
      refine saveBlock s {q} Xm (by simpa using Nat.add_le_add_left hm 1) c (fun j => bdC ..) ?_
      intro U hQ hU _
      have hq := hQ (mem_singleton_self q)
      exact ⟨⟨q,hq,Or.inr (lift ((K.adjP _).mpr rfl))⟩,⟨q,hq,Or.inl rfl⟩,
        fun t ht => cov_mono hU (hcov t ht)⟩
    · by_cases hx : x ∈ bd (A s) (T s) (c s) (d s)
      · exact cross hsk hx hyk hyx
      · by_cases hy : y ∈ bd (A k) (T k) (c k) (d k)
        · exact cross (Ne.symm hsk) hy hxs hxy
        · exact (hf ⟨s,k,hsk,outsideTarget hxs hx,outsideTarget hyk hy⟩).elim

end Shared

namespace Block

variable {G : SimpleGraph V} {A B T : Finset V} {c d : V} {e : V → Finset V}
variable (K : Block G A B T c d e)
include K

private theorem common {x y : V} (hx : x ∈ bd A B c d) (hy : y ∈ bd A B c d) :
    ∃ z, closed G x z ∧ closed G y z := by
  obtain ⟨a,ha,_,_⟩ := outside_pair K.large c d
  have bToTwin {b : V} (hb : b ∈ B) :
      ∃ a ∈ A, closed G b a := by
    obtain ⟨u,v,_,he⟩ := two_of_card (K.idx b hb).2
    obtain ⟨a,ha,hu,hv⟩ := outside_pair K.large u v
    exact ⟨a,ha,K.bA hb ha (by simp [he,hu,hv])⟩
  have abCommon {a b : V} (ha : a ∈ A) (hb : b ∈ B) : ∃ z, closed G a z ∧ closed G b z := by
    obtain ⟨z,hz,hn⟩ := K.indexAvoid ha
    exact ⟨z,closed_symm (K.bA hz ha hn),K.bB hb hz⟩
  rcases bd_mem.mp hx with hx|hc|hd|hx <;> rcases bd_mem.mp hy with hy|hc'|hd'|hy
  · exact ⟨c,K.aC hx,K.aC hy⟩
  · exact ⟨c,K.aC hx,Or.inl hc'⟩
  · exact ⟨d,K.aD hx,Or.inl hd'⟩
  · exact abCommon hx hy
  · exact ⟨c,Or.inl hc,K.aC hy⟩
  · exact ⟨c,Or.inl hc,Or.inl hc'⟩
  · exact ⟨a,hc.symm ▸ K.cA ha,hd'.symm ▸ K.dA ha⟩
  · obtain ⟨z,hz,hh⟩ := bToTwin hy
    exact ⟨z,hc.symm ▸ K.cA hz,hh⟩
  · exact ⟨d,Or.inl hd,K.aD hy⟩
  · exact ⟨a,hd.symm ▸ K.dA ha,hc'.symm ▸ K.cA ha⟩
  · exact ⟨d,Or.inl hd,Or.inl hd'⟩
  · obtain ⟨z,hz,hh⟩ := bToTwin hy
    exact ⟨z,hd.symm ▸ K.dA hz,hh⟩
  · obtain ⟨z,hz,hh⟩ := abCommon hy hx
    exact ⟨z,hh,hz⟩
  · obtain ⟨z,hz,hh⟩ := bToTwin hx
    exact ⟨z,hh,hc'.symm ▸ K.cA hz⟩
  · obtain ⟨z,hz,hh⟩ := bToTwin hx
    exact ⟨z,hh,hd'.symm ▸ K.dA hz⟩
  · exact ⟨y,K.bB hx hy,Or.inl rfl⟩

end Block

namespace Shared

variable {r : ℕ} {G : SimpleGraph V} {p q : V} {A B T : Fin r → Finset V}
variable {c d : Fin r → V} {e : Fin r → V → Finset V}
variable (K : Shared G p q A B T c d e)
include K

private theorem packingBound :
    IsGreatest {k : ℕ | ∃ P : Finset V, packing G P ∧ P.card = k} (r+1) := by
  have hcover (x : V) : ∃ i, x ∈ zone p q A B c d i := by
    rcases K.all x with rfl|rfl|⟨j,hj⟩
    · exact ⟨none,by simp [zone]⟩
    · exact ⟨none,by simp [zone]⟩
    · exact ⟨some j,hj⟩
  let v : Option (Fin r) → V := fun i => i.elim p c
  have hv (i : Option (Fin r)) : v i ∈ zone p q A B c d i := by
    cases i with
    | none => simp [v,zone]
    | some j => exact bdC ..
  have hvi : Function.Injective v := by
    intro i j h
    by_contra hij
    exact Finset.disjoint_left.mp (K.zoneDis (mem_univ i) (mem_univ j) hij) (hv i) (h.symm ▸ hv j)
  refine ⟨⟨univ.image v,?_,by simp [card_image_of_injective _ hvi]⟩,?_⟩
  · intro u hu w hw hn x hux hwx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    have hij : i ≠ j := fun h => hn (congrArg v h)
    have hh (i : Option (Fin r)) (h : closed G (v i) x) : x ∈ zone p q A B c d i := by
      cases i with
      | none => exact K.pLocal.mp (closed_symm h)
      | some j => exact K.targetLocal (bdC ..) (closed_symm h)
    exact Finset.disjoint_left.mp (K.zoneDis (mem_univ i) (mem_univ j) hij) (hh i hux) (hh j hwx)
  · rintro k ⟨P,hP,rfl⟩
    have hle (i : Option (Fin r)) : (P ∩ zone p q A B c d i).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxP,hx⟩ := mem_inter.mp hx
      obtain ⟨hyP,hy⟩ := mem_inter.mp hy
      by_contra hne
      have h : ∃ z, closed G x z ∧ closed G y z := by
        cases i with
        | none => exact ⟨p,K.pLocal.mpr hx,K.pLocal.mpr hy⟩
        | some j => exact (K.piece j).common hx hy
      obtain ⟨z,hxz,hyz⟩ := h
      exact hP x hxP y hyP hne z hxz hyz
    have h₁ : P ⊆ univ.biUnion (fun i => P ∩ zone p q A B c d i) := by
      intro x hx
      obtain ⟨i,hi⟩ := hcover x
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hx,hi⟩⟩
    calc
      _ ≤ _ := card_le_card h₁
      _ ≤ ∑ i : Option (Fin r), (P ∩ zone p q A B c d i).card := card_biUnion_le
      _ ≤ ∑ _ : Option (Fin r), 1 := Finset.sum_le_sum fun i _ => hle i
      _ = _ := by simp

end Shared

private def hits (X Y : Finset V) := ∃ t ∈ Y, t ∈ X
private def receives (G : SimpleGraph V) (X Y : Finset V) :=
  hits X Y ∨ ∀ t ∈ Y, cov G X t
private def saves (G : SimpleGraph V) (X A : Finset V) (c d : V) :=
  cov G X c ∧ cov G X d ∧ c ∉ X ∧ d ∉ X ∧ ∃ u ∈ A, ¬ cov G X u

omit [DecidableEq V] in
private theorem receive_singleton {G : SimpleGraph V} {X : Finset V} {a : V} :
    receives G X {a} ↔ cov G X a := by
  simp only [receives,hits,mem_singleton,exists_eq_left,forall_eq]
  exact ⟨fun h => h.elim (fun ha => ⟨a,ha,Or.inl rfl⟩) id,Or.inr⟩

private noncomputable def bit (P : Prop) : ℕ := if P then 1 else 0

namespace Block

variable {G : SimpleGraph V} {A B T : Finset V} {c d : V} {e : V → Finset V}
variable (K : Block G A B T c d e)
include K

private theorem cardRow (X : Finset V) :
    bit (receives G X T) + (if saves G X A c d then 1 else bit (cov G X c) + bit (cov G X d)) ≤
      X.card := by
  have takesT : receives G X T → ∃ x ∈ X, x ∈ A ∨ x ∈ B := by
    rintro (⟨t,ht,hx⟩|h)
    · exact ⟨t,hx,Or.inr (K.tb ht)⟩
    · obtain ⟨t,ht⟩ := K.tNonempty
      obtain ⟨x,hx,hxt⟩ := h t ht
      exact ⟨x,hx,((K.atT t ht _).mp hxt).elim Or.inr (fun h => Or.inl h.1)⟩
  have onlyA {a : V} (ha : a ∈ A)
      (h : ∀ x ∈ X, x = a ∨ x = c ∨ x = d) : ¬ receives G X T := by
    rintro (⟨b,hb,hbx⟩|hh)
    · have ht := K.tb hb
      rcases h b hbx with he|he|he
      · exact K.ab ha (he ▸ ht)
      · exact K.cb (he ▸ ht)
      · exact K.db (he ▸ ht)
    · obtain ⟨b,hb,hab⟩ := K.meets a ha
      obtain ⟨x,hx,hxb⟩ := hh b hb
      rcases h x hx with he|he|he
      · exact ((K.atT b hb a).mp (he ▸ hxb)).elim (K.ab ha) (fun h => h.2 hab)
      · exact ((K.atT b hb c).mp (he ▸ hxb)).elim K.cb (fun h => K.ca h.1)
      · exact ((K.atT b hb d).mp (he ▸ hxb)).elim K.db (fun h => K.da h.1)
  have onlyTwo {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
      (hc : X.card < 3) : ∀ x ∈ X, x = a ∨ x = b := by
    have hsub : {a,b} ⊆ X := by simp [insert_subset,ha,hb]
    have hcard : ({a,b} : Finset V).card = 2 := by simp [hab]
    have he := eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    simpa [← he] using hx
  have hboth (ht : receives G X T) (hc : cov G X c) (hd : cov G X d) (hs : ¬ saves G X A c d) :
      3 ≤ X.card := by
    by_contra! hcard
    rcases (K.localC.mp hc) with hcx|⟨a,hax,haa⟩
    · rcases (K.localD.mp hd) with hdx|⟨a,hax,haa⟩
      · obtain ⟨x,hx,hxa|hxb⟩ := takesT ht
        · exact ((onlyTwo hcx hdx K.cd hcard) x hx).elim (fun h => K.ca (h ▸ hxa)) (fun h => K.da (h ▸ hxa))
        · exact ((onlyTwo hcx hdx K.cd hcard) x hx).elim (fun h => K.cb (h ▸ hxb)) (fun h => K.db (h ▸ hxb))
      · have h := onlyTwo hax hcx (fun h => K.ca (h ▸ haa)) hcard
        exact onlyA haa (fun x hx => (h x hx).imp_right Or.inl) ht
    · by_cases hcx : c ∈ X
      · have h := onlyTwo hax hcx (fun h => K.ca (h ▸ haa)) hcard
        exact onlyA haa (fun x hx => (h x hx).imp_right Or.inl) ht
      by_cases hdx : d ∈ X
      · have h := onlyTwo hax hdx (fun h => K.da (h ▸ haa)) hcard
        exact onlyA haa (fun x hx => (h x hx).imp_right Or.inr) ht
      have hall : ∀ u ∈ A, cov G X u := fun u hu => by
        by_contra hn
        exact hs ⟨hc,hd,hcx,hdx,u,hu,hn⟩
      exact (Nat.not_lt_of_ge (K.needsThree hc hd ht hall)) hcard
  have twoCT (ht : receives G X T) (hc : cov G X c) : 2 ≤ X.card := by
    by_contra! hn
    rcases K.localC.mp hc with hcx|⟨a,hax,haa⟩
    · obtain ⟨x,hx,hh⟩ := takesT ht
      have he := card_le_one.mp (show X.card ≤ 1 by omega) x hx c hcx
      exact hh.elim (fun h => K.ca (he ▸ h)) (fun h => K.cb (he ▸ h))
    · exact onlyA haa (fun x hx => Or.inl (card_le_one.mp (by omega) x hx a hax)) ht
  have twoDT (ht : receives G X T) (hd : cov G X d) : 2 ≤ X.card := by
    by_contra! hn
    rcases K.localD.mp hd with hdx|⟨a,hax,haa⟩
    · obtain ⟨x,hx,hh⟩ := takesT ht
      have he := card_le_one.mp (show X.card ≤ 1 by omega) x hx d hdx
      exact hh.elim (fun h => K.da (he ▸ h)) (fun h => K.db (he ▸ h))
    · exact onlyA haa (fun x hx => Or.inl (card_le_one.mp (by omega) x hx a hax)) ht
  have twoCD (hc : cov G X c) (hd : cov G X d) (hs : ¬ saves G X A c d) : 2 ≤ X.card := by
    by_contra! hn
    rcases K.localC.mp hc with hcx|⟨a,hax,haa⟩
    · rcases K.localD.mp hd with hdx|⟨a,hax,haa⟩
      · exact K.cd (card_le_one.mp (by omega) c hcx d hdx)
      · exact K.ca ((card_le_one.mp (by omega) a hax c hcx) ▸ haa)
    · have hc' : c ∉ X := fun h => K.ca ((card_le_one.mp (by omega) a hax c h) ▸ haa)
      have hd' : d ∉ X := fun h => K.da ((card_le_one.mp (by omega) a hax d h) ▸ haa)
      obtain ⟨u,hu,hua,_⟩ := outside_pair K.large a a
      refine hs ⟨hc,hd,hc',hd',u,hu,?_⟩
      rintro ⟨b,hbx,hbu⟩
      have he := card_le_one.mp (show X.card ≤ 1 by omega) b hbx a hax
      subst b
      rcases (K.atA _ hu _).mp hbu with h|h|h|h
      · exact hua h.symm
      · exact K.ca (h ▸ haa)
      · exact K.da (h ▸ haa)
      · exact K.ab haa h.1
  have pos {v} : cov G X v → 1 ≤ X.card := fun ⟨a,ha,_⟩ => card_pos.mpr ⟨a,ha⟩
  have posT : receives G X T → 1 ≤ X.card := fun h => by
    obtain ⟨a,ha,_⟩ := takesT h
    exact card_pos.mpr ⟨a,ha⟩
  by_cases hs : saves G X A c d
  · by_cases ht : receives G X T
    · simpa [hs,bit,ht] using twoCT ht hs.1
    · simpa [hs,bit,ht] using pos hs.1
  · by_cases ht : receives G X T <;> by_cases hc : cov G X c <;> by_cases hd : cov G X d
    · simpa [hs,bit,ht,hc,hd] using hboth ht hc hd hs
    · simpa [hs,bit,ht,hc,hd] using twoCT ht hc
    · simpa [hs,bit,ht,hc,hd] using twoDT ht hd
    · simpa [hs,bit,ht,hc,hd] using posT ht
    · simpa [hs,bit,ht,hc,hd] using twoCD hc hd hs
    · simpa [hs,bit,ht,hc,hd] using pos hc
    · simpa [hs,bit,ht,hc,hd] using pos hd
    · simp [hs,bit,ht,hc,hd]

end Block

private abbrev Lbl (r : ℕ) := Option (Fin r × Fin 3)

private def labTest {r : ℕ} (p : V) (T : Fin r → Finset V) (c d : Fin r → V) :
    Lbl r → Finset V
  | none => {p}
  | some (j,k) => ![T j,{c j},{d j}] k

private def labPair {r : ℕ} (j : Fin r) : Finset (Lbl r) := {some (j,1),some (j,2)}

private noncomputable def rowActive {r : ℕ} (G : SimpleGraph V) (A : Fin r → Finset V)
    (c d : Fin r → V) (X : Finset V) :=
  univ.filter fun j => saves G X (A j) (c j) (d j)

private noncomputable def rowFixed {r : ℕ} (G : SimpleGraph V) (p : V)
    (A T : Fin r → Finset V) (c d : Fin r → V) (X : Finset V) :=
  univ.filter fun i => receives G X (labTest p T c d i) ∧
    ∀ j ∈ rowActive G A c d X, i ∉ labPair j

private noncomputable def rowGroups {r : ℕ} (G : SimpleGraph V) (A : Fin r → Finset V)
    (c d : Fin r → V) (X : Finset V) :=
  (rowActive G A c d X).image fun j => (labPair j,labPair j)

private theorem pair_mem {r : ℕ} {j : Fin r} {i : Lbl r} :
    i ∈ labPair j ↔ i = some (j,1) ∨ i = some (j,2) := by simp [labPair]

private theorem pair_card {r : ℕ} (j : Fin r) : (labPair j).card = 2 := by
  simp [labPair,show (1 : Fin 3) ≠ 2 by decide]

private theorem pair_disj {r : ℕ} {j k : Fin r} (h : j ≠ k) :
    Disjoint (labPair j) (labPair k) := by
  apply Finset.disjoint_left.mpr
  intro i hi hk
  rcases pair_mem.mp hi with rfl|rfl <;> simp [pair_mem,h] at hk

private theorem pair_inj {r : ℕ} :
    Function.Injective fun j : Fin r => (labPair j,labPair j) := by
  intro j k h
  by_contra hn
  have hmem : some (j,1) ∈ labPair j := by simp [pair_mem]
  exact Finset.disjoint_left.mp (pair_disj hn) hmem ((show labPair j = labPair k from congrArg Prod.fst h) ▸ hmem)

private theorem card_eq_sum_bit {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset ι) :
    F.card = ∑ i : ι, bit (i ∈ F) := by
  have h : univ.filter (fun i => i ∈ F) = F := by ext; simp
  conv_lhs => rw [← h,card_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ F <;> simp [hi,bit]

private theorem card_labels {r : ℕ} (F : Finset (Lbl r)) :
    F.card = bit (none ∈ F) +
      ∑ j : Fin r, (bit (some (j,0) ∈ F) + (bit (some (j,1) ∈ F) + bit (some (j,2) ∈ F))) := by
  rw [card_eq_sum_bit,Fintype.sum_option,Fintype.sum_prod_type]
  apply congrArg (Nat.add _)
  apply sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp

section Row

variable {r : ℕ} {G : SimpleGraph V} {p : V} {A T : Fin r → Finset V}
variable {c d : Fin r → V} {X : Finset V}

omit [DecidableEq V] in
private theorem active_mem {j : Fin r} :
    j ∈ rowActive G A c d X ↔ saves G X (A j) (c j) (d j) := by simp [rowActive]

omit [DecidableEq V] in
private theorem fixed_mem {i : Lbl r} :
    i ∈ rowFixed G p A T c d X ↔ receives G X (labTest p T c d i) ∧
      ∀ j ∈ rowActive G A c d X, i ∉ labPair j := by simp [rowFixed]

omit [DecidableEq V] in
private theorem fixed_none :
    none ∈ rowFixed G p A T c d X ↔ cov G X p := by
  simp [fixed_mem,pair_mem,labTest,receive_singleton]

omit [DecidableEq V] in
private theorem fixed_zero (j : Fin r) :
    some (j,0) ∈ rowFixed G p A T c d X ↔ receives G X (T j) := by
  simp [fixed_mem,pair_mem,labTest,show (0 : Fin 3) ≠ 1 by decide,show (0 : Fin 3) ≠ 2 by decide]

omit [DecidableEq V] in
private theorem fixed_one (j : Fin r) :
    some (j,1) ∈ rowFixed G p A T c d X ↔ cov G X (c j) ∧ j ∉ rowActive G A c d X := by
  simp [fixed_mem,pair_mem,labTest,receive_singleton,show (1 : Fin 3) ≠ 2 by decide]

omit [DecidableEq V] in
private theorem fixed_two (j : Fin r) :
    some (j,2) ∈ rowFixed G p A T c d X ↔ cov G X (d j) ∧ j ∉ rowActive G A c d X := by
  simp [fixed_mem,pair_mem,labTest,receive_singleton,show (2 : Fin 3) ≠ 1 by decide]

omit [DecidableEq V] in
private theorem groups_mem {b : Finset (Lbl r) × Finset (Lbl r)} :
    b ∈ rowGroups G A c d X ↔ ∃ j ∈ rowActive G A c d X, (labPair j,labPair j) = b :=
  mem_image

omit [DecidableEq V] in
private theorem groups_card :
    (rowGroups G A c d X).card = (rowActive G A c d X).card :=
  card_image_of_injective _ pair_inj

omit [DecidableEq V] in
private theorem fee_eq :
    (rowFixed G p A T c d X).card + ∑ b ∈ rowGroups G A c d X, (b.1.card - 1) =
      bit (cov G X p) + ∑ j : Fin r, (bit (receives G X (T j)) +
        (if saves G X (A j) (c j) (d j) then 1 else bit (cov G X (c j)) + bit (cov G X (d j)))) := by
  have hs : (∑ b ∈ rowGroups G A c d X, (b.1.card - 1)) = ∑ j : Fin r, bit (j ∈ rowActive G A c d X) := by
    calc
      _ = ∑ _ ∈ rowGroups G A c d X, 1 := sum_congr rfl (fun b hb => by
        obtain ⟨j,_,rfl⟩ := groups_mem.mp hb
        simp [pair_card])
      _ = (rowActive G A c d X).card := by simp [groups_card]
      _ = _ := card_eq_sum_bit _
  rw [hs,card_labels]
  simp only [fixed_none,fixed_zero,fixed_one,fixed_two]
  rw [Nat.add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ rowActive G A c d X
  · simp [h,bit,active_mem.mp h]
  · have hn : ¬ saves G X (A j) (c j) (d j) := fun hh => h (active_mem.mpr hh)
    simp [h,bit,hn]

end Row

namespace Shared

variable {r : ℕ} {G : SimpleGraph V} {p q : V} {A B T : Fin r → Finset V}
variable {c d : Fin r → V} {e : Fin r → V → Finset V}
variable (K : Shared G p q A B T c d e)
include K

private theorem fee_le (X : Finset V) :
    (rowFixed G p A T c d X).card + ∑ b ∈ rowGroups G A c d X, (b.1.card - 1) ≤ X.card := by
  rw [fee_eq]
  have hp : bit (cov G X p) ≤ (X ∩ {p,q}).card := by
    by_cases h : cov G X p
    · simp only [bit,h,ite_true]
      obtain ⟨a,ha,hp⟩ := h
      exact card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,K.pLocal.mp hp⟩⟩
    · simp [bit,h]
  have hblock (j : Fin r) :
      bit (receives G X (T j)) +
        (if saves G X (A j) (c j) (d j) then 1 else bit (cov G X (c j)) + bit (cov G X (d j))) ≤
          (X ∩ bd (A j) (B j) (c j) (d j)).card := by
    let Y := X ∩ bd (A j) (B j) (c j) (d j)
    have hmem {v : V} (hv : v ∈ bd (A j) (T j) (c j) (d j)) : v ∈ Y ↔ v ∈ X :=
      ⟨fun h => (mem_inter.mp h).1,fun h => mem_inter.mpr ⟨h,K.targetSub j hv⟩⟩
    have hcov {v : V} (hv : v ∈ bd (A j) (T j) (c j) (d j)) : cov G Y v ↔ cov G X v :=
      ⟨cov_mono inter_subset_left,fun ⟨a,ha,h⟩ => ⟨a,mem_inter.mpr ⟨ha,K.targetLocal hv h⟩,h⟩⟩
    have hT : receives G Y (T j) ↔ receives G X (T j) := by
      unfold receives hits
      exact or_congr (exists_congr fun v => and_congr_right fun hv => hmem (bdB hv))
        (forall_congr' fun v => imp_congr_right fun hv => hcov (bdB hv))
    have hA : (∃ u ∈ A j, ¬ cov G Y u) ↔ (∃ u ∈ A j, ¬ cov G X u) :=
      exists_congr fun u => and_congr_right fun hu => not_congr (hcov (bdA hu))
    have hC := hcov (bdC (A j) (T j) (c j) (d j))
    have hD := hcov (bdD (A j) (T j) (c j) (d j))
    have hsave : saves G Y (A j) (c j) (d j) ↔ saves G X (A j) (c j) (d j) := by
      unfold saves
      rw [hC,hD,hmem (bdC ..),hmem (bdD ..),hA]
    simpa only [hT,hC,hD,hsave] using (K.piece j).cardRow Y
  exact (Nat.add_le_add hp (sum_le_sum fun j _ => hblock j)).trans (K.sumZones X)

private theorem testsNonempty (i : Lbl r) : (labTest p T c d i).Nonempty := by
  rcases i with _|⟨j,k⟩
  · simp [labTest]
  · fin_cases k
    · exact (K.piece j).tNonempty
    · simp [labTest]
    · simp [labTest]

end Shared

section RowProperties

variable {r : ℕ} {G : SimpleGraph V} {p : V} {A T : Fin r → Finset V}
variable {c d : Fin r → V} {X : Finset V}

omit [DecidableEq V] in
private theorem received_fixed_or_pair {i : Lbl r} (h : receives G X (labTest p T c d i)) :
    i ∈ rowFixed G p A T c d X ∨ ∃ j ∈ rowActive G A c d X, i ∈ labPair j := by
  by_cases hh : ∀ j ∈ rowActive G A c d X, i ∉ labPair j
  · exact Or.inl (fixed_mem.mpr ⟨h,hh⟩)
  · push Not at hh
    exact Or.inr hh

omit [DecidableEq V] in
private theorem hit_fixed {i : Lbl r} (h : hits X (labTest p T c d i)) :
    i ∈ rowFixed G p A T c d X := by
  refine fixed_mem.mpr ⟨Or.inl h,?_⟩
  intro j hj hp
  have hs := active_mem.mp hj
  rcases pair_mem.mp hp with rfl|rfl
  · exact hs.2.2.1 (by simpa [hits,labTest] using h)
  · exact hs.2.2.2.1 (by simpa [hits,labTest] using h)

omit [DecidableEq V] in
private theorem active_twin_fixed
    {j : Fin r} (hna : j ∉ rowActive G A c d X)
    (hc : cov G X (c j)) (hd : cov G X (d j)) :
    ∀ i ∈ labPair j, i ∈ rowFixed G p A T c d X := by
  intro i hi
  rcases pair_mem.mp hi with rfl|rfl
  · exact (fixed_one j).mpr ⟨hc,hna⟩
  · exact (fixed_two j).mpr ⟨hd,hna⟩

end RowProperties

private noncomputable def layerAt {W : Type} [Fintype V] [DecidableEq W] (D : Finset (V × W)) (y : W) :=
  univ.filter fun x => (x,y) ∈ D

private def dominatesProduct {W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (D : Finset (V × W)) := ∀ z, cov (G.boxProd H) D z

private def domW {W : Type} (H : SimpleGraph W) (Q : Finset W) := ∀ y, cov H Q y

private theorem escape {W : Type} [Fintype V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} (hdom : dominatesProduct G H D) {y : W} {t : V}
    (ht : ¬ cov G (layerAt D y) t) : ∃ z, H.Adj z y ∧ t ∈ layerAt D z := by
  obtain ⟨⟨x,z⟩,hx,h⟩ := hdom (t,y)
  have hL : x ∈ layerAt D z := mem_filter.mpr ⟨mem_univ _,hx⟩
  rcases h with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact (ht ⟨_,hL,Or.inl rfl⟩).elim
  · rcases SimpleGraph.boxProd_adj.mp h with ⟨hadj,he⟩|⟨hadj,he⟩
    · change z = y at he
      subst z
      exact (ht ⟨_,hL,Or.inr hadj⟩).elim
    · change x = t at he
      subst x
      exact ⟨z,hadj,hL⟩

private theorem independent_choice {W : Type} [DecidableEq W] (H : SimpleGraph W) (U : Finset W) :
    ∃ I : Finset W, ∀ y ∈ U, (∃ z ∈ U, H.Adj z y) →
      ∃ z ∈ U, H.Adj z y ∧ (z ∈ I ↔ y ∉ I) := by
  let independent (I : Finset W) := ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v
  let all := U.powerset.filter independent
  obtain ⟨I,hI,hmax⟩ := exists_max_image all card ⟨∅,by simp [all,independent]⟩
  obtain ⟨hIU,hind⟩ : I ⊆ U ∧ independent I := by simpa [all] using hI
  refine ⟨I,fun y hy hex => ?_⟩
  by_cases hyI : y ∈ I
  · obtain ⟨z,hz,hzy⟩ := hex
    have hn : z ∉ I := fun h => hind z h y hyI hzy
    exact ⟨z,hz,hzy,by simp [hn,hyI]⟩
  · have hex' : ∃ z ∈ I, H.Adj z y := by
      by_contra! hh
      have hs : insert y I ∈ all := by
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hy,hIU⟩),?_⟩
        intro u hu v hv huv
        rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with hh'|hv
        · exact huv.ne hh'.symm
        · exact hh v hv huv.symm
        · exact hh u hu (hh' ▸ huv)
        · exact hind u hu v hv huv
      have hr := hmax (insert y I) hs
      rw [card_insert_of_notMem hyI] at hr
      omega
    obtain ⟨z,hz,hzy⟩ := hex'
    exact ⟨z,hIU hz,hzy,by simp [hz,hyI]⟩

private theorem anchors_of_labels {W Λ : Type} [Fintype V] [Fintype Λ] [DecidableEq W]
    (D : Finset (V × W)) (H : SimpleGraph W) (test : Λ → Finset V) (L : W → Finset Λ)
    (hsize : ∀ y, (L y).card ≤ (layerAt D y).card)
    (hhit : ∀ y i, hits (layerAt D y) (test i) → i ∈ L y)
    (hall : ∀ y i, ∃ z, (z = y ∨ H.Adj z y) ∧ i ∈ L z) :
    ∃ parts : Λ → Finset (V × W),
      (∀ i, parts i ⊆ D ∧ (∀ j, i ≠ j → Disjoint (parts i) (parts j)) ∧
        domW H ((parts i).image Prod.snd) ∧
        (∀ y, hits (layerAt D y) (test i) → y ∈ (parts i).image Prod.snd)) := by
  have emb (y : W) : Nonempty ({i // i ∈ L y} ↪ {x // x ∈ layerAt D y}) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hsize y
  let f (y : W) := (emb y).some
  let parts (i : Λ) := D.filter fun v => ∃ hi : i ∈ L v.2, (f v.2 ⟨i,hi⟩).val = v.1
  have hproj {y : W} {i : Λ} (hi : i ∈ L y) : y ∈ (parts i).image Prod.snd := by
    let x := f y ⟨i,hi⟩
    have hx : (x.val,y) ∈ D := (mem_filter.mp x.property).2
    exact mem_image.mpr ⟨(x.val,y),mem_filter.mpr ⟨hx,hi,rfl⟩,rfl⟩
  refine ⟨parts,fun i => ⟨filter_subset _ _,?_,?_,fun y hy => hproj (hhit y i hy)⟩⟩
  · intro j hne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨hi,he⟩ := (mem_filter.mp hi).2
    obtain ⟨hj,he'⟩ := (mem_filter.mp hj).2
    exact hne (congrArg Subtype.val ((f v.2).injective (Subtype.ext (he.trans he'.symm))))
  · intro y
    obtain ⟨z,hz,hi⟩ := hall y i
    exact ⟨z,hproj hi,hz⟩

private theorem count_anchors {W Λ : Type} [Fintype Λ] [DecidableEq W]
    (D : Finset (V × W)) (H : SimpleGraph W) (parts : Λ → Finset (V × W))
    (hpart : ∀ i, parts i ⊆ D ∧ (∀ j, i ≠ j → Disjoint (parts i) (parts j)) ∧
        domW H ((parts i).image Prod.snd))
    (h : ℕ) (hle : IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ domW H Q} h) :
    Fintype.card Λ * h ≤ D.card := by
  have hd : (univ.biUnion parts) ⊆ D := fun a ha => by
    obtain ⟨i,_,ha⟩ := mem_biUnion.mp ha
    exact (hpart i).1 ha
  have hdis : ((univ : Finset Λ) : Set Λ).PairwiseDisjoint parts :=
    fun i _ j _ hij => (hpart i).2.1 j hij
  calc
    _ = ∑ _ : Λ, h := by simp
    _ ≤ ∑ i : Λ, (parts i).card := Finset.sum_le_sum fun i _ =>
      (hle.2 ⟨_,rfl,(hpart i).2.2⟩).trans card_image_le
    _ = (univ.biUnion parts).card := (card_biUnion hdis).symm
    _ ≤ D.card := card_le_card hd

namespace Shared

variable {r : ℕ} {G : SimpleGraph V} {p q : V} {A B T : Fin r → Finset V}
variable {c d : Fin r → V} {e : Fin r → V → Finset V}
variable (K : Shared G p q A B T c d e)
include K

private theorem productParts [Fintype V] {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (D : Finset (V × W)) (hdom : dominatesProduct G H D) :
    (∃ parts : Lbl r → Finset (V × W),
      ∀ i, parts i ⊆ D ∧ (∀ j, i ≠ j → Disjoint (parts i) (parts j)) ∧
        domW H ((parts i).image Prod.snd) ∧
        (∀ y, hits (layerAt D y) (labTest p T c d i) → y ∈ (parts i).image Prod.snd)) ∧
    (∀ h, IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ domW H Q} h →
      (3*r+1)*h ≤ D.card) := by
  let X := layerAt D
  let F (y : W) := rowFixed G p A T c d (X y)
  let J (y : W) := rowActive G A c d (X y)
  let U (j : Fin r) := univ.filter fun y : W => j ∈ J y
  choose I hI using fun j => independent_choice H (U j)
  let pick (j : Fin r) (y : W) : Lbl r := if y ∈ I j then some (j,1) else some (j,2)
  let L (y : W) := F y ∪ (J y).image (fun j => pick j y)
  have fixed {y : W} {i : Lbl r} (hi : i ∈ F y) : i ∈ L y := mem_union_left _ hi
  have chosen {y : W} {j : Fin r} (hj : j ∈ J y) : pick j y ∈ L y :=
    mem_union_right _ (mem_image_of_mem _ hj)
  have pair_or (y : W) (i : Lbl r) (hr : receives G (X y) (labTest p T c d i)) :
      i ∈ F y ∨ ∃ j ∈ J y, i ∈ labPair j :=
    received_fixed_or_pair hr
  have hhit (y : W) (i : Lbl r) (hi : hits (X y) (labTest p T c d i)) : i ∈ L y :=
    fixed (hit_fixed hi)
  have hsize (y : W) : (L y).card ≤ (X y).card := by
    have he : (∑ b ∈ rowGroups G A c d (X y), (b.1.card - 1)) = (J y).card := by
      calc
        _ = ∑ _ ∈ rowGroups G A c d (X y), 1 := sum_congr rfl (fun b hb => by
          obtain ⟨j,_,rfl⟩ := groups_mem.mp hb
          simp [pair_card])
        _ = _ := by simp [J,groups_card]
    calc
      _ ≤ (F y).card + ((J y).image (fun j => pick j y)).card := card_union_le _ _
      _ ≤ (F y).card + (J y).card := Nat.add_le_add_left card_image_le _
      _ ≤ _ := he ▸ K.fee_le (X y)
  have hall (y : W) (i : Lbl r) : ∃ z, (z = y ∨ H.Adj z y) ∧ i ∈ L z := by
    by_cases hr : receives G (X y) (labTest p T c d i)
    · rcases pair_or y i hr with hi|⟨j,hj,hi⟩
      · exact ⟨y,Or.inl rfl,fixed hi⟩
      by_cases hp : pick j y = i
      · exact ⟨y,Or.inl rfl,hp ▸ chosen hj⟩
      have hs := active_mem.mp hj
      obtain ⟨a,ha,hac⟩ := hs.2.2.2.2
      obtain ⟨z,hzy,haz⟩ := escape hdom hac
      by_cases hz : j ∈ J z
      · have hyU : y ∈ U j := mem_filter.mpr ⟨mem_univ _,hj⟩
        have hzU : z ∈ U j := mem_filter.mpr ⟨mem_univ _,hz⟩
        obtain ⟨w,hw,hadj,hopp⟩ := hI j y hyU ⟨z,hzU,hzy⟩
        have hwJ := (mem_filter.mp hw).2
        have he : pick j w = i := by
          rcases pair_mem.mp hi with rfl|rfl
          · have hny : y ∉ I j := fun h => hp (by simp [pick,h])
            simp [pick,hopp.mpr hny]
          · have hy' : y ∈ I j := by by_contra hh; exact hp (by simp [pick,hh])
            have hn : w ∉ I j := fun h => (hopp.mp h) hy'
            simp [pick,hn]
        exact ⟨w,Or.inr hadj,he ▸ chosen hwJ⟩
      · have hc : cov G (X z) (c j) := ⟨a,haz,(K.piece j).aC ha⟩
        have hd : cov G (X z) (d j) := ⟨a,haz,(K.piece j).aD ha⟩
        exact ⟨z,Or.inr hzy,fixed (active_twin_fixed hz hc hd i hi)⟩
    · have hn : ¬ ∀ t ∈ labTest p T c d i, cov G (X y) t := fun h => hr (Or.inr h)
      push Not at hn
      obtain ⟨t,ht,htc⟩ := hn
      obtain ⟨z,hzy,hz⟩ := escape hdom htc
      exact ⟨z,Or.inr hzy,hhit z i ⟨t,ht,hz⟩⟩
  obtain ⟨parts,hparts⟩ := anchors_of_labels D H (labTest p T c d) L hsize hhit hall
  refine ⟨⟨parts,hparts⟩,fun h hh => ?_⟩
  have hcount := count_anchors D H parts (fun i => ⟨(hparts i).1,(hparts i).2.1,(hparts i).2.2.1⟩) h hh
  simpa [Lbl,Nat.mul_comm,Nat.add_comm] using hcount

end Shared

namespace Shared

variable {r : ℕ} {G : SimpleGraph V} {p q : V} {A B T : Fin r → Finset V}
variable {c d : Fin r → V} {e : Fin r → V → Finset V}
variable (K : Shared G p q A B T c d e)
include K

private theorem twoLayers [Fintype V] :
    ∃ D : Finset (V × Fin 2), dominatesProduct G (⊤ : SimpleGraph (Fin 2)) D ∧
      ∀ y : Fin 2, (layerAt D y).card = 2*r+1 ∧
        (∀ i, receives G (layerAt D y) (labTest p T c d i)) ∧
        (rowGroups G A c d (layerAt D y)).card = r := by
  choose b hb using fun j => (K.piece j).tNonempty
  have hbB (j : Fin r) : b j ∈ B j := (K.piece j).tb (hb j)
  choose a₀ a₁ hn he using fun j => two_of_card ((K.piece j).idx _ (hbB j)).2
  let a (j : Fin r) (y : Fin 2) := if y = 0 then a₀ j else a₁ j
  let next (y : Fin 2) : Fin 2 := if y = 0 then 1 else 0
  have hnext (y : Fin 2) : next y ≠ y := by fin_cases y <;> decide
  have hidx (j : Fin r) (y : Fin 2) : e j (b j) = {a j y,a j (next y)} := by
    fin_cases y
    · simpa [a,next] using he j
    · simpa [a,next,pair_comm] using he j
  have ha (j : Fin r) (y : Fin 2) : a j y ∈ A j :=
    ((K.piece j).idx _ (hbB j)).1 (by simp [hidx j y])
  have hna (j : Fin r) (y : Fin 2) : a j y ≠ a j (next y) := by
    fin_cases y
    · simpa [a,next] using hn j
    · simpa [a,next] using (hn j).symm
  let part (y : Fin 2) (j : Fin r) : Finset V := {a j y,b j}
  let X (y : Fin 2) := {p} ∪ univ.biUnion (part y)
  let D := univ.biUnion fun y : Fin 2 => (X y).image fun x => (x,y)
  have hl (y : Fin 2) : layerAt D y = X y := by
    ext x
    simp [layerAt,D]
  have hpart (y : Fin 2) {j : Fin r} {x : V} (h : x ∈ part y j) :
      x ∈ bd (A j) (B j) (c j) (d j) := by
    rcases (show x = a j y ∨ x = b j by simpa [part] using h) with rfl|rfl
    · exact bdA (ha j y)
    · exact bdB (hbB j)
  have hP (y : Fin 2) : p ∈ X y := by simp [X]
  have hXX (y : Fin 2) (j : Fin r) : part y j ⊆ X y := put
  have haX (j : Fin r) (y : Fin 2) : a j y ∈ X y := hXX y j (by simp [part])
  have hbX (j : Fin r) (y : Fin 2) : b j ∈ X y := hXX y j (by simp [part])
  have hpair (y : Fin 2) {j : Fin r} {x : V} (hx : x ∈ X y)
      (hj : x ∈ bd (A j) (B j) (c j) (d j)) : x ∈ part y j := by
    rcases mem_union.mp hx with hx|hx
    · exact (K.noP j ((mem_singleton.mp hx) ▸ hj)).elim
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      have hij := K.uniqueBlock hj (hpart y hi)
      subst i
      exact hi
  have hpD (y : Fin 2) {x : V} (hx : x ∈ X y) : (x,y) ∈ D := by
    rw [← hl] at hx
    exact (mem_filter.mp hx).2
  have hc (j : Fin r) (y : Fin 2) : cov G (X y) (c j) :=
    ⟨a j y,haX j y,(K.piece j).aC (ha j y)⟩
  have hd (j : Fin r) (y : Fin 2) : cov G (X y) (d j) :=
    ⟨a j y,haX j y,(K.piece j).aD (ha j y)⟩
  have ht (j : Fin r) (y : Fin 2) : receives G (X y) (T j) :=
    Or.inl ⟨b j,hb j,hbX j y⟩
  have hmiss (j : Fin r) (y : Fin 2) : ¬ cov G (X y) (a j (next y)) := by
    rintro ⟨x,hx,h⟩
    let L := K.piece j
    have hx' := hpair y hx (K.targetLocal (bdA (ha j (next y))) h)
    rcases (show x = a j y ∨ x = b j by simpa [part] using hx') with rfl|rfl
    · rcases (L.atA _ (ha j (next y)) _).mp h with h|h|h|h
      · exact hna j y h
      · exact L.ca (h ▸ ha j y)
      · exact L.da (h ▸ ha j y)
      · exact L.ab (ha j y) h.1
    · rcases (L.atA _ (ha j (next y)) _).mp h with h|h|h|h
      · exact L.ab (ha j (next y)) (h ▸ hbB j)
      · exact L.cb (h ▸ hbB j)
      · exact L.db (h ▸ hbB j)
      · exact h.2 (by simp [hidx j y])
  refine ⟨D,?_,?_⟩
  · rintro ⟨x,y⟩
    have horiz : cov G (X y) x → cov (G.boxProd (⊤ : SimpleGraph (Fin 2))) D (x,y) := by
      rintro ⟨z,hz,h⟩
      refine ⟨(z,y),hpD y hz,?_⟩
      rcases h with h|h
      · exact Or.inl (congrArg (fun z => (z,y)) h)
      · exact Or.inr (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨h,rfl⟩))
    rcases K.all x with h|h|⟨j,hj⟩
    · subst x
      exact horiz ⟨p,hP y,Or.inl rfl⟩
    · subst x
      exact horiz ⟨p,hP y,Or.inr ((K.adjQ _).mpr (Or.inl rfl))⟩
    · let L := K.piece j
      rcases bd_mem.mp hj with hxa|hxc|hxd|hxb
      · by_cases heq : x = a j (next y)
        · subst x
          exact ⟨(a j (next y),next y),hpD _ (haX j _),
            Or.inr (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hnext y,rfl⟩))⟩
        · apply horiz
          by_cases hx : x = a j y
          · exact ⟨a j y,haX j y,Or.inl hx.symm⟩
          · exact ⟨b j,hbX j y,L.bA (hbB j) hxa (by simp [hidx j y,hx,heq])⟩
      · exact horiz (hxc.symm ▸ hc j y)
      · exact horiz (hxd.symm ▸ hd j y)
      · exact horiz ⟨b j,hbX j y,L.bB (hbB j) hxb⟩
  · intro y
    rw [hl]
    have hpa : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (part y) := by
      intro j _ k _ hjk
      exact (K.disj hjk).mono (fun _ h => hpart y h) (fun _ h => hpart y h)
    have hpc (j : Fin r) : (part y j).card = 2 := by
      have hne : a j y ≠ b j := fun h => (K.piece j).ab (ha j y) (h.symm ▸ hbB j)
      simp [part,hne]
    have hpnot : p ∉ univ.biUnion (part y) := by
      intro h
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact K.noP j (hpart y hj)
    have hcard : (X y).card = 2*r+1 := by
      unfold X
      rw [singleton_union,card_insert_of_notMem hpnot,card_biUnion hpa]
      simp [hpc,Nat.mul_comm]
    refine ⟨hcard,?_,?_⟩
    · rintro (_|⟨j,k⟩)
      · exact Or.inl ⟨p,mem_singleton_self _,hP y⟩
      · fin_cases k
        · exact ht j y
        · exact receive_singleton.mpr (hc j y)
        · exact receive_singleton.mpr (hd j y)
    · rw [groups_card]
      have hAll : rowActive G A c d (X y) = univ := by
        apply eq_univ_of_forall
        intro j
        have nc : c j ∉ X y := by
          intro h
          have hh := hpair y h (bdC ..)
          rcases (show c j = a j y ∨ c j = b j by simpa [part] using hh) with h|h
          · exact (K.piece j).ca (h.symm ▸ ha j y)
          · exact (K.piece j).cb (h.symm ▸ hbB j)
        have nd : d j ∉ X y := by
          intro h
          have hh := hpair y h (bdD ..)
          rcases (show d j = a j y ∨ d j = b j by simpa [part] using hh) with h|h
          · exact (K.piece j).da (h.symm ▸ ha j y)
          · exact (K.piece j).db (h.symm ▸ hbB j)
        exact active_mem.mpr ⟨hc j y,hd j y,nc,nd,_,ha j (next y),hmiss j y⟩
      simp [hAll]

end Shared


private def compatible {r : ℕ} (R O R' O' : Finset (Lbl r)) :=
  (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
  (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
  (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)

namespace Shared

variable {r : ℕ} {G : SimpleGraph V} {p q : V} {A B T : Fin r → Finset V}
variable {c d : Fin r → V} {e : Fin r → V → Finset V}
variable (K : Shared G p q A B T c d e)
include K

private theorem unitTable :
    let S := rowFixed G p A T c d
    let B := rowGroups G A c d
    let E : Finset V → Finset (Lbl r × Lbl r) := fun _ => ∅
    let tests := labTest p T c d
    ∀ X : Finset V,
      (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
        (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
      (∀ e ∈ E X, e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
      (S X).card + ∑ b ∈ B X, (b.1.card - 1) ≤ X.card ∧
      (∀ i, receives G X (tests i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
      (∀ i, hits X (tests i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
      (∀ b ∈ B X, ∃ t, ¬ cov G X t ∧ ∀ Y : Finset V, t ∈ Y →
        (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, compatible b.1 b.2 a.1 a.2) ∧
      (∀ e ∈ E X, e.1 ∈ S X ∧ ∃ t, ¬ cov G X t ∧ ∀ Y : Finset V, t ∈ Y →
        e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ∧
      (∀ b ∈ B X, ∃ rank : Lbl r → Fin (Fintype.card (Lbl r)),
        ∀ Y : Finset V, ∀ e ∈ E Y, e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2) := by
  dsimp only
  intro X
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b hb
    obtain ⟨j,hj,rfl⟩ := groups_mem.mp hb
    refine ⟨⟨some (j,1),by simp [pair_mem]⟩,subset_rfl,by simp [pair_card],?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact (fixed_mem.mp hi').2 j hj hi
    · intro b hb hne
      obtain ⟨k,_,rfl⟩ := groups_mem.mp hb
      exact pair_disj (fun h => hne (congrArg (fun l => (labPair l,labPair l)) h))
  · intro b hb
    exact (Finset.notMem_empty b hb).elim
  · exact K.fee_le X
  · intro i hi
    rcases received_fixed_or_pair hi with hi'|⟨j,hj,hij⟩
    · exact Or.inl hi'
    · exact Or.inr (Or.inl ⟨(labPair j,labPair j),groups_mem.mpr ⟨j,hj,rfl⟩,hij⟩)
  · intro i hi
    exact Or.inl (hit_fixed hi)
  · intro b hb
    obtain ⟨j,hj,rfl⟩ := groups_mem.mp hb
    obtain ⟨u,hu,hnu⟩ := (active_mem.mp hj).2.2.2.2
    refine ⟨u,hnu,fun Y hy => ?_⟩
    by_cases hY : j ∈ rowActive G A c d Y
    · refine Or.inr ⟨(labPair j,labPair j),groups_mem.mpr ⟨j,hY,rfl⟩,?_,?_,?_⟩
      · exact ⟨some (j,1),by simp [pair_mem],by simp [pair_mem],some (j,2),
          by simp [pair_mem],by simp [pair_mem],by simp⟩
      · intro i hi
        rcases pair_mem.mp hi with rfl|rfl
        · exact ⟨some (j,2),by simp [pair_mem],by simp [pair_mem],by simp⟩
        · exact ⟨some (j,1),by simp [pair_mem],by simp [pair_mem],by simp⟩
      · intro i hi
        rcases pair_mem.mp hi with rfl|rfl
        · exact ⟨some (j,2),by simp [pair_mem],by simp [pair_mem],by simp⟩
        · exact ⟨some (j,1),by simp [pair_mem],by simp [pair_mem],by simp⟩
    · have hc : cov G Y (c j) := ⟨u,hy,(K.piece j).aC hu⟩
      have hd : cov G Y (d j) := ⟨u,hy,(K.piece j).aD hu⟩
      exact Or.inl ⟨some (j,1),by simp [pair_mem],active_twin_fixed hY hc hd _ (by simp [pair_mem])⟩
  · intro b hb
    exact (Finset.notMem_empty b hb).elim
  · intro b _
    refine ⟨fun _ => ⟨0,Fintype.card_pos⟩,?_⟩
    intro Y e he
    exact (Finset.notMem_empty e he).elim

end Shared

end VizingShared

open VizingShared

theorem Conjectures.Vizing.SimultaneousLabelsOnSharedEdgeBlocks : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∀ (r : ℕ), 0 < r →
    ∀ (p q : V) (A B T : Fin r → Finset V) (c d : Fin r → V)
        (e : Fin r → V → Finset V),
    let S (j : Fin r) := A j ∪ {c j,d j} ∪ T j
    let block (j : Fin r) := A j ∪ {c j,d j} ∪ B j
    let free (x y : V) :=
      ∃ j k, j ≠ k ∧ x ∈ B j \ T j ∧ y ∈ B k \ T k
    let arc (x y : V) := (x = p ∧ y = q) ∨ ∃ j : Fin r,
      (x = q ∧ y ∈ B j \ T j) ∨ (x ∈ A j ∧ (y = c j ∨ y = d j)) ∨
      (x ∈ A j ∧ y ∈ B j ∧ x ∉ e j y) ∨ (x ∈ B j ∧ y ∈ B j ∧ x ≠ y)
    let meets (j : Fin r) (F : Finset V) := ∀ i ∈ A j, ∃ b ∈ F, i ∈ e j b
    p ≠ q → (∀ x, x = p ∨ x = q ∨ ∃ j, x ∈ block j) →
    (∀ j, 3 ≤ (A j).card ∧ Disjoint (A j) (B j) ∧ T j ⊆ B j ∧
      c j ≠ d j ∧ c j ∉ A j ∪ B j ∧ d j ∉ A j ∪ B j ∧
      p ∉ block j ∧ q ∉ block j ∧ (∀ k, j ≠ k → Disjoint (block j) (block k)) ∧
      (∀ b ∈ B j, e j b ⊆ A j ∧ (e j b).card = 2) ∧
      (∀ Z : Finset V, Z ⊆ A j → Z.card = 2 → ∃! b, b ∈ B j ∧ e j b = Z) ∧
      meets j (T j) ∧ (∀ b ∈ T j, ¬ meets j ((T j).erase b))) →
    (∀ x y, ¬ free x y → (G.Adj x y ↔ arc x y ∨ arc y x)) →
    let minD (F : SimpleGraph V) (T : Finset V) (n : ℕ) :=
      IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ F.Adj u v} n
    let pack (P : Finset V) := ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ x : V,
      (u = x ∨ G.Adj u x) → ¬ (v = x ∨ G.Adj v x)
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
    let recv (X T : Finset V) := hit X T ∨ covers X T
    let Λ := Option (Fin r × Fin 3)
    let test : Λ → Finset V := fun i => match i with
      | none => {p}
      | some (j,k) => ![T j,{c j},{d j}] k
    let pair (j : Fin r) : Finset Λ := {some (j,1),some (j,2)}
    let save (X : Finset V) (j : Fin r) := covered X (c j) ∧ covered X (d j) ∧
      c j ∉ X ∧ d j ∉ X ∧ ∃ u ∈ A j, ¬ covered X u
    let active (X : Finset V) := Finset.univ.filter (save X)
    let fixed (X : Finset V) := Finset.univ.filter fun i =>
      recv X (test i) ∧ ∀ j ∈ active X, i ∉ pair j
    let groups (X : Finset V) := (active X).image fun j => (pair j,pair j)
    let agrees (R O R' O' : Finset Λ) :=
      (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
      (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
      (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)
    let fee (S : Finset Λ) (B : Finset (Finset Λ × Finset Λ)) :=
      S.card + ∑ b ∈ B, (b.1.card - 1)
    let valid (T : Λ → Finset V) (M : ℕ) (S : Finset V → Finset Λ)
        (B : Finset V → Finset (Finset Λ × Finset Λ)) (E : Finset V → Finset (Λ × Λ)) :=
      ∀ X : Finset V,
        (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
          (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
        (∀ e ∈ E X, e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
        fee (S X) (B X) ≤ M * X.card ∧
        (∀ i, recv X (T i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
        (∀ i, hit X (T i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
        (∀ b ∈ B X, ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2) ∧
        (∀ e ∈ E X, e.1 ∈ S X ∧ ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ∧
        (∀ b ∈ B X, ∃ rank : Λ → Fin (Fintype.card Λ),
          ∀ Y : Finset V, ∀ e ∈ E Y, e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2)
    G.Connected ∧ minD G Finset.univ (3*r+1) ∧
    IsGreatest {k : ℕ | ∃ P, pack P ∧ P.card = k} (r+1) ∧
    (∀ x y, x ≠ y → ¬ G.Adj x y →
      minD (G ⊔ SimpleGraph.edge x y) Finset.univ (if free x y then 3*r+1 else 3*r)) ∧
    (∀ j, (Finset.univ.filter fun x => covered (S j) x) = block j) ∧
    (∀ i, (test i).Nonempty) ∧ valid test 1 fixed groups (fun _ => ∅) ∧
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W) (D : Finset (V × W)),
    let layer (y : W) := Finset.univ.filter fun x : V => (x,y) ∈ D
    let domH (Q : Finset W) := ∀ y : W, ∃ z ∈ Q, z = y ∨ H.Adj z y
    (∀ z : V × W, ∃ u ∈ D, u = z ∨ (G.boxProd H).Adj u z) →
    let anchors (A : Λ → Finset (V × W)) :=
      (∀ i, A i ⊆ D ∧ (∀ j, i ≠ j → Disjoint (A i) (A j)) ∧
        domH ((A i).image Prod.snd) ∧
        (∀ y, hit (layer y) (test i) → y ∈ (A i).image Prod.snd))
    (∃ parts, anchors parts) ∧
    (∀ h : ℕ, IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ domH Q} h →
      (3*r+1)*h ≤ D.card)) ∧
    ∃ D : Finset (V × Fin 2),
      (∀ z : V × Fin 2, ∃ u ∈ D, u = z ∨ (G.boxProd (⊤ : SimpleGraph (Fin 2))).Adj u z) ∧
      ∀ y : Fin 2,
        let X := Finset.univ.filter fun x : V => (x,y) ∈ D
        X.card = 2*r+1 ∧ (∀ i, recv X (test i)) ∧ (groups X).card = r) := by
  classical
  intro V _ G r _ p q A B T c d e S block free arc meets hp hall hdata hgraph
    minD pack covered covers hit recv Λ test pair save active fixed groups agrees fee valid
  let K : Shared G p q A B T c d e := ⟨hp,hall,hdata,hgraph⟩
  have htest : test = labTest p T c d := by
    funext i
    rcases i with _|⟨j,k⟩ <;> rfl
  have hpair : pair = labPair := rfl
  have hactive : active = rowActive G A c d := by
    funext X
    ext j
    simp only [active,rowActive,Finset.mem_filter]
    rfl
  have hfixed : fixed = rowFixed G p A T c d := by
    funext X
    ext i
    simp only [fixed,rowFixed,Finset.mem_filter,htest,hpair,hactive]
    rfl
  have hgroups : groups = rowGroups G A c d := by
    funext X
    simp only [groups,rowGroups,hactive,hpair]
  refine ⟨K.connected,K.domination,K.packingBound,?_,?_,K.testsNonempty,?_,?_,?_⟩
  · intro x y hxy hn
    by_cases h : allow B T x y
    · have hf : free x y := h
      simp only [hf,ite_true]
      exact K.newLower h
    · have hf : ¬ free x y := h
      simp only [hf,ite_false]
      exact min_of_bounds (K.newUpper hxy hn h) (fun X hX => K.allNewLower X hX)
  · intro j
    have hh := K.targetImage j
    rw [show block j = bd (A j) (B j) (c j) (d j) from rfl, ← hh]
    ext x
    simp only [mem_filter]
    rfl
  · simp only [valid,fee,one_mul,hgroups,hfixed,htest]
    exact K.unitTable
  · intro W _ H D layer domH hD anchors
    have he : layer = layerAt D := by
      funext y
      ext x
      simp only [layer,layerAt,mem_filter]
    simp only [anchors,he]
    exact K.productParts H D hD
  · obtain ⟨D,hD,hY⟩ := K.twoLayers
    refine ⟨D,hD,fun y => ?_⟩
    dsimp only
    have he : (univ.filter fun x : V => (x,y) ∈ D) = layerAt D y := by
      ext x
      simp only [layerAt,mem_filter]
    rw [he,hgroups,htest]
    exact hY y
