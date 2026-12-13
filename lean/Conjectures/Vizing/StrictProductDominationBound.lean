import Conjectures.Vizing.ReservationAndExactDensitySlice
import Conjectures.Vizing.CorrelatedSamplingOnLimitedSets
import Conjectures.Vizing.LimitedSetLocalCoverCharges
import Conjectures.Vizing.PointwiseLimitedBoundAndTrimming
import Conjectures.Vizing.TruncatedIncidenceChargeInequalities
import Conjectures.Vizing.ExclusiveCellsAndCenterCapacity
import Conjectures.Vizing.TwoOrientationRealSystemExclusion
import Conjectures.Vizing.ArbitraryCenterPartitionLedger
import Conjectures.Vizing.CleanRowPackingSelection
import Conjectures.Vizing.EmptyCrossingWitnessCount
import Conjectures.Vizing.TwoResidualRectangleCharges
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

open Finset

/-! The finite counts in both orientations use the same product placement. -/

namespace Conjectures.Vizing.StrictProductDominationReduction

open Classical

variable {V W : Type} [Fintype V] [Fintype W]

def near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

omit [Fintype V] in
theorem near_symm {G : SimpleGraph V} {x y : V} (h : near G x y) : near G y x :=
  h.imp Eq.symm SimpleGraph.Adj.symm

noncomputable def nb (G : SimpleGraph V) (x : V) : Finset V :=
  by
    classical
    exact univ.filter (fun y => y = x ∨ G.Adj y x)

theorem mem_nb {G : SimpleGraph V} {x y : V} : y ∈ nb G x ↔ near G y x := by
  classical
  simp [nb, near]

def covers (G : SimpleGraph V) (A T : Finset V) : Prop :=
  ∀ x ∈ T, ∃ a ∈ A, near G a x

def packing (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (nb G a) (nb G b)

def domMin (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ A : Finset V, A.card = m ∧ covers G A univ} k

def packMax (G : SimpleGraph V) (u : ℕ) : Prop :=
  IsGreatest {m : ℕ | ∃ A : Finset V, A.card = m ∧ packing G A} u

def placement (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)) : Prop :=
  ∀ x, ∃ y ∈ D, near (G.boxProd H) y x

omit [Fintype V] [Fintype W] in
theorem product_near {G : SimpleGraph V} {H : SimpleGraph W} {a x : V} {b y : W} :
    near (G.boxProd H) (a,b) (x,y) ↔
      (near G a x ∧ b = y) ∨ (near H b y ∧ a = x) := by
  simp only [near, Prod.mk.injEq, SimpleGraph.boxProd_adj]
  aesop

theorem dom_pos [Nonempty V] {G : SimpleGraph V} {k : ℕ} (hk : domMin G k) : 0 < k := by
  obtain ⟨A, ha, hA⟩ := hk.1
  obtain ⟨a, ham, _⟩ := hA (Classical.choice (inferInstance : Nonempty V)) (mem_univ _)
  exact ha ▸ card_pos.mpr ⟨a, ham⟩

omit [Fintype V] [Fintype W] in
theorem swap_placement {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    (hD : placement G H D) :
    placement H G (D.map (Equiv.prodComm V W).toEmbedding) := by
  rintro ⟨y,x⟩
  obtain ⟨⟨a,b⟩, hab, hr⟩ := hD (x,y)
  exact ⟨(b,a), mem_map.mpr ⟨_,hab,rfl⟩,
    product_near.mpr (product_near.mp hr).symm⟩

theorem pair_cover (G : SimpleGraph V) (S : Finset V) :
    ∃ C P : Finset V, covers G C S ∧ packing G P ∧ 2*C.card ≤ S.card + P.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hp : packing G S
    · exact ⟨S,S,fun x hx => ⟨x,hx,Or.inl rfl⟩,hp,by omega⟩
    have hex : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ x, near G x a ∧ near G x b := by
      unfold packing at hp
      simp only [Finset.disjoint_left, mem_nb] at hp
      push Not at hp
      exact hp
    obtain ⟨a,ha,b,hb,hab,x,hxa,hxb⟩ := hex
    have hb' := mem_erase.mpr ⟨hab.symm,hb⟩
    have hss : (S.erase a).erase b ⊂ S :=
      ⟨(erase_subset _ _).trans (erase_subset _ _), fun h => (mem_erase.mp (h hb)).1 rfl⟩
    obtain ⟨C,P,hC,hP,hcard⟩ := ih _ hss
    refine ⟨insert x C,P,?_,hP,?_⟩
    · intro y hy
      by_cases ea : y = a
      · exact ⟨x,mem_insert_self _ _,ea.symm ▸ hxa⟩
      by_cases eb : y = b
      · exact ⟨x,mem_insert_self _ _,eb.symm ▸ hxb⟩
      obtain ⟨z,hz,hzy⟩ := hC y (mem_erase.mpr ⟨eb,mem_erase.mpr ⟨ea,hy⟩⟩)
      exact ⟨z,mem_insert_of_mem hz,hzy⟩
    · have h₁ := card_erase_add_one ha
      have h₂ := card_erase_add_one hb'
      have h₃ := card_insert_le x C
      omega

theorem sub_min (G : SimpleGraph V) (T : Finset V) :
    ∃ C : Finset V, covers G C T ∧ ∀ A : Finset V, covers G A T → C.card ≤ A.card := by
  classical
  have hex : ∃ n : ℕ, ∃ A : Finset V, A.card = n ∧ covers G A T :=
    ⟨T.card,T,rfl,fun x hx => ⟨x,hx,Or.inl rfl⟩⟩
  obtain ⟨C,hC,hcov⟩ := Nat.find_spec hex
  exact ⟨C,hcov,fun A hA => hC.symm ▸ Nat.find_min' hex ⟨A,rfl,hA⟩⟩

theorem packing_iff (G : SimpleGraph V) (S : Finset V) :
    packing G S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ ∃ x, near G x a ∧ near G x b := by
  simp only [packing, disjoint_left, mem_nb]
  aesop

theorem packing_exists (G : SimpleGraph V) : ∃ u, packMax G u := by
  classical
  let S := univ.powerset.filter (packing G)
  have hS : S.Nonempty := ⟨∅, by simp [S, packing]⟩
  obtain ⟨n, hn, hmax⟩ := (S.image Finset.card).exists_max_image id (hS.image _)
  refine ⟨n, ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hn
    exact ⟨A, rfl, (mem_filter.mp hA).2⟩
  · rintro _ ⟨A, rfl, hA⟩
    exact hmax A.card (mem_image.mpr ⟨A, by simp [S, hA], rfl⟩)

private noncomputable def part (G : SimpleGraph V) (P : Finset V) (i : Fin 3) : Finset V := by
  classical
  exact if i = 0 then P else if i = 1 then P.biUnion (nb G) \ P else univ \ P.biUnion (nb G)

private theorem part_zero (G : SimpleGraph V) (P : Finset V) : part G P 0 = P := rfl

private theorem part_one (G : SimpleGraph V) (P : Finset V) :
    (by classical exact part G P 1 = P.biUnion (nb G) \ P) := rfl

private theorem part_two (G : SimpleGraph V) (P : Finset V) :
    (by classical exact part G P 2 = univ \ P.biUnion (nb G)) := rfl

private theorem part_rest (G : SimpleGraph V) (P : Finset V) (f : V → ℝ) :
    (by classical exact
      (∑ g ∈ part G P 1, f g) + (∑ g ∈ part G P 2, f g) = ∑ g ∈ univ \ P, f g) := by
  classical
  have hs : P ⊆ P.biUnion (nb G) := fun g hg =>
    mem_biUnion.mpr ⟨g, hg, mem_nb.mpr (Or.inl rfl)⟩
  rw [part_one, part_two]
  linarith only [sum_sdiff hs (f := f), sum_sdiff (subset_univ (P.biUnion (nb G))) (f := f),
    sum_sdiff (subset_univ P) (f := f)]

private theorem part_total (G : SimpleGraph V) (P : Finset V) (f : V → ℝ) :
    (∑ i, ∑ g ∈ part G P i, f g) = ∑ g, f g := by
  classical
  rw [Fin.sum_univ_three, part_zero]
  linarith only [part_rest G P f, sum_sdiff (subset_univ P) (f := f)]

private theorem min_cover (G : SimpleGraph V) (S : Finset V) :
    ∃ P : Finset V,
      covers G P S ∧ IsLeast {m : ℕ | ∃ C : Finset V, C.card = m ∧ covers G C S} P.card := by
  obtain ⟨P, hP, hmin⟩ := sub_min G S
  exact ⟨P, hP, ⟨⟨P, rfl, hP⟩, fun _ ⟨C, hc, hC⟩ => hc ▸ hmin C hC⟩⟩

private theorem min_partition (G : SimpleGraph V) (P S : Finset V)
    (hP : covers G P S) :
    ∃ π : V → Finset V, P.biUnion π = S ∧ (∀ i ∈ P, π i ⊆ nb G i) ∧
      ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (π i) (π j) := by
  classical
  have h (x : V) : ∃ i : V, x ∈ S → i ∈ P ∧ near G x i := by
    by_cases hx : x ∈ S
    · obtain ⟨i, hi, hn⟩ := hP x hx
      exact ⟨i, fun _ => ⟨hi, near_symm hn⟩⟩
    · exact ⟨x, fun hh => (hx hh).elim⟩
  choose f hf using h
  refine ⟨fun i => S.filter (fun x => f x = i), ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).1
    · intro hx
      exact mem_biUnion.mpr ⟨f x, (hf x hx).1, mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro i _ x hx
    obtain ⟨hxs, rfl⟩ := mem_filter.mp hx
    exact mem_nb.mpr (hf x hxs).2
  · intro i _ j _ hij
    exact disjoint_left.mpr fun x hi hj =>
      hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

private theorem completion_card {G : SimpleGraph V} {P I : Finset V} {k : ℕ}
    (hk : domMin G k) (hI : covers G I (part G P 2)) : k ≤ P.card + I.card := by
  classical
  refine (hk.2 ⟨P ∪ I, rfl, ?_⟩).trans (card_union_le _ _)
  intro x _
  by_cases hx : x ∈ P.biUnion (nb G)
  · obtain ⟨g, hg, hxg⟩ := mem_biUnion.mp hx
    exact ⟨g, mem_union_left _ hg, near_symm (mem_nb.mp hxg)⟩
  · obtain ⟨g, hg, hxg⟩ := hI x (by simp [part_two, hx])
    exact ⟨g, mem_union_right _ hg, hxg⟩

private theorem limited_max (G : SimpleGraph V) :
    ∃ S : Finset V, (∀ g, (S ∩ nb G g).card ≤ 2) ∧
      ∀ R : Finset V, (∀ g, (R ∩ nb G g).card ≤ 2) → R.card ≤ S.card := by
  classical
  let A := (univ : Finset V).powerset.filter (fun S => ∀ g, (S ∩ nb G g).card ≤ 2)
  obtain ⟨S, hS, hmax⟩ := A.exists_max_image card ⟨∅, by simp [A]⟩
  exact ⟨S, (mem_filter.mp hS).2, fun R hR => hmax R (by simp [A, hR])⟩

private noncomputable def rows (D : Finset (V × W)) (h : W) : Finset V := by
  classical
  exact univ.filter (fun g => (g,h) ∈ D)

private noncomputable def cols (D : Finset (V × W)) (g : V) : Finset W := by
  classical
  exact univ.filter (fun h => (g,h) ∈ D)

private noncomputable def rect (D : Finset (V × W)) (S : Finset V) (R : Finset W) : ℝ := by
  classical
  exact ((D.filter (fun z => z.1 ∈ S ∧ z.2 ∈ R)).card : ℝ)

omit [Fintype V] in
private theorem rect_rows (D : Finset (V × W)) (S : Finset V) (R : Finset W) :
    (by classical exact rect D S R = ∑ g ∈ S, (((cols D g) ∩ R).card : ℝ)) := by
  classical
  have h := card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
    (s := D.filter (fun z => z.1 ∈ S ∧ z.2 ∈ R)) (fun z hz => (mem_filter.mp hz).2.1)
  rw [rect, h, Nat.cast_sum]
  apply sum_congr rfl
  intro g hg
  congr 1
  apply card_bij (fun z _ => z.2)
  · rintro ⟨a,b⟩ hz
    simp only [mem_filter] at hz
    obtain ⟨⟨hab, _, hb⟩, rfl⟩ := hz
    simpa [cols, hab] using hb
  · rintro ⟨a,b⟩ ha ⟨a',b'⟩ ha' hb
    simp only [mem_filter] at ha ha'
    exact Prod.ext (ha.2.trans ha'.2.symm) hb
  · intro b hb
    simp only [cols, mem_inter, mem_filter, mem_univ, true_and] at hb
    exact ⟨(g,b), by simp [hg, hb.1, hb.2], rfl⟩

omit [Fintype V] [Fintype W] in
private theorem rect_swap (D : Finset (V × W)) (S : Finset V) (R : Finset W) :
    rect (D.map (Equiv.prodComm V W).toEmbedding) R S = rect D S R := by
  classical
  unfold rect
  congr 1
  rw [Finset.filter_map, card_map]
  change (D.filter (fun z => z.2 ∈ R ∧ z.1 ∈ S)).card =
    (D.filter (fun z => z.1 ∈ S ∧ z.2 ∈ R)).card
  simp only [and_comm]

omit [Fintype W] in
private theorem cols_swap (D : Finset (V × W)) (h : W) :
    cols (D.map (Equiv.prodComm V W).toEmbedding) h = rows D h := by
  classical
  ext g
  simp [cols, rows, Equiv.prodComm_symm]

omit [Fintype V] in
private theorem rows_swap (D : Finset (V × W)) (g : V) :
    rows (D.map (Equiv.prodComm V W).toEmbedding) g = cols D g := by
  classical
  ext h
  simp [cols, rows, Equiv.prodComm_symm]

omit [Fintype W] in
private theorem rect_cols (D : Finset (V × W)) (R : Finset W) :
    rect D univ R = ∑ h ∈ R, ((rows D h).card : ℝ) := by
  classical
  rw [← rect_swap, rect_rows]
  simp [cols_swap]

private theorem incidences {α β : Type} [Fintype β]
    (U : Finset α) (R : α → Finset β) :
    (by classical exact
      (∑ b : β, ((U.filter fun a => b ∈ R a).card : ℝ)) =
        ∑ a ∈ U, ((R a).card : ℝ)) := by
  classical
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp

private noncomputable def defect (H : SimpleGraph W)
    (D : Finset (V × W)) (Q : Finset W) (n : ℝ) : ℝ :=
    (∑ h ∈ Q, ((∑ j ∈ nb H h, ((rows D j).card : ℝ)) -
      (((nb H h).biUnion (rows D)).card : ℝ))) / n

private noncomputable def sigma (d : ℝ) (c : ℕ) (p q L : ℝ) : ℝ :=
  if c = 1 then 1 - q else if c = 2 then 2 - 3*q/2 - L/2
  else if c = 3 then 3 - 2*q - 2*L/3 - (d-p)/(1-p)
  else 4 - 5*q/2 - 5*L/6 - 9*(d-p)/(4*(1-p))
private noncomputable def denominator (c : ℕ) (x s : ℝ) : ℝ :=
  let b : ℝ := 7/(72*((c : ℝ)-1))
  (7/12)*(x-7/12)+(119/144-b)*(1-x)+b*s

private structure Side where
  e : ℝ
  j : ℝ
  h : ℝ
  η : ℝ
  z : ℝ
  ξ : ℝ
  μ : ℝ
  J : ℝ
  L : ℝ
  K : Fin 3 → ℝ
  C : Fin 3 → ℝ
  T : Fin 3 → ℝ
  I : Fin 3 → ℝ

private def SideNonneg (a : Side) : Prop :=
  0 ≤ a.e ∧ 0 ≤ a.j ∧ 0 ≤ a.h ∧ 0 ≤ a.η ∧ 0 ≤ a.z ∧
    0 ≤ a.ξ ∧ 0 ≤ a.μ ∧ 0 ≤ a.J ∧ 0 ≤ a.L ∧
    ∀ i, 0 ≤ a.K i ∧ 0 ≤ a.C i ∧ 0 ≤ a.T i ∧ 0 ≤ a.I i

private def SideOK (d x y : ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (otherDefect otherDeficit otherLimited : ℝ) (a : Side) : Prop :=
  let t := 3*d-2
  let w := x*y
  let k := ∑ i, a.K i
  let l := ∑ i, a.C i
  let X := M 1 2 + M 2 2 - a.C 1 - a.C 2
  let F := M 2 1 + M 2 2 - a.K 2
  (∑ i, M i 0) = y-w-a.e+a.j ∧
  (∑ i, M i 1) = w+2*a.e-a.j ∧
  (∑ i, M i 2) = d-y-a.e ∧
  a.e+a.j+k+2*l+a.h+(2-x)*a.η ≤ t+x-y ∧
  a.z+a.ξ ≤ a.j ∧
  (∑ i, a.T i) = w-a.z ∧
  (∀ i, a.I i ≤ a.T i ∧ a.I i ≤ a.K i ∧ a.T i ≤ M i 1) ∧
  M 0 0+a.T 0+a.T 1 ≤ w ∧
  M 0 0+M 0 1-a.ξ+a.T 1 ≤ w ∧
  M 0 1+2*M 0 2-a.K 0-a.C 0 ≤ x-w+x*a.η ∧
  a.μ ≤ a.e ∧ a.μ ≤ a.j ∧
  M 0 0+M 0 1+M 1 0-w ≤ a.μ+otherDefect ∧
  a.J ≤ a.z+y*(t+y-x) ∧
  a.L ≤ min (4*(t+y)/(2-y)) (2*(d-y)/(1-y)) ∧
  d-y+w+a.e-a.j-k-3*a.h ≤ (1-y+a.η)*a.L ∧
  X+F ≥ (1-y)*(1-x)+(1-x)*a.η+(1-y)*otherDeficit ∧
  2*X+F ≥ (1-y)*(2-3*x)+(2-3*x)*a.η+2*(1-y)*otherDeficit ∧
  ∀ c : ℕ, 1 ≤ c → c ≤ 4 →
    let s := sigma d c x y (otherLimited)
    let weight := 2*(c : ℝ)-1
    let r := 2*s-1+y
    (2 ≤ c → a.L * denominator c y s ≤ t+y) ∧
    r * (w-a.z-(∑ i, a.I i)) ≤ a.J+weight*d*a.η ∧
    r * (a.T 1+a.T 2-a.I 1-a.I 2) ≤
      a.J+weight*(d+t+y-x*(2-y))*a.η

private theorem minimum_sizes (G : SimpleGraph V) :
    ∃ γ : Finset V → ℕ, ∀ R, IsLeast
      {m : ℕ | ∃ S : Finset V, S.card = m ∧ covers G S R} (γ R) := by
  have h (R : Finset V) : ∃ m, IsLeast
      {m : ℕ | ∃ S : Finset V, S.card = m ∧ covers G S R} m := by
    obtain ⟨C, _, hC⟩ := min_cover G R
    exact ⟨C.card, hC⟩
  choose γ hγ using h
  exact ⟨γ, hγ⟩

private theorem residual_nonneg {G : SimpleGraph V} {u : ℕ} (hu : packMax G u)
    {γ : Finset V → ℕ}
    (hγ : ∀ R, IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covers G S R} (γ R))
    (R : Finset V) : 0 ≤ (R.card : ℝ) + u - 2 * γ R := by
  obtain ⟨C, P, hC, hP, hcard⟩ := pair_cover G R
  have h₁ := (hγ R).2 ⟨C, rfl, hC⟩
  have h₂ := hu.2 ⟨P, rfl, hP⟩
  have h₃ : 2 * γ R ≤ R.card + u := by omega
  exact sub_nonneg.mpr (by exact_mod_cast h₃)

private theorem row_estimate {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {l : ℕ} (hD : placement G H D) (hl : domMin H l) (g : V) :
    0 ≤ (∑ i ∈ nb G g, ((cols D i).card : ℝ)) - (l : ℝ) := by
  classical
  let F := (nb G g).biUnion (cols D)
  have hF : covers H F univ := by
    intro h _
    obtain ⟨⟨i,j⟩, hij, hr⟩ := hD (g,h)
    rcases product_near.mp hr with ⟨hig, rfl⟩ | ⟨hjh, rfl⟩
    · exact ⟨j, mem_biUnion.mpr ⟨i, mem_nb.mpr hig, by simp [cols, hij]⟩, Or.inl rfl⟩
    · exact ⟨j, mem_biUnion.mpr ⟨i, mem_nb.mpr (Or.inl rfl), by simp [cols, hij]⟩, hjh⟩
  have h := (hl.2 ⟨F, rfl, hF⟩).trans (card_biUnion_le (s := nb G g) (t := cols D))
  apply sub_nonneg.mpr
  rw [← Nat.cast_sum]
  exact_mod_cast h

private theorem remainder_count {D : Finset (V × W)} {I : Finset W} {π : W → Finset W}
    (hπ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j)) (g : V) :
    (by classical exact
      (I.filter (fun i => g ∈ (π i).biUnion (rows D))).card ≤
        (cols D g ∩ I.biUnion π).card) := by
  classical
  let A := I.filter (fun i => g ∈ (π i).biUnion (rows D))
  have h (i : W) : ∃ j, i ∈ A → j ∈ π i ∧ j ∈ cols D g := by
    by_cases hi : i ∈ A
    · obtain ⟨j, hj, hg⟩ := mem_biUnion.mp (mem_filter.mp hi).2
      exact ⟨j, fun _ => ⟨hj, by simpa [cols, rows] using hg⟩⟩
    · exact ⟨i, fun hh => (hi hh).elim⟩
  choose f hf using h
  refine card_le_card_of_injOn f ?_ ?_
  · intro i hi
    exact mem_inter.mpr ⟨(hf i hi).2, mem_biUnion.mpr ⟨i, (mem_filter.mp hi).1, (hf i hi).1⟩⟩
  · intro i hi j hj hij
    by_contra hn
    exact disjoint_left.mp (hπ i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn)
      (hf i hi).1 (hij ▸ (hf j hj).1)

private theorem normalize_product {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (a b : ℝ) :
    (a * b) / (k*l) = (a/k)*(b/l) := by field_simp

/-- Normalize one orientation using the packing, its remainder cover, and maximum limited sets. -/
private theorem orientation [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    {k l u v : ℕ} (hD : placement G H D) (hk : domMin G k) (hl : domMin H l)
    (hu : packMax G u) (hv : packMax H v) (P : Finset V) (hP : packing G P) (hpP : P.card = u)
    (Q : Finset W) (hQ : packing H Q) (hqQ : Q.card = v)
    (I : Finset W) (hI : IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covers H S (part H Q 2)} I.card)
    (s : ℕ) (hs : IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covers G S (part G P 2)} s)
    (S : Finset V) (hS : ∀ g, (S ∩ nb G g).card ≤ 2)
    (hSmax : ∀ R : Finset V, (∀ g, (R ∩ nb G g).card ≤ 2) → R.card ≤ S.card)
    (S' : Finset W)
    (hS'max : ∀ R : Finset W, (∀ h, (R ∩ nb H h).card ≤ 2) → R.card ≤ S'.card)
    (hp : (u : ℝ) / k < 1) (hq : (v : ℝ) / l < 1) :
    let n := (k : ℝ) * l
    let d := (D.card : ℝ) / n
    let p := (u : ℝ) / k
    let q := (v : ℝ) / l
    let table := fun i j => rect D (part G P i) (part H Q j) / n
    let η' := ((u : ℝ) + s - k) / k
    let L' := (S'.card : ℝ) / l
    let ξ' := defect G (D.map (Equiv.prodComm V W).toEmbedding) P n
    ∃ a : Side,
      a.η = ((v : ℝ) + I.card - l) / l ∧
      a.L = (S.card : ℝ) / k ∧ a.ξ = defect H D Q n ∧
      SideNonneg a ∧ SideOK d p q table ξ' η' L' a := by
  classical
  intro n d p q table η' L' ξ'
  let t := 3*d-2
  let M : ℝ := D.card
  let w := p*q
  let Lmax : ℝ := (S.card : ℝ) / k
  let x := fun h => ((rows D h).card : ℝ)
  let y := fun g => ((cols D g).card : ℝ)
  let U := fun h => univ \ (rows D h).biUnion (nb G)
  let E := fun h => (∑ j ∈ nb H h, x j) - (k : ℝ)
  let J := fun h => E h + x h - (k : ℝ) + (u : ℝ)
  let Est := fun g => (∑ i ∈ nb G g, y i) - (l : ℝ)
  let Sst := fun g => 2 * Est g + y g - (l : ℝ) + (v : ℝ)
  have kpos : (0 : ℝ) < k := by exact_mod_cast dom_pos hk
  have lpos : (0 : ℝ) < l := by exact_mod_cast dom_pos hl
  have npos : 0 < n := mul_pos kpos lpos
  obtain ⟨γ, hγ⟩ := minimum_sizes G
  obtain ⟨I', hcard, hcover⟩ := hI.1
  let Δ : ℝ := (Q.card : ℝ) + I'.card - l
  let η := Δ / l
  have hIcov : covers H I' (part H Q 2) := hcover
  have hΔ : 0 ≤ Δ := by
    have hc := completion_card (P := Q) hl hIcov
    exact sub_nonneg.mpr (by exact_mod_cast hc)
  obtain ⟨π, hπ, hπsub, hπdis⟩ := min_partition H I' (part H Q 2) hIcov
  have hI' : IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covers H S (part H Q 2)} I'.card :=
    hcard.symm ▸ hI
  let B := part H Q 1
  let Z := part H Q 2
  let X := fun i => (π i).biUnion (rows D)
  let F := fun i => univ \ (X i).biUnion (nb G)
  let a := fun g => ((cols D g ∩ Q).card : ℝ)
  let b := fun g => ((cols D g ∩ B).card : ℝ)
  let z := fun g => ((cols D g ∩ Z).card : ℝ)
  let K := fun g => y g - a g - ((I'.filter (fun i => g ∈ F i)).card : ℝ)
  let C := fun g => z g - ((I'.filter (fun i => g ∈ X i)).card : ℝ)
  let δ := fun R : Finset V => (R.card : ℝ) + u - 2 * γ R
  let ξ := fun h => (∑ j ∈ nb H h, x j) - (((nb H h).biUnion (rows D)).card : ℝ)
  let μ := fun h => (∑ j ∈ (nb H h).erase h, x j) - ((U h).card : ℝ)
  have hξ (h : W) : 0 ≤ ξ h := by
    apply sub_nonneg.mpr
    rw [← Nat.cast_sum]
    exact_mod_cast (card_biUnion_le (s := nb H h) (t := rows D))
  have hC (g : V) : 0 ≤ C g := by
    have hb := remainder_count (D := D) hπdis g
    rw [hπ] at hb
    change 0 ≤ ((cols D g ∩ part H Q 2).card : ℝ) - ((I'.filter (fun i => g ∈ (π i).biUnion (rows D))).card : ℝ)
    exact sub_nonneg.mpr (by exact_mod_cast hb)
  have leMax (R : Finset V) (hR : ∀ g, (R ∩ nb G g).card ≤ 2) :
      (R.card : ℝ) ≤ Lmax * k := by
    rw [div_mul_cancel₀ _ kpos.ne']
    exact_mod_cast hSmax R hR
  have leMax' (R : Finset W) (hR : ∀ h, (R ∩ nb H h).card ≤ 2) :
      (R.card : ℝ) ≤ L' * l := by
    rw [div_mul_cancel₀ _ lpos.ne']
    exact_mod_cast hS'max R hR
  obtain ⟨R, hR, _⟩ := CleanRowPackingSelection V W G H D hD k l u v hk hl hu hv Q I' π
    hI' hπ hπsub hπdis hQ
  have hclean (h : W) (hh : h ∈ Q) :
      R h ⊆ U h ∧ packing G (R h) ∧
        (∀ g ∈ R h, (∀ g' : V, G.Adj g g' → Disjoint (cols D g') (nb H h)) ∧
          covers H (cols D g) (nb H h)) := ⟨(hR h hh).1, (hR h hh).2.1, (hR h hh).2.2.2.2⟩
  have hex := ExclusiveCellsAndCenterCapacity V W G H D hD k l u v hk hl hu hv
    Q I' π hI' hπ hπsub hπdis hQ hqQ P hP hpP R hclean
  have htr := TruncatedIncidenceChargeInequalities V W G H D hD k l u v hk hl hu hv
    Q I' π hI' hπ hπsub hπdis hQ hqQ P hP hpP R hclean
  have hpoint := PointwiseLimitedBoundAndTrimming V W G H D hD k l u v hk hl hu hv
    Q I' π hI' hπ hπsub hπdis γ hγ hQ hqQ hp hq
  have hrect := TwoResidualRectangleCharges V W G H D hD k l u v hk hl hu hv
    Q I' π hI' hπ hπsub hπdis hQ hqQ P hP hpP s hs
  have hledger := ArbitraryCenterPartitionLedger V W G H D hD k l u v hk hl hu hv
    Q I' π hI' hπ hπsub hπdis γ hγ
  have hcross := EmptyCrossingWitnessCount V W G H D hD k l u v hk hl hu hv P Q hP hpP hQ hqQ
  have hlocal (c : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 4) (g : V) :
      sigma d c p q L' * l ≤ Est g + (c : ℝ) * y g :=
    LimitedSetLocalCoverCharges V W G H D hD k l u v hk hl hu hv
      L' leMax' g c hc hc' (Or.inr hp)
  have hSst (g : V) : 0 ≤ Sst g := by
    have he : 0 ≤ Est g := row_estimate hD hl g
    have h := hlocal 1 (by decide) (by decide) g
    have hqv : q * l = v := div_mul_cancel₀ _ lpos.ne'
    norm_num only [sigma, ↓reduceIte, Nat.cast_one, one_mul] at h
    change 0 ≤ 2 * Est g + y g - l + v
    linarith only [he, h, hqv]
  let f := fun g => ((Q.filter (fun h => g ∈ R h)).card : ℝ)
  let f₀ := fun g => min (f g) Δ
  let z₀ := ∑ h ∈ Q, ((u : ℝ) - ((R h).card : ℝ))
  let j₀ := ∑ g : V, f₀ g * Sst g
  let er := ∑ h ∈ Q, E h
  let jr := ∑ h ∈ Q, J h
  let xr := ∑ h ∈ Q, ξ h
  let hr := ∑ i ∈ I', δ (F i)
  let mr := ∑ h ∈ Q, μ h
  let N := fun r : ℝ => r / n
  have nle {a b : ℝ} (h : a ≤ b) : N a ≤ N b := div_le_div_of_nonneg_right h npos.le
  have nadd (a b : ℝ) : N (a+b) = N a+N b := add_div _ _ _
  have nsub (a b : ℝ) : N (a-b) = N a-N b := sub_div _ _ _
  have nsmul (a b : ℝ) : N (a*b) = a*N b := mul_div_assoc _ _ _
  let group := fun (F : V → ℝ) (i : Fin 3) => ∑ g ∈ part G P i, F g
  have group_total (F : V → ℝ) : (∑ i, group F i) = ∑ g, F g := part_total G P F
  have N_sum (F : V → ℝ) : (∑ i, N (group F i)) = N (∑ g, F g) := by
    simp only [N, div_eq_mul_inv, ← sum_mul, group_total]
  have N_prod (A B : ℝ) : N (A*B) = (A/k)*(B/l) :=
    normalize_product kpos lpos A B
  have N_cap : N ((u : ℝ)*v) = w := N_prod _ _
  have N_v_k : N ((k : ℝ)*v) = q := by rw [N_prod, div_self kpos.ne', one_mul]
  have N_u_l : N ((u : ℝ)*l) = p := by rw [N_prod, div_self lpos.ne', mul_one]
  have N_kl : N ((k : ℝ)*l) = 1 := div_self npos.ne'
  have N_ledger : N (3*M - (Q.card : ℝ)*k - l*(2*(k : ℝ)-u)) = t+p-q := by
    change N (3*M - (Q.card : ℝ)*k - l*(2*(k : ℝ)-u)) = 3*d-2+p-q
    rw [hqQ, show (v : ℝ)*k = k*v by ring,
      show (l : ℝ)*(2*k-u) = 2*(k*l)-u*l by ring]
    simp only [nsub, nsmul 3, nsmul 2]
    rw [N_v_k, N_kl, N_u_l]
    ring
  have rect_group (j : Fin 3) : (∑ i, table i j) = N (∑ h ∈ part H Q j, x h) := by
    change (∑ i, N (rect D (part G P i) (part H Q j))) = _
    simp only [rect_rows, N, div_eq_mul_inv, ← sum_mul, part_total]
    rw [← rect_rows D univ, rect_cols]
  have hf (g : V) : 0 ≤ f g := Nat.cast_nonneg _
  have hf₀ (g : V) : 0 ≤ f₀ g := le_min (hf g) hΔ
  have haf (g : V) : 0 ≤ f g - f₀ g := sub_nonneg.mpr (min_le_left _ _)
  have hfk (g : V) : f g - f₀ g ≤ K g := by
    have h := (hex.1 g).1.trans (min_le_right _ _)
    change max 0 (f g - Δ) ≤ K g at h
    rcases le_total (f g) Δ with hle | hle
    · simpa only [f₀, min_eq_left hle, sub_self] using (le_max_left 0 (f g - Δ)).trans h
    · rw [show f₀ g = Δ from min_eq_right hle]
      exact (le_max_right _ _).trans h
  have hfb (g : V) : f g ≤ b g := (hex.1 g).2
  have hznon : 0 ≤ z₀ := sum_nonneg fun h hh => sub_nonneg.mpr
    (by exact_mod_cast hu.2 ⟨R h, rfl, (hclean h hh).2.1⟩)
  have hJnon : 0 ≤ j₀ := sum_nonneg fun g _ => mul_nonneg (hf₀ g) (hSst g)
  have hcounts : (∑ g, f g) = (u : ℝ)*v-z₀ := by
    rw [incidences Q R]
    simp only [z₀, sum_sub_distrib, sum_const, nsmul_eq_mul, hqQ]
    ring
  have hdenom (c : ℕ) (hc : 2 ≤ c) (hc' : c ≤ 4) :
      Lmax * denominator c q (sigma d c p q L') ≤ t+q := by
    apply (mul_le_mul_iff_of_pos_right kpos).mp
    have h := hpoint.2.1 L' c leMax' hc hc' S hS
    change denominator c q (sigma d c p q L') * (S.card : ℝ) ≤ (t+q) * k at h
    rw [mul_right_comm, show Lmax * (k : ℝ) = S.card from div_mul_cancel₀ _ kpos.ne']
    simpa only [mul_comm] using h
  have htrimming : N (M - (∑ h ∈ Q, x h) - (∑ g, K g) - 3*hr) ≤ (1-q+η)*Lmax := by
    have hh := hpoint.2.2 Lmax leMax
    change M - (∑ h ∈ Q, x h) - (∑ g, K g) - 3*hr ≤ (I'.card : ℝ)*Lmax*k at hh
    apply (div_le_div_of_nonneg_right hh npos.le).trans
    change N ((I'.card : ℝ)*Lmax*k) ≤ _
    rw [show (I'.card : ℝ)*Lmax*k = Lmax*(k*I'.card) by ring, show
      N (Lmax*((k : ℝ)*I'.card)) = Lmax*N (k*I'.card) from mul_div_assoc _ _ _,
      N_prod, div_self kpos.ne', one_mul]
    have he : (I'.card : ℝ)/l = 1-q+η := by
      dsimp only [q, η, Δ]
      rw [hqQ]
      field_simp
      ring
    rw [he, mul_comm]
  let data : Side := ⟨N er, N jr, N hr, η, N z₀, N xr, N mr, j₀ / ((l : ℝ)*n), Lmax,
    fun i => N (group K i), fun i => N (group C i), fun i => N (group f i),
    fun i => N (group (fun g => f g - f₀ g) i)⟩
  have hNonneg : SideNonneg data := by
    refine ⟨?_, ?_, ?_, div_nonneg hΔ lpos.le, div_nonneg hznon npos.le, ?_, ?_,
      div_nonneg hJnon (mul_nonneg lpos.le npos.le), div_nonneg (Nat.cast_nonneg _) kpos.le,
      fun i => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact div_nonneg (sum_nonneg fun h _ => (hledger.1 h).1) npos.le
    · exact div_nonneg (sum_nonneg fun h _ => (hledger.1 h).2) npos.le
    · exact div_nonneg (sum_nonneg fun i _ => residual_nonneg hu hγ (F i)) npos.le
    · exact div_nonneg (sum_nonneg fun h _ => hξ h) npos.le
    · exact div_nonneg (sum_nonneg fun h hh => (hξ h).trans (hcross.1 h hh).1) npos.le
    · exact div_nonneg (sum_nonneg fun g _ => (haf g).trans (hfk g)) npos.le
    · exact div_nonneg (sum_nonneg fun g _ => hC g) npos.le
    · exact div_nonneg (sum_nonneg fun g _ => hf g) npos.le
    · exact div_nonneg (sum_nonneg fun g _ => haf g) npos.le
  refine ⟨data, ?_, rfl, rfl, hNonneg, ?_⟩
  · simp only [data, η, Δ, hqQ, hcard]
  have hQmass : N (∑ h ∈ Q, x h) = q-w-N er+N jr := by
    have he : (∑ h ∈ Q, x h) = (Q.card : ℝ)*(k-u)-er+jr := (hledger.2.2 hQ).2.1
    rw [he, hqQ, show (v : ℝ)*(k-u) = k*v-u*v by ring]
    change (((k : ℝ)*v-u*v-er+jr)/n) = _
    rw [add_div, sub_div, sub_div]
    change N (k*v)-N (u*v)-N er+N jr = _
    rw [N_v_k, N_cap]
  have hBmass : N (∑ h ∈ B, x h) = w+2*N er-N jr := by
    have he : (∑ h ∈ B, x h) = (Q.card : ℝ)*u+2*er-jr := (hledger.2.2 hQ).2.2.1
    rw [he, hqQ, mul_comm (v : ℝ) u]
    rw [nsub, nadd, nsmul 2]
    rw [N_cap]
  have hZmass : N (∑ h ∈ Z, x h) = d-q-N er := by
    have he : (∑ h ∈ Z, x h) = M-(Q.card : ℝ)*k-er := (hledger.2.2 hQ).2.2.2
    rw [he, hqQ, mul_comm (v : ℝ) k]
    change (M-k*v-er)/n = _
    rw [sub_div, sub_div]
    change d - N (k*v) - N er = _
    rw [N_v_k]
  have hgcol (i : Fin 3) : rect D (part G P i) Q = group a i := rect_rows D _ _
  have hgb (i : Fin 3) : rect D (part G P i) B = group b i := rect_rows D _ _
  have hgz (i : Fin 3) : rect D (part G P i) Z = group z i := rect_rows D _ _
  have m0 (i : Fin 3) : table i 0 = N (group a i) := by
    change N (rect D _ _) = _
    rw [part_zero, hgcol]
  have m1 (i : Fin 3) : table i 1 = N (group b i) := congrArg N (hgb i)
  have m2 (i : Fin 3) : table i 2 = N (group z i) := congrArg N (hgz i)
  have hsum₀ : N (∑ g, f₀ g) = w - N z₀ - ∑ i, data.I i := by
    change N (∑ g, f₀ g) = w - N z₀ - ∑ i, N (group (fun g => f g - f₀ g) i)
    rw [N_sum, sum_sub_distrib, nsub, hcounts, nsub, N_cap]
    ring
  have hrest₀ : N (∑ g ∈ univ \ P, f₀ g) = data.T 1+data.T 2-data.I 1-data.I 2 := by
    change N (∑ g ∈ univ \ P, f₀ g) =
      N (group f 1)+N (group f 2)-
      N (group (fun g => f g - f₀ g) 1)-N (group (fun g => f g - f₀ g) 2)
    simp only [group, sum_sub_distrib, nsub]
    have he (f : V → ℝ) :=
      congrArg N (part_rest G P f)
    simp only [nadd] at he
    linarith only [he f, he f₀]
  have hJbound : data.J ≤ N z₀ + q*(t+q-p) := by
    have hh : j₀ ≤ (∑ g, f g * Sst g) :=
      sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hSst g)
    have ht := hh.trans htr.1
    change j₀ ≤ (l : ℝ)*z₀ + (v : ℝ)*n*(t+q-p) at ht
    apply (div_le_iff₀ (mul_pos lpos npos)).mpr
    change j₀ ≤ (N z₀ + q*(t+q-p))*((l : ℝ)*n)
    rw [add_mul, show N z₀ * ((l : ℝ)*n) = l*z₀ by
      rw [mul_comm (l : ℝ) n, ← mul_assoc, div_mul_cancel₀ _ npos.ne', mul_comm _ (l : ℝ)],
      show q*(t+q-p)*((l : ℝ)*n) = v*n*(t+q-p) by
        rw [show q*(t+q-p)*((l : ℝ)*n) = (q*l)*n*(t+q-p) by ring,
          div_mul_cancel₀ _ lpos.ne']]
    exact ht
  have cap_charge (r wt : ℝ) (hwt : 0 ≤ wt)
      (hpt : ∀ g, r*(l : ℝ) ≤ Sst g + wt*y g) :
      r*N (∑ g, f₀ g) ≤ data.J+wt*d*η ∧
      r*N (∑ g ∈ univ \ P, f₀ g) ≤ data.J+wt*(d+t+q-p*(2-q))*η := by
    let s := max 0 r
    have hs : 0 ≤ s := le_max_left _ _
    have hsp (g : V) : s*(l : ℝ) ≤ Sst g + wt*y g := by
      rcases le_total 0 r with hh | hh
      · simpa only [s, max_eq_right hh] using hpt g
      · rw [show s = 0 from max_eq_left hh, zero_mul]
        exact add_nonneg (hSst g) (mul_nonneg hwt (Nat.cast_nonneg _))
    obtain ⟨h₁, h₂⟩ := htr.2 wt s hwt hs hsp
    change s*(l : ℝ)*(∑ g, f₀ g) ≤ j₀+wt*M*Δ at h₁
    change s*(l : ℝ)*(∑ g ∈ univ \ P, f₀ g) ≤ j₀+wt*n*(d+t+q-p*(2-q))*Δ at h₂
    have eq₁ (A : ℝ) : N A * ((l : ℝ)*n) = l*A := by
      rw [mul_comm (l : ℝ) n, ← mul_assoc, div_mul_cancel₀ _ npos.ne', mul_comm _ (l : ℝ)]
    have eq₂ : η * (l : ℝ) = Δ := div_mul_cancel₀ _ lpos.ne'
    have eq₃ : d*n = M := div_mul_cancel₀ _ npos.ne'
    have eq₄ : data.J*((l : ℝ)*n) = j₀ := div_mul_cancel₀ _ (mul_pos lpos npos).ne'
    have main (A B : ℝ) (hA : 0 ≤ A) (h : s*(l : ℝ)*A ≤ j₀+wt*n*B*Δ) :
        r*N A ≤ data.J+wt*B*η := by
      refine (mul_le_mul_of_nonneg_right (le_max_right 0 r) (div_nonneg hA npos.le)).trans ?_
      apply (mul_le_mul_iff_of_pos_right (mul_pos lpos npos)).mp
      rw [mul_assoc, eq₁, add_mul, eq₄]
      calc
        s*(l*A) ≤ j₀+wt*n*B*Δ := by rwa [← mul_assoc]
        _ = j₀+wt*B*η*(l*n) := by rw [← eq₂]; ring
    refine ⟨main _ _ (sum_nonneg fun g _ => hf₀ g) ?_,
      main _ _ (sum_nonneg fun g _ => hf₀ g) h₂⟩
    convert h₁ using 1
    rw [← eq₃]
    ring
  unfold SideOK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJbound, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [rect_group, part_zero, data] using hQmass
  · simpa only [rect_group, data] using hBmass
  · simpa only [rect_group, data] using hZmass
  · have hh := (hledger.2.2 hQ).1
    change er+jr+((2*(k : ℝ)-u)*((Q.card : ℝ)+I'.card-l) +
      (∑ g, (K g+2*C g))+hr) ≤ 3*M-(Q.card : ℝ)*k-l*(2*(k : ℝ)-u) at hh
    change N er + N jr + (∑ i, N (group K i)) + 2*(∑ i, N (group C i)) +
      N hr + (2-p)*η ≤ t+p-q
    have he : N ((2*(k : ℝ)-u)*Δ) = (2-p)*η := by
      rw [N_prod, sub_div, mul_div_assoc, div_self kpos.ne', mul_one]
    have hh' := nle hh
    rw [N_ledger] at hh'
    change N (er+jr+((2*(k : ℝ)-u)*Δ+(∑ g, (K g+2*C g))+hr)) ≤ _ at hh'
    simp only [nadd, he, sum_add_distrib, ← mul_sum, nsmul] at hh'
    rw [N_sum, N_sum]
    linarith only [hh']
  · have hh : z₀+xr ≤ jr := by
      simp only [z₀, xr, jr, ← sum_add_distrib]
      exact sum_le_sum fun h hh => (hR h hh).2.2.2.1
    exact (nadd _ _ ▸ nle hh)
  · change (∑ i, N (group f i)) = _
    rw [N_sum, hcounts, nsub, N_cap]
  · intro i
    change N (group (fun g => f g - f₀ g) i) ≤ N (group f i) ∧
      N (group (fun g => f g - f₀ g) i) ≤ N (group K i) ∧ N (group f i) ≤ table i 1
    rw [m1]
    exact ⟨nle (sum_le_sum fun g _ => sub_le_self _ (hf₀ g)),
      nle (sum_le_sum fun g _ => hfk g), nle (sum_le_sum fun g _ => hfb g)⟩
  · have he := nle hex.2.1
    change N (group a 0 + group f 0 + group f 1) ≤ N (u*v) at he
    rw [m0, show p*q = N (u*v) from N_cap.symm]
    simpa only [data, nadd] using he
  · have he := nle hex.2.2.1
    change N (group a 0 + group b 0 - xr + group f 1) ≤ N (u*v) at he
    rw [m0, m1, show p*q = N (u*v) from N_cap.symm]
    simpa only [data, nadd, nsub] using he
  · have hh := hex.2.2.2
    change group b 0+2*group z 0-(∑ g ∈ P, (K g+C g)) ≤ (u : ℝ)*I'.card at hh
    rw [← part_zero G P] at hh
    have he : N ((u : ℝ)*I'.card) = p-w+p*η := by
      rw [N_prod]
      have hh : (I'.card : ℝ)/l = 1-q+η := by
        dsimp only [q, η, Δ]
        rw [hqQ]
        field_simp
        ring
      rw [hh]
      change p*(1-q+η) = p-p*q+p*η
      ring
    have hh' := nle hh
    rw [he] at hh'
    simp only [sum_add_distrib, nadd, nsub, nsmul] at hh'
    rw [m1, m2]
    simp only [data, group, w] at hh' ⊢
    linarith only [hh']
  · exact nle (sum_le_sum fun h hh => (hcross.1 h hh).2.trans (min_le_left _ _))
  · exact nle (sum_le_sum fun h hh => (hcross.1 h hh).2.trans (min_le_right _ _))
  · have he := nle hcross.2
    change N (rect D P Q + rect D P B + rect D (part G P 1) Q - (u : ℝ)*v) ≤
      N (mr + ∑ g ∈ P, ((∑ i ∈ nb G g, y i)-(((nb G g).biUnion (cols D)).card : ℝ))) at he
    have his : ξ' = N (∑ g ∈ P,
        ((∑ i ∈ nb G g, y i)-(((nb G g).biUnion (cols D)).card : ℝ))) := by
      have hswap : rows (D.map (Equiv.prodComm V W).toEmbedding) = cols D :=
        funext (rows_swap D)
      simp only [ξ', defect, hswap, N, y]
    rw [his, show p*q = N (u*v) from N_cap.symm]
    simp only [nadd, nsub] at he
    simpa only [table, part_zero, N, data] using he
  · have h := hpoint.1 S hS
    exact (div_le_iff₀ kpos).mpr h
  · have he : d-q+p*q+N er-N jr = d-N (∑ h ∈ Q, x h) := by
      rw [hQmass]
      change d-q+p*q+N er-N jr = d-(q-p*q-N er+N jr)
      ring
    change d-q+p*q+N er-N jr-(∑ i, N (group K i))-3*N hr ≤ _
    rw [he]
    rw [N_sum]
    simpa only [nsub, nsmul 3] using htrimming
  · have hh := hrect 1 (1-p) (Or.inl ⟨rfl,rfl⟩)
    change (1-q)*(1-p)+(1-p)*( ((Q.card : ℝ)+I'.card-l)/l) +
      1*(1-q)*η' ≤ 1*N (∑ g ∈ univ \ P, (z g-C g)) +
      N (∑ g ∈ part G P 2, (b g+z g-K g)) at hh
    rw [← part_rest G P] at hh
    simp only [sum_sub_distrib, sum_add_distrib, nadd, nsub, one_mul] at hh
    rw [m1, m2, m2]
    simp only [data, group, η, Δ] at hh ⊢
    linarith only [hh]
  · have hh := hrect 2 (2-3*p) (Or.inr ⟨rfl,rfl⟩)
    change (1-q)*(2-3*p)+(2-3*p)*(((Q.card : ℝ)+I'.card-l)/l) +
      2*(1-q)*η' ≤ 2*N (∑ g ∈ univ \ P, (z g-C g)) +
      N (∑ g ∈ part G P 2, (b g+z g-K g)) at hh
    rw [← part_rest G P] at hh
    simp only [sum_sub_distrib, sum_add_distrib, nadd, nsub] at hh
    rw [m1, m2, m2]
    simp only [data, group, η, Δ] at hh ⊢
    linarith only [hh]
  · intro c hc hc'
    have hwt : 0 ≤ 2*(c : ℝ)-1 := by
      have hc₀ : (1 : ℝ) ≤ c := by exact_mod_cast hc
      linarith only [hc₀]
    have ht (g : V) : (2*sigma d c p q L'-1+q)*(l : ℝ) ≤
        Sst g + (2*(c : ℝ)-1)*y g := by
      have h := hlocal c hc hc' g
      have hqv : q*l = v := div_mul_cancel₀ _ lpos.ne'
      change _ ≤ 2*Est g + y g - l + v + _
      linarith only [h, hqv]
    obtain ⟨ht₁, ht₂⟩ := cap_charge _ _ hwt ht
    exact ⟨fun hc₂ => hdenom c hc₂ hc', hsum₀ ▸ ht₁, hrest₀ ▸ ht₂⟩

private theorem ordered_exclusion [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    {k l u v : ℕ} (hD : placement G H D) (hk : domMin G k) (hl : domMin H l)
    (hu : packMax G u) (hv : packMax H v)
    (heq : 2000 * D.card = 1401 * k * l)
    (horder : (v : ℝ) / l ≤ (u : ℝ) / k) : False := by
  classical
  let n := (k : ℝ)*l
  let d : ℝ := 1401/2000
  let p := (u : ℝ)/k
  let q := (v : ℝ)/l
  have hkpos : (0 : ℝ) < k := by exact_mod_cast dom_pos hk
  have hlpos : (0 : ℝ) < l := by exact_mod_cast dom_pos hl
  have hn : 0 < n := mul_pos hkpos hlpos
  have hd : (D.card : ℝ)/n = d := by
    have hh : (2000 : ℝ)*D.card = 1401*k*l := by exact_mod_cast heq
    apply (div_eq_iff hn.ne').mpr
    change (D.card : ℝ) = (1401/2000)*((k : ℝ)*l)
    linarith only [hh]
  have hres := ReservationAndExactDensitySlice V W G H D hD k l u v hk hl hu hv
  have hpacking : p+q-p*q ≤ d := hd ▸ hres.1
  have hcut : max p q < 251/500 := (hres.2.2 (hd.symm ▸ (le_refl d))).1
  have hp : p < 1 := lt_trans (lt_of_le_of_lt (le_max_left p q) hcut) (by norm_num)
  have hq : q < 1 := lt_trans (lt_of_le_of_lt (le_max_right p q) hcut) (by norm_num)
  obtain ⟨P, hPcard, hP⟩ := hu.1
  obtain ⟨Q, hQcard, hQ⟩ := hv.1
  obtain ⟨IP, _, hIP⟩ := min_cover G (part G P 2)
  obtain ⟨IQ, _, hIQ⟩ := min_cover H (part H Q 2)
  obtain ⟨S, hS, hSmax⟩ := limited_max G
  obtain ⟨R, hR, hRmax⟩ := limited_max H
  -- Swapping the factors transposes the table and exchanges the two sets of charges.
  let D' := D.map (Equiv.prodComm V W).toEmbedding
  let M := fun i j => rect D (part G P i) (part H Q j) / n
  let η₀ := ((v : ℝ) + IQ.card - l)/l
  let η₁ := ((u : ℝ) + IP.card - k)/k
  let L₀ := (S.card : ℝ)/k
  let L₁ := (R.card : ℝ)/l
  let ξ₀ := defect H D Q n
  let ξ₁ := defect G D' P n
  obtain ⟨a, haη, haL, haξ, ha₀, ha⟩ := orientation hD hk hl hu hv P hP hPcard
    Q hQ hQcard IQ hIQ IP.card hIP S hS hSmax R hRmax hp hq
  change a.η = η₀ at haη
  change a.L = L₀ at haL
  change a.ξ = ξ₀ at haξ
  change SideOK ((D.card : ℝ)/n) p q M ξ₁ η₁ L₁ a at ha
  rw [hd] at ha
  obtain ⟨b, hbη, hbL, hbξ, hb₀, hb⟩ := orientation (swap_placement hD) hl hk hv hu Q hQ hQcard
    P hP hPcard IP hIP IQ.card hIQ R hR hRmax S hSmax hq hp
  change b.η = η₁ at hbη
  change b.L = L₁ at hbL
  have hn' : (l : ℝ)*k = n := mul_comm _ _
  have hDD : D'.map (Equiv.prodComm W V).toEmbedding = D := by
    simp [D', map_map]
  change b.ξ = defect G D' P ((l : ℝ)*k) at hbξ
  rw [hn'] at hbξ
  change b.ξ = ξ₁ at hbξ
  change SideOK ((D'.card : ℝ)/((l : ℝ)*k)) q p
    (fun i j => rect D' (part H Q i) (part G P j) / ((l : ℝ)*k))
    (defect H (D'.map (Equiv.prodComm W V).toEmbedding) Q ((l : ℝ)*k)) η₀ L₀ b at hb
  simp only [hn', hDD, D', card_map, hd, rect_swap] at hb
  change SideOK d q p (fun i j => M j i) ξ₀ η₀ L₀ b at hb
  rw [← hbη, ← hbL, ← hbξ] at ha
  rw [← haη, ← haL, ← haξ] at hb
  have hband : p-q ≤ 3*d-2 := by
    have h := hb.2.2.2.1
    have he : 0 ≤ (2-q)*b.η := mul_nonneg (by linarith only [hq]) hb₀.2.2.2.1
    have hsK : 0 ≤ ∑ i, b.K i := sum_nonneg fun i _ => (hb₀.2.2.2.2.2.2.2.2.2 i).1
    have hsC : 0 ≤ ∑ i, b.C i := sum_nonneg fun i _ => (hb₀.2.2.2.2.2.2.2.2.2 i).2.1
    linarith only [h, he, hsK, hsC, hb₀.1, hb₀.2.1, hb₀.2.2.1]
  let side := fun choice : Bool => if choice then b else a
  refine TwoOrientationRealSystemExclusion p q M
    (fun b => (side b).e) (fun b => (side b).j) (fun b => (side b).h) (fun b => (side b).η)
    (fun b => (side b).z) (fun b => (side b).ξ) (fun b => (side b).μ) (fun b => (side b).J)
    (fun b => (side b).L) (fun b => (side b).K) (fun b => (side b).C) (fun b => (side b).T)
    (fun b => (side b).I) (div_nonneg (Nat.cast_nonneg _) hlpos.le) horder
    (le_of_lt ((le_max_left p q).trans_lt hcut)) hband hpacking ?_ ?_ ?_
  · intro i j
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  · intro c
    cases c
    · exact ha₀
    · exact hb₀
  · intro c
    cases c
    · exact ha
    · unfold SideOK at hb
      rw [mul_comm q p] at hb
      exact hb

end Conjectures.Vizing.StrictProductDominationReduction

open Conjectures.Vizing.StrictProductDominationReduction in
theorem Conjectures.Vizing.StrictProductDominationBound : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
∀ k l : ℕ,
    IsLeast {s : ℕ | ∃ A : Finset V, A.card = s ∧ ∀ v, ∃ u ∈ A, u = v ∨ G.Adj u v} k →
    IsLeast {s : ℕ | ∃ A : Finset W, A.card = s ∧ ∀ v, ∃ u ∈ A, u = v ∨ H.Adj u v} l →
    1401*k*l < 2000*D.card) := by
  classical
  intro V W _ _ _ _ G H D hD k l hk hl
  have hk' : domMin G k := by simpa only [domMin, covers, mem_univ, true_implies, near]
  have hl' : domMin H l := by simpa only [domMin, covers, mem_univ, true_implies, near]
  obtain ⟨u, hu⟩ := packing_exists G
  obtain ⟨v, hv⟩ := packing_exists H
  by_contra h
  have hsmall : (2000 : ℝ)*D.card ≤ 1401*k*l := by exact_mod_cast Nat.le_of_not_gt h
  have hkn : (0 : ℝ) < k := by exact_mod_cast dom_pos hk'
  have hln : (0 : ℝ) < l := by exact_mod_cast dom_pos hl'
  have hratio : (D.card : ℝ) / ((k : ℝ)*l) ≤ 1401/2000 := by
    apply (div_le_iff₀ (mul_pos hkn hln)).mpr
    linarith only [hsmall]
  obtain ⟨G', hkG, huG, E, hE, he⟩ :=
    ((Conjectures.Vizing.ReservationAndExactDensitySlice V W G H D hD k l u v hk' hl' hu hv).2.2 hratio).2
  have hkG' : domMin G' (2000*k) := by simpa only [domMin, covers, mem_univ, true_implies, near]
  have huG' : packMax G' (2000*u) := by simpa only [packMax, packing_iff, near]
  have heq : 2000*E.card = 1401*(2000*k)*l := by rw [hE]; ac_rfl
  by_cases ho : (v : ℝ)/l ≤ ((2000*u : ℕ) : ℝ)/(2000*k : ℕ)
  · exact ordered_exclusion he hkG' hl' huG' hv heq ho
  · apply ordered_exclusion (swap_placement he) hl' hkG' hv huG' _ (le_of_not_ge ho)
    rw [card_map, heq]
    ac_rfl
