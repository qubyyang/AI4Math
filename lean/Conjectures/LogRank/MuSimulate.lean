import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic

namespace Conjectures.LogRank.MuSimulation

open Function
open scoped Matrix

inductive Tree (I J : Type) where
  | leaf : ℝ → Tree I J
  | row : (I → Bool) → Tree I J → Tree I J → Tree I J
  | col : (J → Bool) → Tree I J → Tree I J → Tree I J

namespace Tree

variable {I J : Type}

def height : Tree I J → ℕ
  | leaf _ => 0
  | row _ l r | col _ l r => max l.height r.height + 1

def eval (i : I) (j : J) : Tree I J → ℝ
  | leaf x => x
  | row p l r => if p i then eval i j r else eval i j l
  | col p l r => if p j then eval i j r else eval i j l

def next (b : Bool) : Tree I J → Tree I J
  | leaf x => leaf x
  | row _ l r | col _ l r => if b then r else l

def owner : Tree I J → Bool
  | row .. => true
  | _ => false

def rowBit : Tree I J → I → Bool
  | row p .. => p
  | _ => fun _ => false

def colBit : Tree I J → J → Bool
  | col p .. => p
  | _ => fun _ => false

def bit (i : I) (j : J) (t : Tree I J) : Bool :=
  if t.owner then t.rowBit i else t.colBit j

def output : Tree I J → ℝ
  | leaf x => x
  | _ => 0

-- Each positive heap index records the root-to-node bits after its leading one.
def decode (t : Tree I J) : ℕ → ℕ → Tree I J
  | 0, _ => t
  | k + 1, v => (decode t k (v / 2)).next (v % 2 == 1)

theorem eval_next (i : I) (j : J) (t : Tree I J) :
    eval i j (t.next (bit i j t)) = eval i j t := by
  cases t <;> simp [eval, bit, next, owner, rowBit, colBit] <;> split <;> rfl

theorem height_next_le (b : Bool) (t : Tree I J) (k : ℕ)
    (h : t.height ≤ k + 1) : (t.next b).height ≤ k := by
  cases t <;> cases b <;> simp_all [height, next, max_le_iff]

theorem decode_iterate (t : Tree I J) (i : I) (j : J) :
    let state := fun v => t.decode (Nat.log 2 v) v
    let step := fun v => 2*v + (if bit i j (state v) then 1 else 0)
    ∀ k, let v := (step^[k]) 1
      2^k ≤ v ∧ v < 2^(k+1) ∧
      state v = ((fun u => u.next (bit i j u))^[k]) t := by
  dsimp only
  intro k
  induction k with
  | zero => simp [decode]
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    obtain ⟨hlo, hhi, he⟩ := ih
    generalize hv : ((fun v => 2*v +
      (if bit i j (t.decode (Nat.log 2 v) v) then 1 else 0))^[k]) 1 = v at *
    generalize hb : bit i j (t.decode (Nat.log 2 v) v) = b
    have hlog := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · have hlo' : 2^(k+1) ≤ 2*v := by rw [pow_succ]; omega
      have hhi' : 2*v < 2^(k+1+1) := by rw [pow_succ]; omega
      refine ⟨hlo', hhi', ?_⟩
      rw [Nat.log_eq_of_pow_le_of_lt_pow hlo' hhi']
      have hd : 2*v / 2 = v := by omega
      have hm : 2*v % 2 = 0 := by omega
      rw [decode, hd, hm]
      have hdec : t.decode k v = ((fun u => u.next (bit i j u))^[k]) t := by
        simpa only [hlog] using he
      rw [he] at hb
      rw [hdec, hb]
      rfl
    · have hlo' : 2^(k+1) ≤ 2*v+1 := by rw [pow_succ]; omega
      have hhi' : 2*v+1 < 2^(k+1+1) := by rw [pow_succ]; omega
      refine ⟨hlo', hhi', ?_⟩
      rw [Nat.log_eq_of_pow_le_of_lt_pow hlo' hhi']
      have hd : (2*v+1) / 2 = v := by omega
      have hm : (2*v+1) % 2 = 1 := by omega
      rw [decode, hd, hm]
      have hdec : t.decode k v = ((fun u => u.next (bit i j u))^[k]) t := by
        simpa only [hlog] using he
      rw [he] at hb
      rw [hdec, hb]
      rfl

theorem output_iterate (i : I) (j : J) (k : ℕ) (t : Tree I J)
    (h : t.height ≤ k) :
    (((fun u : Tree I J => u.next (bit i j u))^[k]) t).output = eval i j t := by
  induction k generalizing t with
  | zero => cases t <;> simp_all [height, output, eval]
  | succ k ih =>
    rw [iterate_succ_apply, ih _ (height_next_le _ _ _ h), eval_next]

theorem compile (t : Tree I J) (k : ℕ) (h : t.height ≤ k) :
    ∃ (own : ℕ → Bool) (row : ℕ → I → Bool) (col : ℕ → J → Bool) (out : ℕ → ℝ),
    ∀ i j, let step := fun v : ℕ => 2*v + (if (if own v then row v i else col v j) then 1 else 0)
    eval i j t = out ((step^[k]) 1) := by
  let state := fun v => t.decode (Nat.log 2 v) v
  refine ⟨fun v => (state v).owner, fun v => (state v).rowBit,
    fun v => (state v).colBit, fun v => (state v).output, ?_⟩
  intro i j
  change eval i j t = (state (((fun v => 2*v + (if bit i j (state v) then 1 else 0))^[k]) 1)).output
  have hh := (decode_iterate t i j k).2.2
  change state _ = _ at hh
  rw [hh, output_iterate i j k t h]

def pull {I' J' : Type} (f : I' → I) (g : J' → J) : Tree I J → Tree I' J'
  | leaf x => leaf x
  | row p l r => row (p ∘ f) (pull f g l) (pull f g r)
  | col p l r => col (p ∘ g) (pull f g l) (pull f g r)

theorem height_pull {I' J' : Type} (f : I' → I) (g : J' → J) (t : Tree I J) :
    (t.pull f g).height = t.height := by
  induction t <;> simp_all [height, pull]

theorem eval_pull {I' J' : Type} (f : I' → I) (g : J' → J) (t : Tree I J) (i : I') (j : J') :
    eval i j (t.pull f g) = eval (f i) (g j) t := by
  induction t <;> simp_all [eval, pull]

def sendRow : (k : ℕ) → (I → Fin k → Bool) → ((Fin k → Bool) → Tree I J) → Tree I J
  | 0, _, f => f Fin.elim0
  | k + 1, p, f => row (fun i => p i 0)
      (sendRow k (fun i a => p i a.succ) (fun b => f (Fin.cons false b)))
      (sendRow k (fun i a => p i a.succ) (fun b => f (Fin.cons true b)))

theorem height_sendRow (k : ℕ) (p : I → Fin k → Bool) (f : (Fin k → Bool) → Tree I J)
    (n : ℕ) (h : ∀ b, (f b).height ≤ n) : (sendRow k p f).height ≤ n + k := by
  induction k with
  | zero => simpa [sendRow] using h Fin.elim0
  | succ k ih =>
    simp only [sendRow, height, Nat.add_succ, Nat.succ_le_succ_iff, max_le_iff]
    exact ⟨ih _ _ (fun b => h _), ih _ _ (fun b => h _)⟩

theorem eval_sendRow (k : ℕ) (p : I → Fin k → Bool) (f : (Fin k → Bool) → Tree I J)
    (i : I) (j : J) : eval i j (sendRow k p f) = eval i j (f (p i)) := by
  induction k with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → Bool) = p i := funext fun a => a.elim0
    simp [sendRow, h]
  | succ k ih =>
    have h : Fin.cons (p i 0) (fun a => p i a.succ) = p i := Fin.cons_self_tail _
    simp only [sendRow, eval, ih]
    cases hp : p i 0 <;> simpa [hp] using congrArg (fun b => eval i j (f b)) h

end Tree

open Submodule Module

variable {I J : Type} [Fintype I] [Fintype J]

-- Values on a basis of columns determine the entire row.
omit [Fintype I] in
theorem row_code (M : Matrix I J ℝ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ p : I → Fin M.rank → Bool, ∀ i i', p i = p i' → M.row i = M.row i' := by
  classical
  obtain ⟨S, a, ha, hspan, hind⟩ := exists_linearIndependent' ℝ M.col
  let : Fintype S := Fintype.ofInjective a ha
  have hc : Fintype.card S = M.rank := by
    rw [M.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hind]
  let e : Fin M.rank ≃ S := (Fintype.equivFinOfCardEq hc).symm
  let p := fun (i : I) (b : Fin M.rank) => decide (M i (a (e b)) = 1)
  refine ⟨p, fun i i' hi => ?_⟩
  funext j
  have heq : ∀ j : S, M i (a j) = M i' (a j) := by
    intro j
    have hh := congrFun hi (e.symm j)
    simp only [p, Equiv.apply_symm_apply] at hh
    rcases hM i (a j) with h | h <;> rcases hM i' (a j) with h' | h' <;>
      simp_all
  have hj : M.col j ∈ span ℝ (Set.range (M.col ∘ a)) := by
    rw [hspan]
    exact subset_span ⟨j, rfl⟩
  exact Submodule.span_induction (p := fun f _ => f i = f i')
    (by rintro _ ⟨j, rfl⟩; exact heq j)
    rfl
    (fun x y _ _ hx hy => by simp [hx, hy])
    (fun r x _ hx => by simp [hx]) hj

theorem representatives {X : Type} [Nonempty X] {k : ℕ} (p : X → Fin k → Bool) :
    ∃ (S : Finset X) (f : X → X), S.card ≤ 2^k ∧ ∀ i, f i ∈ S ∧ p (f i) = p i := by
  classical
  let f := Function.invFun p
  refine ⟨Finset.univ.image f, f ∘ p, ?_, fun i => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  · exact Finset.card_image_le.trans (by simp)
  · exact Function.invFun_eq ⟨i, rfl⟩

def restrictMatrix (M : Matrix I J ℝ) (A : Finset I) (B : Finset J) :
    Matrix (↥A) (↥B) ℝ := M.submatrix Subtype.val Subtype.val

omit [Fintype I] [Fintype J] in
theorem restrict_rank_mono (M : Matrix I J ℝ) {A A' : Finset I} {B B' : Finset J}
    (hA : A' ⊆ A) (hB : B' ⊆ B) :
    (restrictMatrix M A' B').rank ≤ (restrictMatrix M A B).rank := by
  classical
  exact Matrix.rank_submatrix_le (restrictMatrix M A B)
    (fun i : A' => (⟨i.val, hA i.property⟩ : A)) (fun j : B' => (⟨j.val, hB j.property⟩ : B))

theorem small_rank (M : Matrix I J ℝ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ t : Tree I J, t.height ≤ M.rank + 1 ∧ ∀ i j, Tree.eval i j t = M i j := by
  classical
  obtain ⟨p, hp⟩ := row_code M hM
  let f : (Fin M.rank → Bool) → Tree I J := fun b =>
    if h : ∃ i, p i = b then
      .col (fun j => decide (M h.choose j = 1)) (.leaf 0) (.leaf 1)
    else .leaf 0
  refine ⟨Tree.sendRow _ p f, ?_, ?_⟩
  · rw [Nat.add_comm]
    apply Tree.height_sendRow
    intro b
    dsimp only [f]
    split <;> simp [Tree.height]
  · intro i j
    rw [Tree.eval_sendRow]
    have h : ∃ a, p a = p i := ⟨i, rfl⟩
    have he : M h.choose j = M i j := congrFun (hp _ _ h.choose_spec) j
    rcases hM i j with h0 | h1 <;> simp [f, Tree.eval, *]

-- Restrict both row spaces to B. The restricted A-row space has dimension at most one.
theorem strip_rank_sum (M : Matrix I J ℝ) (A : Finset I) (B : Finset J) (v : ℝ)
    (hmono : ∀ i ∈ A, ∀ j ∈ B, M i j = v) :
    (M.submatrix (fun i : A => i.val) id).rank +
      (M.submatrix id (fun j : B => j.val)).rank ≤ M.rank + 1 := by
  classical
  let U := span ℝ (Set.range fun i : A => M.row i)
  let V := span ℝ (Set.range M.row)
  have hUV : U ≤ V := span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  let f : (J → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun x j => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fU := f.comp U.subtype
  let fV := f.comp V.subtype
  have hker : finrank ℝ fU.ker ≤ finrank ℝ fV.ker := by
    let inc : fU.ker →ₗ[ℝ] fV.ker :=
      ((Submodule.inclusion hUV).comp fU.ker.subtype).codRestrict fV.ker fun x => x.property
    exact LinearMap.finrank_le_finrank_of_injective (f := inc)
      (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : fV.ker => z.val.val) h)))
  have hU : finrank ℝ fU.range ≤ 1 := by
    have hle : fU.range ≤ span ℝ {fun _ : B => v} := by
      rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span]
      refine span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have hi : f (M.row i) = fun _ : B => v := funext fun j => hmono i i.property j j.property
      rw [hi]
      exact subset_span (Set.mem_singleton _)
    exact (Submodule.finrank_mono hle).trans (by
      let w : B → ℝ := fun _ => v
      change finrank ℝ (ℝ ∙ w) ≤ 1
      by_cases hw : w = 0
      · rw [hw, span_zero_singleton, finrank_bot]
        omega
      · rw [finrank_span_singleton hw])
  have hV : fV.range = span ℝ (Set.range (M.submatrix id (fun j : B => j.val)).row) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨M.row i, ⟨i, rfl⟩, rfl⟩
  have hdimU := fU.finrank_range_add_finrank_ker
  have hdimV := fV.finrank_range_add_finrank_ker
  rw [hV, ← Matrix.rank_eq_finrank_span_row] at hdimV
  rw [Matrix.rank_eq_finrank_span_row (M.submatrix (fun i : A => i.val) id),
    M.rank_eq_finrank_span_row]
  change finrank ℝ U + _ ≤ finrank ℝ V + 1
  omega

theorem rectangle_strip {C d : ℕ}
    (H : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n →
      (∀ i j, M i j = 0 ∨ M i j = 1) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
        m*n ≤ A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) ∧
          ∃ v : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = v)
    (M : Matrix I J ℝ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hI : 0 < Fintype.card I) (hJ : 0 < Fintype.card J) :
    ∃ (A : Finset I) (B : Finset J),
      Fintype.card I * Fintype.card J ≤ A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) ∧
      ((M.submatrix (fun i : A => i.val) id).rank ≤ M.rank / 2 + 1 ∨
        (M.submatrix id (fun j : B => j.val)).rank ≤ M.rank / 2 + 1) := by
  classical
  let eI := (Fintype.equivFin I).symm
  let eJ := (Fintype.equivFin J).symm
  obtain ⟨A, B, hsize, v, hv⟩ := H _ _ (M.submatrix eI eJ) hI hJ (fun i j => hM _ _)
  rw [Matrix.rank_submatrix M eI eJ] at hsize
  let A' := A.map eI.toEmbedding
  let B' := B.map eJ.toEmbedding
  have hmono : ∀ i ∈ A', ∀ j ∈ B', M i j = v := by
    intro i hi j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
    exact hv a ha b hb
  refine ⟨A', B', ?_, ?_⟩
  · simpa [A', B'] using hsize
  · have h := strip_rank_sum M A' B' v hmono
    omega

section Boxes

omit [Fintype I] [Fintype J]

abbrev Box (I J : Type) := Finset I × Finset J

namespace Box

def area (X : Box I J) : ℕ := X.1.card * X.2.card

def sub (X Y : Box I J) : Prop := X.1 ⊆ Y.1 ∧ X.2 ⊆ Y.2

def mem (X : Box I J) (i : I) (j : J) : Prop := i ∈ X.1 ∧ j ∈ X.2

theorem sub_refl (X : Box I J) : X.sub X := ⟨fun _ h => h, fun _ h => h⟩

theorem sub_trans {X Y Z : Box I J} (h : X.sub Y) (h' : Y.sub Z) : X.sub Z :=
  ⟨fun _ hi => h'.1 (h.1 hi), fun _ hj => h'.2 (h.2 hj)⟩

theorem area_mono {X Y : Box I J} (h : X.sub Y) : X.area ≤ Y.area :=
  Nat.mul_le_mul (Finset.card_le_card h.1) (Finset.card_le_card h.2)

theorem area_pos {X : Box I J} {i j} (h : X.mem i j) : 0 < X.area :=
  Nat.mul_pos (Finset.card_pos.mpr ⟨i, h.1⟩) (Finset.card_pos.mpr ⟨j, h.2⟩)

end Box

-- A batch computes the answer on the cells removed from the input box.
def Batch (M : Matrix I J ℝ) (k : ℕ) (X Y : Box I J) : Prop :=
  Y.sub X ∧ ∃ t : Tree I J, t.height ≤ k ∧
    ∀ i j, X.mem i j → ¬ Y.mem i j → Tree.eval i j t = M i j

theorem batch_idle (M : Matrix I J ℝ) (k : ℕ) (X : Box I J) : Batch M k X X :=
  ⟨X.sub_refl, .leaf 0, Nat.zero_le _, fun _ _ h hn => (hn h).elim⟩

-- Two membership questions route the input to the appropriate half of a batch.
theorem batch_merge {M : Matrix I J ℝ} {k : ℕ} {X Y Z : Box I J}
    (h₁ : Batch M k X Y) (h₂ : Batch M k Y Z) : Batch M (k+2) X Z := by
  classical
  obtain ⟨hs₁, t₁, hd₁, he₁⟩ := h₁
  obtain ⟨hs₂, t₂, hd₂, he₂⟩ := h₂
  refine ⟨Box.sub_trans hs₂ hs₁, .row (fun i => decide (i ∈ Y.1)) t₁
    (.col (fun j => decide (j ∈ Y.2)) t₁ t₂), ?_, ?_⟩
  · simp only [Tree.height]
    omega
  · intro i j hX hZ
    by_cases hi : i ∈ Y.1
    · by_cases hj : j ∈ Y.2
      · simpa [Tree.eval, hi, hj] using he₂ i j ⟨hi, hj⟩ hZ
      · simpa [Tree.eval, hi, hj] using he₁ i j hX (fun h => hj h.2)
    · simpa [Tree.eval, hi] using he₁ i j hX (fun h => hi h.1)

-- Until the remaining area falls below the threshold, each peel pays at least the threshold.
theorem batch_count {M : Matrix I J ℝ} {Q k : ℕ} {R : Box I J}
    (peel : ∀ X : Box I J, X.sub R → ∃ Y, Batch M k X Y ∧ X.area ≤ Q * (X.area-Y.area))
    (threshold l : ℕ) (X : Box I J) (hX : X.sub R) :
    ∃ Y, Batch M (k+2*l) X Y ∧
      (Y.area < threshold ∨ Q*Y.area + 2^l*threshold ≤ Q*X.area) := by
  induction l generalizing X with
  | zero =>
    obtain ⟨Y, hY, hdrop⟩ := peel X hX
    refine ⟨Y, by simpa using hY, ?_⟩
    by_cases h : Y.area < threshold
    · exact Or.inl h
    · right
      have hd : Q * (X.area - Y.area) = Q * X.area - Q * Y.area := Nat.mul_sub_left_distrib ..
      rw [hd] at hdrop
      have harea := Box.area_mono hY.1
      have hm := Nat.mul_le_mul_left Q harea
      simp only [pow_zero, one_mul]
      omega
  | succ l ih =>
    obtain ⟨Y, hY, hy⟩ := ih X hX
    obtain ⟨Z, hZ, hz⟩ := ih Y (Box.sub_trans hY.1 hX)
    refine ⟨Z, by simpa [Nat.mul_succ, Nat.add_assoc] using batch_merge hY hZ, ?_⟩
    rcases hy with hy | hy
    · exact Or.inl (lt_of_le_of_lt (Box.area_mono hZ.1) hy)
    · rcases hz with hz | hz
      · exact Or.inl hz
      · right
        rw [pow_succ, Nat.mul_right_comm, Nat.mul_two]
        omega

theorem batch_half {M : Matrix I J ℝ} {K k : ℕ} {R : Box I J}
    (peel : ∀ X : Box I J, X.sub R → ∃ Y, Batch M k X Y ∧ X.area ≤ 2^K * (X.area-Y.area))
    (X : Box I J) (hX : X.sub R) :
    ∃ Y, Batch M (k+2*(K+1)) X Y ∧ 2*Y.area ≤ X.area := by
  obtain ⟨Y, hY, h⟩ := batch_count peel ((X.area+1)/2) (K+1) X hX
  refine ⟨Y, hY, ?_⟩
  rcases h with h | h
  · omega
  · rw [pow_succ, Nat.mul_assoc, ← Nat.mul_add] at h
    have hh := Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos K)
    omega

-- Doubling the number of halvings adds only two levels to the combined tree.
theorem batch_decay {M : Matrix I J ℝ} {k : ℕ} {R : Box I J}
    (halve : ∀ X : Box I J, X.sub R → ∃ Y, Batch M k X Y ∧ 2*Y.area ≤ X.area)
    (l : ℕ) (X : Box I J) (hX : X.sub R) :
    ∃ Y, Batch M (k+2*l) X Y ∧ 2^(2^l)*Y.area ≤ X.area := by
  induction l generalizing X with
  | zero => simpa using halve X hX
  | succ l ih =>
    obtain ⟨Y, hY, hy⟩ := ih X hX
    obtain ⟨Z, hZ, hz⟩ := ih Y (Box.sub_trans hY.1 hX)
    refine ⟨Z, by simpa [Nat.mul_succ, Nat.add_assoc] using batch_merge hY hZ, ?_⟩
    rw [pow_succ (2 : ℕ) l, Nat.mul_two, pow_add, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hz).trans hy

end Boxes

noncomputable def Box.rank (M : Matrix I J ℝ) (X : Box I J) : ℕ :=
  (restrictMatrix M X.1 X.2).rank

omit [Fintype I] [Fintype J] in
theorem Box.rank_mono (M : Matrix I J ℝ) {X Y : Box I J} (h : X.sub Y) :
    X.rank M ≤ Y.rank M := restrict_rank_mono M h.1 h.2

omit [Fintype I] [Fintype J] in
theorem box_small (M : Matrix I J ℝ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (X : Box I J) (hr : X.rank M ≤ 3) :
    ∃ t : Tree I J, t.height ≤ 4 ∧ ∀ i j, X.mem i j → Tree.eval i j t = M i j := by
  classical
  by_cases h : 0 < X.area
  · have hi : 0 < X.1.card := pos_of_mul_pos_left h (Nat.zero_le _)
    have hj : 0 < X.2.card := pos_of_mul_pos_right h (Nat.zero_le _)
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hi
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hj
    let f : I → X.1 := fun i => if hi : i ∈ X.1 then ⟨i, hi⟩ else ⟨i₀, hi₀⟩
    let g : J → X.2 := fun j => if hj : j ∈ X.2 then ⟨j, hj⟩ else ⟨j₀, hj₀⟩
    obtain ⟨t, ht, he⟩ := small_rank (restrictMatrix M X.1 X.2) (fun i j => hM _ _)
    refine ⟨t.pull f g, ?_, ?_⟩
    · rw [Tree.height_pull]
      exact ht.trans (Nat.succ_le_succ hr)
    · intro i j hm
      rw [Tree.eval_pull, he]
      change M (f i).val (g j).val = M i j
      simp only [f, g, dite_eq_left hm.1, dite_eq_left hm.2]
  · exact ⟨.leaf 0, Nat.zero_le _, fun _ _ hm => (h (Box.area_pos hm)).elim⟩

omit [Fintype I] [Fintype J] in
theorem box_strip {C d : ℕ}
    (H : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n →
      (∀ i j, M i j = 0 ∨ M i j = 1) →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
        m*n ≤ A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) ∧
          ∃ v : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = v)
    (M : Matrix I J ℝ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (X : Box I J) (hX : 0 < X.area) :
    ∃ (A : Finset I) (B : Finset J), A ⊆ X.1 ∧ B ⊆ X.2 ∧
      X.area ≤ A.card*B.card*2^(C*(1+Nat.log 2 (X.rank M))^d) ∧
      ((Box.rank M (A, X.2) ≤ X.rank M / 2 + 1) ∨
       (Box.rank M (X.1, B) ≤ X.rank M / 2 + 1)) := by
  classical
  have hi : 0 < X.1.card := pos_of_mul_pos_left hX (Nat.zero_le _)
  have hj : 0 < X.2.card := pos_of_mul_pos_right hX (Nat.zero_le _)
  obtain ⟨A, B, hsize, hr⟩ := rectangle_strip H (restrictMatrix M X.1 X.2)
    (fun i j => hM _ _) (by simpa using hi) (by simpa using hj)
  let eI : X.1 ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let eJ : X.2 ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨A.map eI, B.map eJ, ?_, ?_, ?_, ?_⟩
  · intro i h
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
    exact a.property
  · intro j h
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp h
    exact b.property
  · simpa only [Box.area, Box.rank, Finset.card_map, Fintype.card_coe] using hsize
  · rcases hr with h | h
    · left
      have he := Matrix.rank_submatrix (restrictMatrix M (A.map eI) X.2)
        (Finset.equivMap eI A) (Equiv.refl ↥X.2)
      exact he.symm.trans_le h
    · right
      have he := Matrix.rank_submatrix (restrictMatrix M X.1 (B.map eJ))
        (Equiv.refl ↥X.1) (Finset.equivMap eJ B)
      exact he.symm.trans_le h

omit [Fintype I] [Fintype J] in
theorem peel_strip {M : Matrix I J ℝ} {X : Box I J} {k Q r : ℕ}
    (solve : ∀ Z : Box I J, Z.sub X → Z.rank M ≤ r →
      ∃ t : Tree I J, t.height ≤ k ∧ ∀ i j, Z.mem i j → Tree.eval i j t = M i j)
    (A : Finset I) (B : Finset J) (hA : A ⊆ X.1) (hB : B ⊆ X.2)
    (hsize : X.area ≤ A.card*B.card*Q)
    (hr : (Box.rank M (A, X.2) ≤ r) ∨ (Box.rank M (X.1, B) ≤ r)) :
    ∃ Y, Batch M k X Y ∧ X.area ≤ Q*(X.area-Y.area) := by
  classical
  rcases hr with hr | hr
  · obtain ⟨t, ht, he⟩ := solve (A, X.2) ⟨hA, fun _ h => h⟩ hr
    let Y : Box I J := (X.1 \ A, X.2)
    refine ⟨Y, ⟨⟨Finset.sdiff_subset, fun _ h => h⟩, t, ht, ?_⟩, ?_⟩
    · intro i j hX hY
      refine he i j ⟨?_, hX.2⟩
      by_contra ha
      exact hY ⟨Finset.mem_sdiff.mpr ⟨hX.1, ha⟩, hX.2⟩
    · change X.area ≤ Q * (X.1.card * X.2.card - (X.1 \ A).card * X.2.card)
      rw [← Nat.mul_sub_right_distrib, Finset.card_sdiff_of_subset hA, Nat.sub_sub_self (Finset.card_le_card hA)]
      rw [Nat.mul_comm Q]
      exact hsize.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_le_card hB)))
  · obtain ⟨t, ht, he⟩ := solve (X.1, B) ⟨fun _ h => h, hB⟩ hr
    let Y : Box I J := (X.1, X.2 \ B)
    refine ⟨Y, ⟨⟨fun _ h => h, Finset.sdiff_subset⟩, t, ht, ?_⟩, ?_⟩
    · intro i j hX hY
      refine he i j ⟨hX.1, ?_⟩
      by_contra hb
      exact hY ⟨hX.1, Finset.mem_sdiff.mpr ⟨hX.2, hb⟩⟩
    · change X.area ≤ Q * (X.1.card * X.2.card - X.1.card * (X.2 \ B).card)
      rw [← Nat.mul_sub_left_distrib, Finset.card_sdiff_of_subset hB, Nat.sub_sub_self (Finset.card_le_card hB)]
      rw [Nat.mul_comm Q]
      exact hsize.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Finset.card_le_card hA)))

omit [Fintype I] [Fintype J] in
theorem solve_boxes {M : Matrix I J ℝ} {R : Box I J} {K L : ℕ}
    (bits : ∀ i j, M i j = 0 ∨ M i j = 1)
    (areaBound : R.area < 2^(2^L))
    (strip : ∀ X : Box I J, X.sub R → 0 < X.area →
      ∃ (A : Finset I) (B : Finset J), A ⊆ X.1 ∧ B ⊆ X.2 ∧
        X.area ≤ A.card*B.card*2^K ∧
        ((Box.rank M (A, X.2) ≤ X.rank M / 2 + 1) ∨
         (Box.rank M (X.1, B) ≤ X.rank M / 2 + 1)))
    (s : ℕ) (X : Box I J) (hX : X.sub R) (hr : X.rank M ≤ 2^s + 2) :
    ∃ t : Tree I J, t.height ≤ 4 + s*(2*(K+1)+2*L) ∧
      ∀ i j, X.mem i j → Tree.eval i j t = M i j := by
  induction s generalizing X with
  | zero =>
    simpa using box_small M bits X hr
  | succ s ih =>
    let k := 4 + s*(2*(K+1)+2*L)
    have peel : ∀ Y : Box I J, Y.sub X →
        ∃ Z, Batch M k Y Z ∧ Y.area ≤ 2^K*(Y.area-Z.area) := by
      intro Y hY
      by_cases ha : 0 < Y.area
      · obtain ⟨A, B, hA, hB, hsize, hlower⟩ := strip Y (Box.sub_trans hY hX) ha
        have hy := (Box.rank_mono M hY).trans hr
        rw [pow_succ] at hy
        have hhalf : Y.rank M / 2 + 1 ≤ 2^s + 2 := by omega
        exact peel_strip (fun Z hZ hz => ih Z (Box.sub_trans hZ (Box.sub_trans hY hX)) hz)
          A B hA hB hsize (hlower.imp (fun h => h.trans hhalf) (fun h => h.trans hhalf))
      · exact ⟨Y, batch_idle M k Y, Nat.le_of_eq (by simp [Nat.eq_zero_of_not_pos ha])⟩
    obtain ⟨Y, hY, hdrop⟩ := batch_decay (batch_half peel) L X (Box.sub_refl X)
    obtain ⟨_, t, ht, he⟩ := hY
    refine ⟨t, ?_, ?_⟩
    · simpa [k, Nat.succ_mul, Nat.add_assoc] using ht
    · intro i j hij
      apply he i j hij
      intro hmem
      have : 2^(2^L) ≤ X.area :=
        (Nat.le_mul_of_pos_right _ (Box.area_pos hmem)).trans hdrop
      exact (Nat.not_le_of_lt (lt_of_le_of_lt (Box.area_mono hX) areaBound) this).elim

end Conjectures.LogRank.MuSimulation

open Conjectures.LogRank.MuSimulation in
theorem Conjectures.LogRank.MuSimulate : (by
  classical
  exact
    (∃ C d : ℕ, 0 < C ∧ 0 < d ∧
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), m*n ≤ A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) ∧
    ∃ v : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = v)
    → (∃ C d : ℕ, 0 < C ∧ 0 < d ∧
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ (owner : ℕ → Bool) (row : ℕ → Fin m → Bool) (col : ℕ → Fin n → Bool) (out : ℕ → ℝ),
    ∀ i j, let step := fun v : ℕ => 2*v + (if (if owner v then row v i else col v j) then 1 else 0)
    M i j = out ((step^[C*(1+Nat.log 2 M.rank)^d]) 1))) := by
  classical
  rintro ⟨C, d, _, hd, H⟩
  refine ⟨2*C+10, d+1, by omega, by omega, ?_⟩
  intro m n M hm hn hM
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- Keep a representative for each row and column code to bound the initial area.
  obtain ⟨p, hp⟩ := row_code M hM
  obtain ⟨q, hq⟩ := row_code M.transpose (fun j i => hM i j)
  obtain ⟨A, f, hA, hf⟩ := representatives p
  obtain ⟨B, g, hB, hg⟩ := representatives q
  rw [Matrix.rank_transpose] at hB
  let R : Box (Fin m) (Fin n) := (A, B)
  let s := 1 + Nat.log 2 M.rank
  let K := C * s^d
  let L := s + 1
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hr : M.rank < 2^s := by
    simpa only [s, Nat.add_comm 1] using Nat.lt_pow_succ_log_self (b := 2) (by decide) M.rank
  have hArea : R.area < 2^(2^L) := by
    have h₁ : R.area ≤ 2^(M.rank+M.rank) := by
      rw [pow_add]
      exact Nat.mul_le_mul hA hB
    have h₂ : M.rank+M.rank < 2^L := by
      change _ < 2^(s+1)
      rw [pow_succ]
      omega
    exact h₁.trans_lt (Nat.pow_lt_pow_right (by decide) h₂)
  have hRank (X : Box (Fin m) (Fin n)) : X.rank M ≤ M.rank :=
    Matrix.rank_submatrix_le M Subtype.val Subtype.val
  have hStrip (X : Box (Fin m) (Fin n)) (_ : X.sub R) (hx : 0 < X.area) :
      ∃ (U : Finset (Fin m)) (V : Finset (Fin n)), U ⊆ X.1 ∧ V ⊆ X.2 ∧
        X.area ≤ U.card*V.card*2^K ∧
        (Box.rank M (U, X.2) ≤ X.rank M / 2 + 1 ∨
         Box.rank M (X.1, V) ≤ X.rank M / 2 + 1) := by
    obtain ⟨U, V, hU, hV, hsize, hlower⟩ := box_strip H M hM X hx
    have he : C*(1+Nat.log 2 (X.rank M))^d ≤ K :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.log_mono_right (b := 2) (hRank X)) 1) d)
    exact ⟨U, V, hU, hV,
      hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)), hlower⟩
  obtain ⟨t, ht, he⟩ := solve_boxes hM hArea hStrip s R (Box.sub_refl R)
    ((hRank R).trans (by omega))
  have hsD : s ≤ s^d := by
    simpa only [pow_one] using Nat.pow_le_pow_right hs hd
  have hBudget : 4 + s*(2*(K+1)+2*L) ≤ (2*C+10)*s^(d+1) := by
    have hInner : 2*(K+1)+2*L ≤ (2*C+6)*s^d := by
      have hh : 2*1+(2*s+2*1) ≤ 6*s^d := by omega
      simpa only [K, L, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using
        (Nat.add_le_add_left hh (2*C*s^d))
    have hPow : 1 ≤ s^d*s := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hExtra : 4 ≤ 4*(s^d*s) := by omega
    calc
      4 + s*(2*(K+1)+2*L) ≤ 4 + s*((2*C+6)*s^d) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hInner) _
      _ ≤ 4*(s^d*s) + s*((2*C+6)*s^d) :=
        Nat.add_le_add_right hExtra _
      _ = (2*C+10)*s^(d+1) := by
        rw [pow_succ]
        ring
  obtain ⟨owner, row, col, out, hout⟩ :=
    Tree.compile (t.pull f g) ((2*C+10)*s^(d+1)) ((Tree.height_pull f g t).trans_le (ht.trans hBudget))
  refine ⟨owner, row, col, out, ?_⟩
  intro i j
  have heval : Tree.eval i j (t.pull f g) = M i j := by
    rw [Tree.eval_pull, he (f i) (g j) ⟨(hf i).1, (hg j).1⟩]
    exact (congrFun (hp _ _ (hf i).2) (g j)).trans (congrFun (hq _ _ (hg j).2) i)
  simpa only [heval] using hout i j

