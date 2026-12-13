import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Ring.Basic

theorem Conjectures.Erdos.E1191QuadraticResiduePacking : (by
  classical
  exact ∀ (p M R H n : ℕ) (W : ℕ → Finset ℕ),
    Nat.Prime M → 0 < p → H ^ 2 ≤ p →
    (∀ i : ℕ, i < n → W i ⊆ Finset.range H ∧
      4 * (H / M + 1) ≤ (W i).card) →
    (∀ i j : ℕ, i < n → j < n → i ≠ j → Disjoint (W i) (W j)) →
    let b := fun i : ℕ => R + 4 * p * i + i ^ 2 % p
    ∃ pick : Fin n × Bool → ℕ,
      (∀ z, pick z ∈ W z.1.val) ∧
      Function.Injective (fun z => b (pick z) % M)) := by
  classical
  intro p M R H n W hM _hp hH hW hdisjoint
  let primeModulus : Fact (Nat.Prime M) := ⟨hM⟩
  let b (i : ℕ) := R + 4 * p * i + i ^ 2 % p
  let residue (i : ℕ) := b i % M
  change ∃ pick : Fin n × Bool → ℕ,
    (∀ z, pick z ∈ W z.1.val) ∧ Function.Injective (fun z => residue (pick z))
  let q := H / M + 1
  let c : ZMod M := (4 : ZMod M) * (p : ZMod M)
  let quadratic (x : ZMod M) := (R : ZMod M) + c * x + x ^ 2
  have cast_b (i : ℕ) (hi : i < H) : (b i : ZMod M) = quadratic (i : ZMod M) := by
    have hsquare : i ^ 2 < p := (Nat.pow_lt_pow_left hi (by decide : 2 ≠ 0)).trans_le hH
    simp [b, quadratic, c, Nat.mod_eq_of_lt hsquare]
  -- The quotient and cast identify an index uniquely.
  have index_le (s : Finset ℕ) (hs : s ⊆ Finset.range H) (A : Finset (ZMod M))
      (hA : ∀ i ∈ s, (i : ZMod M) ∈ A) : s.card ≤ q * A.card := by
    rw [← Finset.card_range q, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun i : ℕ => (i / M, (i : ZMod M)))
    · intro i hi
      have hiH := Finset.mem_range.mp (hs hi)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hiH.le)), hA i hi⟩
    · intro i _ j _ hij
      have hquot : i / M = j / M := congrArg Prod.fst hij
      have hrem : i % M = j % M :=
        (ZMod.natCast_eq_natCast_iff' i j M).mp (congrArg Prod.snd hij)
      calc
        i = i % M + M * (i / M) := (Nat.mod_add_div i M).symm
        _ = j % M + M * (j / M) := by rw [hrem, hquot]
        _ = j := Nat.mod_add_div j M
  -- Factoring against one member of a fiber gives at most two index classes.
  have fiber_le (s : Finset ℕ) (hs : s ⊆ Finset.range H) (r : ℕ)
      (hr : r ∈ s.image residue) : (s.filter (fun i => residue i = r)).card ≤ 2 * q := by
    obtain ⟨a, ha, har⟩ := Finset.mem_image.mp hr
    let x : ZMod M := (a : ZMod M)
    let A : Finset (ZMod M) := {x, -x - c}
    have hcard : A.card ≤ 2 := by
      simpa [A] using (Finset.card_insert_le (s := ({-x - c} : Finset (ZMod M))) x)
    calc
      (s.filter (fun i => residue i = r)).card ≤ q * A.card := by
        apply index_le _ (fun _ hi => hs (Finset.mem_filter.mp hi).1)
        intro i hi
        obtain ⟨his, hir⟩ := Finset.mem_filter.mp hi
        let y : ZMod M := (i : ZMod M)
        have hcast : (b i : ZMod M) = (b a : ZMod M) :=
          (ZMod.natCast_eq_natCast_iff' (b i) (b a) M).mpr (hir.trans har.symm)
        have heq : quadratic y = quadratic x := by
          rw [← cast_b i (Finset.mem_range.mp (hs his)),
            ← cast_b a (Finset.mem_range.mp (hs ha))]
          exact hcast
        have hfactor : (y - x) * (y + x + c) = 0 := by
          calc
            (y - x) * (y + x + c) = quadratic y - quadratic x := by
              dsimp [quadratic]
              ring1
            _ = 0 := sub_eq_zero.mpr heq
        change y ∈ A
        rcases mul_eq_zero.mp hfactor with hfirst | hsecond
        · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp hfirst))
        · have hroot : y = -x - c := by
            calc
              y = (y + x + c) - x - c := by ring1
              _ = -x - c := by rw [hsecond, zero_sub]
          simp [A, hroot]
      _ ≤ 2 * q := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left q hcard
  let supports (i : Fin n) := W i.val
  let choices (z : Fin n × Bool) := (supports z.1).image residue
  -- Each support accounts for at most two requests in a Hall subset.
  have hall (S : Finset (Fin n × Bool)) : S.card ≤ (S.biUnion choices).card := by
    let I := S.image Prod.fst
    let U := I.biUnion supports
    have hS : S.card ≤ I.card * 2 := by
      calc
        S.card ≤ (I.product (Finset.univ : Finset Bool)).card :=
          Finset.card_le_card (fun z hz =>
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hz, Finset.mem_univ _⟩)
        _ = I.card * 2 := by simp [Finset.card_product]
    have hU : U ⊆ Finset.range H := by
      intro i hi
      obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
      exact (hW j.val j.isLt).1 hij
    have hpair : (I : Set (Fin n)).PairwiseDisjoint supports := by
      intro i _ j _ hij
      exact hdisjoint i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h))
    have hlower : I.card * (4 * q) ≤ U.card := by
      calc
        I.card * (4 * q) = ∑ _i ∈ I, 4 * q := by simp
        _ ≤ ∑ i ∈ I, (supports i).card :=
          Finset.sum_le_sum (fun i _ => (hW i.val i.isLt).2)
        _ = U.card := (Finset.card_biUnion hpair).symm
    have hupper : U.card ≤ (2 * q) * (U.image residue).card :=
      Finset.card_le_mul_card_image U (2 * q) (fiber_le U hU)
    have himage : U.image residue ⊆ S.biUnion choices := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image_of_mem residue hij⟩
    have hscaled : (2 * q) * S.card ≤ (2 * q) * (S.biUnion choices).card := by
      calc
        (2 * q) * S.card ≤ (2 * q) * (I.card * 2) := Nat.mul_le_mul_left _ hS
        _ = I.card * (4 * q) := by ring1
        _ ≤ U.card := hlower
        _ ≤ (2 * q) * (U.image residue).card := hupper
        _ ≤ (2 * q) * (S.biUnion choices).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card himage)
    exact Nat.le_of_mul_le_mul_left hscaled (Nat.mul_pos (by decide) (Nat.succ_pos _))
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  have hex (z : Fin n × Bool) : ∃ i ∈ W z.1.val, residue i = f z :=
    Finset.mem_image.mp (hmem z)
  choose pick hpick hres using hex
  exact ⟨pick, hpick, fun _ _ h => hf ((hres _).symm.trans (h.trans (hres _)))⟩
