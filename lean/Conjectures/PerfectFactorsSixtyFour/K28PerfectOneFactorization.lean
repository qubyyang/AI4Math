import Mathlib.Data.Fin.Basic

namespace K28Construction

-- A row has 28 five-bit entries, with the entry for vertex 0 at the low end.
private def pushRow (row rest : Nat) : Nat := row ||| (rest <<< 140)

private def entry (table row col : Nat) : Nat :=
  ((table >>> (140 * row)) >>> (5 * col)) % 32

-- Label the finite vertices by ternary coefficients in F₃[t]/(t³ - t + 1).
-- Row i pairs infinity (27) with i and i + s with i + t*s for nonzero squares s.
private def rows : Nat :=
  pushRow 0x042687a8e4c99babb22e158b8ac9340ac7b <|
  pushRow 0x0d0d15a21a3971573d8db8c169e64251369 <|
  pushRow 0x11df2345281e2cccb5d0206b4d5c0b9ed45 <|
  pushRow 0x1a5a13cc0ab09eb897288534cb91c6dcb15 <|
  pushRow 0x2384aa051702d2f868c3962352b4fb666d3 <|
  pushRow 0x2816c11a414d61151c98cbe6375b6d45e9a <|
  pushRow 0x306c36e4ac8111312af44b97106eb2c3f47 <|
  pushRow 0x3dc82d0dd12b6803564b62541dbe79b6110 <|
  pushRow 0x414152330373c2794d3652dbb80b57a1a39 <|
  pushRow 0x4d905aeaeb238c30484aa33790c713834ef <|
  pushRow 0x51877c56c562481381736ee427ea91ca20e <|
  pushRow 0x592a7b5f2d50c482a681dcdd0c01fa94586 <|
  pushRow 0x6629a71e39122a56ddfb01872b2a014cc8b <|
  pushRow 0x6cb1943d803686eb4375390375cc4a89534 <|
  pushRow 0x76753834c7c059726ed128909a556f02a43 <|
  pushRow 0x7c42b99452bd349d8c06c220a232c77572d <|
  pushRow 0x8092f1829594d5bc04e4347256ad0cbe9d6 <|
  pushRow 0x8aa000c893a5b795a0a27e8ee48db5332f8 <|
  pushRow 0x93d8902e62aecead1839b43048b8682d1b7 <|
  pushRow 0x9b5504d036d817840b478e6ef614c323ab2 <|
  pushRow 0xa2e2e9095b0df264e100d55ed1c0853da6c <|
  pushRow 0xa8dd62e3697b0049e5520b686122f0d1d71 <|
  pushRow 0xb32e4cec706a8b40ae7a7484031e38aa5e8 <|
  pushRow 0xbd4add934e5c6421d30998187407367c0ca <|
  pushRow 0xc225b625e68e66da921719eda5502e580a2 <|
  pushRow 0xccf66541afd1dd6a46a545c8b9618910c01 <|
  pushRow 0xd6cf48b978442f26586fa94d3ca54068444 <| 0

private def mate (i : Fin 27) (x : Fin 28) : Fin 28 :=
  ⟨entry rows i.val x.val % 28, Nat.mod_lt _ (by decide)⟩

-- The entry at (x,y) gives the row containing the edge xy.
private def edgeRows : Nat :=
  pushRow 0x015119406d24ea74a9f465c3632c5a76320 <|
  pushRow 0x099e389265a390ab424ba89a74df0c06819 <|
  pushRow 0x140872d1f260d7734d3103acaaa1a1c8358 <|
  pushRow 0x1d54681ec812da9bbf44c0585a46530640e <|
  pushRow 0x22cf645e2049955760b01373278e809859a <|
  pushRow 0x2a2e9abcca386cc58e397681024c1493702 <|
  pushRow 0x32839115d8681343c88f83355b02638a2eb <|
  pushRow 0x38b4b1b00e0e648516136e2370588fa5526 <|
  pushRow 0x4612068482d30cb9c683cbdc0bd6122a8f6 <|
  pushRow 0x48e129e0552a88fa2d1731c0e8e819659a1 <|
  pushRow 0x54664c82835da1229aa9400efc334d0b857 <|
  pushRow 0x5d0af0cb49b92638d947020d96c1c2c02ac <|
  pushRow 0x65a45c21a6555c2d00203a6e39bf3024574 <|
  pushRow 0x6cc7733b2bb1c18608015551481225d264f <|
  pushRow 0x712b4668f74272d08040b19712c8787ce0a <|
  pushRow 0x7c85003719aa0640059a8969351d6eb9ac9 <|
  pushRow 0x8023376436368a0237021c9eb451954dd47 <|
  pushRow 0x8be81d0987c5c051e40e9c086926ca6ad15 <|
  pushRow 0x93702a44af802fa424f52594cc802658dd3 <|
  pushRow 0x9e40e78e5104306aa2cabacba0b4e913284 <|
  pushRow 0xa059a24e008bcf6cdd6648ea276140448ad <|
  pushRow 0xadd684a81091581c1f2dd5044038d1b3e63 <|
  pushRow 0xb24d5581531c4596e9c890301615f73d090 <|
  pushRow 0xb9eca02d247d34e030d80e66d18aa881632 <|
  pushRow 0xc31a05551a70833852e5792405e53631c71 <|
  pushRow 0xcb80db196c06291154722ce09d06e7511e8 <|
  pushRow 0xd01cc3a6e1cb5e091276a44781290bac0c5 <|
  pushRow 0x06b38bdab49ca307b9ac5a928398a418820 <| 0

private def edgeRow (x y : Fin 28) : Fin 27 :=
  ⟨entry edgeRows x.val y.val % 27, Nat.mod_lt _ (by decide)⟩

private theorem matching : ∀ i x, mate i (mate i x) = x ∧ mate i x ≠ x := by
  decide +kernel

private theorem edgeRow_mate : ∀ i x, edgeRow x (mate i x) = i := by
  decide +kernel

private theorem mate_edgeRow : ∀ x y, x ≠ y → mate (edgeRow x y) x = y := by
  decide +kernel

-- Bit k records whether the walk visits k among its first n vertices.
private def visited : Nat → Fin 27 → Fin 27 → Fin 28 → Nat
  | 0, _, _, _ => 0
  | n + 1, i, j, x => 2 ^ x.val ||| visited n j i (mate i x)

private theorem fullWalk : ∀ i j : Fin 27, i < j → visited 28 i j 27 = 2 ^ 28 - 1 := by
  decide +kernel

private theorem sameColor (c : Fin 28 → Bool) (n : Nat) (i j : Fin 27) (x y : Fin 28)
    (hi : ∀ z, c (mate i z) = c z) (hj : ∀ z, c (mate j z) = c z)
    (h : (visited n i j x).testBit y.val = true) : c y = c x := by
  induction n generalizing i j x with
  | zero => simp [visited] at h
  | succ n ih =>
    simp only [visited, Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with heq | hrest
    · exact congrArg c (Fin.ext heq.symm)
    · exact (ih j i (mate i x) hj hi hrest).trans (hi x)

private theorem connected (i j : Fin 27) (hij : i < j) (c : Fin 28 → Bool)
    (hi : ∀ z, c (mate i z) = c z) (hj : ∀ z, c (mate j z) = c z)
    (x y : Fin 28) : c x = c y := by
  have hc (z : Fin 28) : c z = c 27 := by
    apply sameColor c 28 i j 27 z hi hj
    rw [fullWalk i j hij, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true z.isLt
  exact (hc x).trans (hc y).symm

end K28Construction

open K28Construction in
theorem Conjectures.PerfectFactorsSixtyFour.K28PerfectOneFactorization : (∃ m : Fin 27 → Fin 28 → Fin 28, (∀ i x, m i (m i x) = x ∧ m i x ≠ x) ∧ (∀ x y, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → j = i) ∧ (∀ i j, i ≠ j → ∀ c : Fin 28 → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)) := by
  refine ⟨mate, matching, ?_, ?_⟩
  · intro x y hxy
    refine ⟨edgeRow x y, mate_edgeRow x y hxy, ?_⟩
    intro j hj
    rw [← hj, edgeRow_mate]
  · intro i j hij c hi hj
    rcases Fin.lt_or_lt_of_ne hij with h | h
    · exact connected i j h c hi hj
    · exact connected j i h c hj hi
