import Mathlib

theorem Conjectures.RationalDistanceSquare.ThreeProfile : (by
  classical
  exact ∀ X Y N : ℤ,
    Nat.gcd (Int.gcd X Y) N.natAbs = 1 →
    (IsSquare (X ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + (Y - N) ^ 2) ∧
      IsSquare (X ^ 2 + (Y - N) ^ 2)) →
    3 ∣ N ∧ ((3 ∣ X ∧ ¬ 3 ∣ Y) ∨ (3 ∣ Y ∧ ¬ 3 ∣ X))) := by
  intro X Y N hg ⟨h₀, h₁, h₂, h₃⟩
  have square_zero : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 = c * c → a = 0 ∨ b = 0 := by
    decide
  have zero_of_square (a b : ℤ) (hs : IsSquare (a ^ 2 + b ^ 2)) :
      (a : ZMod 3) = 0 ∨ (b : ZMod 3) = 0 := by
    obtain ⟨c, hc⟩ := hs
    have he := congrArg (fun t : ℤ => (t : ZMod 3)) hc
    push_cast at he
    exact square_zero _ _ _ (by first | exact he | exact he.symm)
  have residues : ∀ a b n : ZMod 3,
      (a = 0 ∨ b = 0) →
      (a - n = 0 ∨ b = 0) →
      (a - n = 0 ∨ b - n = 0) →
      (a = 0 ∨ b - n = 0) → n = 0 := by
    decide
  have hn : (N : ZMod 3) = 0 :=
    residues (X : ZMod 3) (Y : ZMod 3) (N : ZMod 3)
      (zero_of_square X Y h₀)
      (by simpa only [Int.cast_sub] using zero_of_square (X - N) Y h₁)
      (by simpa only [Int.cast_sub] using zero_of_square (X - N) (Y - N) h₂)
      (by simpa only [Int.cast_sub] using zero_of_square X (Y - N) h₃)
  have cast_zero (a : ℤ) : (a : ZMod 3) = 0 ↔ (3 : ℤ) ∣ a := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] <;> norm_num
  have hN : (3 : ℤ) ∣ N := (cast_zero N).mp hn
  have hXY : (3 : ℤ) ∣ X ∨ (3 : ℤ) ∣ Y :=
    (zero_of_square X Y h₀).imp (cast_zero X).mp (cast_zero Y).mp
  have abs_dvd (a : ℤ) (ha : (3 : ℤ) ∣ a) : 3 ∣ a.natAbs := by
    obtain ⟨k, rfl⟩ := ha
    exact ⟨k.natAbs, by simp [Int.natAbs_mul]⟩
  have incompatible (hx : (3 : ℤ) ∣ X) (hy : (3 : ℤ) ∣ Y) : False := by
    have hd : 3 ∣ Nat.gcd (Int.gcd X Y) N.natAbs := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd (Nat.dvd_gcd (abs_dvd X hx) (abs_dvd Y hy)) (abs_dvd N hN)
    rw [hg] at hd
    exact (by decide : ¬ (3 : ℕ) ∣ 1) hd
  refine ⟨hN, ?_⟩
  rcases hXY with hx | hy
  · exact Or.inl ⟨hx, incompatible hx⟩
  · exact Or.inr ⟨hy, fun hx => incompatible hx hy⟩
