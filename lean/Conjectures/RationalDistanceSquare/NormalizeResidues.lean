import Mathlib

theorem Conjectures.RationalDistanceSquare.NormalizeResidues : (by
  classical
  exact ∀ (m : ℕ) (X Y N : ℤ) (u : ZMod m),
    (N : ZMod m) * u = 1 →
    (IsSquare (X ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + (Y - N) ^ 2) ∧
      IsSquare (X ^ 2 + (Y - N) ^ 2)) →
    let x := (X : ZMod m) * u
    let y := (Y : ZMod m) * u
    IsSquare (x ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + (y - 1) ^ 2) ∧
      IsSquare (x ^ 2 + (y - 1) ^ 2)) := by
  intro m X Y N u hu h
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  have normalize (A B : ℤ) (hs : IsSquare (A ^ 2 + B ^ 2)) :
      IsSquare (((A : ZMod m) * u) ^ 2 + ((B : ZMod m) * u) ^ 2) := by
    rcases hs with ⟨r, hr⟩
    have hr' := congrArg (fun t : ℤ => (t : ZMod m)) hr
    push_cast at hr'
    refine ⟨(r : ZMod m) * u, ?_⟩
    calc
      ((A : ZMod m) * u) ^ 2 + ((B : ZMod m) * u) ^ 2 =
          ((A : ZMod m) ^ 2 + (B : ZMod m) ^ 2) * u ^ 2 := by ring
      _ = ((r : ZMod m) * (r : ZMod m)) * u ^ 2 := by rw [hr']
      _ = ((r : ZMod m) * u) * ((r : ZMod m) * u) := by ring
  have shift (A : ℤ) :
      ((A - N : ℤ) : ZMod m) * u = (A : ZMod m) * u - 1 := by
    rw [Int.cast_sub, sub_mul, hu]
  dsimp only
  refine ⟨normalize X Y h₁, ?_, ?_, ?_⟩
  · simpa only [shift] using normalize (X - N) Y h₂
  · simpa only [shift] using normalize (X - N) (Y - N) h₃
  · simpa only [shift] using normalize X (Y - N) h₄
