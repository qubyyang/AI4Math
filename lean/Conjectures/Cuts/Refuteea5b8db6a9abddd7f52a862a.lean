import Mathlib

private inductive N5 : Type
  | bot | x | y | z | top
deriving DecidableEq

namespace N5

def le : N5 → N5 → Prop
  | bot, _ => True
  | _, top => True
  | x, x => True
  | x, y => True
  | y, y => True
  | z, z => True
  | _, _ => False

instance : LE N5 := ⟨le⟩

instance : DecidableRel (· ≤ · : N5 → N5 → Prop) := fun a b => by
  cases a <;> cases b <;> dsimp [LE.le, le] <;> infer_instance

def sup : N5 → N5 → N5
  | bot, b => b
  | a, bot => a
  | top, _ => top
  | _, top => top
  | x, x => x
  | x, y => y
  | y, x => y
  | y, y => y
  | z, z => z
  | x, z => top
  | z, x => top
  | y, z => top
  | z, y => top

def inf : N5 → N5 → N5
  | top, b => b
  | a, top => a
  | bot, _ => bot
  | _, bot => bot
  | x, x => x
  | x, y => x
  | y, x => x
  | y, y => y
  | z, z => z
  | x, z => bot
  | z, x => bot
  | y, z => bot
  | z, y => bot

instance : Lattice N5 where
  le_refl a := by cases a <;> decide
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  sup := sup
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf := inf
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide

instance uliftLattice.{u} : Lattice (ULift.{u} N5) where
  le a b := a.down ≤ b.down
  le_refl a := le_refl a.down
  le_trans a b c := le_trans (α := N5)
  le_antisymm a b h1 h2 := congrArg ULift.up (le_antisymm h1 h2)
  sup a b := ⟨a.down ⊔ b.down⟩
  le_sup_left a b := le_sup_left (α := N5)
  le_sup_right a b := le_sup_right (α := N5)
  sup_le a b c := sup_le (α := N5)
  inf a b := ⟨a.down ⊓ b.down⟩
  inf_le_left a b := inf_le_left (α := N5)
  inf_le_right a b := inf_le_right (α := N5)
  le_inf a b c := le_inf (α := N5)

end N5

theorem Conjectures.Cuts.Refuteea5b8db6a9abddd7f52a862a : ¬ (by classical exact ∀ {L : Type*} [Lattice L] {T X : L} {h ε : ℝ}, 0 ≤ h → 0 < ε → ∀ (A B : ℝ → L), Monotone A → Antitone B → A 0 ≤ X → (∀ t ∈ Set.Icc 0 h, A t ⊓ B t ≤ X) → (∀ a b, 0 ≤ a → a ≤ b → b ≤ h → b - a ≤ ε → T ≤ A a ⊔ B b) → T ≤ A h → T ≤ X) := by
  classical
  intro H
  let A : ℝ → ULift N5 := fun t => ⟨if t < 1 then N5.x else N5.y⟩
  let B : ℝ → ULift N5 := fun t => ⟨if t ≤ 0 then N5.top else N5.z⟩
  have hA : Monotone A := by
    intro t₁ t₂ ht
    change (if t₁ < 1 then N5.x else N5.y) ≤ (if t₂ < 1 then N5.x else N5.y)
    split_ifs with h1 h2 h2
    · decide
    · decide
    · exfalso; linarith
    · decide
  have hB : Antitone B := by
    intro t₁ t₂ ht
    change (if t₂ ≤ 0 then N5.top else N5.z) ≤ (if t₁ ≤ 0 then N5.top else N5.z)
    split_ifs with h1 h2 h2
    · decide
    · exfalso; linarith
    · decide
    · decide
  have h0 : A 0 ≤ ⟨N5.x⟩ := by
    change (if (0 : ℝ) < 1 then N5.x else N5.y) ≤ N5.x
    rw [ite_eq_left (by norm_num : (0 : ℝ) < 1)]
  have hinf : ∀ t ∈ Set.Icc (0 : ℝ) 1, A t ⊓ B t ≤ ⟨N5.x⟩ := by
    intro t ⟨_, _⟩
    change ((if t < 1 then N5.x else N5.y) ⊓ (if t ≤ 0 then N5.top else N5.z)) ≤ N5.x
    split_ifs with h1 h2 h2
    · decide
    · decide
    · exfalso; linarith
    · decide
  have hsup : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1 → ⟨N5.y⟩ ≤ A a ⊔ B b := by
    intro a b _ _ _ _
    change N5.y ≤ ((if a < 1 then N5.x else N5.y) ⊔ (if b ≤ 0 then N5.top else N5.z))
    split_ifs <;> decide
  have htop : ⟨N5.y⟩ ≤ A 1 := by
    change N5.y ≤ (if (1 : ℝ) < 1 then N5.x else N5.y)
    rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) < 1)]
  have hbad : N5.y ≤ N5.x :=
    @H (ULift N5) _ ⟨N5.y⟩ ⟨N5.x⟩ 1 1 (by norm_num) (by norm_num) A B hA hB h0 hinf hsup htop
  exact (by decide : ¬ (N5.y ≤ N5.x)) hbad
