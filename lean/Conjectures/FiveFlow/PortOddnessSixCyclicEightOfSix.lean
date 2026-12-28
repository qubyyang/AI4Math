import Mathlib

theorem Conjectures.FiveFlow.PortOddnessSixCyclicEightOfSix : (by
  classical
  exact
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Full : Prop := ∃ f : E → K, (∀ v : V, BI f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
    let Cut : Finset V → Finset E := fun S =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
    let Closed : Prop := ∀ S : Finset V, (Cut S).card ≠ 1
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let Circ2 : (E → ZMod 2) → Prop := fun g =>
      ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
    let HasCycle : Finset V → Prop := fun S =>
      ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
        (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 g
    let CycConn6 : Prop := ∀ S : Finset V, HasCycle S →
      HasCycle ((Finset.univ : Finset V) \ S) → 6 ≤ (Cut S).card
    let GirthGe6 : Prop := ∀ g : E → ZMod 2, Circ2 g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      6 ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
    let DegC : (E → Fin 4) → Fin 4 → V → ℕ := fun c col v =>
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
    let AdjF2 : (E → Fin 4) → V → V → Prop := fun c x y =>
      ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    let CanonColor : (E → Fin 4) → Finset V → Prop := fun c Z =>
      (∀ v : V, DegC c (1 : Fin 4) v = 1) ∧
      (∀ v : V, v ∉ Z → DegC c (2 : Fin 4) v = 1 ∧ DegC c (0 : Fin 4) v + DegC c (3 : Fin 4) v = 1) ∧
      (∀ z ∈ Z, DegC c (2 : Fin 4) z = 0 ∧ DegC c (0 : Fin 4) z = 1 ∧ DegC c (3 : Fin 4) z = 1) ∧
      (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 c) z₁ z₂ → z₁ = z₂)
    Closed → (∀ v : V, Deg v = 3) → CycConn6 → GirthGe6 →
    (∃ (c : E → Fin 4) (Z : Finset V), CanonColor c Z ∧ Z.card ≤ 6) → Full) →
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Full : Prop := ∃ f : E → K, (∀ v : V, BI f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
    let Cut : Finset V → Finset E := fun S =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
    let Closed : Prop := ∀ S : Finset V, (Cut S).card ≠ 1
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let Circ2 : (E → ZMod 2) → Prop := fun g =>
      ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
    let HasCycle : Finset V → Prop := fun S =>
      ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
        (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 g
    let CycConn8 : Prop := ∀ S : Finset V, HasCycle S →
      HasCycle ((Finset.univ : Finset V) \ S) → 8 ≤ (Cut S).card
    let GirthGe8 : Prop := ∀ g : E → ZMod 2, Circ2 g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      8 ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
    let DegC : (E → Fin 4) → Fin 4 → V → ℕ := fun c col v =>
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
    let AdjF2 : (E → Fin 4) → V → V → Prop := fun c x y =>
      ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    let CanonColor : (E → Fin 4) → Finset V → Prop := fun c Z =>
      (∀ v : V, DegC c (1 : Fin 4) v = 1) ∧
      (∀ v : V, v ∉ Z → DegC c (2 : Fin 4) v = 1 ∧ DegC c (0 : Fin 4) v + DegC c (3 : Fin 4) v = 1) ∧
      (∀ z ∈ Z, DegC c (2 : Fin 4) z = 0 ∧ DegC c (0 : Fin 4) z = 1 ∧ DegC c (3 : Fin 4) z = 1) ∧
      (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 c) z₁ z₂ → z₁ = z₂)
    Closed → (∀ v : V, Deg v = 3) → CycConn8 → GirthGe8 →
    (∃ (c : E → Fin 4) (Z : Finset V), CanonColor c Z ∧ Z.card ≤ 6) → Full)) := by
  classical
  intro H V E _ _ _ _ t hedge
  dsimp only
  intro h0 hdeg hcyc hgir hcol
  refine H V E t hedge h0 hdeg ?_ ?_ hcol
  · intro S hS hcomp
    exact le_trans (by norm_num : 6 ≤ 8) (hcyc S hS hcomp)
  · intro g hg hne
    exact le_trans (by norm_num : 6 ≤ 8) (hgir g hg hne)
