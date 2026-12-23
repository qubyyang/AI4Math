import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

noncomputable section

open Conjectures.Bsd.SeedC03 (Coh Sheet)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 (QGroup Z)
open Conjectures.Bsd.SeedC08 (CoreAction)

namespace C08Mul

private lemma orbit_le_of_one_le {W : Coh} {G : QGroup} {Φ : CoreAction W G}
    [Conjectures.Bsd.SeedC08.CoreAction.Basic Φ]
    {A : W.C.Ob} {x y : Z G → W.G.Cut}
    (hx : Φ.Orbit A x) (hy : Φ.Orbit A y) (h : x 1 ≤ y 1) (z : Z G) :
    x z ≤ y z := by
  have hinf : Φ.Orbit A (fun w => x w ⊓ y w) :=
    Conjectures.Bsd.SeedC08.CoreAction.Basic.inf hx hy
  have hw1 : (fun w => x w ⊓ y w) 1 = x 1 := by
    show x 1 ⊓ y 1 = x 1
    exact inf_eq_left.mpr h
  have hlen : len (x z ⊓ y z) = len (x z) := by
    have e1 : len (x z ⊓ y z) = len ((fun w => x w ⊓ y w) 1) :=
      Conjectures.Bsd.SeedC08.CoreAction.Basic.length hinf z
    rw [hw1] at e1
    exact e1.trans (Conjectures.Bsd.SeedC08.CoreAction.Basic.length hx z).symm
  have heqz : x z ⊓ y z = x z := eq_of_len_eq inf_le_left hlen
  exact inf_eq_left.mp heqz

private lemma orbit_ext {W : Coh} {G : QGroup} {Φ : CoreAction W G}
    [Conjectures.Bsd.SeedC08.CoreAction.Basic Φ]
    {A : W.C.Ob} {x y : Z G → W.G.Cut}
    (hx : Φ.Orbit A x) (hy : Φ.Orbit A y) (h1 : x 1 = y 1) : x = y := by
  funext z
  exact le_antisymm
    (orbit_le_of_one_le hx hy (le_of_eq h1) z)
    (orbit_le_of_one_le hy hx (le_of_eq h1.symm) z)

private lemma tr_spec {W : Coh} {G : QGroup} {Φ : CoreAction W G}
    {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) :
    Φ.Orbit A (Φ.tr A X) ∧ (Φ.tr A X) 1 = X := by
  obtain ⟨x, hx, hx1⟩ := h.hasOrbit
  have hex : ∃ y : Z G → W.G.Cut, Φ.Orbit A y ∧ y 1 = X := ⟨x, hx, hx1⟩
  simpa only [Conjectures.Bsd.SeedC08.CoreAction.tr] using Classical.epsilon_spec hex

end C08Mul

theorem Conjectures.Bsd.ClosureC08CoreTrMulV2 : (∀ {W : Conjectures.Bsd.SeedC03.Coh} {G : Conjectures.Bsd.SeedC07.QGroup} (Φ : Conjectures.Bsd.SeedC08.CoreAction W G) [Φ.Basic] {A B : W.C.Ob} {X Y : W.G.Cut}, Φ.Core A X → Φ.Core B Y → ∀ z, Φ.tr (A * B) (X * Y) z = Φ.tr A X z * Φ.tr B Y z) := by
  intro W G Φ hB A B X Y hX hY z
  have hx := C08Mul.tr_spec (Φ := Φ) hX
  have hy := C08Mul.tr_spec (Φ := Φ) hY
  let w : Z G → W.G.Cut := fun u => Φ.tr A X u * Φ.tr B Y u
  have hwO : Φ.Orbit (A * B) w :=
    Conjectures.Bsd.SeedC08.CoreAction.Basic.mul hx.1 hy.1
  have hw1 : w 1 = X * Y := by
    simp [w, hx.2, hy.2]
  have hcore : Φ.Core (A * B) (X * Y) := ⟨⟨w, hwO, hw1⟩⟩
  have htr := C08Mul.tr_spec (Φ := Φ) hcore
  have heq : w = Φ.tr (A * B) (X * Y) :=
    C08Mul.orbit_ext hwO htr.1 (hw1.trans htr.2.symm)
  exact (congrFun heq z).symm
