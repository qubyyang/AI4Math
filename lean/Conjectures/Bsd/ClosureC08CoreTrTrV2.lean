import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

noncomputable section

open Conjectures.Bsd.SeedC03 (Coh Sheet)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 (QGroup Z)
open Conjectures.Bsd.SeedC08 (CoreAction)

namespace C08Tr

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

end C08Tr

theorem Conjectures.Bsd.ClosureC08CoreTrTrV2 : (∀ {W : Conjectures.Bsd.SeedC03.Coh} {G : Conjectures.Bsd.SeedC07.QGroup} (Φ : Conjectures.Bsd.SeedC08.CoreAction W G) [Φ.Basic] {A : W.C.Ob} {X : W.G.Cut}, Φ.Core A X → ∀ (z u : Conjectures.Bsd.SeedC07.Z G), Φ.tr A (Φ.tr A X z) u = Φ.tr A X (z * u)) := by
  intro W G Φ hB A X hX z u
  have hx := C08Tr.tr_spec (Φ := Φ) hX
  let y : Z G → W.G.Cut := fun w => Φ.tr A X (z * w)
  have hyO : Φ.Orbit A y := by
    have hs := Conjectures.Bsd.SeedC08.CoreAction.Basic.shift hx.1 z
    simpa [y] using hs
  have hy1 : y 1 = Φ.tr A X z := by
    simp [y]
  have hcore : Φ.Core A (Φ.tr A X z) := ⟨⟨y, hyO, hy1⟩⟩
  have htr := C08Tr.tr_spec (Φ := Φ) hcore
  have heq : y = Φ.tr A (Φ.tr A X z) :=
    C08Tr.orbit_ext hyO htr.1 (hy1.trans htr.2.symm)
  have hu := congrFun heq u
  rw [← hu]
