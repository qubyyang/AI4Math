import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

noncomputable section

open Conjectures.Bsd.SeedC03 (Coh Sheet)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 (QGroup Z)
open Conjectures.Bsd.SeedC08 (CoreAction)

namespace C08Le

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

end C08Le

theorem Conjectures.Bsd.ClosureC08OrbitLeIffV2 : (∀ {W : Conjectures.Bsd.SeedC03.Coh} {G : Conjectures.Bsd.SeedC07.QGroup} (Φ : Conjectures.Bsd.SeedC08.CoreAction W G) [Φ.Basic] {A : W.C.Ob} {x y : Conjectures.Bsd.SeedC07.Z G → W.G.Cut} {z : Conjectures.Bsd.SeedC07.Z G}, Φ.Orbit A x → Φ.Orbit A y → (x z ≤ y z ↔ x 1 ≤ y 1)) := by
  intro W G Φ hB A x y z hx hy
  constructor
  · intro hle
    have hxs : Φ.Orbit A (fun w => x (z * w)) :=
      Conjectures.Bsd.SeedC08.CoreAction.Basic.shift hx z
    have hys : Φ.Orbit A (fun w => y (z * w)) :=
      Conjectures.Bsd.SeedC08.CoreAction.Basic.shift hy z
    have h1 : (fun w => x (z * w)) 1 ≤ (fun w => y (z * w)) 1 := by
      simpa using hle
    have hall := C08Le.orbit_le_of_one_le hxs hys h1 (z⁻¹)
    simpa only [mul_inv_cancel] using hall
  · intro hle
    exact C08Le.orbit_le_of_one_le hx hy hle z
