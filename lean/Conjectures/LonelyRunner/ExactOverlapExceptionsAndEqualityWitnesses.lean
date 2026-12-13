import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

open scoped BigOperators
open Finset

namespace ExactOverlapCertificate

def f : ℕ → ℤ := fun n => (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)
def J : ℕ → ℕ → ℚ := fun x y =>
    let a := min x y / Nat.gcd x y
    let b := max x y / Nat.gcd x y
    ((4 : ℚ)*a*b + f (a+b) - f (b-a)) / (400 * (a : ℚ) * b)
def hit : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c h =>
    ∃ j ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      (c : ℤ) ∣ (h : ℤ)*a + j*b ∨ (c : ℤ) ∣ (h : ℤ)*b + j*a
instance hitDecidable (a b c h : ℕ) : Decidable (hit a b c h) := by
  unfold hit
  infer_instance

def rad : ℕ → ℕ → ℕ → ℕ := fun a b c =>
    (((Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c)).min).untopD 0
def prim : ℕ → ℕ → ℕ → Prop := fun a b c =>
    0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1
instance primDecidable (a b c : ℕ) : Decidable (prim a b c) := by
  unfold prim
  infer_instance

def gc : ℕ → ℕ → ℚ := fun x y =>
    let d := Nat.gcd x y
    J x y * (↑((d+9)/10) : ℚ) / d
def U₀ : ℕ → ℕ → ℕ → ℚ := fun a b c => min (gc a b) (min (gc a c) (gc b c))
def top : ℕ → ℕ → ℕ → ℚ := fun a b c =>
    max (J a b + J a c) (max (J a b + J b c) (J a c + J b c))
def mx : ℕ → ℕ → ℕ → ℕ := fun a b c =>
    max (Nat.gcd a b) (max (Nat.gcd a c) (Nat.gcd b c))
def L : ℕ → ℕ → ℚ := fun c h =>
    (↑((h+4)/5 * ((c+10*h-1)/(10*h))) : ℚ) / (10*(c : ℚ))
def U : ℕ → ℕ → ℕ → ℚ := fun a b c =>
    let u := U₀ a b c
    let v := if a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b then min u (1/(10*(c : ℚ))) else u
    if a + b ≠ c ∧ mx a b c ≤ 2 then min v (L c (rad a b c)) else v
def cand : ℕ → ℕ → ℕ → Prop := fun a b c =>
    prim a b c ∧ a+b ≠ c ∧ top a b c - U a b c < 7/500
instance candDecidable (a b c : ℕ) : Decidable (cand a b c) := by
  unfold cand
  infer_instance

def table : Finset (ℕ × ℕ × ℕ) → Prop := fun E =>
    E.card = 1196 ∧ ∀ a b c, ((a,b,c) ∈ E ↔ c ≤ 90 ∧ cand a b c)
def ok : Finset (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Prop := fun E a b c =>
    let g := Nat.gcd (Nat.gcd a b) c
    a+b = c ∨ (a/g,b/g,c/g) ∈ E
def legal : Finset (ℕ × ℕ × ℕ) → ℕ → Finset ℕ → Prop := fun E k T =>
    T.card = k ∧ (∀ v ∈ T, 0 < v) ∧ T.gcd id = 1 ∧
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → ok E a b c
def exactLen : Finset ℕ → ℚ := fun D =>
    let c := D.sup id
    let w : ℕ → ℕ → ℚ := fun k v =>
      ((20 : ℤ) * (((↑(c/2) : ℤ) - (v : ℤ)*k) % (c : ℤ) - ↑(c/2)) : ℤ)
    (∑ k ∈ Finset.range c,
      let lo := ((D.image (fun v => (w k v - c) / (v : ℚ))).max).unbotD 0
      let hi := ((D.image (fun v => (w k v + c) / (v : ℚ))).min).untopD 0
      max 0 (hi-lo)) / (20 * (c : ℚ))
def exactGain : ℕ → ℕ → ℕ → ℚ := fun a b c =>
    top a b c - exactLen {a,b,c}
def exactSave : Finset ℕ → ℚ := fun T =>
    ∑ D ∈ T.powerset.filter (fun D => 2 ≤ D.card), ((-1 : ℚ)^D.card)*exactLen D

def rowCheck (q : ℕ × ℕ × ℕ) : Bool :=
  decide (q.2.2 ≤ 90 ∧ cand q.1 q.2.1 q.2.2)

def gainCheck (q : ℕ × ℕ × ℕ) : Bool :=
  decide (exactGain q.1 q.2.1 q.2.2 < 7 / 500)


/- The exception and family data and the least-pair classification argument are
   adapted from CoreForbiddenOverlap. The capped rows below are certified against
   the rational formulas of this theorem. -/

def checkedRow (keep : Bool) (q : ℕ × ℕ × ℕ) : Bool :=
  rowCheck q && (gainCheck q == keep)

def retained0 : List (ℕ × ℕ × ℕ) :=
  [(1, 8, 11), (1, 8, 13), (1, 9, 11), (1, 9, 13), (1, 9, 14), (1, 10, 13), (1, 11, 13), (1, 11, 14)]

private theorem retainedChecked0 : retained0.all (checkedRow true) = true := by
  decide +kernel

def retained1 : List (ℕ × ℕ × ℕ) :=
  [(1, 11, 15), (1, 11, 16), (1, 11, 17), (1, 11, 18), (1, 11, 19), (1, 12, 17), (1, 12, 19), (1, 12, 39)]

private theorem retainedChecked1 : retained1.all (checkedRow true) = true := by
  decide +kernel

def retained2 : List (ℕ × ℕ × ℕ) :=
  [(1, 13, 15), (1, 13, 16), (1, 13, 17), (1, 13, 18), (1, 13, 19), (1, 14, 16), (1, 14, 17), (1, 14, 18)]

private theorem retainedChecked2 : retained2.all (checkedRow true) = true := by
  decide +kernel

def retained3 : List (ℕ × ℕ × ℕ) :=
  [(1, 14, 19), (1, 15, 17), (1, 15, 19), (1, 15, 36), (1, 15, 39), (1, 16, 18), (1, 16, 19), (1, 17, 19)]

private theorem retainedChecked3 : retained3.all (checkedRow true) = true := by
  decide +kernel

def retained4 : List (ℕ × ℕ × ℕ) :=
  [(1, 18, 39), (1, 33, 35), (1, 35, 37), (1, 36, 38), (1, 37, 39), (1, 56, 58), (1, 57, 59), (2, 9, 13)]

private theorem retainedChecked4 : retained4.all (checkedRow true) = true := by
  decide +kernel

def retained5 : List (ℕ × ℕ × ℕ) :=
  [(2, 11, 15), (2, 11, 17), (2, 11, 19), (2, 13, 17), (2, 13, 19), (2, 13, 24), (2, 13, 28), (2, 15, 19)]

private theorem retainedChecked5 : retained5.all (checkedRow true) = true := by
  decide +kernel

def retained6 : List (ℕ × ℕ × ℕ) :=
  [(2, 15, 26), (2, 15, 28), (2, 15, 32), (2, 15, 36), (2, 17, 24), (2, 17, 26), (2, 17, 28), (2, 17, 30)]

private theorem retainedChecked6 : retained6.all (checkedRow true) = true := by
  decide +kernel

def retained7 : List (ℕ × ℕ × ℕ) :=
  [(2, 17, 32), (2, 17, 36), (2, 17, 38), (2, 19, 26), (2, 35, 39), (3, 8, 13), (3, 10, 11), (3, 11, 13)]

private theorem retainedChecked7 : retained7.all (checkedRow true) = true := by
  decide +kernel

def retained8 : List (ℕ × ℕ × ℕ) :=
  [(3, 11, 16), (3, 11, 17), (3, 11, 19), (3, 13, 14), (3, 13, 17), (3, 13, 19), (3, 14, 16), (3, 14, 19)]

private theorem retainedChecked8 : retained8.all (checkedRow true) = true := by
  decide +kernel

def retained9 : List (ℕ × ℕ × ℕ) :=
  [(3, 16, 17), (3, 17, 19), (4, 9, 11), (4, 11, 13), (4, 11, 17), (4, 11, 19), (4, 13, 15), (4, 15, 17)]

private theorem retainedChecked9 : retained9.all (checkedRow true) = true := by
  decide +kernel

def retained10 : List (ℕ × ℕ × ℕ) :=
  [(4, 15, 26), (4, 15, 48), (4, 17, 26), (5, 8, 9), (5, 8, 11), (5, 9, 11), (5, 9, 13), (5, 11, 12)]

private theorem retainedChecked10 : retained10.all (checkedRow true) = true := by
  decide +kernel

def retained11 : List (ℕ × ℕ × ℕ) :=
  [(5, 11, 13), (5, 11, 14), (5, 11, 17), (5, 11, 18), (5, 12, 13), (5, 12, 90), (5, 13, 14), (5, 13, 16)]

private theorem retainedChecked11 : retained11.all (checkedRow true) = true := by
  decide +kernel

def retained12 : List (ℕ × ℕ × ℕ) :=
  [(5, 13, 17), (5, 14, 16), (5, 14, 17), (5, 16, 17), (5, 17, 18), (6, 11, 13), (6, 13, 17), (6, 13, 28)]

private theorem retainedChecked12 : retained12.all (checkedRow true) = true := by
  decide +kernel

def retained13 : List (ℕ × ℕ × ℕ) :=
  [(7, 8, 9), (7, 8, 11), (7, 8, 13), (7, 9, 10), (7, 9, 11), (7, 9, 13), (7, 10, 11), (7, 10, 13)]

private theorem retainedChecked13 : retained13.all (checkedRow true) = true := by
  decide +kernel

def retained14 : List (ℕ × ℕ × ℕ) :=
  [(7, 11, 12), (7, 11, 13), (7, 11, 15), (7, 11, 16), (7, 11, 17), (7, 12, 13), (7, 12, 17), (7, 13, 15)]

private theorem retainedChecked14 : retained14.all (checkedRow true) = true := by
  decide +kernel

def retained15 : List (ℕ × ℕ × ℕ) :=
  [(7, 13, 16), (7, 13, 17), (7, 15, 16), (7, 15, 17), (8, 9, 11), (8, 9, 13), (8, 11, 13), (8, 11, 15)]

private theorem retainedChecked15 : retained15.all (checkedRow true) = true := by
  decide +kernel

def retained16 : List (ℕ × ℕ × ℕ) :=
  [(8, 11, 17), (8, 13, 15), (9, 10, 11), (9, 10, 13), (9, 11, 13), (9, 11, 14), (9, 11, 16), (9, 13, 14)]

private theorem retainedChecked16 : retained16.all (checkedRow true) = true := by
  decide +kernel

def retained17 : List (ℕ × ℕ × ℕ) :=
  [(10, 11, 13), (11, 12, 13)]

private theorem retainedChecked17 : retained17.all (checkedRow true) = true := by
  decide +kernel

def exceptions : List (ℕ × ℕ × ℕ) :=
  retained0 ++ retained1 ++ retained2 ++ retained3 ++ retained4 ++
  retained5 ++ retained6 ++ retained7 ++ retained8 ++ retained9 ++
  retained10 ++ retained11 ++ retained12 ++ retained13 ++ retained14 ++
  retained15 ++ retained16 ++ retained17

theorem retainedChecked : exceptions.all (checkedRow true) = true := by
  simp only [exceptions, List.all_append, Bool.true_and,
    retainedChecked0, retainedChecked1, retainedChecked2, retainedChecked3, retainedChecked4, retainedChecked5,
    retainedChecked6, retainedChecked7, retainedChecked8, retainedChecked9, retainedChecked10, retainedChecked11,
    retainedChecked12, retainedChecked13, retainedChecked14, retainedChecked15, retainedChecked16, retainedChecked17]

def rejected0 : List (ℕ × ℕ × ℕ) :=
  [(1, 20, 31), (1, 29, 31), (1, 31, 33), (1, 31, 34), (1, 32, 35), (1, 33, 76), (1, 34, 37), (1, 34, 77)]

private theorem rejectedChecked0 : rejected0.all (checkedRow false) = true := by
  decide +kernel

def rejected1 : List (ℕ × ℕ × ℕ) :=
  [(1, 34, 79), (1, 35, 38), (1, 36, 79), (1, 38, 77), (1, 39, 76), (1, 39, 77), (1, 39, 79), (1, 55, 57)]

private theorem rejectedChecked1 : rejected1.all (checkedRow false) = true := by
  decide +kernel

def rejected2 : List (ℕ × ℕ × ℕ) :=
  [(1, 55, 76), (1, 55, 78), (1, 56, 78), (1, 56, 79), (1, 57, 79), (2, 11, 31), (2, 11, 35), (2, 11, 37)]

private theorem rejectedChecked2 : rejected2.all (checkedRow false) = true := by
  decide +kernel

def rejected3 : List (ℕ × ℕ × ℕ) :=
  [(2, 11, 39), (2, 13, 33), (2, 13, 35), (2, 13, 37), (2, 13, 77), (2, 24, 37), (2, 33, 37), (2, 37, 41)]

private theorem rejectedChecked3 : rejected3.all (checkedRow false) = true := by
  decide +kernel

def rejected4 : List (ℕ × ℕ × ℕ) :=
  [(2, 57, 77), (3, 11, 25), (3, 11, 28), (3, 11, 31), (3, 11, 76), (3, 13, 29), (3, 13, 32), (3, 13, 35)]

private theorem rejectedChecked4 : rejected4.all (checkedRow false) = true := by
  decide +kernel

def rejected5 : List (ℕ × ℕ × ℕ) :=
  [(3, 14, 31), (3, 14, 34), (3, 14, 37), (3, 16, 35), (3, 16, 38), (3, 17, 31), (3, 17, 37), (3, 19, 25)]

private theorem rejectedChecked5 : rejected5.all (checkedRow false) = true := by
  decide +kernel

def rejected6 : List (ℕ × ℕ × ℕ) :=
  [(3, 19, 32), (3, 19, 35), (3, 19, 37), (3, 19, 41), (3, 19, 77), (3, 20, 31), (3, 29, 31), (3, 31, 32)]

private theorem rejectedChecked6 : rejected6.all (checkedRow false) = true := by
  decide +kernel

def rejected7 : List (ℕ × ℕ × ℕ) :=
  [(3, 31, 61), (3, 32, 61), (3, 34, 35), (3, 35, 37), (3, 35, 41), (3, 37, 38), (3, 37, 77), (3, 38, 77)]

private theorem rejectedChecked7 : rejected7.all (checkedRow false) = true := by
  decide +kernel

def rejected8 : List (ℕ × ℕ × ℕ) :=
  [(3, 55, 61), (3, 55, 76), (4, 11, 37), (4, 13, 21), (4, 13, 31), (4, 13, 35), (4, 13, 37), (4, 15, 37)]

private theorem rejectedChecked8 : rejected8.all (checkedRow false) = true := by
  decide +kernel

def rejected9 : List (ℕ × ℕ × ℕ) :=
  [(4, 17, 61), (4, 19, 21), (4, 19, 27), (4, 19, 31), (4, 21, 23), (4, 29, 31), (4, 31, 33), (4, 33, 35)]

private theorem rejectedChecked9 : rejected9.all (checkedRow false) = true := by
  decide +kernel

def rejected10 : List (ℕ × ℕ × ℕ) :=
  [(4, 33, 41), (4, 35, 37), (4, 35, 43), (4, 37, 61), (4, 39, 41), (4, 53, 61), (4, 55, 57), (4, 59, 61)]

private theorem rejectedChecked10 : rejected10.all (checkedRow false) = true := by
  decide +kernel

def rejected11 : List (ℕ × ℕ × ℕ) :=
  [(4, 79, 81), (5, 8, 21), (5, 9, 23), (5, 11, 21), (5, 11, 27), (5, 11, 32), (5, 11, 37), (5, 11, 61)]

private theorem rejectedChecked11 : rejected11.all (checkedRow false) = true := by
  decide +kernel

def rejected12 : List (ℕ × ℕ × ℕ) :=
  [(5, 12, 29), (5, 12, 31), (5, 12, 34), (5, 13, 21), (5, 13, 23), (5, 13, 31), (5, 13, 34), (5, 13, 36)]

private theorem rejectedChecked12 : rejected12.all (checkedRow false) = true := by
  decide +kernel

def rejected13 : List (ℕ × ℕ × ℕ) :=
  [(5, 14, 23), (5, 14, 32), (5, 14, 33), (5, 16, 27), (5, 16, 31), (5, 16, 33), (5, 17, 24), (5, 17, 27)]

private theorem rejectedChecked13 : rejected13.all (checkedRow false) = true := by
  decide +kernel

def rejected14 : List (ℕ × ℕ × ℕ) :=
  [(5, 17, 29), (5, 17, 32), (5, 17, 33), (5, 17, 36), (5, 17, 44), (5, 18, 31), (5, 18, 41), (5, 19, 28)]

private theorem rejectedChecked14 : rejected14.all (checkedRow false) = true := by
  decide +kernel

def rejected15 : List (ℕ × ℕ × ℕ) :=
  [(5, 19, 29), (5, 19, 31), (5, 19, 33), (5, 19, 34), (5, 19, 43), (5, 31, 41), (5, 31, 52), (5, 31, 61)]

private theorem rejectedChecked15 : rejected15.all (checkedRow false) = true := by
  decide +kernel

def rejected16 : List (ℕ × ℕ × ℕ) :=
  [(5, 33, 43), (5, 33, 56), (5, 33, 61), (5, 38, 81), (5, 39, 62), (5, 51, 61), (5, 71, 81), (6, 11, 23)]

private theorem rejectedChecked16 : rejected16.all (checkedRow false) = true := by
  decide +kernel

def rejected17 : List (ℕ × ℕ × ℕ) :=
  [(6, 13, 25), (6, 13, 31), (6, 17, 29), (6, 17, 35), (6, 19, 31), (6, 29, 31), (6, 29, 41), (6, 31, 43)]

private theorem rejectedChecked17 : rejected17.all (checkedRow false) = true := by
  decide +kernel

def rejected18 : List (ℕ × ℕ × ℕ) :=
  [(6, 49, 61), (7, 9, 23), (7, 9, 25), (7, 10, 27), (7, 10, 31), (7, 11, 25), (7, 11, 29), (7, 11, 32)]

private theorem rejectedChecked18 : rejected18.all (checkedRow false) = true := by
  decide +kernel

def rejected19 : List (ℕ × ℕ × ℕ) :=
  [(7, 11, 64), (7, 12, 31), (7, 13, 27), (7, 13, 32), (7, 13, 33), (7, 13, 34), (7, 13, 64), (7, 15, 23)]

private theorem rejectedChecked19 : rejected19.all (checkedRow false) = true := by
  decide +kernel

def rejected20 : List (ℕ × ℕ × ℕ) :=
  [(7, 15, 29), (7, 15, 31), (7, 15, 44), (7, 15, 62), (7, 16, 25), (7, 16, 31), (7, 16, 61), (7, 17, 27)]

private theorem rejectedChecked20 : rejected20.all (checkedRow false) = true := by
  decide +kernel

def rejected21 : List (ℕ × ℕ × ℕ) :=
  [(7, 17, 31), (7, 17, 41), (7, 18, 29), (7, 18, 43), (7, 19, 24), (7, 19, 31), (7, 19, 32), (7, 19, 33)]

private theorem rejectedChecked21 : rejected21.all (checkedRow false) = true := by
  decide +kernel

def rejected22 : List (ℕ × ℕ × ℕ) :=
  [(7, 19, 45), (7, 19, 61), (7, 20, 33), (7, 24, 41), (7, 27, 41), (7, 29, 43), (7, 29, 44), (7, 31, 45)]

private theorem rejectedChecked22 : rejected22.all (checkedRow false) = true := by
  decide +kernel

def rejected23 : List (ℕ × ℕ × ℕ) :=
  [(7, 33, 52), (7, 34, 61), (7, 37, 51), (7, 37, 81), (7, 39, 64), (7, 45, 61), (7, 52, 61), (7, 53, 64)]

private theorem rejectedChecked23 : rejected23.all (checkedRow false) = true := by
  decide +kernel

def rejected24 : List (ℕ × ℕ × ℕ) :=
  [(7, 57, 62), (8, 9, 25), (8, 11, 27), (8, 13, 29), (8, 13, 31), (8, 13, 61), (8, 15, 31), (8, 17, 21)]

private theorem rejectedChecked24 : rejected24.all (checkedRow false) = true := by
  decide +kernel

def rejected25 : List (ℕ × ℕ × ℕ) :=
  [(8, 17, 33), (8, 17, 63), (8, 17, 65), (8, 19, 23), (8, 19, 31), (8, 19, 33), (8, 19, 61), (8, 21, 25)]

private theorem rejectedChecked25 : rejected25.all (checkedRow false) = true := by
  decide +kernel

def rejected26 : List (ℕ × ℕ × ℕ) :=
  [(8, 23, 27), (8, 25, 29), (8, 25, 41), (8, 27, 43), (8, 29, 45), (8, 31, 47), (8, 35, 51), (8, 37, 41)]

private theorem rejectedChecked26 : rejected26.all (checkedRow false) = true := by
  decide +kernel

def rejected27 : List (ℕ × ℕ × ℕ) :=
  [(8, 37, 63), (8, 39, 43), (8, 41, 45), (8, 45, 61), (8, 57, 61), (8, 59, 63), (8, 77, 81), (9, 10, 29)]

private theorem rejectedChecked27 : rejected27.all (checkedRow false) = true := by
  decide +kernel

def rejected28 : List (ℕ × ℕ × ℕ) :=
  [(9, 11, 29), (9, 11, 31), (9, 11, 65), (9, 13, 31), (9, 13, 44), (9, 13, 67), (9, 16, 23), (9, 16, 41)]

private theorem rejectedChecked28 : rejected28.all (checkedRow false) = true := by
  decide +kernel

def rejected29 : List (ℕ × ℕ × ℕ) :=
  [(9, 17, 25), (9, 17, 43), (9, 19, 29), (9, 19, 47), (9, 20, 31), (9, 23, 28), (9, 23, 41), (9, 23, 61)]

private theorem rejectedChecked29 : rejected29.all (checkedRow false) = true := by
  decide +kernel

def rejected30 : List (ℕ × ℕ × ℕ) :=
  [(9, 25, 31), (9, 25, 32), (9, 25, 41), (9, 25, 43), (9, 25, 62), (9, 26, 43), (9, 26, 61), (9, 28, 31)]

private theorem rejectedChecked30 : rejected30.all (checkedRow false) = true := by
  decide +kernel

def rejected31 : List (ℕ × ℕ × ℕ) :=
  [(9, 29, 31), (9, 29, 61), (9, 29, 62), (9, 31, 34), (9, 31, 44), (9, 31, 65), (9, 32, 61), (9, 34, 65)]

private theorem rejectedChecked31 : rejected31.all (checkedRow false) = true := by
  decide +kernel

def rejected32 : List (ℕ × ℕ × ℕ) :=
  [(9, 35, 61), (9, 35, 64), (9, 37, 62), (9, 37, 65), (9, 37, 83), (9, 38, 61), (9, 41, 64), (9, 43, 61)]

private theorem rejectedChecked32 : rejected32.all (checkedRow false) = true := by
  decide +kernel

def rejected33 : List (ℕ × ℕ × ℕ) :=
  [(9, 59, 64), (10, 11, 31), (10, 17, 31), (10, 21, 41), (10, 23, 43), (10, 27, 47), (10, 29, 49), (10, 37, 63)]

private theorem rejectedChecked33 : rejected33.all (checkedRow false) = true := by
  decide +kernel

def rejected34 : List (ℕ × ℕ × ℕ) :=
  [(10, 39, 61), (10, 41, 61), (10, 41, 63), (10, 43, 63), (10, 47, 63), (10, 49, 61), (10, 61, 81), (11, 15, 41)]

private theorem rejectedChecked34 : rejected34.all (checkedRow false) = true := by
  decide +kernel

def rejected35 : List (ℕ × ℕ × ℕ) :=
  [(11, 16, 21), (11, 16, 43), (11, 16, 63), (11, 17, 23), (11, 17, 31), (11, 17, 45), (11, 18, 25), (11, 18, 47)]

private theorem rejectedChecked35 : rejected35.all (checkedRow false) = true := by
  decide +kernel

def rejected36 : List (ℕ × ℕ × ℕ) :=
  [(11, 19, 27), (11, 19, 41), (11, 19, 49), (11, 20, 21), (11, 20, 29), (11, 20, 63), (11, 21, 31), (11, 21, 43)]

private theorem rejectedChecked36 : rejected36.all (checkedRow false) = true := by
  decide +kernel

def rejected37 : List (ℕ × ℕ × ℕ) :=
  [(11, 21, 64), (11, 23, 24), (11, 23, 45), (11, 25, 28), (11, 25, 32), (11, 25, 47), (11, 25, 61), (11, 26, 41)]

private theorem rejectedChecked37 : rejected37.all (checkedRow false) = true := by
  decide +kernel

def rejected38 : List (ℕ × ℕ × ℕ) :=
  [(11, 26, 63), (11, 27, 32), (11, 27, 43), (11, 27, 49), (11, 27, 65), (11, 28, 31), (11, 28, 45), (11, 29, 31)]

private theorem rejectedChecked38 : rejected38.all (checkedRow false) = true := by
  decide +kernel

def rejected39 : List (ℕ × ℕ × ℕ) :=
  [(11, 29, 47), (11, 30, 31), (11, 30, 49), (11, 35, 48), (11, 35, 81), (11, 36, 61), (11, 37, 63), (11, 38, 65)]

private theorem rejectedChecked39 : rejected39.all (checkedRow false) = true := by
  decide +kernel

def rejected40 : List (ℕ × ℕ × ℕ) :=
  [(11, 39, 61), (11, 41, 63), (11, 43, 63), (11, 43, 64), (11, 43, 65), (11, 45, 67), (11, 46, 81), (11, 47, 63)]

private theorem rejectedChecked40 : rejected40.all (checkedRow false) = true := by
  decide +kernel

def rejected41 : List (ℕ × ℕ × ℕ) :=
  [(11, 47, 83), (11, 49, 61), (11, 56, 61), (11, 56, 65), (11, 57, 64), (11, 58, 63), (11, 59, 62), (11, 59, 81)]

private theorem rejectedChecked41 : rejected41.all (checkedRow false) = true := by
  decide +kernel

def rejected42 : List (ℕ × ℕ × ℕ) :=
  [(11, 60, 61), (11, 61, 62), (11, 61, 83), (11, 62, 63), (11, 63, 64), (11, 64, 65), (11, 65, 67), (12, 17, 23)]

private theorem rejectedChecked42 : rejected42.all (checkedRow false) = true := by
  decide +kernel

def rejected43 : List (ℕ × ℕ × ℕ) :=
  [(12, 17, 41), (12, 19, 25), (12, 19, 43), (12, 23, 29), (12, 23, 31), (12, 23, 47), (12, 25, 31), (12, 25, 49)]

private theorem rejectedChecked43 : rejected43.all (checkedRow false) = true := by
  decide +kernel

def rejected44 : List (ℕ × ℕ × ℕ) :=
  [(12, 35, 41), (12, 37, 43), (12, 37, 61), (12, 41, 47), (12, 41, 65), (12, 43, 49), (12, 43, 67), (12, 55, 61)]

private theorem rejectedChecked44 : rejected44.all (checkedRow false) = true := by
  decide +kernel

def rejected45 : List (ℕ × ℕ × ℕ) :=
  [(12, 59, 61), (12, 59, 65), (12, 59, 83), (12, 65, 67), (13, 14, 41), (13, 15, 41), (13, 15, 43), (13, 16, 21)]

private theorem rejectedChecked45 : rejected45.all (checkedRow false) = true := by
  decide +kernel

def rejected46 : List (ℕ × ℕ × ℕ) :=
  [(13, 16, 45), (13, 17, 21), (13, 17, 43), (13, 17, 47), (13, 17, 61), (13, 17, 63), (13, 18, 23), (13, 19, 25)]

private theorem rejectedChecked46 : rejected46.all (checkedRow false) = true := by
  decide +kernel

def rejected47 : List (ℕ × ℕ × ℕ) :=
  [(13, 19, 31), (13, 19, 45), (13, 19, 62), (13, 19, 64), (13, 20, 23), (13, 20, 27), (13, 21, 29), (13, 21, 47)]

private theorem rejectedChecked47 : rejected47.all (checkedRow false) = true := by
  decide +kernel

def rejected48 : List (ℕ × ℕ × ℕ) :=
  [(13, 21, 61), (13, 22, 31), (13, 22, 67), (13, 23, 24), (13, 23, 31), (13, 23, 49), (13, 24, 25), (13, 24, 61)]

private theorem rejectedChecked48 : rejected48.all (checkedRow false) = true := by
  decide +kernel

def rejected49 : List (ℕ × ℕ × ℕ) :=
  [(13, 25, 31), (13, 25, 32), (13, 25, 63), (13, 27, 28), (13, 27, 31), (13, 27, 41), (13, 27, 62), (13, 27, 67)]

private theorem rejectedChecked49 : rejected49.all (checkedRow false) = true := by
  decide +kernel

def rejected50 : List (ℕ × ℕ × ℕ) :=
  [(13, 28, 43), (13, 29, 45), (13, 29, 67), (13, 29, 84), (13, 30, 47), (13, 31, 49), (13, 35, 44), (13, 35, 61)]

private theorem rejectedChecked50 : rejected50.all (checkedRow false) = true := by
  decide +kernel

def rejected51 : List (ℕ × ℕ × ℕ) :=
  [(13, 35, 62), (13, 37, 48), (13, 37, 61), (13, 37, 63), (13, 38, 63), (13, 40, 61), (13, 41, 67), (13, 43, 62)]

private theorem rejectedChecked51 : rejected51.all (checkedRow false) = true := by
  decide +kernel

def rejected52 : List (ℕ × ℕ × ℕ) :=
  [(13, 44, 61), (13, 45, 64), (13, 45, 67), (13, 46, 63), (13, 47, 63), (13, 47, 81), (13, 48, 83), (13, 49, 64)]

private theorem rejectedChecked52 : rejected52.all (checkedRow false) = true := by
  decide +kernel

def rejected53 : List (ℕ × ℕ × ℕ) :=
  [(13, 53, 61), (13, 57, 64), (13, 58, 63), (13, 59, 63), (14, 15, 43), (14, 17, 45), (14, 19, 47), (14, 19, 65)]

private theorem rejectedChecked53 : rejected53.all (checkedRow false) = true := by
  decide +kernel

def rejected54 : List (ℕ × ℕ × ℕ) :=
  [(14, 23, 61), (14, 29, 61), (14, 33, 61), (14, 41, 65), (14, 43, 61), (14, 47, 67), (15, 16, 23), (15, 19, 23)]

private theorem rejectedChecked54 : rejected54.all (checkedRow false) = true := by
  decide +kernel

def rejected55 : List (ℕ × ℕ × ℕ) :=
  [(15, 22, 29), (15, 23, 31), (15, 23, 61), (15, 23, 67), (15, 26, 31), (15, 26, 67), (15, 28, 29), (15, 28, 41)]

private theorem rejectedChecked55 : rejected55.all (checkedRow false) = true := by
  decide +kernel

def rejected56 : List (ℕ × ℕ × ℕ) :=
  [(15, 28, 61), (15, 29, 43), (15, 29, 61), (15, 31, 47), (15, 31, 61), (15, 32, 61), (15, 37, 44), (15, 37, 64)]

private theorem rejectedChecked56 : rejected56.all (checkedRow false) = true := by
  decide +kernel

def rejected57 : List (ℕ × ℕ × ℕ) :=
  [(15, 38, 61), (15, 41, 62), (15, 41, 67), (15, 43, 61), (15, 44, 67), (15, 46, 67), (15, 47, 64), (15, 49, 67)]

private theorem rejectedChecked57 : rejected57.all (checkedRow false) = true := by
  decide +kernel

def rejected58 : List (ℕ × ℕ × ℕ) :=
  [(15, 49, 83), (16, 17, 25), (16, 19, 27), (16, 21, 29), (16, 21, 31), (16, 21, 67), (16, 23, 31), (16, 23, 61)]

private theorem rejectedChecked58 : rejected58.all (checkedRow false) = true := by
  decide +kernel

def rejected59 : List (ℕ × ℕ × ℕ) :=
  [(16, 25, 33), (16, 29, 61), (16, 29, 63), (16, 29, 67), (16, 31, 63), (16, 31, 65), (16, 33, 41), (16, 35, 43)]

private theorem rejectedChecked59 : rejected59.all (checkedRow false) = true := by
  decide +kernel

def rejected60 : List (ℕ × ℕ × ℕ) :=
  [(16, 35, 61), (16, 37, 45), (16, 39, 47), (16, 41, 49), (16, 49, 81), (16, 53, 61), (16, 53, 63), (16, 55, 63)]

private theorem rejectedChecked60 : rejected60.all (checkedRow false) = true := by
  decide +kernel

def rejected61 : List (ℕ × ℕ × ℕ) :=
  [(16, 73, 81), (17, 19, 21), (17, 19, 24), (17, 19, 63), (17, 19, 64), (17, 20, 23), (17, 20, 27), (17, 20, 31)]

private theorem rejectedChecked61 : rejected61.all (checkedRow false) = true := by
  decide +kernel

def rejected62 : List (ℕ × ℕ × ℕ) :=
  [(17, 20, 61), (17, 21, 25), (17, 21, 31), (17, 21, 62), (17, 22, 27), (17, 22, 61), (17, 23, 29), (17, 23, 63)]

private theorem rejectedChecked62 : rejected62.all (checkedRow false) = true := by
  decide +kernel

def rejected63 : List (ℕ × ℕ × ℕ) :=
  [(17, 24, 29), (17, 24, 31), (17, 24, 65), (17, 25, 28), (17, 25, 33), (17, 27, 32), (17, 27, 61), (17, 28, 31)]

private theorem rejectedChecked63 : rejected63.all (checkedRow false) = true := by
  decide +kernel

def rejected64 : List (ℕ × ℕ × ℕ) :=
  [(17, 28, 33), (17, 28, 65), (17, 29, 41), (17, 29, 63), (17, 30, 31), (17, 30, 43), (17, 31, 32), (17, 31, 45)]

private theorem rejectedChecked64 : rejected64.all (checkedRow false) = true := by
  decide +kernel

def rejected65 : List (ℕ × ℕ × ℕ) :=
  [(17, 31, 65), (17, 32, 47), (17, 32, 81), (17, 39, 44), (17, 39, 61), (17, 40, 63), (17, 41, 48), (17, 41, 61)]

private theorem rejectedChecked65 : rejected65.all (checkedRow false) = true := by
  decide +kernel

def rejected66 : List (ℕ × ℕ × ℕ) :=
  [(17, 41, 62), (17, 41, 65), (17, 42, 67), (17, 44, 63), (17, 45, 64), (17, 47, 81), (17, 48, 61), (17, 49, 64)]

private theorem rejectedChecked66 : rejected66.all (checkedRow false) = true := by
  decide +kernel

def rejected67 : List (ℕ × ℕ × ℕ) :=
  [(17, 49, 81), (17, 49, 83), (17, 50, 63), (17, 50, 83), (17, 55, 63), (17, 57, 61), (17, 59, 64), (17, 61, 62)]

private theorem rejectedChecked67 : rejected67.all (checkedRow false) = true := by
  decide +kernel

def rejected68 : List (ℕ × ℕ × ℕ) :=
  [(17, 61, 63), (17, 64, 67), (18, 19, 31), (18, 23, 31), (18, 25, 31), (18, 25, 61), (18, 29, 65), (18, 41, 67)]

private theorem rejectedChecked68 : rejected68.all (checkedRow false) = true := by
  decide +kernel

def rejected69 : List (ℕ × ℕ × ℕ) :=
  [(18, 43, 65), (18, 47, 61), (18, 47, 83), (19, 20, 21), (19, 20, 29), (19, 20, 63), (19, 21, 23), (19, 21, 61)]

private theorem rejectedChecked69 : rejected69.all (checkedRow false) = true := by
  decide +kernel

def rejected70 : List (ℕ × ℕ × ℕ) :=
  [(19, 22, 25), (19, 22, 63), (19, 23, 27), (19, 23, 28), (19, 23, 31), (19, 23, 61), (19, 23, 62), (19, 23, 65)]

private theorem rejectedChecked70 : rejected70.all (checkedRow false) = true := by
  decide +kernel

def rejected71 : List (ℕ × ℕ × ℕ) :=
  [(19, 24, 29), (19, 24, 31), (19, 25, 31), (19, 25, 32), (19, 25, 33), (19, 25, 63), (19, 25, 64), (19, 26, 31)]

private theorem rejectedChecked71 : rejected71.all (checkedRow false) = true := by
  decide +kernel

def rejected72 : List (ℕ × ℕ × ℕ) :=
  [(19, 26, 33), (19, 26, 61), (19, 27, 31), (19, 27, 65), (19, 28, 33), (19, 29, 32), (19, 30, 41), (19, 31, 43)]

private theorem rejectedChecked72 : rejected72.all (checkedRow false) = true := by
  decide +kernel

def rejected73 : List (ℕ × ℕ × ℕ) :=
  [(19, 31, 81), (19, 32, 45), (19, 32, 83), (19, 33, 47), (19, 34, 49), (19, 35, 61), (19, 39, 62), (19, 39, 64)]

private theorem rejectedChecked73 : rejected73.all (checkedRow false) = true := by
  decide +kernel

def rejected74 : List (ℕ × ℕ × ℕ) :=
  [(19, 40, 61), (19, 41, 44), (19, 41, 63), (19, 42, 65), (19, 43, 48), (19, 43, 63), (19, 43, 81), (19, 45, 83)]

private theorem rejectedChecked74 : rejected74.all (checkedRow false) = true := by
  decide +kernel

def rejected75 : List (ℕ × ℕ × ℕ) :=
  [(19, 46, 63), (19, 47, 64), (19, 49, 62), (19, 49, 65), (19, 50, 81), (19, 51, 64), (19, 51, 65), (19, 51, 83)]

private theorem rejectedChecked75 : rejected75.all (checkedRow false) = true := by
  decide +kernel

def rejected76 : List (ℕ × ℕ × ℕ) :=
  [(19, 53, 61), (19, 54, 61), (19, 59, 63), (19, 62, 63), (20, 21, 31), (20, 21, 61), (20, 23, 33), (20, 23, 63)]

private theorem rejectedChecked76 : rejected76.all (checkedRow false) = true := by
  decide +kernel

def rejected77 : List (ℕ × ℕ × ℕ) :=
  [(20, 29, 31), (20, 31, 41), (20, 31, 63), (20, 33, 43), (20, 37, 47), (20, 37, 61), (20, 39, 49), (20, 41, 81)]

private theorem rejectedChecked77 : rejected77.all (checkedRow false) = true := by
  decide +kernel

def rejected78 : List (ℕ × ℕ × ℕ) :=
  [(20, 51, 61), (20, 53, 63), (20, 59, 61), (20, 61, 63), (20, 71, 81), (20, 73, 83), (21, 22, 23), (21, 23, 25)]

private theorem rejectedChecked78 : rejected78.all (checkedRow false) = true := by
  decide +kernel

def rejected79 : List (ℕ × ℕ × ℕ) :=
  [(21, 25, 29), (21, 25, 32), (21, 25, 64), (21, 26, 31), (21, 29, 65), (21, 31, 32), (21, 31, 41), (21, 31, 64)]

private theorem rejectedChecked79 : rejected79.all (checkedRow false) = true := by
  decide +kernel

def rejected80 : List (ℕ × ℕ × ℕ) :=
  [(21, 32, 43), (21, 34, 47), (21, 34, 61), (21, 40, 41), (21, 41, 61), (21, 43, 44), (21, 43, 65), (21, 47, 62)]

private theorem rejectedChecked80 : rejected80.all (checkedRow false) = true := by
  decide +kernel

def rejected81 : List (ℕ × ℕ × ℕ) :=
  [(21, 53, 64), (21, 61, 65), (22, 25, 31), (22, 27, 31), (22, 29, 31), (22, 31, 63), (22, 37, 61), (22, 37, 81)]

private theorem rejectedChecked81 : rejected81.all (checkedRow false) = true := by
  decide +kernel

def rejected82 : List (ℕ × ℕ × ℕ) :=
  [(22, 47, 65), (22, 51, 61), (22, 53, 63), (22, 59, 61), (22, 61, 63), (23, 24, 25), (23, 24, 31), (23, 25, 27)]

private theorem rejectedChecked82 : rejected82.all (checkedRow false) = true := by
  decide +kernel

def rejected83 : List (ℕ × ℕ × ℕ) :=
  [(23, 25, 32), (23, 26, 29), (23, 26, 31), (23, 27, 31), (23, 27, 32), (23, 28, 33), (23, 29, 32), (23, 29, 81)]

private theorem rejectedChecked83 : rejected83.all (checkedRow false) = true := by
  decide +kernel

def rejected84 : List (ℕ × ℕ × ℕ) :=
  [(23, 32, 33), (23, 32, 41), (23, 33, 43), (23, 34, 45), (23, 35, 47), (23, 35, 81), (23, 36, 41), (23, 36, 49)]

private theorem rejectedChecked84 : rejected84.all (checkedRow false) = true := by
  decide +kernel

def rejected85 : List (ℕ × ℕ × ℕ) :=
  [(23, 37, 64), (23, 38, 63), (23, 40, 43), (23, 41, 63), (23, 42, 61), (23, 43, 44), (23, 43, 62), (23, 44, 45)]

private theorem rejectedChecked85 : rejected85.all (checkedRow false) = true := by
  decide +kernel

def rejected86 : List (ℕ × ℕ × ℕ) :=
  [(23, 45, 61), (23, 47, 48), (23, 47, 61), (23, 52, 61), (23, 52, 81), (23, 55, 64), (23, 57, 62), (23, 57, 65)]

private theorem rejectedChecked86 : rejected86.all (checkedRow false) = true := by
  decide +kernel

def rejected87 : List (ℕ × ℕ × ℕ) :=
  [(23, 58, 65), (23, 59, 63), (23, 61, 64), (23, 62, 63), (24, 29, 41), (24, 31, 43), (24, 35, 47), (24, 37, 49)]

private theorem rejectedChecked87 : rejected87.all (checkedRow false) = true := by
  decide +kernel

def rejected88 : List (ℕ × ℕ × ℕ) :=
  [(24, 41, 61), (24, 49, 61), (24, 53, 65), (25, 26, 27), (25, 27, 29), (25, 27, 31), (25, 27, 62), (25, 28, 31)]

private theorem rejectedChecked88 : rejected88.all (checkedRow false) = true := by
  decide +kernel

def rejected89 : List (ℕ × ℕ × ℕ) :=
  [(25, 28, 61), (25, 28, 81), (25, 29, 31), (25, 29, 33), (25, 29, 63), (25, 31, 61), (25, 31, 81), (25, 32, 41)]

private theorem rejectedChecked89 : rejected89.all (checkedRow false) = true := by
  decide +kernel

def rejected90 : List (ℕ × ℕ × ℕ) :=
  [(25, 33, 41), (25, 33, 61), (25, 34, 43), (25, 34, 63), (25, 36, 43), (25, 36, 47), (25, 37, 49), (25, 41, 44)]

private theorem rejectedChecked90 : rejected90.all (checkedRow false) = true := by
  decide +kernel

def rejected91 : List (ℕ × ℕ × ℕ) :=
  [(25, 43, 61), (25, 44, 47), (25, 44, 63), (25, 47, 48), (25, 53, 62), (25, 53, 81), (25, 57, 64), (25, 61, 63)]

private theorem rejectedChecked91 : rejected91.all (checkedRow false) = true := by
  decide +kernel

def rejected92 : List (ℕ × ℕ × ℕ) :=
  [(26, 27, 61), (26, 29, 33), (26, 29, 63), (26, 29, 81), (26, 31, 63), (26, 45, 61), (26, 53, 63), (26, 55, 63)]

private theorem rejectedChecked92 : rejected92.all (checkedRow false) = true := by
  decide +kernel

def rejected93 : List (ℕ × ℕ × ℕ) :=
  [(27, 28, 29), (27, 28, 41), (27, 29, 31), (27, 32, 43), (27, 32, 65), (27, 34, 41), (27, 35, 43), (27, 35, 61)]

private theorem rejectedChecked93 : rejected93.all (checkedRow false) = true := by
  decide +kernel

def rejected94 : List (ℕ × ℕ × ℕ) :=
  [(27, 37, 47), (27, 37, 62), (27, 37, 65), (27, 38, 49), (27, 40, 47), (27, 40, 61), (27, 41, 64), (27, 44, 61)]

private theorem rejectedChecked94 : rejected94.all (checkedRow false) = true := by
  decide +kernel

def rejected95 : List (ℕ × ℕ × ℕ) :=
  [(27, 49, 62), (27, 49, 64), (27, 53, 61), (27, 55, 83), (27, 59, 64), (28, 29, 31), (28, 29, 43), (28, 31, 45)]

private theorem rejectedChecked95 : rejected95.all (checkedRow false) = true := by
  decide +kernel

def rejected96 : List (ℕ × ℕ × ℕ) :=
  [(28, 33, 47), (28, 47, 61), (28, 51, 65), (28, 67, 81), (29, 30, 31), (29, 31, 32), (29, 31, 33), (29, 32, 45)]

private theorem rejectedChecked96 : rejected96.all (checkedRow false) = true := by
  decide +kernel

def rejected97 : List (ℕ × ℕ × ℕ) :=
  [(29, 35, 41), (29, 36, 43), (29, 36, 47), (29, 37, 44), (29, 37, 45), (29, 37, 63), (29, 38, 47), (29, 38, 63)]

private theorem rejectedChecked97 : rejected97.all (checkedRow false) = true := by
  decide +kernel

def rejected98 : List (ℕ × ℕ × ℕ) :=
  [(29, 39, 49), (29, 40, 49), (29, 43, 48), (29, 44, 65), (29, 45, 61), (29, 46, 61), (29, 46, 63), (29, 47, 61)]

private theorem rejectedChecked98 : rejected98.all (checkedRow false) = true := by
  decide +kernel

def rejected99 : List (ℕ × ℕ × ℕ) :=
  [(29, 47, 63), (29, 47, 65), (29, 52, 61), (29, 53, 62), (29, 55, 64), (29, 55, 81), (29, 56, 83), (29, 59, 62)]

private theorem rejectedChecked99 : rejected99.all (checkedRow false) = true := by
  decide +kernel

def rejected100 : List (ℕ × ℕ × ℕ) :=
  [(29, 59, 63), (29, 59, 65), (29, 61, 64), (29, 63, 64), (31, 32, 47), (31, 35, 44), (31, 36, 41), (31, 36, 49)]

private theorem rejectedChecked100 : rejected100.all (checkedRow false) = true := by
  decide +kernel

def rejected101 : List (ℕ × ℕ × ℕ) :=
  [(31, 36, 61), (31, 37, 43), (31, 37, 63), (31, 38, 45), (31, 39, 47), (31, 40, 49), (31, 41, 48), (31, 41, 63)]

private theorem rejectedChecked101 : rejected101.all (checkedRow false) = true := by
  decide +kernel

def rejected102 : List (ℕ × ℕ × ℕ) :=
  [(31, 43, 63), (31, 43, 64), (31, 46, 61), (31, 47, 63), (31, 48, 65), (31, 49, 65), (31, 56, 61), (31, 56, 65)]

private theorem rejectedChecked102 : rejected102.all (checkedRow false) = true := by
  decide +kernel

def rejected103 : List (ℕ × ℕ × ℕ) :=
  [(31, 56, 81), (31, 57, 83), (31, 58, 61), (31, 58, 63), (31, 60, 61), (31, 61, 64), (31, 63, 64), (32, 33, 49)]

private theorem rejectedChecked103 : rejected103.all (checkedRow false) = true := by
  decide +kernel

def rejected104 : List (ℕ × ℕ × ℕ) :=
  [(32, 37, 63), (32, 41, 63), (32, 43, 63), (32, 45, 61), (32, 47, 61), (32, 47, 63), (32, 49, 65), (32, 65, 81)]

private theorem rejectedChecked104 : rejected104.all (checkedRow false) = true := by
  decide +kernel

def rejected105 : List (ℕ × ℕ × ℕ) :=
  [(32, 67, 83), (33, 37, 41), (33, 38, 43), (33, 38, 65), (33, 40, 47), (33, 41, 49), (33, 43, 64), (33, 46, 61)]

private theorem rejectedChecked105 : rejected105.all (checkedRow false) = true := by
  decide +kernel

def rejected106 : List (ℕ × ℕ × ℕ) :=
  [(33, 47, 61), (33, 49, 65), (33, 53, 62), (33, 56, 61), (33, 58, 61), (33, 58, 83), (33, 59, 62), (33, 61, 64)]

private theorem rejectedChecked106 : rejected106.all (checkedRow false) = true := by
  decide +kernel

def rejected107 : List (ℕ × ℕ × ℕ) :=
  [(33, 62, 65), (33, 64, 65), (34, 35, 61), (34, 37, 63), (34, 47, 63), (34, 49, 65), (34, 53, 61), (34, 59, 63)]

private theorem rejectedChecked107 : rejected107.all (checkedRow false) = true := by
  decide +kernel

def rejected108 : List (ℕ × ℕ × ℕ) :=
  [(35, 37, 48), (35, 37, 62), (35, 38, 41), (35, 39, 43), (35, 41, 47), (35, 48, 61), (35, 52, 61), (35, 58, 81)]

private theorem rejectedChecked108 : rejected108.all (checkedRow false) = true := by
  decide +kernel

def rejected109 : List (ℕ × ℕ × ℕ) :=
  [(35, 59, 83), (35, 61, 64), (35, 64, 67), (36, 43, 61), (36, 47, 65), (36, 55, 61), (36, 59, 65), (36, 65, 83)]

private theorem rejectedChecked109 : rejected109.all (checkedRow false) = true := by
  decide +kernel

def rejected110 : List (ℕ × ℕ × ℕ) :=
  [(37, 38, 65), (37, 39, 41), (37, 39, 61), (37, 40, 43), (37, 41, 45), (37, 41, 61), (37, 41, 64), (37, 42, 47)]

private theorem rejectedChecked110 : rejected110.all (checkedRow false) = true := by
  decide +kernel

def rejected111 : List (ℕ × ℕ × ℕ) :=
  [(37, 43, 49), (37, 48, 61), (37, 48, 65), (37, 49, 61), (37, 49, 64), (37, 50, 63), (37, 51, 65), (37, 52, 63)]

private theorem rejectedChecked111 : rejected111.all (checkedRow false) = true := by
  decide +kernel

def rejected112 : List (ℕ × ℕ × ℕ) :=
  [(37, 53, 62), (37, 53, 63), (37, 55, 63), (37, 56, 65), (37, 57, 61), (37, 59, 64), (37, 59, 81), (37, 60, 83)]

private theorem rejectedChecked112 : rejected112.all (checkedRow false) = true := by
  decide +kernel

def rejected113 : List (ℕ × ℕ × ℕ) :=
  [(38, 45, 61), (38, 47, 61), (38, 55, 63), (38, 61, 63), (39, 40, 41), (39, 41, 43), (39, 43, 47), (39, 43, 62)]

private theorem rejectedChecked113 : rejected113.all (checkedRow false) = true := by
  decide +kernel

def rejected114 : List (ℕ × ℕ × ℕ) :=
  [(39, 43, 64), (39, 44, 49), (39, 44, 61), (39, 50, 61), (39, 59, 61), (39, 61, 83), (40, 41, 61), (40, 41, 63)]

private theorem rejectedChecked114 : rejected114.all (checkedRow false) = true := by
  decide +kernel

def rejected115 : List (ℕ × ℕ × ℕ) :=
  [(40, 43, 63), (40, 57, 61), (40, 59, 63), (40, 61, 81), (41, 42, 43), (41, 43, 45), (41, 44, 47), (41, 44, 61)]

private theorem rejectedChecked115 : rejected115.all (checkedRow false) = true := by
  decide +kernel

def rejected116 : List (ℕ × ℕ × ℕ) :=
  [(41, 44, 63), (41, 45, 49), (41, 45, 62), (41, 47, 62), (41, 48, 65), (41, 51, 61), (41, 51, 65), (41, 52, 63)]

private theorem rejectedChecked116 : rejected116.all (checkedRow false) = true := by
  decide +kernel

def rejected117 : List (ℕ × ℕ × ℕ) :=
  [(41, 53, 63), (41, 53, 65), (41, 55, 64), (41, 59, 61), (41, 61, 63), (41, 61, 64), (41, 61, 65), (41, 61, 81)]

private theorem rejectedChecked117 : rejected117.all (checkedRow false) = true := by
  decide +kernel

def rejected118 : List (ℕ × ℕ × ℕ) :=
  [(41, 80, 81), (42, 53, 61), (43, 44, 45), (43, 44, 63), (43, 45, 47), (43, 46, 49), (43, 46, 61), (43, 47, 61)]

private theorem rejectedChecked118 : rejected118.all (checkedRow false) = true := by
  decide +kernel

def rejected119 : List (ℕ × ℕ × ℕ) :=
  [(43, 47, 65), (43, 49, 62), (43, 52, 61), (43, 52, 63), (43, 53, 63), (43, 53, 64), (43, 54, 65), (43, 58, 61)]

private theorem rejectedChecked119 : rejected119.all (checkedRow false) = true := by
  decide +kernel

def rejected120 : List (ℕ × ℕ × ℕ) :=
  [(43, 61, 63), (43, 62, 81), (43, 63, 65), (43, 76, 81), (44, 57, 61), (44, 59, 63), (44, 59, 81), (44, 61, 65)]

private theorem rejectedChecked120 : rejected120.all (checkedRow false) = true := by
  decide +kernel

def rejected121 : List (ℕ × ℕ × ℕ) :=
  [(45, 46, 47), (45, 47, 49), (45, 47, 64), (45, 53, 61), (45, 61, 62), (45, 76, 83), (46, 49, 65), (46, 51, 65)]

private theorem rejectedChecked121 : rejected121.all (checkedRow false) = true := by
  decide +kernel

def rejected122 : List (ℕ × ℕ × ℕ) :=
  [(46, 55, 63), (46, 61, 63), (47, 48, 49), (47, 49, 64), (47, 50, 63), (47, 52, 63), (47, 53, 63), (47, 54, 61)]

private theorem rejectedChecked122 : rejected122.all (checkedRow false) = true := by
  decide +kernel

def rejected123 : List (ℕ × ℕ × ℕ) :=
  [(47, 55, 62), (47, 55, 63), (47, 56, 65), (47, 59, 64), (47, 62, 65), (47, 64, 81), (47, 68, 81), (47, 72, 83)]

private theorem rejectedChecked123 : rejected123.all (checkedRow false) = true := by
  decide +kernel

def rejected124 : List (ℕ × ℕ × ℕ) :=
  [(48, 53, 61), (48, 59, 83), (49, 50, 61), (49, 51, 61), (49, 51, 64), (49, 55, 61), (49, 57, 65), (49, 59, 61)]

private theorem rejectedChecked124 : rejected124.all (checkedRow false) = true := by
  decide +kernel

def rejected125 : List (ℕ × ℕ × ℕ) :=
  [(49, 64, 81), (49, 65, 81), (50, 59, 63), (51, 56, 61), (51, 58, 65), (51, 59, 62), (51, 61, 62), (51, 67, 83)]

private theorem rejectedChecked125 : rejected125.all (checkedRow false) = true := by
  decide +kernel

def rejected126 : List (ℕ × ℕ × ℕ) :=
  [(52, 55, 81), (52, 57, 83), (53, 56, 81), (53, 57, 61), (53, 57, 64), (53, 58, 63), (53, 58, 65), (53, 59, 65)]

private theorem rejectedChecked126 : rejected126.all (checkedRow false) = true := by
  decide +kernel

def rejected127 : List (ℕ × ℕ × ℕ) :=
  [(53, 60, 83), (53, 62, 63), (53, 63, 64), (53, 63, 65), (53, 67, 81), (53, 68, 83), (55, 56, 61), (55, 57, 62)]

private theorem rejectedChecked127 : rejected127.all (checkedRow false) = true := by
  decide +kernel

def rejected128 : List (ℕ × ℕ × ℕ) :=
  [(55, 58, 61), (55, 58, 63), (55, 59, 63), (55, 59, 64), (55, 68, 81), (55, 69, 83), (57, 59, 61), (57, 61, 65)]

private theorem rejectedChecked128 : rejected128.all (checkedRow false) = true := by
  decide +kernel

def rejected129 : List (ℕ × ℕ × ℕ) :=
  [(57, 70, 83), (59, 60, 61), (59, 61, 63), (59, 62, 65), (59, 64, 65), (59, 70, 81), (59, 71, 83), (61, 62, 63)]

private theorem rejectedChecked129 : rejected129.all (checkedRow false) = true := by
  decide +kernel

def rejected130 : List (ℕ × ℕ × ℕ) :=
  [(61, 63, 65), (61, 71, 81), (61, 72, 83), (63, 64, 65), (65, 73, 81), (65, 74, 83), (67, 74, 81), (67, 75, 83)]

private theorem rejectedChecked130 : rejected130.all (checkedRow false) = true := by
  decide +kernel

def rejected131 : List (ℕ × ℕ × ℕ) :=
  [(69, 76, 83), (71, 76, 81), (71, 77, 83), (73, 77, 81), (73, 78, 83), (75, 79, 83), (77, 79, 81), (77, 80, 83)]

private theorem rejectedChecked131 : rejected131.all (checkedRow false) = true := by
  decide +kernel

def rejected132 : List (ℕ × ℕ × ℕ) :=
  [(79, 80, 81), (79, 81, 83)]

private theorem rejectedChecked132 : rejected132.all (checkedRow false) = true := by
  decide +kernel

def rejectionBatches : List (List (ℕ × ℕ × ℕ)) :=
  [rejected0, rejected1, rejected2, rejected3, rejected4, rejected5, rejected6, rejected7,
    rejected8, rejected9, rejected10, rejected11, rejected12, rejected13, rejected14, rejected15,
    rejected16, rejected17, rejected18, rejected19, rejected20, rejected21, rejected22, rejected23,
    rejected24, rejected25, rejected26, rejected27, rejected28, rejected29, rejected30, rejected31,
    rejected32, rejected33, rejected34, rejected35, rejected36, rejected37, rejected38, rejected39,
    rejected40, rejected41, rejected42, rejected43, rejected44, rejected45, rejected46, rejected47,
    rejected48, rejected49, rejected50, rejected51, rejected52, rejected53, rejected54, rejected55,
    rejected56, rejected57, rejected58, rejected59, rejected60, rejected61, rejected62, rejected63,
    rejected64, rejected65, rejected66, rejected67, rejected68, rejected69, rejected70, rejected71,
    rejected72, rejected73, rejected74, rejected75, rejected76, rejected77, rejected78, rejected79,
    rejected80, rejected81, rejected82, rejected83, rejected84, rejected85, rejected86, rejected87,
    rejected88, rejected89, rejected90, rejected91, rejected92, rejected93, rejected94, rejected95,
    rejected96, rejected97, rejected98, rejected99, rejected100, rejected101, rejected102, rejected103,
    rejected104, rejected105, rejected106, rejected107, rejected108, rejected109, rejected110, rejected111,
    rejected112, rejected113, rejected114, rejected115, rejected116, rejected117, rejected118, rejected119,
    rejected120, rejected121, rejected122, rejected123, rejected124, rejected125, rejected126, rejected127,
    rejected128, rejected129, rejected130, rejected131, rejected132]

def rejections : List (ℕ × ℕ × ℕ) := rejectionBatches.flatten

theorem rejectedChecked : rejections.all (checkedRow false) = true := by
  rw [rejections, List.all_flatten]
  simp only [rejectionBatches, List.all_cons, List.all_nil, Bool.true_and,
    rejectedChecked0, rejectedChecked1, rejectedChecked2, rejectedChecked3, rejectedChecked4, rejectedChecked5,
    rejectedChecked6, rejectedChecked7, rejectedChecked8, rejectedChecked9, rejectedChecked10, rejectedChecked11,
    rejectedChecked12, rejectedChecked13, rejectedChecked14, rejectedChecked15, rejectedChecked16, rejectedChecked17,
    rejectedChecked18, rejectedChecked19, rejectedChecked20, rejectedChecked21, rejectedChecked22, rejectedChecked23,
    rejectedChecked24, rejectedChecked25, rejectedChecked26, rejectedChecked27, rejectedChecked28, rejectedChecked29,
    rejectedChecked30, rejectedChecked31, rejectedChecked32, rejectedChecked33, rejectedChecked34, rejectedChecked35,
    rejectedChecked36, rejectedChecked37, rejectedChecked38, rejectedChecked39, rejectedChecked40, rejectedChecked41,
    rejectedChecked42, rejectedChecked43, rejectedChecked44, rejectedChecked45, rejectedChecked46, rejectedChecked47,
    rejectedChecked48, rejectedChecked49, rejectedChecked50, rejectedChecked51, rejectedChecked52, rejectedChecked53,
    rejectedChecked54, rejectedChecked55, rejectedChecked56, rejectedChecked57, rejectedChecked58, rejectedChecked59,
    rejectedChecked60, rejectedChecked61, rejectedChecked62, rejectedChecked63, rejectedChecked64, rejectedChecked65,
    rejectedChecked66, rejectedChecked67, rejectedChecked68, rejectedChecked69, rejectedChecked70, rejectedChecked71,
    rejectedChecked72, rejectedChecked73, rejectedChecked74, rejectedChecked75, rejectedChecked76, rejectedChecked77,
    rejectedChecked78, rejectedChecked79, rejectedChecked80, rejectedChecked81, rejectedChecked82, rejectedChecked83,
    rejectedChecked84, rejectedChecked85, rejectedChecked86, rejectedChecked87, rejectedChecked88, rejectedChecked89,
    rejectedChecked90, rejectedChecked91, rejectedChecked92, rejectedChecked93, rejectedChecked94, rejectedChecked95,
    rejectedChecked96, rejectedChecked97, rejectedChecked98, rejectedChecked99, rejectedChecked100, rejectedChecked101,
    rejectedChecked102, rejectedChecked103, rejectedChecked104, rejectedChecked105, rejectedChecked106, rejectedChecked107,
    rejectedChecked108, rejectedChecked109, rejectedChecked110, rejectedChecked111, rejectedChecked112, rejectedChecked113,
    rejectedChecked114, rejectedChecked115, rejectedChecked116, rejectedChecked117, rejectedChecked118, rejectedChecked119,
    rejectedChecked120, rejectedChecked121, rejectedChecked122, rejectedChecked123, rejectedChecked124, rejectedChecked125,
    rejectedChecked126, rejectedChecked127, rejectedChecked128, rejectedChecked129, rejectedChecked130, rejectedChecked131,
    rejectedChecked132]

def allRows : Finset (ℕ × ℕ × ℕ) := (exceptions ++ rejections).toFinset

theorem exceptions_card : exceptions.toFinset.card = 138 := by
  decide +kernel

theorem witness_ninety : (5,12,90) ∈ exceptions.toFinset := by
  decide +kernel

theorem row_facts {keep : Bool} {q : ℕ × ℕ × ℕ} (h : checkedRow keep q = true) :
    (q.2.2 ≤ 90 ∧ cand q.1 q.2.1 q.2.2) ∧ gainCheck q = keep := by
  simpa only [checkedRow, Bool.and_eq_true, beq_iff_eq, rowCheck, decide_eq_true_eq] using h

def rowKey (q : ℕ × ℕ × ℕ) : ℕ := (91 * q.1 + q.2.1) * 91 + q.2.2

theorem rejections_nodup : rejections.Nodup := by
  let r := fun x y => rowKey x < rowKey y
  have hne : [] ∉ rejectionBatches := by decide +kernel
  have hin : ∀ l ∈ rejectionBatches, l.IsChain r := by
    dsimp only [r]
    decide +kernel
  have hbetween : rejectionBatches.IsChain
      (fun l m => ∀ x ∈ l.getLast?, ∀ y ∈ m.head?, r x y) := by
    dsimp only [r]
    decide +kernel
  have hchain : rejections.IsChain r :=
    (List.isChain_flatten hne).mpr ⟨hin, hbetween⟩
  exact ((@List.isChain_iff_pairwise _ r rejections ⟨Nat.lt_trans⟩).mp hchain).imp
    (fun h e => (Nat.lt_irrefl _ (e ▸ h)).elim)

theorem allRows_card : allRows.card = 1196 := by
  have hd : List.Disjoint exceptions rejections := List.disjoint_left.mpr (by
    intro q hx hy
    have ht := (row_facts (List.all_eq_true.mp retainedChecked q hx)).2
    have hf := (row_facts (List.all_eq_true.mp rejectedChecked q hy)).2
    exact Bool.noConfusion (ht.symm.trans hf))
  have hn : exceptions.Nodup := by decide +kernel
  rw [allRows, List.toFinset_card_of_nodup (hn.append rejections_nodup hd),
    List.length_append, rejections, List.length_flatten]
  decide +kernel

theorem table_eq {E : Finset (ℕ × ℕ × ℕ)} (hE : table E) : allRows = E := by
  apply Finset.eq_of_subset_of_card_le _ (hE.1.trans allRows_card.symm).le
  rintro ⟨a,b,c⟩ h
  apply (hE.2 a b c).2
  rcases List.mem_append.mp (List.mem_toFinset.mp h) with hr | hr
  · exact (row_facts (List.all_eq_true.mp retainedChecked _ hr)).1
  · exact (row_facts (List.all_eq_true.mp rejectedChecked _ hr)).1

def retain (E : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  E.filter (fun t => exactGain t.1 t.2.1 t.2.2 < 7 / 500)

theorem retain_eq {E : Finset (ℕ × ℕ × ℕ)} (hE : table E) :
    retain E = exceptions.toFinset := by
  rw [← table_eq hE]
  ext q
  simp only [retain, Finset.mem_filter, allRows, List.mem_toFinset, List.mem_append]
  constructor
  · rintro ⟨hr,hg⟩
    rcases hr with h | h
    · exact h
    · have hf := (row_facts (List.all_eq_true.mp rejectedChecked q h)).2
      have ht : gainCheck q = true := decide_eq_true hg
      rw [hf] at ht
      exact Bool.noConfusion ht
  · intro h
    exact ⟨Or.inl h, of_decide_eq_true (row_facts (List.all_eq_true.mp retainedChecked q h)).2⟩

def starts : List (ℕ × ℕ) :=
  [(1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13),
    (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 33),
    (1, 35), (1, 36), (1, 37), (1, 56), (1, 57), (2, 9),
    (2, 11), (2, 13), (2, 15), (2, 17), (2, 19), (2, 35),
    (3, 8), (3, 10), (3, 11), (3, 13), (3, 14), (3, 16),
    (3, 17), (4, 9), (4, 11), (4, 13), (4, 15), (4, 17),
    (5, 8), (5, 9), (5, 11), (5, 12), (5, 13), (5, 14),
    (5, 16), (5, 17), (6, 11), (6, 13), (7, 8), (7, 9),
    (7, 10), (7, 11), (7, 12), (7, 13), (7, 15), (8, 9),
    (8, 11), (8, 13), (9, 10), (9, 11), (9, 13), (10, 11),
    (11, 12)]

def fours : List (List ℕ) :=
  [[1, 8, 9, 11], [1, 8, 9, 13], [1, 8, 11, 13], [1, 9, 10, 11],
    [1, 9, 10, 13], [1, 9, 11, 13], [1, 9, 11, 14], [1, 9, 13, 14],
    [1, 10, 11, 13], [1, 11, 12, 13], [1, 14, 16, 18], [2, 9, 11, 13],
    [2, 13, 15, 28], [2, 15, 17, 32], [3, 8, 11, 13], [3, 10, 11, 13],
    [4, 9, 11, 13], [5, 8, 9, 11], [5, 8, 9, 13], [5, 8, 11, 13],
    [5, 9, 11, 13], [5, 9, 11, 14], [5, 9, 13, 14], [5, 11, 12, 13],
    [7, 8, 9, 11], [7, 8, 9, 13], [7, 8, 11, 13], [7, 8, 11, 15],
    [7, 8, 13, 15], [7, 9, 10, 11], [7, 9, 10, 13], [7, 9, 11, 13],
    [7, 9, 11, 16], [7, 10, 11, 13], [7, 11, 12, 13], [8, 9, 11, 13],
    [9, 10, 11, 13]]

def fives : List (List ℕ) :=
  [[1, 8, 9, 11, 13], [1, 9, 10, 11, 13], [5, 8, 9, 11, 13],
    [7, 8, 9, 11, 13], [7, 9, 10, 11, 13]]


def primitive (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let g := Nat.gcd (Nat.gcd a b) c
  (a / g, b / g, c / g)

theorem primitive_one {a b c : ℕ} (h : Nat.gcd (Nat.gcd a b) c = 1) :
    primitive a b c = (a,b,c) := by simp [primitive, h]

theorem listed_coprime {q : ℕ × ℕ × ℕ} (h : q ∈ exceptions) :
    Nat.gcd q.1 q.2.1 = 1 := by
  have hc : (exceptions.all fun t => decide (Nat.gcd t.1 t.2.1 = 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc q h)

def special (a b c : ℕ) : Prop := a+b = c ∨ primitive a b c ∈ exceptions

theorem normalize_three {a b c : ℕ} (ha : 0 < a) :
    ∃ g u v w : ℕ, 0 < g ∧ 0 < u ∧ g*u = a ∧ g*v = b ∧ g*w = c ∧
      Nat.gcd (Nat.gcd u v) w = 1 ∧ primitive a b c = (u,v,w) := by
  let g := Nat.gcd (Nat.gcd a b) c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hg' : g ∣ Nat.gcd a b := Nat.gcd_dvd_left _ _
  have ga : g ∣ a := hg'.trans (Nat.gcd_dvd_left _ _)
  have gb : g ∣ b := hg'.trans (Nat.gcd_dvd_right _ _)
  have gc : g ∣ c := Nat.gcd_dvd_right _ _
  have ea := Nat.mul_div_cancel' ga
  have eb := Nat.mul_div_cancel' gb
  have ec := Nat.mul_div_cancel' gc
  refine ⟨g,a/g,b/g,c/g,hg,Nat.div_pos (Nat.le_of_dvd ha ga) hg,ea,eb,ec,?_,rfl⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left,ea,eb,ec,mul_one]

def positive (T : Finset ℕ) := ∀ v ∈ T, 0 < v
def structuredSet (T : Finset ℕ) := ∀ a b c : ℕ, a ∈ T → b ∈ T → c ∈ T →
  a < b → b < c → special a b c
def small (k : ℕ) (T : Finset ℕ) :=
  T.card = k ∧ positive T ∧ T.gcd id = 1 ∧ structuredSet T

def family (ls : List (List ℕ)) : Finset (Finset ℕ) := (ls.map List.toFinset).toFinset
def fourSet := family fours
def fiveSet := family fives

def tripleCheck (a b c : ℕ) : Bool :=
  decide (c ≤ b) || decide (a+b = c) || decide (primitive a b c ∈ exceptions)

def structureCheck (l : List ℕ) : Bool :=
  l.all fun a => l.all fun b => decide (b ≤ a) || l.all (tripleCheck a b)

def groupCheck (k : ℕ) (l : List ℕ) : Bool :=
  decide (l.length = k) && decide l.Nodup && (l.all fun a => decide (0 < a)) &&
  (l.any fun a => l.any fun b => decide (Nat.gcd a b = 1)) && structureCheck l

def tails (x y : ℕ) : List ℕ :=
  (x+y) :: (exceptions.filter fun u => decide (u.1 = x ∧ u.2.1 = y)).map fun u => u.2.2

def sameGroup (l w : List ℕ) : Bool :=
  (l.all fun a => decide (a ∈ w)) && (w.all fun a => decide (a ∈ l))

def familyCheck (l : List ℕ) : Bool :=
  decide (l.length < 4) || !structureCheck l ||
    fours.any (sameGroup l) || fives.any (sameGroup l)

def startCheck (p : ℕ × ℕ) : Bool :=
  (tails p.1 p.2).sublists.all (fun l => familyCheck (p.1 :: p.2 :: l))

theorem group_data : fours.all (groupCheck 4) = true ∧ fives.all (groupCheck 5) = true := by
  decide +kernel

private theorem startChecked0 : startCheck (1, 8) = true := by decide +kernel
private theorem startChecked1 : startCheck (1, 9) = true := by decide +kernel
private theorem startChecked2 : startCheck (1, 10) = true := by decide +kernel
private theorem startChecked3 : startCheck (1, 11) = true := by decide +kernel
private theorem startChecked4 : startCheck (1, 12) = true := by decide +kernel
private theorem startChecked5 : startCheck (1, 13) = true := by decide +kernel
private theorem startChecked6 : startCheck (1, 14) = true := by decide +kernel
private theorem startChecked7 : startCheck (1, 15) = true := by decide +kernel
private theorem startChecked8 : startCheck (1, 16) = true := by decide +kernel
private theorem startChecked9 : startCheck (1, 17) = true := by decide +kernel
private theorem startChecked10 : startCheck (1, 18) = true := by decide +kernel
private theorem startChecked11 : startCheck (1, 33) = true := by decide +kernel
private theorem startChecked12 : startCheck (1, 35) = true := by decide +kernel
private theorem startChecked13 : startCheck (1, 36) = true := by decide +kernel
private theorem startChecked14 : startCheck (1, 37) = true := by decide +kernel
private theorem startChecked15 : startCheck (1, 56) = true := by decide +kernel
private theorem startChecked16 : startCheck (1, 57) = true := by decide +kernel
private theorem startChecked17 : startCheck (2, 9) = true := by decide +kernel
private theorem startChecked18 : startCheck (2, 11) = true := by decide +kernel
private theorem startChecked19 : startCheck (2, 13) = true := by decide +kernel
private theorem startChecked20 : startCheck (2, 15) = true := by decide +kernel
private theorem startChecked21 : startCheck (2, 17) = true := by decide +kernel
private theorem startChecked22 : startCheck (2, 19) = true := by decide +kernel
private theorem startChecked23 : startCheck (2, 35) = true := by decide +kernel
private theorem startChecked24 : startCheck (3, 8) = true := by decide +kernel
private theorem startChecked25 : startCheck (3, 10) = true := by decide +kernel
private theorem startChecked26 : startCheck (3, 11) = true := by decide +kernel
private theorem startChecked27 : startCheck (3, 13) = true := by decide +kernel
private theorem startChecked28 : startCheck (3, 14) = true := by decide +kernel
private theorem startChecked29 : startCheck (3, 16) = true := by decide +kernel
private theorem startChecked30 : startCheck (3, 17) = true := by decide +kernel
private theorem startChecked31 : startCheck (4, 9) = true := by decide +kernel
private theorem startChecked32 : startCheck (4, 11) = true := by decide +kernel
private theorem startChecked33 : startCheck (4, 13) = true := by decide +kernel
private theorem startChecked34 : startCheck (4, 15) = true := by decide +kernel
private theorem startChecked35 : startCheck (4, 17) = true := by decide +kernel
private theorem startChecked36 : startCheck (5, 8) = true := by decide +kernel
private theorem startChecked37 : startCheck (5, 9) = true := by decide +kernel
private theorem startChecked38 : startCheck (5, 11) = true := by decide +kernel
private theorem startChecked39 : startCheck (5, 12) = true := by decide +kernel
private theorem startChecked40 : startCheck (5, 13) = true := by decide +kernel
private theorem startChecked41 : startCheck (5, 14) = true := by decide +kernel
private theorem startChecked42 : startCheck (5, 16) = true := by decide +kernel
private theorem startChecked43 : startCheck (5, 17) = true := by decide +kernel
private theorem startChecked44 : startCheck (6, 11) = true := by decide +kernel
private theorem startChecked45 : startCheck (6, 13) = true := by decide +kernel
private theorem startChecked46 : startCheck (7, 8) = true := by decide +kernel
private theorem startChecked47 : startCheck (7, 9) = true := by decide +kernel
private theorem startChecked48 : startCheck (7, 10) = true := by decide +kernel
private theorem startChecked49 : startCheck (7, 11) = true := by decide +kernel
private theorem startChecked50 : startCheck (7, 12) = true := by decide +kernel
private theorem startChecked51 : startCheck (7, 13) = true := by decide +kernel
private theorem startChecked52 : startCheck (7, 15) = true := by decide +kernel
private theorem startChecked53 : startCheck (8, 9) = true := by decide +kernel
private theorem startChecked54 : startCheck (8, 11) = true := by decide +kernel
private theorem startChecked55 : startCheck (8, 13) = true := by decide +kernel
private theorem startChecked56 : startCheck (9, 10) = true := by decide +kernel
private theorem startChecked57 : startCheck (9, 11) = true := by decide +kernel
private theorem startChecked58 : startCheck (9, 13) = true := by decide +kernel
private theorem startChecked59 : startCheck (10, 11) = true := by decide +kernel
private theorem startChecked60 : startCheck (11, 12) = true := by decide +kernel

theorem start_data :
    (exceptions.all fun u => decide ((u.1,u.2.1) ∈ starts)) = true ∧
      starts.all startCheck = true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [starts, List.all_cons, List.all_nil, Bool.and_true,
    startChecked0, startChecked1, startChecked2, startChecked3, startChecked4, startChecked5, startChecked6, startChecked7,
    startChecked8, startChecked9, startChecked10, startChecked11, startChecked12, startChecked13, startChecked14, startChecked15,
    startChecked16, startChecked17, startChecked18, startChecked19, startChecked20, startChecked21, startChecked22, startChecked23,
    startChecked24, startChecked25, startChecked26, startChecked27, startChecked28, startChecked29, startChecked30, startChecked31,
    startChecked32, startChecked33, startChecked34, startChecked35, startChecked36, startChecked37, startChecked38, startChecked39,
    startChecked40, startChecked41, startChecked42, startChecked43, startChecked44, startChecked45, startChecked46, startChecked47,
    startChecked48, startChecked49, startChecked50, startChecked51, startChecked52, startChecked53, startChecked54, startChecked55,
    startChecked56, startChecked57, startChecked58, startChecked59, startChecked60]

theorem group_sizes : fourSet.card = 37 ∧ fiveSet.card = 5 := by
  decide +kernel

theorem structureCheck_iff (l : List ℕ) : structureCheck l = true ↔ structuredSet l.toFinset := by
  constructor
  · intro h a b c ha hb hc hab hbc
    have h₁ := List.all_eq_true.mp h a (List.mem_toFinset.mp ha)
    have h₂ := List.all_eq_true.mp h₁ b (List.mem_toFinset.mp hb)
    rcases Bool.or_eq_true_iff.mp h₂ with h'|h'
    · exact (hab.not_ge (of_decide_eq_true h')).elim
    have h₃ := List.all_eq_true.mp h' c (List.mem_toFinset.mp hc)
    simp only [tripleCheck,Bool.or_eq_true,decide_eq_true_eq] at h₃
    exact (or_assoc.mp h₃).resolve_left hbc.not_ge
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    apply Bool.or_eq_true_iff.mpr
    by_cases hba : b ≤ a
    · exact Or.inl (decide_eq_true hba)
    apply Or.inr
    apply List.all_eq_true.mpr
    intro c hc
    simp only [tripleCheck,Bool.or_eq_true,decide_eq_true_eq,or_assoc]
    by_cases hcb : c ≤ b
    · exact Or.inl hcb
    exact Or.inr (h a b c (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
      (List.mem_toFinset.mpr hc) (lt_of_not_ge hba) (lt_of_not_ge hcb))

theorem family_mem {ls : List (List ℕ)} {T : Finset ℕ} :
    T ∈ family ls ↔ ∃ l ∈ ls, l.toFinset = T := by
  rw [family, List.mem_toFinset, List.mem_map]

theorem group_valid {k : ℕ} {l : List ℕ} (h : groupCheck k l = true) : small k l.toFinset := by
  simp only [groupCheck,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hl,hd⟩,hp⟩,a,ha,b,hb,hg⟩,hs⟩ := h
  refine ⟨(List.toFinset_card_of_nodup hd).trans hl,?_,?_,(structureCheck_iff l).mp hs⟩
  · intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hp v (List.mem_toFinset.mp hv))
  · have h₁ : l.toFinset.gcd id ∣ a := Finset.gcd_dvd (List.mem_toFinset.mpr ha)
    have h₂ : l.toFinset.gcd id ∣ b := Finset.gcd_dvd (List.mem_toFinset.mpr hb)
    exact Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd h₁ h₂)

theorem four_small {T : Finset ℕ} (h : T ∈ fourSet) : small 4 T := by
  obtain ⟨l,hl,rfl⟩ := family_mem.mp h
  exact group_valid (List.all_eq_true.mp group_data.1 l hl)

theorem five_small {T : Finset ℕ} (h : T ∈ fiveSet) : small 5 T := by
  obtain ⟨l,hl,rfl⟩ := family_mem.mp h
  exact group_valid (List.all_eq_true.mp group_data.2 l hl)

theorem match_mem {ls : List (List ℕ)} {l : List ℕ}
    (h : ls.any (sameGroup l) = true) : l.toFinset ∈ family ls := by
  obtain ⟨w,hw,he⟩ := List.any_eq_true.mp h
  refine family_mem.mpr ⟨w,hw,?_⟩
  ext x
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
  simp only [List.mem_toFinset]
  exact ⟨fun h' => of_decide_eq_true (List.all_eq_true.mp h₂ x h'),
    fun h' => of_decide_eq_true (List.all_eq_true.mp h₁ x h')⟩

theorem family_sound {l : List ℕ} (h : familyCheck l = true)
    (hc : 4 ≤ l.toFinset.card) (hs : structuredSet l.toFinset) :
    l.toFinset ∈ fourSet ∨ l.toFinset ∈ fiveSet := by
  simp only [familyCheck,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ((h|h)|h)|h
  · have := List.toFinset_card_le l
    omega
  · rw [(structureCheck_iff l).mpr hs] at h
    contradiction
  · exact Or.inl (match_mem h)
  · exact Or.inr (match_mem h)

theorem first_pair {T : Finset ℕ} (hc : 2 ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ ∀ z ∈ T, z ≠ x → z ≠ y → y < z := by
  have ht : T.Nonempty := card_pos.mp (by omega)
  let x := T.min' ht
  have hx : x ∈ T := T.min'_mem ht
  have hr : (T.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  let y := (T.erase x).min' hr
  have hy : y ∈ T.erase x := (T.erase x).min'_mem hr
  obtain ⟨hn,hy'⟩ := mem_erase.mp hy
  refine ⟨x,hx,y,hy',lt_of_le_of_ne (T.min'_le y hy') hn.symm,?_⟩
  intro z hz h₁ h₂
  exact lt_of_le_of_ne ((T.erase x).min'_le z (mem_erase.mpr ⟨h₁,hz⟩)) h₂.symm

theorem first_dvd {x y z : ℕ} (hx : 0 < x) (hs : special x y z) :
    Nat.gcd x y ∣ z := by
  rcases hs with h|h
  · rw [← h]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨g,u,v,w,_,_,rfl,rfl,rfl,_,he⟩ := normalize_three (b:=y) (c:=z) hx
  rw [he] at h
  have hc := listed_coprime h
  rw [Nat.gcd_mul_left, hc, mul_one]
  exact dvd_mul_right g w

theorem first_coprime {T : Finset ℕ} {x y : ℕ}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y)
    (hf : ∀ z ∈ T, z ≠ x → z ≠ y → y < z)
    (hp : positive T) (hg : T.gcd id = 1) (hs : structuredSet T) :
    Nat.gcd x y = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← hg]
  apply Finset.dvd_gcd
  intro z hz
  change Nat.gcd x y ∣ z
  by_cases e : z = x
  · exact e.symm ▸ Nat.gcd_dvd_left x y
  by_cases e' : z = y
  · exact e'.symm ▸ Nat.gcd_dvd_right x y
  exact first_dvd (hp x hx) (hs x y z hx hy hz hxy (hf z hz e e'))

theorem primitive_tail {x y z : ℕ} (hg : Nat.gcd x y = 1) (hs : special x y z) :
    x+y = z ∨ (x,y,z) ∈ exceptions := by
  have ht : Nat.gcd (Nat.gcd x y) z = 1 := by rw [hg,Nat.gcd_one_left]
  rwa [special, primitive_one ht] at hs

theorem tail_mem {x y z : ℕ} (h : x+y = z ∨ (x,y,z) ∈ exceptions) :
    z ∈ tails x y := by
  apply List.mem_cons.mpr
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (List.mem_map.mpr ⟨(x,y,z),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩)

theorem start_exists {T : Finset ℕ} {x y : ℕ}
    (hc : 4 ≤ T.card) (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y)
    (ht : ∀ z ∈ T, z ≠ x → z ≠ y → x+y = z ∨ (x,y,z) ∈ exceptions) :
    (x,y) ∈ starts := by
  have hy' : y ∈ T.erase x := mem_erase.mpr ⟨hxy.ne',hy⟩
  have hn : 1 < ((T.erase x).erase y).card := by
    rw [card_erase_of_mem hy',card_erase_of_mem hx]
    omega
  obtain ⟨z,hz,hz'⟩ := exists_mem_ne hn (x+y)
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  have he := (ht z hz hzx hzy).resolve_left hz'.symm
  exact of_decide_eq_true (List.all_eq_true.mp start_data.1 (x,y,z) he)

theorem classify {T : Finset ℕ} (hc : 4 ≤ T.card)
    (hp : positive T) (hg : T.gcd id = 1) (hs : structuredSet T) :
    T ∈ fourSet ∨ T ∈ fiveSet := by
  obtain ⟨x,hx,y,hy,hxy,hf⟩ := first_pair (T:=T) (by omega)
  have hcop := first_coprime hx hy hxy hf hp hg hs
  have ht : ∀ z ∈ T, z ≠ x → z ≠ y → x+y = z ∨ (x,y,z) ∈ exceptions :=
    fun z hz h₁ h₂ => primitive_tail hcop (hs x y z hx hy hz hxy (hf z hz h₁ h₂))
  have hstart := start_exists hc hx hy hxy ht
  let l := (tails x y).filter (fun z => decide (z ∈ T))
  have hl : l ∈ (tails x y).sublists := List.mem_sublists.mpr (List.filter_sublist)
  have he : (x :: y :: l).toFinset = T := by
    ext z
    simp only [List.mem_toFinset,List.mem_cons,l,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro (rfl|rfl|h)
      · exact hx
      · exact hy
      · exact h.2
    · intro hz
      by_cases e : z = x
      · exact Or.inl e
      by_cases e' : z = y
      · exact Or.inr (Or.inl e')
      exact Or.inr (Or.inr ⟨tail_mem (ht z hz e e'),hz⟩)
  have h := List.all_eq_true.mp start_data.2 (x,y) hstart
  have h' : familyCheck (x :: y :: l) = true := List.all_eq_true.mp h l hl
  rw [← he] at hc hs ⊢
  exact family_sound h' hc hs

theorem classification (T : Finset ℕ) :
    (T ∈ fourSet ↔ small 4 T) ∧ (T ∈ fiveSet ↔ small 5 T) ∧ ¬ small 6 T := by
  refine ⟨⟨four_small,?_⟩,⟨five_small,?_⟩,?_⟩
  · rintro ⟨hc,hp,hg,hs⟩
    exact (classify hc.ge hp hg hs).resolve_right fun h => by
      have := (five_small h).1
      omega
  · rintro ⟨hc,hp,hg,hs⟩
    exact (classify (by omega) hp hg hs).resolve_left fun h => by
      have := (four_small h).1
      omega
  · rintro ⟨hc,hp,hg,hs⟩
    rcases classify (by omega) hp hg hs with h|h
    · have := (four_small h).1
      omega
    · have := (five_small h).1
      omega


theorem legal_equiv (k : ℕ) (T : Finset ℕ) : legal exceptions.toFinset k T ↔ small k T := by
  simp only [legal, small, positive, structuredSet, ok, special, primitive, List.mem_toFinset]
  exact ⟨fun ⟨hc,hp,hg,ht⟩ => ⟨hc,hp,hg,fun a b c ha hb hc' => ht a ha b hb c hc'⟩,
    fun ⟨hc,hp,hg,ht⟩ => ⟨hc,hp,hg,fun a ha b hb c hc' => ht a b c ha hb hc'⟩⟩

theorem witness_four_mem : ({1,14,16,18} : Finset ℕ) ∈ fourSet := by decide +kernel
theorem witness_five_mem : ({1,9,10,11,13} : Finset ℕ) ∈ fiveSet := by decide +kernel
theorem witness_four_save : exactSave {1,14,16,18} = 31/1008 := by decide +kernel
theorem witness_five_save : exactSave {1,9,10,11,13} = 1957/42900 := by decide +kernel

theorem certified (E : Finset (ℕ × ℕ × ℕ)) (hE : table E) :
    let R := retain E
    R.card = 138 ∧ (5,12,90) ∈ R ∧
      (∀ a b c : ℕ, ((a,b,c) ∈ R ↔ (a,b,c) ∈ E ∧ exactGain a b c < 7/500)) ∧
      ∃ F G : Finset (Finset ℕ), F.card = 37 ∧ G.card = 5 ∧
        (∀ T : Finset ℕ, (T ∈ F ↔ legal R 4 T) ∧ (T ∈ G ↔ legal R 5 T) ∧ ¬ legal R 6 T) ∧
        ({1,14,16,18} : Finset ℕ) ∈ F ∧ ({1,9,10,11,13} : Finset ℕ) ∈ G ∧
        exactSave {1,14,16,18} = 31/1008 ∧ exactSave {1,9,10,11,13} = 1957/42900 := by
  dsimp only
  have hR := retain_eq hE
  refine ⟨hR.symm ▸ exceptions_card, hR.symm ▸ witness_ninety,
    fun _ _ _ => Finset.mem_filter, fourSet, fiveSet, group_sizes.1, group_sizes.2,
    ?_, witness_four_mem, witness_five_mem, witness_four_save, witness_five_save⟩
  intro T
  rw [hR, legal_equiv, legal_equiv, legal_equiv]
  exact classification T

end ExactOverlapCertificate

theorem Conjectures.LonelyRunner.ExactOverlapExceptionsAndEqualityWitnesses : (by
  classical
  exact
    let f : ℕ → ℤ := fun n => (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)
    let J : ℕ → ℕ → ℚ := fun x y =>
      let a := min x y / Nat.gcd x y
      let b := max x y / Nat.gcd x y
      ((4 : ℚ)*a*b + f (a+b) - f (b-a)) / (400 * (a : ℚ) * b)
    let hit : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c h =>
      ∃ j ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (c : ℤ) ∣ (h : ℤ)*a + j*b ∨ (c : ℤ) ∣ (h : ℤ)*b + j*a
    let rad : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      (((Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c)).min).untopD 0
    let prim : ℕ → ℕ → ℕ → Prop := fun a b c =>
      0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1
    let gc : ℕ → ℕ → ℚ := fun x y =>
      let d := Nat.gcd x y
      J x y * (↑((d+9)/10) : ℚ) / d
    let U₀ : ℕ → ℕ → ℕ → ℚ := fun a b c => min (gc a b) (min (gc a c) (gc b c))
    let top : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      max (J a b + J a c) (max (J a b + J b c) (J a c + J b c))
    let mx : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      max (Nat.gcd a b) (max (Nat.gcd a c) (Nat.gcd b c))
    let L : ℕ → ℕ → ℚ := fun c h =>
      (↑((h+4)/5 * ((c+10*h-1)/(10*h))) : ℚ) / (10*(c : ℚ))
    let U : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      let u := U₀ a b c
      let v := if a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b then min u (1/(10*(c : ℚ))) else u
      if a + b ≠ c ∧ mx a b c ≤ 2 then min v (L c (rad a b c)) else v
    let cand : ℕ → ℕ → ℕ → Prop := fun a b c =>
      prim a b c ∧ a+b ≠ c ∧ top a b c - U a b c < 7/500
    let table : Finset (ℕ × ℕ × ℕ) → Prop := fun E =>
      E.card = 1196 ∧ ∀ a b c, ((a,b,c) ∈ E ↔ c ≤ 90 ∧ cand a b c)
    let ok : Finset (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Prop := fun E a b c =>
      let g := Nat.gcd (Nat.gcd a b) c
      a+b = c ∨ (a/g,b/g,c/g) ∈ E
    let legal : Finset (ℕ × ℕ × ℕ) → ℕ → Finset ℕ → Prop := fun E k T =>
      T.card = k ∧ (∀ v ∈ T, 0 < v) ∧ T.gcd id = 1 ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → ok E a b c
    let exactLen : Finset ℕ → ℚ := fun D =>
      let c := D.sup id
      let w : ℕ → ℕ → ℚ := fun k v =>
        ((20 : ℤ) * (((↑(c/2) : ℤ) - (v : ℤ)*k) % (c : ℤ) - ↑(c/2)) : ℤ)
      (∑ k ∈ Finset.range c,
        let lo := ((D.image (fun v => (w k v - c) / (v : ℚ))).max).unbotD 0
        let hi := ((D.image (fun v => (w k v + c) / (v : ℚ))).min).untopD 0
        max 0 (hi-lo)) / (20 * (c : ℚ))
    let exactGain : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      top a b c - exactLen {a,b,c}
    let exactSave : Finset ℕ → ℚ := fun T =>
      ∑ D ∈ T.powerset.filter (fun D => 2 ≤ D.card), ((-1 : ℚ)^D.card)*exactLen D
    ∀ E : Finset (ℕ × ℕ × ℕ), table E →
      let R := E.filter (fun t => exactGain t.1 t.2.1 t.2.2 < 7/500)
      R.card = 138 ∧ (5,12,90) ∈ R ∧
      (∀ a b c : ℕ, ((a,b,c) ∈ R ↔ (a,b,c) ∈ E ∧ exactGain a b c < 7/500)) ∧
      ∃ F G : Finset (Finset ℕ), F.card = 37 ∧ G.card = 5 ∧
        (∀ T : Finset ℕ, (T ∈ F ↔ legal R 4 T) ∧ (T ∈ G ↔ legal R 5 T) ∧ ¬ legal R 6 T) ∧
        ({1,14,16,18} : Finset ℕ) ∈ F ∧ ({1,9,10,11,13} : Finset ℕ) ∈ G ∧
        exactSave {1,14,16,18} = 31/1008 ∧ exactSave {1,9,10,11,13} = 1957/42900) := by

  exact ExactOverlapCertificate.certified
