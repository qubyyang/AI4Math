import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.ClosureMegaEndpointSlope : (∀ {W : Conjectures.Bsd.SeedC03.Coh} {A B : W.C.Ob} {s : ℝ} {f : W.C.Arr}, W.Semi A s → W.Bundle B → f.On A B → (W.η.arr f).Epi → s * W.r B ≤ W.d B) := by
  intro W A B s f ha hb hf he
  rcases hf with ⟨rfl, rfl⟩
  have cutBot : W.η.cut ⊥ = ⊥ := Map.PP.bot (F := W.η)
  have cutFull (X : W.C.Ob) : W.η.cut X.full = (W.η.ob X).full :=
    Map.PP.full (F := W.η) X (Map.Total.all _)
  have cutMap (g : W.C.Arr) {U : W.C.Cut} (hu : U ≤ g.src.full) :
      W.η.cut (g.map U) = (W.η.arr g).map (W.η.cut U) :=
    Map.PP.map (F := W.η) g U (Map.Total.all _) (Map.Total.all _) hu
  have cutComap (g : W.C.Arr) {V : W.C.Cut} (hv : V ≤ g.tgt.full) :
      W.η.cut (g.comap V) = (W.η.arr g).comap (W.η.cut V) :=
    Map.PP.comap (F := W.η) g V (Map.Total.all _) (Map.Total.all _) hv
  have cutKer (g : W.C.Arr) : W.η.cut g.ker = (W.η.arr g).ker := by
    rw [Arr.ker, cutComap g bot_le, cutBot, Arr.comap_bot]
  have kerBound (g : W.C.Arr) (hg : W.Bundle g.tgt) {U : W.C.Cut}
      (hu : U ≤ g.src.full) (eq : W.η.cut U = W.η.cut g.ker) : U ≤ g.ker := by
    apply (Arr.map_eq_bot_iff hu).mp
    apply (W.bundle_iff g.tgt).mp hg (g.map_le_full U)
    rw [cutMap g hu, eq, ← cutMap g g.ker_le_full, g.map_ker, cutBot]
  have satKer : W.Saturated f.src f.ker := by
    refine ⟨f.ker_le_full, (W.bundle_iff _).mpr ?_⟩
    intro V hv hz
    let p := f.src.proj f.ker
    have ps : p.src = f.src := Ob.src_proj _ _
    have pk : p.ker = f.ker := Ob.ker_proj f.ker_le_full
    have pv : V ≤ p.tgt.full := hv
    have pc : W.η.cut (p.comap V) = W.η.cut f.ker := by
      rw [cutComap p pv, hz, Arr.comap_bot, ← cutKer p, pk]
    have pu := kerBound f hb ((p.comap_le_full V).trans_eq (congrArg Ob.full ps)) pc
    have pi : p.im = p.tgt.full := f.src.epi_proj f.ker
    have pm := (Arr.map_eq_bot_iff (p.comap_le_full V)).mpr (pk.symm ▸ pu : p.comap V ≤ p.ker)
    rw [Arr.map_comap, pi, inf_of_le_right pv] at pm
    exact pm
  have satEq : W.sat f.src (W.η.cut f.ker) = f.ker := by
    have ex : ∃ U, W.Saturated f.src U ∧ W.η.cut U = W.η.cut f.ker :=
      ⟨f.ker, satKer, rfl⟩
    have spec : W.Saturated f.src (W.sat f.src (W.η.cut f.ker)) ∧
        W.η.cut (W.sat f.src (W.η.cut f.ker)) = W.η.cut f.ker :=
      Classical.epsilon_spec ex
    apply le_antisymm (kerBound f hb spec.1.le spec.2)
    let p := f.src.proj (W.sat f.src (W.η.cut f.ker))
    have pk : p.ker = W.sat f.src (W.η.cut f.ker) := Ob.ker_proj spec.1.le
    have ps : p.src = f.src := Ob.src_proj _ _
    have hu : f.ker ≤ p.src.full := by rw [ps]; exact f.ker_le_full
    exact (kerBound p spec.1.bundle hu (by rw [pk, spec.2])).trans_eq pk
  have reg : W.Reg f.src (W.η.cut f.ker) := by
    refine ⟨⟨ha.bundle, ?_⟩, f.ker, f.ker_le_full, rfl⟩
    rw [cutKer, ← W.η.src_arr]
    exact (W.η.arr f).ker_le_full
  have bound := ha.le reg
  change W.charge (W.sat f.src (W.η.cut f.ker)) ≤ s * len (W.η.cut f.ker) at bound
  rw [satEq, cutKer] at bound
  have imFull : W.η.cut f.im = W.η.cut f.tgt.full := by
    change W.η.cut (f.map f.src.full) = _
    rw [cutMap f le_rfl, cutFull, cutFull, ← W.η.src_arr, ← W.η.tgt_arr]
    exact he
  have tor : W.Tor (f.tgt.quot f.im) := by
    let p := f.tgt.proj f.im
    have ps : p.src = f.tgt := Ob.src_proj _ _
    have pk : p.ker = f.im := Ob.ker_proj f.im_le_full
    have pi : p.map p.src.full = (f.tgt.quot f.im).full := f.tgt.epi_proj f.im
    have eq : W.η.cut p.src.full = W.η.cut p.ker := by rw [ps, pk, imFull]
    change len (W.η.ob (f.tgt.quot f.im)).full = 0
    rw [← cutFull, ← pi, cutMap p le_rfl, eq, ← cutMap p p.ker_le_full,
      p.map_ker, cutBot, Cut.len_bot]
  have nonneg : 0 ≤ W.d (f.tgt.quot f.im) := by
    by_cases hz : (f.tgt.quot f.im).full = ⊥
    · change 0 ≤ W.charge (f.tgt.quot f.im).full
      rw [hz, W.charge.zero]
    · exact (W.tor_pos tor hz).le
  have dq : W.d (f.tgt.quot f.im) = W.d f.tgt - W.charge f.im :=
    W.charge.obj_quot f.tgt f.im f.im_le_full
  have rank := (W.η.arr f).len_add_ker
  rw [he.len_eq, W.η.tgt_arr, W.η.src_arr] at rank
  change W.r f.tgt + len (W.η.arr f).ker = W.r f.src at rank
  have deg : W.charge f.im + W.charge f.ker = W.d f.src := W.charge.arr_add_ker f
  rw [ha.eq, ← rank, mul_add] at deg
  linarith only [deg, bound, dq, nonneg]
