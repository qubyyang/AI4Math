import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

open Conjectures.Bsd.SeedC03.Sheet

theorem Conjectures.Bsd.ClosureP15RfIsCrossV2 : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
    {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z)
    {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} {p : Nat.Primes} {d : ℝ}
    {B A : Conjectures.Bsd.SeedC04.Box} {m : ℝ → W.C.Arr}
    (hy : Y.Valid) (h : Y.IsCross p d B A m), (F.table Y).IsCross p d B A (fun w => F.arr (m w))) := by
  intro W V _ _ F _ z H P Y p d B A m hy h
  have redOn {f : W.C.Arr} {X Z : W.C.Ob} (hf : Arr.On f X Z) :
      Arr.On ((W.place p).redArr d f) ((W.place p).red d X) ((W.place p).red d Z) := by
    constructor
    · exact ((inferInstance : W.C.Tensor).src_mul ((W.place p).tape d).id f).trans
        (congrArg ((W.place p).red d) hf.src)
    · exact ((inferInstance : W.C.Tensor).tgt_mul ((W.place p).tape d).id f).trans
        (congrArg ((W.place p).red d) hf.tgt)
  constructor
  · intro w
    have hw := F.arr_on (m w)
    rw [(h.on w).src, (h.on w).tgt, H.red, H.red] at hw
    exact hw
  · intro w
    have he := congrArg F.arr (h.eval w)
    rw [F.arr_compT _ _ ((redOn (hy.eval B w)).tgt.trans (h.on w).src.symm),
      H.redArr, H.redArr] at he
    exact he
  · intro q u v
    have hr := congrArg F.arr (h.rad q u v)
    have hb := redOn ((hy.slot B).rad q u v)
    have ha := redOn ((hy.slot A).rad q u v)
    rw [F.arr_compT _ _ (hb.tgt.trans (h.on v).src.symm),
      F.arr_compT _ _ ((h.on u).tgt.trans ha.src.symm), H.redArr, H.redArr] at hr
    exact hr
