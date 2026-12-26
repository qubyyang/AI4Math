import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeSignCounts : (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) + ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) + ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) = (u.d : ℤ) ∧ ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) + ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) = ∑ i, |e i| ∧ ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) - ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) = ∑ i, e i) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) ≤ (u.d : ℤ) ∧ ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) ≤ (u.d : ℤ) ∧ ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) = (u.d : ℤ) - ∑ i, |e i|) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i, |e i|) = (u.d : ℤ) - ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) ∧ |(∑ i, e i)| ≤ ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) + ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) ∧ ((∀ i, e i = 0) → ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) = (u.d : ℤ) ∧ (∑ i, |e i|) = 0)))) := by
  have counts (u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV) (e : Fin u.d → ℤ)
      (he : Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e) :
      ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) +
          ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) +
          ((Finset.univ.filter (fun i => e i = 0)).card : ℤ) = (u.d : ℤ) ∧
      ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) +
          ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) = ∑ i, |e i| ∧
      ((Finset.univ.filter (fun i => 0 < e i)).card : ℤ) -
          ((Finset.univ.filter (fun i => e i < 0)).card : ℤ) = ∑ i, e i := by
    have hvalues : ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
      (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 (u := u) (e := e) he).2.1
    refine ⟨?_, ?_, ?_⟩
    · calc
        _ = ∑ i : Fin u.d, (((if 0 < e i then 1 else 0) : ℤ) +
            (if e i < 0 then 1 else 0) + (if e i = 0 then 1 else 0)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_boole]
        _ = ∑ _i : Fin u.d, (1 : ℤ) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rcases hvalues i with hi | hi | hi <;> norm_num [hi]
        _ = (u.d : ℤ) := by simp
    · calc
        _ = ∑ i : Fin u.d, (((if 0 < e i then 1 else 0) : ℤ) +
            (if e i < 0 then 1 else 0)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_boole]
        _ = ∑ i, |e i| := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rcases hvalues i with hi | hi | hi <;> norm_num [hi]
    · calc
        _ = ∑ i : Fin u.d, (((if 0 < e i then 1 else 0) : ℤ) -
            (if e i < 0 then 1 else 0)) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_boole]
        _ = ∑ i, e i := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rcases hvalues i with hi | hi | hi <;> norm_num [hi]
  refine ⟨fun {u} {e} he => counts u e he, ?_, ?_⟩
  · intro u e he
    have hpos := Finset.card_filter_le (Finset.univ : Finset (Fin u.d)) (fun i => 0 < e i)
    have hneg := Finset.card_filter_le (Finset.univ : Finset (Fin u.d)) (fun i => e i < 0)
    rw [Finset.card_fin] at hpos hneg
    obtain ⟨htotal, hmass, _⟩ := counts u e he
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast hpos
    · exact_mod_cast hneg
    · omega
  · intro u e he
    obtain ⟨htotal, hmass, _⟩ := counts u e he
    refine ⟨by omega, ?_, ?_⟩
    · rw [hmass]
      exact Finset.abs_sum_le_sum_abs e Finset.univ
    · intro hzero
      simp [hzero]
