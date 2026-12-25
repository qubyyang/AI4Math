import Mathlib
import Conjectures.Bsd.ClosureShaFaithfulV3

noncomputable section
namespace Conjectures.Bsd.ShaFaithfulV3.TapeRefute
open Filter Topology Classical NSA Growth Function Module
open scoped BigOperators
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
abbrev SM := Submodule ℚ
abbrev GFull := Germ ShelfModel.full
abbrev SmTr := ShelfModel.trim
abbrev SmFl := ShelfModel.full
abbrev SmW := ShelfModel.World
abbrev SmS := ShelfModel.Sample
abbrev eof := @Eventually.of_forall
abbrev sfsi := @Submodule.finrank_sup_add_finrank_inf_eq
abbrev qmk0 := @Submodule.Quotient.mk_eq_zero
abbrev dldr := @div_le_div_of_nonneg_right
abbrev mlmr := @mul_le_mul_of_nonneg_right
open Submodule (finrank_mono coe_subtype mem_inf finrank_le range_subtype map_mono map_comp finrank_map_le injective_subtype ker_mkQ)
open LinearMap (range_comp ker_comp range_eq_top finrank_range_add_finrank_ker exists_rightInverse_of_surjective)
open GermKit (g_surj pay imageEquiv exists_pay tok_pay g_reidx Fiber)
open Finset (sum_congr sum_subset sum_insert mem_range range_zero sum_empty)
open Nat (factorial_pos dvd_factorial lt_succ_self)
abbrev wf (w : SmW) := w.idx.factorial
abbrev ACG := AddCommGroup
abbrev SOH {C : Stage} (X Y : C.Obj) := Stage.Obj.Hom X Y
abbrev hZ {C : Stage} (X Y : C.Obj) := Stage.Obj.Hom.zero X Y
abbrev hI {C : Stage} (X : C.Obj) := Stage.Obj.Hom.id X
abbrev Rl := Real.log
abbrev st0 := ShelfModel.Stage.first
abbrev gmc := @Germ.map_coe
abbrev gm2c := @Germ.map₂_coe
abbrev gce := @Germ.coe_eq
abbrev glrc := @Germ.liftRel_coe
abbrev amt := @AddSubgroup.mem_top
abbrev mkr := @LinearMap.mem_ker
abbrev smm := @Submodule.mem_map
abbrev smc := @Submodule.mem_comap
abbrev ame := @AddMonoidHom.ext
abbrev lme := @LinearMap.ext
lemma tfi (w : SmW) :
   (SmTr st0 w).idx = w.idx := rfl
lemma ieg (M : ℕ) :
   ∀ᶠ w in SmFl, M <= w.idx :=
 (ShelfModel.idx_ge (λ _ => M)).mono λ _ h => h
lemma hvsf {α : Type} (x : α) :
   hyVal (std x) = (↑(λ _ : SmW => x) : GFull α) := rfl
lemma hvg (j : ShelfModel.Stage) {α : Type} (x : SmS -> α) :
   hyVal (germ j x) = (↑(x ∘ SmTr j) : GFull α) := by
 change ((imageEquiv α) ((imageEquiv α).symm (GermKit.g j x))).1 = _; rw [(imageEquiv α).apply_symm_apply]; rfl
def nVal (i : SmS) : ℕ := i.idx.factorial * i.idx.factorial
def myN : HNat := germ st0 nVal
lemma hvm :
   hyVal myN = (↑(λ w : SmW => wf w * wf w) : GFull ℕ) :=
 hvg st0 nVal
lemma hvn :
   hyVal (hnatToReal myN) = (↑(λ w : SmW => ((wf w * wf w : ℕ) : ℝ)) : GFull ℝ) := by
 rw [hnatToReal, hyVal_lift1, hvm, gmc]; rfl
lemma hrav (x : HReal) :
   hyVal |x| = Germ.map abs (hyVal x) := by
 obtain ⟨j, f, hf⟩ := g_surj ℝ (hyEquivG ℝ x)
 have hv : hyVal x = (↑(f ∘ SmTr j) : GFull ℝ) := congrArg Subtype.val hf.symm
 have hneg : hyVal (-x) = (↑(λ w => -(f (SmTr j w))) : GFull ℝ) := by
   change hyVal (hyLift1 Neg.neg x) = _; rw [hyVal_lift1, hv, gmc]; rfl
 have hmax : ∀ a b : HReal, hyVal (max a b) = Germ.map₂ max (hyVal a) (hyVal b) := by
   intro a b
   by_cases h : a <= b
   · rw [max_eq_right h]
     obtain ⟨ja, fa, ha⟩ := g_surj ℝ (hyEquivG ℝ a)
     obtain ⟨jb, fb, hb⟩ := g_surj ℝ (hyEquivG ℝ b)
     have hva : hyVal a = (↑(fa ∘ SmTr ja) : GFull ℝ) := congrArg Subtype.val ha.symm
     have hvb : hyVal b = (↑(fb ∘ SmTr jb) : GFull ℝ) := congrArg Subtype.val hb.symm
     rw [hva, hvb, gm2c, gce]
     have hle : ∀ᶠ w in SmFl, fa (SmTr ja w) <= fb (SmTr jb w) := by
       have h' : Germ.LiftRel (· <= ·) (hyVal a) (hyVal b) := h
       rwa [hva, hvb, glrc] at h'
     exact hle.mono λ w hw => (max_eq_right hw).symm
   · have h' : b <= a := le_of_not_ge h
     rw [max_eq_left h']
     obtain ⟨ja, fa, ha⟩ := g_surj ℝ (hyEquivG ℝ a)
     obtain ⟨jb, fb, hb⟩ := g_surj ℝ (hyEquivG ℝ b)
     have hva : hyVal a = (↑(fa ∘ SmTr ja) : GFull ℝ) := congrArg Subtype.val ha.symm
     have hvb : hyVal b = (↑(fb ∘ SmTr jb) : GFull ℝ) := congrArg Subtype.val hb.symm
     rw [hva, hvb, gm2c, gce]
     have hle : ∀ᶠ w in SmFl, fb (SmTr jb w) <= fa (SmTr ja w) := by
       have h'' : Germ.LiftRel (· <= ·) (hyVal b) (hyVal a) := h'
       rwa [hva, hvb, glrc] at h''
     exact hle.mono λ w hw => (max_eq_left hw).symm
 rw [abs_eq_max_neg, hmax, hv, hneg, gm2c, gmc, gce]; exact eof λ w => (abs_eq_max_neg (a := f (SmTr j w))).symm
lemma hrsp (r : ℝ) (k : ℕ) : (std r : HReal) ^ k = std (r ^ k) := by
 induction k with
 | zero => simp; rfl
 | succ k ih =>
   rw [pow_succ, pow_succ, ih]; exact hyVal_injective (by
     change hyVal (hyLift2 (· * ·) (std (r ^ k)) (std r)) = hyVal (std (r ^ k * r)); rw [hyVal_lift2, hvsf, hvsf, gm2c]; rfl)
lemma hrmv (a b : HReal) : hyVal (a * b) = Germ.map₂ (· * ·) (hyVal a) (hyVal b) :=
 hyVal_lift2 (· * ·) a b
lemma hrdv (a b : HReal) : hyVal (a / b) = Germ.map₂ (· / ·) (hyVal a) (hyVal b) := by
 rw [div_eq_mul_inv, hrmv]
 have hinv : hyVal b⁻¹ = Germ.map Inv.inv (hyVal b) := hyVal_lift1 Inv.inv b
 rw [hinv]
 obtain ⟨ja, fa, ha⟩ := g_surj ℝ (hyEquivG ℝ a)
 obtain ⟨jb, fb, hb⟩ := g_surj ℝ (hyEquivG ℝ b)
 have hva : hyVal a = (↑(fa ∘ SmTr ja) : GFull ℝ) := congrArg Subtype.val ha.symm
 have hvb : hyVal b = (↑(fb ∘ SmTr jb) : GFull ℝ) := congrArg Subtype.val hb.symm
 rw [hva, hvb, gmc, gm2c, gm2c]; rfl
lemma sls {a b : ℝ} : (std a : HReal) <= std b <-> a <= b := by
 change Germ.LiftRel (· <= ·) (hyVal (std a)) (hyVal (std b)) <-> a <= b; rw [hvsf, hvsf, glrc]; exact ⟨λ h => h.exists.choose_spec, λ h => eof λ _ => h⟩
lemma mNm1 : Much2 1 (hnatToReal myN) := by
 rintro ⟨k, hk⟩
 have h2 : max (2 : HReal) |(2 : HReal)| = std 2 := by
   have hpos : (0 : HReal) <= std 2 := sls.mpr (by norm_num)
   change max (std 2) |std 2| = std 2; rw [abs_of_nonneg hpos, max_self]
 rw [h2, abs_one, mul_one, hrsp] at hk
 have hval : ∀ᶠ w in SmFl, |((wf w * wf w : ℕ) : ℝ)| <= (2 : ℝ) ^ k := by
   have h' : Germ.LiftRel (· <= ·) (hyVal |hnatToReal myN|) (hyVal (std ((2 : ℝ) ^ k))) := hk
   rw [hrav, hvn, hvsf, gmc, glrc] at h'; exact h'
 obtain ⟨w, hw1, hw2⟩ := (hval.and (ieg (2 ^ k + 1))).exists
 have hfac : w.idx <= wf w := Nat.self_le_factorial w.idx
 have hsq : w.idx <= wf w * wf w :=
   hfac.trans (Nat.le_mul_of_pos_right _ (factorial_pos _))
 have hgt : (2 : ℝ) ^ k < ((wf w * wf w : ℕ) : ℝ) := by
   have : 2 ^ k < wf w * wf w := lt_of_lt_of_le (lt_succ_self _) (hw2.trans hsq)
   exact_mod_cast this
 rw [abs_of_nonneg (by positivity)] at hw1; linarith
lemma sfl (j : ShelfModel.Stage) : st0 <= j := by
 refine ⟨λ x => ⟨ShelfModel.Plane.trim ShelfModel.Plane.Stage.first x.head, 0⟩, ?_⟩
 exact eof λ w => by
   change (⟨ShelfModel.Plane.trim ShelfModel.Plane.Stage.first (ShelfModel.Plane.trim j.horizon w.head), 0⟩ : SmS) = ⟨ShelfModel.Plane.trim ShelfModel.Plane.Stage.first w.head, 0⟩
   exact congrArg (λ p => ShelfModel.Sample.mk p 0) (ShelfModel.Plane.trim_trim (Nat.zero_le _))
lemma rfu :
   ∀ᶠ i in base (repStage (fixed Unit)), repSeq (fixed Unit) i = Unit := by
 have h1 : GermKit.g (repStage (fixed Unit)) (repSeq (fixed Unit)) = GermKit.image (fixed Unit) :=
   (g_surj _ (GermKit.image (fixed Unit))).choose_spec.choose_spec
 have h2 : GermKit.image (fixed Unit) = GermKit.g (repStage (fixed Unit)) (λ _ => Unit) := by
   change GermKit.gc (Type 0) Unit = _
   symm
   exact g_reidx (Reidx.grow (sfl _)) (λ _ => Unit)
 exact GermKit.geq.mp (h1.trans h2)
def fUI : HIdx (fixed Unit) where
 idxFin :=
   let hr := reindex_of_eventually rfu
   (GermKit.fiberEquiv _).symm ⟨pay hr.choose.stage λ i =>
     cast (congrArg Fintype (hr.choose_spec.2 i).symm) (inferInstance : Fintype Unit), by
     change GermKit.tok _ = GermKit.image (objOfSeq _ _); rw [tok_pay]
     have himg : GermKit.image (objOfSeq (repStage (fixed Unit)) (λ i => Fintype (repSeq (fixed Unit) i))) = GermKit.g (repStage (fixed Unit)) (λ i => Fintype (repSeq (fixed Unit) i)) :=
       (imageEquiv (Type 0)).apply_symm_apply _
     rw [himg]; exact g_reidx hr.choose (λ i => Fintype (repSeq (fixed Unit) i))⟩
 idxDec :=
   let hr := reindex_of_eventually rfu
   (GermKit.fiberEquiv _).symm ⟨pay hr.choose.stage λ i =>
     cast (congrArg DecidableEq (hr.choose_spec.2 i).symm) (inferInstance : DecidableEq Unit), by
     change GermKit.tok _ = GermKit.image (objOfSeq _ _); rw [tok_pay]
     have himg : GermKit.image (objOfSeq (repStage (fixed Unit)) (λ i => DecidableEq (repSeq (fixed Unit) i))) = GermKit.g (repStage (fixed Unit)) (λ i => DecidableEq (repSeq (fixed Unit) i)) :=
       (imageEquiv (Type 0)).apply_symm_apply _
     rw [himg]; exact g_reidx hr.choose (λ i => DecidableEq (repSeq (fixed Unit) i))⟩
lemma hfu : hcard (fixed Unit) = std 1 := by
 apply hyVal_injective
 change ((hyEquivG ℕ) ((hyEquivG ℕ).symm (GermKit.G.map Nat.card (GermKit.image (fixed Unit))))).1 = _; rw [(hyEquivG ℕ).apply_symm_apply]
 change Germ.map Nat.card (↑(λ _ : SmW => Unit) : GFull (Type 0)) = (↑(λ _ : SmW => (1 : ℕ)) : GFull ℕ); rw [gmc, gce]; exact eof λ _ => by simp
def mS : Script where
 K := ℚ
 field := inferInstance
 numberField := inferInstance
 galois := inferInstance
 S := fixed Unit
 n := myN
 idx := fUI
 ne := ⟨std ()⟩
 fits := {
   large := mNm1
   small := by
     have h0 : hlog (hnatToReal (hcard (fixed Unit))) = 0 := by
       rw [hfu]; apply hyVal_injective; rw [hlog, hnatToReal, hyVal_lift1, hyVal_lift1, hvsf, gmc, gmc]
       change (↑(λ _ : SmW => Rl ((1 : ℕ) : ℝ)) : GFull ℝ) = (↑(λ _ : SmW => (0 : ℝ)) : GFull ℝ); rw [gce]; exact eof λ _ => by simp
     rw [h0]
     rintro ⟨k, hk⟩; rw [abs_zero, mul_zero] at hk
     have hval : ∀ᶠ w in SmFl, |((wf w * wf w : ℕ) : ℝ)| <= 0 := by
       have h' : Germ.LiftRel (· <= ·) (hyVal |hnatToReal myN|) (hyVal (std 0)) := hk
       rw [hrav, hvn, hvsf, gmc, glrc] at h'; exact h'
     obtain ⟨w, hw⟩ := hval.exists
     have hpos : (0 : ℝ) < ((wf w * wf w : ℕ) : ℝ) := by
       exact_mod_cast Nat.mul_pos (factorial_pos _) (factorial_pos _)
     rw [abs_of_pos hpos] at hw; linarith }
lemma rl1u {I : Type} [Fintype I] (h : I = Unit) (M : Matrix I I ℚ) :
   Matrix.rank M <= 1 := by
 subst h; unfold Matrix.rank
 have h1 : finrank ℚ (LinearMap.range M.mulVecLin) <= finrank ℚ (Unit -> ℚ) :=
   finrank_le _
 simpa [finrank_pi] using h1
lemma sts_std (r : ℝ) : sts (std r : HReal) = r := by
 unfold sts
 have hset : {a : ℝ | EmbedStd.up a <= (std r : HReal)} = Set.Iic r := by
   ext a; exact sls
 rw [hset, csSup_Iic]
lemma hso : hnatToReal (std 1) = (1 : HReal) := by
 apply hyVal_injective
 rw [hnatToReal, hyVal_lift1, hvsf, gmc]; exact gce.mpr (eof λ _ => by simp)
lemma or01 (T : mS.R) :
   (letI := mS.field; letI := mS.idx; Op.rank T = 0 \/ Op.rank T = 1) := by
 letI : Field mS.K := mS.field
 letI : HIdx mS.S := mS.idx
 change sts (hnatToReal T.rawRank / hnatToReal (hcard (fixed Unit))) = 0 \/ sts (hnatToReal T.rawRank / hnatToReal (hcard (fixed Unit))) = 1; rw [hfu, hso, div_one]
 let uFin := opIdxFinSeq mS.S
 let uA := opUnpack T
 let k := uA.1.stage.joint uFin.1.stage
 let pA := Reidx.grow (ShelfModel.Stage.le_joint_left uA.1.stage uFin.1.stage)
 let pF := Reidx.grow (ShelfModel.Stage.le_joint_right uA.1.stage uFin.1.stage)
 let rkFn : SmS -> ℕ := λ i =>
   if hF : repSeq mS.S (uFin.1 (pF i)) = repSeq mS.S (uA.1 (pA i)) then
     letI : Fintype (repSeq mS.S (uA.1 (pA i))) :=
       cast (congrArg Fintype hF) (uFin.2 (pF i))
     Matrix.rank (λ a b => (uA.2 (pA i) a b).coeff 1)
   else 0
 have h01 : ∀ᶠ w in SmFl, rkFn (SmTr k w) <= 1 := by
   have hu : ∀ᶠ w in SmFl, repSeq mS.S (uA.1 (pA (SmTr k w))) = Unit := by
     have hrep : ∀ᶠ w in SmFl, repSeq (fixed Unit) (SmTr (repStage (fixed Unit)) w) = Unit :=
       rfu
     filter_upwards [hrep, (uA.1.comp pA).eqv] with w hw heq
     change uA.1 (pA (SmTr k w)) = SmTr (repStage (fixed Unit)) w at heq; rw [heq]; exact hw
   filter_upwards [hu] with w hw
   dsimp only [rkFn]
   split_ifs with hF
   · letI : Fintype (repSeq mS.S (uA.1 (pA (SmTr k w)))) :=
       cast (congrArg Fintype hF) (uFin.2 (pF (SmTr k w)))
     exact rl1u hw _
   · exact Nat.zero_le 1
 have hcases : (∀ᶠ w in SmFl, rkFn (SmTr k w) = 0) \/ (∀ᶠ w in SmFl, rkFn (SmTr k w) = 1) :=
   (Ultrafilter.eventually_or (f := ShelfModel.uf)).mp
     (h01.mono λ w hw => Nat.le_one_iff_eq_zero_or_eq_one.mp hw)
 have hraw : T.rawRank = germ k rkFn := rfl
 rcases hcases with hzero | hone
 · left
   have heq : hnatToReal T.rawRank = std 0 := by
     apply hyVal_injective
     rw [hnatToReal, hyVal_lift1, hraw, hvg, hvsf, gmc, gce]; exact hzero.mono λ w hw => by simp [hw]
   rw [heq]; exact sts_std 0
 · right
   have heq : hnatToReal T.rawRank = std 1 := by
     apply hyVal_injective
     rw [hnatToReal, hyVal_lift1, hraw, hvg, hvsf, gmc, gce]; exact hone.mono λ w hw => by simp [hw]
   rw [heq]; exact sts_std 1
lemma hasSt_sts {x : HReal} {r : ℝ} (h : HasSt x r) : sts x = r := by
 unfold sts; apply le_antisymm
 · apply csSup_le ⟨r - 1, h.1 (r - 1) (by linarith)⟩
   intro a ha
   by_contra hlt
   push Not at hlt
   let m := (r + a) / 2
   have h1 : r < m := by dsimp only [m]; linarith
   have h2 : m < a := by dsimp only [m]; linarith
   have hle3 : (std a : HReal) <= std m := ha.trans (h.2 m h1)
   have : a <= m := sls.mp hle3
   linarith
 · by_contra hlt
   push Not at hlt
   let s := sSup {t : ℝ | EmbedStd.up t <= x}
   have hs_lt : s < r := hlt
   let a := (s + r) / 2
   have ha1 : a < r := by dsimp only [a]; linarith
   have ha2 : a <= s :=
     le_csSup ⟨r + 1, λ b hb => sls.mp (hb.trans (h.2 (r + 1) (by linarith)))⟩ (h.1 a ha1)
   dsimp only [a] at ha2; linarith
lemma rmfe (q : ℚ) (m : ℕ) (hd : q.den ∣ m.factorial) :
   ((q.num * ((m.factorial / q.den : ℕ) : ℤ) : ℤ) : ℚ) = q * (m.factorial : ℚ) := by
 have h1 : q.den * (m.factorial / q.den) = m.factorial := Nat.mul_div_cancel' hd
 have h1q : (q.den : ℚ) * ((m.factorial / q.den : ℕ) : ℚ) = (m.factorial : ℚ) := by exact_mod_cast h1
 have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
 push_cast
 calc (q.num : ℚ) * ((m.factorial / q.den : ℕ) : ℚ)
     = (q.num : ℚ) / (q.den : ℚ) * ((q.den : ℚ) * ((m.factorial / q.den : ℕ) : ℚ)) := by
         field_simp [hden_ne]
   _ = q * (m.factorial : ℚ) := by rw [Rat.num_div_den, h1q]
lemma eqE (p : Nat.Primes) :
   ∃ f : ℝ →+ HInt, ∀ d : ℝ, HasSt (hintToReal (f d) / hnatToReal myN) (d / Rl p.val) := by
 let B := Basis.ofVectorSpace ℚ ℝ
 let term : ℚ -> Basis.ofVectorSpaceIndex ℚ ℝ -> HInt := λ q b =>
   germ st0 λ i =>
     (q.num * ((i.idx.factorial / q.den : ℕ) : ℤ)) *
       ⌊(i.idx.factorial : ℝ) * ((b : ℝ) / Rl p.val)⌋
 have term_zero (b) : term 0 b = 0 := by
   apply hyVal_injective
   rw [hvg]; change (↑((λ i : SmS => ((0 : ℚ).num * ((i.idx.factorial / (0 : ℚ).den : ℕ) : ℤ)) *
       ⌊(i.idx.factorial : ℝ) * ((b : ℝ) / Rl p.val)⌋) ∘ SmTr st0) :
       GFull ℤ) = (↑(λ _ : SmW => (0 : ℤ)) : GFull ℤ)
   rw [gce]; exact eof λ _ => by simp
 have term_add (q1 q2 : ℚ) (b) : term (q1 + q2) b = term q1 b + term q2 b := by
   apply hyVal_injective
   have hadd : hyVal (term q1 b + term q2 b) = Germ.map₂ (· + ·) (hyVal (term q1 b)) (hyVal (term q2 b)) :=
     hyVal_lift2 (· + ·) _ _
   rw [hadd, hvg, hvg, hvg, gm2c, gce]
   let M := max q1.den (max q2.den (q1 + q2).den)
   filter_upwards [ieg M] with w hw
   have hd1 : q1.den ∣ wf w :=
     dvd_factorial q1.den_pos ((le_max_left _ _).trans hw)
   have hd2 : q2.den ∣ wf w :=
     dvd_factorial q2.den_pos (((le_max_left _ _).trans (le_max_right _ _)).trans hw)
   have hd12 : (q1 + q2).den ∣ wf w :=
     dvd_factorial (q1 + q2).den_pos (((le_max_right _ _).trans (le_max_right _ _)).trans hw)
   have hrat : ((q1 + q2).num * ((wf w / (q1 + q2).den : ℕ) : ℤ) : ℤ) = q1.num * ((wf w / q1.den : ℕ) : ℤ) + q2.num * ((wf w / q2.den : ℕ) : ℤ) := by
     have hcast : (((q1 + q2).num * ((wf w / (q1 + q2).den : ℕ) : ℤ) : ℤ) : ℚ) = ((q1.num * ((wf w / q1.den : ℕ) : ℤ) + q2.num * ((wf w / q2.den : ℕ) : ℤ) : ℤ) : ℚ) := by
       rw [rmfe (q1 + q2) w.idx hd12, Int.cast_add, rmfe q1 w.idx hd1, rmfe q2 w.idx hd2, add_mul]
     exact_mod_cast hcast
   simp only [comp_apply, tfi]; rw [hrat, add_mul]
 let f : ℝ →+ HInt :=
   { toFun := λ d => ∑ b ∈ (B.repr d).support, term (B.repr d b) b
     map_zero' := by simp
     map_add' := λ d1 d2 => by
       let S := (B.repr d1).support ∪ (B.repr d2).support
       have hs12 : (B.repr (d1 + d2)).support ⊆ S := by
         intro b hb; rw [map_add] at hb; exact Finset.mem_union.mpr (by
           by_contra h
           push Not at h
           have h1 : B.repr d1 b = 0 := Finsupp.notMem_support_iff.mp h.1
           have h2 : B.repr d2 b = 0 := Finsupp.notMem_support_iff.mp h.2
           exact Finsupp.mem_support_iff.mp hb (by simp [h1, h2]))
       have hsum12 : ∑ b ∈ (B.repr (d1 + d2)).support, term (B.repr (d1 + d2) b) b = ∑ b ∈ S, term (B.repr (d1 + d2) b) b :=
         sum_subset hs12 λ b _ hb => by rw [Finsupp.notMem_support_iff.mp hb, term_zero]
       have hsum1 : ∑ b ∈ (B.repr d1).support, term (B.repr d1 b) b = ∑ b ∈ S, term (B.repr d1 b) b :=
         sum_subset Finset.subset_union_left λ b _ hb => by rw [Finsupp.notMem_support_iff.mp hb, term_zero]
       have hsum2 : ∑ b ∈ (B.repr d2).support, term (B.repr d2 b) b = ∑ b ∈ S, term (B.repr d2 b) b :=
         sum_subset Finset.subset_union_right λ b _ hb => by rw [Finsupp.notMem_support_iff.mp hb, term_zero]
       rw [hsum12, hsum1, hsum2, ← Finset.sum_add_distrib]
       refine sum_congr rfl λ b _ => ?_
       rw [map_add, Finsupp.add_apply, term_add] }
 refine ⟨f, λ d => ?_⟩
 have hfd_val : hyVal (f d) = (↑(λ w : SmW =>
       ∑ b ∈ (B.repr d).support, ((B.repr d b).num * ((wf w / (B.repr d b).den : ℕ) : ℤ)) *
           ⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋) : GFull ℤ) := by
   change hyVal (∑ b ∈ (B.repr d).support, term (B.repr d b) b) = _
   generalize (B.repr d).support = S
   induction S using Finset.induction_on with
   | empty =>
     simp only [sum_empty]; rfl
   | @insert a s ha ih =>
     rw [sum_insert ha]
     have hadd : hyVal (term (B.repr d a) a + ∑ b ∈ s, term (B.repr d b) b) = Germ.map₂ (· + ·) (hyVal (term (B.repr d a) a)) (hyVal (∑ b ∈ s, term (B.repr d b) b)) :=
       hyVal_lift2 (· + ·) _ _
     rw [hadd, ih, hvg, gm2c, gce]; exact eof λ w => by
       simp only [comp_apply, tfi, sum_insert ha]
 have hratio : hyVal (hintToReal (f d) / hnatToReal myN) = (↑(λ w : SmW =>
       ((∑ b ∈ (B.repr d).support, ((B.repr d b).num * ((wf w / (B.repr d b).den : ℕ) : ℤ)) *
           ⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℤ) : ℝ) /
         ((wf w * wf w : ℕ) : ℝ)) : GFull ℝ) := by
   rw [hrdv, hintToReal, hyVal_lift1, hfd_val, hvn, gmc, gm2c]; rfl
 have hlim : ∀ ε > 0, ∀ᶠ w in SmFl,
     |((∑ b ∈ (B.repr d).support, ((B.repr d b).num * ((wf w / (B.repr d b).den : ℕ) : ℤ)) *
           ⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℤ) : ℝ) /
         ((wf w * wf w : ℕ) : ℝ) - d / Rl p.val| <= ε := by
   intro ε hε
   let S := (B.repr d).support
   let Mden : ℕ := S.sup λ b => (B.repr d b).den
   let C : ℝ := ∑ b ∈ S, |(B.repr d b : ℝ)|
   obtain ⟨M0, hM0⟩ := exists_nat_gt (C / ε)
   let M := max Mden M0
   filter_upwards [ieg M] with w hw
   have hfac_pos : (0 : ℝ) < (wf w : ℝ) := by exact_mod_cast factorial_pos w.idx
   have hterm_eq : ∀ b ∈ S, ((((B.repr d b).num * ((wf w / (B.repr d b).den : ℕ) : ℤ)) *
         ⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℤ) : ℝ) /
         ((wf w * wf w : ℕ) : ℝ) = (B.repr d b : ℝ) * ((⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℝ) / (wf w : ℝ)) := by
     intro b hb
     have hdvd : (B.repr d b).den ∣ wf w :=
       dvd_factorial (B.repr d b).den_pos ((Finset.le_sup (f := λ b => (B.repr d b).den) hb).trans ((le_max_left _ _).trans hw))
     have hq : (((B.repr d b).num * ((wf w / (B.repr d b).den : ℕ) : ℤ) : ℤ) : ℝ) = (B.repr d b : ℝ) * (wf w : ℝ) := by
       have hq' := rmfe (B.repr d b) w.idx hdvd
       exact_mod_cast hq'
     rw [Int.cast_mul, hq, Nat.cast_mul]
     field_simp [hfac_pos.ne']
   have hd_sum : d / Rl p.val = ∑ b ∈ S, (B.repr d b : ℝ) * ((b : ℝ) / Rl p.val) := by
     have hlin : (B.repr d).sum (λ b c => c • B b) = d := B.linearCombination_repr d
     have hlin' : d = ∑ b ∈ S, (B.repr d b : ℝ) * (b : ℝ) := by
       calc d = (B.repr d).sum (λ b c => c • B b) := hlin.symm
         _ = ∑ b ∈ S, (B.repr d b) • B b := rfl
         _ = ∑ b ∈ S, (B.repr d b : ℝ) * (b : ℝ) := by
             refine sum_congr rfl λ b _ => ?_
             rw [Rat.smul_def]
             have hBb : B b = (b : ℝ) := by simp [B]
             rw [hBb]
     calc d / Rl p.val
         = (∑ b ∈ S, (B.repr d b : ℝ) * (b : ℝ)) / Rl p.val := congrArg (· / Rl p.val) hlin'
       _ = ∑ b ∈ S, (B.repr d b : ℝ) * (b : ℝ) / Rl p.val := Finset.sum_div _ _ _
       _ = ∑ b ∈ S, (B.repr d b : ℝ) * ((b : ℝ) / Rl p.val) :=
           sum_congr rfl λ b _ => by ring
   rw [Int.cast_sum, Finset.sum_div, sum_congr rfl hterm_eq, hd_sum, ← Finset.sum_sub_distrib]
   calc |∑ b ∈ S, ((B.repr d b : ℝ) * ((⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℝ) / (wf w : ℝ)) - (B.repr d b : ℝ) * ((b : ℝ) / Rl p.val))|
       <= ∑ b ∈ S, |(B.repr d b : ℝ) * ((⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℝ) / (wf w : ℝ)) - (B.repr d b : ℝ) * ((b : ℝ) / Rl p.val)| := Finset.abs_sum_le_sum_abs _ _
     _ <= ∑ b ∈ S, |(B.repr d b : ℝ)| * (1 / (wf w : ℝ)) := by
         refine Finset.sum_le_sum λ b _ => ?_
         rw [← mul_sub, abs_mul]
         gcongr
         have hfl1 : (⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℝ) ≤
             (wf w : ℝ) * ((b : ℝ) / Rl p.val) := Int.floor_le _
         have hfl2 : (wf w : ℝ) * ((b : ℝ) / Rl p.val) - 1 <
             (⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℝ) := Int.sub_one_lt_floor _
         have heq : ((⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℝ) - (wf w : ℝ) * ((b : ℝ) / Rl p.val)) / (wf w : ℝ) = (⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℝ) / (wf w : ℝ) - (b : ℝ) / Rl p.val := by
           field_simp [hfac_pos.ne']
         rw [abs_le]
         constructor
         · have : -(1 / (wf w : ℝ)) ≤
               ((⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℝ) - (wf w : ℝ) * ((b : ℝ) / Rl p.val)) / (wf w : ℝ) := by
             rw [← neg_div]; exact dldr (by linarith) hfac_pos.le
           linarith
         · have : ((⌊(wf w : ℝ) * ((b : ℝ) / Rl p.val)⌋ : ℝ) - (wf w : ℝ) * ((b : ℝ) / Rl p.val)) / (wf w : ℝ) <= 0 :=
             div_nonpos_of_nonpos_of_nonneg (by linarith) hfac_pos.le
           have hinv_pos : 0 <= 1 / (wf w : ℝ) := by positivity
           linarith
     _ = C / (wf w : ℝ) := by rw [← Finset.sum_mul, mul_one_div]
     _ <= ε := by
         have hM0_le : (M0 : ℝ) <= (wf w : ℝ) := by
           exact_mod_cast ((le_max_right Mden M0).trans hw).trans (Nat.self_le_factorial w.idx)
         rw [div_le_iff₀ hfac_pos]
         have hC_lt : C < (M0 : ℝ) * ε := (div_lt_iff₀ hε).mp hM0
         nlinarith
 constructor
 · intro a ha
   have hε : 0 < d / Rl p.val - a := by linarith
   change Germ.LiftRel (· <= ·) (hyVal (std a)) (hyVal (hintToReal (f d) / hnatToReal myN)); rw [hvsf, hratio, glrc]
   exact (hlim _ hε).mono λ w hw => by linarith [(abs_le.mp hw).1]
 · intro b hb
   have hε : 0 < b - d / Rl p.val := by linarith
   change Germ.LiftRel (· <= ·) (hyVal (hintToReal (f d) / hnatToReal myN)) (hyVal (std b)); rw [hvsf, hratio, glrc]
   exact (hlim _ hε).mono λ w hw => by linarith [(abs_le.mp hw).2]
lemma qEs (p : Nat.Primes) (d : ℝ) :
   HasSt (hintToReal (qExponent myN p d) / hnatToReal myN) (d / Rl p.val) :=
 Classical.epsilon_spec (eqE p) d
lemma arn (v : Arch ℚ) (x : ℚ) : ‖v x‖ = |(x : ℝ)| := by
 have hv : v = Rat.castHom ℂ := RingHom.ext λ q => map_ratCast v q
 rw [hv]; change ‖(x : ℂ)‖ = |(x : ℝ)|; rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
lemma pgprc (q : Nat.Primes) {d : ℝ} (hd : 0 <= d) :
   letI := mS.field; letI := mS.idx
   Op.Good mS.n (mS.pow q d) /\ Op.Pure (mS.pow q d) /\ Op.rank (mS.pow q d) = 1 /\ Op.cost mS.n (mS.pow q d) = d := by
 letI : Field mS.K := mS.field
 letI : HIdx mS.S := mS.idx
 let T : mS.R := mS.pow q d
 let e : HInt := qExponent myN q d
 let x : Hy ℚ := qScalar myN q d
 let uDec := opIdxDecSeq mS.S
 let jx := (g_surj ℚ (hyEquivG ℚ x)).choose
 let vx := (g_surj ℚ (hyEquivG ℚ x)).choose_spec.choose
 let pD := Reidx.grow (ShelfModel.Stage.le_joint_left uDec.1.stage jx)
 let px := Reidx.grow (ShelfModel.Stage.le_joint_right uDec.1.stage jx)
 let rS := uDec.1.comp pD
 let matSeq : ∀ i, opSeq mS.S ℚ Gate (rS i) := λ i =>
   letI : DecidableEq (repSeq mS.S (rS i)) := uDec.2 (pD i)
   Matrix.diagonal λ _ => MonoidAlgebra.single 1 (vx (px i))
 let u := opUnpack T
 have he_pay : pay u.1.stage u.2 = pay rS.stage matSeq := by
   let E := opFiberEquiv mS.S ℚ Gate
   let y : Fiber (GermKit.g (repStage mS.S) (opSeq mS.S ℚ Gate)) :=
     ⟨pay rS.stage matSeq, (tok_pay rS.stage matSeq).trans (g_reidx rS (opSeq mS.S ℚ Gate))⟩
   have hu : pay u.1.stage u.2 = (E T).val :=
     (exists_pay (E T).property).choose_spec.choose_spec
   have hT_eq : T = opPay (S := mS.S) (K := ℚ) (G := Gate) rS matSeq := by
     dsimp only [T, Script.pow, Op.qpow, Op.scalar, mS, rS, matSeq, pD, px, uDec, jx, vx, x, e]; congr 1; funext i; congr 1; exact Subsingleton.elim _ _
   have hET : E T = y := by rw [hT_eq]; exact E.apply_symm_apply y
   exact hu.trans (congrArg Subtype.val hET)
 have hw_mat : ∀ᶠ w in SmFl, GermKit.D.mk _ (u.2 (SmTr u.1.stage w)) = GermKit.D.mk _ (matSeq (SmTr rS.stage w)) :=
   gce.mp (congrArg Subtype.val he_pay)
 obtain ⟨je, fe, hfe⟩ := g_surj ℤ (hyEquivG ℤ e)
 have hve : hyVal e = (↑(fe ∘ SmTr je) : GFull ℤ) := congrArg Subtype.val hfe.symm
 have hvx_eq : ∀ᶠ w in SmFl, vx (px (SmTr rS.stage w)) = (q.val : ℚ) ^ (fe (SmTr je w)) := by
   have h1 : hyVal x = (↑(vx ∘ SmTr jx) : GFull ℚ) :=
     congrArg Subtype.val (g_surj ℚ (hyEquivG ℚ x)).choose_spec.choose_spec.symm
   have h2 : hyVal x = (↑(λ w => (q.val : ℚ) ^ (fe (SmTr je w))) : GFull ℚ) := by
     change hyVal (hpowInt ℚ (std (q.val : ℚ)) e) = _; rw [hpowInt, hyVal_lift2, hvsf, hve, gm2c]; rfl
   have h3 : ∀ᶠ w in SmFl, vx (SmTr jx w) = (q.val : ℚ) ^ (fe (SmTr je w)) :=
     gce.mp (h1.symm.trans h2)
   filter_upwards [h3, px.eqv] with w hw hpx
   change px (SmTr rS.stage w) = SmTr jx w at hpx; rw [hpx]; exact hw
 have hq_log_pos : 0 < Rl (q.val : ℝ) := Real.log_pos (by exact_mod_cast q.property.one_lt)
 have hq_pos : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.pos
 have he_nonneg : ∀ᶠ w in SmFl, 0 <= fe (SmTr je w) := by
   by_cases hd0 : d = 0
   · subst hd0
     have he0 : e = 0 := map_zero (qExponent myN q)
     have : hyVal e = (↑(λ _ : SmW => (0 : ℤ)) : GFull ℤ) := by rw [he0]; rfl
     have h0 : ∀ᶠ w in SmFl, fe (SmTr je w) = 0 := gce.mp (hve.symm.trans this)
     exact h0.mono λ w hw => by rw [hw]
   · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
     have hst := qEs q d
     have hlt : 0 < d / Rl q.val := div_pos hd_pos hq_log_pos
     have hge := hst.1 0 hlt
     have hdiv : ∀ᶠ w in SmFl, (0 : ℝ) <= (fe (SmTr je w) : ℝ) / ((wf w * wf w : ℕ) : ℝ) := by
       have h' : Germ.LiftRel (· <= ·) (hyVal (std 0)) (hyVal (hintToReal e / hnatToReal myN)) := hge
       rw [hvsf, hrdv, hintToReal, hyVal_lift1, hve, hvn, gmc, gm2c, glrc] at h'; exact h'
     filter_upwards [hdiv] with w hw
     have hpos : (0 : ℝ) < ((wf w * wf w : ℕ) : ℝ) := by
       exact_mod_cast Nat.mul_pos (factorial_pos _) (factorial_pos _)
     have : (0 : ℝ) <= (fe (SmTr je w) : ℝ) := (div_nonneg_iff.mp hw).elim (λ h => h.1) (λ h => by linarith)
     exact_mod_cast this
 have hunit_u : ∀ᶠ w in SmFl, repSeq mS.S (u.1 (SmTr u.1.stage w)) = Unit := by
   have hrep : ∀ᶠ w in SmFl, repSeq (fixed Unit) (SmTr (repStage (fixed Unit)) w) = Unit :=
     rfu
   filter_upwards [hrep, u.1.eqv] with w hw heq
   change u.1 (SmTr u.1.stage w) = SmTr (repStage (fixed Unit)) w at heq; rw [heq]; exact hw
 have hpure : Op.Pure T := by
   change ∀ᶠ w in SmFl, ∀ a b g, (u.2 (SmTr u.1.stage w) a b).coeff g ≠ 0 -> g ∈ ({1} : Set Gate)
   filter_upwards [hw_mat, u.1.eqv, rS.eqv] with w hval hu hr
   have hi : u.1 (SmTr u.1.stage w) = rS (SmTr rS.stage w) := hu.trans hr.symm
   have htype : repSeq mS.S (u.1 (SmTr u.1.stage w)) = repSeq mS.S (rS (SmTr rS.stage w)) :=
     congrArg (repSeq mS.S) hi
   have hmat_eq : ∀ {I J : Type} [DecidableEq J] (A : Matrix I I (MonoidAlgebra ℚ Gate)) (c : ℚ) (hIJ : I = J), HEq A (Matrix.diagonal (λ _ : J => MonoidAlgebra.single (1 : Gate) c)) →
       ∀ a b g, (A a b).coeff g ≠ 0 -> g ∈ ({1} : Set Gate) := by
     intro I J _ A c hIJ hheq a b g hne; subst hIJ; rw [eq_of_heq hheq] at hne
     by_cases hab : a = b
     · subst hab
       rw [Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single] at hne
       by_contra hg
       have : (1 : Gate) ≠ g := λ h => hg (by simp [h])
       simp [this] at hne
     · rw [Matrix.diagonal_apply_ne _ hab] at hne
       simp at hne
   letI : DecidableEq (repSeq mS.S (rS (SmTr rS.stage w))) := uDec.2 (pD _)
   exact hmat_eq _ _ htype (GermKit.D.mk.inj hval).2
 have hintegral : Op.Integral T := by
   change ∀ᶠ w in SmFl, ∀ a b g, IsIntegral ℤ ((u.2 (SmTr u.1.stage w) a b).coeff g)
   filter_upwards [hw_mat, u.1.eqv, rS.eqv, hvx_eq, he_nonneg] with w hval hu hr hvx hnn
   have hi : u.1 (SmTr u.1.stage w) = rS (SmTr rS.stage w) := hu.trans hr.symm
   have htype : repSeq mS.S (u.1 (SmTr u.1.stage w)) = repSeq mS.S (rS (SmTr rS.stage w)) :=
     congrArg (repSeq mS.S) hi
   have hmat_int : ∀ {I J : Type} [DecidableEq J] (A : Matrix I I (MonoidAlgebra ℚ Gate)) (c : ℚ) (hIJ : I = J), HEq A (Matrix.diagonal (λ _ : J => MonoidAlgebra.single (1 : Gate) c)) →
       IsIntegral ℤ c -> ∀ a b g, IsIntegral ℤ ((A a b).coeff g) := by
     intro I J _ A c hIJ hheq hc a b g; subst hIJ; rw [eq_of_heq hheq]
     by_cases hab : a = b
     · subst hab
       rw [Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single]
       by_cases hg : (1 : Gate) = g
       · subst hg; simpa using hc
       · simp [hg, isIntegral_zero]
     · rw [Matrix.diagonal_apply_ne _ hab]; simp [isIntegral_zero]
   have hc_int : IsIntegral ℤ (vx (px (SmTr rS.stage w))) := by
     rw [hvx]
     lift (fe (SmTr je w)) to ℕ using hnn with m hm
     rw [zpow_natCast]
     have : ((q.val : ℚ) ^ m) = algebraMap ℤ ℚ ((q.val : ℤ) ^ m) := by push_cast; rfl
     rw [this]; exact isIntegral_algebraMap
   letI : DecidableEq (repSeq mS.S (rS (SmTr rS.stage w))) := uDec.2 (pD _)
   exact hmat_int _ _ htype (GermKit.D.mk.inj hval).2 hc_int
 have hlogH : hyVal T.logHouse = (↑(λ w : SmW => (fe (SmTr je w) : ℝ) * Rl (q.val : ℝ)) : GFull ℝ) := by
   rw [Op.logHouse, hvg, gce]
   filter_upwards [hw_mat, u.1.eqv, rS.eqv, hvx_eq, he_nonneg, hunit_u] with w hval hu hr hvx hnn hunit
   have hi : u.1 (SmTr u.1.stage w) = rS (SmTr rS.stage w) := hu.trans hr.symm
   have htype : repSeq mS.S (u.1 (SmTr u.1.stage w)) = repSeq mS.S (rS (SmTr rS.stage w)) :=
     congrArg (repSeq mS.S) hi
   have hset : ∀ {I J : Type} [DecidableEq J] (A : Matrix I I (MonoidAlgebra ℚ Gate)) (c : ℚ) (hIJ : I = J) (hJ : Nonempty J), HEq A (Matrix.diagonal (λ _ : J => MonoidAlgebra.single (1 : Gate) c)) →
       sInf {t : ℝ | 0 <= t /\ ∀ a b g (v : Arch ℚ), ‖v ((A a b).coeff g)‖ <= Real.exp t} = sInf {t : ℝ | 0 <= t /\ |(c : ℝ)| <= Real.exp t} := by
     intro I J _ A c hIJ hJ hheq; congr 1; subst hIJ; rw [eq_of_heq hheq]
     ext t
     constructor
     · rintro ⟨ht, hall⟩
       refine ⟨ht, ?_⟩
       obtain ⟨j⟩ := hJ
       have h1 := hall j j 1 (Rat.castHom ℂ)
       rw [Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single, arn] at h1; simpa using h1
     · rintro ⟨ht, hc⟩
       refine ⟨ht, λ a b g v => ?_⟩
       rw [arn]
       by_cases hab : a = b
       · subst hab
         rw [Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single]
         by_cases hg : (1 : Gate) = g
         · subst hg; simpa using hc
         · simp [hg]; positivity
       · rw [Matrix.diagonal_apply_ne _ hab]; simp; positivity
   letI : DecidableEq (repSeq mS.S (rS (SmTr rS.stage w))) := uDec.2 (pD _)
   have hne : Nonempty (repSeq mS.S (rS (SmTr rS.stage w))) := by
     rw [← htype, hunit]; exact ⟨()⟩
   simp only [comp_apply]
   have hset_eq := hset (u.2 (SmTr u.1.stage w)) (vx (px (SmTr rS.stage w)))
     htype hne (GermKit.D.mk.inj hval).2
   refine hset_eq.trans ?_
   rw [hvx]
   have hval_abs : |(((q.val : ℚ) ^ (fe (SmTr je w)) : ℚ) : ℝ)| = Real.exp ((fe (SmTr je w) : ℝ) * Rl (q.val : ℝ)) := by
     rw [Rat.cast_zpow, Rat.cast_natCast, abs_of_pos (zpow_pos hq_pos _)]; rw [← Real.rpow_intCast, Real.rpow_def_of_pos hq_pos, mul_comm]
   rw [hval_abs]
   have hprod_nn : 0 <= (fe (SmTr je w) : ℝ) * Rl (q.val : ℝ) :=
     mul_nonneg (by exact_mod_cast hnn) hq_log_pos.le
   have heq_set : {t : ℝ | 0 <= t /\ Real.exp ((fe (SmTr je w) : ℝ) * Rl (q.val : ℝ)) <= Real.exp t} = Set.Ici ((fe (SmTr je w) : ℝ) * Rl (q.val : ℝ)) := by
     ext t; simp only [Set.mem_setOf_eq, Set.mem_Ici, Real.exp_le_exp]; exact ⟨λ h => h.2, λ h => ⟨hprod_nn.trans h, h⟩⟩
   rw [heq_set, csInf_Ici]
 have hlogH_hasSt : HasSt (T.logHouse / hnatToReal myN) d := by
   have hst := qEs q d
   have hdiv_eq : T.logHouse / hnatToReal myN = (hintToReal e / hnatToReal myN) * std (Rl (q.val : ℝ)) := by
     apply hyVal_injective
     rw [hrdv, hrmv, hrdv, hintToReal, hyVal_lift1, hve, hlogH, hvn, hvsf, gmc, gm2c, gm2c, gm2c, gce]
     exact eof λ w => by simp only [comp_apply, Nat.cast_mul]; ring
   rw [hdiv_eq]
   constructor
   · intro a ha
     have ha' : a / Rl (q.val : ℝ) < d / Rl (q.val : ℝ) := div_lt_div_of_pos_right ha hq_log_pos
     have h1 := hst.1 _ ha'
     have h2 : std (a / Rl (q.val : ℝ)) * std (Rl (q.val : ℝ)) ≤
         (hintToReal e / hnatToReal myN) * std (Rl (q.val : ℝ)) :=
       mlmr h1 (sls.mpr hq_log_pos.le)
     have h3 : (std (a / Rl (q.val : ℝ)) : HReal) * std (Rl (q.val : ℝ)) = std a := by
       apply hyVal_injective
       rw [hrmv, hvsf, hvsf, hvsf, gm2c, gce]; exact eof λ _ => div_mul_cancel₀ a hq_log_pos.ne'
     rwa [h3] at h2
   · intro b hb
     have hb' : d / Rl (q.val : ℝ) < b / Rl (q.val : ℝ) := div_lt_div_of_pos_right hb hq_log_pos
     have h1 := hst.2 _ hb'
     have h2 : (hintToReal e / hnatToReal myN) * std (Rl (q.val : ℝ)) ≤
         std (b / Rl (q.val : ℝ)) * std (Rl (q.val : ℝ)) :=
       mlmr h1 (sls.mpr hq_log_pos.le)
     have h3 : (std (b / Rl (q.val : ℝ)) : HReal) * std (Rl (q.val : ℝ)) = std b := by
       apply hyVal_injective
       rw [hrmv, hvsf, hvsf, hvsf, gm2c, gce]; exact eof λ _ => div_mul_cancel₀ b hq_log_pos.ne'
     rwa [h3] at h2
 have hcost : Op.cost mS.n T = d := hasSt_sts hlogH_hasSt
 have hbound : Grow2 T.logHouse (hnatToReal myN) := by
   obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (d + 1) (by norm_num : (1 : ℝ) < 2)
   refine ⟨m, ?_⟩
   have h2 : max (2 : HReal) |(2 : HReal)| = std 2 := by
     have hpos : (0 : HReal) <= std 2 := sls.mpr (by norm_num)
     change max (std 2) |std 2| = std 2; rw [abs_of_nonneg hpos, max_self]
   rw [h2, hrsp]
   have hle1 : T.logHouse / hnatToReal myN <= std (d + 1) := hlogH_hasSt.2 (d + 1) (by linarith)
   have hle2 : ∀ᶠ w in SmFl,
       |(fe (SmTr je w) : ℝ) * Rl (q.val : ℝ)| ≤
         (2 : ℝ) ^ m * |((wf w * wf w : ℕ) : ℝ)| := by
     have hdiv : ∀ᶠ w in SmFl, (fe (SmTr je w) : ℝ) * Rl (q.val : ℝ) / ((wf w * wf w : ℕ) : ℝ) <= d + 1 := by
       have h' : Germ.LiftRel (· <= ·) (hyVal (T.logHouse / hnatToReal myN)) (hyVal (std (d + 1))) := hle1
       rw [hrdv, hlogH, hvn, hvsf, gm2c, glrc] at h'; exact h'
     filter_upwards [hdiv, he_nonneg] with w hw hnn
     have hpos : (0 : ℝ) < ((wf w * wf w : ℕ) : ℝ) := by
       exact_mod_cast Nat.mul_pos (factorial_pos _) (factorial_pos _)
     have hprod_nn : 0 <= (fe (SmTr je w) : ℝ) * Rl (q.val : ℝ) :=
       mul_nonneg (by exact_mod_cast hnn) hq_log_pos.le
     rw [abs_of_nonneg hprod_nn, abs_of_pos hpos]
     have hmul : (fe (SmTr je w) : ℝ) * Rl (q.val : ℝ) <= (d + 1) * ((wf w * wf w : ℕ) : ℝ) :=
       (div_le_iff₀ hpos).mp hw
     exact hmul.trans (mlmr hm.le hpos.le)
   change Germ.LiftRel (· <= ·) (hyVal |T.logHouse|) (hyVal (std ((2 : ℝ) ^ m) * |hnatToReal myN|))
   rw [hrav, hrmv, hrav, hlogH, hvsf, hvn, gmc, gmc, gm2c, glrc]; exact hle2
 have hrank : Op.rank T = 1 := by
   change sts (hnatToReal T.rawRank / hnatToReal (hcard (fixed Unit))) = 1; rw [hfu, hso, div_one]
   let uFin := opIdxFinSeq mS.S
   let k2 := u.1.stage.joint uFin.1.stage
   let pA2 := Reidx.grow (ShelfModel.Stage.le_joint_left u.1.stage uFin.1.stage)
   let pF2 := Reidx.grow (ShelfModel.Stage.le_joint_right u.1.stage uFin.1.stage)
   let rkFn : SmS -> ℕ := λ i =>
     if hF : repSeq mS.S (uFin.1 (pF2 i)) = repSeq mS.S (u.1 (pA2 i)) then
       letI : Fintype (repSeq mS.S (u.1 (pA2 i))) :=
         cast (congrArg Fintype hF) (uFin.2 (pF2 i))
       Matrix.rank (λ a b => (u.2 (pA2 i) a b).coeff 1)
     else 0
   have hraw_eq : T.rawRank = germ k2 rkFn := rfl
   have hraw1 : hnatToReal T.rawRank = std 1 := by
     apply hyVal_injective
     rw [hnatToReal, hyVal_lift1, hraw_eq, hvg, hvsf, gmc, gce]
     have hw_mat2 : ∀ᶠ w in SmFl, GermKit.D.mk _ (u.2 (pA2 (SmTr k2 w))) = GermKit.D.mk _ (matSeq (SmTr rS.stage w)) := by
       filter_upwards [hw_mat, pA2.eqv] with w hw hp
       change pA2 (SmTr k2 w) = SmTr u.1.stage w at hp; rw [hp]; exact hw
     have hu2 : ∀ᶠ w in SmFl, u.1 (pA2 (SmTr k2 w)) = rS (SmTr rS.stage w) := by
       filter_upwards [pA2.eqv, u.1.eqv, rS.eqv] with w hp hu hr
       change pA2 (SmTr k2 w) = SmTr u.1.stage w at hp; rw [hp]; exact hu.trans hr.symm
     have hf2 : ∀ᶠ w in SmFl, uFin.1 (pF2 (SmTr k2 w)) = u.1 (pA2 (SmTr k2 w)) := by
       filter_upwards [pF2.eqv, uFin.1.eqv, pA2.eqv, u.1.eqv] with w hpf huf hpa hua
       change pF2 (SmTr k2 w) = SmTr uFin.1.stage w at hpf; change pA2 (SmTr k2 w) = SmTr u.1.stage w at hpa; rw [hpf, hpa]; exact huf.trans hua.symm
     filter_upwards [hw_mat2, hu2, hf2, hvx_eq, hunit_u, pA2.eqv] with w hval hu hf hvx hunit hpa
     have htypeF : repSeq mS.S (uFin.1 (pF2 (SmTr k2 w))) = repSeq mS.S (u.1 (pA2 (SmTr k2 w))) := congrArg (repSeq mS.S) hf
     have htypeR : repSeq mS.S (u.1 (pA2 (SmTr k2 w))) = repSeq mS.S (rS (SmTr rS.stage w)) := congrArg (repSeq mS.S) hu
     simp only [comp_apply, rkFn, dif_pos htypeF]
     have hne_c : vx (px (SmTr rS.stage w)) ≠ 0 := by
       rw [hvx]; exact zpow_ne_zero _ (by exact_mod_cast q.property.ne_zero)
     have hrank_diag : ∀ {I J : Type} [Fintype I] [DecidableEq J] (A : Matrix I I (MonoidAlgebra ℚ Gate))
         (c : ℚ) (hIJ : I = J) (hIU : I = Unit), HEq A (Matrix.diagonal (λ _ : J => MonoidAlgebra.single (1 : Gate) c)) →
         c ≠ 0 -> Matrix.rank (λ a b => (A a b).coeff 1) = 1 := by
       intro I J _ _ A c hIJ hIU hheq hc; subst hIJ; subst hIU; rw [eq_of_heq hheq]
       have hmat : (λ a b : Unit => (Matrix.diagonal (λ _ : Unit => MonoidAlgebra.single (1 : Gate) c) a b).coeff 1) = c • (1 : Matrix Unit Unit ℚ) := by
         ext a b
         cases a; cases b
         simp [Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single]
       rw [hmat]; unfold Matrix.rank
       have hsurj : Surjective ((c • (1 : Matrix Unit Unit ℚ)).mulVecLin) := by
         intro v
         refine ⟨c⁻¹ • v, ?_⟩
         rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]
       rw [range_eq_top.mpr hsurj, finrank_top, finrank_pi, Fintype.card_unique]
     have hunit2 : repSeq mS.S (u.1 (pA2 (SmTr k2 w))) = Unit := by
       change pA2 (SmTr k2 w) = SmTr u.1.stage w at hpa; rw [hpa]; exact hunit
     letI : Fintype (repSeq mS.S (u.1 (pA2 (SmTr k2 w)))) :=
       cast (congrArg Fintype htypeF) (uFin.2 (pF2 (SmTr k2 w)))
     letI : DecidableEq (repSeq mS.S (rS (SmTr rS.stage w))) := uDec.2 (pD _)
     have hrr := hrank_diag _ _ htypeR hunit2 (GermKit.D.mk.inj hval).2 hne_c
     exact_mod_cast hrr
   rw [hraw1]; exact sts_std 1
 exact ⟨⟨⟨{1}, Set.finite_singleton 1, hpure⟩, hintegral, hbound⟩, hpure, hrank, hcost⟩
lemma ocnn (T : mS.R) :
   letI := mS.field; 0 <= Op.cost mS.n T := by
 letI : Field mS.K := mS.field
 change 0 <= sts (T.logHouse / hnatToReal myN); unfold sts
 by_cases hbdd : BddAbove {a : ℝ | EmbedStd.up a <= T.logHouse / hnatToReal myN}
 · apply le_csSup hbdd
   change std 0 <= T.logHouse / hnatToReal myN
   let u := opUnpack T
   let lhFn : SmS -> ℝ := λ i =>
     sInf {c : ℝ | 0 <= c /\ ∀ a b g (v : Arch ℚ), ‖v ((u.2 i a b).coeff g)‖ <= Real.exp c}
   have hlh : T.logHouse = germ u.1.stage lhFn := rfl
   change Germ.LiftRel (· <= ·) (hyVal (std 0)) (hyVal (T.logHouse / hnatToReal myN)); rw [hvsf, hrdv, hlh, hvg, hvn, gm2c, glrc]
   exact eof λ w => div_nonneg (Real.sInf_nonneg λ c hc => hc.1) (by positivity)
 · rw [Real.sSup_of_not_bddAbove hbdd]
def U : Ultrafilter ℕ := Filter.hyperfilter ℕ
abbrev UF : Filter ℕ := U
abbrev T0 (f : ℕ -> ℝ) := Tendsto f UF (𝓝 0)
lemma Ueg (M : ℕ) : ∀ᶠ k in UF, M <= k := by
 have hfin : {k : ℕ | k < M}.Finite := Set.finite_lt_nat M
 have hcof : {k : ℕ | M <= k} ∈ Filter.cofinite := by
   rw [Filter.mem_cofinite]
   convert hfin using 1
   ext k; simp
 exact Filter.hyperfilter_le_cofinite hcof
structure DI : Type 2 where
 d : ℕ -> ℕ
 bdd : ∃ C : ℕ, ∀ᶠ k in UF, d k <= C * (k + 1)
 u : PUnit.{3} := PUnit.unit
abbrev Vc (n : ℕ) := Fin n -> ℚ
abbrev Fr (d : ℕ -> ℕ) := ∀ k : ℕ, Vc (k + 1) →ₗ[ℚ] Vc (d k)
def rkv (k : ℕ) {E : Type*} [ACG E] [Module ℚ E]
   (f : Vc (k + 1) →ₗ[ℚ] E) : ℝ :=
 (finrank ℚ (f.range) : ℝ) / ((k : ℝ) + 1)
lemma rknn (k : ℕ) {E : Type*} [ACG E] [Module ℚ E]
   (f : Vc (k + 1) →ₗ[ℚ] E) : 0 <= rkv k f := by
 unfold rkv; positivity
lemma rkz (k : ℕ) {E : Type*} [ACG E] [Module ℚ E] :
   rkv k (0 : Vc (k + 1) →ₗ[ℚ] E) = 0 := by
 unfold rkv; rw [LinearMap.range_zero, finrank_bot, Nat.cast_zero, zero_div]
lemma rkn (k : ℕ) {E : Type*} [ACG E] [Module ℚ E]
   (f : Vc (k + 1) →ₗ[ℚ] E) : rkv k (-f) = rkv k f := by
 unfold rkv
 have h : (-f).range = f.range := by
   ext y
   constructor
   · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
   · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
 rw [h]
lemma rkal (k : ℕ) {E : Type*} [ACG E] [Module ℚ E]
   [Module.Finite ℚ E] (f g : Vc (k + 1) →ₗ[ℚ] E) :
   rkv k (f + g) <= rkv k f + rkv k g := by
 unfold rkv; rw [← add_div]; apply dldr _ (by positivity)
 have hsub : (f + g).range <= f.range ⊔ g.range := by
   rintro y ⟨x, rfl⟩; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
 have h1 : finrank ℚ ((f + g).range) ≤
     finrank ℚ (f.range ⊔ g.range : SM E) :=
   finrank_mono hsub
 have h2 : finrank ℚ (f.range ⊔ g.range : SM E) ≤
     finrank ℚ (f.range) + finrank ℚ (g.range) := by
   have := sfsi (f.range) (g.range)
   omega
 exact_mod_cast (h1.trans h2)
lemma rkcl (k : ℕ) {E F : Type*} [ACG E] [Module ℚ E]
   [ACG F] [Module ℚ F] [Module.Finite ℚ E] [Module.Finite ℚ F]
   (T : E →ₗ[ℚ] F) (f : Vc (k + 1) →ₗ[ℚ] E) :
   rkv k (T.comp f) <= rkv k f := by
 unfold rkv; apply dldr _ (by positivity); rw [range_comp]
 exact_mod_cast finrank_map_le T (f.range)
lemma fmi {E F : Type*} [ACG E] [Module ℚ E]
   [ACG F] [Module ℚ F] (T : E →ₗ[ℚ] F) (hT : Injective T)
   (S : SM E) : finrank ℚ (S.map T) = finrank ℚ S :=
 (Submodule.equivMapOfInjective T hT S).finrank_eq.symm
lemma rkci (k : ℕ) {E F : Type*} [ACG E] [Module ℚ E]
   [ACG F] [Module ℚ F]
   (T : E →ₗ[ℚ] F) (hT : Injective T) (f : Vc (k + 1) →ₗ[ℚ] E) :
   rkv k (T.comp f) = rkv k f := by
 unfold rkv; congr 1; rw [range_comp, fmi T hT (f.range)]
lemma tzl {a b : ℕ -> ℝ}
   (ha : ∀ᶠ k in UF, 0 <= a k)
   (hab : ∀ᶠ k in UF, a k <= b k)
   (hb : Tendsto b UF (𝓝 0)) :
   Tendsto a UF (𝓝 0) :=
 tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ha hab
lemma tfsz {ι : Type*} (s : Finset ι) (g : ι -> ℕ -> ℝ)
   (h : ∀ i ∈ s, Tendsto (g i) UF (𝓝 0)) :
   T0 (λ k => ∑ i ∈ s, g i k) := by
 induction s using Finset.induction_on with
 | empty => simp only [sum_empty]; exact tendsto_const_nhds
 | @insert a s ha ih =>
   have h1 := h a (Finset.mem_insert_self a s)
   have h2 := ih λ i hi => h i (Finset.mem_insert_of_mem hi)
   have := h1.add h2
   simpa [sum_insert ha] using this
def nS (d : ℕ -> ℕ) : AddSubgroup (Fr d) :=
 { carrier := {f | Tendsto (λ k => rkv k (f k)) UF (𝓝 0)}, add_mem' := λ {f g} hf hg => by
     change Tendsto (λ k => rkv k (f k)) UF (𝓝 0) at hf; change Tendsto (λ k => rkv k (g k)) UF (𝓝 0) at hg; change Tendsto (λ k => rkv k (f k + g k)) UF (𝓝 0)
     refine tzl (eof λ k => rknn k _)
       (eof λ k => rkal k (f k) (g k)) ?_
     simpa using hf.add hg
   zero_mem' := by
     change Tendsto (λ k => rkv k (0 : Vc (k + 1) →ₗ[ℚ] Vc (d k))) UF (𝓝 0); simp only [rkz]; exact tendsto_const_nhds
   neg_mem' := λ {f} hf => by
     change Tendsto (λ k => rkv k (f k)) UF (𝓝 0) at hf; change Tendsto (λ k => rkv k (-f k)) UF (𝓝 0); simpa only [rkn] using hf }
structure Car (I : DI) : Type 1 where
 val : Fr I.d ⧸ nS I.d
def cEq (I : DI) : Car I ≃ (Fr I.d ⧸ nS I.d) where
 toFun := Car.val
 invFun := Car.mk
 left_inv _ := rfl
 right_inv _ := rfl
instance iAC (I : DI) : ACG (Car I) :=
 (cEq I).addCommGroup
def uAE (I : DI) : (Fr I.d ⧸ nS I.d) ≃+ Car I where
 toFun := Car.mk
 invFun := Car.val
 left_inv _ := rfl
 right_inv _ := rfl
 map_add' _ _ := rfl
def mkC (I : DI) : Fr I.d →+ Car I :=
 (uAE I).toAddMonoidHom.comp (QuotientAddGroup.mk' (nS I.d))
lemma mcs (I : DI) : Surjective (mkC I) :=
 (uAE I).surjective.comp QuotientAddGroup.mk_surjective
lemma mcz (I : DI) (f : Fr I.d) :
   mkC I f = 0 <-> f ∈ nS I.d := by
 change (uAE I) (QuotientAddGroup.mk' (nS I.d) f) = 0 <-> f ∈ nS I.d; rw [map_eq_zero_iff (uAE I) (uAE I).injective]; exact QuotientAddGroup.eq_zero_iff f
def pC {d e : ℕ -> ℕ} (T : ∀ k, Vc (d k) →ₗ[ℚ] Vc (e k)) :
   Fr d →+ Fr e where
 toFun f k := (T k).comp (f k)
 map_zero' := funext λ k => by simp
 map_add' f g := funext λ k => by simp [LinearMap.comp_add]
lemma pcmn {d e : ℕ -> ℕ} (T : ∀ k, Vc (d k) →ₗ[ℚ] Vc (e k)) :
   nS d <= (nS e).comap (pC T) := by
 intro f hf; change Tendsto (λ k => rkv k (f k)) UF (𝓝 0) at hf; change Tendsto (λ k => rkv k ((T k).comp (f k))) UF (𝓝 0); exact tzl (eof λ k => rknn k _)
   (eof λ k => rkcl k (T k) (f k)) hf
def lM {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) :
   Car I →+ Car J :=
 ((uAE J).toAddMonoidHom.comp
   (QuotientAddGroup.map (nS I.d) (nS J.d) (pC T) (pcmn T))).comp
   (uAE I).symm.toAddMonoidHom
lemma lmm {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) (f : Fr I.d) :
   lM T (mkC I f) = mkC J (pC T f) := rfl
lemma lmz (I J : DI) :
   lM (I := I) (J := J) (λ _ => 0) = 0 := by
 apply ame
 intro x
 obtain ⟨f, rfl⟩ := mcs I x; rw [lmm, AddMonoidHom.zero_apply]; exact (mcz J _).mpr (by
   change Tendsto (λ k => rkv k ((0 : Vc (I.d k) →ₗ[ℚ] Vc (J.d k)).comp (f k))) UF (𝓝 0); simp only [LinearMap.zero_comp, rkz]; exact tendsto_const_nhds)
lemma lma {I J : DI} (S T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) :
   lM (I := I) (J := J) (λ k => S k + T k) = lM S + lM T := by
 apply ame
 intro x
 obtain ⟨f, rfl⟩ := mcs I x; rw [AddMonoidHom.add_apply, lmm, lmm, lmm, ← map_add]; congr 1
lemma lmn {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) :
   lM (I := I) (J := J) (λ k => -T k) = -lM T := by
 apply ame
 intro x
 obtain ⟨f, rfl⟩ := mcs I x; rw [AddMonoidHom.neg_apply, lmm, lmm, ← map_neg]; congr 1
lemma lmid (I : DI) :
   lM (I := I) (J := I) (λ _ => LinearMap.id) = AddMonoidHom.id (Car I) := by
 apply ame
 intro x
 obtain ⟨f, rfl⟩ := mcs I x; rw [lmm, AddMonoidHom.id_apply]; rfl
lemma lmc {I J K : DI}
   (S : ∀ k, Vc (J.d k) →ₗ[ℚ] Vc (K.d k))
   (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) :
   lM (I := I) (J := K) (λ k => (S k).comp (T k)) = (lM S).comp (lM T) := by
 apply ame
 intro x
 obtain ⟨f, rfl⟩ := mcs I x; rw [AddMonoidHom.comp_apply, lmm, lmm, lmm]; rfl
def wS (I J : DI) : AddSubgroup (Car I →+ Car J) :=
 { carrier := {φ | ∃ T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k), φ = lM T}, add_mem' := λ {φ ψ} ⟨S, hS⟩ ⟨T, hT⟩ => ⟨λ k => S k + T k, by rw [lma, hS, hT]⟩
   zero_mem' := ⟨λ _ => 0, (lmz I J).symm⟩
   neg_mem' := λ {φ} ⟨T, hT⟩ => ⟨λ k => -T k, by rw [lmn, hT]⟩ }
abbrev SS (I : DI) := ∀ k : ℕ, SM (Vc (I.d k))
def sR (I : DI) (W : SS I) : AddSubgroup (Fr I.d) :=
 { carrier := {f | Tendsto (λ k => rkv k ((W k).mkQ.comp (f k))) UF (𝓝 0)}, add_mem' := λ {f g} hf hg => by
     change Tendsto (λ k => rkv k ((W k).mkQ.comp (f k))) UF (𝓝 0) at hf; change Tendsto (λ k => rkv k ((W k).mkQ.comp (g k))) UF (𝓝 0) at hg
     change Tendsto (λ k => rkv k ((W k).mkQ.comp (f k + g k))) UF (𝓝 0)
     refine tzl (eof λ k => rknn k _)
       (eof λ k => ?_) (by simpa using hf.add hg)
     have hcomp : (W k).mkQ.comp (f k + g k) = (W k).mkQ.comp (f k) + (W k).mkQ.comp (g k) :=
       LinearMap.comp_add _ _ _
     rw [hcomp]; exact rkal k ((W k).mkQ.comp (f k)) ((W k).mkQ.comp (g k))
   zero_mem' := by
     change Tendsto (λ k => rkv k ((W k).mkQ.comp 0)) UF (𝓝 0); simp only [LinearMap.comp_zero, rkz]; exact tendsto_const_nhds
   neg_mem' := λ {f} hf => by
     change Tendsto (λ k => rkv k ((W k).mkQ.comp (f k))) UF (𝓝 0) at hf; change Tendsto (λ k => rkv k ((W k).mkQ.comp (-f k))) UF (𝓝 0)
     simpa only [LinearMap.comp_neg, rkn] using hf }
lemma nslsr (I : DI) (W : SS I) :
   nS I.d <= sR I W := λ f hf => by
 change Tendsto (λ k => rkv k (f k)) UF (𝓝 0) at hf; exact tzl (eof λ k => rknn k _)
   (eof λ k => rkcl k (W k).mkQ (f k)) hf
def sG (I : DI) (W : SS I) : AddSubgroup (Car I) :=
 (sR I W).map (mkC I)
lemma msgm (I : DI) (W : SS I) (f : Fr I.d) :
   mkC I f ∈ sG I W <-> f ∈ sR I W := by
 constructor
 · rintro ⟨g, hg, hfg⟩
   have hdiff : f - g ∈ nS I.d := (mcz I (f - g)).mp (by
     rw [map_sub, hfg]; exact sub_self (mkC I f))
   have : f = (f - g) + g := by abel
   rw [this]; exact (sR I W).add_mem (nslsr I W hdiff) hg
 · intro hf
   exact ⟨f, hf, rfl⟩
lemma fmq {E : Type*} [ACG E] [Module ℚ E] [Module.Finite ℚ E]
   (A B : SM E) :
   finrank ℚ (A.map B.mkQ) + finrank ℚ (A ⊓ B : SM E) = finrank ℚ A := by
 have h1 := finrank_range_add_finrank_ker (B.mkQ.comp A.subtype)
 have hr : (B.mkQ.comp A.subtype).range = A.map B.mkQ := by
   rw [range_comp, range_subtype]
 have hk : (B.mkQ.comp A.subtype).ker = (A ⊓ B).comap A.subtype := by
   ext x; simp [mkr, Submodule.mkQ_apply, qmk0]
 have hkinj : finrank ℚ ((A ⊓ B).comap A.subtype) = finrank ℚ (A ⊓ B : SM E) := by
   have hmap : ((A ⊓ B).comap A.subtype).map A.subtype = A ⊓ B := by
     ext y; simp only [smm, smc, coe_subtype, mem_inf]
     constructor
     · rintro ⟨⟨x, hxA⟩, ⟨_, hxB⟩, rfl⟩; exact ⟨hxA, hxB⟩
     · rintro ⟨hyA, hyB⟩; exact ⟨⟨y, hyA⟩, ⟨hyA, hyB⟩, rfl⟩
   have hinj_eq := fmi A.subtype (injective_subtype A) ((A ⊓ B).comap A.subtype)
   rw [hmap] at hinj_eq; exact hinj_eq.symm
 rw [hr, hk, hkinj] at h1; exact h1
lemma fmqs {E : Type*} [ACG E] [Module ℚ E] [Module.Finite ℚ E]
   (A B : SM E) :
   (finrank ℚ (A.map B.mkQ) : ℝ) = (finrank ℚ (A ⊔ B : SM E) : ℝ) - (finrank ℚ B : ℝ) := by
 have h1 := fmq A B
 have h2 := sfsi A B
 have hnat : finrank ℚ (A.map B.mkQ) + finrank ℚ B = finrank ℚ (A ⊔ B : SM E) := by omega
 have hreal : (finrank ℚ (A.map B.mkQ) : ℝ) + (finrank ℚ B : ℝ) = (finrank ℚ (A ⊔ B : SM E) : ℝ) := by exact_mod_cast hnat
 linarith
lemma fmqt {E : Type*} [ACG E] [Module ℚ E] [Module.Finite ℚ E]
   (A B C : SM E) :
   finrank ℚ (A.map C.mkQ) ≤
     finrank ℚ (A.map B.mkQ) + finrank ℚ (B.map C.mkQ) := by
 have h1 := fmq A C
 have h2 := fmq A B
 have h3 := fmq (A ⊓ B) C
 have h4 : finrank ℚ ((A ⊓ B).map C.mkQ) <= finrank ℚ (B.map C.mkQ) :=
   finrank_mono (map_mono inf_le_right)
 have h5 : finrank ℚ ((A ⊓ B) ⊓ C : SM E) <= finrank ℚ (A ⊓ C : SM E) :=
   finrank_mono (inf_le_inf_right C inf_le_left)
 omega
lemma sstd (I : DI) (W : SS I) :
   ∃ r : ℝ, Tendsto (λ k => (finrank ℚ (W k) : ℝ) / ((k : ℝ) + 1)) UF (𝓝 r) := by
 obtain ⟨C, hC⟩ := I.bdd
 have hmem : {k : ℕ | (finrank ℚ (W k) : ℝ) / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) (C : ℝ)} ∈ UF := by
   filter_upwards [hC] with k hk
   refine ⟨by positivity, ?_⟩
   rw [div_le_iff₀ (by positivity)]
   have hle : finrank ℚ (W k) <= I.d k := by
     have h1 : finrank ℚ (W k) <= finrank ℚ (Vc (I.d k)) := finrank_le (W k)
     simpa [finrank_fin_fun] using h1
   have hle' : finrank ℚ (W k) <= C * (k + 1) := hle.trans hk
   exact_mod_cast hle'
 have hcomp : IsCompact (Set.Icc (0 : ℝ) (C : ℝ)) := isCompact_Icc
 obtain ⟨r, _, hr⟩ := hcomp.ultrafilter_le_nhds (U.map λ k => (finrank ℚ (W k) : ℝ) / ((k : ℝ) + 1)) (by
   rw [Filter.le_principal_iff]; exact hmem)
 exact ⟨r, hr⟩
def sW (I : DI) (W : SS I) : ℝ :=
 limUnder UF (λ k => (finrank ℚ (W k) : ℝ) / ((k : ℝ) + 1))
lemma tsw (I : DI) (W : SS I) :
   Tendsto (λ k => (finrank ℚ (W k) : ℝ) / ((k : ℝ) + 1)) UF (𝓝 (sW I W)) := by
 obtain ⟨r, hr⟩ := sstd I W
 have : sW I W = r := hr.limUnder_eq
 rwa [this]
lemma sgli (I : DI) (W₁ W₂ : SS I) :
   sG I W₁ <= sG I W₂ ↔
     Tendsto (λ k => (finrank ℚ ((W₁ k).map (W₂ k).mkQ) : ℝ) / ((k : ℝ) + 1)) UF (𝓝 0) := by
 constructor
 · intro hle
   obtain ⟨C, hC⟩ := I.bdd
   let piece (r : Fin C) : Fr I.d := λ k =>
     let e := Pi.basisFun ℚ (Fin (k + 1))
     let b := finBasis ℚ (W₁ k)
     e.constr ℚ λ j : Fin (k + 1) =>
       let idx := r.val * (k + 1) + j.val
       if h : idx < finrank ℚ (W₁ k) then (b ⟨idx, h⟩ : Vc (I.d k)) else 0
   have hpiece_mem (r : Fin C) : piece r ∈ sR I W₁ := by
     change Tendsto (λ k => rkv k ((W₁ k).mkQ.comp (piece r k))) UF (𝓝 0)
     have hzero (k : ℕ) : (W₁ k).mkQ.comp (piece r k) = 0 := by
       apply (Pi.basisFun ℚ (Fin (k + 1))).ext
       intro j; simp only [LinearMap.comp_apply, LinearMap.zero_apply, piece, Basis.constr_basis]
       split_ifs with h
       · exact (qmk0 (W₁ k)).mpr (finBasis ℚ (W₁ k) ⟨_, h⟩).property
       · exact map_zero _
     simp only [hzero, rkz]; exact tendsto_const_nhds
   have hpiece_in2 (r : Fin C) : piece r ∈ sR I W₂ :=
     (msgm I W₂ _).mp (hle ((msgm I W₁ _).mpr (hpiece_mem r)))
   have hsum_tend : Tendsto (λ k => ∑ r : Fin C, rkv k ((W₂ k).mkQ.comp (piece r k))) UF (𝓝 0) :=
     tfsz Finset.univ (λ r k => rkv k ((W₂ k).mkQ.comp (piece r k))) λ r _ => hpiece_in2 r
   refine tzl (eof λ k => by positivity) ?_ hsum_tend
   filter_upwards [hC] with k hk
   have hspan : W₁ k <= ⨆ r : Fin C, (piece r k).range := by
     let b := finBasis ℚ (W₁ k)
     have hdim_le : finrank ℚ (W₁ k) <= C * (k + 1) := by
       have h1 : finrank ℚ (W₁ k) <= finrank ℚ (Vc (I.d k)) := finrank_le _
       rw [finrank_fin_fun] at h1; exact h1.trans hk
     intro x hx
     have hx' : (⟨x, hx⟩ : W₁ k) = ∑ i : Fin (finrank ℚ (W₁ k)), b.repr ⟨x, hx⟩ i • b i :=
       (b.sum_repr ⟨x, hx⟩).symm
     have hx_coe : x = ∑ i : Fin (finrank ℚ (W₁ k)), b.repr ⟨x, hx⟩ i • (b i : Vc (I.d k)) := by
       have hval := congrArg Subtype.val hx'
       rw [Submodule.coe_sum] at hval; exact hval
     rw [hx_coe]
     refine Submodule.sum_mem _ λ i _ => Submodule.smul_mem _ _ ?_
     have hi_lt : i.val < C * (k + 1) := lt_of_lt_of_le i.isLt hdim_le
     have hr_lt : i.val / (k + 1) < C := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr hi_lt
     let r : Fin C := ⟨i.val / (k + 1), hr_lt⟩
     let j : Fin (k + 1) := ⟨i.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
     refine Submodule.mem_iSup_of_mem r ⟨Pi.basisFun ℚ (Fin (k + 1)) j, ?_⟩
     simp only [piece, Basis.constr_basis]
     have hidx : r.val * (k + 1) + j.val = i.val := by
       dsimp only [r, j]; rw [mul_comm]; exact Nat.div_add_mod i.val (k + 1)
     have hlt : r.val * (k + 1) + j.val < finrank ℚ (W₁ k) := hidx ▸ i.isLt
     rw [dif_pos hlt]
     have hfin : (⟨r.val * (k + 1) + j.val, hlt⟩ : Fin (finrank ℚ (W₁ k))) = i := Fin.ext hidx
     rw [hfin]
   have hmap_le : (W₁ k).map (W₂ k).mkQ <= ⨆ r : Fin C, ((W₂ k).mkQ.comp (piece r k)).range := by
     calc (W₁ k).map (W₂ k).mkQ
         <= (⨆ r : Fin C, (piece r k).range).map (W₂ k).mkQ := map_mono hspan
       _ = ⨆ r : Fin C, ((piece r k).range).map (W₂ k).mkQ := Submodule.map_iSup _ _
       _ = ⨆ r : Fin C, ((W₂ k).mkQ.comp (piece r k)).range := by
           congr 1; funext r; exact (range_comp _ _).symm
   let rng (r : Fin C) : SM (Vc (I.d k) ⧸ W₂ k) := ((W₂ k).mkQ.comp (piece r k)).range
   have hfin_iSup : ∀ (s : Finset (Fin C)), finrank ℚ ↥(s.sup rng) <= ∑ r ∈ s, finrank ℚ ↥(rng r) := by
     intro s
     induction s using Finset.induction_on with
     | empty => simp
     | @insert a s ha ih =>
       rw [Finset.sup_insert, sum_insert ha]
       have h2 := sfsi (rng a) (s.sup rng)
       omega
   have hfin_le : finrank ℚ ((W₁ k).map (W₂ k).mkQ) ≤
       ∑ r : Fin C, finrank ℚ ↥(rng r) := by
     calc finrank ℚ ((W₁ k).map (W₂ k).mkQ)
         <= finrank ℚ ↥((Finset.univ : Finset (Fin C)).sup rng) := by
           apply finrank_mono
           rw [Finset.sup_univ_eq_iSup]; exact hmap_le
       _ <= ∑ r : Fin C, finrank ℚ ↥(rng r) := hfin_iSup Finset.univ
   unfold rkv; rw [← Finset.sum_div]; apply dldr _ (by positivity)
   exact_mod_cast hfin_le
 · intro htend x hx
   obtain ⟨f, rfl⟩ := mcs I x; rw [msgm] at hx ⊢; change Tendsto (λ k => rkv k ((W₁ k).mkQ.comp (f k))) UF (𝓝 0) at hx
   change Tendsto (λ k => rkv k ((W₂ k).mkQ.comp (f k))) UF (𝓝 0)
   refine tzl (eof λ k => rknn k _)
     (eof λ k => ?_) (by simpa using hx.add htend)
   unfold rkv; rw [range_comp, range_comp, ← add_div]; apply dldr _ (by positivity)
   exact_mod_cast fmqt ((f k).range) (W₁ k) (W₂ k)
lemma swm (I : DI) {W₁ W₂ : SS I}
   (h : sG I W₁ <= sG I W₂) : sW I W₁ <= sW I W₂ := by
 have h0 := (sgli I W₁ W₂).mp h
 have h1 := tsw I W₁
 have h2 := tsw I W₂
 have hsup := tsw I (λ k => W₁ k ⊔ W₂ k)
 have hdiff : Tendsto (λ k => ((finrank ℚ (W₁ k ⊔ W₂ k : SM (Vc (I.d k))) : ℝ) - (finrank ℚ (W₂ k) : ℝ)) / ((k : ℝ) + 1)) UF (𝓝 0) := by
   simpa only [fmqs] using h0
 have hdiff2 : Tendsto (λ k => ((finrank ℚ (W₁ k ⊔ W₂ k : SM (Vc (I.d k))) : ℝ) / ((k : ℝ) + 1)) - ((finrank ℚ (W₂ k) : ℝ) / ((k : ℝ) + 1))) UF (𝓝 (sW I (λ k => W₁ k ⊔ W₂ k) - sW I W₂)) :=
   hsup.sub h2
 have hdiff_eq : sW I (λ k => W₁ k ⊔ W₂ k) - sW I W₂ = 0 :=
   tendsto_nhds_unique hdiff2 (by simpa only [sub_div] using hdiff)
 have hle_sup : sW I W₁ <= sW I (λ k => W₁ k ⊔ W₂ k) :=
   le_of_tendsto_of_tendsto h1 hsup (eof λ k => by
     apply dldr _ (by positivity)
     exact_mod_cast finrank_mono (le_sup_left (a := W₁ k) (b := W₂ k)))
 linarith
lemma swe (I : DI) {W₁ W₂ : SS I}
   (h : sG I W₁ = sG I W₂) : sW I W₁ = sW I W₂ :=
 le_antisymm (swm I h.le) (swm I h.ge)
lemma sgsm (I : DI) {W₁ W₂ : SS I}
   (h : sG I W₁ < sG I W₂) : sW I W₁ < sW I W₂ := by
 refine lt_of_le_of_ne (swm I h.le) λ heq => h.ne (le_antisymm h.le ?_)
 rw [sgli]
 have h12 := (sgli I W₁ W₂).mp h.le
 have h1 := tsw I W₁
 have h2 := tsw I W₂
 have hsup := tsw I (λ k => W₁ k ⊔ W₂ k)
 have hsup_eq : sW I (λ k => W₁ k ⊔ W₂ k) = sW I W₂ := by
   have hdiff : Tendsto (λ k => ((finrank ℚ (W₁ k ⊔ W₂ k : SM (Vc (I.d k))) : ℝ) / ((k : ℝ) + 1)) - ((finrank ℚ (W₂ k) : ℝ) / ((k : ℝ) + 1))) UF (𝓝 0) := by
     simpa only [fmqs, sub_div] using h12
   have hsub := tendsto_nhds_unique (hsup.sub h2) hdiff
   linarith
 have hgoal : Tendsto (λ k => ((finrank ℚ (W₂ k ⊔ W₁ k : SM (Vc (I.d k))) : ℝ) - (finrank ℚ (W₁ k) : ℝ)) / ((k : ℝ) + 1)) UF (𝓝 0) := by
   have hfun : (λ k => ((finrank ℚ (W₂ k ⊔ W₁ k : SM (Vc (I.d k))) : ℝ) - (finrank ℚ (W₁ k) : ℝ)) / ((k : ℝ) + 1)) = (λ k => ((finrank ℚ (W₁ k ⊔ W₂ k : SM (Vc (I.d k))) : ℝ) / ((k : ℝ) + 1)) - ((finrank ℚ (W₁ k) : ℝ) / ((k : ℝ) + 1))) := funext λ k => by
     rw [sup_comm (W₂ k) (W₁ k), sub_div]
   rw [hfun]
   have hsub := hsup.sub h1
   rw [hsup_eq, heq, sub_self] at hsub; exact hsub
 have hmk_eq : (λ k => (finrank ℚ ((W₂ k).map (W₁ k).mkQ) : ℝ) / ((k : ℝ) + 1)) = (λ k => ((finrank ℚ (W₂ k ⊔ W₁ k : SM (Vc (I.d k))) : ℝ) - (finrank ℚ (W₁ k) : ℝ)) / ((k : ℝ) + 1)) := funext λ k => by
   rw [fmqs]
 rw [hmk_eq]; exact hgoal
lemma decL {E : Type*} [ACG E] [Module ℚ E] [Module.Finite ℚ E]
   (k : ℕ) (W : SM E) (f : Vc (k + 1) →ₗ[ℚ] E) :
   ∃ g e : Vc (k + 1) →ₗ[ℚ] E, f = g + e /\ g.range <= W /\ finrank ℚ (e.range) = finrank ℚ ((f.range).map W.mkQ) := by
 obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
 let p : E →ₗ[ℚ] E := W.subtype.comp (Submodule.linearProjOfIsCompl W W' hW')
 let q : E →ₗ[ℚ] E := LinearMap.id - p
 refine ⟨p.comp f, q.comp f, ?_, ?_, ?_⟩
 · apply lme; intro x
   change f x = p (f x) + (f x - p (f x)); abel
 · rintro y ⟨x, rfl⟩; exact (Submodule.linearProjOfIsCompl W W' hW' (f x)).property
 · have hker : q.ker = W := by
     ext y; simp only [mkr, q, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, p, LinearMap.comp_apply, coe_subtype]
     constructor
     · intro h; rw [h]; exact (Submodule.linearProjOfIsCompl W W' hW' y).property
     · intro hy
       have hproj : Submodule.linearProjOfIsCompl W W' hW' y = ⟨y, hy⟩ :=
         Submodule.linearProjOfIsCompl_apply_left hW' ⟨y, hy⟩
       exact (congrArg Subtype.val hproj).symm
   have h1 := finrank_range_add_finrank_ker (q.comp (f.range).subtype)
   have h2 := fmq (f.range) W
   have hr : (q.comp (LinearMap.range f).subtype).range = (q.comp f).range := by
     rw [range_comp, range_subtype, range_comp]
   have hk : finrank ℚ ((q.comp (f.range).subtype).ker) = finrank ℚ (f.range ⊓ W : SM E) := by
     have hker_eq : (q.comp (f.range).subtype).ker = (f.range ⊓ W).comap (f.range).subtype := by
       ext ⟨y, hy⟩; simp only [mkr, LinearMap.comp_apply, coe_subtype, smc, mem_inf]
       have hmem : q y = 0 <-> y ∈ W := by rw [← mkr, hker]
       exact hmem.trans ⟨λ h => ⟨hy, h⟩, λ h => h.2⟩
     rw [hker_eq]
     have hmap : ((f.range ⊓ W).comap (f.range).subtype).map (f.range).subtype = f.range ⊓ W := by
       ext y; simp only [smm, smc, coe_subtype, mem_inf]
       constructor
       · rintro ⟨⟨x, hx⟩, ⟨_, hxW⟩, rfl⟩; exact ⟨hx, hxW⟩
       · rintro ⟨hy1, hy2⟩; exact ⟨⟨y, hy1⟩, ⟨hy1, hy2⟩, rfl⟩
     have hinj_eq := fmi (f.range).subtype (injective_subtype _)
       ((f.range ⊓ W).comap (f.range).subtype)
     rw [hmap] at hinj_eq; exact hinj_eq.symm
   rw [hr, hk] at h1; omega
lemma sgb (I : DI) : sG I (λ _ => ⊥) = ⊥ := by
 ext x
 obtain ⟨f, rfl⟩ := mcs I x; rw [msgm, AddSubgroup.mem_bot, mcz]
 have hmk : ∀ k, rkv k ((⊥ : SM (Vc (I.d k))).mkQ.comp (f k)) = rkv k (f k) := λ k => by
   apply rkci
   rw [← LinearMap.ker_eq_bot, ker_mkQ]
 change Tendsto (λ k => rkv k ((⊥ : SM (Vc (I.d k))).mkQ.comp (f k))) UF (𝓝 0) ↔
   Tendsto (λ k => rkv k (f k)) UF (𝓝 0)
 simp only [hmk]
lemma sgt (I : DI) : sG I (λ _ => ⊤) = ⊤ := by
 ext x
 obtain ⟨f, rfl⟩ := mcs I x; simp only [amt, iff_true, msgm]; change Tendsto (λ k => rkv k ((⊤ : SM (Vc (I.d k))).mkQ.comp (f k))) UF (𝓝 0)
 have hz : ∀ k, (⊤ : SM (Vc (I.d k))).mkQ.comp (f k) = 0 := λ k => by
   ext v; exact (qmk0 _).mpr trivial
 simp only [hz, rkz]; exact tendsto_const_nhds
lemma sgi (I : DI) (W₁ W₂ : SS I) :
   sG I W₁ ⊓ sG I W₂ = sG I (λ k => W₁ k ⊓ W₂ k) := by
 ext x
 obtain ⟨f, rfl⟩ := mcs I x; simp only [AddSubgroup.mem_inf, msgm]
 constructor
 · rintro ⟨h1, h2⟩
   change Tendsto (λ k => rkv k ((W₁ k).mkQ.comp (f k))) UF (𝓝 0) at h1; change Tendsto (λ k => rkv k ((W₂ k).mkQ.comp (f k))) UF (𝓝 0) at h2
   change Tendsto (λ k => rkv k ((W₁ k ⊓ W₂ k).mkQ.comp (f k))) UF (𝓝 0)
   refine tzl (eof λ k => rknn k _)
     (eof λ k => ?_) (by simpa using h1.add h2)
   unfold rkv; rw [range_comp, range_comp, range_comp, ← add_div]; apply dldr _ (by positivity)
   have hA1 := fmq ((f k).range) (W₁ k)
   have hA2 := fmq ((f k).range) (W₂ k)
   have hA12 := fmq ((f k).range) (W₁ k ⊓ W₂ k)
   have hsup := sfsi
     ((f k).range ⊓ W₁ k) ((f k).range ⊓ W₂ k)
   have hle : finrank ℚ (((f k).range ⊓ W₁ k) ⊔ ((f k).range ⊓ W₂ k) : SM _) ≤
       finrank ℚ ((f k).range) :=
     finrank_mono (sup_le inf_le_left inf_le_left)
   have hinf_eq : ((f k).range ⊓ W₁ k) ⊓ ((f k).range ⊓ W₂ k) = (f k).range ⊓ (W₁ k ⊓ W₂ k) := by
     ext v; simp [and_left_comm, and_comm, and_assoc]
   rw [hinf_eq] at hsup
   exact_mod_cast (show finrank ℚ (((f k).range).map (W₁ k ⊓ W₂ k).mkQ) ≤
       finrank ℚ (((f k).range).map (W₁ k).mkQ) + finrank ℚ (((f k).range).map (W₂ k).mkQ) by omega)
 · intro h12
   change Tendsto (λ k => rkv k ((W₁ k ⊓ W₂ k).mkQ.comp (f k))) UF (𝓝 0) at h12
   constructor
   · refine tzl (eof λ k => rknn k _)
       (eof λ k => ?_) h12
     unfold rkv; rw [range_comp, range_comp]; apply dldr _ (by positivity)
     have h1 := fmq ((f k).range) (W₁ k)
     have h2 := fmq ((f k).range) (W₁ k ⊓ W₂ k)
     have hm : finrank ℚ ((f k).range ⊓ (W₁ k ⊓ W₂ k) : SM _) ≤
         finrank ℚ ((f k).range ⊓ W₁ k : SM _) :=
       finrank_mono (inf_le_inf_left _ inf_le_left)
     exact_mod_cast (show finrank ℚ (((f k).range).map (W₁ k).mkQ) ≤
         finrank ℚ (((f k).range).map (W₁ k ⊓ W₂ k).mkQ) by omega)
   · refine tzl (eof λ k => rknn k _)
       (eof λ k => ?_) h12
     unfold rkv; rw [range_comp, range_comp]; apply dldr _ (by positivity)
     have h1 := fmq ((f k).range) (W₂ k)
     have h2 := fmq ((f k).range) (W₁ k ⊓ W₂ k)
     have hm : finrank ℚ ((f k).range ⊓ (W₁ k ⊓ W₂ k) : SM _) ≤
         finrank ℚ ((f k).range ⊓ W₂ k : SM _) :=
       finrank_mono (inf_le_inf_left _ inf_le_right)
     exact_mod_cast (show finrank ℚ (((f k).range).map (W₂ k).mkQ) ≤
         finrank ℚ (((f k).range).map (W₁ k ⊓ W₂ k).mkQ) by omega)
lemma sgs (I : DI) (W₁ W₂ : SS I) :
   sG I W₁ ⊔ sG I W₂ = sG I (λ k => W₁ k ⊔ W₂ k) := by
 apply le_antisymm
 · refine sup_le ?_ ?_
   · rw [sgli]
     have hz : ∀ k, (W₁ k).map (W₁ k ⊔ W₂ k).mkQ = ⊥ := λ k => by
       rw [Submodule.eq_bot_iff]; rintro _ ⟨v, hv, rfl⟩; exact (qmk0 _).mpr (Submodule.mem_sup_left hv)
     have hz' : (λ k => (finrank ℚ ((W₁ k).map (W₁ k ⊔ W₂ k).mkQ) : ℝ) / ((k : ℝ) + 1)) = λ _ => 0 := by
       funext k; rw [hz k, finrank_bot, Nat.cast_zero, zero_div]
     rw [hz']; exact tendsto_const_nhds
   · rw [sgli]
     have hz : ∀ k, (W₂ k).map (W₁ k ⊔ W₂ k).mkQ = ⊥ := λ k => by
       rw [Submodule.eq_bot_iff]; rintro _ ⟨v, hv, rfl⟩; exact (qmk0 _).mpr (Submodule.mem_sup_right hv)
     have hz' : (λ k => (finrank ℚ ((W₂ k).map (W₁ k ⊔ W₂ k).mkQ) : ℝ) / ((k : ℝ) + 1)) = λ _ => 0 := by
       funext k; rw [hz k, finrank_bot, Nat.cast_zero, zero_div]
     rw [hz']; exact tendsto_const_nhds
 · intro x hx
   obtain ⟨f, rfl⟩ := mcs I x; rw [msgm] at hx; change Tendsto (λ k => rkv k ((W₁ k ⊔ W₂ k).mkQ.comp (f k))) UF (𝓝 0) at hx
   choose g e hfe hg he using λ k => decL k (W₁ k ⊔ W₂ k) (f k)
   have hsplit : ∀ k, ∃ g₁ g₂ : Vc (k + 1) →ₗ[ℚ] Vc (I.d k), g k = g₁ + g₂ /\ g₁.range <= W₁ k /\ g₂.range <= W₂ k := by
     intro k
     let B := Pi.basisFun ℚ (Fin (k + 1))
     have hmem (j : Fin (k + 1)) : ∃ u ∈ W₁ k, ∃ v ∈ W₂ k, g k (B j) = u + v := by
       have := hg k ⟨B j, rfl⟩
       rcases Submodule.mem_sup.mp this with ⟨u, hu, v, hv, huv⟩; exact ⟨u, hu, v, hv, huv.symm⟩
     choose u hu v hv huv using hmem
     refine ⟨B.constr ℚ u, B.constr ℚ v, ?_, ?_, ?_⟩
     · apply B.ext; intro j; simp [Basis.constr_basis, huv j]
     · rintro y ⟨w, rfl⟩
       rw [← B.sum_repr w, map_sum]
       refine Submodule.sum_mem _ λ j _ => ?_
       rw [map_smul, Basis.constr_basis]; exact Submodule.smul_mem _ _ (hu j)
     · rintro y ⟨w, rfl⟩
       rw [← B.sum_repr w, map_sum]
       refine Submodule.sum_mem _ λ j _ => ?_
       rw [map_smul, Basis.constr_basis]; exact Submodule.smul_mem _ _ (hv j)
   choose g₁ g₂ hgg hg₁ hg₂ using hsplit
   have he_null : e ∈ nS I.d := by
     change Tendsto (λ k => rkv k (e k)) UF (𝓝 0)
     have heq : ∀ k, rkv k (e k) = rkv k ((W₁ k ⊔ W₂ k).mkQ.comp (f k)) := λ k => by
       unfold rkv; rw [range_comp, he k]
     simp only [heq]; exact hx
   have hmk_eq : mkC I f = mkC I g₁ + mkC I g₂ := by
     rw [← map_add]
     have hdiff : f - (g₁ + g₂) = e := funext λ k => by
       change f k - (g₁ k + g₂ k) = e k; rw [hfe k, hgg k]; abel
     have hsub_zero : mkC I f - mkC I (g₁ + g₂) = 0 := by
       rw [← map_sub, hdiff]; exact (mcz I e).mpr he_null
     exact sub_eq_zero.mp hsub_zero
   rw [hmk_eq]
   refine AddSubgroup.add_mem_sup ((msgm I W₁ g₁).mpr ?_) ((msgm I W₂ g₂).mpr ?_)
   · have hz (k : ℕ) : (W₁ k).mkQ.comp (g₁ k) = 0 := by
       apply lme; intro w; exact (qmk0 _).mpr (hg₁ k ⟨w, rfl⟩)
     change Tendsto (λ k => rkv k ((W₁ k).mkQ.comp (g₁ k))) UF (𝓝 0)
     have hz' : (λ k => rkv k ((W₁ k).mkQ.comp (g₁ k))) = λ _ => 0 := funext λ k => by rw [hz k, rkz]
     rw [hz']; exact tendsto_const_nhds
   · have hz (k : ℕ) : (W₂ k).mkQ.comp (g₂ k) = 0 := by
       apply lme; intro w; exact (qmk0 _).mpr (hg₂ k ⟨w, rfl⟩)
     change Tendsto (λ k => rkv k ((W₂ k).mkQ.comp (g₂ k))) UF (𝓝 0)
     have hz' : (λ k => rkv k ((W₂ k).mkQ.comp (g₂ k))) = λ _ => 0 := funext λ k => by rw [hz k, rkz]
     rw [hz']; exact tendsto_const_nhds
lemma sgm {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) (W : SS I) :
   (sG I W).map (lM T) = sG J (λ k => (W k).map (T k)) := by
 ext y
 obtain ⟨f, rfl⟩ := mcs J y
 constructor
 · rintro ⟨x, hx, hxy⟩
   obtain ⟨g, rfl⟩ := mcs I x
   have hgx : mkC I g ∈ sG I W := hx
   rw [msgm] at hgx; change Tendsto (λ k => rkv k ((W k).mkQ.comp (g k))) UF (𝓝 0) at hgx; rw [lmm] at hxy; rw [← hxy, msgm]
   change Tendsto (λ k => rkv k (((W k).map (T k)).mkQ.comp ((T k).comp (g k)))) UF (𝓝 0)
   refine tzl (eof λ k => rknn k _)
     (eof λ k => ?_) hgx
   unfold rkv; rw [range_comp, range_comp, range_comp]; apply dldr _ (by positivity)
   let φ : (Vc (I.d k) ⧸ W k) →ₗ[ℚ] (Vc (J.d k) ⧸ (W k).map (T k)) :=
     Submodule.mapQ (W k) ((W k).map (T k)) (T k) (by intro v hv; exact ⟨v, hv, rfl⟩)
   have hcomp : (((g k).range).map (T k)).map ((W k).map (T k)).mkQ = (((g k).range).map (W k).mkQ).map φ := by
     rw [← map_comp, ← map_comp]; rfl
   rw [hcomp]
   exact_mod_cast finrank_map_le φ _
 · intro hf
   rw [msgm] at hf; change Tendsto (λ k => rkv k (((W k).map (T k)).mkQ.comp (f k))) UF (𝓝 0) at hf
   choose g e hfe hg he using λ k => decL k ((W k).map (T k)) (f k)
   have hlift : ∀ k, ∃ h : Vc (k + 1) →ₗ[ℚ] Vc (I.d k), (T k).comp h = g k /\ h.range <= W k := by
     intro k
     let B := Pi.basisFun ℚ (Fin (k + 1))
     have hmem (j : Fin (k + 1)) : ∃ u ∈ W k, T k u = g k (B j) := by
       obtain ⟨u, hu, huv⟩ := hg k ⟨B j, rfl⟩; exact ⟨u, hu, huv⟩
     choose u hu huv using hmem
     refine ⟨B.constr ℚ u, ?_, ?_⟩
     · apply B.ext; intro j; simp [Basis.constr_basis, huv j]
     · rintro z ⟨w, rfl⟩
       rw [← B.sum_repr w, map_sum]
       refine Submodule.sum_mem _ λ j _ => ?_
       rw [map_smul, Basis.constr_basis]; exact Submodule.smul_mem _ _ (hu j)
   choose h hTh hhW using hlift
   have he_null : e ∈ nS J.d := by
     change Tendsto (λ k => rkv k (e k)) UF (𝓝 0)
     have heq : ∀ k, rkv k (e k) = rkv k (((W k).map (T k)).mkQ.comp (f k)) := λ k => by
       unfold rkv; rw [range_comp, he k]
     simp only [heq]; exact hf
   refine ⟨mkC I h, (msgm I W h).mpr ?_, ?_⟩
   · have hz (k : ℕ) : (W k).mkQ.comp (h k) = 0 := by
       apply lme; intro w; exact (qmk0 _).mpr (hhW k ⟨w, rfl⟩)
     change Tendsto (λ k => rkv k ((W k).mkQ.comp (h k))) UF (𝓝 0)
     have hz' : (λ k => rkv k ((W k).mkQ.comp (h k))) = λ _ => 0 := funext λ k => by rw [hz k, rkz]
     rw [hz']; exact tendsto_const_nhds
   · rw [lmm]
     have hdiff : f - pC T h = e := funext λ k => by
       change f k - (T k).comp (h k) = e k; rw [hfe k, hTh k]; abel
     have hsub_zero : mkC J f - mkC J (pC T h) = 0 := by
       rw [← map_sub, hdiff]; exact (mcz J e).mpr he_null
     exact (sub_eq_zero.mp hsub_zero).symm
lemma sgc {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) (W : SS J) :
   (sG J W).comap (lM T) = sG I (λ k => (W k).comap (T k)) := by
 ext x
 obtain ⟨f, rfl⟩ := mcs I x; simp only [AddSubgroup.mem_comap, lmm, msgm]
 have hrk : ∀ k, rkv k ((W k).mkQ.comp ((T k).comp (f k))) = rkv k (((W k).comap (T k)).mkQ.comp (f k)) := by
   intro k
   let φ : (Vc (I.d k) ⧸ (W k).comap (T k)) →ₗ[ℚ] (Vc (J.d k) ⧸ W k) :=
     Submodule.mapQ ((W k).comap (T k)) (W k) (T k) (λ _ h => h)
   have hinj : Injective φ := by
     rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
     obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
     have hqv : Submodule.Quotient.mk (T k v) = (0 : Vc (J.d k) ⧸ W k) := hq
     have hv_mem : T k v ∈ W k := (qmk0 (W k)).mp hqv
     exact (qmk0 ((W k).comap (T k))).mpr hv_mem
   have hcomp : (W k).mkQ.comp ((T k).comp (f k)) = φ.comp (((W k).comap (T k)).mkQ.comp (f k)) := by
     ext w; rfl
   rw [hcomp]; exact rkci k φ hinj _
 change Tendsto (λ k => rkv k ((W k).mkQ.comp ((T k).comp (f k)))) UF (𝓝 0) ↔
   Tendsto (λ k => rkv k (((W k).comap (T k)).mkQ.comp (f k))) UF (𝓝 0)
 simp only [hrk]
lemma lmk {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) :
   (lM T).ker = sG I (λ k => (T k).ker) := by
 have h1 : (lM T).ker = (⊥ : AddSubgroup (Car J)).comap (lM T) := rfl
 rw [h1, ← sgb J, sgc]; rfl
lemma lmr {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) :
   (lM T).range = sG J (λ k => (T k).range) := by
 have h1 : (lM T).range = (⊤ : AddSubgroup (Car I)).map (lM T) := by
   ext y; simp
 rw [h1, ← sgt I, sgm]; congr 1; funext k; simp
def pAdm (I : DI) (S : AddSubgroup (Car I)) : Prop :=
 ∃ W : SS I, S = sG I W
def pWt (I : DI) (S : AddSubgroup (Car I)) : ℝ :=
 if h : pAdm I S then sW I h.choose else 0
lemma pWsg (I : DI) (W : SS I) :
   pWt I (sG I W) = sW I W := by
 have h : pAdm I (sG I W) := ⟨W, rfl⟩
 unfold pWt; rw [dif_pos h]; exact swe I h.choose_spec.symm
lemma pAdm_bot (I : DI) : pAdm I ⊥ := ⟨λ _ => ⊥, (sgb I).symm⟩
lemma pAdm_top (I : DI) : pAdm I ⊤ := ⟨λ _ => ⊤, (sgt I).symm⟩
lemma pAdm_inf (I : DI) {S₁ S₂} (h₁ : pAdm I S₁) (h₂ : pAdm I S₂) :
   pAdm I (S₁ ⊓ S₂) := by
 rcases h₁ with ⟨W₁, rfl⟩; rcases h₂ with ⟨W₂, rfl⟩; exact ⟨λ k => W₁ k ⊓ W₂ k, sgi I W₁ W₂⟩
lemma pAdm_sup (I : DI) {S₁ S₂} (h₁ : pAdm I S₁) (h₂ : pAdm I S₂) :
   pAdm I (S₁ ⊔ S₂) := by
 rcases h₁ with ⟨W₁, rfl⟩; rcases h₂ with ⟨W₂, rfl⟩; exact ⟨λ k => W₁ k ⊔ W₂ k, sgs I W₁ W₂⟩
lemma pWt_bot (I : DI) : pWt I ⊥ = 0 := by
 rw [← sgb I, pWsg]
 have hz : Tendsto (λ k => (finrank ℚ (⊥ : SM (Vc (I.d k))) : ℝ) / ((k : ℝ) + 1))
     UF (𝓝 0) := by
   simp only [finrank_bot, Nat.cast_zero, zero_div]; exact tendsto_const_nhds
 exact tendsto_nhds_unique (tsw I _) hz
lemma pWt_mono (I : DI) {S₁ S₂} (h₁ : pAdm I S₁) (h₂ : pAdm I S₂) (hle : S₁ <= S₂) :
   pWt I S₁ <= pWt I S₂ := by
 rcases h₁ with ⟨W₁, rfl⟩; rcases h₂ with ⟨W₂, rfl⟩; rw [pWsg, pWsg]; exact swm I hle
lemma pWt_val (I : DI) {S₁ S₂} (h₁ : pAdm I S₁) (h₂ : pAdm I S₂) :
   pWt I (S₁ ⊓ S₂) + pWt I (S₁ ⊔ S₂) = pWt I S₁ + pWt I S₂ := by
 rcases h₁ with ⟨W₁, rfl⟩; rcases h₂ with ⟨W₂, rfl⟩; rw [sgi, sgs, pWsg, pWsg, pWsg, pWsg]
 have hL := (tsw I (λ k => W₁ k ⊓ W₂ k)).add (tsw I (λ k => W₁ k ⊔ W₂ k))
 have hR := (tsw I W₁).add (tsw I W₂)
 have heq : (λ k => (finrank ℚ (W₁ k ⊓ W₂ k : SM (Vc (I.d k))) : ℝ) / ((k : ℝ) + 1) + (finrank ℚ (W₁ k ⊔ W₂ k : SM (Vc (I.d k))) : ℝ) / ((k : ℝ) + 1)) = (λ k => (finrank ℚ (W₁ k) : ℝ) / ((k : ℝ) + 1) + (finrank ℚ (W₂ k) : ℝ) / ((k : ℝ) + 1)) := by
   funext k; rw [← add_div, ← add_div]; congr 1
   have hnat := sfsi (W₁ k) (W₂ k)
   have hreal : (finrank ℚ (W₁ k ⊔ W₂ k : SM (Vc (I.d k))) : ℝ) + (finrank ℚ (W₁ k ⊓ W₂ k : SM (Vc (I.d k))) : ℝ) = (finrank ℚ (W₁ k) : ℝ) + (finrank ℚ (W₂ k) : ℝ) := by exact_mod_cast hnat
   linarith
 rw [heq] at hL; exact tendsto_nhds_unique hL hR
lemma pAdm_map {I J : DI} {φ : Car I →+ Car J} {S}
   (hφ : φ ∈ wS I J) (hS : pAdm I S) : pAdm J (S.map φ) := by
 rcases hφ with ⟨T, rfl⟩; rcases hS with ⟨W, rfl⟩; exact ⟨λ k => (W k).map (T k), sgm T W⟩
lemma pAdm_comap {I J : DI} {φ : Car I →+ Car J} {S}
   (hφ : φ ∈ wS I J) (hS : pAdm J S) : pAdm I (S.comap φ) := by
 rcases hφ with ⟨T, rfl⟩; rcases hS with ⟨W, rfl⟩; exact ⟨λ k => (W k).comap (T k), sgc T W⟩
lemma pWt_map {I J : DI} {φ : Car I →+ Car J} {S}
   (hφ : φ ∈ wS I J) (hS : pAdm I S) :
   pWt J (S.map φ) + pWt I (S ⊓ φ.ker) = pWt I S := by
 rcases hφ with ⟨T, rfl⟩; rcases hS with ⟨W, rfl⟩; rw [sgm, lmk, sgi, pWsg, pWsg, pWsg]
 have hL := (tsw J (λ k => (W k).map (T k))).add (tsw I (λ k => W k ⊓ (T k).ker))
 have hR := tsw I W
 have heq : (λ k => (finrank ℚ ((W k).map (T k)) : ℝ) / ((k : ℝ) + 1) + (finrank ℚ (W k ⊓ (T k).ker : SM (Vc (I.d k))) : ℝ) / ((k : ℝ) + 1)) = (λ k => (finrank ℚ (W k) : ℝ) / ((k : ℝ) + 1)) := by
   funext k; rw [← add_div]; congr 1
   have h1 := finrank_range_add_finrank_ker ((T k).comp (W k).subtype)
   have hr : ((T k).comp (W k).subtype).range = (W k).map (T k) := by
     rw [range_comp, range_subtype]
   have hk : finrank ℚ (((T k).comp (W k).subtype).ker) = finrank ℚ (W k ⊓ (T k).ker : SM (Vc (I.d k))) := by
     have hkeq : ((T k).comp (W k).subtype).ker = (W k ⊓ (T k).ker).comap (W k).subtype := by
       ext ⟨v, hv⟩; simp [lmk, mem_inf]
     rw [hkeq]
     have hmap : ((W k ⊓ (T k).ker).comap (W k).subtype).map (W k).subtype = W k ⊓ (T k).ker := by
       ext v; simp only [smm, smc, coe_subtype, mem_inf]
       exact ⟨λ ⟨⟨x, hx⟩, ⟨_, hxk⟩, hxveq⟩ => hxveq ▸ ⟨hx, hxk⟩, λ ⟨hv1, hv2⟩ => ⟨⟨v, hv1⟩, ⟨hv1, hv2⟩, rfl⟩⟩
     have hinj_eq := fmi (W k).subtype (injective_subtype _)
       ((W k ⊓ (T k).ker).comap (W k).subtype)
     rw [hmap] at hinj_eq; exact hinj_eq.symm
   rw [hr, hk] at h1
   exact_mod_cast h1
 rw [heq] at hL; exact tendsto_nhds_unique hL hR
def zI : DI := ⟨λ _ => 0, ⟨0, eof λ _ => by simp⟩, PUnit.unit⟩
lemma pSub {I : DI} {S : AddSubgroup (Car I)} (hS : pAdm I S) :
   ∃ (J : DI) (φ : Car J →+ Car I), φ ∈ wS J I /\ Injective φ /\ φ.range = S := by
 rcases hS with ⟨W, rfl⟩
 let e : ℕ -> ℕ := λ k => finrank ℚ (W k)
 have he_bdd : ∃ C : ℕ, ∀ᶠ k in UF, e k <= C * (k + 1) := by
   obtain ⟨C, hC⟩ := I.bdd
   refine ⟨C, hC.mono λ k hk => ?_⟩
   have h1 : finrank ℚ (W k) <= finrank ℚ (Vc (I.d k)) := finrank_le _
   rw [finrank_fin_fun] at h1; exact h1.trans hk
 let J : DI := ⟨e, he_bdd, PUnit.unit⟩
 let T : ∀ k, Vc (e k) →ₗ[ℚ] Vc (I.d k) := λ k =>
   (W k).subtype.comp (finBasis ℚ (W k)).equivFun.symm.toLinearMap
 have hT_inj (k : ℕ) : Injective (T k) :=
   (injective_subtype _).comp (finBasis ℚ (W k)).equivFun.symm.injective
 have hT_range (k : ℕ) : (T k).range = W k := by
   rw [range_comp, LinearEquiv.range, Submodule.map_top, range_subtype]
 refine ⟨J, lM T, ⟨T, rfl⟩, ?_, ?_⟩
 · rw [injective_iff_map_eq_zero]
   intro x hx
   obtain ⟨f, rfl⟩ := mcs J x; rw [lmm, mcz] at hx; rw [mcz]
   have heq : ∀ k, rkv k ((T k).comp (f k)) = rkv k (f k) := λ k =>
     rkci k (T k) (hT_inj k) (f k)
   change Tendsto (λ k => rkv k ((T k).comp (f k))) UF (𝓝 0) at hx; change Tendsto (λ k => rkv k (f k)) UF (𝓝 0); simpa only [heq] using hx
 · rw [lmr]
   congr 1; funext k; exact hT_range k
lemma pQuo {I : DI} {S : AddSubgroup (Car I)} (hS : pAdm I S) :
   ∃ (J : DI) (φ : Car I →+ Car J), φ ∈ wS I J /\ Surjective φ /\ φ.ker = S := by
 rcases hS with ⟨W, rfl⟩
 let e : ℕ -> ℕ := λ k => finrank ℚ (Vc (I.d k) ⧸ W k)
 have he_bdd : ∃ C : ℕ, ∀ᶠ k in UF, e k <= C * (k + 1) := by
   obtain ⟨C, hC⟩ := I.bdd
   refine ⟨C, hC.mono λ k hk => ?_⟩
   have h1 := Submodule.finrank_quotient_add_finrank (W k)
   have h2 : finrank ℚ (Vc (I.d k)) = I.d k := finrank_fin_fun ℚ
   have hle : finrank ℚ (Vc (I.d k) ⧸ W k) <= I.d k := by
     have : finrank ℚ (Vc (I.d k) ⧸ W k) <= finrank ℚ (Vc (I.d k)) := by omega
     exact this.trans_eq h2
   exact hle.trans hk
 let J : DI := ⟨e, he_bdd, PUnit.unit⟩
 let T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (e k) := λ k =>
   (finBasis ℚ (Vc (I.d k) ⧸ W k)).equivFun.toLinearMap.comp (W k).mkQ
 have hT_ker (k : ℕ) : (T k).ker = W k := by
   rw [ker_comp, LinearEquiv.ker, Submodule.comap_bot, ker_mkQ]
 have hT_surj (k : ℕ) : Surjective (T k) :=
   (finBasis ℚ (Vc (I.d k) ⧸ W k)).equivFun.surjective.comp (Submodule.mkQ_surjective _)
 have hsec : ∀ k, ∃ R : Vc (e k) →ₗ[ℚ] Vc (I.d k), (T k).comp R = LinearMap.id := λ k =>
   exists_rightInverse_of_surjective (T k) (range_eq_top.mpr (hT_surj k))
 choose R hR using hsec
 refine ⟨J, lM T, ⟨T, rfl⟩, ?_, ?_⟩
 · intro y
   refine ⟨lM R y, ?_⟩
   change ((lM T).comp (lM R)) y = y; rw [← lmc]; simp only [hR, lmid, AddMonoidHom.id_apply]
 · rw [lmk]
   congr 1; funext k; exact hT_ker k
lemma pProd (I J : DI) :
   ∃ (K : DI)
     (p : Car K →+ Car I) (_ : p ∈ wS K I)
     (q : Car K →+ Car J) (_ : q ∈ wS K J)
     (l : Car I →+ Car K) (_ : l ∈ wS I K)
     (r : Car J →+ Car K) (_ : r ∈ wS J K), (∀ a b, p (l a + r b) = a /\ q (l a + r b) = b) /\ (∀ z, l (p z) + r (q z) = z) := by
 obtain ⟨CI, hCI⟩ := I.bdd
 obtain ⟨CJ, hCJ⟩ := J.bdd
 let K : DI := ⟨λ k => I.d k + J.d k, ⟨CI + CJ, by
   filter_upwards [hCI, hCJ] with k hk1 hk2
   calc I.d k + J.d k <= CI * (k + 1) + CJ * (k + 1) := Nat.add_le_add hk1 hk2
     _ = (CI + CJ) * (k + 1) := (Nat.add_mul CI CJ (k + 1)).symm⟩, PUnit.unit⟩
 let P (k : ℕ) : Vc (K.d k) →ₗ[ℚ] Vc (I.d k) :=
   { toFun := λ v i => v (Fin.castAdd (J.d k) i)
     map_add' := λ _ _ => rfl
     map_smul' := λ _ _ => rfl }
 let Q (k : ℕ) : Vc (K.d k) →ₗ[ℚ] Vc (J.d k) :=
   { toFun := λ v j => v (Fin.natAdd (I.d k) j)
     map_add' := λ _ _ => rfl
     map_smul' := λ _ _ => rfl }
 let L (k : ℕ) : Vc (I.d k) →ₗ[ℚ] Vc (K.d k) :=
   { toFun := λ v t => if h : t.val < I.d k then v ⟨t.val, h⟩ else 0
     map_add' := λ v w => funext λ t => by
       by_cases h : t.val < I.d k <;> simp [h]
     map_smul' := λ c v => funext λ t => by
       by_cases h : t.val < I.d k <;> simp [h] }
 let R (k : ℕ) : Vc (J.d k) →ₗ[ℚ] Vc (K.d k) :=
   { toFun := λ v t => if h : I.d k <= t.val then v ⟨t.val - I.d k, by have := t.isLt; dsimp [K] at this; omega⟩ else 0
     map_add' := λ v w => funext λ t => by
       by_cases h : I.d k <= t.val <;> simp [h]
     map_smul' := λ c v => funext λ t => by
       by_cases h : I.d k <= t.val <;> simp [h] }
 refine ⟨K, lM P, ⟨P, rfl⟩, lM Q, ⟨Q, rfl⟩, lM L, ⟨L, rfl⟩, lM R, ⟨R, rfl⟩, ?_, ?_⟩
 · intro a b
   constructor
   · rw [map_add]
     have h1 : (lM P).comp (lM L) = AddMonoidHom.id (Car I) := by
       rw [← lmc]
       have : (λ k => (P k).comp (L k)) = (λ _ => LinearMap.id) := by
         funext k; ext v i; simp [P, L, Fin.isLt]
       rw [this, lmid]
     have h2 : (lM P).comp (lM R) = 0 := by
       rw [← lmc]
       have : (λ k => (P k).comp (R k)) = (λ _ => 0) := by
         funext k; ext v i
         have hlt : ¬ I.d k <= i.val := not_le.mpr i.isLt
         simp [P, R, hlt]
       rw [this, lmz]
     change ((lM P).comp (lM L)) a + ((lM P).comp (lM R)) b = a; rw [h1, h2]; simp
   · rw [map_add]
     have h1 : (lM Q).comp (lM L) = 0 := by
       rw [← lmc]
       have : (λ k => (Q k).comp (L k)) = (λ _ => 0) := by
         funext k; ext v j
         have hge : ¬ I.d k + j.val < I.d k := by omega
         simp [Q, L, hge]
       rw [this, lmz]
     have h2 : (lM Q).comp (lM R) = AddMonoidHom.id (Car J) := by
       rw [← lmc]
       have : (λ k => (Q k).comp (R k)) = (λ _ => LinearMap.id) := by
         funext k; ext v j
         have hge : I.d k <= I.d k + j.val := Nat.le_add_right _ _
         simp [Q, R, hge]
       rw [this, lmid]
     change ((lM Q).comp (lM L)) a + ((lM Q).comp (lM R)) b = b; rw [h1, h2]; simp
 · intro z
   have hsum : (lM L).comp (lM P) + (lM R).comp (lM Q) = AddMonoidHom.id (Car K) := by
     rw [← lmc, ← lmc, ← lma]
     have : (λ k => (L k).comp (P k) + (R k).comp (Q k)) = (λ _ => LinearMap.id) := by
       funext k; apply lme; intro v; funext t
       simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, L, P, R, Q, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
       by_cases h : t.val < I.d k
       · have h2 : ¬ I.d k <= t.val := not_le.mpr h
         rw [dif_pos h, dif_neg h2, add_zero]; congr 1
       · have h2 : I.d k <= t.val := le_of_not_gt h
         rw [dif_neg h, dif_pos h2, zero_add]; congr 1; apply Fin.ext; dsimp; omega
     rw [this, lmid]
   exact congrFun (congrArg DFunLike.coe hsum) z
structure UM (α : Type 1) [ACG α] : Type 2 where
 index : DI
 e : Car index ≃+ α
def UM.pull {α : Type 1} [ACG α] (x : UM α) (S : AddSubgroup α) :
   AddSubgroup (Car x.index) := S.comap x.e
def UM.unwrap {α β : Type 1} [ACG α] [ACG β]
   (x : UM α) (y : UM β) (f : α →+ β) : Car x.index →+ Car y.index :=
 (y.e.symm : _ →+ _).comp (f.comp x.e)
lemma UM.pull_bot {α : Type 1} [ACG α] (x : UM α) :
   x.pull ⊥ = ⊥ := by
 rw [UM.pull, AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.map_bot]
lemma UM.pull_sup {α : Type 1} [ACG α] (x : UM α) (S T : AddSubgroup α) :
   x.pull (S ⊔ T) = x.pull S ⊔ x.pull T := by
 simp [UM.pull, AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.map_sup]
lemma UM.pull_map {α β : Type 1} [ACG α] [ACG β]
   (x : UM α) (y : UM β) (f : α →+ β) (S : AddSubgroup α) :
   y.pull (S.map f) = (x.pull S).map (x.unwrap y f) := by
 ext b; rw [UM.pull, AddSubgroup.mem_comap, AddSubgroup.mem_map, x.e.surjective.exists, AddSubgroup.mem_map]; simp [UM.pull, UM.unwrap, y.e.symm_apply_eq]
lemma UM.pull_comap {α β : Type 1} [ACG α] [ACG β]
   (x : UM α) (y : UM β) (f : α →+ β) (S : AddSubgroup β) :
   x.pull (S.comap f) = (y.pull S).comap (x.unwrap y f) := by
 ext; simp [UM.pull, UM.unwrap]
lemma UM.pull_ker {α β : Type 1} [ACG α] [ACG β]
   (x : UM α) (y : UM β) (f : α →+ β) :
   x.pull f.ker = (x.unwrap y f).ker := by
 ext a; simp only [UM.pull, UM.unwrap, AddSubgroup.mem_comap, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]; exact (map_eq_zero_iff y.e.symm y.e.symm.injective).symm
lemma mwo {α β : Type 1} [ACG α] [ACG β]
   (x : UM α) (y : UM β) {f : Car x.index →+ Car y.index}
   (hf : f ∈ wS x.index y.index) {g : α →+ β} (h : ∀ a, g (x.e a) = y.e (f a)) :
   x.unwrap y g ∈ wS x.index y.index := by
 have : x.unwrap y g = f := by
   apply ame; intro a
   simp [UM.unwrap, h]
 rwa [this]
def spool {α β : Type 1} [ACG α] [ACG β]
   (x : UM α) (y : UM β) : AddSubgroup (α →+ β) :=
 { carrier := {f | x.unwrap y f ∈ wS x.index y.index}, add_mem' := λ {f g} hf hg => by
     have hsum : x.unwrap y (f + g) = x.unwrap y f + x.unwrap y g := by
       apply ame; intro a; simp [UM.unwrap]
     change x.unwrap y (f + g) ∈ wS x.index y.index; rw [hsum]; exact (wS x.index y.index).add_mem hf hg
   zero_mem' := mwo x y (wS _ _).zero_mem (by simp)
   neg_mem' := λ {f} hf => by
     have hneg : x.unwrap y (-f) = -(x.unwrap y f) := by
       apply ame; intro a; simp [UM.unwrap]
     change x.unwrap y (-f) ∈ wS x.index y.index; rw [hneg]; exact (wS x.index y.index).neg_mem hf }
lemma spc {α β γ : Type 1} [ACG α] [ACG β] [ACG γ]
   (x : UM α) (y : UM β) (z : UM γ) {f : α →+ β} {g : β →+ γ}
   (hg : g ∈ spool y z) (hf : f ∈ spool x y) : g.comp f ∈ spool x z := by
 have hf' : x.unwrap y f ∈ wS x.index y.index := hf
 have hg' : y.unwrap z g ∈ wS y.index z.index := hg
 rcases hf' with ⟨Tf, hTf⟩
 rcases hg' with ⟨Tg, hTg⟩
 refine mwo x z ⟨λ k => (Tg k).comp (Tf k), rfl⟩ λ a => ?_
 rw [lmc, AddMonoidHom.comp_apply, ← hTf, ← hTg]; simp [UM.unwrap]
lemma mSub {α : Type 1} [ACG α] (x : UM α) (S : AddSubgroup α)
   (h : pAdm x.index (x.pull S)) :
   ∃ w : UM S, S.subtype ∈ spool w x := by
 obtain ⟨j, f, hf, m, k⟩ := pSub h
 let g : Car j →+ α := (x.e : _ →+ _).comp f
 have mg : Injective g := x.e.injective.comp m
 have rg : S = g.range := by
   ext a
   obtain ⟨a, rfl⟩ := x.e.surjective a; change a ∈ x.pull S <-> _; simp [← k, g]
 subst S
 let e : Car j ≃+ g.range :=
   AddEquiv.ofBijective g.rangeRestrict ⟨λ a b hab => mg (congrArg Subtype.val hab), g.rangeRestrict_surjective⟩
 refine ⟨⟨j, e⟩, ?_⟩
 exact mwo ⟨j, e⟩ x hf λ _ => rfl
lemma mQuo {α : Type 1} [ACG α] (x : UM α) (S : AddSubgroup α)
   (h : pAdm x.index (x.pull S)) :
   ∃ w : UM (α ⧸ S), QuotientAddGroup.mk' S ∈ spool x w := by
 obtain ⟨j, f, hf, m, k⟩ := pQuo h
 let g : α →+ Car j := f.comp x.e.symm
 have mg : Surjective g := m.comp x.e.symm.surjective
 have kg : S = g.ker := by
   ext a
   obtain ⟨a, rfl⟩ := x.e.surjective a; change a ∈ x.pull S <-> _; simp [← k, g]
 subst S
 let e := QuotientAddGroup.quotientKerEquivOfSurjective g mg
 refine ⟨⟨j, e.symm⟩, ?_⟩
 apply mwo x ⟨j, e.symm⟩ hf
 intro u; apply e.injective; change g (x.e u) = e (e.symm (f u)); simp [g]
lemma mPrd {α β : Type 1} [ACG α] [ACG β]
   (x : UM α) (y : UM β) :
   ∃ w : UM (α × β), AddMonoidHom.fst α β ∈ spool w x /\ AddMonoidHom.snd α β ∈ spool w y /\ AddMonoidHom.inl α β ∈ spool x w /\ AddMonoidHom.inr α β ∈ spool y w := by
 obtain ⟨k, p, hp, q, hq, l, hl, r, hr, s, t⟩ := pProd x.index y.index
 let e : Car k ≃+ Car x.index × Car y.index := {
   toFun := λ z => (p z, q z)
   invFun := λ a => l a.1 + r a.2
   left_inv := t
   right_inv := λ (a, b) => Prod.ext (s a b).1 (s a b).2
   map_add' := λ u v => Prod.ext (map_add p u v) (map_add q u v) }
 let w : UM (α × β) := ⟨k, e.trans (x.e.prodCongr y.e)⟩
 refine ⟨w, ?_, ?_, ?_, ?_⟩
 · exact mwo w x hp λ _ => rfl
 · exact mwo w y hq λ _ => rfl
 · apply mwo x w hl
   intro u; change (x.e u, 0) = (x.e (p (l u)), y.e (q (l u)))
   have h := s u 0
   simp only [map_zero, add_zero] at h; rw [h.1, h.2, map_zero]
 · apply mwo y w hr
   intro u; change (0, y.e u) = (x.e (p (r u)), y.e (q (r u)))
   have h := s 0 u
   simp only [map_zero, zero_add] at h; rw [h.1, h.2, map_zero]
lemma pi_aux {ι : Type} (a : ι -> DI) (d : Finset ι) :
   ∃ k, ∃ f : ∀ i, Car k →+ Car (a i), (∀ i, f i ∈ wS k (a i)) /\ (∀ u v, (∀ i ∈ d, f i u = f i v) -> u = v) /\ (∀ y : ∀ i, Car (a i), ∃ u, ∀ i ∈ d, f i u = y i) := by
 induction d using Finset.induction_on with
 | empty =>
   obtain ⟨k, f, _, hf, e⟩ := pSub (pAdm_bot zI)
   have h (u : Car k) : f u = 0 :=
     AddSubgroup.mem_bot.mp (e ▸ (show f u ∈ f.range from ⟨_, rfl⟩))
   exact ⟨k, λ _ => 0, λ _ => (wS _ _).zero_mem, λ u v _ => hf (by rw [h, h]), λ _ => ⟨0, by simp⟩⟩
 | @insert i d hi ih =>
   obtain ⟨k, f, hf, inj, sur⟩ := ih
   obtain ⟨k', p, hp, q, hq, l, _, r, _, s, t⟩ := pProd (a i) k
   let g : ∀ j, Car k' →+ Car (a j) :=
     Function.update (λ j => (f j).comp q) i p
   have gi : g i = p := Function.update_self ..
   have gd (j) (h : j ∈ d) : g j = (f j).comp q :=
     Function.update_of_ne (by rintro rfl; contradiction) ..
   refine ⟨k', g, ?_, ?_, ?_⟩
   · intro j
     by_cases e : j = i
     · rwa [e, gi]
     · rw [show g j = (f j).comp q from Function.update_of_ne e ..]
       rcases hf j with ⟨Tf, hTf⟩; rcases hq with ⟨Tq, hTq⟩; exact ⟨λ m => (Tf m).comp (Tq m), by rw [lmc, hTf, hTq]⟩
   · intro u v h
     have hp' := h i (by simp)
     rw [gi] at hp'
     have hq' : q u = q v := inj _ _ λ j hj => by simpa [gd j hj] using h j (by simp [hj])
     rw [← t u, hp', hq', t]
   · intro y
     obtain ⟨v, hv⟩ := sur y
     refine ⟨l (y i) + r v, λ j hj => ?_⟩
     rcases Finset.mem_insert.mp hj with rfl | h
     · rw [gi]; exact (s ..).1
     · rw [gd j h, AddMonoidHom.comp_apply, (s ..).2, hv j h]
lemma mPi {ι : Type} [Finite ι] {α : ι -> Type 1} [∀ i, ACG (α i)]
   (m : ∀ i, UM (α i)) :
   ∃ w : UM (∀ i, α i), ∀ i, Pi.evalAddMonoidHom α i ∈ spool w (m i) := by
 let _ := Fintype.ofFinite ι
 obtain ⟨k, f, hf, inj, sur⟩ := pi_aux (λ i => (m i).index) Finset.univ
 let g : Car k →+ ∀ i, α i := {
   toFun := λ u i => (m i).e (f i u)
   map_zero' := funext λ i => by simp
   map_add' := λ _ _ => funext λ i => by simp }
 have gi : Injective g :=
   λ _ _ h => inj _ _ λ i _ => (m i).e.injective (congrFun h i)
 have gs : Surjective g := by
   intro y
   obtain ⟨v, hv⟩ := sur (λ i => (m i).e.symm (y i)); exact ⟨v, funext λ i => ((m i).e.eq_symm_apply).mp (hv _ (Finset.mem_univ i))⟩
 let w : UM (∀ i, α i) := ⟨k, AddEquiv.ofBijective g ⟨gi, gs⟩⟩
 refine ⟨w, λ i => ?_⟩
 exact mwo w (m i) (hf i) λ _ => rfl
def uSt : Stage where
 Mark := UM
 adm x S := pAdm x.index (x.pull S)
 wt x S := pWt x.index (x.pull S)
 wire := spool
 mp x y := (mPrd x y).choose
 mPi m := (mPi m).choose
 ms x S h := (mSub x S h).choose
 mq x S h := (mQuo x S h).choose
 mt x e := ⟨x.index, x.e.trans e⟩
 adm_bot x := by rw [x.pull_bot]; exact pAdm_bot _
 adm_top _ := pAdm_top _
 adm_inf _ := pAdm_inf _
 adm_sup x _ _ hu hv := by rw [x.pull_sup]; exact pAdm_sup _ hu hv
 wt_bot x := by rw [x.pull_bot]; exact pWt_bot _
 wt_mono _ _ _ hu hv h := pWt_mono _ hu hv (AddSubgroup.comap_mono h)
 wt_val x _ _ hu hv := by rw [x.pull_sup]; exact pWt_val _ hu hv
 adm_map {α β _ _ x y _ _} f u := by rw [y.pull_map (x := x)]; exact pAdm_map f u
 adm_comap {α β _ _ x y _ _} f v := by rw [x.pull_comap y]; exact pAdm_comap f v
 wt_map {α β _ _ x y f S} hf hu := by
   rw [UM.pull_map x y]; change _ + pWt _ (x.pull S ⊓ x.pull f.ker) = _; rw [x.pull_ker y]; exact pWt_map hf hu
 wid x := mwo x x ⟨λ _ => LinearMap.id, (lmid _).symm⟩ λ _ => rfl
 wcomp := spc _ _ _
 wpair {α β γ _ _ _ x y z f g} hf hg := by
   have h := (mPrd y z).choose_spec.2.2
   rw [show f.prod g = (AddMonoidHom.inl β γ).comp f + (AddMonoidHom.inr β γ).comp g by ext <;> simp]; exact (spool ..).add_mem (spc _ _ _ h.1 hf) (spc _ _ _ h.2 hg)
 wfst x y := (mPrd x y).choose_spec.1
 wsnd x y := (mPrd x y).choose_spec.2.1
 weval m := (mPi m).choose_spec
 wincl x S h := (mSub x S h).choose_spec
 wproj x S h := (mQuo x S h).choose_spec
 wtrans x e := mwo x ⟨x.index, x.e.trans e⟩
   (f := AddMonoidHom.id (Car x.index)) ⟨λ _ => LinearMap.id, (lmid _).symm⟩
   (g := e.toAddMonoidHom) λ _ => rfl
def uObj (I : DI) : uSt.Obj :=
 ⟨Car I, inferInstance, (⟨I, AddEquiv.refl _⟩ : UM (Car I))⟩
def hOW {C : Stage} {X Y : C.Obj} (f : X →+ Y) (hf : f ∈ C.wire X.mark Y.mark) :
   SOH X Y :=
 ⟨f, ⟨f, λ _ => rfl, ⟨⟨(AddMonoidHom.snd X Y - f.comp (AddMonoidHom.fst X Y)).ker, C.adm_comap ((C.wire _ _).sub_mem (C.wsnd _ _) (C.wcomp hf (C.wfst _ _))) (C.adm_bot Y.mark)⟩, λ p => by
     change p.2 - f p.1 = 0 <-> p.2 = f p.1; exact sub_eq_zero⟩⟩⟩
def uHom {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) :
   SOH (uObj I) (uObj J) :=
 hOW (lM T) (show lM T ∈ spool (⟨I, AddEquiv.refl _⟩ : UM (Car I))
   (⟨J, AddEquiv.refl _⟩ : UM (Car J)) from ⟨T, rfl⟩)
lemma uSs : uSt.Strict := by
 constructor
 intro X
 let m : UM X.α := X.mark
 constructor
 intro A B hlt
 have hle : m.pull A.sg <= m.pull B.sg := AddSubgroup.comap_mono hlt.le
 have hne : m.pull A.sg ≠ m.pull B.sg := by
   intro heq; apply hlt.ne; apply Stage.Obj.Cut.sg_injective
   ext y
   obtain ⟨a, rfl⟩ := m.e.surjective y; exact SetLike.ext_iff.mp heq a
 obtain ⟨WA, hWA⟩ := A.adm
 obtain ⟨WB, hWB⟩ := B.adm
 have hlt' : sG m.index WA < sG m.index WB := by
   rw [← hWA, ← hWB]; exact lt_of_le_of_ne hle hne
 change pWt m.index (m.pull A.sg) < pWt m.index (m.pull B.sg); rw [hWA, hWB, pWsg, pWsg]; exact sgsm m.index hlt'
lemma d1eq {L : Type*} [ValLat L] (x y : L) :
   d1 x y = len (x ⊔ y) - len (x ⊓ y) := by
 unfold d1 gap; rw [inf_comm y x]
 have h := len_val x y
 linarith
lemma uSf : uSt.Full := by
 let _ : uSt.Strict := uSs
 refine ⟨λ X => ?_⟩
 let m : UM X.α := X.mark
 let _ := uSs.cuts X
 let _ : MetricSpace X.Cut := rankMetric X.Cut
 apply Metric.complete_of_cauchySeq_tendsto
 intro u hu
 have hsub_ex : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, dist (u m) (u k) < (2 : ℝ)⁻¹ ^ n := λ n =>
   Metric.cauchySeq_iff.mp hu ((2 : ℝ)⁻¹ ^ n) (by positivity)
 choose N hN using hsub_ex
 let φ : ℕ -> ℕ := Nat.rec (N 0) (λ n prev => max (prev + 1) (N (n + 1)))
 have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ λ n =>
   lt_of_lt_of_le (lt_succ_self _) (le_max_left _ _)
 have hφ_ge : ∀ n, N n <= φ n := by
   intro n
   cases n with
   | zero => exact le_rfl
   | succ n => exact le_max_right _ _
 have hdist_step (n : ℕ) : dist (u (φ n)) (u (φ (n + 1))) < (2 : ℝ)⁻¹ ^ n :=
   hN n (φ n) (hφ_ge n) (φ (n + 1)) ((hφ_ge n).trans (hφ_mono.monotone (Nat.le_succ n)))
 let I := m.index
 let W : ℕ -> SS I := λ n => (u (φ n)).adm.choose
 have hW_eq (n : ℕ) : m.pull (u (φ n)).sg = sG I (W n) := (u (φ n)).adm.choose_spec
 let dAt (k : ℕ) (A B : SM (Vc (I.d k))) : ℝ :=
   ((finrank ℚ (A ⊔ B : SM (Vc (I.d k))) : ℝ) - (finrank ℚ (A ⊓ B : SM (Vc (I.d k))) : ℝ)) / ((k : ℝ) + 1)
 have hdAt_tri (k : ℕ) (A B C : SM (Vc (I.d k))) :
     dAt k A C <= dAt k A B + dAt k B C := by
   unfold dAt; rw [← add_div]; apply dldr _ (by positivity)
   have h1 := fmqs A C
   have h2 := fmqs C A
   have hAB := fmqs A B
   have hBA := fmqs B A
   have hBC := fmqs B C
   have hCB := fmqs C B
   have t1 : (finrank ℚ (A.map C.mkQ) : ℝ) ≤
       (finrank ℚ (A.map B.mkQ) : ℝ) + (finrank ℚ (B.map C.mkQ) : ℝ) := by
     exact_mod_cast fmqt A B C
   have t2 : (finrank ℚ (C.map A.mkQ) : ℝ) ≤
       (finrank ℚ (C.map B.mkQ) : ℝ) + (finrank ℚ (B.map A.mkQ) : ℝ) := by
     exact_mod_cast fmqt C B A
   have mAC : (finrank ℚ (A ⊔ C : SM _) : ℝ) + (finrank ℚ (A ⊓ C : SM _) : ℝ) = (finrank ℚ A : ℝ) + (finrank ℚ C : ℝ) := by
     exact_mod_cast sfsi A C
   have mAB : (finrank ℚ (A ⊔ B : SM _) : ℝ) + (finrank ℚ (A ⊓ B : SM _) : ℝ) = (finrank ℚ A : ℝ) + (finrank ℚ B : ℝ) := by
     exact_mod_cast sfsi A B
   have mBC : (finrank ℚ (B ⊔ C : SM _) : ℝ) + (finrank ℚ (B ⊓ C : SM _) : ℝ) = (finrank ℚ B : ℝ) + (finrank ℚ C : ℝ) := by
     exact_mod_cast sfsi B C
   have sc1 : C ⊔ A = A ⊔ C := sup_comm C A
   have sc2 : B ⊔ A = A ⊔ B := sup_comm B A
   have sc3 : C ⊔ B = B ⊔ C := sup_comm C B
   rw [sc1] at h2; rw [sc2] at hBA; rw [sc3] at hCB; linarith
 have hdAt_tend (A B : SS I) (cA cB : X.Cut)
     (hcA : m.pull cA.sg = sG I A) (hcB : m.pull cB.sg = sG I B) :
     Tendsto (λ k => dAt k (A k) (B k)) UF (𝓝 (dist cA cB)) := by
   have hdist : dist cA cB = len (cA ⊔ cB) - len (cA ⊓ cB) := d1eq cA cB
   rw [hdist]
   have hsup : len (cA ⊔ cB) = sW I (λ k => A k ⊔ B k) := by
     change pWt I (m.pull (cA.sg ⊔ cB.sg)) = _; rw [m.pull_sup, hcA, hcB, sgs, pWsg]
   have hinf : len (cA ⊓ cB) = sW I (λ k => A k ⊓ B k) := by
     change pWt I (m.pull (cA.sg ⊓ cB.sg)) = _
     have hp : m.pull (cA.sg ⊓ cB.sg) = m.pull cA.sg ⊓ m.pull cB.sg := rfl
     rw [hp, hcA, hcB, sgi, pWsg]
   rw [hsup, hinf]; simpa only [dAt, sub_div] using (tsw I (λ k => A k ⊔ B k)).sub (tsw I (λ k => A k ⊓ B k))
 let good (r k : ℕ) : Prop := r <= k /\ ∀ j < r, dAt k (W j k) (W (j + 1) k) < (2 : ℝ)⁻¹ ^ j
 have hgood_mem (r : ℕ) : ∀ᶠ k in UF, good r k := by
   have hge : ∀ᶠ k in UF, r <= k := Ueg r
   have hall : ∀ᶠ k in UF, ∀ j ∈ Finset.range r, dAt k (W j k) (W (j + 1) k) < (2 : ℝ)⁻¹ ^ j := by
     rw [eventually_all_finset]; intro j _
     have ht := hdAt_tend (W j) (W (j + 1)) (u (φ j)) (u (φ (j + 1))) (hW_eq j) (hW_eq (j + 1))
     exact ht.eventually (gt_mem_nhds (hdist_step j))
   filter_upwards [hge, hall] with k hk1 hk2
   exact ⟨hk1, λ j hj => hk2 j (mem_range.mpr hj)⟩
 let mOf (k : ℕ) : ℕ := ((Finset.range (k + 1)).filter (λ r => good r k)).sup id
 have hmOf_good (k : ℕ) : good (mOf k) k := by
   have h0 : 0 ∈ (Finset.range (k + 1)).filter (λ r => good r k) := by
     simp [good]
   have hne : ((Finset.range (k + 1)).filter (λ r => good r k)).Nonempty := ⟨0, h0⟩
   obtain ⟨r, hr, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
   have hmeq : mOf k = r := by simpa [mOf] using hmax
   rw [hmeq]; exact (Finset.mem_filter.mp hr).2
 have hmOf_ge {r k : ℕ} (h : good r k) : r <= mOf k := by
   have hr : r ∈ (Finset.range (k + 1)).filter (λ r => good r k) :=
     Finset.mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.1), h⟩
   exact Finset.le_sup (f := id) hr
 let Wlim : SS I := λ k => W (mOf k) k
 let clim : X.Cut := ⟨(sG I Wlim).map m.e.toAddMonoidHom, by
   change pAdm I (m.pull ((sG I Wlim).map m.e.toAddMonoidHom))
   have hpeq : m.pull ((sG I Wlim).map m.e.toAddMonoidHom) = sG I Wlim := by
     ext z; simp [UM.pull]
   rw [hpeq]; exact ⟨Wlim, rfl⟩⟩
 have hclim_pull : m.pull clim.sg = sG I Wlim := by
   ext z; simp [clim, UM.pull]
 have hdist_lim (n : ℕ) : dist (u (φ n)) clim <= 2 * (2 : ℝ)⁻¹ ^ n := by
   have ht := hdAt_tend (W n) Wlim (u (φ n)) clim (hW_eq n) hclim_pull
   apply le_of_tendsto ht
   filter_upwards [hgood_mem n] with k hk
   have hm_ge : n <= mOf k := hmOf_ge hk
   have hm_good := hmOf_good k
   have htri_chain : ∀ t : ℕ, n + t <= mOf k →
       dAt k (W n k) (W (n + t) k) <= ∑ r ∈ Finset.range t, (2 : ℝ)⁻¹ ^ (n + r) := by
     intro t
     induction t with
     | zero =>
       intro _; rw [Nat.add_zero, range_zero, sum_empty]; dsimp only [dAt]; rw [sup_idem, inf_idem, sub_self, zero_div]
     | succ t ih =>
       intro hle; rw [Finset.sum_range_succ]
       have hstep : dAt k (W (n + t) k) (W (n + t + 1) k) < (2 : ℝ)⁻¹ ^ (n + t) :=
         hm_good.2 (n + t) (lt_of_lt_of_le (lt_succ_self _) hle)
       calc dAt k (W n k) (W (n + (t + 1)) k)
           <= dAt k (W n k) (W (n + t) k) + dAt k (W (n + t) k) (W (n + t + 1) k) :=
             hdAt_tri k _ _ _
         _ <= (∑ r ∈ Finset.range t, (2 : ℝ)⁻¹ ^ (n + r)) + (2 : ℝ)⁻¹ ^ (n + t) := add_le_add (ih (Nat.le_of_succ_le hle)) hstep.le
   have hchain := htri_chain (mOf k - n) (by omega)
   rw [Nat.add_sub_of_le hm_ge] at hchain
   have hgeom : ∑ r ∈ Finset.range (mOf k - n), (2 : ℝ)⁻¹ ^ (n + r) <= 2 * (2 : ℝ)⁻¹ ^ n := by
     have hfac : ∑ r ∈ Finset.range (mOf k - n), (2 : ℝ)⁻¹ ^ (n + r) = (2 : ℝ)⁻¹ ^ n * ∑ r ∈ Finset.range (mOf k - n), (2 : ℝ)⁻¹ ^ r := by
       rw [Finset.mul_sum]; refine sum_congr rfl λ r _ => pow_add _ _ _
     rw [hfac, mul_comm]; apply mlmr _ (by positivity); rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
     have hnn : (0 : ℝ) <= (2 : ℝ)⁻¹ ^ (mOf k - n) := by positivity
     have hrew : ((2 : ℝ)⁻¹ ^ (mOf k - n) - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ (mOf k - n)) := by ring
     linarith
   exact hchain.trans hgeom
 refine ⟨clim, ?_⟩
 apply tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop
 rw [Metric.tendsto_atTop]; intro ε hε
 obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
 refine ⟨K, λ n hn => ?_⟩
 calc dist (u (φ n)) clim <= 2 * (2 : ℝ)⁻¹ ^ n := hdist_lim n
   _ <= 2 * (2 : ℝ)⁻¹ ^ K := mul_le_mul_of_nonneg_left
       (pow_le_pow_of_le_one (by positivity) (by norm_num) hn) (by norm_num)
   _ < ε := by linarith
lemma uSb : uSt.Bounded :=
 ⟨λ _ _ _ => ⟨⊤, λ _ => le_top⟩⟩
lemma czs : Subsingleton (Car zI) where
 allEq a b := by
   obtain ⟨fa, rfl⟩ := mcs zI a
   obtain ⟨fb, rfl⟩ := mcs zI b
   have h : fa = fb := funext λ k => lme λ v => funext λ i => Fin.elim0 i
   rw [h]
def zT : Tower (uSt.trivialMotion 1 one_pos) where
 α := Car zI
 group := iAC zI
 suf _ := ⊤
 run _ := AddMonoidHom.id _
 anti _ _ _ _ h := h
 cover x := ⟨0, amt x⟩
 sep x _ := @Subsingleton.elim _ czs x 0
 complete _ _ := ⟨0, λ _ => amt _⟩
 run_zero _ := rfl
 run_add _ _ _ := rfl
 run_mem _ _ := λ _ => amt _
 bar _ _ := uObj zI
 see _ _ := 0
 surj _ _ y := ⟨0, @Subsingleton.elim _ czs _ _⟩
 see_eq_zero _ := iff_of_true rfl (amt _)
 trim_ex _ _ := ⟨hI _, λ _ => @Subsingleton.elim _ czs _ _⟩
 slide_ex _ _ _ := ⟨id, (hI _).isHom, λ _ => @Subsingleton.elim _ czs _ _⟩
def zL : zT.Lat where
 sg := ⊤
 adm _ _ _ := ⟨⊤, λ y => iff_of_true (amt y) ⟨0, amt _, @Subsingleton.elim _ czs _ _⟩⟩
 lower := ⟨0, le_rfl⟩
 upper := ⟨0, le_rfl⟩
 rolls _ _ _ := amt _
def zSH : Tower.SafeHom zT zT where
 toAdd := 0
 shift := ⟨0, λ _ _ _ => amt _⟩
 rolls _ _ := rfl
 shiftVal := 0
 shift_spec _ _ _ := amt _
 barMap _ _ := hZ _ _
 barMap_see _ _ _ := @Subsingleton.elim _ czs _ _
def eR {H : Stage} {m : H.Motion} (T : Tower m) : T.Sub :=
 ⟨⊥, λ a b _ => ⟨⟨⊥, H.adm_bot (T.bar a b).mark⟩, λ y => by
   constructor
   · intro hy; change y = 0 at hy; subst y; exact ⟨0, rfl, map_zero _⟩
   · rintro ⟨x, hx, rfl⟩; change x.val = 0 at hx; have e : x = 0 := Subtype.ext hx; rw [e]; exact map_zero _⟩, λ x hx => T.sep x λ a => by obtain ⟨y, hy, hxy⟩ := hx a; change y = 0 at hy; subst y; simpa using hxy, λ s x hx => by change x = 0 at hx; subst x; exact map_zero (T.roll s)⟩
lemma eRI {H : Stage} {m : H.Motion} (T : Tower m) (L K : T.Lat) :
   (eR T).idx L K = 0 := by
 have cut (a b : ℝ) (h : a <= b) : ((eR T).adm a b h).choose = ⊥ := by
   apply le_bot_iff.mp
   intro y hy
   obtain ⟨x, hx, rfl⟩ := (((eR T).adm a b h).choose_spec y).mp hy; change x.val = 0 at hx; have e : x = 0 := Subtype.ext hx; rw [e]; exact map_zero _
 have vanish {X : H.Obj} (A B C : X.Cut) (hA : A = ⊥) :
     (len (A ⊓ B) - len (A ⊓ C)) / m.unit = 0 := by
   subst A
   have meet (Y : X.Cut) : (⊥ : X.Cut) ⊓ Y = ⊥ := le_bot_iff.mp inf_le_left
   rw [meet B, meet C, sub_self, zero_div]
 dsimp only [Tower.Sub.idx]
 split
 · rename_i hab
   exact vanish ((eR T).adm _ _ hab).choose _ _ (cut _ _ hab)
 · rfl
def myW : WC.Data mS.wt where
 pos _ := inv_pos.mpr (by
   change (0 : ℝ) < (finrank ℚ ℚ : ℝ); simp)
 C := uSt
 H _ := uSt
 motion _ := uSt.trivialMotion 1 one_pos
 unit _ := rfl
 cFull := uSf
 cBounded := uSb
 hFull _ := uSf
 hBounded _ := uSb
 Label F := ULift.{2} (PLift (∀ v U L K, (F.red v U).idx L K = 0))
 d _ _ := 0
lemma mWd (A : WC.Bundle myW) (X : A.obj.Cut) : A.deg X = 0 := by
 have h (v : FinPlace mS.K) : (A.red v X).idx (A.base v) (A.coat.origin v) = 0 :=
   A.coat.label.down.down v X _ _
 unfold WC.Bundle.deg; simp only [h, mul_zero, finsum_zero, WithBot.coe_zero, add_zero]; rfl
lemma mSo : WC.Sound myW where
 deg_bot A := mWd A _
 deg_top_ne A := by
   unfold WC.Bundle.Good; rw [mWd A, ← WithBot.coe_zero]; exact WithBot.coe_ne_bot
 val A := by intro _ _ _ _; simp only [mWd A, le_refl]
def mB (X : uSt.Obj) : WC.Bundle myW where
 obj := X
 loc _ := zT
 red _ _ := eR zT
 red_mono _ _ _ _ := show (eR zT).sg <= _ from le_rfl
 base _ := zL
 coat := {
   origin := λ _ => zL
   near := eof λ _ => rfl
   label := ⟨⟨λ _ _ => eRI zT⟩⟩ }
abbrev rD (r : ℝ) (k : ℕ) : ℕ := ⌊max r 0 * ((k : ℝ) + 1)⌋₊
abbrev rI (r : ℝ) : DI where
 d := rD r
 bdd := by
   obtain ⟨C, hC⟩ := exists_nat_ge (max r 0)
   refine ⟨C, eof λ k => ?_⟩
   unfold rD; apply Nat.floor_le_of_le
   push_cast
   exact mlmr hC (by positivity)
 u := PUnit.unit
lemma vRI (r : ℝ) : (uObj (rI r)).vol = max r 0 := by
 change pWt (rI r) ((⟨rI r, AddEquiv.refl _⟩ : UM (Car (rI r))).pull ⊤) = max r 0
 have hpull : (⟨rI r, AddEquiv.refl _⟩ : UM (Car (rI r))).pull ⊤ = sG (rI r) (λ _ => ⊤) := by
   rw [sgt]; rfl
 rw [hpull, pWsg]
 have ht1 := tsw (rI r) (λ _ => ⊤)
 have ht2 : Tendsto (λ k : ℕ => (finrank ℚ (⊤ : SM (Vc (rD r k))) : ℝ) / ((k : ℝ) + 1))
     UF (𝓝 (max r 0)) := by
   have hfun : (λ k : ℕ => (finrank ℚ (⊤ : SM (Vc (rD r k))) : ℝ) / ((k : ℝ) + 1)) = (λ k : ℕ => (rD r k : ℝ) / ((k : ℝ) + 1)) := funext λ k => by
     rw [finrank_top, finrank_fin_fun]
   rw [hfun, Metric.tendsto_nhds]; intro ε hε
   obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
   filter_upwards [Ueg M] with k hk
   rw [Real.dist_eq, abs_lt]
   have hkp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
   have h1 : (rD r k : ℝ) <= max r 0 * ((k : ℝ) + 1) :=
     Nat.floor_le (mul_nonneg (le_max_right r 0) hkp.le)
   have h2 : max r 0 * ((k : ℝ) + 1) - 1 < (rD r k : ℝ) := by
     have hlt : max r 0 * ((k : ℝ) + 1) < (rD r k : ℝ) + 1 := Nat.lt_floor_add_one _
     linarith
   have hdiv1 : (rD r k : ℝ) / ((k : ℝ) + 1) <= max r 0 :=
     (div_le_iff₀ hkp).mpr h1
   have hdiv2 : max r 0 - 1 / ((k : ℝ) + 1) < (rD r k : ℝ) / ((k : ℝ) + 1) := by
     rw [lt_div_iff₀ hkp]
     have : (max r 0 - 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = max r 0 * ((k : ℝ) + 1) - 1 := by
       field_simp [hkp.ne']
     linarith
   have heps : 1 / ((k : ℝ) + 1) < ε := by
     rw [div_lt_iff₀ hkp]
     have h1e : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
     have hMk : (M : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hk
     nlinarith
   constructor <;> linarith
 exact tendsto_nhds_unique ht1 ht2
def eL (d m : ℕ) : Vc d →ₗ[ℚ] Vc m where
 toFun p i := ∑ j : Fin d, p j * ((i.val : ℚ) + 1) ^ j.val
 map_add' p q := funext λ i => by simp [add_mul, Finset.sum_add_distrib]
 map_smul' c p := funext λ i => by simp [Finset.mul_sum, mul_assoc]
lemma eLi {d m : ℕ} (hdm : d <= m) : Injective (eL d m) := by
 rw [injective_iff_map_eq_zero]; intro p hp
 let P : Polynomial ℚ := ∑ j : Fin d, Polynomial.C (p j) * Polynomial.X ^ j.val
 have hcoeff : ∀ n : ℕ, P.coeff n = if h : n < d then p ⟨n, h⟩ else 0 := by
   intro n
   have hsum : P.coeff n = ∑ j : Fin d, (Polynomial.C (p j) * Polynomial.X ^ j.val).coeff n := by
     change (Polynomial.lcoeff ℚ n) P = _; exact map_sum (Polynomial.lcoeff ℚ n) _ _
   rw [hsum]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
   by_cases hn : n < d
   · rw [dite_eq_left hn]
     rw [Finset.sum_eq_single ⟨n, hn⟩]
     · simp
     · intro j _ hne
       have hne' : n ≠ j.val := λ h => hne (Fin.ext h.symm)
       simp [hne']
     · intro h; exact absurd (Finset.mem_univ _) h
   · rw [dite_eq_right hn]
     refine Finset.sum_eq_zero λ j _ => ?_
     have hne : n ≠ j.val := λ h => hn (h ▸ j.isLt)
     simp [hne]
 have hP0 : P = 0 := by
   by_contra hne
   have hdeg : P.natDegree < d := by
     by_contra hge
     push Not at hge
     have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
     rw [hcoeff P.natDegree, dite_eq_right (not_lt.mpr hge)] at hlc; exact hlc rfl
   have hroot (i : Fin m) : ((i.val : ℚ) + 1) ∈ P.roots := by
     rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
     have heval : P.eval ((i.val : ℚ) + 1) = eL d m p i := by
       change (Polynomial.evalRingHom ((i.val : ℚ) + 1)) P = _; rw [map_sum]; simp [eL]
     rw [heval, hp]; rfl
   let pts : Finset ℚ := Finset.univ.image λ i : Fin m => ((i.val : ℚ) + 1)
   have hcard_pts : pts.card = m := by
     rw [Finset.card_image_of_injective]
     · exact Fintype.card_fin m
     · intro i j hij
       have : (i.val : ℚ) = (j.val : ℚ) := add_right_cancel hij
       exact Fin.ext (by exact_mod_cast this)
   have hsub : pts.val <= P.roots :=
     (Multiset.le_iff_subset pts.nodup).mpr λ a ha => by
       obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha); exact hroot i
   have hle1 : m <= P.roots.card := by
     rw [← hcard_pts]; exact Multiset.card_le_card hsub
   have hle2 : P.roots.card <= P.natDegree := Polynomial.card_roots' P
   omega
 funext j
 have := congrArg (λ Q : Polynomial ℚ => Q.coeff j.val) hP0
 rw [hcoeff j.val, dite_eq_left j.isLt, Polynomial.coeff_zero] at this; exact this
lemma eLs (d : ℕ) : Surjective (eL d d) :=
 LinearMap.injective_iff_surjective.mp (eLi le_rfl)
def rL (m₁ m₂ : ℕ) : Vc m₁ →ₗ[ℚ] Vc m₂ where
 toFun v i := if h : i.val < m₁ then v ⟨i.val, h⟩ else 0
 map_add' _ _ := funext λ i => by by_cases h : i.val < m₁ <;> simp [h]
 map_smul' _ _ := funext λ i => by by_cases h : i.val < m₁ <;> simp [h]
lemma rLcE {d m₁ m₂ : ℕ} (hm : m₂ <= m₁) :
   (rL m₁ m₂).comp (eL d m₁) = eL d m₂ := by
 apply lme; intro p; funext i
 have hi : i.val < m₁ := lt_of_lt_of_le i.isLt hm
 simp [rL, eL, hi]
def sL (sh d₁ d₂ : ℕ) : Vc d₁ →ₗ[ℚ] Vc d₂ where
 toFun p j := if h : sh <= j.val /\ j.val - sh < d₁ then p ⟨j.val - sh, h.2⟩ else 0
 map_add' _ _ := funext λ j => by by_cases h : sh <= j.val /\ j.val - sh < d₁ <;> simp [h]
 map_smul' _ _ := funext λ j => by by_cases h : sh <= j.val /\ j.val - sh < d₁ <;> simp [h]
def dL (sh m : ℕ) : Vc m →ₗ[ℚ] Vc m where
 toFun v i := ((i.val : ℚ) + 1) ^ sh * v i
 map_add' _ _ := funext λ i => by simp [mul_add]
 map_smul' _ _ := funext λ i => by simp [mul_left_comm]
lemma dLs (sh m : ℕ) : Surjective (dL sh m) := by
 intro v
 refine ⟨λ i => (((i.val : ℚ) + 1) ^ sh)⁻¹ * v i, funext λ i => ?_⟩
 have hne : ((i.val : ℚ) + 1) ^ sh ≠ 0 := pow_ne_zero sh (by positivity)
 change ((i.val : ℚ) + 1) ^ sh * ((((i.val : ℚ) + 1) ^ sh)⁻¹ * v i) = v i; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
lemma eLcS {sh d₁ d₂ m : ℕ} (hle : sh + d₁ <= d₂) :
   (eL d₂ m).comp (sL sh d₁ d₂) = (dL sh m).comp (eL d₁ m) := by
 apply lme; intro p; funext i
 simp only [LinearMap.comp_apply, eL, sL, dL, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.mul_sum]
 let f : Fin d₁ -> Fin d₂ := λ j => ⟨sh + j.val, by omega⟩
 rw [← sum_subset (Finset.subset_univ (Finset.univ.image f))]
 · rw [Finset.sum_image (λ a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega))]
   refine sum_congr rfl λ j _ => ?_
   have hcond : sh <= (f j).val /\ (f j).val - sh < d₁ := ⟨Nat.le_add_right _ _, by dsimp [f]; omega⟩
   rw [dite_eq_left hcond]
   have hidx : (⟨(f j).val - sh, hcond.2⟩ : Fin d₁) = j := Fin.ext (by dsimp [f]; omega)
   rw [hidx]; dsimp only [f]; rw [pow_add]; ring
 · intro j _ hj
   have hnot : ¬ (sh <= j.val /\ j.val - sh < d₁) := by
     intro hc; apply hj; rw [Finset.mem_image]
     refine ⟨⟨j.val - sh, hc.2⟩, Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
   rw [dite_eq_right hnot, zero_mul]
lemma lmi {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k))
   (hT : ∀ k, Injective (T k)) : Injective (lM T) := by
 rw [injective_iff_map_eq_zero]; intro x hx
 obtain ⟨f, rfl⟩ := mcs I x; rw [lmm, mcz] at hx; rw [mcz]
 have heq : ∀ k, rkv k ((T k).comp (f k)) = rkv k (f k) := λ k =>
   rkci k (T k) (hT k) (f k)
 change Tendsto (λ k => rkv k ((T k).comp (f k))) UF (𝓝 0) at hx; change Tendsto (λ k => rkv k (f k)) UF (𝓝 0); simpa only [heq] using hx
lemma lms {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k))
   (hT : ∀ k, Surjective (T k)) : Surjective (lM T) := by
 have hsec : ∀ k, ∃ R : Vc (J.d k) →ₗ[ℚ] Vc (I.d k), (T k).comp R = LinearMap.id := λ k =>
   exists_rightInverse_of_surjective (T k) (range_eq_top.mpr (hT k))
 choose R hR using hsec
 intro y
 refine ⟨lM R y, ?_⟩
 change ((lM T).comp (lM R)) y = y; rw [← lmc]; simp only [hR, lmid, AddMonoidHom.id_apply]
lemma uHe {I J : DI} {f g : SOH (uObj I) (uObj J)}
   (h : f.toAdd = g.toAdd) : f = g := by
 cases f; cases g; cases h; rfl
lemma uHc {I J K : DI}
   (S : ∀ k, Vc (J.d k) →ₗ[ℚ] Vc (K.d k))
   (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k)) :
   (uHom S).comp (uHom T) = uHom (λ k => (S k).comp (T k)) :=
 uHe (lmc S T).symm
lemma uHrtl {I J : DI} (T : ∀ k, Vc (I.d k) →ₗ[ℚ] Vc (J.d k))
   (hT : ∀ k, Surjective (T k)) :
   len (uHom T).range = (uObj J).vol := by
 have hrg : (uHom T).range = ⊤ := by
   apply Stage.Obj.Cut.sg_injective
   ext y; simp only [Stage.Obj.Hom.range, Stage.Obj.Hom.map, AddSubgroup.mem_map, amt, true_and]; exact iff_of_true (lms T hT y) trivial
 rw [hrg]; rfl
lemma hzrl {C : Stage} {X Y : C.Obj} :
   len (hZ X Y).range = 0 := by
 have hrg : (hZ X Y).range = ⊥ := by
   apply le_bot_iff.mp
   intro y hy
   obtain ⟨_, _, rfl⟩ := hy; rfl
 rw [hrg]; exact C.wt_bot _
def mM : Menu where
 carrier := Set.range Stamp.long
 reserved n := ⟨n, rfl⟩
lemma mMtw {s t : mM.carrier} (h : t.val.Thin s.val) :
   t.val.width <= s.val.width := by
 obtain ⟨m, hm⟩ := t.property
 obtain ⟨n, hn⟩ := s.property
 have hwt : t.val.width = t.val.t := by
   rw [← hm]; unfold Stamp.width Stamp.long; norm_num [Band.ell]
 have hws : s.val.width = s.val.t := by
   rw [← hn]; unfold Stamp.width Stamp.long; norm_num [Band.ell]
 rw [hwt, hws]; exact h.2
def oSh (T : mS.R) (k : ℕ) : ℕ :=
 letI := mS.field
 rD (Op.cost mS.n T) k
def oA (T : mS.R) : Prop :=
 letI := mS.field; letI := mS.idx
 Op.Good mS.n T /\ Op.Pure T /\ Op.rank T = 1
def mV (s : Stamp) (T : mS.R) :
   SOH (uObj (rI s.width)) (uObj (rI s.width)) :=
 letI := mS.field; letI := mS.idx
 if oA T then
   uHom λ k => dL (oSh T k) (rD s.width k)
 else if Op.Pure T /\ Op.Rat mS.n T /\ Op.rank T = 1 then
   hI (uObj (rI s.width))
 else
   hZ (uObj (rI s.width)) (uObj (rI s.width))
def mSn (T : mS.R) (w w' : ℝ) :
   SOH (uObj (rI w)) (uObj (rI w')) :=
 letI := mS.field
 if oA T /\ w + Op.cost mS.n T <= w' then
   uHom λ k => sL (oSh T k) (rD w k) (rD w' k)
 else
   hZ (uObj (rI w)) (uObj (rI w'))
def mP (s : Stamp) : Plate mS myW s where
 obj := uObj (rI s.width)
 loc _ := zT
 red _ _ := eR zT
 red_mono _ _ _ _ := show (eR zT).sg <= _ from le_rfl
 base _ := zL
 enf _ := zL
 enf_fin := eof λ _ => rfl
 can _ := mB (uObj (rI s.width))
 sep _ := mB (uObj (rI s.width))
 act _ := hZ _ _
 vert := mV s
 hot _ _ := zSH
 pr _ := hZ _ _
 cal_top := mSo.deg_top_ne _
 le_enf _ := show zL.sg <= _ from le_rfl
 can_obj _ := rfl
 sep_obj _ := rfl
 can_loc _ _ := rfl
 can_base _ _ := rfl
 block _ _ := hZ _ _
lemma mPf (s : Stamp) : (mP s).Full where
 rank_vert := by
   intro T hT
   letI := mS.field
   letI := mS.idx
   letI := myW.cFull.toStrict
   rcases or01 T with hr0 | hr1
   · have hna : ¬ oA T := λ h => by linarith [h.2.2]
     have hnb : ¬ (Op.Pure T /\ Op.Rat mS.n T /\ Op.rank T = 1) := λ h => by linarith [h.2.2]
     change len (mV s T).range = (uObj (rI s.width)).vol * Op.rank T; unfold mV; rw [if_neg hna, if_neg hnb, hzrl, hr0, mul_zero]
   · change len (mV s T).range = (uObj (rI s.width)).vol * Op.rank T
     unfold mV
     by_cases ha : oA T
     · rw [if_pos ha, hr1, mul_one]
       exact uHrtl (I := rI s.width) (J := rI s.width)
         (λ k => dL (oSh T k) (rD s.width k)) (λ k => dLs _ _)
     · have hb : Op.Pure T /\ Op.Rat mS.n T /\ Op.rank T = 1 := ⟨hT.1, hT.2, hr1⟩
       rw [if_neg ha, if_pos hb, hr1, mul_one]
       have hid : (hI (uObj (rI s.width))).range = ⊤ := by
         apply Stage.Obj.Cut.sg_injective; ext y
         exact iff_of_true ⟨y, trivial, rfl⟩ trivial
       rw [hid]; rfl
 enf_maps _ _ _ _ := trivial
 integral _ _ _ _ _ _ := ⟨mSo.deg_top_ne _, by rw [mWd, mWd, WithBot.coe_zero, add_zero]⟩
def pSq : Square mS where
 W := myW
 sound := mSo
 menu := mM
 slot s := mP s.val
 full s := mPf s.val
 V w := mB (uObj (rI w))
 neutral _ := ⟨mWd _ _, λ U => (mWd _ U).le⟩
 ev s w := uHom λ k => eL (rD w k) (rD s.val.width k)
 surj s := ⟨s.val.width, lms _ λ k => eLs (rD s.val.width k)⟩
 inj s {w} hw := lmi _ λ k => eLi (by
   unfold rD; apply Nat.floor_mono; apply mlmr _ (by positivity); exact max_le_max_right 0 hw)
 send := mSn
 ev_send s {T} hgood {w w'} hww' := by
   letI := mS.field
   letI := mS.idx
   change (uHom (I := rI w') (J := rI s.val.width) λ k => eL (rD w' k) (rD s.val.width k)).comp (mSn T w w') = (mV s.val T).comp (uHom (I := rI w) (J := rI s.val.width) λ k => eL (rD w k) (rD s.val.width k))
   by_cases ha : oA T
   · unfold mSn mV
     rw [if_pos ⟨ha, hww'⟩, if_pos ha]; rw [uHc (I := rI w) (J := rI w') (K := rI s.val.width), uHc (I := rI w) (J := rI s.val.width) (K := rI s.val.width)]; congr 1; funext k
     by_cases hw0 : w <= 0
     · have hdw : rD w k = 0 := by
         unfold rD; rw [max_eq_right hw0, zero_mul, Nat.floor_zero]
       apply lme; intro p
       have hp : p = 0 := funext λ j => absurd j.isLt (by change ¬ j.val < rD w k; rw [hdw]; exact Nat.not_lt_zero _)
       rw [hp, map_zero, map_zero]
     · apply eLcS
       have hc : 0 <= Op.cost mS.n T := ocnn T
       push Not at hw0; unfold oSh rD
       have hw'0 : 0 <= w' := by linarith
       rw [max_eq_left hc, max_eq_left hw0.le, max_eq_left hw'0]
       calc ⌊Op.cost mS.n T * ((k : ℝ) + 1)⌋₊ + ⌊w * ((k : ℝ) + 1)⌋₊
           <= ⌊Op.cost mS.n T * ((k : ℝ) + 1) + w * ((k : ℝ) + 1)⌋₊ :=
             Nat.le_floor (by
               push_cast
               exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)))
         _ <= ⌊w' * ((k : ℝ) + 1)⌋₊ := by
             apply Nat.floor_mono
             have : Op.cost mS.n T * ((k : ℝ) + 1) + w * ((k : ℝ) + 1) = (w + Op.cost mS.n T) * ((k : ℝ) + 1) := by ring
             rw [this]; exact mlmr hww' (by positivity)
   · have hnb : ¬ (Op.Pure T /\ Op.Rat mS.n T /\ Op.rank T = 1) := by
       intro hb; exact ha ⟨hgood, hb.1, hb.2.2⟩
     unfold mSn mV; rw [if_neg (λ h => ha h.1), if_neg ha, if_neg hnb]; apply uHe; apply ame; intro x; change (uHom _).toAdd 0 = 0; exact map_zero _
 radix q {d w w'} hd hw heq := by
   letI := mS.field
   letI := mS.idx
   letI := myW.cFull.toStrict
   let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
   have h1 := pgprc p2 (le_refl (0 : ℝ))
   have h2 := pgprc q hd
   have ha1 : oA (mS.pow p2 0) := ⟨h1.1, h1.2.1, h1.2.2.1⟩
   have ha2 : oA (mS.pow q d) := ⟨h2.1, h2.2.1, h2.2.2.1⟩
   have hle1 : d + Op.cost mS.n (mS.pow p2 0) <= w' := by
     rw [h1.2.2.2]; linarith
   have hle2 : w + Op.cost mS.n (mS.pow q d) <= w' := by
     rw [h2.2.2.2]; linarith
   change (mSn (mS.pow p2 0) d w').range ⊓ (mSn (mS.pow q d) w w').range = ⊥; unfold mSn; rw [if_pos ⟨ha1, hle1⟩, if_pos ⟨ha2, hle2⟩]; apply Stage.Obj.Cut.sg_injective
   have hrg_eq : ∀ {I J : DI} (f : SOH (uObj I) (uObj J)), f.range.sg = f.toAdd.range := λ f => by
     ext y; simp [Stage.Obj.Hom.range, Stage.Obj.Hom.map]
   change (uHom _).range.sg ⊓ (uHom _).range.sg = ⊥; rw [hrg_eq, hrg_eq]; change (lM (I := rI d) (J := rI w') _).range ⊓ (lM (I := rI w) (J := rI w') _).range = ⊥
   rw [lmr, lmr, sgi, ← sgb (rI w')]; congr 1; funext k; rw [Submodule.eq_bot_iff]
   rintro v ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
   funext j
   have hsh1 : oSh (mS.pow p2 0) k = 0 := by
     unfold oSh rD; rw [h1.2.2.2, max_self, zero_mul, Nat.floor_zero]
   have hsh2 : oSh (mS.pow q d) k = rD d k := by
     unfold oSh; rw [h2.2.2.2]
   by_cases hj : j.val < rD d k
   · rw [← hq2]
     simp only [sL, LinearMap.coe_mk, AddHom.coe_mk, hsh2]
     have hn : ¬ (rD d k <= j.val /\ j.val - rD d k < rD w k) := λ h => by omega
     rw [dite_eq_right hn]; rfl
   · rw [← hq1]
     simp only [sL, LinearMap.coe_mk, AddHom.coe_mk, hsh1]
     have hn : ¬ (0 <= j.val /\ j.val - 0 < rD d k) := λ h => by omega
     rw [dite_eq_right hn]; rfl
 res s t := uHom (I := rI s.val.width) (J := rI t.val.width) λ k =>
   rL (rD s.val.width k) (rD t.val.width k)
 res_ev {s t} hthin w := by
   change (uHom (I := rI s.val.width) (J := rI t.val.width) _).comp
     (uHom (I := rI w) (J := rI s.val.width) _) = uHom (I := rI w) (J := rI t.val.width) _
   rw [uHc (I := rI w) (J := rI s.val.width) (K := rI t.val.width)]; congr 1; funext k; apply rLcE; unfold rD; apply Nat.floor_mono; apply mlmr _ (by positivity)
   exact max_le_max_right 0 (mMtw hthin)
 res_act _ _ _ := by
   apply uHe; apply ame; intro x
   change (uHom _).toAdd 0 = 0; exact map_zero _
 V_vol w := vRI w
 slot_vol s := by
   change (uObj (rI s.val.width)).vol = s.val.width; rw [vRI, max_eq_left s.val.width_pos.le]
lemma mGt : ∃ g : Gate, g ≠ 1 := by
 let flip : TapeBits -> TapeBits := λ x i => if i = 0 then !(x i) else x i
 have inv : Function.Involutive flip := by
   intro x; funext i; by_cases hi : i = 0 <;> simp [flip, hi]
 let g : Gate := ⟨⟨flip, flip, inv, inv⟩, ⟨{0}, λ x i hi => ite_eq_right (by simpa using hi), λ x y h i hi => by change flip x i = flip y i; simp only [flip, h i hi]⟩⟩
 refine ⟨g, λ e => ?_⟩
 have he := congrArg (λ k : Gate => k.perm (λ _ => false) 0) e
 exact Bool.noConfusion (show true = false from he)
lemma sDg {K I J : Type} [Field K] [DecidableEq J]
   (g : Gate) (A : Matrix I I (MonoidAlgebra K Gate)) (e : I = J)
   (he : HEq A (Matrix.diagonal (λ _ : J => MonoidAlgebra.single g (1 : K))))
   (hs : ∀ a b k, (A a b).coeff k ≠ 0 -> k ∈ ({1} : Set Gate))
   (hj : Nonempty J) : g = 1 := by
 subst I
 have ha := eq_of_heq he
 obtain ⟨j⟩ := hj; apply hs j j g; rw [ha, Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]; exact one_ne_zero
lemma gNP (g : Gate) (hg : g ≠ 1) :
   letI := mS.field; letI := mS.idx
   ¬ Op.Pure (Op.gate g : mS.R) := by
 letI : Field mS.K := mS.field
 letI : HIdx mS.S := mS.idx
 let d := opIdxDecSeq mS.S
 let r := d.1
 let x : ∀ i, opSeq mS.S mS.K Gate (r i) := λ i =>
   letI : DecidableEq (repSeq mS.S (r i)) := d.2 i
   Matrix.diagonal λ _ => MonoidAlgebra.single g 1
 let A : mS.R := opPay (S := mS.S) (K := mS.K) (G := Gate) r x
 let u := opUnpack A
 let E := opFiberEquiv mS.S mS.K Gate
 let y : Fiber (GermKit.g (repStage mS.S) (opSeq mS.S mS.K Gate)) :=
   ⟨pay r.stage x, (tok_pay r.stage x).trans (g_reidx r (opSeq mS.S mS.K Gate))⟩
 have he : pay u.1.stage u.2 = pay r.stage x := by
   have hu : pay u.1.stage u.2 = (E A).val :=
     (exists_pay (E A).property).choose_spec.choose_spec
   exact hu.trans (congrArg Subtype.val (E.apply_symm_apply y))
 have hw : ∀ᶠ w in SmFl, GermKit.D.mk _ (u.2 (SmTr u.1.stage w)) = GermKit.D.mk _ (x (SmTr r.stage w)) :=
   gce.mp (congrArg Subtype.val he)
 have hunit_r : ∀ᶠ w in SmFl, Nonempty (repSeq mS.S (r (SmTr r.stage w))) := by
   have hrep : ∀ᶠ w in SmFl, repSeq (fixed Unit) (SmTr (repStage (fixed Unit)) w) = Unit :=
     rfu
   filter_upwards [hrep, r.eqv] with w hw heq
   change r (SmTr r.stage w) = SmTr (repStage (fixed Unit)) w at heq; change Nonempty (repSeq (fixed Unit) (r (SmTr r.stage w))); rw [heq, hw]; exact ⟨()⟩
 intro h; change ∀ᶠ w in SmFl, ∀ a b k, (u.2 (SmTr u.1.stage w) a b).coeff k ≠ 0 -> k ∈ ({1} : Set Gate) at h
 obtain ⟨w, hval, hs, hn, hu, hr⟩ := (hw.and (h.and (hunit_r.and (u.1.eqv.and r.eqv)))).exists
 have hi : u.1 (SmTr u.1.stage w) = r (SmTr r.stage w) := hu.trans hr.symm
 letI : DecidableEq (repSeq mS.S (r (SmTr r.stage w))) := d.2 _
 exact hg (sDg g (u.2 (SmTr u.1.stage w)) (congrArg (repSeq mS.S) hi)
   (GermKit.D.mk.inj hval).2 hs hn)
lemma nTT : ¬ TapeTheory := by
 intro hTape
 letI := mS.field
 letI := mS.idx
 letI := pSq.W.cFull
 obtain ⟨g, hg⟩ := mGt
 obtain ⟨t, _⟩ := @TapeTheory.exists_valid hTape mS pSq
 have hsend0 : pSq.send (Op.gate g) 1 1 = hZ _ _ := by
   change mSn (Op.gate g) 1 1 = hZ _ _; unfold mSn; exact if_neg λ h => gNP g hg h.1.2.1
 have h := (t.sendMotion 1 g).len_eq ⊤
 change len (t.sendMotion 1 g ⊤) = (pSq.V 1).obj.vol at h; rw [t.sendMotion_apply, hsend0, pSq.V_vol] at h
 have hzero : (hZ (pSq.V 1).obj (pSq.V 1).obj).map ⊤ = ⊥ := by
   apply le_bot_iff.mp
   intro y hy
   obtain ⟨_, _, rfl⟩ := hy; rfl
 rw [hzero] at h
 have hz : len (⊥ : (pSq.V 1).obj.Cut) = 0 := pSq.W.C.wt_bot _
 rw [hz] at h; norm_num at h
end Conjectures.Bsd.ShaFaithfulV3.TapeRefute

theorem Conjectures.Bsd.ShaV3OpsTheory : ([Conjectures.Bsd.ShaFaithfulV3.TapeTheory] → Conjectures.Bsd.ShaFaithfulV3.OpsTheory) := by
  intro hTape
  exact (Conjectures.Bsd.ShaFaithfulV3.TapeRefute.nTT hTape).elim
