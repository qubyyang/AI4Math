import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

theorem Conjectures.Erdos.TuzaTwoStarRelease : (by
  classical
  exact ∀ {V C : Type} [DecidableEq V] (E P : Finset (Finset V))
    (L : V → Finset C) (p : Finset V → C),
    let ok := fun (M : Finset (Finset V)) (q : Finset V → C) =>
      (∀ e ∈ M, ∀ u ∈ e, q e ∈ L u) ∧
        ∀ e ∈ M, ∀ f ∈ M, ∀ u ∈ e, u ∈ f → q e = q f → e = f
    let free := fun (u : V) (j : C) =>
      j ∈ L u ∧ ∀ e ∈ P, u ∈ e → p e ≠ j
    let step := fun (u : V) (i j : C) =>
      j ∈ L u ∧ ∃ e ∈ P, u ∈ e ∧ p e = i ∧ ∀ w ∈ e, w ≠ u → free w j
    let rel := fun (u : V) (i : C) =>
      i ∈ L u ∧ ∃ j, Relation.ReflTransGen (step u) i j ∧ free u j
    (∀ e ∈ E, e.card = 2) →
    P ⊆ E → ok P p →
    (∀ e ∈ E, e ∉ P → ∀ q : Finset V → C, ¬ ok (insert e P) q) →
    ∀ e ∈ E, ∀ i : C, (∀ u ∈ e, rel u i) → e ∈ P) := by
  classical
  intro V C _ E P L p ok free step rel hcard hPE hp hmax e he i hi
  by_contra heP
  have pair_unique {f g : Finset V} {u v : V} (huv : u ≠ v)
      (hf : f ∈ E) (hg : g ∈ E) (huf : u ∈ f) (hvf : v ∈ f)
      (hug : u ∈ g) (hvg : v ∈ g) : f = g := by
    have pair_eq {a : Finset V} (ha : a ∈ E) (hua : u ∈ a) (hva : v ∈ a) :
        ({u, v} : Finset V) = a :=
      Finset.eq_of_subset_of_card_le
        (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          And.intro hua hva)
        (by rw [hcard a ha, Finset.card_pair huv])
    exact (pair_eq hf huf hvf).symm.trans (pair_eq hg hug hvg)
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hcard e he)
  have hu : u ∈ ({u, v} : Finset V) := by simp
  have hv : v ∈ ({u, v} : Finset V) := by simp
  have no_both {f : Finset V} (hf : f ∈ P) (huf : u ∈ f) (hvf : v ∈ f) : False :=
    heP (pair_unique huv he (hPE hf) hu hv huf hvf ▸ hf)
  -- A path of length n ends at a color free in the original coloring.
  let walk (w : V) (n : Nat) : C → Prop :=
    Nat.rec (free w) (fun _ tail a => ∃ b, step w a b ∧ tail b) n
  have walk_exists {w : V} {a b : C} (h : Relation.ReflTransGen (step w) a b)
      (hb : free w b) : ∃ n, walk w n a := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hb⟩
    | head hstep _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hstep, hn⟩
  -- A shortest release path can be implemented by recoloring a single star.
  have release (w : V) (n : Nat) (a : C) (ha : walk w n a)
      (hmin : ∀ m < n, ¬ walk w m a) :
      ∃ q : Finset V → C, ok P q ∧
        (∀ f ∈ P, w ∈ f → q f ≠ a) ∧
        ∀ f ∈ P, q f ≠ p f →
          w ∈ f ∧ (∀ x ∈ f, x ≠ w → free x (q f)) ∧
            ∃ m < n, walk w m (q f) := by
    induction n generalizing a with
    | zero =>
      exact ⟨p, hp, ha.2, fun _ _ h => (h rfl).elim⟩
    | succ n ih =>
      obtain ⟨b, hb, htail⟩ := ha
      obtain ⟨hbL, f, hf, hwf, hfa, hbfree⟩ := hb
      have htailMin (m : Nat) (hm : m < n) (hmwalk : walk w m b) : False :=
        hmin (m + 1) (Nat.succ_lt_succ hm) ⟨b, ⟨hbL, f, hf, hwf, hfa, hbfree⟩, hmwalk⟩
      obtain ⟨q, hq, hqb, hchanged⟩ := ih b htail htailMin
      have hqa (g : Finset V) (hg : g ∈ P) (hwg : w ∈ g) (hga : q g = a) :
          g = f := by
        by_cases hgq : q g = p g
        · exact hp.2 g hg f hf w hwg hwf (hgq.symm.trans (hga.trans hfa.symm))
        · obtain ⟨m, hm, hmwalk⟩ := (hchanged g hg hgq).2.2
          exact (hmin m (Nat.lt_trans hm (Nat.lt_succ_self n)) (hga ▸ hmwalk)).elim
      have hba : b ≠ a := fun h => hmin n (Nat.lt_succ_self n) (h ▸ htail)
      let r (g : Finset V) := if g = f then b else q g
      have hrf : r f = b := ite_eq_left rfl
      have hrg {g : Finset V} (hg : g ≠ f) : r g = q g := ite_eq_right hg
      have hcollision {g : Finset V} (hg : g ∈ P) (hgf : g ≠ f)
          {x : V} (hxf : x ∈ f) (hxg : x ∈ g) (hbg : b = q g) : False := by
        by_cases hxw : x = w
        · exact hqb g hg (hxw ▸ hxg) hbg.symm
        · have hgp : q g = p g := by
            by_contra hne
            exact hgf (pair_unique hxw (hPE hg) (hPE hf) hxg
              (hchanged g hg hne).1 hxf hwf)
          exact (hbfree x hxf hxw).2 g hg hxg (hgp.symm.trans hbg.symm)
      refine ⟨r, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro g hg x hxg
        by_cases hgf : g = f
        · subst g
          rw [hrf]
          by_cases hxw : x = w
          · exact hxw ▸ hbL
          · exact (hbfree x hxg hxw).1
        · exact hrg hgf ▸ hq.1 g hg x hxg
      · intro g hg k hk x hxg hxk heq
        by_cases hgf : g = f
        · subst g
          by_contra hfk
          exact hcollision hk (Ne.symm hfk) hxg hxk (hrf.symm.trans (heq.trans (hrg (Ne.symm hfk))))
        · by_cases hkf : k = f
          · subst k
            exact (hcollision hg hgf hxk hxg (hrf.symm.trans (heq.symm.trans (hrg hgf)))).elim
          · exact hq.2 g hg k hk x hxg hxk ((hrg hgf).symm.trans (heq.trans (hrg hkf)))
      · intro g hg hwg hga
        by_cases hgf : g = f
        · subst g
          exact hba (hrf.symm.trans hga)
        · exact hgf (hqa g hg hwg ((hrg hgf).symm.trans hga))
      · intro g hg hgq
        by_cases hgf : g = f
        · subst g
          refine ⟨hwf, ?_, n, Nat.lt_succ_self n, ?_⟩
          · simpa only [hrf] using hbfree
          · exact hrf ▸ htail
        · rw [hrg hgf] at hgq ⊢
          obtain ⟨hwg, hgfree, k, hk, hkwalk⟩ := hchanged g hg hgq
          exact ⟨hwg, hgfree, k, Nat.lt_trans hk (Nat.lt_succ_self n), hkwalk⟩
  -- Choose a common color minimizing the sum of both path lengths.
  let candidate (t : Nat) : Prop :=
    ∃ a m n, a ∈ L u ∧ a ∈ L v ∧ walk u m a ∧ walk v n a ∧ m + n = t
  obtain ⟨hiu, b, hub, hb⟩ := hi u hu
  obtain ⟨hiv, c, hvc, hc⟩ := hi v hv
  obtain ⟨m, hm⟩ := walk_exists hub hb
  obtain ⟨n, hn⟩ := walk_exists hvc hc
  have hex : ∃ t, candidate t := ⟨m + n, i, m, n, hiu, hiv, hm, hn, rfl⟩
  let : DecidablePred candidate := fun k => Classical.propDecidable (candidate k)
  have hbest : candidate (Nat.find (p := candidate) hex) := Nat.find_spec (p := candidate) hex
  obtain ⟨a, s, t, hau, hav, hs, ht, hsum⟩ := hbest
  have no_shorter (k : Nat) (hk : k < s + t) : ¬ candidate k := by
    have hk' : k < Nat.find (p := candidate) hex := by rwa [← hsum]
    exact Nat.find_min (p := candidate) hex hk'
  have hsu (k : Nat) (hk : k < s) (hw : walk u k a) : False :=
    no_shorter (k + t) (Nat.add_lt_add_right hk t) ⟨a, k, t, hau, hav, hw, ht, rfl⟩
  have hsv (k : Nat) (hk : k < t) (hw : walk v k a) : False :=
    no_shorter (s + k) (Nat.add_lt_add_left hk s) ⟨a, s, k, hau, hav, hs, hw, rfl⟩
  obtain ⟨qu, hqu, hqUa, hcu⟩ := release u s a hs hsu
  obtain ⟨qv, hqv, hqVa, hcv⟩ := release v t a ht hsv
  let r (f : Finset V) := if u ∈ f then qu f else qv f
  have ru {f : Finset V} (hf : u ∈ f) : r f = qu f := ite_eq_left hf
  have rn {f : Finset V} (hf : u ∉ f) : r f = qv f := ite_eq_right hf
  have rv {f : Finset V} (hf : f ∈ P) (hvf : v ∈ f) : r f = qv f :=
    rn (fun huf => no_both hf huf hvf)
  have hr : ok P r := by
    constructor
    · intro f hf w hw
      by_cases huf : u ∈ f
      · exact ru huf ▸ hqu.1 f hf w hw
      · exact rn huf ▸ hqv.1 f hf w hw
    · intro f hf g hg w hwf hwg hfg
      by_cases hwu : w = u
      · subst w
        exact hqu.2 f hf g hg u hwf hwg ((ru hwf).symm.trans (hfg.trans (ru hwg)))
      by_cases hwv : w = v
      · subst w
        exact hqv.2 f hf g hg v hwf hwg ((rv hf hwf).symm.trans (hfg.trans (rv hg hwg)))
      -- At any other vertex, compare the colors chosen by the two stars.
      have mixed {f g : Finset V} (hf : f ∈ P) (hg : g ∈ P)
          (huf : u ∈ f) (hug : u ∉ g) (hwf : w ∈ f) (hwg : w ∈ g)
          (heq : qu f = qv g) : False := by
        have hne : f ≠ g := fun h => hug (h ▸ huf)
        by_cases hfu : qu f = p f
        · by_cases hgv : qv g = p g
          · exact hne (hp.2 f hf g hg w hwf hwg (hfu.symm.trans (heq.trans hgv)))
          · exact ((hcv g hg hgv).2.1 w hwg hwv).2 f hf hwf (hfu.symm.trans heq)
        · have hfree := (hcu f hf hfu).2.1 w hwf hwu
          by_cases hgv : qv g = p g
          · exact hfree.2 g hg hwg (hgv.symm.trans heq.symm)
          · obtain ⟨k, hk, hkw⟩ := (hcu f hf hfu).2.2
            obtain ⟨l, hl, hlw⟩ := (hcv g hg hgv).2.2
            exact no_shorter (k + l) (Nat.add_lt_add hk hl)
              ⟨qu f, k, l, hqu.1 f hf u huf,
                heq ▸ hqv.1 g hg v (hcv g hg hgv).1, hkw, heq ▸ hlw, rfl⟩
      by_cases huf : u ∈ f
      · by_cases hug : u ∈ g
        · exact hqu.2 f hf g hg w hwf hwg ((ru huf).symm.trans (hfg.trans (ru hug)))
        · exact (mixed hf hg huf hug hwf hwg ((ru huf).symm.trans (hfg.trans (rn hug)))).elim
      · by_cases hug : u ∈ g
        · exact (mixed hg hf hug huf hwg hwf ((ru hug).symm.trans (hfg.symm.trans (rn huf)))).elim
        · exact hqv.2 f hf g hg w hwf hwg ((rn huf).symm.trans (hfg.trans (rn hug)))
  let q (f : Finset V) := if f = {u, v} then a else r f
  have qnew : q {u, v} = a := ite_eq_left rfl
  have qold {f : Finset V} (hf : f ∈ P) : q f = r f :=
    have hne : f ≠ ({u, v} : Finset V) := fun h => heP (h ▸ hf)
    ite_eq_right hne
  have avoids {f : Finset V} (hf : f ∈ P) {w : V}
      (hw : w ∈ ({u, v} : Finset V)) (hwf : w ∈ f) : q f ≠ a := by
    rw [qold hf]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [ru hwf]
      exact hqUa f hf hwf
    · obtain rfl := Finset.mem_singleton.mp hw
      rw [rv hf hwf]
      exact hqVa f hf hwf
  apply hmax {u, v} he heP q
  constructor
  · intro f hf w hw
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [qnew]
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hau
      · obtain rfl := Finset.mem_singleton.mp hw
        exact hav
    · exact qold hf ▸ hr.1 f hf w hw
  · intro f hf g hg w hwf hwg heq
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · rfl
      · exact (avoids hg hwf hwg (heq.symm.trans qnew)).elim
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · exact (avoids hf hwg hwf (heq.trans qnew)).elim
      · exact hr.2 f hf g hg w hwf hwg ((qold hf).symm.trans (heq.trans (qold hg)))
