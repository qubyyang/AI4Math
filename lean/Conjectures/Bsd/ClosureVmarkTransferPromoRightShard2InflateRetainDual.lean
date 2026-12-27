import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkTransferInflateShard

theorem Conjectures.Bsd.ClosureVmarkTransferPromoRightShard2InflateRetainDual : ((∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∀ (l₂ : Finset ℕ), ∃ (qr : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (mr : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull qr r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat l₂).Valid (fun _ _ => True) mr) → (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → ∀ (l r : Finset ℕ) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' r 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) m' → ∃ (q'' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m'' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q'' r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q'' r (Conjectures.Bsd.SeedC04.WallDom.rat (l ∪ r)).Valid (fun _ _ => True) m'') → ∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∀ (l₂ l₃ : Finset ℕ) (Dr : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop), ∃ (qr : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (mr : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull qr r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ (l₂ ∩ l₃)) ∪ r)).Valid Dr mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat (l ∩ (l₂ ∩ l₃))).Valid Dr mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ (l₂ ∩ l₃)) ∪ r)).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat (l ∩ (l₂ ∩ l₃))).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked qr r mr) := by
  intro exitRight inflate
  intro T _ _ _ W _ _ _ _ _ _ P _ _ _ _ E K D₀ q
    good sep full c z l r hz hlr hzl hlrc hn hcz hclr l₂ l₃ Dr
  obtain ⟨q₀, m₀, hf₀, hm₁, hm₂⟩ :=
    exitRight T (K := K) (D₀ := D₀) (q := q) good sep full c z l r
      hz hlr hzl hlrc hn hcz hclr (l₂ ∩ l₃)
  obtain ⟨qr, mr, hf, hm⟩ :=
    Conjectures.Bsd.ClosureVmarkTransferInflateShard inflate T (K := K) (D₀ := D₀) (q := q)
      good l (l₂ ∩ l₃) r q₀ m₀ hf₀ hm₁ hm₂
  have restrictMark (u : Finset ℕ) (hu : u ⊆ (l ∩ (l₂ ∩ l₃)) ∪ r)
      (D : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop) :
      Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r
        (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid D mr := by
    have validMono (H : Conjectures.Bsd.SeedC03.HMat ℕ)
        (h : (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid H) :
        (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ (l₂ ∩ l₃)) ∪ r)).Valid H :=
      ⟨⟨fun _ _ e => hu (h.1.1 e), fun _ _ e => hu (h.1.2 e)⟩, h.2⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro A H u a b e
      exact hm.laws.on a (validMono H b) e
    · intro A a
      exact hm.laws.one a
    · intro A H u v a b e f
      exact hm.laws.add a (validMono H b) e f
    · intro A H J u v a b d e f
      exact hm.laws.mul a (validMono H b) (validMono J d) e f
    · intro A H u p a b e hp
      exact hm.laws.comm a (validMono H b) e hp
    · intro A H u v a b e g ne
      exact hm.cover a (validMono H b) e g ne
    · intro A a d
      exact hm.linear a d
    · intro A H f v a b e row _ Bx w g bb
      exact hm.map_cut a (validMono H b) e row trivial Bx w g bb
  exact ⟨qr, mr, hf, restrictMark _ (fun _ h => h) Dr,
    restrictMark _ Finset.subset_union_left Dr, hm,
    restrictMark _ Finset.subset_union_left (fun _ _ => True),
    restrictMark r Finset.subset_union_right (fun _ _ => True)⟩
