import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

theorem Conjectures.Bsd.UpperAsmCoreFairwayV1 : (Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreFairwayProp) := by
  intro I _ δ v a b c d siteErr lampNorm headNorm _ _ _ _ hsum hsite hhead hlamp
  have clearErr (i : I) : siteErr i ≤ δ := (hsite i).trans hsum
  refine ⟨⟨clearErr, hhead, hlamp⟩, ?_⟩
  intro δ' v' hδ hv
  exact ⟨fun i => (clearErr i).trans hδ, hhead.trans hv, fun i => (hlamp i).trans hv⟩
