import Mathlib
import Conjectures.ArxivProblems.CayleyFourTranscendentalTwoColor
import Conjectures.ArxivProblems.CayleyFourPrimitiveEvalColoring
import Conjectures.ArxivProblems.CayleyFourCyclotomicPqPrimitiveRootColoring

theorem Conjectures.ArxivProblems.CayleyFourCoveredCasesAssemblyColoring : (∀ α : ℂ, ‖α‖ = 1 → (Transcendental ℚ α ∨ (∃ f : Polynomial ℤ, f.IsPrimitive ∧ Irreducible f ∧ Polynomial.aeval α f = 0 ∧ (f.eval 1 ∉ ({-1, 0, 1} : Set ℤ) ∨ f.eval (-1) ∉ ({-1, 0, 1} : Set ℤ))) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ IsPrimitiveRoot α (p * q))) → ∃ c : Algebra.adjoin ℤ ({α} : Set ℂ) → Fin 4, ∀ x y : Algebra.adjoin ℤ ({α} : Set ℂ), (∃ n : ℕ, (y : ℂ) - x = α ^ n ∨ (y : ℂ) - x = -(α ^ n)) → c x ≠ c y) := by
  intro α _ h
  rcases h with htrans | ⟨f, hprim, hirr, haeval, heval⟩ | ⟨p, q, hp, hq, hpq, hroot⟩
  · obtain ⟨c, hc⟩ := Conjectures.ArxivProblems.CayleyFourTranscendentalTwoColor α htrans
    refine ⟨fun x => Fin.castLE (by norm_num) (c x), fun x y hxy hEq => hc x y hxy ?_⟩
    exact Fin.castLE_injective (by norm_num) hEq
  · obtain ⟨c, hc⟩ := Conjectures.ArxivProblems.CayleyFourPrimitiveEvalColoring α f hprim hirr haeval heval
    refine ⟨fun x => Fin.castLE (by norm_num) (c x), fun x y hxy hEq => hc x y hxy ?_⟩
    exact Fin.castLE_injective (by norm_num) hEq
  · exact Conjectures.ArxivProblems.CayleyFourCyclotomicPqPrimitiveRootColoring p q hp hq hpq α hroot
