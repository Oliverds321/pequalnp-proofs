import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_22151 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (16798 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
        ⟨.or, [3, 4]⟩,
        ⟨.and, [0, 6]⟩,
        ⟨.or, [1, 2]⟩,
        ⟨.or, [4, 5]⟩,
        ⟨.or, [3, 9]⟩,
        ⟨.not, [10]⟩,
        ⟨.and, [8, 11]⟩,
        ⟨.or, [7, 12]⟩
      ], 13⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
