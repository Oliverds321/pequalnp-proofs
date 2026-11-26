import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_24092 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (553819 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨⟨[
        ⟨.not, [2]⟩,
        ⟨.or, [0, 1]⟩,
        ⟨.not, [6]⟩,
        ⟨.and, [2, 7]⟩,
        ⟨.and, [3, 4]⟩,
        ⟨.and, [5, 6]⟩,
        ⟨.or, [8, 10]⟩,
        ⟨.or, [9, 11]⟩
      ], 12⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
