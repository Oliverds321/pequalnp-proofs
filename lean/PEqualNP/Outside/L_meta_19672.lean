import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_19672 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (16269393 : ℕ).testBit (5 * u.val + v.val)) C) := by
  refine ⟨⟨[
        ⟨.and, [0, 5]⟩,
        ⟨.and, [9, 4]⟩,
        ⟨.or, [9, 4]⟩,
        ⟨.or, [1, 10]⟩,
        ⟨.or, [1, 11]⟩,
        ⟨.or, [12, 13]⟩,
        ⟨.not, [14]⟩,
        ⟨.or, [6, 16]⟩,
        ⟨.and, [15, 17]⟩
      ], 18⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
