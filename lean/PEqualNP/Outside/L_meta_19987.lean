import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19987

private def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
      ⟨.or, [8, 15]⟩,
      ⟨.or, [12, 14]⟩,
      ⟨.or, [11, 13]⟩,
      ⟨.or, [10, 16]⟩,
      ⟨.or, [10, 17]⟩,
      ⟨.or, [9, 11]⟩,
      ⟨.or, [9, 13]⟩,
      ⟨.or, [18, 19]⟩,
      ⟨.or, [8, 17]⟩,
      ⟨.or, [19, 22]⟩,
      ⟨.or, [9, 18]⟩,
      ⟨.or, [14, 16]⟩,
      ⟨.or, [15, 26]⟩,
      ⟨.or, [18, 20]⟩,
      ⟨.or, [17, 19]⟩,
      ⟨.or, [21, 27]⟩,
      ⟨.or, [22, 24]⟩,
      ⟨.or, [12, 28]⟩,
      ⟨.or, [20, 21]⟩,
      ⟨.and, [0, 30]⟩,
      ⟨.and, [1, 31]⟩,
      ⟨.and, [2, 33]⟩,
      ⟨.and, [3, 34]⟩,
      ⟨.and, [4, 25]⟩,
      ⟨.and, [5, 29]⟩,
      ⟨.and, [6, 32]⟩,
      ⟨.and, [7, 23]⟩,
      ⟨.or, [41, 42]⟩,
      ⟨.or, [40, 43]⟩,
      ⟨.or, [39, 44]⟩,
      ⟨.or, [38, 45]⟩,
      ⟨.or, [37, 46]⟩,
      ⟨.or, [36, 47]⟩,
      ⟨.or, [35, 48]⟩
    ], 49⟩

private theorem mono : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_19987

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem PEqualNP.Outside.L_meta_19987 : (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (12498470449173941205 : ℕ).testBit (8 * u.val + v.val)) 34) := by
  refine ⟨PEqualNP.Outside.L_meta_19987.C, PEqualNP.Outside.L_meta_19987.mono, by decide, ?_⟩
  decide +kernel
