import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20387

private def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
      ⟨.or, [6, 14]⟩,
      ⟨.or, [2, 15]⟩,
      ⟨.or, [11, 12]⟩,
      ⟨.or, [13, 16]⟩,
      ⟨.or, [4, 8]⟩,
      ⟨.or, [3, 17]⟩,
      ⟨.or, [9, 13]⟩,
      ⟨.or, [7, 11]⟩,
      ⟨.or, [1, 21]⟩,
      ⟨.or, [0, 20]⟩,
      ⟨.or, [9, 17]⟩,
      ⟨.or, [7, 10]⟩,
      ⟨.or, [20, 26]⟩,
      ⟨.or, [5, 19]⟩,
      ⟨.or, [3, 23]⟩,
      ⟨.or, [19, 30]⟩,
      ⟨.or, [16, 25]⟩,
      ⟨.or, [18, 22]⟩,
      ⟨.or, [10, 32]⟩,
      ⟨.or, [0, 5]⟩,
      ⟨.or, [12, 24]⟩,
      ⟨.and, [33, 35]⟩,
      ⟨.and, [34, 36]⟩,
      ⟨.and, [27, 29]⟩,
      ⟨.and, [28, 31]⟩,
      ⟨.and, [1, 18]⟩,
      ⟨.or, [40, 41]⟩,
      ⟨.or, [39, 42]⟩,
      ⟨.or, [38, 43]⟩,
      ⟨.or, [37, 44]⟩
    ], 45⟩

private theorem mono : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_20387

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem PEqualNP.Outside.L_meta_20387 : (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (16399645806311595450 : ℕ).testBit (8 * u.val + v.val)) 30) := by
  refine ⟨PEqualNP.Outside.L_meta_20387.C, PEqualNP.Outside.L_meta_20387.mono, by decide, ?_⟩
  decide +kernel
