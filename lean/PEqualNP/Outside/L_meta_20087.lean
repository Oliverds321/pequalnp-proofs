import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20087

private def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
      ⟨.or, [11, 12]⟩,
      ⟨.or, [10, 16]⟩,
      ⟨.or, [9, 17]⟩,
      ⟨.and, [0, 18]⟩,
      ⟨.or, [13, 15]⟩,
      ⟨.or, [14, 20]⟩,
      ⟨.or, [9, 21]⟩,
      ⟨.and, [1, 22]⟩,
      ⟨.or, [12, 13]⟩,
      ⟨.or, [10, 14]⟩,
      ⟨.or, [24, 25]⟩,
      ⟨.and, [2, 26]⟩,
      ⟨.or, [11, 25]⟩,
      ⟨.or, [28, 15]⟩,
      ⟨.and, [3, 29]⟩,
      ⟨.or, [8, 28]⟩,
      ⟨.and, [4, 31]⟩,
      ⟨.or, [8, 9]⟩,
      ⟨.or, [33, 20]⟩,
      ⟨.and, [5, 34]⟩,
      ⟨.or, [16, 15]⟩,
      ⟨.or, [8, 36]⟩,
      ⟨.and, [6, 37]⟩,
      ⟨.or, [33, 24]⟩,
      ⟨.and, [7, 39]⟩,
      ⟨.or, [19, 23]⟩,
      ⟨.or, [41, 27]⟩,
      ⟨.or, [42, 30]⟩,
      ⟨.or, [43, 32]⟩,
      ⟨.or, [44, 35]⟩,
      ⟨.or, [45, 38]⟩,
      ⟨.or, [46, 40]⟩
    ], 47⟩

private theorem mono : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_20087

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem PEqualNP.Outside.L_meta_20087 : (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (3718182521909076510 : ℕ).testBit (8 * u.val + v.val)) 32) := by
  refine ⟨PEqualNP.Outside.L_meta_20087.C, PEqualNP.Outside.L_meta_20087.mono, by decide, ?_⟩
  decide +kernel
