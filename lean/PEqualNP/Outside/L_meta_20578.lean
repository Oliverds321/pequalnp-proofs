import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.PromiseColTree

namespace PEqualNP.Outside.L_meta_20578

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Library.Helpers.PromiseColTree

inductive Code where
  | and (a b : ℕ)
  | or (a b : ℕ)
  | not (a : ℕ)

def asGate : Code → Gate
  | .and a b => ⟨.and, [a, b]⟩
  | .or a b => ⟨.or, [a, b]⟩
  | .not a => ⟨.not, [a]⟩

def codes : List Code := [
    .or 4 62,
    .or 21 25,
    .or 40 42,
    .or 64 65,
    .or 67 66,
    .or 68 41,
    .or 9 39,
    .or 15 70,
    .or 0 41,
    .or 72 19,
    .or 71 73,
    .or 74 25,
    .or 75 50,
    .or 10 52,
    .or 23 77,
    .or 15 36,
    .or 78 79,
    .or 18 35,
    .or 80 81,
    .or 42 82,
    .or 11 48,
    .or 17 84,
    .or 24 58,
    .or 85 86,
    .or 30 50,
    .or 88 11,
    .or 89 60,
    .or 87 90,
    .or 9 34,
    .or 92 0,
    .or 66 55,
    .or 93 94,
    .or 5 20,
    .or 95 96,
    .or 21 63,
    .or 45 98,
    .or 6 36,
    .or 14 51,
    .or 100 101,
    .or 65 102,
    .or 99 103,
    .or 26 45,
    .or 3 105,
    .or 106 4,
    .or 47 54,
    .or 61 108,
    .or 107 109,
    .or 110 1,
    .or 10 100,
    .or 12 112,
    .or 81 56,
    .or 28 60,
    .or 114 115,
    .or 113 116,
    .or 40 46,
    .or 13 52,
    .or 118 119,
    .or 44 19,
    .or 121 64,
    .or 122 14,
    .or 120 123,
    .or 72 112,
    .or 125 53,
    .or 32 65,
    .or 126 127,
    .or 43 86,
    .or 27 129,
    .or 46 96,
    .or 130 131,
    .or 2 55,
    .or 61 133,
    .or 3 59,
    .or 135 100,
    .or 134 136,
    .or 1 115,
    .or 54 119,
    .or 79 139,
    .or 138 140,
    .or 12 135,
    .or 25 43,
    .or 142 143,
    .or 92 64,
    .or 31 145,
    .or 144 146,
    .or 0 38,
    .or 16 28,
    .or 148 149,
    .or 48 108,
    .or 151 29,
    .or 150 152,
    .or 13 42,
    .or 27 154,
    .or 134 57,
    .or 18 156,
    .or 155 157,
    .or 8 33,
    .or 77 159,
    .or 86 160,
    .or 1 161,
    .or 43 106,
    .or 32 84,
    .or 163 164,
    .or 102 125,
    .or 166 39,
    .or 96 37,
    .or 168 127,
    .or 169 138,
    .or 130 49,
    .or 171 26,
    .or 98 172,
    .or 81 70,
    .or 174 47,
    .or 2 37,
    .or 175 176,
    .or 177 29,
    .or 51 59,
    .or 176 78,
    .or 179 180,
    .or 16 159,
    .or 39 182,
    .or 64 183,
    .or 184 3,
    .or 47 185,
    .or 175 24,
    .or 187 151,
    .or 145 28,
    .or 71 53,
    .or 189 190,
    .or 57 26,
    .or 182 22,
    .or 35 193,
    .or 192 194,
    .or 54 195,
    .or 159 44,
    .or 89 154,
    .or 197 198,
    .or 22 0,
    .or 109 200,
    .or 7 143,
    .or 201 202,
    .or 77 120,
    .or 29 20,
    .or 205 45,
    .or 204 206,
    .or 31 17,
    .or 73 208,
    .or 55 38,
    .or 44 53,
    .or 210 211,
    .and 83 91,
    .and 97 104,
    .and 111 117,
    .and 124 128,
    .and 132 137,
    .and 141 147,
    .and 153 158,
    .and 162 165,
    .and 167 170,
    .and 173 178,
    .and 181 186,
    .and 188 69,
    .and 191 196,
    .and 199 203,
    .and 76 207,
    .and 209 212,
    .or 213 214,
    .or 229 215,
    .or 230 216,
    .or 231 217,
    .or 232 218,
    .or 233 219,
    .or 234 220,
    .or 235 221,
    .or 236 222,
    .or 237 223,
    .or 238 224,
    .or 239 225,
    .or 240 226,
    .or 241 227,
    .or 242 228]

def circuit : Circuit := ⟨codes.map asGate, 243⟩
def rows : List ℕ := [0xf2bc7573, 0x59092a9d, 0xc443c8c2, 0x1d58483a, 0x1b7982bb, 0xa8882290, 0x74d0fd25, 0x00041402, 0x6879a8a5, 0xd65a6f1a, 0x7455fba3, 0x24508c1a, 0x3050a010, 0x68658ad5, 0x10a00735, 0x5e55690e, 0x6ab804a4, 0x00b01458, 0xf447af40, 0x00b07351, 0xa88c2290, 0x40d9d7bc, 0x40241486, 0x54058082, 0x6891afb9, 0x50ddf79e, 0x553080be, 0x28c180f8, 0x6ac8ae9e, 0xa6860e80, 0x20508c18, 0x10f01050]

theorem fan : FanInTwo circuit := by
  intro g hg
  obtain ⟨code, _, rfl⟩ := List.mem_map.mp (show g ∈ codes.map asGate from hg)
  cases code <;> simp [asGate]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem good : PEqualNP.Represents.Represents
    (fun u v : Fin 32 => (rows.getD u.val 0).testBit v.val) circuit := by
  apply represents_of_tcols (N := 10) (D := 8) (by decide) circuit rows
  · have h : rows.all (fun x => decide (x < 2 ^ 32)) = true := by decide +kernel
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp h x hx)
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.L_meta_20578

open PEqualNP.Outside.L_meta_20578
theorem PEqualNP.Outside.L_meta_20578 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 180 ∧ PEqualNP.Represents.Represents (fun u v : Fin 32 => (([0xf2bc7573, 0x59092a9d, 0xc443c8c2, 0x1d58483a, 0x1b7982bb, 0xa8882290, 0x74d0fd25, 0x00041402, 0x6879a8a5, 0xd65a6f1a, 0x7455fba3, 0x24508c1a, 0x3050a010, 0x68658ad5, 0x10a00735, 0x5e55690e, 0x6ab804a4, 0x00b01458, 0xf447af40, 0x00b07351, 0xa88c2290, 0x40d9d7bc, 0x40241486, 0x54058082, 0x6891afb9, 0x50ddf79e, 0x553080be, 0x28c180f8, 0x6ac8ae9e, 0xa6860e80, 0x20508c18, 0x10f01050] : List ℕ).getD u.val 0).testBit v.val) C) := by
  exact ⟨circuit, fan, by decide +kernel, good⟩
