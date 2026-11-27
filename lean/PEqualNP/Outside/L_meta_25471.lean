import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25471

abbrev Tree := FreeAlgebra.Pre Bool Nat

def Tree.node (k : Bool) (a b : Tree) : Tree := if k then .mul a b else .add a b

def Tree.leaves : Tree → List Nat
  | .of i => [i]
  | .ofScalar _ => []
  | .add a b => (Tree.leaves a) ++ (Tree.leaves b)
  | .mul a b => (Tree.leaves a) ++ (Tree.leaves b)

def Tree.eval : Tree → List Bool → Bool
  | .of i, x => x.getD i false
  | .ofScalar b, _ => b
  | .add a b, x => (Tree.eval a x) || (Tree.eval b x)
  | .mul a b, x => (Tree.eval a x) && (Tree.eval b x)

end PEqualNP.Outside.L_meta_25471

namespace PEqualNP.Outside.L_meta_25471

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Tree.replace (t : Tree) (i : Nat) (r : Tree) : Tree :=
  match t with
  | .of j => if j = i then r else .of j
  | .ofScalar b => .ofScalar b
  | .add a b => .add (Tree.replace a i r) (Tree.replace b i r)
  | .mul a b => .mul (Tree.replace a i r) (Tree.replace b i r)

def splice (i : Nat) (r : List Nat) (l : List Nat) : List Nat :=
  l.flatMap fun j => if j = i then r else [j]

lemma Tree.replace_leaves (t r : Tree) (i : Nat) :
    (t.replace i r).leaves = splice i r.leaves t.leaves := by
  induction t with
  | of j => by_cases e : j=i <;> simp [Tree.replace,Tree.leaves,splice,e]
  | ofScalar b => simp [Tree.replace,Tree.leaves,splice]
  | add a b ha hb => simp [Tree.replace,Tree.leaves,splice,ha,hb,List.flatMap_append]
  | mul a b ha hb => simp [Tree.replace,Tree.leaves,splice,ha,hb,List.flatMap_append]

def credit (l : List Nat) : Nat := l.toFinset.card + if l.Nodup then 0 else 1

lemma credit_length (l : List Nat) : credit l ≤ l.length := by
  have h := l.toFinset_card_le
  by_cases d : l.Nodup
  · simpa [credit,d] using h
  · have diff : l.toFinset.card ≠ l.length := fun e => d
      (List.nodup_iff_length_dedup_eq.mpr (by simpa [List.card_toFinset] using e))
    simp [credit,d]; omega

lemma splice_absent (i : Nat) (r l : List Nat) (absent : i ∉ l) : splice i r l = l := by
  induction l with
  | nil => rfl
  | cons a l h =>
    simp only [List.mem_cons,not_or] at absent
    obtain ⟨ne,no⟩ := absent
    simpa [splice,Ne.symm ne] using h no

lemma splice_length (i : Nat) (r l : List Nat) (d : l.Nodup) (hr : r.length ≤ 2) :
    (splice i r l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [splice]
  | cons a l h =>
    obtain ⟨ne,no⟩ := List.nodup_cons.mp d
    by_cases e : a=i
    · subst a
      change ((if i=i then r else [i]) ++ splice i r l).length ≤ _
      simp [splice_absent _ _ _ ne]; omega
    · change ((if a=i then r else [a]) ++ splice i r l).length ≤ _
      simp [e]; have := h no; omega

lemma splice_card (i : Nat) (r l : List Nat) (hr : r.length ≤ 2) :
    (splice i r l).toFinset.card ≤ l.toFinset.card + 1 := by
  by_cases hi : i ∈ l
  · have sub : (splice i r l).toFinset ⊆ l.toFinset.erase i ∪ r.toFinset := by
      intro v hv
      obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
      by_cases e : j = i
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (by simpa [e] using hv))
      · have h : v=j := by simpa [e] using hv
        subst v; exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨e,List.mem_toFinset.mpr hj⟩)
    have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have he := Finset.card_erase_add_one (List.mem_toFinset.mpr hi)
    have cr := r.toFinset_card_le
    omega
  · simp [splice_absent _ _ _ hi]

lemma credit_splice (i : Nat) (r l : List Nat) (hr : r.length ≤ 2) :
    credit (splice i r l) ≤ credit l + 1 := by
  by_cases d : l.Nodup
  · have a := (credit_length (splice i r l)).trans (splice_length i r l d hr)
    simpa [credit,d,List.toFinset_card_of_nodup d] using a
  · have a := splice_card i r l hr
    simp only [credit,ite_eq_right d]
    split <;> omega

def gateTree (g : Gate) : Tree :=
  match g.inputs with
  | [] => .ofScalar (match g.op with | .and => true | _ => false)
  | [a] => .of a
  | a::b::_ => Tree.node (match g.op with | .and => true | _ => false) (.of a) (.of b)

lemma gate_leaves (g : Gate) : (gateTree g).leaves.length ≤ 2 := by
  unfold gateTree
  split
  · exact Nat.zero_le _
  · exact Nat.le_succ 1
  · unfold Tree.node
    split <;> exact Nat.le_refl 2

def back (n : Nat) : List Gate → Tree → Tree
  | [], t => t
  | g::gs, t => (back (n+1) gs t).replace n (gateTree g)

lemma back_credit (n : Nat) (gs : List Gate) (t : Tree) :
    credit (back n gs t).leaves ≤ credit t.leaves + gs.length := by
  induction gs generalizing n with
  | nil => simp [back]
  | cons g gs ih =>
    simp only [back,Tree.replace_leaves,List.length_cons]
    have h := credit_splice n (gateTree g).leaves (back (n+1) gs t).leaves (gate_leaves g)
    have h' := ih (n+1)
    omega

def push (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma eval_gate (g : Gate) (h : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w : List Bool) : (gateTree g).eval w = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  rcases g with ⟨op,ins⟩
  obtain ⟨hop,hlen⟩ := h
  change op = .and ∨ op = .or at hop
  change ins.length ≤ 2 at hlen
  cases ins with
  | nil => rcases hop with rfl | rfl <;> rfl
  | cons a ins =>
    cases ins with
    | nil => rcases hop with rfl | rfl <;> simp [gateTree,Tree.eval,GateOp.eval]
    | cons b ins =>
      cases ins with
      | nil => rcases hop with rfl | rfl <;> simp [gateTree,Tree.node,Tree.eval,GateOp.eval]
      | cons c ins => simp at hlen

lemma Tree.replace_eval (t r : Tree) (w : List Bool) :
    (t.replace w.length r).eval w = t.eval (w ++ [r.eval w]) := by
  induction t with
  | of i =>
    by_cases e : i=w.length
    · simp [Tree.replace,Tree.eval,e]
    by_cases lt : i<w.length
    · simp only [Tree.replace,ite_eq_right e,Tree.eval]
      rw [List.getD_append _ _ _ _ lt]
    · have ow : w.length ≤ i := by omega
      have ow' : (w ++ [r.eval w]).length ≤ i := by simp; omega
      simp only [Tree.replace,ite_eq_right e,Tree.eval]
      rw [List.getD_eq_default _ _ ow,List.getD_eq_default _ _ ow']
  | ofScalar b => rfl
  | add a b ha hb => simp [Tree.replace,Tree.eval,ha,hb]
  | mul a b ha hb => simp [Tree.replace,Tree.eval,ha,hb]

lemma back_eval (gs : List Gate) (t : Tree) (w : List Bool)
    (h : ∀ g∈gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (back w.length gs t).eval w = t.eval (gs.foldl push w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [back,Tree.replace_eval,List.foldl_cons]
    rw [eval_gate g (h g (by simp)) w]
    change (back (w.length+1) gs t).eval (push w g) = _
    have leng : (push w g).length = w.length+1 := by simp [push]
    rw [←leng]
    exact ih (push w g) (fun g hg => h g (by simp [hg]))

theorem formula_bridge (C : Circuit) (n : Nat) (hc : Monotone2 C) :
    ∃ t : Tree, (∀ x : List Bool, x.length = n → t.eval x = C.eval x) ∧
      t.leaves.toFinset.card + (if t.leaves.Nodup then 0 else 1) ≤ C.size+1 := by
  refine ⟨back n C.gates (.of C.output), ?_, ?_⟩
  · intro x hx
    rw [←hx,back_eval _ _ _ hc]
    rfl
  · simpa [credit,Tree.leaves,Circuit.size,Nat.add_comm] using
      back_credit n C.gates (.of C.output)

end PEqualNP.Outside.L_meta_25471

namespace PEqualNP.Outside.L_meta_25471

def projectedWire (i : Fin 4) : Nat := ![1,2,4,5] i

def selected (ws : List Nat) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => projectedWire i ∈ ws)

def supportCode (s : Finset (Fin 4)) : Nat :=
  (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 2 else 0) +
  (if 2 ∈ s then 4 else 0) + (if 3 ∈ s then 8 else 0)

def allowed (s : Finset (Fin 4)) : List (BitVec 9) :=
  match supportCode s with
  | 0 => [0, 511]
  | 1 => [0, 98, 511]
  | 2 => [0, 388, 511]
  | 3 => [0, 98, 388, 486, 511]
  | 4 => [0, 168, 511]
  | 5 => [0, 32, 98, 168, 234, 511]
  | 6 => [0, 128, 168, 388, 428, 511]
  | 7 => [0, 32, 98, 128, 160, 168, 226, 234, 388, 420, 428, 486, 494, 511]
  | 8 => [0, 336, 511]
  | 9 => [0, 64, 98, 336, 370, 511]
  | 10 => [0, 256, 336, 388, 468, 511]
  | 11 => [0, 64, 98, 256, 320, 336, 354, 370, 388, 452, 468, 486, 502, 511]
  | 12 => [0, 168, 336, 504, 511]
  | 13 => [0, 32, 64, 96, 98, 168, 232, 234, 336, 368, 370, 504, 506, 511]
  | 14 => [0, 128, 168, 256, 336, 384, 388, 424, 428, 464, 468, 504, 508, 511]
  | 15 => [0, 32, 64, 96, 98, 128, 160, 168, 192, 226, 232, 234, 256, 288, 320, 336, 354, 368, 370, 384, 388, 420, 424, 428, 452, 464, 468, 480, 482, 484, 486, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510, 511]
  | _ => []

theorem selected_append (x y : List Nat) : selected (x ++ y) = selected x ∪ selected y := by
  ext i
  simp [selected]

theorem selected_disjoint {x y : List Nat} (h : List.Disjoint x y) :
    Disjoint (selected x) (selected y) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact h hi hj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem allowed_closed : ∀ s t : Finset (Fin 4), Disjoint s t →
    (allowed s).all (fun a => (allowed t).all (fun b =>
      decide (a &&& b ∈ allowed (s ∪ t)) && decide (a ||| b ∈ allowed (s ∪ t)))) = true := by
  decide

theorem allowed_merge {s t : Finset (Fin 4)} (hd : Disjoint s t)
    {a b : BitVec 9} (ha : a ∈ allowed s) (hb : b ∈ allowed t) :
    a &&& b ∈ allowed (s ∪ t) ∧ a ||| b ∈ allowed (s ∪ t) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (allowed_closed s t hd) a ha) b hb
  simpa using h

theorem target_missing : ∀ s : Finset (Fin 4), (224 : BitVec 9) ∉ allowed s := by decide

def rawSignature (i : Nat) : BitVec 9 :=
  if i = 1 then 98 else if i = 2 then 388 else if i = 4 then 168 else if i = 5 then 336 else 0

def sample (r : Fin 9) : List Bool :=
  List.ofFn fun i : Fin 8 => (rawSignature i.val).getLsbD r.val

def Tree.signature : Tree → BitVec 9
  | .of i => rawSignature i
  | .ofScalar b => if b then 511 else 0
  | .add a b => Tree.signature a ||| Tree.signature b
  | .mul a b => Tree.signature a &&& Tree.signature b

theorem sample_length (r : Fin 9) : (sample r).length = 8 := by simp [sample]

theorem rawSignature_of_large {i : Nat} (hi : 8 ≤ i) : rawSignature i = 0 := by
  simp [rawSignature, show i ≠ 1 by omega, show i ≠ 2 by omega,
    show i ≠ 4 by omega, show i ≠ 5 by omega]

theorem selected_large {i : Nat} (hi : 8 ≤ i) : selected [i] = ∅ := by
  ext v
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
    Finset.notMem_empty, iff_false]
  fin_cases v <;> simp [projectedWire] <;> omega

theorem raw_allowed (i : Nat) : rawSignature i ∈ allowed (selected [i]) := by
  by_cases h : i < 8
  · exact (of_decide_eq_true (show decide (∀ j : Fin 8,
      rawSignature j.val ∈ allowed (selected [j.val])) = true from rfl)) ⟨i,h⟩
  · have hi : 8 ≤ i := by omega
    rw [rawSignature_of_large hi, selected_large hi]
    decide

theorem signature_allowed (t : Tree) (ht : t.leaves.Nodup) :
    t.signature ∈ allowed (selected t.leaves) := by
  induction t with
  | of i => exact raw_allowed i
  | ofScalar b => cases b <;> decide
  | add a b ia ib =>
    obtain ⟨ha,hb,hab⟩ := List.nodup_append.mp ht
    have hd : List.Disjoint (Tree.leaves a) (Tree.leaves b) := by
      intro n hn hm
      exact hab n hn n hm rfl
    have H := allowed_merge (selected_disjoint hd) (ia ha) (ib hb)
    change _ ∈ allowed (selected ((Tree.leaves a) ++ (Tree.leaves b)))
    rw [selected_append]
    exact H.2
  | mul a b ia ib =>
    obtain ⟨ha,hb,hab⟩ := List.nodup_append.mp ht
    have hd : List.Disjoint (Tree.leaves a) (Tree.leaves b) := by
      intro n hn hm
      exact hab n hn n hm rfl
    have H := allowed_merge (selected_disjoint hd) (ia ha) (ib hb)
    change _ ∈ allowed (selected ((Tree.leaves a) ++ (Tree.leaves b)))
    rw [selected_append]
    exact H.1

theorem signature_sem (t : Tree) (r : Fin 9) :
    t.signature.getLsbD r.val = t.eval (sample r) := by
  induction t with
  | of i =>
    by_cases hi : i < 8
    · interval_cases i <;> rfl
    · have hh : 8 ≤ i := by omega
      simp [Tree.signature, Tree.eval, rawSignature_of_large hh, sample, List.getD,
        hi]
  | ofScalar b =>
    have hh : ∀ (b : Bool) (r : Fin 9),
        ((if b then 511 else 0 : BitVec 9).getLsbD r.val) = b := by decide
    exact hh b r
  | add a b ia ib =>
    simp only [Tree.signature, Tree.eval, BitVec.getLsbD_or, ia, ib]
  | mul a b ia ib =>
    simp only [Tree.signature, Tree.eval, BitVec.getLsbD_and, ia, ib]

theorem no_readonce (t : Tree) (ht : t.leaves.Nodup)
    (he : ∀ r : Fin 9, t.eval (sample r) = (224 : BitVec 9).getLsbD r.val) : False := by
  have eq : t.signature = 224 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact (signature_sem t ⟨i,hi⟩).trans (he ⟨i,hi⟩)
  have hm := signature_allowed t ht
  rw [eq] at hm
  exact target_missing _ hm

end PEqualNP.Outside.L_meta_25471

namespace PEqualNP.Outside.L_meta_25471
open PEqualNP.Represents

theorem bool_op_mono : ∀ a b c d k : Bool, a≤c → b≤d →
    (if k then a&&b else a||b) ≤ (if k then c&&d else c||d) := by decide +kernel

theorem list_tree_mono (t : Tree) (x y : List Bool)
    (le : ∀ i, x.getD i false≤y.getD i false) :
    t.eval x≤t.eval y := by
  induction t with
  | of i => exact le i
  | ofScalar b => exact le_rfl
  | add a b ha hb => exact bool_op_mono _ _ _ _ false ha hb
  | mul a b ha hb => exact bool_op_mono _ _ _ _ true ha hb

private theorem le_on_leaves (t : Tree) (x y : List Bool)
    (le : ∀ i ∈ t.leaves, x.getD i false ≤ y.getD i false) : t.eval x ≤ t.eval y := by
  induction t with
  | of i => exact le i (by simp [Tree.leaves])
  | ofScalar b => exact le_rfl
  | add a b ha hb =>
    exact bool_op_mono _ _ _ _ false (ha (fun i hi => le i (by simp [Tree.leaves, hi])))
      (hb (fun i hi => le i (by simp [Tree.leaves, hi])))
  | mul a b ha hb =>
    exact bool_op_mono _ _ _ _ true (ha (fun i hi => le i (by simp [Tree.leaves, hi])))
      (hb (fun i hi => le i (by simp [Tree.leaves, hi])))

def renamed (p : ℕ → ℕ) : Tree → Tree
  | .of i => .of (p i)
  | .ofScalar b => .ofScalar b
  | .add a b => .add (renamed p a) (renamed p b)
  | .mul a b => .mul (renamed p a) (renamed p b)

theorem renamed_leaves (p : ℕ → ℕ) (t : Tree) : (renamed p t).leaves = t.leaves.map p := by
  induction t <;> simp_all [renamed, Tree.leaves]

theorem renamed_eval (p : ℕ → ℕ) (t : Tree) (x y : List Bool)
    (h : ∀ i, x.getD i false = y.getD (p i) false) : t.eval x = (renamed p t).eval y := by
  induction t <;> simp_all [renamed, Tree.eval]

def inputSample (N : ℕ) (p : ℕ → ℕ) (r : Fin 9) : List Bool :=
  List.ofFn fun i : Fin N => (sample r).getD (p i) false

def Required {n m : ℕ} (A : Fin n → Fin m → Bool) (i : ℕ) : Prop :=
  ∃ u v u' v', A u v = true ∧ A u' v' = false ∧
    ∀ j : Fin (n+m), j.val ≠ i → (oneEach u v).getD j false ≤ (oneEach u' v').getD j false

def Tests {n m : ℕ} (A : Fin n → Fin m → Bool) (p : ℕ → ℕ) : Prop :=
  ∀ r : Fin 9, ∃ u v, A u v = (224 : BitVec 9).getLsbD r.val ∧
    ∀ j : Fin (n+m), if (224 : BitVec 9).getLsbD r.val then
      (oneEach u v).getD j false ≤ (inputSample (n+m) p r).getD j false
    else (inputSample (n+m) p r).getD j false ≤ (oneEach u v).getD j false

theorem required_leaves {n m : ℕ} (A : Fin n → Fin m → Bool) (R : Finset ℕ)
    (hR : ∀ i ∈ R, Required A i) (t : Tree)
    (rep : ∀ u v, t.eval (oneEach u v) = A u v) : R ⊆ t.leaves.toFinset := by
  intro i hi
  obtain ⟨u,v,u',v',hyes,hno,h⟩ := hR i hi
  by_contra hmiss
  have hle := le_on_leaves t (oneEach u v) (oneEach u' v') (by
    intro j hj
    by_cases hjn : j < n+m
    · exact h ⟨j,hjn⟩ (fun e => hmiss (List.mem_toFinset.mpr (e ▸ hj)))
    · rw [List.getD_eq_default _ _ (by simp [oneEach]; omega),
          List.getD_eq_default _ _ (by simp [oneEach]; omega)])
  rw [rep,rep,hyes,hno] at hle
  exact (by decide : ¬ true ≤ false) hle

theorem countLower {n m s : ℕ} (A : Fin n → Fin m → Bool) (R : Finset ℕ)
    (hR : ∀ i ∈ R, Required A i) (hs : s+1 < R.card) : ¬ RepSizeAtMost A s := by
  rintro ⟨C, hC, hsize, hrep⟩
  obtain ⟨t, hval, hcount⟩ := formula_bridge C (n+m) hC
  have hcard := Finset.card_le_card (required_leaves A R hR t fun u v =>
    (hval _ (by simp [oneEach])).trans (hrep u v))
  omega

theorem lower {n m s : ℕ} (A : Fin n → Fin m → Bool) (R : Finset ℕ) (p : ℕ → ℕ)
    (hp : Function.Injective p) (hout : ∀ i, n+m ≤ i → 8 ≤ p i)
    (hR : ∀ i ∈ R, Required A i) (hs : s + 1 ≤ R.card)
    (htest : Tests A p) : ¬ RepSizeAtMost A s := by
  rintro ⟨C, hC, hsize, hrep⟩
  obtain ⟨t, hval, hcount⟩ := formula_bridge C (n+m) hC
  have rep (u : Fin n) (v : Fin m) : t.eval (oneEach u v) = A u v :=
    (hval _ (by simp [oneEach])).trans (hrep u v)
  have hsub := required_leaves A R hR t rep
  have card := Finset.card_le_card hsub
  have nd : t.leaves.Nodup := by
    by_contra hn
    simp only [ite_eq_right hn] at hcount
    omega
  apply no_readonce (renamed p t) (by rw [renamed_leaves]; exact nd.map hp)
  intro r
  have eqv := renamed_eval p t (inputSample (n+m) p r) (sample r) (by
    intro i
    by_cases hi : i<n+m
    · rw [List.getD_eq_getElem _ _ (by simpa [inputSample] using hi)]
      simp [inputSample]
    · rw [List.getD_eq_default _ _ (by simp [inputSample]; omega),
          List.getD_eq_default _ _ (by rw [sample_length]; exact hout i (by omega))])
  rw [←eqv]
  obtain ⟨u,v,hA,hw⟩ := htest r
  cases hb : (224 : BitVec 9).getLsbD r.val with
  | false =>
    apply Bool.eq_false_of_le_false
    rw [←hb, ←hA, ←rep]
    apply list_tree_mono
    intro i
    by_cases hi : i<n+m
    · simpa only [hb, Bool.false_eq_true, ite_false, ite_true] using hw ⟨i,hi⟩
    · rw [List.getD_eq_default _ _ (by simp [inputSample]; omega),
          List.getD_eq_default _ _ (by simp [oneEach]; omega)]
  | true =>
    have hle : t.eval (oneEach u v) ≤ t.eval (inputSample (n+m) p r) := by
      apply list_tree_mono
      intro i
      by_cases hi : i<n+m
      · simpa only [hb, Bool.false_eq_true, ite_false, ite_true] using hw ⟨i,hi⟩
      · rw [List.getD_eq_default _ _ (by simp [oneEach]; omega),
            List.getD_eq_default _ _ (by simp [inputSample]; omega)]
    rw [rep,hA,hb] at hle
    cases hx : t.eval (inputSample (n+m) p r) with
    | false => rw [hx] at hle; exact ((by decide : ¬ true ≤ false) hle).elim
    | true => rfl

def tag (a b c d i : ℕ) : ℕ :=
  if i = a then 1 else if i = b then 2 else if i = c then 4 else if i = d then 5 else 8 + i

theorem tag_injective (a b c d : ℕ) : Function.Injective (tag a b c d) := by
  intro i j he
  unfold tag at he
  split_ifs at he <;> omega

theorem fourLower {n m s : ℕ} (A : Fin n → Fin m → Bool) (R : Finset ℕ)
    (a b c d : Fin (n+m)) (hR : ∀ i ∈ R, Required A i) (hs : s+1 ≤ R.card)
    (ht : Tests A (tag a b c d)) : ¬ RepSizeAtMost A s := by
  apply lower A R (tag a b c d) (tag_injective ..) _ hR hs ht
  intro i hi
  have ha : i ≠ a.val := by omega
  have hb : i ≠ b.val := by omega
  have hc : i ≠ c.val := by omega
  have hd : i ≠ d.val := by omega
  simp [tag,ha,hb,hc,hd]

theorem certifiedLower : ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 5) (v : Fin 5) => (18092097 : ℕ).testBit (5 * u.val + v.val)) 9 := by
  apply fourLower _ (Finset.range 10) 4 0 5 9
  · unfold Required
    decide +kernel
  · decide
  · unfold Tests
    decide +kernel

end PEqualNP.Outside.L_meta_25471

theorem PEqualNP.Outside.L_meta_25471 : (¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (18092097 : ℕ).testBit (5 * u.val + v.val)) 9) := by
  exact PEqualNP.Outside.L_meta_25471.certifiedLower
