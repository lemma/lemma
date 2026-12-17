module
public import Proofs.Heap.NumericMeaning

/-! Recording a checked numeric result. A direct inverse returns its original
handle. Every other operation uses the structural index. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.NumericStorage
open Ir.NumericGraph

variable {program : List ir.program.Node} {heap : eval.heap.Heap}
  {s : eval.numeric.Graph} {g : Graph} {vs : List ℝ}

/-- The domain proof for a new node already implies the index checks in Rust. -/
theorem Stores.child (h : Stores program heap s g vs) {n : Node} {x : ℝ}
    (value : n.eval vs = some x) {id : Usize} (member : id.val ∈ n.children) :
    id < s.nodes.len := by
  have earlier := (h.meaning.push value).earlier (i := g.length) (n := n) (by simp) member
  change id.val < s.nodes.len.val
  simpa [h.size] using earlier

def Recorded (program : List ir.program.Node) (heap : eval.heap.Heap) (s : eval.numeric.Graph)
    (g : Graph) (vs : List ℝ) (n : Node) (x : ℝ) (r : Usize × eval.numeric.Graph) : Prop :=
  ∃ (g' : Graph) (vs' : List ℝ), Stores program heap r.2 g' vs' ∧ vs'[r.1.val]? = some x ∧
    ((g' = g ∧ vs' = vs ∧ r.2 = s) ∨ (g' = g ++ [n] ∧ vs' = vs ++ [x]))

def Growth (s : eval.numeric.Graph) (a : eval.numeric.Node) (r : Usize × eval.numeric.Graph) : Prop :=
  r.2 = s ∨ (r.2.nodes.val = s.nodes.val ++ [a] ∧ r.1.val = s.nodes.val.length)

theorem Stores.record_growth (h : Stores program heap s g vs) {a n x}
    (rep : Represents program heap a n) (value : n.eval vs = some x)
    (room : g.length + 1 ≤ Usize.max) :
    s.record a ⦃ r => Recorded program heap s g vs n x r ∧ Growth s a r ⦄ := by
  have insert : s.intern a ⦃ r => Recorded program heap s g vs n x r ∧ Growth s a r ⦄ := by
    obtain ⟨r,call,g',vs',h',_,atX,step⟩ :=
      spec_imp_exists (h.intern rep value (fun _ => room))
    rw [call,spec_ok]
    refine ⟨⟨g',vs',h',atX,step⟩,?_⟩
    have result := NumericStorage.intern s a h.index (fun _ => by rwa [h.size])
    rw [call,spec_ok] at result
    rcases result.2 with ⟨same,_⟩ | ⟨_,added,id⟩
    · exact Or.inl same
    · exact Or.inr ⟨added,id⟩
  cases rep with
  | leaf => exact insert
  | power i id stored =>
    have lt := h.child value (id := i) (by simp [Node.children])
    simpa only [eval.numeric.Graph.record,massert,lt,↓reduceIte,bind_ok] using insert
  | binary op i j =>
    have left := h.child value (id := i) (by simp [Node.children])
    have right := h.child value (id := j) (by simp [Node.children])
    simpa only [eval.numeric.Graph.record,massert,left,right,↓reduceIte,bind_ok] using insert
  | unary op i =>
    obtain ⟨z,input,domain⟩ := Option.bind_eq_some_iff.mp value
    have lt := (List.getElem?_eq_some_iff.mp input).choose
    rw [h.meaning.length] at lt
    obtain ⟨o,call,_⟩ := spec_imp_exists (h.inverse op i lt)
    simp only [eval.numeric.Graph.record,call,bind_ok]
    cases o with
    | none => exact insert
    | some id =>
      have atX := (h.reuse op input call).2.symm.trans domain
      rw [spec_ok]
      exact ⟨⟨g,vs,h,atX,Or.inl ⟨rfl,rfl,rfl⟩⟩,Or.inl rfl⟩

theorem Stores.record (h : Stores program heap s g vs) {a n x}
    (rep : Represents program heap a n) (value : n.eval vs = some x)
    (room : g.length + 1 ≤ Usize.max) :
    s.record a ⦃ r => Recorded program heap s g vs n x r ⦄ := by
  obtain ⟨r,call,recorded,_⟩ := spec_imp_exists (h.record_growth rep value room)
  rw [call,spec_ok]
  exact recorded

/-- Recording either inverse pair on a leaf recovers the original handle.
The second write preserves the entire store, including the intermediate. -/
theorem Stores.record_pair (h : Stores program heap s g vs)
    (inner outer : ir.syntax.Op) (pair : (inner = .Log ∧ outer = .Exp) ∨
      (inner = .Exp ∧ outer = .Log)) {id cell : Usize} {x y : ℝ}
    (base : s.nodes.val[id.val]? = some (.Leaf cell))
    (input : vs[id.val]? = some x) (domain : unary (opIr inner) x = some y)
    (room : g.length + 1 ≤ Usize.max) :
    s.record (.Unary inner id) ⦃ r => ∃ (g' : Graph) (vs' : List ℝ),
      Stores program heap r.2 g' vs' ∧ vs'[r.1.val]? = some y ∧
      r.2.record (.Unary outer r.1) = ok (id,r.2) ∧ unary (opIr outer) y = some x ∧
      g'.length ≤ g.length + 1 ∧ r.2.node id = ok (.Leaf cell) ⦄ := by
  have inv : s.inverse inner id = ok none := by
    rw [eval.numeric.Graph.inverse,read base,bind_ok]
    cases inner <;> rfl
  obtain ⟨r,call,g',vs',st,atY,rev,eq,bound⟩ := spec_imp_exists
    (h.round_trip inner outer pair input domain (fun _ => room))
  simp only [eval.numeric.Graph.record,inv,bind_ok,call,spec_ok]
  refine ⟨g',vs',st,atY,by rw [rev,bind_ok],eq,bound,read ?_⟩
  have write := NumericStorage.intern s (.Unary inner id) h.index (fun _ => by rwa [h.size])
  rw [call,spec_ok] at write
  rcases write.2 with ⟨same,_⟩ | ⟨_,nodes,_⟩
  · rwa [same]
  · rwa [nodes,List.getElem?_append_left (List.getElem?_eq_some_iff.mp base).choose]

/-- A replay into a different heap must use destination handles for all
children. The operation and rational exponent stay unchanged. -/
def relocate (f : Nat → Nat) : Node → Node
  | .fraction q => .fraction q
  | .radical a => .radical a
  | .unary op j => .unary op (f j)
  | .binary op j k => .binary op (f j) (f k)
  | .power j q => .power (f j) q

/-- Only indices in the copied prefix have an assigned destination. Different
source indices can reuse the same destination after an exact reduction. -/
def Copied (src dst : List ℝ) (f : Nat → Nat) (len : Nat) : Prop :=
  ∀ j, j < len → dst[f j]? = src[j]?

theorem relocate_children {src : Graph} {xs : List ℝ} {f : Nat → Nat} {i : Nat} {n : Node}
    (valid : Denotes src xs) (pos : src[i]? = some n) (read : ∀ j ∈ n.children, vs[f j]? = xs[j]?) :
    (relocate f n).eval vs = xs[i]? := by
  rw [← valid.hit pos]
  cases n with
  | fraction | radical => rfl
  | unary op j => simp only [relocate,Node.eval,read j (by simp [Node.children])]
  | binary op j k =>
    simp only [relocate,Node.eval,read j (by simp [Node.children]),read k (by simp [Node.children])]
  | power j q => simp only [relocate,Node.eval,read j (by simp [Node.children])]

theorem relocate_eval {src : Graph} {xs : List ℝ} {f : Nat → Nat} {i : Nat} {n : Node}
    (valid : Denotes src xs) (pos : src[i]? = some n) (prior : Copied xs vs f i) :
    (relocate f n).eval vs = xs[i]? :=
  relocate_children valid pos (fun j child => prior j (valid.earlier pos child))

theorem Stores.replay (h : Stores program heap s g vs)
    {src : Graph} {xs : List ℝ} {f : Nat → Nat} {i : Nat} {n : Node} {a : eval.numeric.Node}
    (valid : Denotes src xs) (pos : src[i]? = some n) (prior : Copied xs vs f i)
    (rep : Represents program heap a (relocate f n)) (room : g.length + 1 ≤ Usize.max) :
    s.record a ⦃ r => ∃ (g' : Graph) (vs' : List ℝ),
      Stores program heap r.2 g' vs' ∧ g'.length ≤ g.length + 1 ∧
      Copied xs vs' (Function.update f i r.1.val) (i+1) ⦄ := by
  have bound := (List.getElem?_eq_some_iff.mp pos).choose
  rw [← valid.length] at bound
  have value := (relocate_eval valid pos prior).trans (List.getElem?_eq_getElem bound)
  obtain ⟨r,call,g',vs',st,atX,shape⟩ := spec_imp_exists (h.record rep value room)
  rw [call,spec_ok]
  refine ⟨g',vs',st,?_,?_⟩
  · rcases shape with ⟨rfl,_,_⟩ | ⟨rfl,_⟩ <;> simp
  intro j hj
  by_cases eq : j = i
  · subst j
    rw [Function.update_self,atX,List.getElem?_eq_getElem bound]
  rw [Function.update_of_ne eq]
  have earlier := prior j (by omega)
  rcases shape with ⟨_,rfl,_⟩ | ⟨_,rfl⟩
  · exact earlier
  · have old := earlier.trans (List.getElem?_eq_getElem (by omega))
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose,earlier]

/-- A reindexing between heaps only needs the numeric cells referenced by
leaves and the rational parameters of power nodes. -/
def Carries (src : eval.numeric.Graph) (program : List ir.program.Node)
    (heap dst : eval.heap.Heap) (cells : Usize → Usize) : Prop :=
  ∀ (id : Usize), (.Leaf id ∈ src.nodes.val ∨ ∃ j, .Power j id ∈ src.nodes.val) →
    ∀ v, ValueRep program heap id.val v → ValueRep program dst (cells id).val v

def remap (cells : Usize → Usize) (f : Nat → Usize) :
    eval.numeric.Node → eval.numeric.Node
  | .Leaf id => .Leaf (cells id)
  | .Unary op j => .Unary op (f j.val)
  | .Binary op j k => .Binary op (f j.val) (f k.val)
  | .Power j id => .Power (f j.val) (cells id)

theorem Represents.remap {src : eval.numeric.Graph} {dst : eval.heap.Heap}
    {cells : Usize → Usize} {a n} (rep : Represents program heap a n)
    (pos : a ∈ src.nodes.val) (carry : Carries src program heap dst cells)
    (f : Nat → Usize) :
    Represents program dst (NumericStorage.remap cells f a) (relocate (fun j => (f j).val) n) := by
  cases rep with
  | leaf val num =>
    obtain ⟨⟨sc,d⟩,_,eq⟩ := Option.bind_eq_some_iff.mp num
    cases sc <;> simp [operandLeaf] at eq
    all_goals obtain ⟨_,rfl⟩ := eq; exact .leaf (carry _ (.inl pos) _ val) num
  | unary op j => exact .unary op _
  | binary op j k => exact .binary op _ _
  | power j id val => exact .power _ _ (carry id (.inr ⟨j,pos⟩) _ val)

/-- Actual destination writes in source order. The empty mapping has no
readable indices. Each write assigns the next one from its returned handle. -/
inductive Replay (src start : eval.numeric.Graph) (cells : Usize → Usize) :
    Nat → eval.numeric.Graph → (Nat → Usize) → Prop
  | empty (f : Nat → Usize) : Replay src start cells 0 start f
  | step {i : Nat} {t u : eval.numeric.Graph} {f : Nat → Usize} {a : eval.numeric.Node}
      {id : Usize} (before : Replay src start cells i t f)
      (pos : src.nodes.val[i]? = some a)
      (call : t.record (remap cells f a) = ok (id,u)) :
      Replay src start cells (i+1) u (Function.update f i id)

theorem Stores.copy_prefix {src : eval.numeric.Graph} {ns : Graph} {xs : List ℝ}
    {dst : eval.heap.Heap} {cells : Usize → Usize}
    (source : Stores program heap src ns xs) (target : Stores program dst s g vs)
    (carry : Carries src program heap dst cells) {len : Nat} (limit : len ≤ ns.length)
    (room : g.length + len ≤ Usize.max) :
    ∃ t f g' vs', Replay src s cells len t f ∧ Stores program dst t g' vs' ∧
      g'.length ≤ g.length + len ∧ Copied xs vs' (fun j => (f j).val) len := by
  induction len with
  | zero =>
    exact ⟨s,fun _ => 0#usize,g,vs,.empty _,target,by simp,by intro j hj; omega⟩
  | succ i ih =>
    obtain ⟨t,f,gs,ys,history,st,size,prior⟩ := ih (by omega) (by omega)
    have lt : i < src.nodes.val.length := by rw [source.size]; omega
    have pos := List.getElem?_eq_getElem lt
    obtain ⟨n,atN,rep⟩ := source.atNode _ _ pos
    obtain ⟨⟨id,u⟩,call,g',vs',stored,bound,after⟩ := spec_imp_exists
      (st.replay source.meaning atN prior
        (rep.remap (List.mem_of_getElem? pos) carry f) (by omega))
    refine ⟨u,Function.update f i id,g',vs',.step history pos call,stored,by omega,?_⟩
    intro j hj
    have h := after j hj
    by_cases eq : j = i
    · subst j
      simpa using h
    · simpa [Function.update_of_ne eq] using h

end Lemma.Link.NumericStorage
