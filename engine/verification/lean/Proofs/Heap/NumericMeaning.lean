module
public import Proofs.Heap.NumericStorage
public import Proofs.Steps.ListsHeapFun

/-! Interpretation of interned operations in the evaluator heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.NumericStorage
open Ir.NumericGraph

variable {program : List ir.program.Node} {heap w : eval.heap.Heap}

inductive Represents (program : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.numeric.Node → Node → Prop
  | leaf {id : Usize} {v k n} (stored : ValueRep program heap id.val v)
      (numeric : leaf v = some (k,n)) : Represents program heap (.Leaf id) n
  | unary (op : ir.syntax.Op) (i : Usize) :
      Represents program heap (.Unary op i) (.unary (opIr op) i.val)
  | binary (op : ir.syntax.Op) (i j : Usize) :
      Represents program heap (.Binary op i j) (.binary (opIr op) i.val j.val)
  | power (i id : Usize) {q : ℚ} (stored : ValueRep program heap id.val (.num q)) :
      Represents program heap (.Power i id) (.power i.val q)

theorem Represents.unique {a n m} (x : Represents program heap a n)
    (y : Represents program heap a m) : n = m := by
  cases x <;> cases y
  case leaf.leaf hx nx _ _ hy ny =>
    cases Lists.valueFun hx _ hy
    rw [nx] at ny
    exact (Prod.mk.inj (Option.some.inj ny)).2
  case power.power hx _ hy =>
    cases Lists.valueFun hx _ hy
    rfl
  all_goals rfl

theorem Represents.extend {a n} (x : Represents program heap a n) (ext : HeapExtends heap w) :
    Represents program w a n := by
  cases x with
  | leaf h y => exact .leaf (HeapSpec.heapExtends_value ext h) y
  | unary => exact .unary _ _
  | binary => exact .binary _ _ _
  | power i id h => exact .power i id (HeapSpec.heapExtends_value ext h)

structure Stores (program : List ir.program.Node) (heap : eval.heap.Heap)
    (s : eval.numeric.Graph) (g : Graph) (vs : List ℝ) : Prop where
  index : Valid s
  size : s.nodes.val.length = g.length
  atNode : ∀ (i : Nat) a, s.nodes.val[i]? = some a →
    ∃ n, g[i]? = some n ∧ Represents program heap a n
  meaning : Denotes g vs

variable {s : eval.numeric.Graph} {g : Graph} {vs : List ℝ}

theorem init (program : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.numeric.Graph.new ⦃ r => Stores program heap r [] [] ⦄ := by
  obtain ⟨r,hr,valid,nodes⟩ := spec_imp_exists new_spec
  rw [hr,spec_ok]
  exact ⟨valid,by simp [nodes],by simp [nodes],empty⟩

theorem Stores.extend (h : Stores program heap s g vs) (ext : HeapExtends heap w) :
    Stores program w s g vs := by
  refine ⟨h.index,h.size,?_,h.meaning⟩
  intro i a ha
  obtain ⟨n,pos,r⟩ := h.atNode i a ha
  exact ⟨n,pos,r.extend ext⟩

theorem Stores.intern (h : Stores program heap s g vs)
    {a n x} (rep : Represents program heap a n) (value : n.eval vs = some x)
    (room : a ∉ s.nodes.val → g.length + 1 ≤ Usize.max) :
    s.intern a ⦃ r => ∃ (g' : Graph) (vs' : List ℝ), Stores program heap r.2 g' vs' ∧
      g'[r.1.val]? = some n ∧ vs'[r.1.val]? = some x ∧
      ((g' = g ∧ vs' = vs ∧ r.2 = s) ∨ (g' = g ++ [n] ∧ vs' = vs ++ [x])) ⦄ := by
  obtain ⟨⟨id,out⟩,call,ix,what⟩ := spec_imp_exists
    (NumericStorage.intern s a h.index (by rwa [h.size]))
  rw [call,spec_ok]
  rcases what with ⟨same,pos⟩ | ⟨_,nodes,next⟩
  · obtain ⟨m,atM,rm⟩ := h.atNode _ _ pos
    cases rep.unique rm
    exact ⟨g,vs,by rw [same]; exact h,atM,(h.meaning.hit atM).symm.trans value,
      Or.inl ⟨rfl,rfl,same⟩⟩
  · change id.val = s.nodes.val.length at next
    rw [h.size] at next
    refine ⟨g ++ [n],vs ++ [x],⟨ix,by simp [nodes,h.size],?_,h.meaning.push value⟩,
      by simp [next],by simp [next,← h.meaning.length],Or.inr ⟨rfl,rfl⟩⟩
    intro i b pos
    rw [nodes] at pos
    by_cases lt : i < g.length
    · rw [List.getElem?_append_left (by rwa [h.size])] at pos
      obtain ⟨m,atM,rm⟩ := h.atNode _ _ pos
      exact ⟨m,by rw [List.getElem?_append_left lt,atM],rm⟩
    · have bound := (List.getElem?_eq_some_iff.mp pos).choose
      simp [h.size] at bound
      have eq : i = g.length := by omega
      subst i
      rw [← h.size] at pos
      simp at pos
      subst b
      exact ⟨n,by simp,rep⟩

theorem Stores.inverse (h : Stores program heap s g vs) (op : ir.syntax.Op)
    (id : Usize) (bound : id.val < g.length) :
    s.inverse op id ⦃ r => r.map (·.val) = Ir.NumericGraph.inverse g (opIr op) id.val ⦄ := by
  have lt : id.val < s.nodes.val.length := by rwa [h.size]
  have pos := List.getElem?_eq_getElem lt
  obtain ⟨n,atN,rep⟩ := h.atNode _ _ pos
  generalize ha : s.nodes.val[id.val] = a at pos rep
  rw [eval.numeric.Graph.inverse,read pos,bind_ok]
  unfold Ir.NumericGraph.inverse
  simp only [atN]
  cases rep with
  | leaf stored num =>
    obtain ⟨⟨sc,d⟩,_,eq⟩ := Option.bind_eq_some_iff.mp num
    cases sc <;> simp [operandLeaf] at eq
    all_goals obtain ⟨_,rfl⟩ := eq; cases op <;> rw [spec_ok] <;> rfl
  | unary inner i =>
    cases op <;> first | (rw [spec_ok]; rfl) | (cases inner <;> rw [spec_ok] <;> rfl)
  | binary | power => cases op <;> rw [spec_ok] <;> rfl

theorem Stores.reuse (h : Stores program heap s g vs) (op : ir.syntax.Op)
    {id child : Usize} {x : ℝ} (input : vs[id.val]? = some x)
    (call : s.inverse op id = ok (some child)) :
    child.val < id.val ∧ unary (opIr op) x = vs[child.val]? := by
  have lt := (List.getElem?_eq_some_iff.mp input).choose
  rw [h.meaning.length] at lt
  have inv := h.inverse op id lt
  rw [call,spec_ok] at inv
  exact inverse_sound h.meaning input inv.symm

/-- A successful inverse lookup identifies the original operand even if the
intermediate node was already interned. Neither direction needs a preview. -/
theorem Stores.round_trip (h : Stores program heap s g vs)
    (inner outer : ir.syntax.Op) (pair : (inner = .Log ∧ outer = .Exp) ∨
      (inner = .Exp ∧ outer = .Log)) {id : Usize} {x y : ℝ}
    (input : vs[id.val]? = some x) (domain : unary (opIr inner) x = some y)
    (room : eval.numeric.Node.Unary inner id ∉ s.nodes.val → g.length + 1 ≤ Usize.max) :
    s.intern (.Unary inner id) ⦃ r => ∃ (g' : Graph) (vs' : List ℝ),
      Stores program heap r.2 g' vs' ∧ vs'[r.1.val]? = some y ∧
      r.2.inverse outer r.1 = ok (some id) ∧ unary (opIr outer) y = some x ∧
      g'.length ≤ g.length + 1 ⦄ := by
  obtain ⟨r,call,g',vs',h',pos,val,step⟩ := spec_imp_exists
    (h.intern (x := y) (.unary inner id) (by simp [Node.eval,input,domain]) room)
  rw [call,spec_ok]
  obtain ⟨o,inv,found⟩ := spec_imp_exists
    (h'.inverse outer r.1 (List.getElem?_eq_some_iff.mp pos).choose)
  have orig : o.map (·.val) = some id.val := by
    rw [found]
    unfold Ir.NumericGraph.inverse
    simp only [pos]
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  obtain ⟨j,rfl,eq⟩ := Option.map_eq_some_iff.mp orig
  cases UScalar.eq_of_val_eq eq
  refine ⟨g',vs',h',val,inv,?_,?_⟩
  · rw [(h'.reuse outer val inv).2]
    rcases step with ⟨_,rfl,_⟩ | ⟨_,rfl⟩
    · exact input
    · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp input).choose]
  · rcases step with ⟨rfl,_,_⟩ | ⟨rfl,_⟩ <;> simp

/-- Every step feeds the same handle to both operands. -/
inductive Doubles : Nat → eval.numeric.Graph → Usize → eval.numeric.Graph → Usize → Prop
  | start (s i) : Doubles 0 s i s i
  | more {k s i t j u r} (prior : Doubles k s i t j)
      (call : eval.numeric.Graph.intern t (.Binary .Add j j) = ok (r,u)) :
      Doubles (k+1) s i u r

theorem Stores.doubling (h : Stores program heap s g vs) {id : Usize} {x : ℝ}
    (input : vs[id.val]? = some x) (count : Nat) (room : g.length + count ≤ Usize.max) :
    ∃ (t : eval.numeric.Graph) (i : Usize) (g' : Graph) (vs' : List ℝ), Doubles count s id t i ∧ Stores program heap t g' vs' ∧
      vs'[i.val]? = some (2 ^ count * x) ∧ t.nodes.val.length ≤ g.length + count ∧
      t.index.entries.val.length = t.nodes.val.length ∧
      t.index.slots.val.length ≤ max 16 (4 * (g.length + count)) := by
  induction count with
  | zero =>
    exact ⟨s,id,g,vs,.start _ _,h,by simpa using input,by simp [h.size],h.index.size,
      by simpa [h.index.size,h.size] using h.index.slots⟩
  | succ k ih =>
    obtain ⟨t,i,gg,ww,trace,hg,atI,bound,_,_⟩ := ih (by omega)
    rw [hg.size] at bound
    have next : (Node.binary .add i.val i.val).eval ww = some (2 ^ (k+1) * x) := by
      simp [Node.eval,atI,binary]
      ring
    obtain ⟨⟨j,u⟩,call,g',vs',hu,_,value,change⟩ := spec_imp_exists
      (hg.intern (.binary .Add i i) next (by omega))
    have len : u.nodes.val.length ≤ g.length + (k+1) := by
      change Stores program heap u g' vs' at hu
      rw [hu.size]
      rcases change with ⟨rfl,_,_⟩ | ⟨rfl,_⟩
      · omega
      · simp only [List.length_append,
        List.length_singleton]
        omega
    refine ⟨u,j,g',vs',.more trace call,hu,value,len,hu.index.size,?_⟩
    have slots := hu.index.slots
    rw [hu.index.size] at slots
    exact slots.trans (max_le_max_left _ (Nat.mul_le_mul_left _ len))

theorem Stores.leaf (h : Stores program heap s g vs) {id : Usize} {v e k}
    (stored : ValueRep program heap id.val v) (typed : Ir.Value.OfElem v e)
    (numeric : Ir.Elem.kind? e = some k)
    (room : eval.numeric.Node.Leaf id ∉ s.nodes.val → g.length + 1 ≤ Usize.max) :
    s.intern (.Leaf id) ⦃ r => ∃ (g' : Graph) (vs' : List ℝ) (n : Node) (x : ℝ),
      Stores program heap r.2 g' vs' ∧ g'[r.1.val]? = some n ∧ vs'[r.1.val]? = some x ∧
      Ir.NumericGraph.leaf v = some (k,n) ∧ v.magnitude = some x ⦄ := by
  obtain ⟨n,x,key,mag,eval⟩ := leaf_agrees typed numeric
  obtain ⟨r,call,g',vs',h',atN,atX,_⟩ := spec_imp_exists
    (h.intern (.leaf stored key) (eval vs) room)
  rw [call,spec_ok]
  exact ⟨g',vs',n,x,h',atN,atX,key,mag⟩

private theorem exp_lookup (h : Stores program heap s g vs) {id j : Usize}
    (pos : g[id.val]? = some (.unary .log j.val)) :
    s.inverse .Exp id = ok (some j) := by
  obtain ⟨o,inv,found⟩ := spec_imp_exists
    (h.inverse .Exp id (List.getElem?_eq_some_iff.mp pos).choose)
  unfold Ir.NumericGraph.inverse at found
  rw [pos] at found
  have eq : o.map (·.val) = some j.val := found
  obtain ⟨i,rfl,ij⟩ := Option.map_eq_some_iff.mp eq
  rwa [UScalar.eq_of_val_eq ij] at inv

/-- Two logarithms with indistinguishable previews can coexist in one Rust
store. Both inverse calls are made after the second insertion. -/
theorem Stores.separate_inputs (h : Stores program heap s g vs) {a b : ℚ} {i j : Usize}
    (left : vs[i.val]? = some (a : ℝ)) (right : vs[j.val]? = some (b : ℝ))
    (ha : 1 < a) (hb : 1 < b) (hi : a ≤ 1 + 1 / 10 ^ 30)
    (hj : b ≤ 1 + 1 / 10 ^ 30) (different : a ≠ b) (room : g.length + 2 ≤ Usize.max) :
    Ir.Op.apply δRust .log [.num a] = Ir.Op.apply δRust .log [.num b] ∧
    ∃ (t u : eval.numeric.Graph) (p q : Usize) (g' : Graph) (vs' : List ℝ),
      s.intern (.Unary .Log i) = ok (p,t) ∧ t.intern (.Unary .Log j) = ok (q,u) ∧
      Stores program heap u g' vs' ∧ p ≠ q ∧
      u.inverse .Exp p = ok (some i) ∧ u.inverse .Exp q = ok (some j) := by
  have pa : 0 < (a : ℝ) := by exact_mod_cast zero_lt_one.trans ha
  have pb : 0 < (b : ℝ) := by exact_mod_cast zero_lt_one.trans hb
  refine ⟨by rw [Logarithm.preview_zero faithful_δRust ha hi,
    Logarithm.preview_zero faithful_δRust hb hj],?_⟩
  obtain ⟨⟨p,t⟩,first,g₁,v₁,h₁,pos,_,step₁⟩ := spec_imp_exists
    (h.intern (x := Real.log a) (.unary .Log i)
      (by simp [Node.eval,left,opIr,unary,pa]) (by omega))
  have old : v₁[j.val]? = some (b : ℝ) ∧ g₁.length + 1 ≤ Usize.max := by
    rcases step₁ with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl⟩
    · exact ⟨right,by omega⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp right).choose]
      exact ⟨right,by simp; omega⟩
  obtain ⟨⟨q,u⟩,second,g₂,v₂,h₂,atQ,_,step₂⟩ := spec_imp_exists
    (h₁.intern (x := Real.log b) (.unary .Log j)
      (by simp [Node.eval,old.1,opIr,unary,pb]) (fun _ => old.2))
  have atP : g₂[p.val]? = some (.unary .log i.val) := by
    rcases step₂ with ⟨rfl,_,_⟩ | ⟨rfl,_⟩
    · exact pos
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose]
      exact pos
  refine ⟨t,u,p,q,g₂,v₂,first,second,h₂,?_,exp_lookup h₂ atP,exp_lookup h₂ atQ⟩
  intro eq
  subst q
  have ij := (Node.unary.inj (Option.some.inj (atP.symm.trans atQ))).2
  rw [ij,right] at left
  exact different (by exact_mod_cast (Option.some.inj left).symm)

/-- Even the narrower half-cell allowance suffices when each node has a charge. All three independently growing
vectors fit the target's byte limits. The node layout is at most 24 bytes. -/
theorem Stores.bytes (h : Stores program heap s g vs) (width : Bytes.AddressWidth)
    (budget : g.length * (cellBytes / 2) ≤ width.roomLimit) :
    width.fits s.nodes.val.length 24 ∧
    width.fits s.index.entries.val.length keyEntryBytes ∧
    width.fits s.index.slots.val.length slotBytes := by
  have slots := h.index.slots
  rw [h.index.size,h.size] at slots ⊢
  refine ⟨?_,?_,?_⟩ <;>
    cases width <;> simp only [cellBytes,keyEntryBytes,slotBytes,Bytes.AddressWidth.roomLimit,
      Bytes.AddressWidth.bits,Bytes.AddressWidth.fits,Bytes.AddressWidth.allocationLimit] at * <;>
    omega

end Lemma.Link.NumericStorage
