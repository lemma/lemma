module
public import Proofs.Heap.NumericGraph
public import Proofs.Heap.NumericRoom
public import Proofs.Heap.NumericWrite
public import Proofs.Machine.Eval

/-! Numeric storage charges for completed evaluator entries. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.NumericStorage
open Ir.NumericGraph

variable {program : List ir.program.Node} {heap : eval.heap.Heap}
  {s : eval.numeric.Graph} {g : Graph} {vs : List ℝ}

/-- A completed entry either keeps the store (including a forwarded handle)
or records its value once. A suspension has no completed entry to consume. -/
inductive History (memo : eval.outcome.Memo) : Nat → eval.numeric.Graph → Prop
  | start {t : eval.numeric.Graph} (call : eval.numeric.Graph.new = ok t) : History memo 0 t
  | keep {i : Nat} {t : eval.numeric.Graph} (before : History memo i t)
      (slot : i < memo.entries.val.length) : History memo (i+1) t
  | write {program : List ir.program.Node} {heap : eval.heap.Heap}
      {g : Graph} {vs : List ℝ} {i : Nat} {t : eval.numeric.Graph}
      {e : eval.outcome.Entry} {v : Usize} {a : eval.numeric.Node}
      {n : Node} {x : ℝ} {id : Usize} {u : eval.numeric.Graph}
      (before : History memo i t)
      (slot : memo.entries.val[i]? = some e) (out : e.outcome = .Val v)
      (stored : Stores program heap t g vs)
      (rep : Represents program heap a n) (value : n.eval vs = some x)
      (call : t.record a = ok (id,u)) : History memo (i+1) u

/-- Each key entry consists of three indices and one value index. -/
def Room (n : Nat) (width : Bytes.AddressWidth) : Prop :=
  width.fits n 24 ∧ width.fits n (4 * (width.bits / 8)) ∧
    width.fits (max 16 (4 * n)) (width.bits / 8)

def FitsVectors (s : eval.numeric.Graph) : Prop :=
  ∀ width : Bytes.AddressWidth, width.fits s.nodes.val.length 24 ∧
    width.fits s.index.entries.val.length (4 * (width.bits / 8)) ∧
    width.fits s.index.slots.val.length (width.bits / 8)

/-- A cell either stores an operation handle or is available as an ordinary
numeric leaf. Only operation handles need a separate result cell. -/
structure Backed (s : eval.numeric.Graph) (heap : eval.heap.Heap)
    (handle : Nat → Option Nat) : Prop where
  leaf : ∀ (i : Nat) (id : Usize), s.nodes.val[i]? = some (.Leaf id) → handle id.val = none
  op : ∀ (i : Nat) (a : eval.numeric.Node), s.nodes.val[i]? = some a → source a = none →
    ∃ j, j < heap.cells.val.length ∧ handle j = some i

theorem Stores.leaf_in_heap (h : Stores program heap s g vs) {i : Nat} {id : Usize}
    (pos : s.nodes.val[i]? = some (.Leaf id)) : id.val < heap.cells.val.length := by
  obtain ⟨_,_,rep⟩ := h.atNode _ _ pos
  cases rep with
  | leaf val _ => exact ValueRep.lt val

/-- Only a newly interned operation needs a result cell. Previously
allocated cells retain their handles, including ordinary numeric leaves. -/
theorem Backed.extend {old next : Nat → Option Nat} {dst : eval.heap.Heap}
    {a : eval.numeric.Node} {r : Usize × eval.numeric.Graph}
    (prev : Backed s heap old) (h : Stores program heap s g vs) (growth : Growth s a r)
    (len : heap.cells.val.length ≤ dst.cells.val.length)
    (kept : ∀ j, j < heap.cells.val.length → next j = old j)
    (leaf : ∀ id, a = .Leaf id → next id.val = none)
    (stored : r.2 ≠ s → source a = none → ∃ j, j < dst.cells.val.length ∧ next j = some r.1.val) :
    Backed r.2 dst next := by
  have split (i : Nat) (b : eval.numeric.Node) (pos : r.2.nodes.val[i]? = some b) :
      s.nodes.val[i]? = some b ∨ (r.2 ≠ s ∧ a = b ∧ r.1.val = i) := by
    by_cases eq : r.2 = s
    · exact .inl (eq ▸ pos : s.nodes.val[i]? = some b)
    obtain ⟨app,idx⟩ := growth.resolve_left eq
    rw [app] at pos
    by_cases hi : i < s.nodes.val.length
    · rw [List.getElem?_append_left hi] at pos
      exact .inl pos
    have lt := (List.getElem?_eq_some_iff.mp pos).choose
    simp only [List.length_append,List.length_cons,List.length_nil] at lt
    have last : i = s.nodes.val.length := by omega
    subst i
    exact .inr ⟨eq,by simpa using pos,idx⟩
  constructor
  · intro i id pos
    rcases split i _ pos with before | ⟨_,same,_⟩
    · rw [kept _ (h.leaf_in_heap before),prev.leaf _ _ before]
    · exact leaf _ same
  · intro i b pos src
    rcases split i _ pos with before | ⟨changed,same,idx⟩
    · obtain ⟨j,lt,atJ⟩ := prev.op _ _ before src
      exact ⟨j,lt.trans_le len,(kept _ lt).trans atJ⟩
    · rw [← idx]
      exact stored changed (same.symm ▸ src)

/-- Distinct leaves use distinct original cell IDs. An operation cell
identifies its node directly. These two sets of cells are disjoint. -/
theorem Stores.backed_count (h : Stores program heap s g vs)
    {handle : Nat → Option Nat} (backed : Backed s heap handle) :
    g.length ≤ heap.cells.val.length := by
  have pay (i : Fin s.nodes.val.length) :
      ∃ j : Fin heap.cells.val.length, handle j.val = some i.val ∨
        (handle j.val = none ∧ ∃ id : Usize, j.val = id.val ∧ s.nodes.val[i.val]? = some (.Leaf id)) := by
    have pos := List.getElem?_eq_getElem i.isLt
    generalize ha : s.nodes.val[i.val] = a at pos
    cases a with
    | Leaf id =>
      have inside := h.leaf_in_heap pos
      exact ⟨⟨id.val,inside⟩,.inr ⟨backed.leaf _ _ pos,id,rfl,pos⟩⟩
    | _ =>
      obtain ⟨j,lt,eq⟩ := backed.op _ _ pos rfl
      exact ⟨⟨j,lt⟩,.inl eq⟩
  choose f hf using pay
  have unique : Function.Injective f := by
    intro i j eq
    have left := hf i
    rw [eq] at left
    apply Fin.ext
    rcases left with xi | ⟨xi,a,ai,pi⟩ <;> rcases hf j with xj | ⟨xj,b,bj,pj⟩
    · exact Option.some.inj (xi.symm.trans xj)
    · rw [xi] at xj; contradiction
    · rw [xi] at xj; contradiction
    · cases UScalar.eq_of_val_eq (ai.symm.trans bj)
      exact unique_id h.index pi pj
  simpa [h.size] using Fintype.card_le_of_injective f unique

/-- Before writing the operation's result cell, reserve its node and
index growth using the existing cell-vector allowance. -/
theorem Stores.backed_room (h : Stores program heap s g vs)
    {handle : Nat → Option Nat} (backed : Backed s heap handle)
    (width : Bytes.AddressWidth) (cells : width.fits heap.cells.val.length cellBytes)
    (machine : width.allocationLimit ≤ Usize.max) :
    Room (g.length + 1) width ∧ g.length + 1 ≤ Usize.max := by
  have count := h.backed_count backed
  cases width <;> simp only [Room,cellBytes,Bytes.AddressWidth.fits,
    Bytes.AddressWidth.allocationLimit,Bytes.AddressWidth.bits] at * <;> omega

/-- Reserve room before recording. After the caller stores a fresh operation
handle, the same invariant funds the next record in the extended heap. -/
theorem Stores.record_funded (h : Stores program heap s g vs)
    {old : Nat → Option Nat} (backed : Backed s heap old)
    (width : Bytes.AddressWidth) (cells : width.fits heap.cells.val.length cellBytes)
    (machine : width.allocationLimit ≤ Usize.max) {a n x}
    (rep : Represents program heap a n) (value : n.eval vs = some x) :
    Room (g.length + 1) width ∧
    s.record a ⦃ r => Recorded program heap s g vs n x r ∧
      ∀ (dst : eval.heap.Heap) (next : Nat → Option Nat), HeapExtends heap dst →
        (∀ j, j < heap.cells.val.length → next j = old j) →
        (∀ id, a = .Leaf id → next id.val = none) →
        (r.2 ≠ s → source a = none → ∃ j, j < dst.cells.val.length ∧ next j = some r.1.val) →
        Backed r.2 dst next ∧
        ∃ g' vs', Stores program dst r.2 g' vs' ∧ vs'[r.1.val]? = some x ∧
          g'.length ≤ dst.cells.val.length ⦄ := by
  obtain ⟨room,limit⟩ := h.backed_room backed width cells machine
  refine ⟨room,?_⟩
  obtain ⟨r,call,recorded,growth⟩ := spec_imp_exists (h.record_growth rep value limit)
  rw [call,spec_ok]
  refine ⟨recorded,?_⟩
  intro dst next ext kept leaf stored
  have funded := backed.extend h growth ext.length_le kept leaf stored
  obtain ⟨g',vs',h',atX,_⟩ := recorded
  have result := h'.extend ext
  exact ⟨funded,g',vs',result,atX,result.backed_count funded⟩

theorem vectors {n : Nat} (cap : n ≤ Ir.longest) (width : Bytes.AddressWidth) :
    Room n width := by
  cases width <;> simp only [Ir.longest,Room,Bytes.AddressWidth.fits,
    Bytes.AddressWidth.allocationLimit,Bytes.AddressWidth.bits] at * <;> omega

/-- A first use may intern a leaf and then an operation at the same entry.
Distinct leaves are already bounded by heap cells. -/
theorem Stores.lazy_room (h : Stores program heap s g vs) (width : Bytes.AddressWidth)
    (cells : width.fits heap.cells.val.length cellBytes) (spare : operations s < Ir.longest) :
    Room (g.length + 1) width := by
  have count := h.count
  cases width <;> simp only [Ir.longest,Room,cellBytes,Bytes.AddressWidth.fits,
    Bytes.AddressWidth.allocationLimit,Bytes.AddressWidth.bits] at * <;> omega

theorem Stores.record_leaf (h : Stores program heap s g vs) {id : Usize} {v e k}
    (stored : ValueRep program heap id.val v) (typed : Ir.Value.OfElem v e)
    (numeric : Ir.Elem.kind? e = some k)
    (room : g.length + 1 ≤ Usize.max) :
    s.record (.Leaf id) ⦃ r => ∃ (g' : Graph) (vs' : List ℝ) (x : ℝ),
      Stores program heap r.2 g' vs' ∧ r.2.nodes.val[r.1.val]? = some (.Leaf id) ∧
      vs'[r.1.val]? = some x ∧ v.magnitude = some x ∧ operations r.2 = operations s ⦄ := by
  obtain ⟨r,call,g',vs',_,x,st,_,atX,_,mag⟩ :=
    spec_imp_exists (h.leaf stored typed numeric (fun _ => room))
  have written := NumericStorage.intern s (.Leaf id) h.index (fun _ => by rwa [h.size])
  rw [call,spec_ok] at written
  rw [eval.numeric.Graph.record,call,spec_ok]
  refine ⟨g',vs',x,st,?_,atX,mag,?_⟩
  · rcases written.2 with ⟨same,pos⟩ | ⟨_,nodes,index⟩
    · rwa [same]
    · simp [nodes,index]
  · rcases written.2 with ⟨same,_⟩ | ⟨_,nodes,_⟩
    · rw [same]
    · simp [operations,nodes,List.countP_append,source]

/-- Recording an operand allocates no heap cell. Its original cell funds the
leaf immediately, so gathering another operand uses the same heap budget. -/
theorem Stores.gather (h : Stores program heap s g vs) {handle : Nat → Option Nat}
    (backed : Backed s heap handle) (width : Bytes.AddressWidth)
    (cells : width.fits heap.cells.val.length cellBytes)
    (machine : width.allocationLimit ≤ Usize.max) {id : Usize} {v e k}
    (stored : ValueRep program heap id.val v) (typed : Ir.Value.OfElem v e)
    (numeric : Ir.Elem.kind? e = some k) (ordinary : handle id.val = none) :
    s.record (.Leaf id) ⦃ r => ∃ (g' : Graph) (vs' : List ℝ) (x : ℝ),
      Stores program heap r.2 g' vs' ∧ r.2.nodes.val[r.1.val]? = some (.Leaf id) ∧
      vs'[r.1.val]? = some x ∧ v.magnitude = some x ∧ operations r.2 = operations s ∧
      Backed r.2 heap handle ∧ Room (g'.length + 1) width ∧ g'.length + 1 ≤ Usize.max ⦄ := by
  have limit := (h.backed_room backed width cells machine).2
  obtain ⟨r,call,g',vs',x,st,pos,atX,mag,ops⟩ :=
    spec_imp_exists (h.record_leaf stored typed numeric limit)
  obtain ⟨n,_,key,_,eval⟩ := leaf_agrees typed numeric
  have growth := h.record_growth (.leaf stored key) (eval vs) limit
  rw [call,spec_ok] at growth
  have paid : Backed r.2 heap handle := by
    apply backed.extend h growth.2 le_rfl (fun _ _ => rfl)
    · intro other same
      cases same
      exact ordinary
    · intro _ src
      simp [source] at src
  rw [call,spec_ok]
  exact ⟨g',vs',x,st,pos,atX,mag,ops,paid,st.backed_room paid width cells machine⟩

variable {memo : eval.outcome.Memo} {i : Nat}

theorem History.count (trace : History memo i s) (cap : memo.entries.val.length ≤ Ir.longest) :
    Valid s ∧ s.nodes.val.length ≤ i ∧ i ≤ memo.entries.val.length := by
  induction trace with
  | start call =>
    have h := new_spec
    rw [call,spec_ok] at h
    exact ⟨h.1,by simp [h.2],Nat.zero_le _⟩
  | keep _ slot ih => exact ⟨ih.1,by omega,slot⟩
  | write _ slot _ stored rep value call ih =>
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have size := stored.size
    have h := stored.record rep value (by unfold Ir.longest at cap; omega)
    rw [call,spec_ok] at h
    obtain ⟨g',vs',st,_,shape⟩ := h
    refine ⟨st.index,?_,lt⟩
    rw [st.size]
    rcases shape with ⟨rfl,_,_⟩ | ⟨rfl,_⟩
    · omega
    · simp only [List.length_append,List.length_singleton]
      omega

theorem History.fits (trace : History memo i s) (cap : memo.entries.val.length ≤ Ir.longest) :
    FitsVectors s := by
  obtain ⟨ix,small,limit⟩ := trace.count cap
  intro width
  obtain ⟨nodes,entries,slots⟩ := vectors (small.trans (limit.trans cap)) width
  have bound := ix.slots
  rw [ix.size] at bound ⊢
  exact ⟨nodes,entries,Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) slots⟩

theorem History.next (trace : History memo i s) (cap : memo.entries.val.length ≤ Ir.longest)
    {e v a n x} (slot : memo.entries.val[i]? = some e) (out : e.outcome = .Val v)
    (stored : Stores program heap s g vs) (rep : Represents program heap a n)
    (value : n.eval vs = some x) :
    (∀ width, Room (s.nodes.val.length + 1) width) ∧
    s.record a ⦃ r => Recorded program heap s g vs n x r ∧
      History memo (i+1) r.2 ∧ FitsVectors r.2 ⦄ := by
  have bound := ((Nat.succ_le_succ (trace.count cap).2.1).trans
    (List.getElem?_eq_some_iff.mp slot).choose).trans cap
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨⟨id,t⟩,call,recorded⟩ := spec_imp_exists (stored.record rep value
    (by rw [← stored.size]; unfold Ir.longest at bound; omega))
  have after := trace.write slot out stored rep value call
  rw [call,spec_ok]
  exact ⟨vectors bound,recorded,after,after.fits cap⟩

open Ir

def Budget (memo : eval.outcome.Memo) : Prop :=
  memo.entries.val.length ≤ Ir.longest ∧
  ∀ {i s}, History memo i s → FitsVectors s ∧
    (i < memo.entries.val.length → ∀ width, Room (s.nodes.val.length + 1) width)

theorem budget (cap : memo.entries.val.length ≤ Ir.longest) : Budget memo := by
  refine ⟨cap,?_⟩
  intro i s trace
  refine ⟨trace.fits cap,fun slot => vectors ?_⟩
  exact (Nat.succ_le_succ (trace.count cap).2.1).trans (Nat.le_trans slot cap)

/-- A typed numeric result in the actual memo can supply a leaf before a
subsequent operation. Its original heap ID stays available for inversion. -/
theorem Budget.operand {c : Ctx} {es : List Entry} {entry : Entry} {v e k}
    (cap : Budget memo) (entries : MemoRep c program heap memo es)
    (slot : es[i]? = some entry) (out : entry.outcome = .val v)
    (typed : v.OfElem e) (numeric : e.kind? = some k)
    (h : Stores program heap s g vs) (used : operations s < memo.entries.val.length)
    (width : Bytes.AddressWidth) (cells : width.fits heap.cells.val.length cellBytes)
    (machine : width.allocationLimit ≤ Usize.max) :
    ∃ (id : Usize), ValueRep program heap id.val v ∧ Room g.length.succ width ∧
      s.record (.Leaf id) ⦃ r => ∃ (g' : Graph) (vs' : List ℝ) (x : ℝ),
        Stores program heap r.2 g' vs' ∧ r.2.nodes.val[r.1.val]? = some (.Leaf id) ∧
        vs'[r.1.val]? = some x ∧ v.magnitude = some x ∧ operations r.2 = operations s ∧
        Room g'.length.succ width ∧ g'.length.succ ≤ Usize.max ⦄ := by
  obtain ⟨r,_,_,outcome⟩ := Lemma.Machine.scan_forall₂_get? entries.1 i entry slot
  rw [out] at outcome
  have spare : operations s < longest := lt_of_lt_of_le used cap.1
  have size {n : Nat} (fits : Room n width) : n ≤ Usize.max := by
    have top := fits.1
    unfold Bytes.AddressWidth.fits at top
    omega
  have first := h.lazy_room width cells spare
  generalize he : r.outcome = o at outcome
  cases outcome with
  | @val id _ val =>
    obtain ⟨res,call,g',vs',x,st,pos,atX,mag,same⟩ :=
      spec_imp_exists (h.record_leaf val typed numeric (size first))
    have second := st.lazy_room width cells (by rwa [same])
    refine ⟨id,val,first,?_⟩
    rw [call,spec_ok]
    exact ⟨g',vs',x,st,pos,atX,mag,same,second,size second⟩

/-- For an exact number read from the memo, recording the inverse pair
recovers its physical heap cell. No preview or equality test is needed. -/
theorem Budget.inverse_pair {c : Ctx} {es : List Entry} {entry : Entry} {q : ℚ}
    (cap : Budget memo) (entries : MemoRep c program heap memo es)
    (slot : es[i]? = some entry) (out : entry.outcome = .val (.num q)) (fit : Fits q)
    (h : Stores program heap s g vs) (used : operations s < memo.entries.val.length)
    (width : Bytes.AddressWidth) (cells : width.fits heap.cells.val.length cellBytes)
    (machine : width.allocationLimit ≤ Usize.max)
    (inner outer : ir.syntax.Op) (pair : (inner = .Log ∧ outer = .Exp) ∨
      (inner = .Exp ∧ outer = .Log)) (domain : InDomain (opIr inner) q 0) :
    ∃ (cell leaf mid : Usize) (t u : eval.numeric.Graph) (gs : Graph) (ys : List ℝ),
      ValueRep program heap cell.val (.num q) ∧
      s.record (.Leaf cell) = ok (leaf,t) ∧ t.record (.Unary inner leaf) = ok (mid,u) ∧
      u.record (.Unary outer mid) = ok (leaf,u) ∧ u.node leaf = ok (.Leaf cell) ∧
      Stores program heap u gs ys ∧ ys[mid.val]? = some (realOf (opIr inner) q 0) ∧
      unary (opIr outer) (realOf (opIr inner) q 0) = some (q : ℝ) := by
  have typed := ofElem_number.mpr (Or.inl ⟨q,rfl,fit⟩)
  obtain ⟨cell,val,_,first⟩ := cap.operand entries slot out typed
    (rfl : Elem.number.kind? = some (.dim 0)) h used width cells machine
  obtain ⟨⟨leaf,t⟩,call,gs,ys,x,st,base,atX,mag,_,_,space⟩ := spec_imp_exists first
  change some (q : ℝ) = some x at mag
  cases Option.some.inj mag
  have dom : unary (opIr inner) q = some (realOf (opIr inner) q 0) := by
    rcases pair with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact log_domain.mpr domain
    · rfl
  obtain ⟨⟨mid,u⟩,innerCall,gs',ys',st',atY,rev,eq,_,original⟩ := spec_imp_exists
    (st.record_pair inner outer pair base atX dom space)
  exact ⟨cell,leaf,mid,t,u,gs',ys',val,call,innerCall,rev,original,st',atY,eq⟩

/-- Capacity for any sequence of checked writes scheduled at completed entries. -/
def Capacity (f : eval.context.Ctx → eval.heap.Heap → Result (eval.outcome.Memo × eval.heap.Heap)) :
    Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L →
    ∃ memo heap', f ctx heap = ok (memo,heap') ∧ Budget memo

theorem capacity (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    Capacity eval.eval ∧ Capacity eval.sweep ∧ Capacity eval.total := by
  refine ⟨?_,?_,?_⟩ <;> intro ctx heap c L rep wf init hc hδ setup
  · obtain ⟨m,h,call,_,⟨es,hm⟩,law⟩ :=
      Lemma.Machine.eval_proof hS hC hdet ctx heap c L rep wf init hc hδ setup
    refine ⟨m,h,call,budget ?_⟩
    rw [hm.1.length_eq]
    exact (law es hm).2.2.1.trans setup.planned.hlimit
  · obtain ⟨m,h,call,_,⟨es,hm⟩,law⟩ :=
      Lemma.Machine.sweep_proof hS hC hdet ctx heap c L rep wf init hc hδ setup
    refine ⟨m,h,call,budget ?_⟩
    rw [hm.1.length_eq]
    exact (law es hm).2.2.1.trans setup.planned.hlimit
  · obtain ⟨m,h,call,_,⟨es,hm⟩,law⟩ :=
      Lemma.Machine.total_proof hS hC hdet ctx heap c L rep wf init hc hδ setup
    refine ⟨m,h,call,budget ?_⟩
    rw [hm.1.length_eq]
    exact (law es hm).2.2.1.trans setup.planned.hlimit

end Lemma.Link.NumericStorage
