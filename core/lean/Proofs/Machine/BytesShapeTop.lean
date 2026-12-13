module
public import Proofs.Machine.BytesShape

/-! A list shape check starts at zero independently of the read cursor.
It can discard a prefix of fully checked elements on the first mismatch. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given Lemma.Ir

namespace Lemma.Machine.GlobalBytes

abbrev ShapeItems := alloc.vec.Vec Usize
abbrev itemTestBody (ctx : eval.context.Ctx) (h : eval.heap.Heap) (s : Sup)
    (e : ir.syntax.Elem) (items : ShapeItems) (z : Bool × Usize) :=
  shape_top_loop.body ctx.program ctx.annotations ctx.tables ctx.request h
    s.frame s.instance s.definition s.label s.ty e items z.1 z.2

def ItemTest (ctx : eval.context.Ctx) (h : eval.heap.Heap) (s : Sup) (e : ir.syntax.Elem)
    (items : ShapeItems) (z : Bool × Usize) (r : ControlFlow (Bool × Usize) Bool) : Prop :=
  match r with
  | .done b => b = z.1 ∧ (b = false ∨ items.val.length ≤ z.2.val)
  | .cont t => z.1 = true ∧ t.2.val = z.2.val+1 ∧
    ∃ id rv, items.val[z.2.val]? = some id ∧ ctx.request.values.val[id.val]? = some rv ∧
      ShapeElement ctx h s e rv t.1

def ShapeTop (ctx : eval.context.Ctx) (h : eval.heap.Heap) (s : Sup) (rv : eval.request.ReqVal)
    (b : Bool) :=
  shape_top ctx h s rv = ok b ∧
  match s.ty with
  | .Elem e => ShapeElement ctx h s e rv b
  | .List e => ∀ items, rv = .List items → ∃ start, no_instance e = ok start ∧
    History (itemTestBody ctx h s e items) (ItemTest ctx h s e items) (start,0#usize) b
  | .Keyed .. => b = false

theorem shapeTop {nodes ctx h s rv b i x} (env : DimensionEnv ctx) (wf : WfHeap nodes h)
    (space : TypeSpace (s : Sup).ty) (val : ReqValRep ctx.request.values.val h i x)
    (cap : x.cost + 64 ≤ 2^32) (slot : ctx.request.values.val[i]? = some rv)
    (call : shape_top ctx h s rv = ok b) : ShapeTop ctx h s rv b := by
  refine ⟨call,?_⟩
  have ty := space.2
  unfold shape_top at call
  cases eq : s.ty with
  | Elem e =>
    rw [eq] at call ty
    exact shapeElement env wf ty val cap slot call
  | Keyed =>
    rw [eq] at call
    exact (Result.ok_injective call).symm
  | List e =>
    rw [eq] at call ty
    rintro items rfl
    cases val with
    | list get hits =>
      rw [slot] at get
      cases Option.some.inj get
      rw [ReqVal.cost] at cap
      obtain ⟨start,init,call⟩ := (bind_eq_ok ..).mp call
      rw [← eq] at call
      refine ⟨start,init,(historyOfCall (body := itemTestBody ctx h s e items)
        (work := ItemTest ctx h s e items) (s := (start,0#usize)) (t := b)
        (fun _ => True) (fun _ => True) call trivial ?_).1⟩
      rintro ⟨flag,j⟩ - r body
      refine ⟨?_,by cases r <;> trivial⟩
      dsimp only [itemTestBody,shape_top_loop.body] at body
      split at body
      · split at body
        · obtain ⟨id,atId,body⟩ := (bind_eq_ok ..).mp body
          obtain ⟨v,atVal,body⟩ := (bind_eq_ok ..).mp body
          obtain ⟨pass,check,body⟩ := (bind_eq_ok ..).mp body
          obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
          cases Result.ok_injective body
          have actual := QueryCanon.vec_index_eq_ok atId
          have entry : (ids items)[j.val]? = some id.val := by simp [ids,actual]
          obtain ⟨y,pos,rep⟩ := Lemma.Link.forall₂_getElem? hits entry
          have size := gs_mem_cost (List.mem_of_getElem? pos)
          have value := QueryCanon.vec_index_eq_ok atVal
          exact ⟨by assumption,by simpa using (usize_add_eq_ok.mp inc).2,id,v,actual,value,
            shapeElement env wf ty rep (by omega) value check⟩
        · cases Result.ok_injective body; exact ⟨rfl,.inr (by dsimp only; scalar_tac)⟩
      · cases Result.ok_injective body; exact ⟨rfl,.inl (by simp_all)⟩
    | _ => simp_all only [Option.some.injEq,reduceCtorEq]

def ShapeMember (ctx : eval.context.Ctx) (h : eval.heap.Heap) (frame l : Usize)
    (ty : ir.syntax.Ty) (id : Usize) (b : Bool) :=
  TypeSpace ty ∧ ∃ inst d rv, eval.cells.frame_instance h frame = ok inst ∧
    eval.cells.instance_definition h inst = ok d ∧ ctx.request.values.val[id.val]? = some rv ∧
    ShapeTop ctx h ⟨frame,inst,d,l,ty⟩ rv b

theorem shapeMember {nodes ctx h frame l ty id b x} (env : DimensionEnv ctx) (wf : WfHeap nodes h)
    (space : TypeSpace ty) (val : ReqValRep ctx.request.values.val h (id : Usize).val x)
    (cap : x.cost + 64 ≤ 2^32) (call : shape_of_member ctx h frame l ty id = ok b) :
    ShapeMember ctx h frame l ty id b := by
  unfold shape_of_member at call
  obtain ⟨inst,read,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨d,get,call⟩ := (bind_eq_ok ..).mp call
  rw [space.1,bind_ok] at call
  obtain ⟨rv,atVal,check⟩ := (bind_eq_ok ..).mp call
  have slot := QueryCanon.vec_index_eq_ok atVal
  exact ⟨space,inst,d,rv,read,get,slot,shapeTop env wf space val cap slot check⟩

end Lemma.Machine.GlobalBytes
