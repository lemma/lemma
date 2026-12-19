module

public import Proofs.QueryLateRank
public import Proofs.QueryLateHold
public import Proofs.Machine.NamedInv

/-! The memo of the places met on the paths that supplied values name (`paths::follow_alone`): every
such place is an application or a `given` that the request gives rows (`MetPlace`), whose rule gives
one outcome from every memo, reading nothing (`StepFree`). The world of the query keeps the memo and
what is found of the paths between two calls (`NamedOk`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Ir.QueryDepthW.TS

/-- An outcome that the rule of a place gives from every memo, reading nothing, of bounded
dimension, at a place that is no unknown element. -/
def StepFree (c : Ctx) (ρ : Place) (o : Outcome) : Prop :=
  ¬ ρ.IsElement ∧ o.DimBounded ∧ ∀ M, Step c M ρ [] o

end Lemma.Ir.QueryDepthW.TS

namespace Lemma.Link.Follow

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Lists Lemma.Machine
open Lemma.Ir.QueryDepthW.TS

variable {w : Late.World} {A : Annotations}

/-- An application, or a `given` of a member that no argument binds and that the request gives
rows. -/
def MetPlace (c : Ctx) (ρ : Place) : Prop :=
  (∃ f n args, ρ.expr = .apply f n args) ∨
    ∃ l fb, ρ.expr = .given l fb ∧ ρ.frame.instance.argument l = none ∧
      (∃ k, c.req (ρ.frame.instance.path ++ [.label l]) = some (.rows k)) ∧
      ∃ (D : Definition) (m : MemberDecl), c.prog.definitions[ρ.frame.instance.definition]? = some D ∧
        D.member l = some m ∧ m.expr = .given l fb ∧
        ∃ dd, m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)

/-- An entry met: its outcome is the one that the rule of its place gives from every memo. -/
def Met (c : Ctx) (e : Entry) : Prop := MetPlace c e.place ∧ StepFree c e.place e.outcome

/-- The entries of a memo are entries met: one for each place, each a good place of the world in a frame
that the rules make from the root. -/
structure MetMemo (w : Late.World) (A : Annotations) (nodes : List ir.program.Node)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) (es : List Entry) : Prop where
  rep : MemoEntriesRep nodes heap memo es
  nodup : (es.map (·.place)).Nodup
  met : ∀ e ∈ es, Met w.ctx e
  good : ∀ e ∈ es, Late.GoodP w A e.place ∧ Late.Rooted w A e.place

theorem MetMemo.mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} (h : MetMemo w A nodes heap memo es)
    (he : HeapExtends heap heap') : MetMemo w A nodes heap' memo es :=
  ⟨memoEntriesRep_mono (nodesMono_refl nodes) he h.rep, h.nodup, h.met, h.good⟩

/-- What is kept of the paths that were followed: the memo of the places met and what is found of the
paths, in the context `c`. -/
def NamedOk (w : Late.World) (A : Annotations) (nodes : List ir.program.Node)
    (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (named : eval.paths.NamedPaths)
    (memo : eval.outcome.Memo) : Prop :=
  ∃ es, MetMemo w A nodes heap memo es ∧ NInv ctx w.ctx heap (Memo.ofEntries es) named

theorem NamedOk.mono {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap heap' : eval.heap.Heap} {named : eval.paths.NamedPaths} {memo : eval.outcome.Memo}
    (h : NamedOk w A nodes ctx heap named memo) (he : HeapExtends heap heap') :
    NamedOk w A nodes ctx heap' named memo :=
  let ⟨es, hM, hN⟩ := h
  ⟨es, hM.mono he, hN.mono he fun _ _ h => h⟩

end Lemma.Link.Follow
