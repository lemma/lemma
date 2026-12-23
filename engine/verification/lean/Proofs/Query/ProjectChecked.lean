module
public import Proofs.Query.ProjectResults

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

open Lemma.Link.WorldEnsure (Fit)
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

private theorem projection_space {n k d old stride limit : Nat}
    (few : k ≤ n) (le : d ≤ 2 * n)
    (cells : (12 * n + 1) * 96 < limit) (items : 65536 * 8 < limit)
    (bytes : (old + 2 * n) * stride < limit) :
    (n + k + 1) * 96 < limit ∧ k * stride < limit ∧ (old + k) * stride < limit ∧
    (6 * d + 1) * 96 < limit ∧ (2 * k + 1) * 96 < limit ∧
    16 * 8 < limit ∧ 2 * k * stride < limit := by
  have fit (a : Nat) (low : a ≤ old + 2 * n) := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right stride low) bytes
  have index (a : Nat) (low : a ≤ 12 * n + 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 96 low) cells
  clear cells bytes
  have start := Nat.lt_of_le_of_lt (show 16 * 8 ≤ 65536 * 8 by decide) items
  clear items
  exact ⟨index _ (by omega),fit _ (by omega),fit _ (by omega),index _ (by omega),
    index _ (by omega),start,fit _ (by omega)⟩

/-- Frame creation, missing dependencies and the final join follow the same
host history. A suspension returns all missing members in encounter order. -/
theorem StrictHost.checked_projection (b : StrictHost host m live)
    (fresh : FreshHost outcome.Place host m live b.place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {w : Late.World} {ctx : eval.context.Ctx}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hp : ProgramRep ctx.program w.ctx.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val) {heap : eval.heap.Heap}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    {rr : eval.query.astep.ReadReps} {qs : List Place} {R : Place → ARec}
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr qs R)
    (hA : ∀ ρ ∈ qs, Late.ARec.Rep w ρ (R ρ)) {place : eval.outcome.Place} {Φ : Frame} {e : Expr}
    {lab : Nat} {ds : Finset Nat} {ty : Ty}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .project e lab ds ty⟩)
    (more : alloc.vec.Vec eval.outcome.Place)
    (hmem : ∀ j, Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) → ∃ ρ, memberPlace w.ctx.prog lab j = some ρ)
    (hfit : Fit heap 5) (hroomm : more.val.length ≤ heapRoom)
    (cells : (12 * heap.cells.val.length + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : (more.val.length + 2 * heap.cells.val.length) * b.place.val < 2 ^ (m.bits - 1)) :
    eval.query.astep.try_abstract_member (eval.cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket outcome.Place host) (eval.table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) ctx heap rr place more state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧
        ((live r.2.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          Lemma.Link.QueryLists.directMember ctx heap rr place more = ok (r.1,r.2.1,r.2.2.1) ∧
          Kept ctx.program.exprs.nodes.val heap r.2.1 ∧
          (∀ q, r.1 = .Err (.Need q) → MemberNeeds ctx.program.exprs.nodes.val w qs R Φ e lab r.2.1 more
            r.2.2.1 q) ∧
          (∀ s, r.1 = .Err (.Stop s) → s = .Index) ∧
          ∀ res, r.1 = .Ok res → r.2.2.1.val = more.val ∧ Fit r.2.1 0 ∧
            ∃ C rs, RepRep ctx.program.exprs.nodes.val r.2.1 res.rep C ∧
            Exact (Clo (MemberOut w ⟨Φ, .project e lab ds ty⟩)) C ∧
            List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) res.reads.val rs ∧ rs.Nodup ∧
            (∀ ρ, ρ ∈ rs ↔ MemberRead w ⟨Φ, .project e lab ds ty⟩ ρ) ∧
            rs.length ≤ Usize.max / 4 ∧ rs.length ≤ 2 * heap.cells.val.length ∧
            r.2.1.cells.val.length ≤ 2 * heap.cells.val.length) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
          reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  let active (s : M) := ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied (_ : M) (reason : storage.Stop) :=
    ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  refine spec_mono (member_with_storage hn hw hcs h hA hpl more hmem hfit hroomm _ _ _ _ state
    active denied ⟨[],by simp [Addressable],by simpa using here,by simpa using paid⟩ ?_ ?_ ?_) ?_
  · intro u v js hl hv present few room
    obtain ⟨space,fit,_⟩ := projection_space few (Nat.zero_le _) cells items bytes
    refine spec_mono (b.project_places hp hT hI hw hcs hl hv present room fresh width here paid
      space items fit) ?_
    rintro r ⟨xs,cx,⟨alive,pass,ok⟩ | ⟨reason,eq,stop,_⟩⟩
    · exact .inl ⟨⟨_,cx,alive,pass⟩,ok⟩
    · exact .inr ⟨reason,eq,_,cx,stop⟩
  · rintro mid dst v πs ⟨xs,cx,alive,pass⟩ valid read rep few room
    obtain ⟨_,_,fit,_⟩ := projection_space few (Nat.zero_le _) cells items bytes
    refine spec_mono (SlotsAt.projection b.reads width alive pass hn valid read rep more room
      fit) ?_
    rintro r ⟨ys,cy,⟨next,run,ok⟩ | ⟨reason,eq,stop,_⟩⟩
    · exact .inl ⟨⟨_,cx.append cy,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,ok⟩
    · exact .inr ⟨reason,eq,_,cx.append cy,by rwa [← List.append_assoc]⟩
  · rintro mid dst j v πs ⟨xs,cx,alive,pass⟩ valid read rep rel hall few le cap len
    obtain ⟨_,_,_,space,index,start,fit⟩ := projection_space few le cells items bytes
    refine spec_mono (b.merge.project_results b.reads width alive pass hn valid read hA rep rel
      hall cap len space index start
      fit) ?_
    rintro r ⟨ys,cy,⟨next,run,ok⟩ | ⟨reason,eq,stop,_⟩⟩
    · exact .inl ⟨⟨_,cx.append cy,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,ok⟩
    · exact .inr ⟨reason,eq,_,cx.append cy,by rwa [← List.append_assoc]⟩
  · rintro r (⟨⟨xs,cx,alive,pass⟩,ok⟩ | ⟨reason,eq,xs,cx,stop⟩)
    · exact ⟨_,cx,.inl ⟨alive,pass,ok⟩⟩
    · exact ⟨_,cx,.inr ⟨reason,eq,stop,stop.denied paid cx⟩⟩

end Lemma.Ir.Execution
