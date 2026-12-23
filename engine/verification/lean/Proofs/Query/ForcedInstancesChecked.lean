module
public import Proofs.Query.WalkRowStep
public import Proofs.Query.WalkInstanceWrites
public import Proofs.Query.WalkRowWrites
public import Proofs.Query.SizeRules
public import Proofs.Query.RuleKey
public import Proofs.Query.RuleReadWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep plan.occurrences.Direct.Insts Lemma.Size RecordJoin

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family Record

open Lists
variable {cell item header stride : Usize} {dst : heap.Heap} {t e f : Usize}

/-- Each forced instance keeps the operand that produced it. The scan
carries the existing allocation history through each push. -/
theorem SlotsAt.forced_instances
    (slots : SlotsAt (Usize × Option outcome.Place) host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (W : eval.query.world.World) (f e : Usize) (js : alloc.vec.Vec Usize)
    (length : js.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) :
    W.try_forced_insts_loop (plan.typing.Slot.Blanket _ host) state (alloc.vec.Vec.new _)
        f e js 0#usize ⦃ r => ∃ result next,
        r = (result,W.ctx.program,W.ctx.annotations,W.ctx.tables,W.ctx.request,W.kind,W.table,
          W.finished,W.waiting,W.prev,W.changed,W.later,W.made,W.asked,W.wanted,W.runs,
          W.gives,W.stack,W.paths,W.named,W.met,W.ways,W.walk_index,W.walks,W.globals,
          W.global_sets,next) ∧
        ((∃ dst, result = .Ok dst ∧ ScanActive m live prior next ∧
          dst.val = js.val.map (fun j => (j,some ({ frame := f, expr := e } : outcome.Place)))) ∨
         ∃ reason, result = .Err (.Stop reason) ∧ ScanDenied m prior next reason) ⦄ := by
  unfold eval.query.world.World.try_forced_insts_loop
  apply loop.spec_decr_nat
    (measure := fun q : M × alloc.vec.Vec (Usize × Option outcome.Place) × Usize =>
      js.val.length - q.2.2.val)
    (inv := fun q => ScanActive m live prior q.1 ∧ q.2.2.val ≤ js.val.length ∧
      q.2.1.val = (js.val.take q.2.2.val).map
        (fun j => (j,some ({ frame := f, expr := e } : outcome.Place))))
  · rintro ⟨mid,out,i⟩ ⟨active,hi,ho⟩
    dsimp only at active hi ho ⊢
    unfold eval.query.world.World.try_forced_insts_loop.body
    by_cases lt : i < alloc.vec.Vec.len js
    case neg =>
      simp only [lt,↓reduceIte,spec_ok]
      have eq : i.val = js.val.length := by
        have : ¬ i.val < js.val.length := lt
        omega
      rw [eq,List.take_length] at ho
      exact ⟨_,_,rfl,.inl ⟨out,rfl,active,ho⟩⟩
    have inside : i.val < js.val.length := lt
    have count : out.val.length = i.val := by rw [ho]; simp; omega
    obtain ⟨j,hj⟩ : ∃ j, js.val[i.val]? = some j := ⟨_,List.getElem?_eq_getElem inside⟩
    obtain ⟨xs,ax,now,grants⟩ := active
    obtain ⟨ys,ay,next,stored⟩ := SlotsAt.write_bounded slots width now grants (v := out)
      (j,some ⟨f,e⟩) (by omega) room bytes
    simp only [lt,↓reduceIte,vec_index_ok hj,bind_ok]
    rcases stored with ⟨dst,write,ordinary,alive,through⟩ | ⟨reason,write,stop⟩
    case inr =>
      simp only [write,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        from_halt,spec_ok]
      exact ⟨_,_,rfl,.inr ⟨reason,rfl,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩⟩
    obtain ⟨dst',push,eq⟩ := spec_imp_exists
      (alloc.vec.Vec.push_spec out (j,some ⟨f,e⟩) (by omega))
    rw [ordinary] at push
    cases ok_injective push
    obtain ⟨i1,inc,atNext⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
    have succ : i1.val = i.val + 1 := by simpa using atNext
    simp only [write,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
      inc,spec_ok]
    refine ⟨⟨ScanActive.extend ax ⟨ys,ay,alive,through⟩,by omega,?_⟩,by omega⟩
    rw [eq,succ,List.take_add_one,hj,ho]
    simp
  · exact ⟨ScanActive.start here paid,by simp,by simp [alloc.vec.Vec.new]⟩

end Lemma.Ir.Execution
