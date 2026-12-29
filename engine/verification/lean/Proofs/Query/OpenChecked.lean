module
public import Proofs.Query.WorldRecordReads
public import Proofs.Query.WorldRounds
public import Proofs.Query.WalkRowStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open WorldId plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {C : Place → Prop}
    {W : eval.query.world.World} {ps : List Place} {h : heap.Heap}

/-- Only records made in this round are copied into the previous-round table. -/
def MadeCopies (nodes : List ir.program.Node) (h : heap.Heap) (ps : List Place)
    (w : Late.World) (W : eval.query.world.World) (bound : Nat) : Prop :=
  ∀ i ∈ W.made.val.map (·.val), ∀ π r a, ps[i]? = some π → W.table.records.val[i]? = some r →
    RecAt nodes h ps W.ways w π r a → recSize r a ≤ bound

private theorem RecordHost.reopen (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (inv : WorldCore nodes c w W h ps) (made : Making c w C W ps) (cut : w.cut)
    (copies : MadeCopies nodes h ps w W bound) (few : ps.length < bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {fin : alloc.vec.Vec Bool} {prev : alloc.vec.Vec Record} {later : IdSet} {xs : List Nat}
    (flags : fin.val.length = ps.length) (records : prev.val.length = ps.length)
    (ids : IdSetRep later xs) (valid : ∀ i ∈ xs, i < ps.length) (k : Usize) :
    eval.query.world.World.open_round_loop (RoundBuffer.Blanket host)
      W.table fin prev later W.made state k ⦃ r =>
      WorldEnded m live prior id (do
        let (a,t,u,s,_) ← eval.query.world.World.open_round_loop Lemma_irEvalQueryWorldRoundBuffer
          W.table fin prev later W.made () k
        ok (a,{ W with finished := t, prev := u, later := s }))
        (r.1,{ W with finished := r.2.1, prev := r.2.2.1, later := r.2.2.2.1 },r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.open_round_loop
  conv in (loop _ (fin,prev,later,(),k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (eval.query.world.World.open_round_loop.body _ _ _ fin prev later () k) =>
    unfold eval.query.world.World.open_round_loop.body
  conv in (eval.query.world.World.open_round_loop.body _ _ _ fin prev later state k) =>
    unfold eval.query.world.World.open_round_loop.body
  by_cases more : k < alloc.vec.Vec.len W.made
  case neg =>
    simp only [more,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have lt : k.val < W.made.val.length := more
  obtain ⟨i,get⟩ : ∃ i, W.made.val[k.val]? = some i := ⟨_,List.getElem?_eq_getElem lt⟩
  have mem : i.val ∈ W.made.val.map (·.val) := List.mem_map.mpr ⟨i,List.mem_of_getElem? get,rfl⟩
  obtain ⟨π,atKey,_,_,_,_⟩ := made.made i.val mem
  have index := (List.getElem?_eq_some_iff.mp atKey).1
  obtain ⟨r,read,atRec⟩ := spec_imp_exists (placeTable_record_spec inv.table index)
  obtain ⟨full,res,a,rep⟩ := inv.records i.val π r atKey ((made.flags _ _ atKey).mpr (.inr mem)) atRec
  have eq := res.accepting cut
  subst full
  obtain ⟨as',a1,s,⟨dst,write,active,pass,same⟩ | ⟨reason,write,stop⟩⟩ :=
    b.merge.copy_sized b.width rep.1 (copies _ mem π r a atKey atRec rep) layout.room here paid
  have ax := a1.layout layout.cells layout.start
  all_goals
    simp only [more,↓reduceIte,vec_index_ok get,read,bind_ok,uncurry,
      RoundBuffer.Blanket,ProjectionBuffer.Blanket,RunBuffer.Blanket,ReadBuffer.Blanket,
      RecordBuffer.Blanket,RecordBuffer.Blanket.duplicate,write,core.result.Result.Insts.CoreOpsTry.branch]
  case inr =>
    simp only [from_err,bind_ok,spec_ok]
    exact .stopped paid (a1.layout layout.cells layout.start) stop rfl
  have base : r.copy = ok dst := by
    unfold Record.copy
    change Record.try_copy Lemma_irEvalTableIndexBuffer r () = _ at same
    simp only [same,uncurry,bind_ok,plan.types.copied]
  have pf := vec_index_mut_ok (List.getElem?_eq_getElem (show i.val < prev.val.length by omega))
  have ff := vec_index_mut_ok (List.getElem?_eq_getElem (show i.val < fin.val.length by omega))
  have count := nodup_lt_length ids.2.1 valid
  have room := layout.room
  obtain ⟨ys,bill,t,⟨changed,out,insert,ready,through,direct⟩ | ⟨reason,out,insert,stop⟩⟩ :=
    b.merge.decision_insert b.width active pass ids (by omega : xs.length < bound) (by omega) i
  all_goals
    simp only [Lemma_irEvalQueryWorldRoundBuffer,Lemma_irEvalQueryWorldProjectionBuffer,
      Lemma_irEvalQueryWorldRunBuffer,Lemma_irEvalQueryWorldReadBuffer,Lemma_irEvalQueryWorldRecordBuffer,
      Lemma_irEvalQueryWorldRecordBuffer.duplicate,base,bind_ok,uncurry,
      pf,ff,RecordBuffer.Blanket.schedule,insert]
  case inr =>
    simp only [from_err,bind_ok,spec_ok]
    exact WorldEnded.prepend (.stopped pass (bill.layout layout.cells layout.start) stop rfl) ax paid
  have repOut := idSet_insert_spec ids i (by omega)
  rw [direct,spec_ok] at repOut
  have max := W.made.property
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
  simp only [Lemma_irEvalQueryWorldRecordBuffer.schedule,direct,uncurry,bind_ok,inc]
  refine WorldEnded.after_writes ax paid ?_
  refine WorldEnded.after_writes (bill.layout layout.cells layout.start) pass ?_
  refine b.reopen layout inv made cut copies few ready through ?_ ?_ repOut.2 ?_ j
  · simpa using flags
  · simpa using records
  · intro l hl
    split at hl
    · exact valid _ hl
    rcases List.mem_append.mp hl with old | new
    · exact valid _ old
    rw [List.mem_singleton] at new
    exact new.symm ▸ index
termination_by W.made.val.length - k.val
decreasing_by simp at step; omega

/-- If a request is denied while copying a record or scheduling its place,
    no remaining record in this round is visited. -/
theorem RecordHost.open_round (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (inv : WorldCore nodes c w W h ps) (made : Making c w C W ps) (cut : w.cut)
    (copies : MadeCopies nodes h ps w W bound) (few : ps.length < bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    W.open_round (RoundBuffer.Blanket host) state ⦃ r =>
      WorldEnded m live prior id (do
        let (a,t,_) ← W.open_round Lemma_irEvalQueryWorldRoundBuffer ()
        ok (a,t)) r ⦄ := by
  obtain ⟨xs,ids,good⟩ := inv.later
  have valid : ∀ i ∈ xs, i < ps.length := by
    intro i hi
    obtain ⟨_,atKey,-⟩ := good i hi
    exact (List.getElem?_eq_some_iff.mp atKey).1
  unfold eval.query.world.World.open_round
  refine spec_bind (b.reopen layout inv made cut copies few here paid inv.finishedLen inv.prevLen
    ids valid 0#usize) ?_
  rintro ⟨res,fin,prev,later,next⟩ result
  simp only [uncurry,bind_ok,Std.bind_assoc,spec_ok]
  exact result

end Lemma.Ir.Execution
