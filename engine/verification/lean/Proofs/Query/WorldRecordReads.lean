module
public import Proofs.Query.WorldSlots
public import Proofs.Query.WorldRecall

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

/-- The size already charged for a record includes all five copy operands. -/
theorem MergeHost.copy_sized (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) {r : Record} {a : ARec} {ws : query.ways.Ways}
    (rep : RecordRep nodes h ps ws r a)
    (size : recSize r a ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (Record.try_copy (table.IndexBuffer.Blanket host) r)
      (Record.try_copy QueryTable.directIds r) := by
  obtain ⟨es,he,hes⟩ := rep.2.1
  obtain ⟨fs,hf,hfs⟩ := rep.2.2.1
  have els := hes.length_eq
  have fam := hfs.length_eq
  rw [← he.1,List.length_map] at els
  rw [← hf.1,List.length_map] at fam
  unfold recSize ARec.size at size
  exact b.record_copy_run width rep (by omega) (by omega) (by omega) (by omega) (by omega) room


theorem rule_fields (inv : WorldCore nodes c w W h ps) (hp : PlaceRep nodes h p ρ)
    {out : eval.query.world.World} {i : Usize} (same : W.rule_id p = ok (.Ok i,out)) :
    out.later = W.later ∧ ∃ ps1 n, ps <+: ps1 ∧ WorldCore nodes c w out h ps1 ∧
      out.finished.val = W.finished.val ++ List.replicate n false ∧
      W.table.records.val <+: out.table.records.val ∧ ps1[i.val]? = some ρ ∧ W.prev.val <+: out.prev.val := by
  obtain ⟨⟨r,t⟩,call,ps1,n,pre,_,current,fields,finished,_,prev,_,records,atSlot⟩ := spec_imp_exists (WorldId.world_id_core inv hp)
  have eq := congrArg eval.query.world.World.later fields
  rw [rule_eq,call,bind_ok] at same
  cases r <;> simp only [uncurry,ok.injEq,Prod.mk.injEq] at same
  · obtain ⟨eqId,rfl⟩ := same
    cases eqId
    exact ⟨eq,ps1,n,pre,current,finished,records,atSlot,by rw [prev]; exact List.prefix_append _ _⟩
  · cases same.1

/-- The selected record must already have been finished at entry. A new
    place suspends without issuing a copy request. -/
theorem RecordHost.checked_recall (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.Open nodes c w R E W h ps) (hp : PlaceRep nodes h p ρ)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound)
    (budget : ∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some true →
      ∀ src, W.table.records.val[i]? = some src → recSize src (R ρ) ≤ bound) :
    eval.query.world.World.try_recall (RecordBuffer.Blanket host) W p state ⦃ r =>
      WorldEnded m live prior Halt.Stop (Lemma.Link.WorldStorage.directRecall W p) r ⦄ := by
  unfold eval.query.world.World.try_recall
  refine spec_bind (b.checked_rule_id here paid A.core hp few layout) ?_
  rintro ⟨result,out,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid space stop rfl
  rw [recall_eq,same,bind_ok]
  cases result
  case Err =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .granted space active pass rfl
  case Ok i =>
    obtain ⟨_,ps1,n,pre,known,finished,records,hi,-⟩ := rule_fields A.core hp same
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    have hfl : i.val < out.finished.val.length := by rw [known.finishedLen]; exact hil
    obtain ⟨val,hv⟩ : ∃ v, out.finished.val[i.val]? = some v := ⟨_,List.getElem?_eq_getElem hfl⟩
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,vec_index_ok hv]
    cases val
    case false =>
      simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
      exact .granted space active pass rfl
    obtain ⟨src,read,atSlot⟩ := spec_imp_exists (placeTable_record_spec known.table hil)
    rw [finished] at hv
    obtain ⟨old,done⟩ := WorldId.getElem?_rep_false hv
    rw [A.core.finishedLen] at old
    have pos := QueryWays.pre_get_lt pre old hi
    have saved := QueryWays.pre_get_lt records (A.core.table.2.2.1.symm ▸ old) atSlot
    obtain ⟨shown,source,rep⟩ := A.recs i.val ρ src pos done saved
    have res : Resolves w out src shown := source.keep fun j t flag stored =>
      ⟨by rw [finished]; exact WorldEnsure.getElem?_padded flag, QueryWays.pre_get records stored⟩
    have size : recSize shown (R ρ) ≤ bound := by
      simpa only [recSize,res.fields.2.1,res.fields.2.2.1] using budget i.val pos done src saved
    obtain ⟨ys,charge,after,⟨copy,call,ready,passed,direct⟩ | ⟨reason,call,stop⟩⟩ :=
      b.merge.copy_sized b.width rep.1 size layout.room active pass
    · have ordinary : shown.copy = ok copy := by
        simp only [Record.copy,direct,uncurry,bind_ok,plan.types.copied]
      simp only [↓reduceIte,res.checked host next read,read,res.material,call,bind_ok,uncurry,
        query.astep.lists.allocated,spec_ok,ordinary]
      exact WorldEnded.prepend (.granted (charge.layout layout.cells layout.start) ready passed rfl)
        space paid
    · simp only [↓reduceIte,res.checked host next read,read,res.material,call,bind_ok,uncurry,
        query.astep.lists.allocated,spec_ok]
      exact WorldEnded.prepend (.stopped pass (charge.layout layout.cells layout.start) stop rfl)
        space paid


/-- A late read inserts the selected id before copying the preceding
    record. A newly interned id starts with the empty preceding record. -/
theorem RecordHost.checked_late (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E index π pi W h ps) (hc : w.cut)
    (hp : PlaceRep nodes h p ρ) (few : ps.length < bound)
    (layout : RecordLayout m place flag record row bound)
    (budget : ∀ src ∈ WorldId.emptyRec :: W.prev.val, recSize src (E ρ) ≤ bound) :
    eval.query.world.World.try_late (RecordBuffer.Blanket host) W p state ⦃ r =>
      WorldEnded m live prior Halt.Stop (Lemma.Link.WorldStorage.directLate W p) r ⦄ := by
  unfold eval.query.world.World.try_late
  refine spec_bind (b.checked_rule_id here paid A.known.core hp few layout) ?_
  rintro ⟨result,out,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid space stop rfl
  have post := rule_id_spec A hp
  rw [same,spec_ok] at post
  rw [late_eq,same,bind_ok]
  cases result
  case Err =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .granted space active pass rfl
  case Ok i =>
    obtain ⟨ps1,n,move,known,hi⟩ := post
    dsimp only at move known hi
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    have prev : i.val < out.prev.val.length := by rw [known.core.prevLen]; exact hil
    have read := List.getElem?_eq_getElem prev
    have rep := known.prev hc i.val ρ _ hi read
    have old : out.prev.val[i.val] ∈ WorldId.emptyRec :: W.prev.val := by
      have mem : out.prev.val[i.val] ∈ W.prev.val ++ List.replicate n WorldId.emptyRec := by
        rw [← move.step.prev]; exact List.getElem_mem prev
      rcases List.mem_append.mp mem with left | right
      · exact List.mem_cons_of_mem _ left
      · exact List.mem_cons.mpr (.inl (List.mem_replicate.mp right).2)
    obtain ⟨ids,seen,holds⟩ := A.known.core.later
    have count : ids.length ≤ ps.length := nodup_lt_length seen.2.1 fun x hx => by
      obtain ⟨_,atPlace,_⟩ := holds x hx
      exact (List.getElem?_eq_some_iff.mp atPlace).1
    have room := layout.room
    obtain ⟨ys,charge,s1,⟨added,dst,insert,ready,passed,direct⟩ | ⟨reason,discard,insert,stop⟩⟩ :=
      b.merge.decision_insert b.width active pass seen (count.trans_lt few) (by omega) i
    case inr =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,(rule_fields A.known.core hp same).1,
        RecordBuffer.Blanket.schedule,insert,query.astep.lists.allocated,from_halt,spec_ok]
      exact WorldEnded.prepend (.stopped pass (charge.layout layout.cells layout.start) stop rfl)
        space paid
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,(rule_fields A.known.core hp same).1,
      RecordBuffer.Blanket.schedule,insert,direct,query.astep.lists.allocated,vec_index_ok read]
    obtain ⟨zs,copyCost,final,⟨copy,call,done,granted,ordinary⟩ | ⟨reason,call,stop⟩⟩ :=
      b.merge.copy_sized b.width rep.1 (budget _ old) layout.room ready passed
    · have eq : out.prev.val[i.val].copy = ok copy := by
        simp only [Record.copy,ordinary,uncurry,bind_ok,plan.types.copied]
      simp only [RecordBuffer.Blanket.duplicate,call,bind_ok,uncurry,spec_ok,eq]
      refine WorldEnded.prepend ?_ space paid
      exact WorldEnded.prepend (.granted (copyCost.layout layout.cells layout.start) done granted rfl)
        (charge.layout layout.cells layout.start) pass
    · simp only [RecordBuffer.Blanket.duplicate,call,bind_ok,uncurry,spec_ok]
      refine WorldEnded.prepend ?_ space paid
      exact WorldEnded.prepend (.stopped passed (copyCost.layout layout.cells layout.start) stop rfl)
        (charge.layout layout.cells layout.start) pass

end Lemma.Ir.Execution
