module
public import Proofs.Query.ConditionSelect
public import Proofs.Query.RequiredLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}
  {base same : Place → Bool} {b : Bool} {k : Key} {seeds flags : Slice Bool}

variable {answers : Answers} {target wordSize bit idx : Usize} {ids : Slice Usize}
  {guards : List Place} {chosen : Indices}

abbrev ResultKeys (M : Type) := core.result.Result query.machine.RequiredKeys storage.Stop × heap.Heap × M

def Delivered (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (h : heap.Heap) (goal : query.machine.RequiredKeys → Prop) (r : ResultKeys M) :=
  r.2.1 = h ∧ ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      ∃ output, r.1 = .Ok output ∧ goal output) ∨
      (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

theorem Delivered.prepend {goal : query.machine.RequiredKeys → Prop}
    {writes : List Event} {call : Result (ResultKeys M)}
    (fit : Addressable m.bits writes)
    (tail : call ⦃ r => Delivered m live (prior ++ writes) h goal r ⦄) :
    call ⦃ r => Delivered m live prior h goal r ⦄ := by
  refine spec_mono tail ?_
  rintro r ⟨eq,more,space,answer⟩
  rw [List.append_assoc] at answer
  exact ⟨eq,_,fit.append space,answer⟩

noncomputable def keep (h : heap.Heap) (goal : Key → Prop) (i : Usize) : Bool := by
  classical
  exact decide (∃ k, PathRep h i.val k ∧ goal k)

theorem keep_iff {goal : Key → Prop} (path : PathRep h idx.val k) :
    keep h goal idx = true ↔ goal k := by
  simp only [keep,decide_eq_true_eq]
  constructor
  · rintro ⟨x,p,hit⟩
    rwa [← QueryGraph.pathRep_fun p path]
  · exact fun hit => ⟨k,path,hit⟩

theorem filtered_keys {goal : Key → Prop} {keys out : Indices} (once : (keys.val.map (·.val)).Nodup)
    (paths : ∀ i ∈ keys.val, ∃ k, PathRep h i.val k)
    (cover : ∀ k, goal k → ∃ i ∈ keys.val, PathRep h i.val k)
    (eq : out.val = keys.val.filter (keep h goal)) :
    KeyFound goal h (.Keys out) := by
  refine ⟨eq ▸ once.of_map.filter _,RequiredLoop.forall₂_exists ?_,fun xs reads k => ?_⟩
  · intro i mem
    rw [eq] at mem
    exact paths i (List.mem_filter.mp mem).1
  rw [RequiredLoop.forall₂_mem reads k,eq]
  constructor
  · intro hit
    obtain ⟨i,mem,key⟩ := cover k hit
    exact ⟨i,List.mem_filter.mpr ⟨mem,(keep_iff key).mpr hit⟩,key⟩
  · rintro ⟨i,mem,key⟩
    exact (keep_iff key).mp (List.mem_filter.mp mem).2

variable [DecidableEq Place] {keys : Indices}

set_option maxHeartbeats 650000 in
theorem finite_loop_active {i : Usize} {chosen : Indices} {state : M} {prior : List Event}
    (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : ActiveReady region host m live word slot wordSize bit bound es)
    (small : keys.val.length ≤ bound)
    (paths : ∀ j ∈ keys.val, ∃ k, PathRep h j.val k)
    (seen : chosen.val = (keys.val.take i.val).filter
      (keep h (RefinedRequired c c.ann π {g | g ∈ guards})))
    (active : live state prior) (paid : Passed m prior) :
    Answers.finite_loop (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      answers ctx.program ctx.annotations ctx.tables ctx.request h memo target ids state keys chosen i
      ⦃ r => Delivered m live prior h (fun output => ∃ out, output = .Keys out ∧
        out.val = keys.val.filter (keep h (RefinedRequired c c.ann π {g | g ∈ guards}))) r ⦄ := by
  unfold Answers.finite_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i.val < keys.val.length
  case neg =>
    have done : ¬ i < keys.len := by simpa using lt
    rw [List.take_of_length_le (Nat.le_of_not_gt lt)] at seen
    simp only [Answers.finite_loop.body,done,↓reduceIte,bind_ok,spec_ok]
    refine ⟨rfl,[],by simp [Addressable],.inl ?_⟩
    rw [List.append_nil]
    exact ⟨active,paid,_,rfl,_,rfl,seen⟩
  have more : i < keys.len := by simpa using lt
  have cap := keys.property
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  have few : chosen.val.length < bound := by
    rw [seen]
    exact lt_of_le_of_lt (List.length_filter_le ..) (by rw [List.length_take]; omega)
  obtain ⟨k,path⟩ := paths _ (List.getElem_mem lt)
  obtain ⟨⟨r,h1,next,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists
    (select_key_active (idx := keys.val[i.val]) within input rep path atTarget mapped ready few active paid)
  dsimp only at eq res
  subst h1
  simp only [Answers.finite_loop.body,more,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem lt),
    bind_ok]
  erw [call]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases res with ⟨here,pass,rfl,post⟩ | ⟨rfl,stop⟩
  · simp only [bind_ok,add]
    refine Delivered.prepend space ?_
    refine finite_loop_active within input rep atTarget mapped ready small paths ?_ here pass
    rw [succ,List.take_succ_eq_append_getElem lt,List.filter_append,← seen]
    rcases post with ⟨hit,append⟩ | ⟨miss,rfl⟩
    · simp [append,keep_iff path,hit]; rfl
    · simp [keep_iff path,miss]
  · simp only [bind_ok,WorldId.from_err,spec_ok]
    exact ⟨rfl,_,space,.inr ⟨rfl,stop⟩⟩
termination_by keys.val.length - i.val
decreasing_by omega

theorem finite_loop {i : Usize} {chosen : Indices} {state : M} {prior : List Event}
    (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (rep : Columns region h es answers)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (ready : Ready host m live word slot wordSize bit bound es)
    (small : keys.val.length ≤ bound)
    (paths : ∀ j ∈ keys.val, ∃ k, PathRep h j.val k)
    (seen : chosen.val = (keys.val.take i.val).filter
      (keep h (RefinedRequired c c.ann π {g | g ∈ guards})))
    (active : live state prior) (paid : Passed m prior) :
    Answers.finite_loop (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (table.IndexBuffer.Blanket host)
      answers ctx.program ctx.annotations ctx.tables ctx.request h memo target ids state keys chosen i
      ⦃ r => Delivered m live prior h (fun output => ∃ out, output = .Keys out ∧
        out.val = keys.val.filter (keep h (RefinedRequired c c.ann π {g | g ∈ guards}))) r ⦄ := by
  exact finite_loop_active within input rep atTarget mapped
    (ready.active region) small paths seen active paid

end Lemma.Ir.Execution.Conditions
