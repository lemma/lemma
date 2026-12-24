module
public import Proofs.Machine.TotalHistory
public import Proofs.Machine.RunAll

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution
open Lemma.eval Lemma.Link.PlanRoom Lemma.Ir

namespace Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

/-- Each new operation starts from the actual host at the end of the last
successful operation. Only the scheduling stack is fresh on each visit. -/
def TotalStorage.model (b : TotalStorage host m live word entry place)
    (width : m.bits = Usize.numBits) (initial : M) (prior : List Event) (E : List Entry) (W : Nat) :
    QueueModel (machine.TotalHost.Blanket host) E W where
  live := TotalLive host m live initial prior E W
  blocked := TotalStop host m initial prior E W
  limit := TotalStop.limit
  rules := by
    rintro state ⟨before,trace,here,paid⟩ n small bound
    refine ⟨b.writer width before n small,rfl,rfl,⟨[],.empty,by simpa using here,by simpa using paid⟩,?_,?_⟩
    · rintro next ⟨xs,cost,alive,pass⟩
      exact ⟨_,.write trace (.rules bound cost),alive,pass⟩
    · rintro reason ⟨xs,cost,stop⟩
      exact .write trace paid (.rules bound cost) stop
  bodies := by
    rintro state ⟨before,trace,here,paid⟩ cells places small cellBound placeBound
    refine ⟨b.bodies b.strict width before cells places small,
      ⟨rfl,rfl,⟨[],.empty,by simpa using here,by simpa using paid⟩,?_,?_⟩,rfl⟩
    · rintro next ⟨xs,cost,alive,pass⟩
      exact ⟨_,.write trace (.bodies cellBound placeBound cost),alive,pass⟩
    · rintro reason ⟨xs,cost,stop⟩
      exact .write trace paid (.bodies cellBound placeBound cost) stop
  values := by
    rintro state ⟨before,trace,here,paid⟩
    refine ⟨b.reader b.strict width before W,
      ⟨rfl,rfl,⟨[],.empty,by simpa using here,by simpa using paid⟩,?_,?_⟩,rfl,rfl⟩
    · rintro next ⟨xs,cost,alive,pass⟩
      exact ⟨_,.write trace (.scan cost),alive,pass⟩
    · rintro reason ⟨xs,cost,stop⟩
      exact .write trace paid (.scan cost) stop
  visit := by
    rintro state ⟨before,trace,here,paid⟩ named ctx c es π heap memo root hd he all db num has
      rates valid work trail key budget env sub rep member kept inv
    obtain ⟨active,running,supply,start,back⟩ := b.visit here paid
    refine spec_mono (checked_total_visit_live paid supply start width named hd he all db
      num has valid work trail key budget env sub rep member kept inv) ?_
    rintro ⟨result,h,table,keptTrail⟩ post
    cases result with
    | Err reason => exact .visit trace paid post.1
    | Ok next =>
      obtain ⟨run,stack,xs,hist,pass,top⟩ := post
      exact ⟨⟨_,.visit trace (supply.active.mp hist).1,back hist,pass⟩,run⟩
  start := by
    rintro state empty ⟨before,trace,here,paid⟩ ordinary
    have charge : TotalWrites E.length W (typeStart word.val) := .processed (.start b.wordSize)
    obtain ⟨next,⟨create,pass⟩ | ⟨reason,create,denial⟩⟩ :=
      checked_new_index b.slots here paid width ordinary
    · simp [table.IndexBuffer.Blanket.index,create]
      exact ⟨_,.write trace charge,pass⟩
    · simp [table.IndexBuffer.Blanket.index,create]
      exact .write trace paid charge denial
  mark := by
    rintro state table out key added ⟨before,trace,here,paid⟩ few ordinary
    obtain ⟨xs,cost,next,attempt⟩ := b.mark width here paid (Nat.lt_succ_of_le few) ordinary
    rcases attempt with ⟨put,alive,pass⟩ | ⟨reason,put,failure⟩
    · simp [eval.table.IndexBuffer.Blanket.remember,put]
      exact ⟨_,.write trace (.processed cost),alive,pass⟩
    · simp [eval.table.IndexBuffer.Blanket.remember,put]
      exact .write trace paid (.processed cost) (index_denial failure)
  enqueue := by
    rintro state ⟨before,trace,here,paid⟩ n small
    refine ⟨b.queue width before n,rfl,⟨[],.empty,by simpa using here,by simpa using paid⟩,?_,?_⟩
    · rintro next ⟨xs,cost,alive,pass⟩
      exact ⟨_,.write trace (.pending small cost),alive,pass⟩
    · rintro reason ⟨xs,cost,stop⟩
      exact .write trace paid (.pending small cost) stop

end Lemma.Machine
