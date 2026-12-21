module
public import Proofs.Reasons.TypingNoTypeLoop
public import Proofs.Reasons.ScopeSequence

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons DiagnosticAction

variable {M : Type} {w : Writer M} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {members : eval.table.KeyTable} {d root : Usize} {out : ReportsVec}

def Discovers (w : Writer M) (members : eval.table.KeyTable)
    (rp : ir.program.Program) (d root : Usize) : Prop :=
  w.invalid ∧ ∃ found, no_type_paths directReports () members rp d root = ok (.Ok found,()) ∧
    DiscoveryWriter.Delivered members rp d root found

theorem discovers_of {P : Program} {A : Annotations} {dl : Nat} {e : Expr} {a : Ann}
    (inputs : PlanInputs rp ra P A) (ready : w.Covers rp ra P A)
    (index : KeyTableRep members (onTwo (memberAt rp)))
    (hd : NatRep d dl) (inside : dl < P.definitions.length)
    (expression : ExprRep rp.exprs.nodes.val root.val e) (fits : Ann.Fits a e)
    (size : a.size < nodeLimit) (typed : Accepted P A → Typed.Has P ⟨dl,[]⟩ e)
    (missing : plan.typing.least_with (some members) rp
      {definition := d,binders := alloc.vec.Vec.new _} root = ok none) :
    w.Discovers members rp d root := by
  obtain ⟨o,call,none,_⟩ := least_type_none (Γ := ⟨dl,[]⟩) inputs
    (index := some members) (by intro t h; cases h; exact index) {definition := d,binders := alloc.vec.Vec.new _} root (fun T h => nomatch h)
    ⟨hd,by simp [alloc.vec.Vec.new]⟩ expression ⟨a,fits,size⟩
    (by have bound := nodeLimit_large; simp; omega)
  rw [missing,ok.injEq] at call
  subst o
  have absent := none.mp (by simp [core.option.Option.is_none])
  obtain ⟨found,run,_,delivery⟩ := noTypeDelivery rp ra P A d root dl e a inputs members index
    hd inside expression fits size absent
  exact ⟨(ready (fun h => absent (typed h))).1,found,run,delivery⟩

/-- A completed traversal transfers its result to the next report stage.
A refusal terminates the whole call at the same allocation. -/
theorem Tracks.walk (kind : DiscoveryKind) {F : Type}
    {ordinary : Result (core.result.Result F eval.storage.Stop × Unit)}
    {checked : M → Result (core.result.Result F eval.storage.Stop × M)}
    {found : F} (call : ordinary = ok (.Ok found,())) (invalid : w.invalid)
    (walk : ∀ base, ∃ steps, (∀ s : DiscoveryStorage, s.word ≤ 8 → s.entry ≤ 128 → s.failure ≤ 128 →
      Addressable 64 (DiscoveryWrite.events s 0 0 steps)) ∧
      let writer := w.discoveryWriter kind base
      writer.ObservedFor kind.Entry kind.Failure steps →
      ∀ state, writer.live state writer.prior → Passed writer.machine writer.prior →
      ∃ mid, (checked state = ok (.Ok found,mid) ∧ writer.live mid (writer.history steps) ∧
        Passed writer.machine (writer.history steps)) ∨
        ∃ reason, checked state = ok (.Err reason,mid) ∧ WriteStop writer.machine (writer.history steps) reason)
    {left : core.result.Result F eval.storage.Stop × Unit → Emission Unit}
    {right : core.result.Result F eval.storage.Stop × M → Emission M}
    (stops : ∀ reason s, right (.Err reason,s) = ok (.Err reason,s))
    (tail : w.Tracks out (left (.Ok found,())) (fun s => right (.Ok found,s))) :
    w.Tracks out (Std.bind ordinary left) (fun state => Std.bind (checked state) right) := by
  intro result direct
  rw [call,bind_ok] at direct
  obtain ⟨v,eq,rest⟩ := tail result direct
  refine ⟨v,eq,?_⟩
  intro base
  let writer := w.discoveryWriter kind base
  obtain ⟨steps,layout,walkAt⟩ := walk base
  let action := DiagnosticAction.discovery kind writer.storage steps
  obtain ⟨later,span,valid,schedule,emit⟩ := rest (writer.history steps)
  refine ⟨action :: later,span,?_,?_,?_⟩
  · intro g ps atQueue
    exact valid g ps ((List.mem_cons.mp atQueue).resolve_left (by simp [action]))
  · refine ⟨⟨rfl,invalid,layout _⟩,?_⟩
    simpa only [history,action,events,List.append_nil,writer,discoveryWriter,DiscoveryWriter.history] using schedule
  intro state obs here passed
  have split : w.history base out.val.length (action :: later) =
      w.history (writer.history steps) out.val.length later := by
    simp [history,action,events,writer,discoveryWriter,DiscoveryWriter.history]
  rw [split]
  have next := obs.2
  simp only [history,events,List.append_nil] at next
  obtain ⟨mid,⟨run,alive,success⟩ | ⟨reason,run,failed⟩⟩ :=
    walkAt obs.1 state here passed
  · simp only [run,bind_ok]
    exact emit mid next alive success
  · refine ⟨mid,.inr ⟨reason,?_,failed.append _⟩⟩
    simp only [run,bind_ok,stops]

theorem Tracks.discovery (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (ready : w.Discovers members rp d root)
    {left : core.result.Result FailedPaths eval.storage.Stop × Unit → Emission Unit}
    {right : core.result.Result FailedPaths eval.storage.Stop × M → Emission M}
    (stops : ∀ reason s, right (.Err reason,s) = ok (.Err reason,s))
    (tail : ∀ found, w.Tracks out (left (.Ok found,())) (fun s => right (.Ok found,s))) :
    w.Tracks out (Std.bind (no_type_paths directReports () members rp d root) left)
      (fun state => Std.bind (no_type_paths (plan.reports.ReportBuffer.Blanket w.host)
        state members rp d root) right) := by
  obtain ⟨invalid,found,call,walk⟩ := ready
  apply Tracks.walk .typing call invalid _ stops (tail found)
  intro base
  exact walk (w.discoveryWriter .typing base) physical width

end Lemma.Link.SC.Writer
