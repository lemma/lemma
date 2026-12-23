module
public import Proofs.Query.GatherReads
public import Proofs.Query.LookupPositions
public import Proofs.Query.LookupWrites
public import Proofs.Query.RustLists2LookupSpec

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Merge QueryLists QuerySearch QueryDecide Lemma.eval PlanRoom QueryTable
open Lemma.eval.query.table Lemma.eval.query.astep Lemma.eval.query.astep.lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place stride : Usize} {bound : Nat}
    {w : Late.World} {A : Annotations} {look : Look} {loc : outcome.Place}
    {h : heap.Heap} {gv : List Place} {R : Place → ARec}
    {Φ : Frame} {t : Expr} {ks : List Expr}

/-- A decision may ask for an operand, decide the answer, or hand the
concrete operands to search. All three continuations receive the host
after the last allocation. A refusal has no continuation. -/
def DecisionTrace (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (checked : Result (core.result.Result (Option AResult) Halt × M))
    (ordinary : Result (core.result.Result (Option AResult) Halt × Unit)) : Prop :=
  ∃ writes, Addressable m.bits writes ∧ ∃ next,
    (∃ result, checked = ok (result,next) ∧ live next (prior ++ writes) ∧
      Passed m (prior ++ writes) ∧ ordinary = ok (result,()) ∧
      ∀ reason, result ≠ .Err (.Stop reason)) ∨
    ∃ reason, checked = ok (.Err (.Stop reason),next) ∧ GrowthStop m (prior ++ writes) reason

namespace DecisionTrace

variable {checked : Result (core.result.Result (Option AResult) Halt × M)}
    {ordinary : Result (core.result.Result (Option AResult) Halt × Unit)}
    {writes : List Event}

theorem extend (space : Addressable m.bits writes)
    (rest : DecisionTrace m live (prior ++ writes) checked ordinary) :
    DecisionTrace m live prior checked ordinary := by
  obtain ⟨ys,bill,next,run⟩ := rest
  refine ⟨_,space.append bill,next,?_⟩
  rwa [← List.append_assoc]

theorem stop {reason : storage.Stop} (space : Addressable m.bits writes)
    (denied : GrowthStop m (prior ++ writes) reason)
    (call : checked = ok (.Err (.Stop reason),state)) :
    DecisionTrace m live prior checked ordinary :=
  ⟨_,space,state,.inr ⟨_,call,denied⟩⟩

theorem done (here : live state prior) (paid : Passed m prior)
    {r : core.result.Result (Option AResult) Halt} (valid : ∀ reason, r ≠ .Err (.Stop reason)) :
    DecisionTrace m live prior (ok (r,state)) (ok (r,())) :=
  ⟨[],by simp [Addressable],state,.inl ⟨r,rfl,by simpa using here,by simpa using paid,rfl,valid⟩⟩

theorem refusal (run : DecisionTrace m live prior checked ordinary) (paid : Passed m prior)
    {reason : storage.Stop} (halt : checked = ok (.Err (.Stop reason),state)) :
    reason = .Refused ∧ ∃ before bytes, m.grants (prior ++ before) bytes = false := by
  obtain ⟨writes,space,next,⟨r,returned,_,_,_,valid⟩ | ⟨why,result,denied⟩⟩ := run
  · have eq := congrArg Prod.fst (ok_injective (returned.symm.trans halt))
    exact (valid reason eq).elim
  · have eq := congrArg Prod.fst (ok_injective (result.symm.trans halt))
    simp only [core.result.Result.Err.injEq,Halt.Stop.injEq] at eq
    obtain ⟨refused,before,bytes,_,_,failed⟩ := denied.denied paid space
    exact ⟨eq.symm.trans refused,before,bytes,failed⟩

end DecisionTrace

open AbsStep QueryDepthW QueryDepthW.TS QueryDepthW.Family RecordJoin WorldEnsure

/-- Only the operands of this lookup, the reads of this step and the
rows of its own table enter the request for space. -/
structure LookupRoom (m : Machine) (place stride : Usize) (w : Late.World)
    (gv : List Place) (R : Place → ARec) (Φ : Frame) (t : Expr) (ks : List Expr)
    (bound : Nat) : Prop where
  keys : ks.length + 1 ≤ bound
  count : ∀ ρ ∈ gv, (R ρ).rep.size ≤ bound
  rows : (⟨Φ,t⟩ : Place) ∈ gv → ¬ Late.MayBePresent w ⟨Φ,t⟩ →
    ∀ rows, Late.MayOut w ⟨Φ,t⟩ (.val (.keyed rows)) → rows.length ≤ bound
  index : bound + 3 ≤ Usize.max
  cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)
  items : max 65536 bound * 16 < 2 ^ (m.bits - 1)
  places : bound * place.val < 2 ^ (m.bits - 1)
  inputs : bound * stride.val < 2 ^ (m.bits - 1)

theorem lookup_places_le (Φ : Frame) (ks : List Expr) :
    ((lookupKeys ks).1.map fun e => (⟨Φ,e⟩ : Place)).length ≤ ks.length := by
  have sub : ((lookupKeys ks).1.map fun e => (⟨Φ,e⟩ : Place)) ⊆
      ks.map fun e => (⟨Φ,e⟩ : Place) := by
    intro x h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem ((lookupKeys_mem Φ ks e).mp he)
  simpa only [List.length_map] using ((lookupKeys_spec Φ ks).1.subperm sub).length_le

theorem LookupRoom.tables (layout : LookupRoom m place stride w gv R Φ t ks bound)
    (fam : FamWorld w A) (env : RepsAt w A look h gv R)
    (atPlace : PlaceAt w A look.ctx.program.exprs.nodes.val h loc ⟨Φ,.lookup t ks⟩)
    (seen : (⟨Φ,t⟩ : Place) ∈ gv) {val : Rep}
    (rep : RepRep look.ctx.program.exprs.nodes.val h val (R ⟨Φ,t⟩).rep)
    {tables : Slice Usize} (read : val.lists = ok tables) :
    ∃ tabs, List.Forall₂ (fun (x : Usize) rl =>
      ValueRep look.ctx.program.exprs.nodes.val h x.val (.keyed rl)) tables.val tabs ∧
      tabRows tabs ≤ bound := by
  have htab := lists_of_spec rep
  rw [read,spec_ok] at htab
  change List.Forall₂ _ _ (repLists _) at htab
  have hAt := env.recs _ seen
  by_cases top : Late.MayBePresent w ⟨Φ,t⟩
  · rw [repLists_top hAt top] at htab
    exact ⟨[],by rw [List.forall₂_nil_right_iff.mp htab]; exact .nil,by simp [tabRows]⟩
  have good := env.goods _ seen
  rcases pinned_lists hAt top (fun _ _ => QueryDepthW.Family.pinned fam good top)
      (repLists_nodup env.env.wf.2.2.1 rep) with h0 | ⟨v,ts,h1,_,fixed,_⟩
  · rw [h0] at htab
    exact ⟨[],by rw [List.forall₂_nil_right_iff.mp htab]; exact .nil,by simp [tabRows]⟩
  obtain ⟨rows,rfl,_⟩ := lookupTab_of fam atPlace.good good top ((fixed _).mpr rfl)
  rw [h1] at htab
  obtain ⟨x,u,hx,hnil,htv⟩ := List.forall₂_cons_right_iff.mp htab
  rw [List.forall₂_nil_right_iff.mp hnil] at htv
  exact ⟨[rows],by rw [htv]; exact .cons hx .nil,
    by simpa [tabRows] using layout.rows seen top rows ((fixed _).mpr rfl)⟩

end Lemma.Ir.Execution
