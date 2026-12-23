module
public import Proofs.Query.SupplyRulesChecked
public import Proofs.Query.SizeGivenAt
public import Proofs.Query.UnsettledChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lists QueryTable eval.query.table Lemma.Size
open Lemma.Ir.Record Lemma.Ir.QueryDepthW Lemma.Ir.AbsStep Lemma.Ir.QuerySimGiven

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {C : Caps} {ctx : context.Ctx} {w : Late.World} {w₀ : World} {S : Start}
    {P I N W L K : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : outcome.Place} {wd : query.world.World} {heap : heap.Heap}
    {ps : List Place}

set_option maxHeartbeats 1600000 in
theorem RecordHost.given_tail (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live) (here : live state prior) (paid : Passed m prior)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (space : 2 * (held wd heap + 3 + L) ≤ bound) (budget : ReadBudget wd ps R bound)
    (hS : Stage c w) (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    {Φ : Frame} {l : Usize} {fb : Option Expr}
    (A : WorldEnsure.At nodes c w R E id.val ⟨Φ, .given l.val fb⟩ pi wd heap ps)
    (hmd : Late.MadeP w c.ann S ⟨Φ, .given l.val fb⟩)
    (hb : Φ.instance.argument l.val = none) (hl : NatRep l l.val) {D : Definition} {m0 : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m0)
    {j : Option Usize} (hj : match j with
      | none => fb = none
      | some j => ∃ e, fb = some e ∧ ExprRep nodes j.val e)
    (hctx : wd.ctx = ctx) {d inst : Usize}
    (hd : d.val = Φ.instance.definition) (hi : InstanceRep nodes heap inst.val Φ.instance)
    {step rep : Rep} {D0 : ARep} {sr : List Place} (hD0 : RepRep nodes heap step D0)
    (hst : StepHyp w ⟨Φ, .given l.val fb⟩ D0 sr) {el : query.world.Elems}
    {T0 : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes heap ps el T0 F)
    (hw : Held C ctx wd heap) :
    givenTail (paths.PathBuffer.Blanket host) (steps.ApplicationBuffer.Blanket host)
        (eval.cells.RowBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (query.world.RecordBuffer.Blanket host) ctx wd heap pi d l inst j step rep el state ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (do let (out,t,g,a,d,_) ← givenTail Lemma_irEvalPathsPathBuffer Lemma_irEvalStepsApplicationBuffer
              Lemma_irEvalCellsRowBuffer directIds Lemma_irEvalQueryWorldRecordBuffer
              ctx wd heap pi d l inst j step rep el ()
            ok (out,t,g,a,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1),r.2.2.2.2.2) ⦄ := by
  subst ctx
  have room := layout.room
  have cells := layout.cells
  have few : heap.cells.val.length + 3 + L ≤ bound := by unfold held at space; omega
  have env := A.penv hS
  obtain ⟨_,pathsInv⟩ := A.facts hS
  obtain ⟨member,lookup,atMem⟩ := spec_imp_exists (Lemma.Link.given_member env.agree.prog env.agree.tables d l)
  rw [hd,hD] at atMem
  dsimp only at atMem
  rw [hm] at atMem
  obtain ⟨mr,rfl,hmr⟩ := atMem
  obtain ⟨⟨out,W1,h1,⟨⟩⟩,call,⟨yes,eq,-⟩,grow,p1,replaceW,inv⟩ :=
    spec_imp_exists (supplies_at hS A (by omega) A.rep.1 hl)
  dsimp only at eq grow replaceW
  subst out W1
  unfold givenTail
  simp only [lookup,bind_ok]
  refine spec_bind (strict.supplies b.width here paid (bound := bound - 2)
    (by omega) (by omega) (by omega) items env pathsInv A.rep.1 call) ?_
  rintro ⟨out,t,g,s⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id_eq,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  cases ok_injective same
  simp only [call,uncurry,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine WorldEnded.after_writes ax paid ?_
  obtain ⟨M1,A1⟩ := A.paths hS inv grow
  obtain ⟨path,base,hp⟩ := spec_imp_exists (gv_instance_path (heapExtends_instance grow.1 hi))
  have size := grow.2.2.1
  obtain ⟨⟨key,h2⟩,push,g2,hkey⟩ := spec_imp_exists
    (Apply.path_push_grew (Machine.gvInternAt_of A1.exprs) (s := .Label l)
      (g := .label l.val) grow.2.1 (by omega) hp hl)
  dsimp only at g2 hkey
  obtain ⟨ys,bill,t1,run⟩ := strict.collect.single (length := 0)
    (d := .PathPush path (.Label l)) b.width active pass trivial (by omega)
    (show h1.cells.val.length ≤ bound by omega) push
  have ay := bill.layout (bits := m.bits) cells items
  simp only [base,steps.ApplicationBuffer.Blanket.extend,Lemma_irEvalStepsApplicationBuffer.extend,
    eval.heap.Heap.try_path_push,Std.bind_assoc,uncurry,bind_ok,push]
  rcases run with ⟨write,live1,pass1⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [write,bind_ok,from_halt,spec_ok]
    exact .stopped pass ay stop rfl
  obtain ⟨M2,A2⟩ := A1.grew g2
  obtain ⟨o,read,property⟩ := spec_imp_exists (given_request_lookup g2.2.1 (A2.penv hS).req hkey)
  simp only [write,bind_ok,read]
  refine WorldEnded.after_writes ay pass ?_
  have more := g2.2.2.1
  have ext := heapExtends_trans grow.1 g2.1
  have step2 := WorldMono.repRep_mono ext hD0
  have el2 := hel.mono ext (List.prefix_refl _)
  rcases property with ⟨rfl,none⟩ | ⟨v,rv,rfl,rvrep,req⟩
  · simp only [query.world.given_rows,bind_ok,Bool.false_eq_true,↓reduceIte,
      core.option.Option.is_none,Option.isNone]
    simp only [uncurry,bind_ok]
    have held2 := (path_growth (w1 := { wd with paths := p1 }) hw grow ⟨p1,rfl⟩).caps.mono
      (h' := h2) g2.1.1
    have sb : 2 * (held { wd with paths := p1 } h2 + 1) ≤ bound := by
      simp only [held] at space ⊢
      omega
    refine spec_bind (b.fallback_elements live1 pass1 layout held2 sb budget hS A2 hb none hj el2) ?_
    rintro ⟨res,w3,e3,t3⟩ ⟨zs,az,result⟩
    dsimp only at result ⊢
    rcases result with ⟨ready,through,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,from_halt,bind_ok,spec_ok]
      exact .stopped pass1 az stop rfl
    obtain ⟨⟨r,k,u,⟨⟩⟩,op,eq⟩ := (bind_eq_ok ..).mp same
    cases ok_injective eq
    cases res <;> simp only [op,uncurry,bind_ok,from_halt,spec_ok] <;> exact .granted az ready through rfl
  · have hsupply := Or.inr (a := (some v = none ∧ c.req (Φ.keyOf l.val) = none))
      (show ∃ (u : Usize) (x : ReqVal), some v = some u ∧ ReqValRep wd.ctx.request.values.val h2 u.val x ∧
        c.req (Φ.keyOf l.val) = some x from ⟨v,rv,rfl,rvrep,req⟩)
    have cap := rows_limit hS hs B hmd hb hD hm g2.2.1 hst step2 hmr.2.1 (ctx := wd.ctx) hsupply
    refine spec_bind (b.merge.given_rows strict.collect b.width room cells items live1 pass1 g2.2.1
      el2.1 hmr.2.1 (fun _ eq => by cases eq; exact ⟨rv,rvrep⟩) step2 cap (by unfold held at space; omega)) ?_
    rintro ⟨res,g3,e3,t3⟩ ⟨zs,az,result⟩
    dsimp only at result ⊢
    rcases result with ⟨ready,through,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,from_halt,bind_ok,spec_ok]
      exact .stopped pass1 az stop rfl
    obtain ⟨⟨r,k,u,⟨⟩⟩,op,eq⟩ := (bind_eq_ok ..).mp same
    cases ok_injective eq
    cases res <;> simp only [op,uncurry,bind_ok,from_halt,spec_ok,core.option.Option.is_none,
      Option.isNone,Bool.false_eq_true,↓reduceIte] <;> exact .granted az ready through rfl

end Lemma.Ir.Execution
