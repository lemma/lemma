module
public import Proofs.Query.CheckedTop
public import Proofs.Query.KeyRulesLoopChecked
public import Proofs.Query.ElementsKnownChecked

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

set_option maxHeartbeats 1500000 in
theorem RecordHost.key_core (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (slots : SlotsAt (Usize × Option outcome.Place) host m live stride)
    (fresh : FreshHost outcome.Place host m live place)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) {Φ : Frame} {x l : Expr} {id : Usize}
    (A : WorldEnsure.At nodes c w R E id.val ⟨Φ,x⟩ pi W h ps) (hc : ¬ w.cut)
    (fit : WorldEnsure.Fit h 16)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    (space : held W h + 1 + C.elems + keyRules C ≤ bound)
    {u : Usize} (hx : x = .unique l ∨ x = .index l) (hl : ExprRep nodes u.val l) :
    keyCore (RunBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        state W h pi reads u ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t',g,d,_) ← keyCore Lemma_irEvalQueryWorldRunBuffer
              Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
              () W h pi reads u
            ok (out,t',g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  have H := hS.fam.ranked
  have hlp : PlaceRep nodes h { pi with expr := u } ⟨Φ,l⟩ := ⟨A.rep.1,hl⟩
  have hop := H.operand (l := l) A.good (by rcases hx with rfl | rfl <;> simp)
  have hnl : ¬ LeafW w ⟨Φ,x⟩ :=
    not_leaf_of (by rcases hx with rfl | rfl <;> simp) (by rcases hx with rfl | rfl <;> simp)
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  unfold keyCore
  simp only [Std.bind_assoc,uncurry]
  refine spec_bind (b.checked_top here paid A.known.toOpen hlp few layout
    (fun i => budget i _)) ?_
  rintro ⟨result,W1,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live1,pass1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  have P := recall_spec A hlp (below_of_mu hnl hop .same)
  obtain ⟨⟨answer,after⟩,directRead,P⟩ := spec_imp_exists P
  simp only [try_top_eq,same,uncurry,bind_ok]
  rw [directTop,top_read A hlp,directRead] at same
  cases answer with
  | Err err =>
    simp only [bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ax live1 pass1 rfl
  | Ok src =>
  obtain ⟨ps1,n,G,K,hlr⟩ := P
  obtain ⟨top,test,-⟩ := spec_imp_exists (rep_is_top_spec hlr.1.1)
  simp only [bind_ok,uncurry,test,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,eqW⟩ := same
  subst after
  dsimp only at G K hlr
  have cap1 := (Link_WorldStorage_directRecall caps _).out directRead
  have cost1 := cap1.2.2.size
  dsimp only at cost1
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases top
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted ax live1 pass1 rfl
  have A1 := A.next G K
  have hrec := hlr.2.1
  have len : src.elems.items.val.length ≤ C.elems := RecCap.elems cap1.2.1
  obtain ⟨ts,hts,htf⟩ := hlr.1.2.1
  have hbel : ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨Φ,l⟩).elems →
      Below w c.ann ⟨Φ,x⟩ ⟨Ψ,e⟩ := fun e Ψ h =>
    below_elem H hnl hop .same (fun h => absurd h hc) ((hrec.elems _).mpr (Or.inl h))
  have hT := thunksOf_list hts htf
  have scan := b.elements_known_loop fresh live1 pass1 A1 layout cap1.2.2.caps hT
    (miss := alloc.vec.Vec.new outcome.Place) (i := 0#usize) (by omega) (by omega)
    (by simp [alloc.vec.Vec.new]) (by simp)
  unfold scanKnown at scan
  simp only [↓reduceIte,eval.query.world.World.elements_known]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind scan ?_
  rintro ⟨result,t,next⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass1 ay stop rfl
  obtain ⟨⟨r,t',⟨⟩⟩,call,post⟩ := spec_imp_exists (elements_known_spec A1 (fit.mono (by omega)) hT hbel)
  have cap := (eval_query_world_World_elements_known cap1.2.2.caps _ len).out call
  have cost := cap.2.size
  unfold eval.query.world.World.elements_known at call
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,uncurry,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ay active pass rfl
  | Ok _ =>
    obtain ⟨ps2,n2,G2,K2,-⟩ := post
    have move := G.trans G2
    simp only [bind_ok]
    refine WorldEnded.after_writes ay pass1 ?_
    refine b.key_rules_loop strict slots active pass (A.next move K2) layout items bytes
      (budget.move A.known.core move) cap.2.caps (s := src.elems) (by rw [hts.1]; exact htf) hbel
      (fun τ hτ J hJ => keyPlaces_of_elem hS.fam hx A.good ((hrec.elems _).mpr (Or.inl hτ)) hJ)
      (hr.mono move.step.places) (k := 0#usize) ?_
    have step := Nat.mul_le_mul_right (Lemma.Size.keyReads C + 2) len
    unfold keyRules at space
    dsimp only at cost ⊢
    rw [show (0#usize).val = 0 by rfl,Nat.sub_zero]
    omega

theorem RecordHost.key_rules (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (slots : SlotsAt (Usize × Option outcome.Place) host m live stride)
    (fresh : FreshHost outcome.Place host m live place)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) {id : Usize}
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 16)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    (space : held W h + 1 + C.elems + keyRules C ≤ bound)
    :
    W.key_rules (RunBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        h pi reads state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t',g,d,_) ← W.key_rules Lemma_irEvalQueryWorldRunBuffer
              Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
              h pi reads ()
            ok (out,t',g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  by_cases hc : w.cut
  · unfold eval.query.world.World.key_rules
    simp only [Lemma.Link.QueryGraph.kind_eq',bind_ok,A.known.core.kind.mpr hc,decide_true,
      ↓reduceIte,spec_ok,uncurry]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hkd : ¬ W.kind = .Accepting := fun h => hc (A.known.core.kind.mp h)
  obtain ⟨Φ,x⟩ := π
  obtain ⟨n,hn,hcase⟩ := key_node A.rep.2
  have node : W.ctx.program.exprs.nodes.val[pi.expr.val]? = some n :=
    A.known.core.nodesEq ▸ hn
  obtain ⟨-, hU, hI⟩ | ⟨u, l, hnu, hx, hl⟩ : (keyList? x = none ∧ (∀ a, n ≠ .Unique a) ∧
      ∀ a, n ≠ .Index a) ∨ ∃ u l, (n = .Unique u ∨ n = .Index u) ∧
        (x = .unique l ∨ x = .index l) ∧ ExprRep nodes u.val l := by
    rcases hcase with ⟨u, l, h1, h2, h3⟩ | ⟨u, l, h1, h2, h3⟩ | h
    · exact Or.inr ⟨u, l, Or.inl h1, Or.inl h2, h3⟩
    · exact Or.inr ⟨u, l, Or.inr h1, Or.inr h2, h3⟩
    · exact Or.inl h
  · simp only [key_rules_other _ _ _ _ _ hkd node hU hI,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have key := b.key_core strict slots fresh here paid hS A hc fit layout items bytes budget
    caps hr space hx hl
  unfold eval.query.world.World.key_rules
  simp only [Lemma.Link.QueryGraph.kind_eq',bind_ok,hkd,decide_false,Bool.false_eq_true,
    ↓reduceIte,s1_node_index W.ctx pi n node]
  rcases hnu with rfl | rfl
  · exact key
  · simp only [key_rules_loop1_eq _ _ _ _]
    exact key

end Lemma.Ir.Execution
