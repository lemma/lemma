module
public import Proofs.Query.EndElementChecked
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

abbrev ElementStep (M : Type) := eval.query.world.World → heap.Heap → Usize → Elems → M →
  Result (core.result.Result Unit Halt × eval.query.world.World × heap.Heap × Elems × M)

def elementLoop (f : ElementStep M) (W : eval.query.world.World) (h : heap.Heap)
    (el : Elems) (state : M) (ls : Slice Usize) (k : Usize) :=
  loop (fun x : eval.query.world.World × heap.Heap × Elems × M × Usize =>
    eachBody ⟨ls⟩ f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (W,h,el,state,k)

def ElementCheck (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result Unit Halt × eval.query.world.World × heap.Heap × Elems × Unit))
    (r : core.result.Result Unit Halt × eval.query.world.World × heap.Heap × Elems × M) :=
  WorldEnded m live prior Halt.Stop (do let (out,t,g,d,_) ← direct; ok (out,t,g,d))
    (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2)

variable {id : Usize} {C : Caps} {ctx : context.Ctx} {f : ElementStep M} {g : ElementStep Unit}
    {cost : Nat} {vals : List Value}

def ListVisit (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec)
    (id : Usize) (π : Place) (pi : outcome.Place) (m : Machine) (live : M → List Event → Prop)
    (C : Caps) (ctx : context.Ctx) (bound cost : Nat) (vals : List Value)
    (f : ElementStep M) (g : ElementStep Unit) : Prop :=
  ∀ {state prior W h ps} {i : Usize} {v el T F}, live state prior → Passed m prior →
    WorldEnsure.At nodes c w R E id.val π pi W h ps → WorldEnsure.Fit h 64 →
    ReadBudget W ps R bound → Held C ctx W h → v ∈ vals → ValueRep nodes h i.val v →
    listLen h.cells.val i.val ≤ C.len →
    ElemsOf nodes h ps el T F → 2 * (held W h + cost) ≤ bound →
    (f W h i el state ⦃ r => ElementCheck m live prior (g W h i el ()) r ⦄) ∧
    (g W h i el () ⦃ r => ∀ u, r.1 = .Ok u →
      ∃ ps' n T' F', Move nodes c w id.val W h ps r.2.1 r.2.2.1 ps' n ∧
        WorldEnsure.Known nodes c w R E id.val r.2.1 r.2.2.1 ps' ∧ WorldEnsure.Fit r.2.2.1 64 ∧
        ElemsOf nodes r.2.2.1 ps' r.2.2.2.1 T' F' ∧
        Lemma.Size.Fit C ctx W h cost r.2.1 r.2.2.1 ⦄)

set_option maxHeartbeats 1500000 in
theorem ListVisit.loop (visit : ListVisit nodes c w R E id π pi m live C ctx bound cost vals f g)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place} {h : heap.Heap}
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps) (fit : WorldEnsure.Fit h 64)
    (budget : ReadBudget W ps R bound) (caps : Held C ctx W h)
    {ls : Slice Usize} (hls : List.Forall₂ (fun i v => ValueRep nodes h i.val v) ls.val vals)
    (sizes : ListsIn C.len h.cells.val ls.val)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    {k : Usize} (space : 2 * (held W h + (ls.val.length - k.val) * cost) ≤ bound) :
    elementLoop f W h el state ls k ⦃ r => ElementCheck m live prior (elementLoop g W h el () ls k) r ⦄ := by
  unfold ElementCheck elementLoop
  conv in (Aeneas.Std.loop _ (W,h,el,(),k)) => rw [Aeneas.Std.loop.eq_1]
  rw [Aeneas.Std.loop.eq_1]
  dsimp only [uncurry]
  simp only [eachBody]
  by_cases lt : k < alloc.vec.Vec.len (alloc.vec.Vec.mk ls)
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : k.val < ls.val.length := by simp at lt; exact lt
  obtain ⟨j,hx⟩ : ∃ j, (alloc.vec.Vec.mk ls).val[k.val]? = some j :=
    ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨v,hv,rep⟩ := Lemma.Ir.forall₂_getElem? hls hx
  obtain ⟨k1,inc,atNext⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
  have succ : k1.val = k.val + 1 := by simpa using atNext
  rw [show ls.val.length - k.val = ls.val.length - k1.val + 1 by omega,Nat.add_mul _ 1 cost,one_mul] at space
  simp only [lt,↓reduceIte,vec_index_ok hx,uncurry,bind_ok,Std.bind_assoc]
  obtain ⟨checked,direct⟩ := visit here paid A fit budget caps (List.mem_of_getElem? hv) rep (sizes j (List.mem_of_getElem? hx)).2 hel (by omega)
  refine spec_bind checked ?_
  rintro ⟨result,t,h1,d,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',g',d',⟨⟩⟩,call,post⟩ := spec_imp_exists direct
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok u =>
    obtain ⟨ps1,n,T1,F1,move,known,fit1,seen,cap⟩ := post u rfl
    have size := cap.size
    dsimp only at size move known seen
    simp only [inc,bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    refine visit.loop active pass (A.next move known) fit1
      (budget.move A.known.core move) cap.caps
      (hls.imp fun _ _ val => heapExtends_value move.step.heap val) ?_ seen (k := k1) (by omega)
    intro i hi
    obtain ⟨len,le⟩ := sizes i hi
    exact ⟨Nat.lt_of_lt_of_le len move.step.heap.1.length_le, (listLen_mono move.step.heap.1 len).trans_le le⟩
termination_by ls.val.length - k.val

end Lemma.Ir.Execution
