module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredAdvanceCalls

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


variable {wanted : alloc.vec.Vec eval.outcome.Place}


open Classical
variable {z : Sizes}

variable {origin : SolveStart} {collect : Bool} {S0 : Place → Set Key}

def FormCalls (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat)
    (z : Sizes) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (π : Place) (collect : Bool) : Prop :=
  ∀ {paths : eval.paths.Paths} {ms : Requireds} {S : Place → Set Key} {p : eval.outcome.Place}
    {wanted : alloc.vec.Vec eval.outcome.Place},
    St (some z) nodes c dp S ms {W with paths := paths} heap ps →
    ms.collect_keys = collect → PlaceRep nodes heap p π →
    (∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ) →
    wanted.val = [] →
    OperandCalls host m live bound nodes c dp z {W with paths := paths} heap ps ∧
    Post (ms.try_form_set Lemma_irEvalQueryMachineRequiredBuffer {W with paths := paths} heap p wanted ()) fun r =>
      ∀ a, r.1 = .Ok a → 2 * Lemma.Size.held r.2.2.1 r.2.2.2.1 ≤ bound

theorem all_decision (ks : KeySet) : ∃ answer, ks.is_all = ok answer := by
  cases ks <;> exact ⟨_,rfl⟩

set_option maxHeartbeats 2300000 in
theorem RequiredHost.advance_run (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv (some z) nodes c dp)
    (I : Rnd origin collect (some z) nodes c dp S0 S ms W heap ps) (hroom : heap.cells.val.length ≤ heapRoom)
    {id : Usize} {π : Place} (hi : ps[id.val]? = some π) (hg : Gd c dp π) (hm : z.G π) (hs : Sorted π.frame)
    (hw : ∀ σ, NG c dp π σ → Wait ms ps σ ∨ σ = π → AtRow σ)
    (hwanted : wanted.val = [])
    (places : ps.length < bound) (cells : 2 * heap.cells.val.length + 2 ≤ bound)
    (calls : FormCalls host m live bound nodes c dp z W heap ps π collect)
    (parts : Lemma.Size.NodesWithin nodes c.prog Lemma.Size.needLen bound)
    (active : live state prior) (pass : Passed m prior) :
    ms.try_advance (RequiredBuffer.Blanket host) W heap id wanted state ⦃ AdvanceEnded m live prior
      (ms.try_advance Lemma_irEvalQueryMachineRequiredBuffer W heap id wanted ()) ⦄ := by
  have room := b.layout.room
  have hidl := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨p,get,hp,-⟩ := spec_imp_exists (placeTable_place_spec I.st.world.table hi)
  obtain ⟨i,inst,hinst⟩ := spec_imp_exists (gv_frame_instance hp.1)
  obtain ⟨path,atPath,hpath⟩ := spec_imp_exists (gv_instance_path hinst)
  obtain ⟨⟨pf,W1⟩,read,hpf,hW1,hst1⟩ := spec_imp_exists (facts_spec I.st.world path hpath)
  dsimp only at hpf hW1 hst1
  obtain ⟨paths,call,rfl⟩ := read_path_direct read
  let W1 := { W with paths := paths }
  unfold AdvanceEnded Requireds.try_advance
  simp only [get,inst,atPath,bind_ok]
  obtain ⟨xs,ax,paths',s,ans⟩ := b.path_facts runtime I.st.world hpath (by omega) active pass
  rcases ans with ⟨pf',run,direct,here,paid⟩ | ⟨reason,run,stop⟩
  case inr =>
    simp only [run,uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok]
    exact .stopped pass ax stop rfl
  obtain ⟨ef,ep⟩ : pf' = pf ∧ paths' = paths := by simpa using direct.symm.trans call
  subst pf' paths'
  simp only [run,call,uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes ax pass ?_
  obtain ⟨ys,ay,ms1,s1,ans1⟩ := b.pad I.st hidl places.le here paid
  rcases ans1 with ⟨run1,call1,here1,paid1,M1,hpad,hlt⟩ | ⟨reason,run1,stop⟩
  case inr =>
    simp only [run1,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid ay stop rfl
  simp only [run1,call1,uncurry,bind_ok]
  refine WorldEnded.after_writes ay paid ?_
  have hs1 : Stp nodes ms W heap ps ms1 W1 heap ps := ⟨hst1,hpad⟩
  have I1 := I.step ⟨hW1,M1⟩ hs1
  have hlw : id.val < ms1.waiting.val.length := by rw [M1.waitingLen]; exact hlt
  have hlp : id.val < ms1.possible.val.length := by rw [M1.possibleLen]; exact hlt
  simp only [vec_index_mut_ok (List.getElem?_eq_getElem hlw),
    vec_index_mut_ok (List.getElem?_eq_getElem hlp),bind_ok,uncurry]
  have I2 := I1.mark hi hlt (b := pf.possible) hpf.possible.mpr
  let ms2 := {ms1 with waiting := ms1.waiting.set id true, possible := ms1.possible.set id pf.possible}
  have hw2 : ∀ σ, NG c dp π σ → Wait ms2 ps σ → AtRow σ := fun σ ng h =>
    hw σ ng ((flag_set hi hlw σ).trans (or_congr_left (hs1.wait I.st σ)) |>.mp h)
  obtain ⟨records,budget⟩ := calls I2.st I2.mode hp hw2 hwanted
  obtain ⟨⟨r,t,w,g,v,s2⟩,run2,zs,az,ans2⟩ := spec_imp_exists
    (b.compute_run runtime items fresh hrep hδ hZ I2.st hroom hp hg hm hs hw2 places.le cells
      records parts hwanted budget here1 paid1)
  dsimp only [ruleResult] at ans2
  rcases ans2 with ⟨here2,paid2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [run2,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid1 az stop rfl
  obtain ⟨⟨r',t',w',g',v',⟨⟩⟩,direct,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  simp only [Result.ok.injEq,Prod.mk.injEq] at endCall
  obtain ⟨er,et,ew,eg,ev⟩ := endCall
  subst r' t' w' g' v'
  simp only [run2,direct,uncurry,bind_ok]
  refine WorldEnded.after_writes az paid1 ?_
  cases r
  case Err h =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here2) (by simpa using paid2) rfl
  case Ok ks =>
  have hr := (post_spec (compute_spec hrep hδ hZ I2.st hroom hp hg
    (fun _ eq => by cases eq; exact hm) hs hw2 hwanted)).out direct
  obtain ⟨ps3,T3,hs3,-⟩ := hr
  dsimp only [ruleResult] at T3 hs3
  have hlt3 : id.val < t.sets.val.length := by
    obtain ⟨n,h1,-⟩ := hs3.requireds.pad
    rw [h1,List.length_append]
    exact hlt.trans_le (Nat.le_add_right _ _)
  have hlf3 : id.val < t.finished.val.length := by rw [T3.requireds.finishedLen]; exact hlt3
  have hlw3 : id.val < t.waiting.val.length := by rw [T3.requireds.waitingLen]; exact hlt3
  have hlr3 : id.val < t.relied.val.length := by rw [T3.requireds.reliedLen]; exact hlt3
  obtain ⟨ws,bill,s3,ans3⟩ := b.records.merge.possible_run b.records.width pf.possible ks
    (bound := bound) here2 paid2
  have aw := bill.layout b.layout.cells b.layout.start
  rcases ans3 with ⟨dst,run3,here3,paid3,call3⟩ | ⟨reason,run3,stop⟩
  case inr =>
    simp only [run3,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid2 aw stop rfl
  simp only [run3,call3,uncurry,bind_ok,vec_index_ok (List.getElem?_eq_getElem hlr3)]
  refine WorldEnded.after_writes aw paid2 ?_
  have few : t.made.val.length < bound := by
    rw [hs3.requireds.made,I2.made.len]
    exact (List.count_le_length.trans (I2.st.requireds.finishedLen.le.trans I2.st.requireds.le)).trans_lt places
  have bytes := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ bound)
    (b.records.merge.wordSize.trans (by decide : 8 ≤ 96))) b.layout.cells
  obtain ⟨xs4,ax4,s4,out⟩ := SlotsAt.write_bounded b.records.merge.ids b.records.width here3 paid3
    id few room bytes
  obtain ⟨a,first⟩ := all_decision dst
  obtain ⟨a',second⟩ := all_decision t.sets.val[id.val]
  have set := vec_index_mut_ok (List.getElem?_eq_getElem hlt3)
  have fin := vec_index_mut_ok (List.getElem?_eq_getElem hlf3)
  have wait := vec_index_mut_ok (List.getElem?_eq_getElem hlw3)
  rcases out with ⟨final,write,push,here4,paid4⟩ | ⟨reason,write,stop⟩
  · cases t.relied.val[id.val] <;> cases a <;> cases a' <;>
      simp only [first,vec_index_ok (List.getElem?_eq_getElem hlt3),second,
        Bool.false_eq_true,↓reduceIte,set,fin,wait,write,Lemma_irPlanTypingSlot.store,push,
        uncurry,bind_ok,spec_ok] <;> exact .granted ax4 here4 paid4 rfl
  · cases t.relied.val[id.val] <;> cases a <;> cases a' <;>
      simp only [first,vec_index_ok (List.getElem?_eq_getElem hlt3),second,
        Bool.false_eq_true,↓reduceIte,set,fin,wait,write,from_halt,uncurry,bind_ok,spec_ok] <;>
      exact .stopped paid3 ax4 stop rfl

end Lemma.Ir.Execution
