module
public import Proofs.Query.WalkRegister

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec


open Lemma.Link.Lists Lemma.Ir.QuerySimGiven

set_option maxHeartbeats 3200000 in
theorem WalkHost.walk_loop (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    {width : Usize} (slots : SlotsAt eval.query.world.Walk host m live width)
    (size : width.val ≤ 96) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {C : Caps} {ctx : eval.context.Ctx}
    (hS : Setup c c.ann) (hrep : c.Fits)
    (hnl : ¬ LeafW (c.widening c.ann) π) {K : Key} (hT : ∀ n, RowsTyped c (K.take n))
    {steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)} :
    ∀ (n : Nat) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
      (k i : Usize) (wps : List Usize), i.val = n → WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps →
      WorldEnsure.Fit heap 8 → WayRep heap K steps.val → n ≤ steps.val.length →
      IxRep W.walk_index wps → (∀ m st, m < n → steps.val[m]? = some st → st.1 ∉ wps) →
      (∃ p0 wk, wps[k.val]? = some p0 ∧ W.walks.val[k.val]? = some wk ∧
        PathRep heap p0.val (K.take (K.length - n)) ∧
        WalkRep nodes heap ps W.ways (c.widening c.ann) (K.take (K.length - n)) wk) →
      Held C ctx W heap → held W heap + n * (rowChildren C + 10) < bound →
      ReadBudget W ps R bound → ∀ {state prior}, live state prior → Passed m prior →
      eval.query.world.try_walk_loop0
      (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (eval.steps.ApplicationBuffer.Blanket host)
      (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) (paths.PathBuffer.Blanket host)
      W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request
        W.kind W.table W.finished W.waiting W.prev W.changed W.later W.made W.asked W.wanted W.runs
        W.gives W.stack W.paths W.named W.met W.ways W.walk_index W.walks W.globals W.global_sets heap state k steps i ⦃ z => ReadEnded m live prior
        (eval.query.world.try_walk_loop0
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer
      W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request
        W.kind W.table W.finished W.waiting W.prev W.changed W.later W.made W.asked W.wanted W.runs
        W.gives W.stack W.paths W.named W.met W.ways W.walk_index W.walks W.globals W.global_sets heap () k steps i) z ⦄ := by
  intro n
  induction n with
  | zero =>
    intro W heap ps k i wps hi A hfit hway hle hix hnot ⟨p0,wk,hp0,hk,hpath,hwk⟩ hw space budget state prior here paid
    unfold ReadEnded try_walk_loop0
    conv in (loop _ (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,heap,(),k,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    dsimp only [uncurry]
    conv in (try_walk_loop0.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heap () k i) => unfold try_walk_loop0.body
    conv in (try_walk_loop0.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heap state k i) => unfold try_walk_loop0.body
    have hlt : ¬ (i > 0#usize) := by rw [usize_pos_iff]; omega
    simp only [hlt,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | succ n ih =>
    intro W heap ps k i wps hi A hfit hway hle hix hnot ⟨p0,wk,hp0,hk,hpath,hwk⟩ hw space budget state prior here paid
    unfold ReadEnded try_walk_loop0
    conv in (loop _ (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,heap,(),k,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    dsimp only [uncurry]
    conv in (try_walk_loop0.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heap () k i) => unfold try_walk_loop0.body
    conv in (try_walk_loop0.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heap state k i) => unfold try_walk_loop0.body
    have hgt : i > 0#usize := by rw [usize_pos_iff]; omega
    simp only [hgt, ↓reduceIte]
    obtain ⟨i3, hi3, hi3v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
    simp only [hi3,bind_ok]
    have hi3' : i3.val = n := by simp at hi3v; omega
    obtain ⟨r,roomCall,hr⟩ := spec_imp_exists (world_room_spec (W := W) A.known.core)
    simp only [roomCall,bind_ok]
    cases r with
    | Err reason =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
        (by simpa using paid) rfl
    | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    have hfit0 : WorldEnsure.Fit heap 0 := hr.1
    obtain ⟨st, hst⟩ : ∃ st, steps.val[n]? = some st :=
      ⟨_, List.getElem?_eq_getElem (show n < steps.val.length by omega)⟩
    have lookup : steps.val[i3.val]? = some st := by rwa [hi3']
    simp only [vec_index_ok lookup,bind_ok]
    obtain ⟨p2, before, s⟩ := st
    obtain ⟨h1, h2, h3, ⟨g, hg, hsg⟩, -, -⟩ := hway.2 n _ hst
    dsimp only at h1 h2 h3 hsg
    simp only [uncurry]
    obtain rfl : before = p0 :=
      UScalar.eq_of_val_eq (given_pathRep_inj A.known.wf h2 hpath)
    have hKl := hway.1
    have htake : K.take (K.length - (n + 1)) ++ [g] = K.take (K.length - n) := by
      rw [show K.length - n = (K.length - (n + 1)) + 1 by omega, List.take_add_one, hg]
      rfl
    have HW := A.walks_same (.refl W) hix
    rw [Nat.succ_mul] at space
    have typed : RowsTyped c (K.take (K.length - (n+1)) ++ [g]) := by rw [htake]; exact hT _
    simp only [Std.bind_assoc]
    refine spec_bind (b.walk_step layout here paid hw (by omega) budget hS hrep A
      (hfit0.mono (by omega)) hnl HW hpath (List.mem_of_getElem? hp0) hsg typed hk hwk) ?_
    rintro ⟨res,W1,heap1,u⟩ ⟨xs,a,result⟩
    dsimp only at result ⊢
    rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,bind_ok,from_halt,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨⟨r,w1,h0,⟨⟩⟩,run,last⟩ := (bind_eq_ok ..).mp same
    cases ok_injective last
    simp only [run,uncurry,bind_ok]
    cases res with
    | Err err =>
      simp only [from_halt,bind_ok,spec_ok]
      exact WorldEnded.granted a active pass rfl
    | Ok wk1 =>
    have hr1 := walk_step_spec hS hrep A (hfit0.mono (by omega)) hnl HW hpath
      (List.mem_of_getElem? hp0) hsg typed hk hwk
    rw [run,spec_ok] at hr1
    have fit1 := (post_iff.mp (eval_query_world_World_walk_step hw k before s) _ run).2
    have sz : held W1 heap1 ≤ held W heap + (rowChildren C + 10) := fit1.size
    obtain ⟨ps1, n1, M1, K1, hg1, hsame, hwk1⟩ := hr1
    dsimp only at M1 K1 hg1 hsame hwk1
    rw [htake] at hwk1
    have A1 := A.next M1 K1
    have hfit1 : WorldEnsure.Fit heap1 5 := by simpa using hfit0.grew hg1
    have HW1 := A1.walks_same hsame hix
    have hlen := walks_length HW1
    have hlen' : heap1.cells.val.length ≤ heapRoom + 5 := hfit1
    have hnew : p2 ∉ wps := hnot n _ (by omega) hst
    have rest : held W1 heap1 + n * (rowChildren C + 10) < bound := by omega
    have few : wps.length < bound := by unfold held at rest; omega
    have room := layout.arrays.room
    have hwl : W1.walks.val.length = wps.length := HW1.2.1
    obtain ⟨⟨added,ix'⟩,ins,eq,hix'⟩ := spec_imp_exists
      (ix_insert HW1.1 p2 W1.walks.len hnew (by omega) (by simpa using hwl))
    dsimp only at eq hix'
    subst added
    obtain ⟨v,push,hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec W1.walks wk1 (by omega))
    obtain ⟨ys,cy,t,⟨reg,z,save,ready,through⟩ | ⟨reason,stop,failure⟩⟩ :=
      b.runtime.register_walk slots size active pass HW1.1 hwl few room cells wk1 ins push
    case inr =>
      rcases failure with ⟨other,reg⟩ | ⟨reg,z,other,save⟩
      · simp only [reg,query.astep.lists.allocated,
          bind_ok,uncurry,from_halt,spec_ok]
        exact WorldEnded.prepend (.stopped pass cy stop rfl) a paid
      · simp only [reg,save,query.astep.lists.allocated,
          bind_ok,uncurry,from_halt,spec_ok]
        exact WorldEnded.prepend (.stopped pass cy stop rfl) a paid
    simp only [reg,save,Lemma_irEvalPathsPathBuffer.register,ins,Lemma_irPlanTypingSlot.store,push,
      query.astep.lists.allocated,bind_ok,uncurry]
    have h1' := Lemma.Link.HeapSpec.pathRep_mono hg1.1 h1
    have HW2 := walks_push HW1 hix' h1' hwk1 (fun o s' hc => by
      rw [hg1.1.cell h3] at hc
      cases hc
      exact List.mem_of_getElem? hp0)
    rw [← hv] at HW2
    obtain ⟨M2, A2⟩ := A1.with_walks HW2
    refine WorldEnded.after_writes a paid ?_
    refine WorldEnded.after_writes cy pass ?_
    refine ih { W1 with walk_index := ix', walks := v } heap1 ps1
      W1.walks.len i3 (wps ++ [p2]) hi3' A2 (hfit1.mono (by omega))
      (wayRep_mono hg1.1 hway) (by omega) hix' ?_ ⟨p2,wk1,?_,?_,h1',hwk1⟩
      (fit1.caps.carry rfl rfl rfl rfl (List.prefix_refl _)) rest
      (budget.move A.known.core (M1.trans M2)) ready through
    · intro m st' hm hst' hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnot m st' (by omega) hst' hmem
      · rw [List.mem_singleton] at hmem
        have := hway.lt (n - m - 1) m st' _ hst'
          (by rw [show m + (n - m - 1) + 1 = n by omega]; exact hst)
        rw [hmem] at this
        exact lt_irrefl _ this
    · simp [hwl]
    · rw [hv]; simp

end Lemma.Ir.Execution
