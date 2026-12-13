module
public import Proofs.Machine.BytesMustVectors
public import Proofs.Query.RustMustMemberL
public import Proofs.Query.RustMustProject

/-! Route B, layer 6 (rd-run-19): **the loops of `member_lacks` and `member_set` in the ledger**. -/

@[expose] public section

open Classical Lemma.Machine Lemma.Ir.Room

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Ir.Record

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

abbrev MissingState := eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize
abbrev MembersState := eval.query.world.World × eval.heap.Heap × eval.query.machine.KeySet × Usize

def missingBody (ms : eval.query.machine.Musts) (l : Usize) (js : alloc.vec.Vec Usize) :=
  fun (W,h,v,i) => eval.query.machine.Musts.project_set_loop0.body ms l js W h v i

def membersBody (ms : eval.query.machine.Musts) (l : Usize) (js : alloc.vec.Vec Usize) :=
  fun (W,h,v,i) => eval.query.machine.Musts.project_set_loop1.body ms l js W h v i

def MissingTurn (ms : eval.query.machine.Musts) (l : Usize) (js : alloc.vec.Vec Usize)
    (x : MissingState) (r : ControlFlow MissingState (WTup (eval.heap.Heap × alloc.vec.Vec eval.outcome.Place))) : Prop :=
  let (W,h,v,i) := x
  GraphRoom v.val.length placeBytes ∧ match r with
    | .done z => z = tup W (h,v)
    | .cont y =>
      let (V,hv,out,_) := y
      ∃ u lack, js.val[i.val]? = some u ∧ ms.member_lacks W h u l = ok (lack,V,hv) ∧
        GlobalBytes.MemberProbe W.ctx h u l ∧ match lack with
        | none => out = v
        | some q => v.push q = ok out

def MembersTurn (ms : eval.query.machine.Musts) (l : Usize) (js : alloc.vec.Vec Usize)
    (x : MembersState) (r : ControlFlow MembersState (WTup (eval.heap.Heap × eval.query.machine.KeySet))) : Prop :=
  match r with
  | .done _ => True
  | .cont y =>
    let (W,h,v,i) := x
    let (V,hv,out,_) := y
    ∃ u s, js.val[i.val]? = some u ∧ ms.member_set W h u l = ok (s,V,hv) ∧
      MemberRead ms W h u l s V hv ∧ eval.query.machine.KeySet.inter v s = ok out ∧ StoredKeys out

/-! ## The loop of `member_lacks` -/

/-- The invariant of the first loop: from the world `W0`, the bound `B` at its start. -/
def L0InvL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (lab : Nat) (Js : List Instance)
    (x : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) :
    Prop :=
  ∃ (ps : List Place) (T : List Key), x.2.2.2.val ≤ Js.length ∧
    MustStepL nodes Λ ctx w false G W0 heap0 ps0 T0 x.1 x.2.1 ps T ∧ MustsRep x.2.1 w A ps ms ∧
    x.2.2.1.val.length ≤ x.2.2.2.val ∧
    (∀ y ∈ x.2.2.1.val, GetErrAt nodes w x.2.1 ps T ms (FinishedCanon x.1) (MemIn w lab Js Js.length) y) ∧
    (x.2.2.1.val = [] → ∀ σ, MemIn w lab Js x.2.2.2.val σ → HasSet w T ps ms σ)

/-- What the first loop gives. -/
def L0PostL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (lab : Nat) (Js : List Instance)
    (x : WTup (eval.heap.Heap × alloc.vec.Vec eval.outcome.Place)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (missing : alloc.vec.Vec eval.outcome.Place)
    (ps : List Place) (T : List Key), x = tup W (heap, missing) ∧
    MustStepL nodes Λ ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ms ∧
    missing.val.length ≤ Js.length ∧
    (∀ y ∈ missing.val, GetErrAt nodes w heap ps T ms (FinishedCanon W) (MemIn w lab Js Js.length) y) ∧
    (missing.val = [] → ∀ σ, MemIn w lab Js Js.length σ → HasSet w T ps ms σ)

/-- **The loop of `member_lacks`.** -/
theorem lacks_loop_specL {Ask : List Key → Place → Prop} 
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    {ms : eval.query.machine.Musts} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {lu : Usize} {lab : Nat} {js : alloc.vec.Vec Usize}
    {Js : List Instance} (hl : NatRep lu lab)
    (hjs : List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap0 y.val J) js.val Js)
    (hAsk : ∀ T', T0 <+: T' → G T' → ∀ σ, MemIn w lab Js Js.length σ → Ask T' σ)
    (hU : ∀ σ, MemIn w lab Js Js.length σ → ∃ i, FrameRep nodes heap0 i σ.frame)
    (limit : Js.length ≤ 2^55)
    (x : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize)
    (hx : L0InvL nodes Λ ctx w A G ms W0 heap0 ps0 T0 lab Js x) :
    loop (fun (world1, heap1, missing1, k1) =>
      eval.query.machine.Musts.project_set_loop0.body ms lu js world1 heap1 missing1 k1) x
      ⦃ z => History (missingBody ms lu js) (MissingTurn ms lu js) x z ∧
        L0PostL nodes Λ ctx w A G ms W0 heap0 ps0 T0 lab Js z ⦄ := by
  have hlen : js.val.length = Js.length := hjs.length_eq
  apply history (measure := fun q => Js.length - q.2.2.2.val)
    (inv := L0InvL nodes Λ ctx w A G ms W0 heap0 ps0 T0 lab Js)
  · rintro ⟨W1, heap1, missing, k⟩ ⟨ps1, T1, hk, hst, hms, hml, herr, hall⟩
    dsimp only at hk hst hms hml herr hall ⊢
    have room := GlobalBytes.wideRoomOf (hml.trans (hk.trans limit)) (show placeBytes ≤ 96 by decide)
    unfold eval.query.machine.Musts.project_set_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len js
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < Js.length := by rw [← hlen]; scalar_tac
      obtain ⟨u, J, hu, hJk, huJ⟩ := forall₂_getElem?_both hjs (i := k.val) (by omega)
      rw [vec_index_ok hu, bind_ok]
      have hJ1 : InstanceRep nodes heap1 u.val J := heapExtends_instance hst.ext huJ
      have hmemJ : ∀ σ, memberPlace? w lab J = some σ → MemIn w lab Js Js.length σ :=
        fun σ hσ => memIn_le (k := k.val + 1) (by omega) ((memIn_succ hJk σ).mpr (Or.inr hσ))
      refine spec_bind (with_call (member_lacks_specL hwe hc hens hst.stateL hms hJ1 hl
        (fun σ hσ => hAsk T1 hst.tpre hst.state.run σ (hmemJ σ hσ)) (fun σ hσ => (hU σ (hmemJ σ hσ)).imp fun _ => Lists.frameMono hst.ext))) ?_
      rintro ⟨lk, W2, heap2⟩ ⟨lack,paid,ps2, T2, hst2, hms2, hnone, hsome⟩
      dsimp only at hst2 hms2 hnone hsome
      have hst02 := hst.trans hst2
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      cases lk with
      | none =>
        show (Std.bind (ok missing) (fun m1 => Std.bind (k + 1#usize)
          (fun k2 => ok (cont (W2, heap2, m1, k2))))) ⦃ _ ⦄
        rw [bind_ok, hk1, bind_ok, spec_ok]
        refine ⟨⟨room,u,_,hu,lack,paid,rfl⟩,⟨ps2, T2, by show k1.val ≤ _; omega, hst02, hms2,
          by show missing.val.length ≤ k1.val; omega,
          fun y hy => getErrAt_mono hst2.toMStep (fun _ h => FinishedCanon.keep h hst2.keeps) (herr y hy), fun he σ hσ => ?_⟩, by dsimp only; omega⟩
        rw [hk1'] at hσ
        rcases (memIn_succ hJk σ).mp hσ with hσ | hσ
        · exact hasSet_mono hst2.tpre hst2.pre (hall he σ hσ)
        · exact hnone rfl σ hσ
      | some y =>
        obtain ⟨σ, hσ, hge⟩ := hsome y rfl
        have hml' : missing.val.length < Usize.max := by
          have := alloc.vec.Vec.len_ineq js
          omega
        obtain ⟨m1, hm1, hm1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec missing y hml')
        show (Std.bind (alloc.vec.Vec.push missing y) (fun m1 => Std.bind (k + 1#usize)
          (fun k2 => ok (cont (W2, heap2, m1, k2))))) ⦃ _ ⦄
        rw [hm1, bind_ok, hk1, bind_ok, spec_ok]
        refine ⟨⟨room,u,_,hu,lack,paid,hm1⟩,⟨ps2, T2, by show k1.val ≤ _; omega, hst02, hms2,
          by show m1.val.length ≤ k1.val; rw [hm1v]; simp; omega,
          fun y' hy' => ?_, fun he => ?_⟩, by dsimp only; omega⟩
        · rw [hm1v] at hy'
          rcases List.mem_append.mp hy' with hy' | hy'
          · exact getErrAt_mono hst2.toMStep (fun _ h => FinishedCanon.keep h hst2.keeps) (herr y' hy')
          · rw [List.mem_singleton] at hy'
            subst hy'
            exact getErr_imp (fun σ' h => by rw [h]; exact hmemJ σ hσ) hge
        · rw [hm1v] at he
          simp at he
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = Js.length := by
        have : js.val.length ≤ k.val := by scalar_tac
        omega
      refine ⟨⟨room,rfl⟩,W1, heap1, missing, ps1, T1, rfl, hst, hms,
        by omega, herr, fun he => by rw [← hke]; exact hall he⟩
  · exact hx

/-! ## The loop of `member_set` -/

/-- The invariant of the second loop: from the world `W0`, the bound `B` at its start. -/
def L1InvL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (lab : Nat) (Js : List Instance)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.machine.KeySet × Usize) : Prop :=
  ∃ (ps : List Place) (T : List Key), x.2.2.2.val ≤ Js.length ∧
    MustStepL nodes Λ ctx w false G W0 heap0 ps0 T0 x.1 x.2.1 ps T ∧ MustsRep x.2.1 w A ps ms ∧
    KSet x.2.1 x.2.2.1 (interM w A lab Js x.2.2.2.val)

/-- What the second loop gives. -/
def L1PostL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (lab : Nat) (Js : List Instance)
    (x : WTup (eval.heap.Heap × eval.query.machine.KeySet)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (all : eval.query.machine.KeySet)
    (ps : List Place) (T : List Key), x = tup W (heap, all) ∧
    MustStepL nodes Λ ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ms ∧
    KSet heap all (interM w A lab Js Js.length)

/-- **The loop of `member_set`**, every member place with a set. -/
theorem sets_loop_specL {Ask : List Key → Place → Prop} 
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} (cache : CacheKeys ms.sets) {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {lu : Usize} {lab : Nat} {js : alloc.vec.Vec Usize}
    {Js : List Instance} (hl : NatRep lu lab)
    (hjs : List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap0 y.val J) js.val Js)
    (hAsk : ∀ T', T0 <+: T' → G T' → ∀ σ, MemIn w lab Js Js.length σ → Ask T' σ)
    (hU : ∀ σ, MemIn w lab Js Js.length σ → ∃ i, FrameRep nodes heap0 i σ.frame)
    (hH : ∀ σ, MemIn w lab Js Js.length σ → HasSet w T0 ps0 ms σ)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.machine.KeySet × Usize)
    (hx : L1InvL nodes Λ ctx w A G ms W0 heap0 ps0 T0 lab Js x) :
    loop (fun (world1, heap1, all1, k1) =>
      eval.query.machine.Musts.project_set_loop1.body ms lu js world1 heap1 all1 k1) x
      ⦃ z => History (membersBody ms lu js) (MembersTurn ms lu js) x z ∧
        L1PostL nodes Λ ctx w A G ms W0 heap0 ps0 T0 lab Js z ⦄ := by
  have hlen : js.val.length = Js.length := hjs.length_eq
  apply history (measure := fun q => Js.length - q.2.2.2.val)
    (inv := L1InvL nodes Λ ctx w A G ms W0 heap0 ps0 T0 lab Js)
  · rintro ⟨W1, heap1, all, k⟩ ⟨ps1, T1, hk, hst, hms, hall⟩
    dsimp only at hk hst hms hall ⊢
    unfold eval.query.machine.Musts.project_set_loop1.body
    by_cases hlt : k < alloc.vec.Vec.len js
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < Js.length := by rw [← hlen]; scalar_tac
      obtain ⟨u, J, hu, hJk, huJ⟩ := forall₂_getElem?_both hjs (i := k.val) (by omega)
      rw [vec_index_ok hu, bind_ok]
      have hJ1 : InstanceRep nodes heap1 u.val J := heapExtends_instance hst.ext huJ
      have hmemJ : ∀ σ, memberPlace? w lab J = some σ → MemIn w lab Js Js.length σ :=
        fun σ hσ => memIn_le (k := k.val + 1) (by omega) ((memIn_succ hJk σ).mpr (Or.inr hσ))
      refine spec_bind (with_call (member_set_specL hwe hc hens hcan cache hst.stateL hms hJ1 hl
        (fun T' h1 h2 σ hσ => hAsk T' (hst.tpre.trans h1) h2 σ (hmemJ σ hσ))
        (fun σ hσ => hasSet_mono hst.tpre hst.pre (hH σ (hmemJ σ hσ)))
        (fun σ hσ => (hU σ (hmemJ σ hσ)).imp fun _ => Lists.frameMono hst.ext))) ?_
      rintro ⟨s, W2, heap2⟩ ⟨member,read,ps2, T2, hst2, hms2, hs⟩
      dsimp only at hst2 hms2 hs
      have hst02 := hst.trans hst2
      have hcells := hst2.stateL.small_le
      refine spec_bind (with_call (ks_inter_spec hst2.state.wf (kSet_mono hst2.ext hall) hs (by omega))) ?_
      rintro all1 ⟨meet,hall1⟩
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      rw [hk1, bind_ok, spec_ok]
      refine ⟨⟨u,s,hu,member,read,meet,interKeys hst2.stateL (kSet_mono hst2.ext hall) hs meet hall1⟩,
        ⟨ps2, T2, by show k1.val ≤ _; omega, hst02, hms2, ?_⟩,
        by dsimp only; omega⟩
      dsimp only
      rw [hk1', interM_succ hJk]
      exact hall1
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = Js.length := by
        have : js.val.length ≤ k.val := by scalar_tac
        omega
      refine ⟨trivial,W1, heap1, all, ps1, T1, rfl, hst, hms, ?_⟩
      rw [← hke]
      exact hall
  · exact hx

end Lemma.Link.QueryMust
