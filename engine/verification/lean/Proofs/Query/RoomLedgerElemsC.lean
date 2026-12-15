module
public import Proofs.Query.RustSearchMember
public import Proofs.Query.RoomLedgerElemsB

/-! The room of `compute`, route B, layer 4 (rd-run-13): **`member_elements` in the ledger**
(`member_elements_L`). For each instance of the record of the operand, in order, when its
definition has the member, `member_place` makes the root frame of the member (`make_frame`, at most
one cell: `gv_make_frame_small`), charged to the open run; the place gets an id (`id_L`) and, when
read, is recalled (`recall_L`). So one run charges exactly `memC w l Js` cells for the instances `Js`
of the operand's record: the instances that have the member (`MemDrLe` for the bound by the exact
records). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Ir.OutcomeReach Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-- The lists of a rep of the Rust are each once. -/
theorem listsOf_nodup_of_repRep {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {r : eval.query.table.Rep} {C : ARep} (h : RepRep nodes heap r C) : (listsOf C).Nodup := by
  have := (QuerySearch.repRep_parts_nodup hw h).1
  cases C with
  | top p => exact List.nodup_nil
  | single s => exact List.nodup_nil
  | plain f p => exact this

/-! ## The count -/

/-- **The cells `member_elements` makes over the instances `Js`**: one a member place, so the
instances whose definition has the member `l`. -/
def memC (w : World) (l : Nat) (Js : List Instance) : Nat :=
  (Js.filter fun J => (memberPlace? w l J).isSome).length

theorem memC_take_succ {l : Nat} {Js : List Instance} {k : Nat} (hk : k < Js.length) :
    memC w l (Js.take (k + 1)) =
      memC w l (Js.take k) + if (memberPlace? w l Js[k]).isSome then 1 else 0 := by
  unfold memC
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append,
    List.length_append]
  split_ifs with h <;> simp [h]

theorem memC_take_le {l : Nat} {Js : List Instance} (k : Nat) :
    memC w l (Js.take k) ≤ memC w l Js := by
  unfold memC
  exact (List.IsPrefix.filter _ (List.take_prefix k Js)).length_le

/-- **The bound of the charge of `member_elements` at `π`** by the exact records of the operand:
the instances that have the member, `D` at most. -/
def MemDrLe (w : World) (π : Place) (D : Nat) : Prop :=
  ∀ e l a, projKind π.expr = some (e, l) → ARec.Rep w ⟨π.frame, e⟩ a →
    a.rep.parts.insts.Nodup → memC w l a.rep.parts.insts ≤ D

/-- **The places `member_elements` recalls or gives ids to at `π`**: the operand, and the member
places of the instances of every exact record of it. -/
def MemTouch (w : World) (π σ : Place) : Prop :=
  ∃ e l, projKind π.expr = some (e, l) ∧ (σ = ⟨π.frame, e⟩ ∨
    ∃ a, ARec.Rep w ⟨π.frame, e⟩ a ∧ ∃ J ∈ a.rep.parts.insts, memberPlace? w l J = some σ)

/-- The projection reads its operand first, then the member at the actual
instance, including when the membership test omits that member from the result. -/
theorem MemTouch.demands {A π σ} (reached : OutcomeReach.Reached w A π) (touch : MemTouch w π σ) :
    Demands w π σ := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨e,l,kind,kindSrc⟩ := touch
  obtain ⟨ds,ty,rfl⟩ : ∃ ds ty, x = .project e l ds ty := by
    cases x <;> simp_all [projKind]
  rcases kindSrc with rfl | ⟨a,exactRec,J,inst,member⟩
  · exact project_operand_demands reached
  · unfold memberPlace? memberOf? at member
    cases hd : w.ctx.prog.definitions[J.definition]? with
    | none => simp [hd] at member
    | some D =>
      cases hm : D.member l with
      | none => simp [hd,hm] at member
      | some m =>
        simp [hd,hm] at member
        subst σ
        let M : Memo := fun _ => some (.val (.inst J))
        refine readIf_demands reached (fun ⟨_,hk,_⟩ => by cases hk)
          (fun _ _ h => by simp [Expr.bodyOp?] at h) (fun _ => ⟨M,_,_,1,
            .project rfl hd hm rfl,rfl,?_⟩)
        intro i hi ρ o atI value
        have eq : i = 0 := by omega
        subst i
        cases atI
        cases value
        exact (exactRec.insts J).mpr inst

/-! ## The loop -/

/-- The invariant of the loop of `member_elements` in the ledger after `k` instances: the open run
at `π0` has made `u0 + memC` of the first `k` instances. -/
def MemInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 : Nat)
    (c : MemCtx) (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.Js.length ∧ CellsSmall hk ∧
    WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0 + memC w c.lab (c.Js.take k))]) Wk hk ps ∧
    FinRec nodes Wk hk ps c.lp c.a ∧
    ReadSlots nodes c.W1.ctx w wid c.T (fun σ => ∃ J ∈ c.Js, memberPlace? w c.lab J = some σ) c.ps1 ps ∧
    (∀ ρ, MemAt w c.Js c.lab c.rd k ρ → ∃ b, FinRec nodes Wk hk ps ρ b) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      MemAt w c.Js c.lab c.rd k ρ ∧ t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      MemAt w c.Js c.lab c.rd k ρ ∧ σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `member_elements` in the ledger. -/
def MemPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 : Nat)
    (c : MemCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  CellsSmall q.2.2.1 ∧ ∃ ps' u', u' ≤ u0 + memC w c.lab c.Js ∧
    ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u')]) q.2.1 q.2.2.1 ps' ∧
    FinRec nodes q.2.1 q.2.2.1 ps' c.lp c.a ∧
    ReadSlots nodes c.W1.ctx w wid c.T (fun σ => ∃ J ∈ c.Js, memberPlace? w c.lab J = some σ) c.ps1 ps' ∧
    (q.1 = .Ok () →
      (∀ ρ, MemAt w c.Js c.lab c.rd c.Js.length ρ → ∃ b, FinRec nodes q.2.1 q.2.2.1 ps' ρ b) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨ ∃ ρ,
        MemAt w c.Js c.lab c.rd c.Js.length ρ ∧ t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨ ∃ ρ,
        MemAt w c.Js c.lab c.rd c.Js.length ρ ∧
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e →
      (∃ E F, ThunksOf nodes q.2.2.1 q.2.2.2.elems E ∧ PlacesOf ps' q.2.2.2.families F) ∧
      ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      MemAt w c.Js c.lab c.rd c.Js.length σ)

/-- The post of a turn of the loop of `member_elements` in the ledger from `k` instances. -/
def MemTurnL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (π0 : Place) (u0 : Nat)
    (c : MemCtx) (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => MemPostL nodes P A N U heapB w wid rs π0 u0 c y
  | .cont x' => (∃ ps, MemInvL nodes P A N U heapB w wid rs π0 u0 c ps x'.1 x'.2.1 x'.2.2.1
      x'.2.2.2.val) ∧ c.Js.length - x'.2.2.2.val < c.Js.length - k

theorem memTurnL_cont_of {π0 : Place} {u0 : Nat} {c : MemCtx} {k : Nat}
    {W : eval.query.world.World} {h : eval.heap.Heap} {e : eval.query.world.Elems} {k' : Usize}
    (hk' : k'.val = k + 1) (hlt : k + 1 ≤ c.Js.length)
    (hi : ∃ ps, MemInvL nodes P A N U heapB w wid rs π0 u0 c ps W h e (k + 1)) :
    MemTurnL nodes P A N U heapB w wid rs π0 u0 c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, MemInvL nodes P A N U heapB w wid rs π0 u0 c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.Js.length - k'.val < c.Js.length - k
    omega

/-- The invariant after `k` instances at a world after it, but the ledger. -/
theorem memInvL_stable {π0 : Place} {u0 : Nat} {c : MemCtx} {ps : List Place}
    {Wk : eval.query.world.World} {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : MemInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : ReadStep P A N nodes w wid c.T Wk hk ps W' h' ps') :
    ReadStep P A N nodes w wid c.T c.W1 c.heap1 c.ps1 W' h' ps' ∧ FinRec nodes W' h' ps' c.lp c.a ∧
    (∀ ρ, MemAt w c.Js c.lab c.rd k ρ → ∃ b, FinRec nodes W' h' ps' ρ b) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      MemAt w c.Js c.lab c.rd k ρ ∧ t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      MemAt w c.Js c.lab c.rd k ρ ∧ σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, -, -, -, hFa, -, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS.toR (L := MemAt w c.Js c.lab c.rd k) hFin
  refine ⟨hSk.trans hS,
    (recOf_stable hS.keepsR hS.1.ext hS.1.pre hrk.table.2.1 hS.1.rep.table.2.1 hFa).1, hFin',
    ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (passAt_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => t ∈ x.elems) hrec').symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (passAt_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => σ ∈ x.families) hrec').symm

/-- A turn that adds no place, at a world after it with the charge of the first `k + 1`
instances. -/
theorem mem_skip_L {π0 : Place} {u0 : Nat} {c : MemCtx} {ps : List Place}
    {Wk : eval.query.world.World} {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : MemInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk hk ek k) (hkl : k < c.Js.length)
    {W' : eval.query.world.World} {h' : eval.heap.Heap} {ps' : List Place}
    (hS : ReadStep P A N nodes w wid c.T Wk hk ps W' h' ps') (hcs : CellsSmall h')
    (hl : WL nodes P A N U heapB w wid c.T (rs ++ [(π0, u0 + memC w c.lab (c.Js.take (k + 1)))])
      W' h' ps')
    (seen : ReadSlots nodes c.W1.ctx w wid c.T (fun σ => ∃ J ∈ c.Js, memberPlace? w c.lab J = some σ) c.ps1 ps')
    (hn : ∀ σ, memberPlace? w c.lab c.Js[k] = some σ → σ ∉ c.rd) :
    MemInvL nodes P A N U heapB w wid rs π0 u0 c ps' W' h' ek (k + 1) := by
  obtain ⟨hS2, hFa, hFin, hE, hF⟩ := memInvL_stable h hS
  have hiff := memAt_succ_same (w := w) (rd := c.rd) (l := c.lab) hkl hn
  refine ⟨hS2, hkl, hcs, hl, hFa, seen, fun σ hσ => hFin σ ((hiff σ).mp hσ), ?_, ?_⟩
  · exact thunksOf_iff hE fun t => or_congr Iff.rfl
      (exists_congr fun σ => and_congr (hiff σ).symm Iff.rfl)
  · exact placesOf_iff hF fun τ => or_congr Iff.rfl
      (exists_congr fun σ => and_congr (hiff σ).symm Iff.rfl)

/-- A turn of the loop of `member_elements` in the ledger. -/
theorem mem_body_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {ctx : eval.context.Ctx} (hc : WCtx nodes ctx w) {π0 : Place} {u0 : Nat} {c : MemCtx}
    {reads : eval.query.table.IdSet} (hP : PlacesOf c.ps1 reads (· ∈ c.rd))
    {lu : Usize} (hl : NatRep lu c.lab) {js : alloc.vec.Vec Usize}
    (hjs : List.Forall₂ (fun (x : Usize) J => InstanceRep nodes c.heap1 x.val J) js.val c.Js)
    (hU : ∀ J ∈ c.Js, ∀ σ, memberPlace? w c.lab J = some σ → σ ∈ U.places)
    (hD : u0 + memC w c.lab c.Js ≤ U.dr π0) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : MemInvL nodes P A N U heapB w wid rs π0 u0 c ps Wk hk ek k.val) :
    eval.query.world.World.member_elements_loop.body reads ctx.program.exprs.nodes
      ctx.program.exprs.slots ctx.program.definitions ctx.program.measures ctx.program.root
      ctx.annotations ctx.tables ctx.request lu js Wk hk ek k ⦃
        fun r => ElemBudget P A N (fun _ => MemberSelection ctx lu js (Wk,hk,ek,k)) ∧
          MemTurnL nodes P A N U heapB w wid rs π0 u0 c k.val r ⦄ := by
  have hSk := h.1
  have hkv := h.2.1
  have hcsk := h.2.2.1
  have hlk := h.2.2.2.1
  have hrk := hSk.1.rep
  have hwk := hSk.1.wf
  have hlen : js.val.length = c.Js.length := hjs.length_eq
  have hLk := wl_load hlk hwk hf
  unfold wlR at hLk
  have hctx : (⟨⟨⟨ctx.program.exprs.nodes, ctx.program.exprs.slots⟩, ctx.program.definitions,
      ctx.program.measures, ctx.program.root⟩, ctx.annotations, ctx.tables, ctx.request⟩ :
      eval.context.Ctx) = ctx := rfl
  unfold eval.query.world.World.member_elements_loop.body
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.Js.length := by scalar_tac
    have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
    have hkl' : k.val < js.val.length := by omega
    obtain ⟨u, hu⟩ : ∃ u, js.val[k.val]? = some u := ⟨_, List.getElem?_eq_getElem hkl'⟩
    have hJ1 : InstanceRep nodes c.heap1 u.val c.Js[k.val] := by
      have h1 := (List.forall₂_iff_get.mp hjs).2 k.val hkl' hkl
      have hu' : js.val[k.val] = u := (List.getElem?_eq_some_iff.mp hu).2
      simpa [hu'] using h1
    have hJ : InstanceRep nodes hk u.val c.Js[k.val] := heapExtends_instance hSk.1.ext hJ1
    have hmc := memC_take_succ (w := w) (l := c.lab) hkl
    have hmle := memC_take_le (w := w) (l := c.lab) (Js := c.Js) (k.val + 1)
    rw [vec_index_ok hu, bind_ok]
    step with with_call (gv_instance_definition hJ) as ⟨d,defn,hd⟩
    rw [hctx]
    step with with_call (given_member hc.agree.prog hc.agree.tables d lu) as ⟨o,member,ho⟩
    rw [hd.1, hl.1] at ho
    cases hm : memberOf? w c.Js[k.val] c.lab with
    | none =>
      have ho' : o = none := by
        unfold memberOf? at hm
        cases hD : w.ctx.prog.definitions[c.Js[k.val].definition]? with
        | none => rw [hD] at ho; exact ho
        | some D =>
          rw [hD] at ho hm
          simp only [Option.bind_some] at hm
          dsimp only at ho
          rw [hm] at ho
          exact ho
      subst ho'
      dsimp only
      step as ⟨k', hk'⟩
      have hn : ∀ σ, memberPlace? w c.lab c.Js[k.val] = some σ → σ ∉ c.rd := by
        intro σ hσ
        simp [memberPlace?, hm] at hσ
      have hmc' : memC w c.lab (c.Js.take (k.val + 1)) = memC w c.lab (c.Js.take k.val) := by
        rw [hmc]; simp [memberPlace?, hm]
      refine ⟨fun _ _ _ => .inr ⟨u,hu,d,defn,.inl member⟩,?_⟩
      exact memTurnL_cont_of hk' hkl ⟨ps, mem_skip_L h hkl (ReadStep.refl hwk hrk) hcsk
        (by rw [hmc']; exact hlk) h.2.2.2.2.2.1 hn⟩
    | some md =>
      obtain ⟨m, rfl, hmr⟩ : ∃ m, o = some m ∧ MemberRep ctx.program.exprs.nodes.val m md := by
        unfold memberOf? at hm
        cases hD : w.ctx.prog.definitions[c.Js[k.val].definition]? with
        | none => rw [hD] at hm; simp at hm
        | some D =>
          rw [hD] at ho hm
          simp only [Option.bind_some] at hm
          dsimp only at ho
          rw [hm] at ho
          exact ho
      rw [← hc.nodes] at hmr
      dsimp only
      have hσ : memberPlace? w c.lab c.Js[k.val] =
          some ⟨c.Js[k.val].frame c.lab, md.expr⟩ := by
        simp [memberPlace?, hm]
      have hmc' : memC w c.lab (c.Js.take (k.val + 1)) = memC w c.lab (c.Js.take k.val) + 1 := by
        rw [hmc]; simp [hσ]
      obtain ⟨fid, hk1, emk, hext1, hlen1, hwf1, hfr, hsm⟩ := gv_make_frame_small
        (Lemma.Machine.gvInternAt_of hwe) hwk (by omega) hJ (o := some lu) (ol := some c.lab) hl
      have emp : eval.cells.member_place hk u lu m.expr = ok (⟨fid, m.expr⟩, hk1) := by
        unfold eval.cells.member_place
        rw [emk, bind_ok]
        rfl
      rw [emp, bind_ok]
      have hpσ : PlaceRep nodes hk1 ⟨fid, m.expr⟩ ⟨c.Js[k.val].frame c.lab, md.expr⟩ :=
        ⟨hfr, hmr.2.2.2⟩
      obtain ⟨hS1, hl1⟩ := wl_grow hlk hext1 hwf1 hlen1 (c := 1) (by omega)
      refine spec_mono (P₀ := MemTurnL nodes P A N U heapB w wid rs π0 u0 c k.val) ?_
        fun _ post => ⟨fun plan _ _ => .inr ⟨u,hu,d,defn,.inr ⟨m,_,_,member,emp,
          Machine.GlobalBytes.memberPlaceWrite emp (givenCounts hf hl1 hwf1 plan).1⟩⟩,post⟩
      have hcs1 : CellsSmall hk1 := hsm hcsk
      have hUσ := hU _ (List.getElem_mem hkl) _ hσ
      have hL1 := wl_load hl1 hwf1 hf
      unfold wlR at hL1
      step with with_call (id_slots_L hf hwe hwf1 hl1 hpσ hUσ (by omega)) as
        ⟨pid, Wp, call, psp, change, hSp, hpid, hlp⟩
      have source : ∃ J ∈ c.Js, memberPlace? w c.lab J = some ⟨c.Js[k.val].frame c.lab, md.expr⟩ :=
        ⟨_,List.getElem_mem hkl,hσ⟩
      have seen := h.2.2.2.2.2.1.trans (hSk.ctx ▸
        ReadSlots.ofLookup (S := (fun σ => ∃ J ∈ c.Js, memberPlace? w c.lab J = some σ)) source hl1.rep hpσ call change hpid hlp.rep)
      have hS1p := hS1.trans hSp
      have hP' : PlacesOf psp reads (· ∈ c.rd) := placesOf_mono (hSk.trans hS1p).1.pre hP
      obtain ⟨xs, hxs, -, -⟩ := hP
      step with idSet_contains_spec hxs pid as ⟨b, hb⟩
      have hiff := read_id_iff hP' hSp.1.rep.table.2.1 hxs hpid
      by_cases hrd : (⟨c.Js[k.val].frame c.lab, md.expr⟩ : Place) ∈ c.rd
      · have hbt : b = true := by rw [hb]; exact decide_eq_true (hiff.mpr hrd)
        simp only [hbt, ↓reduceIte]
        step with recall_slots_L E h64 hf hwe hSp.1.wf hcs1 hlp hpσ hUσ hroom
          as ⟨r, W2, h2, hcs2, ps2, slots, hS2, hm2, hl2, hok2, herr2, hfo2⟩
        have seen2 := seen.trans ((hSk.trans hS1p).ctx ▸ slots.readSlots (S := (fun σ => ∃ J ∈ c.Js, memberPlace? w c.lab J = some σ))
          source hS2.ctx hS2.wf hl2.rep hl2.choose_spec.fams)
        have hS02 := hSk.trans (hS1p.trans hS2)
        have hmem : MemAt w c.Js c.lab c.rd c.Js.length ⟨c.Js[k.val].frame c.lab, md.expr⟩ := by
          refine ⟨c.Js[k.val], ?_, hσ, hrd⟩
          rw [List.take_length]
          exact List.getElem_mem hkl
        cases r with
        | Err e =>
          obtain ⟨rfl, hu2⟩ := herr2 _ rfl
          rw [branch_err', bind_ok]
          simp only [from_residual_err', bind_ok, spec_ok]
          refine ⟨hcs2, ps2, _, ?_, hS02, hl2, (memInvL_stable h (hS1p.trans hS2)).2.1, seen2,
            fun hc => by simp at hc, ?_⟩
          · omega
          intro e' he'
          have he : (⟨fid, m.expr⟩ : eval.outcome.Place) = e' := by simpa using he'
          subst he
          obtain ⟨-, -, -, els, fams⟩ := memInvL_stable h (hS1p.trans hS2)
          exact ⟨⟨_,_,els,fams⟩,_, heapExtends_place hS2.1.ext hpσ, hu2, hmem⟩
        | Ok val =>
          obtain ⟨a2, hra2, -, hF2⟩ := hok2 val rfl
          rw [branch_ok', bind_ok]
          obtain ⟨-, hFa2, hFin2, hE2, hFm2⟩ := memInvL_stable h (hS1p.trans hS2)
          have hR2 : recOf nodes W2 h2 ps2 ⟨c.Js[k.val].frame c.lab, md.expr⟩ = a2 :=
            recOf_eq hS2.1.rep.table.2.1 hF2
          have hL2 := wl_load hl2 hS2.1.wf hf
          unfold wlR at hL2
          step with elems_add_spec hE2 hFm2 hra2 (by omega) (by omega) as ⟨el2, hE3, hF3⟩
          step as ⟨k', hk'⟩
          refine memTurnL_cont_of hk' hkl ⟨ps2, hS02, hkl, hcs2, by rw [hmc']; exact hl2, hFa2, seen2,
            fun σ hσ' => ?_, ?_, ?_⟩
          · rcases (memAt_succ hkl σ).mp hσ' with hσ' | ⟨hσ', -⟩
            · exact hFin2 σ hσ'
            · rw [hσ] at hσ'
              cases hσ'
              exact ⟨a2, hF2⟩
          · refine thunksOf_iff hE3 fun t => ?_
            rw [or_assoc]
            refine or_congr Iff.rfl ?_
            constructor
            · rintro (⟨σ, hσ', ht⟩ | ht)
              · exact ⟨σ, (memAt_succ hkl σ).mpr (Or.inl hσ'), ht⟩
              · exact ⟨_, (memAt_succ hkl _).mpr (Or.inr ⟨hσ, hrd⟩), by rw [hR2]; exact ht⟩
            · rintro ⟨σ, hσ', ht⟩
              rcases (memAt_succ hkl σ).mp hσ' with hσ' | ⟨hσ', -⟩
              · exact Or.inl ⟨σ, hσ', ht⟩
              · rw [hσ] at hσ'
                cases hσ'
                rw [hR2] at ht
                exact Or.inr ht
          · refine placesOf_iff hF3 fun τ => ?_
            rw [or_assoc]
            refine or_congr Iff.rfl ?_
            constructor
            · rintro (⟨σ, hσ', ht⟩ | ht)
              · exact ⟨σ, (memAt_succ hkl σ).mpr (Or.inl hσ'), ht⟩
              · exact ⟨_, (memAt_succ hkl _).mpr (Or.inr ⟨hσ, hrd⟩), by rw [hR2]; exact ht⟩
            · rintro ⟨σ, hσ', ht⟩
              rcases (memAt_succ hkl σ).mp hσ' with hσ' | ⟨hσ', -⟩
              · exact Or.inl ⟨σ, hσ', ht⟩
              · rw [hσ] at hσ'
                cases hσ'
                rw [hR2] at ht
                exact Or.inr ht
      · have hbf : b = false := by rw [hb]; exact decide_eq_false (fun x => hrd (hiff.mp x))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        step as ⟨k', hk'⟩
        have hn : ∀ σ, memberPlace? w c.lab c.Js[k.val] = some σ → σ ∉ c.rd := by
          intro σ hσ'
          rw [hσ] at hσ'
          cases hσ'
          exact hrd
        exact memTurnL_cont_of hk' hkl ⟨psp, mem_skip_L h hkl hS1p hcs1
          (by rw [hmc']; exact hlp) seen hn⟩
  · simp only [spec_ok]
    have hke : k.val = c.Js.length := by scalar_tac
    obtain ⟨-, -, -, -, hFa, seen, hFin, hE, hF⟩ := h
    rw [hke] at hFin hE hF hlk
    rw [List.take_length] at hlk
    refine ⟨fun _ _ _ => .inl (by dsimp only; omega),?_⟩
    exact ⟨hcsk, ps, _, le_refl _, hSk, hlk, hFa, seen, fun _ => ⟨hFin, hE, hF⟩, fun e he => nomatch he⟩

/-- **The loop of `member_elements` in the ledger.** -/
theorem mem_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {ctx : eval.context.Ctx} (hc : WCtx nodes ctx w) {π0 : Place} {u0 : Nat} {c : MemCtx}
    {reads : eval.query.table.IdSet} (hP : PlacesOf c.ps1 reads (· ∈ c.rd))
    {lu : Usize} (hl : NatRep lu c.lab) {js : alloc.vec.Vec Usize}
    (hjs : List.Forall₂ (fun (x : Usize) J => InstanceRep nodes c.heap1 x.val J) js.val c.Js)
    (hU : ∀ J ∈ c.Js, ∀ σ, memberPlace? w c.lab J = some σ → σ ∈ U.places)
    (hD : u0 + memC w c.lab c.Js ≤ U.dr π0) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, MemInvL nodes P A N U heapB w wid rs π0 u0 c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    eval.query.world.World.member_elements_loop x.1 x.2.1 reads x.2.2.1 ctx.program.exprs.nodes
      ctx.program.exprs.slots ctx.program.definitions ctx.program.measures ctx.program.root
      ctx.annotations ctx.tables ctx.request lu js x.2.2.2 ⦃
        fun q => ElemBudget P A N (fun _ => Machine.History (memberElemStep ctx reads lu js)
          (fun z _ => MemberSelection ctx lu js z) x q) ∧ MemPostL nodes P A N U heapB w wid rs π0 u0 c q ⦄ := by
  unfold eval.query.world.World.member_elements_loop
  apply fundedLoop
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.Js.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, MemInvL nodes P A N U heapB w wid rs π0 u0 c ps q.1 q.2.1 q.2.2.1
      q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (mem_body_L E h64 hf hwe hc hP hl hjs hU hD hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-! ## `member_elements` -/

/-- **`member_elements` in the ledger** (`member_elements_R` without a bound on the load): at
`project e l ..`, the operand place finished; for every instance of its record, in order, the
member place made (one cell of the open run when the definition has the member), and when read,
recalled and finished, the elements and families of its record added (`memberSrc`); on `Err`, one
of these (`memberFin`), not finished. The run grows by at most `Dm` (`MemDrLe`). -/
theorem member_elements_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {π0 : Place} {u : Nat} (h : WL nodes P A N U heapB w wid T (rs ++ [(π0, u)]) W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    {reads : eval.query.table.IdSet} {rd : List Place} (hrd : PlacesOf ps reads (· ∈ rd))
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hU : ∀ σ, MemTouch w π σ → σ ∈ U.places) {Dm : Nat} (hDm : MemDrLe w π Dm)
    (hu : u + Dm ≤ U.dr π0) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.member_elements W heap p reads el ⦃ q =>
      ElemBudget P A N (fun C => MemberBuffers C W heap p reads el q) ∧
      ElemsPostL nodes P A N U heapB w
      wid T rs π0 u Dm W heap ps (fun R => memberFin w R π rd) (fun R => memberSrc w R π rd) E0 F0
      (fun R σ => σ ∈ memberFin w R π rd) q ∧ ∀ out, WorldRep nodes q.2.2.1 q.2.1 w wid out T →
        ReadSlots nodes W.ctx w wid T (MemTouch w π) ps out ⦄ := by
  have hN : W.ctx.program.exprs.nodes.val = nodes := hc.nodes.symm
  obtain ⟨n, hn, hcase⟩ := projNode_of_expr hp.2
  rcases hcase with ⟨hk, hb⟩ | ⟨e, l, j, u', hk, hb, he, hl⟩
  · rw [member_elements_none (hN ▸ hn) hb, spec_ok]
    refine ⟨fun _ _ _ => ⟨n,hN ▸ hn,by rw [hb]⟩,
      ⟨hcs, ps, u, by omega, ReadStep.refl hw h.rep, h, fun _ => ⟨?_, ?_, ?_⟩,
      fun e he => nomatch he⟩,fun out rep => ?_⟩
    · simp [memberFin_of_none hk]
    · exact thunksOf_iff hE fun t => by simp [memberSrc_of_none hk]
    · exact placesOf_iff hF fun σ => by simp [memberSrc_of_none hk]
    · obtain rfl := forall₂_placeRep_fun h.rep.table.1 rep.table.1
      exact fun _ mem => .inl mem
  · rw [member_elements_some (hN ▸ hn) hb]
    unfold memCore
    have hp1 : PlaceRep nodes heap { p with expr := j } ⟨π.frame, e⟩ := ⟨hp.1, he⟩
    step with with_call (rep_source_L E h64 hf hwe hw hcs h hp1 (hU _ ⟨e, l, hk, Or.inl rfl⟩) hroom)
      as ⟨r, W1, heap1,call,source, hcs1, ps1, slots, hS1, hm1, hl1, hok1, herr1, _⟩
    have fromOperand := slots.readSlots (S := MemTouch w π) ⟨e,l,hk,.inl rfl⟩
      hS1.ctx hS1.wf hl1.rep hl1.choose_spec.fams
    cases r with
    | Err e' =>
      obtain ⟨rfl, hu1⟩ := herr1 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨fun _ _ _ => ⟨n,hN ▸ hn,by rw [hb]; exact ⟨_,_,_,call,rfl⟩⟩,
        ⟨hcs1, ps1, u, by omega, hS1, hl1, fun hc => by simp at hc, fun e2 he2 => ?_⟩,?_⟩
      swap
      · intro out rep
        obtain rfl := forall₂_placeRep_fun hl1.rep.table.1 rep.table.1
        exact fromOperand
      have he' : { p with expr := j } = e2 := by simpa using he2
      subst he'
      refine ⟨⟨_,_,thunksOf_mono hS1.1.ext hE,placesOf_mono hS1.1.pre hF⟩,⟨π.frame, e⟩, heapExtends_place hS1.1.ext hp1, hu1, ?_⟩
      show _ ∈ memberFin w _ π rd
      rw [memberFin_of_kind hk]
      exact List.mem_cons_self
    | Ok val =>
      obtain ⟨a, hra, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      step with with_call (insts_of_spec hra) as ⟨js,copy,hjs, hjl⟩
      have hw1 : WfHeap nodes heap1 := hS1.1.wf
      have hr1 : WorldRep nodes heap1 W1 w wid ps1 T := hS1.1.rep
      have hex : ARec.Rep w ⟨π.frame, e⟩ a := finRec_exact hr1 hFa
      refine spec_mono (with_call (mem_loop_L (rs := rs) (π0 := π0) (u0 := u)
        (c := ⟨T, W1, heap1, ps1, 0, ⟨π.frame, e⟩, a, a.rep.parts.insts, l, rd, E0, F0⟩)
        E h64 hf hwe hc (placesOf_mono hS1.1.pre hrd) hl hjs
        (fun J hJ σ hσ => hU σ ⟨e, l, hk, Or.inr ⟨a, hex, J, hJ, hσ⟩⟩)
        ((Nat.add_le_add_left (hDm e l a hk hex (repRep_insts_nodup hw1 hra)) u).trans hu) hroom
        (W1, heap1, el, 0#usize) ⟨ps1, ReadStep.refl hw1 hr1, Nat.zero_le _, hcs1,
          by simpa [memC] using hl1, hFa, (fun _ m => .inl m), fun ρ hρ => ?_, ?_, ?_⟩)) ?_
      · obtain ⟨J, hJ, -⟩ := hρ
        simp at hJ
      · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
        simp [MemAt]
      · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
        simp [MemAt]
      · rintro q ⟨loopCall,history,hcs', ps', u', hu', hS, hl', hFa', pending, hok, herr⟩
        have hRa : recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, e⟩ = a :=
          recOf_eq hS.1.rep.table.2.1 hFa'
        have hsrc : ∀ σ, σ ∈ memberSrc w (recOf nodes q.2.1 q.2.2.1 ps') π rd ↔
            MemAt w a.rep.parts.insts l rd a.rep.parts.insts.length σ := by
          intro σ
          rw [memberSrc_of_kind hk, hRa]
          simp only [MemAt, List.take_length, List.mem_filter, List.mem_filterMap,
            decide_eq_true_eq]
          constructor
          · rintro ⟨⟨J, hJ, h1⟩, h2⟩
            exact ⟨J, hJ, h1, h2⟩
          · rintro ⟨J, hJ, h1, h2⟩
            exact ⟨⟨J, hJ, h1⟩, h2⟩
        have hfin := memberFin_of_kind (w := w) (R := recOf nodes q.2.1 q.2.2.1 ps') (rd := rd) hk
        have hDm' := hDm e l a hk hex (repRep_insts_nodup hw1 hra)
        refine ⟨fun plan B fund => ⟨n,hN ▸ hn,by
          rw [hb]
          obtain ⟨rc,recallCall,eq,child⟩ := source val rfl
          have cap := hjl.trans (givenCounts hf hl1 hw1 plan).1
          exact ⟨_,_,_,call,⟨call,rc,recallCall,eq,fund.copy (child plan)⟩,_,copy,
            fund.vec cap (by decide),loopCall,history plan B fund⟩⟩,
          ⟨hcs', ps', u', by dsimp only at hu'; omega, hS1.trans hS, hl', fun hq1 => ?_,
          fun e2 he2 => ?_⟩,?_⟩
        rotate_left 2
        · intro out rep
          obtain rfl := forall₂_placeRep_fun hl'.rep.table.1 rep.table.1
          exact fromOperand.trans (hS1.ctx ▸ pending.map fun σ atJ => ⟨e,l,hk,.inr ⟨a,hex,atJ⟩⟩)
        · obtain ⟨hFin, hE', hF'⟩ := hok hq1
          refine ⟨fun σ hσ => ?_, thunksOf_iff hE' fun t => ?_, placesOf_iff hF' fun σ => ?_⟩
          · change σ ∈ memberFin w (recOf nodes q.2.1 q.2.2.1 ps') π rd at hσ
            rw [hfin] at hσ
            rcases List.mem_cons.mp hσ with rfl | hσ
            · exact ⟨a, hFa'⟩
            · exact hFin σ ((hsrc σ).mp hσ)
          · exact or_congr Iff.rfl
              ⟨fun ⟨ρ, h1, h2⟩ => ⟨ρ, (hsrc ρ).mpr h1, h2⟩, fun ⟨ρ, h1, h2⟩ => ⟨ρ, (hsrc ρ).mp h1, h2⟩⟩
          · exact or_congr Iff.rfl
              ⟨fun ⟨ρ, h1, h2⟩ => ⟨ρ, (hsrc ρ).mpr h1, h2⟩, fun ⟨ρ, h1, h2⟩ => ⟨ρ, (hsrc ρ).mp h1, h2⟩⟩
        · obtain ⟨buffers,σ, h1, h2, h3⟩ := herr e2 he2
          refine ⟨buffers,σ, h1, h2, ?_⟩
          show σ ∈ memberFin w (recOf nodes q.2.1 q.2.2.1 ps') π rd
          rw [hfin]
          exact List.mem_cons_of_mem _ ((hsrc σ).mpr h3)

end Lemma.Link.QueryWorld
