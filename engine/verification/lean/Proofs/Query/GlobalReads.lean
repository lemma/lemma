module
public import Proofs.Query.GlobalDirect

public import Proofs.Query.GlobalWalk
public import Proofs.Query.GlobalSeed
public import Proofs.Sites.U15AppEntries
public import Proofs.Machine.Roots

/-! **The global reads of a member** (`World::global_reads`, `world.rs`): the places of the global
walk of its units (`unit_places`), kept for the next call (`keep_globals`). They are the places of
`GlobalRead`: the walk that `global_walk` makes is one of `WalkOk` (`WalkInv.ok`), so `walk_exact`
says what it reads. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Globals

open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.Closure Lemma.Ir.Hnf
open Lemma.Link.RoomUnit (vals3 EdgeOk site_edges_spec)
open Lemma.Link.QueryWorld (NUGate nameable_units_spec openUnits_iff gate_of_units units_def_lt
  mem_nameableUnits_def LeadsE UnitDef mark_units_spec leads_to_spec)

variable {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place}

/-! ## What leads to a unit -/

/-- **The marks of `leads_to` on the units of `nameable_units`** are `LeadsTo`. -/
theorem leads_iff (c : Ctx) {d l : Nat} {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk c.prog c.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge c.prog c.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)} (hu : UnitsOk c d l units) {T : Nat → Prop}
    (hT : ∀ f, T f ↔ UnitDef units f) (f : Nat) :
    LeadsE edges T f ↔ LeadsTo (c.widening c.ann) d l f := by
  have hU : ∀ dd, T dd ↔ OpenUnits c d l dd := by
    intro dd
    rw [hT, openUnits_iff, ← hu]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨vals3 x, List.mem_map_of_mem hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact ⟨x, hx, rfl⟩
  constructor
  · intro h
    induction h with
    | here h => exact .here ((hU _).mp h)
    | edge he _ ih =>
      obtain ⟨v, hv, x, hx, rfl⟩ := he
      rcases hok _ v hv x hx with ⟨nm, h1, l, args, h2⟩ | ⟨lab, D, m, h1, hD, hm, hg, ht⟩
      · exact .edge (s := .application nm.val) (Or.inl ⟨nm.val, l, args, rfl, h2⟩) ih
      · exact .edge (s := .label lab.val) (Or.inr ⟨lab.val, D, m, rfl, hD, hm, hg, ht⟩) ih
  · intro h
    induction h with
    | here h => exact .here ((hU _).mpr h)
    | @edge d0 f0 s0 he _ ih =>
      refine .edge (hall _ _ ?_) ih
      rcases he with ⟨n, l, args, -, h⟩ | ⟨l, D, m, -, hD, hm, hg, ht⟩
      · exact Or.inl ⟨n, l, args, h⟩
      · exact Or.inr ⟨D, l, m, hD, hm, hg, ht⟩

/-! ## The walk reads the global reads -/

/-- The steps of a walk: from the instance at `k` to the one at `x`, reading `ρ`. -/
def StepsOf (ps : List Place) (steps : List StepE) (k x : Nat) (ρ : Place) : Prop :=
  ∃ e ∈ steps, e.1.val = k ∧ e.2.1.val = x ∧ Reads ps e.2.2 ρ

/-- **A walk with every instance done** is one of `WalkOk`. -/
theorem WalkInv.ok {d l : Nat} {gw : eval.query.world.GlobalWalk}
    (V : WalkInv nodes c d l heap ps gw gw.insts.val.length) :
    ∃ Is : List Instance, WalkOk (c.widening c.ann) d l Is (StepsOf ps gw.steps.val) ∧
      (∀ (k : Nat) s, gw.own.val[k]? = some s →
        ∃ I, Is[k]? = some I ∧ PlacesOf ps s (Own (c.widening c.ann) d l I)) ∧
      ∀ (k : Nat) I, Is[k]? = some I → ∃ s, gw.own.val[k]? = some s := by
  have hex : ∀ x : Usize, ∃ I, x ∈ gw.insts.val → (∃ κ rs, AInstanceAt (c.widening c.ann) κ I rs) ∧
      InstanceRep nodes heap x.val I := by
    intro x
    by_cases hx : x ∈ gw.insts.val
    · obtain ⟨κ, I, rs, h1, h2⟩ := V.insts x hx
      exact ⟨I, fun _ => ⟨⟨κ, rs, h1⟩, h2⟩⟩
    · exact ⟨.mk c.prog.root [] [], fun h => absurd h hx⟩
  choose g hg using hex
  have hget : ∀ {k : Nat} {x : Usize} {I : Instance}, gw.insts.val[k]? = some x →
      InstanceRep nodes heap x.val I → (gw.insts.val.map g)[k]? = some I := by
    intro k x I hk hI
    rw [List.getElem?_map, hk, Option.map_some,
      Lists.instanceFun (hg x (List.mem_of_getElem? hk)).2 _ hI]
  have hback : ∀ {k : Nat} {I : Instance}, (gw.insts.val.map g)[k]? = some I →
      ∃ x, gw.insts.val[k]? = some x ∧ InstanceRep nodes heap x.val I ∧
        ∃ κ rs, AInstanceAt (c.widening c.ann) κ I rs := by
    intro k I hk
    rw [List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    have := hg x (List.mem_of_getElem? hx)
    exact ⟨x, hx, this.2, this.1⟩
  refine ⟨gw.insts.val.map g, ⟨?_, fun k I hk => ?_, ?_, ?_⟩, fun k s hk => ?_, fun k I hk => ?_⟩
  · obtain ⟨x, h1, h2⟩ := V.root
    exact hget h1 h2
  · obtain ⟨_, -, -, h⟩ := hback hk
    exact h
  · rintro _ _ ρ ⟨e, he, rfl, rfl, hρ⟩
    obtain ⟨x, y, I, J, ρ', h1, h2, h3, h4, h5, h6⟩ := V.sound e he
    obtain rfl := (h6.reads ρ).mp hρ
    exact ⟨I, J, hget h1 h3, hget h2 h4, h5⟩
  · intro k I J ρ hk hC
    obtain ⟨x, h1, h2, -⟩ := hback hk
    obtain ⟨e, he, h3, h4, y, h5, h6⟩ :=
      V.complete k x I J ρ (List.getElem?_eq_some_iff.mp h1).1 h1 h2 hC
    exact ⟨e.2.1.val, ⟨e, he, h3, rfl, (h4.reads ρ).mpr rfl⟩, hget h5 h6⟩
  · obtain ⟨x, I, h1, h2, h3⟩ := V.own k s hk
    exact ⟨I, hget h1 h2, h3⟩
  · obtain ⟨x, h1, -⟩ := hback hk
    have := (List.getElem?_eq_some_iff.mp h1).1
    exact ⟨_, List.getElem?_eq_getElem (by rw [V.done]; exact this)⟩

/-- The marks of the Rust are the instances on a way to one with an own place. -/
theorem marked_iff {w : World} {d l : Nat} {Is : List Instance} {steps : List StepE}
    (hsteps : ∀ e ∈ steps, ∃ ρ, Reads ps e.2.2 ρ)
    {U : Nat → Prop} (hU : ∀ k, U k ↔ ∃ I σ, Is[k]? = some I ∧ Own w d l I σ) (k : Nat) :
    Marked steps U k ↔ Wants w d l Is (StepsOf ps steps) k := by
  constructor
  · intro h
    induction h with
    | own h =>
      obtain ⟨I, σ, h1, h2⟩ := (hU _).mp h
      exact .own h1 h2
    | step he _ ih =>
      obtain ⟨ρ, hρ⟩ := hsteps _ he
      exact .step ⟨_, he, rfl, rfl, hρ⟩ ih
  · intro h
    induction h with
    | own h1 h2 => exact .own ((hU _).mpr ⟨_, _, h1, h2⟩)
    | step he _ ih =>
      obtain ⟨e, he, rfl, rfl, -⟩ := he
      exact .step he ih

/-- The marks of the definitions that lead to a unit (`unit_places`). -/
theorem unit_leads (hS : Setup c c.ann) (hrep : c.Fits) (hctx : CtxRep W.ctx heap c)
    (hwc : WfCtx W.ctx heap) {d l : Nat} {units : Slice (Usize × Usize × Usize)}
    (hu : UnitsOk c d l units.val) :
    ∃ edges t0 t1 leads, eval.query.graph.site_edges W.ctx = .ok edges ∧
      alloc.vec.from_elem core.clone.CloneBool false (alloc.vec.Vec.len W.ctx.program.definitions) = .ok t0 ∧
      eval.query.graph.mark_units t0.slice units = .ok t1.slice ∧
      eval.query.graph.leads_to (alloc.vec.Vec.deref edges) t1 = .ok leads ∧
      LeadsOk c d l (alloc.vec.Vec.deref leads).val := by
  have hbig := usize_big
  have hacc : Accepted c.prog c.ann := hS.planned.toAccepted
  have hV := RoomUnit.vEnv_of_rep hctx hwc hrep hS.planned.hshaped
  have hdl : W.ctx.program.definitions.val.length = c.prog.definitions.length :=
    hV.prog.1.length_eq
  obtain ⟨edges, e1, hel, hok, hall, -, -⟩ := spec_imp_exists (site_edges_spec W.ctx c.prog c.ann
    hV.tables hV.prog hV.app (by have := hV.room; omega))
  obtain ⟨t0, e2, ht0, -⟩ := spec_imp_exists (alloc.vec.from_elem_spec core.clone.CloneBool false
    (alloc.vec.Vec.len W.ctx.program.definitions) (by rfl))
  have ht0l : t0.val.length = c.prog.definitions.length := by rw [ht0]; simp [hdl]
  have hts : t0.slice.val = t0.val := rfl
  have hmu : ∀ x ∈ units.val, x.1.val < t0.slice.val.length := by
    intro x hx
    rw [hts, ht0l]
    have hmem : vals3 x ∈ nameableUnits c.prog c.ann d l := by
      rw [← hu]; exact List.mem_map_of_mem hx
    obtain ⟨D, hD, -⟩ := mem_nameableUnits_def hmem
    exact (List.getElem?_eq_some_iff.mp hD).1
  have hmt : ∀ dd b, t0.slice.val[dd]? = some b → (b = true ↔ (fun _ : Nat => False) dd) := by
    intro dd b hb
    rw [hts, ht0] at hb
    have := List.eq_of_mem_replicate (List.mem_of_getElem? hb)
    simp [this]
  obtain ⟨s1, e3, ht1l, ht1⟩ := spec_imp_exists (mark_units_spec t0.slice units (fun _ => False) hmu hmt)
  rw [hts] at ht1l
  obtain ⟨t1, rfl⟩ : ∃ t1 : alloc.vec.Vec Bool, s1 = t1.slice := ⟨⟨s1⟩, rfl⟩
  change t1.val.length = t0.val.length at ht1l
  have hdve : (alloc.vec.Vec.deref edges).val = edges.val := by simp [alloc.vec.Vec.deref]
  have hmk : ∀ (dd : Nat) v, (alloc.vec.Vec.deref edges).val[dd]? = some v → ∀ x ∈ v.val,
      x.2.val < (alloc.vec.Vec.deref edges).val.length := by
    rw [hdve]
    intro dd v hv x hx
    rw [hel]
    rcases hok dd v hv x hx with ⟨nm, -, la, args, h2⟩ | ⟨lab, D, m, -, hD, hm, hgv, ht⟩
    · exact siteEdge_lt hacc (Or.inl ⟨nm.val, la, args, rfl, h2⟩)
    · exact siteEdge_lt hacc (Or.inr ⟨lab.val, D, m, rfl, hD, hm, hgv, ht⟩)
  obtain ⟨leads, e4, hll, hleads⟩ := spec_imp_exists (leads_to_spec (alloc.vec.Vec.deref edges) t1
    (by rw [hdve, ht1l, ht0l, hel]) hmk)
  rw [hdve] at hll hleads
  have hdvl : (alloc.vec.Vec.deref leads).val = leads.val := by simp [alloc.vec.Vec.deref]
  have hL : LeadsOk c d l (alloc.vec.Vec.deref leads).val := by
    rw [hdvl]
    refine ⟨hll.trans hel, fun f hf => ?_⟩
    obtain ⟨b, hb⟩ : ∃ b, leads.val[f]? = some b :=
      ⟨_, List.getElem?_eq_getElem (by rw [hll, hel]; exact hf)⟩
    have h1 := hleads f b hb
    rw [leads_iff c hok hall hu (T := fun j => t1.val[j]? = some true) (fun j => ?_) f] at h1
    · rw [hb, ← h1, Option.some.injEq]
    · constructor
      · intro h
        simpa using (ht1 j true h).mp rfl
      · intro h
        have hj : j < t1.val.length := by
          rw [ht1l, ht0l]
          obtain ⟨x, hx, rfl⟩ := h
          have hmem : vals3 x ∈ nameableUnits c.prog c.ann d l := by
            rw [← hu]; exact List.mem_map_of_mem hx
          obtain ⟨D, hD, -⟩ := mem_nameableUnits_def hmem
          exact (List.getElem?_eq_some_iff.mp hD).1
        have h2 := (ht1 j _ (List.getElem?_eq_getElem hj)).mpr (Or.inr h)
        rw [List.getElem?_eq_getElem hj, h2]
  exact ⟨edges, t0, t1, leads, e1, e2, e3, e4, hL⟩

/-- **`World::unit_places`** of the units of a member, when it has any: the places of
`GlobalRead`, or a stop for the indices. -/
theorem unit_places_spec (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {id : Usize} {π : Place} {pi : eval.outcome.Place} (hπ : ps[id.val]? = some π)
    (hpi : PlaceRep nodes heap pi π) (hg : GoodP (c.widening c.ann) c.ann π)
    (hnl : ¬ LeafW (c.widening c.ann) π) {d l : Nat}
    {units : Slice (Usize × Usize × Usize)} (hu : UnitsOk c d l units.val)
    (hgate : Closure.Gate c d l) :
    WorldStorage.unitPlaces W heap units ⦃ r => match r.1 with
      | .Ok s => ∃ ps', WorldRep nodes c (wide c) r.2.1 r.2.2 ps' ∧ HStep nodes W heap ps r.2.1 r.2.2 ps' ∧
          PlacesOf ps' s (GlobalRead (c.widening c.ann) d l)
      | .Err s => s = .Index ⦄ := by
  have hbig := usize_big
  have hacc : Accepted c.prog c.ann := hS.planned.toAccepted
  have hctx : CtxRep W.ctx heap c := hW.ctx
  have hV := RoomUnit.vEnv_of_rep hctx hW.wfCtx hrep hS.planned.hshaped
  have hwe : WfExprs nodes := by rw [← hW.nodesEq]; exact hW.wfCtx.1.1
  have hdl : W.ctx.program.definitions.val.length = c.prog.definitions.length :=
    hV.prog.1.length_eq
  unfold WorldStorage.unitPlaces
  obtain ⟨edges, t0, t1, leads, e1, e2, e3, e4, hL⟩ := unit_leads hS hrep hctx hW.wfCtx hu
  simp only [eval.query.world.World.try_unit_places,Lemma_irEvalQueryGraphUnitSites.unit_sites,
    e1,e2,Std.bind_assoc,uncurry,bind_ok,QueryWorld.branch_ok',alloc.vec.Vec.deref_mut,lift,e3]
  rw [show ({ slice := t1.slice } : alloc.vec.Vec Bool) = t1 from rfl, e4, bind_ok]
  refine spec_bind (Machine.room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WorldId.from_err, uncurry,spec_ok]
    exact hr0.1
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hcl : heap.cells.val.length ≤ heapRoom := by simpa using hr0
  have hrootn : NatRep W.ctx.program.root c.prog.root := hV.prog.2.2
  obtain ⟨root, heap1, hmk, hext, hlen1, hwf1, hrootr, hsm⟩ := Machine.make_instance_small
    (Machine.gvInternAt_of hwe) hwf (by omega) hW.small hrootn (.nil hwf.1 : PathRep heap (0#usize).val [])
  simp only [Lemma_irEvalStepsApplicationBuffer.instance,hmk,uncurry,bind_ok,
    Lemma_irEvalTableIndexBuffer.index,Lemma_irPlanTypingSlot.store,Lemma_irEvalTableIndexBuffer.remember,
    Std.bind_assoc]
  have hW1 := WorldMono.worldRep_mono hW hext hwf1 hsm
  refine spec_bind new_spec ?_
  rintro kt ⟨hkte, hktw⟩
  obtain ⟨v, hv, hvv⟩ := Lemma.Link.gv_push_ok (alloc.vec.Vec.new Usize) root (by simp [alloc.vec.Vec.new]; omega)
  have hvv' : v.val = [root] := by rw [hvv]; simp [alloc.vec.Vec.new]
  simp only [hv,bind_ok]
  have hix0 : Indexed kt [] := ⟨hktw, by simp [hkte], by simp [hkte]⟩
  refine spec_bind (hix0.insert root 0#usize (by simp) (by simp; omega) (by simp)) ?_
  rintro ⟨_, kt1⟩ hix1
  dsimp only at hix1
  refine spec_bind (global_walk_spec hS hrep hδ hW1 hkind hwf1 hπ (heapExtends_place hext hpi) hg hnl
    hu hL ?_) ?_
  · exact Execution.root_queue hix1 hvv' hrootr
  rintro ⟨r, W2, heap2, gw, ⟨⟩⟩ hr
  cases r with
  | Err s =>
    simp only [bind_ok, WorldId.from_err, uncurry,spec_ok]
    exact hr
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps2, hW2, hst2, V⟩ := hr
  dsimp only at hW2 hst2 V
  obtain ⟨Is, hwalk, hown, hownl⟩ := V.ok
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok]
  refine spec_bind idSet_new_spec ?_
  intro s0 hs0
  have hdvo : (alloc.vec.Vec.deref gw.own).val = gw.own.val := by simp [alloc.vec.Vec.deref]
  have hdvs : (alloc.vec.Vec.deref gw.steps).val = gw.steps.val := by simp [alloc.vec.Vec.deref]
  refine spec_bind (own_reads_spec hW2.placesRoom (alloc.vec.Vec.deref gw.own) (fun s hs => ?_)
    (PlacesOf.empty hs0)) ?_
  · rw [hdvo] at hs
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
    obtain ⟨_, -, h⟩ := hown k s hk
    exact ⟨_, h⟩
  rintro ⟨r1, out1, ⟨⟩⟩ ⟨marks,eq,hml,hmarks,hout1⟩
  dsimp only at eq hml hmarks hout1
  subst r1
  rw [hdvo] at hml hmarks hout1
  simp only [uncurry,bind_ok,Std.bind_assoc]
  have hsl : marks.slice.val = marks.val := rfl
  have hsteps : ∀ e ∈ gw.steps.val, e.1.val < marks.val.length ∧ e.2.1.val < marks.val.length ∧
      ∃ ρ, PlacesOf ps2 e.2.2 (· = ρ) := by
    intro e he
    obtain ⟨x, y, I, J, ρ, h1, h2, -, -, -, h6⟩ := V.sound e he
    rw [hml, V.done]
    exact ⟨(List.getElem?_eq_some_iff.mp h1).1, (List.getElem?_eq_some_iff.mp h2).1, ρ, h6⟩
  refine spec_bind (want_parents_spec (alloc.vec.Vec.deref gw.steps) marks.slice (by
    rw [hdvs, hsl]
    exact fun e he => ⟨(hsteps e he).1, (hsteps e he).2.1⟩)) ?_
  rintro wanted ⟨hwl, hwanted⟩
  rw [hsl] at hwl hwanted
  rw [hdvs] at hwanted
  have hsl2 : (alloc.vec.Vec.deref { slice := wanted }).val = wanted.val := by
    simp [alloc.vec.Vec.deref]
    rfl
  refine spec_bind (step_reads_spec hW2.placesRoom (alloc.vec.Vec.deref gw.steps)
    (by rw [hdvs]; exact fun e he => ⟨_, (hsteps e he).2.2.choose_spec⟩) _
    (by rw [hdvs, hsl2, hwl]; exact fun e he => (hsteps e he).2.1) hout1) ?_
  rintro ⟨r2,out2,⟨⟩⟩ ⟨eq,hout2⟩
  dsimp only at eq hout2
  subst r2
  rw [hdvs,hsl2] at hout2
  simp only [uncurry,bind_ok,spec_ok]
  have hU : ∀ k : Nat, marks.val[k]? = some true ↔
      ∃ I σ, Is[k]? = some I ∧ Own (c.widening c.ann) d l I σ := by
    intro k
    constructor
    · intro hk
      have hlt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hml] at hlt
      have hs := List.getElem?_eq_getElem hlt
      obtain ⟨σ, hσ⟩ := (hmarks k _ hs).mp hk
      obtain ⟨I, hI, hp⟩ := hown k _ hs
      exact ⟨I, σ, hI, (hp.reads σ).mp hσ⟩
    · rintro ⟨I, σ, hI, hσ⟩
      obtain ⟨s, hs⟩ := hownl k I hI
      obtain ⟨I', hI', hp⟩ := hown k s hs
      rw [hI] at hI'
      cases hI'
      exact (hmarks k s hs).mpr ⟨σ, (hp.reads σ).mpr hσ⟩
  have hM := marked_iff (w := c.widening c.ann) (d := d) (l := l) (Is := Is) (ps := ps2)
    (steps := gw.steps.val) (fun e he => by
    obtain ⟨ρ, h⟩ := (hsteps e he).2.2
    exact ⟨ρ, (h.reads ρ).mpr rfl⟩) hU
  refine ⟨ps2, hW2, ⟨heapExtends_trans hext hst2.heap, hst2.wf, hst2.ctx, hst2.kind, hst2.places,
    hst2.ways, hst2.finished⟩, hout2.congr fun σ => ?_⟩
  rw [walk_exact (planned_of hS) hS.intake hgate hwalk, false_or]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨k, I, hI, hσ⟩
      obtain ⟨s, hs⟩ := hownl k I hI
      obtain ⟨I', hI', hp⟩ := hown k s hs
      rw [hI] at hI'
      cases hI'
      exact ⟨s, List.mem_of_getElem? hs, (hp.reads σ).mpr hσ⟩
    · rintro ⟨s, hs, hσ⟩
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
      obtain ⟨I, hI, hp⟩ := hown k s hk
      exact ⟨k, I, hI, (hp.reads σ).mp hσ⟩
  · constructor
    · rintro ⟨_, _, ⟨e, he, rfl, rfl, hσ⟩, hw⟩
      exact ⟨e, he, (hwanted _).mpr ((hM _).mpr hw), hσ⟩
    · rintro ⟨e, he, hw, hσ⟩
      exact ⟨_, _, ⟨e, he, rfl, rfl, hσ⟩, (hM _).mp ((hwanted _).mp hw)⟩

/-! ## The global reads kept -/

/-- **`World::keep_globals`** of the places of `GlobalRead`. -/
theorem keep_globals_spec (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening)
    (d l : Usize) {out : eval.query.table.IdSet}
    (ho : PlacesOf ps out (GlobalRead (c.widening c.ann) d.val l.val)) :
    WorldStorage.keepGlobals W d l out ⦃ r => match r.1 with
      | .Ok _ => ∃ g s, r.2 = { W with globals := g, global_sets := s } ∧
          WorldRep nodes c (wide c) r.2 heap ps
      | .Err s => s = .Index ⦄ := by
  have hbig := usize_big
  unfold WorldStorage.keepGlobals eval.query.world.World.try_keep_globals
  simp only [Std.bind_assoc]
  refine spec_bind (Machine.room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,uncurry, WorldId.from_err, spec_ok]
    exact hr0.1
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hgl : W.global_sets.val.length ≤ heapRoom := by simpa using hr0
  obtain ⟨⟨hgw, hge⟩, hgs⟩ := hW.globals hkind
  simp only [Lemma_irEvalTableIndexBuffer.remember,Std.bind_assoc]
  refine spec_bind (insert_spec' W.globals (d, l, 0#usize) _ hgw (fun _ => by omega)) ?_
  rintro ⟨b, t⟩ ⟨hins, htw⟩
  dsimp only at htw
  simp only [uncurry,bind_ok]
  simp only [WorldStorage.try_copy_eq,Std.bind_assoc]
  refine spec_bind (ho.copy hW.placesRoom) ?_
  intro o1 ho1
  obtain ⟨v, hv, hvv⟩ := Lemma.Link.gv_push_ok W.global_sets o1 (by omega)
  simp only [uncurry,bind_ok,
    Lemma_irPlanTypingSlot.store,hv,spec_ok]
  refine ⟨t, v, rfl, { hW with globals := fun _ => ⟨⟨htw, ?_⟩, fun d' l' k hk => ?_⟩ }⟩
  · rw [hvv, List.length_append, List.length_singleton]
    rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩ <;> rw [he] <;> simp <;> omega
  · dsimp only at hk ⊢
    have h0 := keyGet_inserted hins d' l' 0
    rw [hk] at h0
    cases hold : keyGet W.globals d' l' 0 with
    | some k' =>
      rw [hold, Option.some_or, Option.some.injEq] at h0
      subst h0
      obtain ⟨s, xs, h1, h2⟩ := hgs d' l' k hold
      exact ⟨s, xs, by rw [hvv]; exact QueryWays.pre_get (List.prefix_append _ _) h1, h2⟩
    | none =>
      rw [hold, Option.none_or] at h0
      split_ifs at h0 with hkey
      obtain ⟨h1, h2, -⟩ := hkey
      dsimp only at h1 h2
      subst h1 h2
      simp only [Option.some.injEq, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h0
      obtain ⟨xs, h3, h4, h5⟩ := ho1
      exact ⟨o1, xs, by rw [hvv, h0]; simp, h3, h4, fun ρ => (h5 ρ).symm⟩

/-- A member that names no unit has no global read. -/
theorem no_global {d l : Nat} {units : alloc.vec.Vec (Usize × Usize × Usize)}
    (hr : units.val.map vals3 = if NUGate c.prog c.ann d l then nameableUnits c.prog c.ann d l else [])
    (hne : units.val = []) (ρ : Place) : ¬ GlobalRead (c.widening c.ann) d l ρ := by
  rintro ⟨D, m, rv, f, rs, hD, hmm, hsh, hn, -⟩
  obtain ⟨hgate, dd, -, hmem⟩ := Named.units (w := c.widening c.ann) ⟨D, m, rv, hD, hmm, hsh, hn⟩
  rw [hne] at hr
  rw [ite_eq_left (show NUGate c.prog c.ann d l from hgate)] at hr
  have hmem' : (dd, f.2.1, f.2.2.1) ∈ nameableUnits c.prog c.ann d l := hmem
  rw [← hr] at hmem'
  simp at hmem'

/-- The units that `nameable_units` gives, when it gives some. -/
theorem units_gate {d l : Nat} {units : alloc.vec.Vec (Usize × Usize × Usize)}
    (hr : units.val.map vals3 = if NUGate c.prog c.ann d l then nameableUnits c.prog c.ann d l else [])
    (hne : units.val ≠ []) : NUGate c.prog c.ann d l ∧ UnitsOk c d l (alloc.vec.Vec.deref units).val ∧
      Closure.Gate c d l := by
  have hgate : NUGate c.prog c.ann d l := by
    by_contra h
    rw [ite_eq_right h] at hr
    exact hne (List.map_eq_nil_iff.mp hr)
  rw [ite_eq_left hgate] at hr
  have hdv : (alloc.vec.Vec.deref units).val = units.val := by simp [alloc.vec.Vec.deref]
  exact ⟨hgate, by rw [hdv]; exact hr, gate_of_units c _ _ hgate (by rw [← hr]; simpa using hne)⟩

/-- A member with units is no list of rows. -/
theorem gate_no_leaf {d l : Nat} (hgate : NUGate c.prog c.ann d l) {Φ : Frame} {fb : Option Expr}
    (hd : Φ.instance.definition = d) : ¬ LeafW (c.widening c.ann) ⟨Φ, .given l fb⟩ := by
  obtain ⟨D, m, dim, hD, hmm, hdim, -⟩ := hgate
  rintro (⟨f, n, args, h⟩ | ⟨l', fb', D', m', dd, he, -, hD', hmm', ht, -⟩)
  · cases h
  · cases he
    rw [show (c.widening c.ann).ctx.prog.definitions[Φ.instance.definition]? = some D by
      rw [hd]; exact hD] at hD'
    cases hD'
    rw [hmm] at hmm'
    cases hmm'
    rcases ht with ht | ht <;> rw [ht] at hdim <;> simp [amountDim, amountElemDim] at hdim

/-- **`World::global_reads`** of the member `l` of the definition `d`, with a good place of the table
that is no leaf: the places of `GlobalRead`, or a stop for the indices. -/
theorem global_reads_at_spec (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {i : Nat} {Φ : Frame} {d l : Usize} {fb : Option Expr}
    (hπ : ps[i]? = some ⟨Φ, .given l.val fb⟩)
    (hg : GoodP (c.widening c.ann) c.ann ⟨Φ, .given l.val fb⟩)
    (hd : Φ.instance.definition = d.val)
    (hm : ∃ D m, c.prog.definitions[d.val]? = some D ∧ D.member l.val = some m) :
    eval.query.world.World.global_reads W heap d l ⦃ r => match r.1 with
      | .Ok s => ∃ ps', WorldRep nodes c (wide c) r.2.1 r.2.2 ps' ∧ HStep nodes W heap ps r.2.1 r.2.2 ps' ∧
          PlacesOf ps' s (GlobalRead (c.widening c.ann) d.val l.val)
      | .Err s => s = .Index ⦄ := by
  have hctx : CtxRep W.ctx heap c := hW.ctx
  have hV := RoomUnit.vEnv_of_rep hctx hW.wfCtx hrep hS.planned.hshaped
  have hrefl : HStep nodes W heap ps W heap ps := ⟨heapExtends_refl _, hwf, rfl, rfl,
    List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩
  unfold eval.query.world.World.global_reads eval.query.world.World.try_global_reads
  simp only [Std.bind_assoc, WorldStorage.direct_nameable,
    WorldStorage.direct_unit_places, WorldStorage.direct_keep_globals, WorldStorage.try_copy_eq,
    QueryTable.direct_new_ids, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (get_spec W.globals (d, l, 0#usize) (hW.globals hkind).1.1) ?_
  intro o ho
  cases o with
  | some k =>
    simp only
    obtain ⟨s, xs, h1, h2, h3, h4⟩ := (hW.globals hkind).2 d.val l.val k.val (by simpa using ho.symm)
    have hs : PlacesOf ps s (GlobalRead (c.widening c.ann) d.val l.val) :=
      ⟨xs, h2, h3, fun ρ => (h4 ρ).symm⟩
    simp only [HeapSpec.vec_index_ok h1, bind_ok, Std.bind_assoc, uncurry]
    refine spec_bind (hs.copy hW.placesRoom) ?_
    intro s1 hs1
    rw [spec_ok]
    exact ⟨ps, hW, hrefl, hs1⟩
  | none =>
  simp only [Std.bind_assoc]
  refine spec_bind (nameable_units_spec hV d l hm) ?_
  intro r hr
  cases r with
  | Err s =>
    simp only [bind_ok, WorldId.from_err]
    simpa [Lemma.Link.QueryHnf.IndexOr] using hr
  | Ok units =>
  simp only [bind_ok]
  replace hr : units.val.map vals3 = if NUGate c.prog c.ann d.val l.val then
    nameableUnits c.prog c.ann d.val l.val else [] := hr
  by_cases hne : units.val = []
  · have hemp : alloc.vec.Vec.is_empty units = ok true := by simp [alloc.vec.Vec.is_empty, hne]
    simp only [hemp, bind_ok, ↓reduceIte, Std.bind_assoc]
    refine spec_bind idSet_new_spec ?_
    intro s0 hs0
    have hno := no_global hr hne
    have hs : PlacesOf ps s0 (GlobalRead (c.widening c.ann) d.val l.val) :=
      (PlacesOf.empty hs0).congr fun ρ => iff_of_false (hno ρ) not_false
    refine spec_bind (keep_globals_spec hW hkind d l hs) ?_
    rintro ⟨r1, W1⟩ hr1
    cases r1 with
    | Err s => simp only [bind_ok, WorldId.from_err, uncurry, spec_ok]; exact hr1
    | Ok _ =>
      simp only [bind_ok, uncurry, spec_ok]
      obtain ⟨g, s, he, hW1⟩ := hr1
      dsimp only at he
      subst he
      exact ⟨ps, hW1, ⟨heapExtends_refl _, hwf, rfl, rfl, List.prefix_refl _, List.prefix_refl _,
        fun _ h => h⟩, hs⟩
  · have hemp : alloc.vec.Vec.is_empty units = ok false := by
      simp [alloc.vec.Vec.is_empty, hne]
    simp only [hemp, bind_ok, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
    obtain ⟨hgate, hu, hcg⟩ := units_gate hr hne
    have hnl := gate_no_leaf hgate hd (Φ := Φ) (fb := fb)
    obtain ⟨pi, hpiv, hpi⟩ := Lemma.Link.forall₂_getElem?' hW.table.1 hπ
    have hil := (List.getElem?_eq_some_iff.mp hπ).1
    have hpr := hW.placesRoom
    have himax : i ≤ Usize.max := by have := usize_big; omega
    obtain ⟨id, hid⟩ : ∃ id : Usize, id.val = i := ⟨Usize.ofNatCore i (by scalar_tac), by simp⟩
    subst hid
    refine spec_bind (unit_places_spec hS hrep hδ hW hkind hwf hπ hpi hg hnl hu hcg) ?_
    rintro ⟨r1, W1, heap1⟩ hr1
    cases r1 with
    | Err s => simp only [bind_ok, WorldId.from_err, uncurry, spec_ok]; exact hr1
    | Ok out =>
    simp only [bind_ok, Std.bind_assoc]
    obtain ⟨ps1, hW1, hst1, hs⟩ := hr1
    dsimp only at hW1 hst1 hs
    refine spec_bind (keep_globals_spec hW1 (hst1.kind.trans hkind) d l hs) ?_
    rintro ⟨r2, W2⟩ hr2
    cases r2 with
    | Err s => simp only [bind_ok, WorldId.from_err, uncurry, spec_ok]; exact hr2
    | Ok _ =>
      simp only [bind_ok, uncurry, spec_ok]
      obtain ⟨g, s, he, hW2⟩ := hr2
      dsimp only at he
      subst he
      exact ⟨ps1, hW2, ⟨hst1.heap, hst1.wf, hst1.ctx, hst1.kind, hst1.places, hst1.ways,
        hst1.finished⟩, hs⟩

end Lemma.Link.Globals
