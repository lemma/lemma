module
public import Proofs.Query.ChildBatches
public import Proofs.Query.RoomLedgerWalkGlobCount

/-! The room of the walks, route B, layer 5 (rw-run-4, job 2): **`World::global_apps` in the
ledger** (`global_apps_W`, the port of `global_apps_loop_spec`).

Over the entries of `application_of`, the instances at the applications of the definition of a
canonical instance `I` whose applied definition leads to a unit (`app_children_W`). The world keeps
its ledger (`WS`); the children are at most one per such entry (`app_children_W`: an application
may be one instance), so at most `appsOf` of the definition of `I` (`appKeys_le`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld


open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.RoomCount

/-- The entries of `application_of` of the definition `d` whose applied definition leads to a unit
(`leads`): the entries `global_apps` reads the children of. -/
def AppLeadE (w : World) (leads : List Bool) (d : Usize) (I : Instance)
    (e : eval.table.KeyEntry) : Prop :=
  e.key.1 = d ∧ AppliesLead w leads I.definition e.key.2.1.val

theorem filter_take_succ {α : Type} (p : α → Prop) {l : List α} {a : Nat} {x : α}
    (hx : l[a]? = some x) :
    ((l.take (a + 1)).filter fun e => decide (p e)).length =
      ((l.take a).filter fun e => decide (p e)).length + if p x then 1 else 0 := by
  rw [List.take_add_one, hx, List.filter_append]
  by_cases h : p x <;> simp [h]

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- The invariant of the loop of `global_apps` in the ledger. -/
def AppsInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : WalkBudget)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (leads : List Bool) (entries : List eval.table.KeyEntry) (d : Usize)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (I : Instance)
    (s : eval.query.world.Reached)
    (q : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached × Usize) :
    Prop :=
  ∃ ps', q.2.2.2.val ≤ entries.length ∧
    WS nodes P A N U heapB w wid T rs W0 heap0 ps0 q.1 q.2.1 ps' ∧
    AppPrefix q.2.2.1 ∧ ReadsAll ps' q.2.2.1.val ∧
    (∀ x ∈ q.2.2.1.val, AppChild nodes w leads q.2.1 ps' ps0 I s x) ∧
    (∀ k e, k < q.2.2.2.val → entries[k]? = some e → e.key.1 = d →
      AppliesLead w leads I.definition e.key.2.1.val → ∀ J, AppOf w I e.key.2.1.val J →
        ∃ x ∈ q.2.2.1.val, InstanceRep nodes q.2.1 x.«instance».val J) ∧
    (∀ x ∈ q.2.2.1.val, ReadsFrom q.1 s.reads x.reads) ∧
    q.2.2.1.val.length ≤
      ((entries.take q.2.2.2.val).filter fun e => decide (AppLeadE w leads d I e)).length

/-- What `global_apps` gives in the ledger. -/
def AppsPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : WalkBudget)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (leads : List Bool) (entries : List eval.table.KeyEntry) (d : Usize)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (I : Instance)
    (s : eval.query.world.Reached)
    (r : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.query.world.Reached) : Prop :=
  ∃ ps', WS nodes P A N U heapB w wid T rs W0 heap0 ps0 r.2.1 r.2.2.1 ps' ∧
    (r.1 = .Ok () →
      ReadsAll ps' r.2.2.2.val ∧ (∀ x ∈ r.2.2.2.val, AppChild nodes w leads r.2.2.1 ps' ps0 I s x) ∧
      (∀ k e, k < entries.length → entries[k]? = some e → e.key.1 = d →
        AppliesLead w leads I.definition e.key.2.1.val → ∀ J, AppOf w I e.key.2.1.val J →
          ∃ x ∈ r.2.2.2.val, InstanceRep nodes r.2.2.1 x.«instance».val J) ∧
      (∀ x ∈ r.2.2.2.val, ReadsFrom r.2.1 s.reads x.reads) ∧
      r.2.2.2.val.length ≤ (entries.filter fun e => decide (AppLeadE w leads d I e)).length) ∧
    (∀ e, r.1 = .Err e → ReadsAll ps' r.2.2.2.val ∧
      r.2.2.2.val.length ≤ (entries.filter fun e => decide (AppLeadE w leads d I e)).length ∧
      ∃ σ, PlaceRep nodes r.2.2.1 e σ ∧
      (∃ n, AppliesLead w leads I.definition n ∧ AppPlace w I n σ) ∧ Unfin r.2.1 ps' σ)

/-- The children of `global_apps` are at most the applications of the definition of `I`: the
entries that lead to a unit are of distinct names of the definition (`appKeys_le`). -/
theorem appLeads_le (E : Demand.Env w A L) {ctx : eval.context.Ctx} (hc : WCtx nodes ctx w)
    (leads : List Bool) {d : Usize} {I : Instance} (hd : d.val = I.definition) :
    (ctx.tables.application_of.entries.val.filter fun e => decide (AppLeadE w leads d I e)).length ≤
      appsOf w.ctx.prog A I.definition := by
  refine appKeys_le E (app_pairs_nodup hc.agree.tables.2.2.2.2.1) I.definition _ ?_
  rintro e - ⟨he, l, f, args, ha, -⟩
  exact ⟨by rw [he, hd], l, _, ha⟩

/-- **The loop of `World::global_apps` in the ledger**: `global_apps_loop_spec` with `WS` for the
load, and the children at most one per entry that leads to a unit. -/
theorem global_apps_loop_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    (plan : P.queryRoom A N ≤ roomCap)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {W0 : eval.query.world.World} (hc : WCtx nodes W0.ctx w)
    {heap0 : eval.heap.Heap} {ps0 : List Place} (hw0 : WfHeap nodes heap0) (hcs0 : CellsSmall heap0)
    (h0 : WalkState nodes P A N U heapB w wid T rs W0 heap0 ps0)
    {s : eval.query.world.Reached} {I : Instance} (hs : InstanceRep nodes heap0 s.«instance».val I)
    (hsr : ReadsOk ps0 s.reads) {d : Usize} (hd : d.val = I.definition) (leads : Slice Bool)
    (hll : ∀ n l f args, w.ctx.evidence.application I.definition n = some (l, .apply f n args) →
      f < leads.val.length)
    (hnl : ∀ n, AppliesLead w leads.val I.definition n → n < nameLimit)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    (hents : W0.ctx.tables.application_of.entries.val.length < 2 ^ 60)
    (hU : ∀ n, AppliesLead w leads.val I.definition n → AppCover U w T I n) :
    eval.query.world.World.global_apps_loop W0 heap0 d s leads (alloc.vec.Vec.new _)
      W0.ctx.program W0.ctx.annotations W0.ctx.tables.members W0.ctx.tables.measure_tables
      W0.ctx.tables.unit_rows W0.ctx.tables.size_of W0.ctx.tables.application_of.entries
      W0.ctx.tables.application_of.slots W0.ctx.tables.applications W0.ctx.tables.member_anns
      W0.ctx.tables.unit_ranks W0.ctx.request
      (alloc.vec.Vec.len W0.ctx.tables.application_of.entries) 0#usize ⦃ fun q =>
      AppHistory W0 heap0 d s leads (appsOf w.ctx.prog A' I.definition) q ∧
      AppsPostL nodes P A N U heapB w wid T rs leads.val W0.ctx.tables.application_of.entries.val d
        W0 heap0 ps0 I s q ⦄ := by
  set ents := W0.ctx.tables.application_of.entries with hents'
  set NE := ents.val.length with hNE
  have hroom4 : 4 * S P A N + 2 ≤ Usize.max := by omega
  unfold eval.query.world.World.global_apps_loop
  apply Lemma.Machine.history
    (measure := fun q : eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.query.world.Reached × Usize => NE + 1 - q.2.2.2.val)
    (inv := AppsInvL nodes P A N U heapB w wid T rs leads.val ents.val d W0 heap0 ps0 I s)
  · rintro ⟨W, heap, ch, a⟩ ⟨ps, ha, hS, pref, hra, hch, hcov, hrf, hcnt⟩
    dsimp only at ha hS hra hch hcov hrf hcnt ⊢
    have part : PartialReads (appsOf w.ctx.prog A' I.definition) ch :=
      ⟨hcnt.trans (((List.take_sublist _ _).filter _).length_le.trans
        (appLeads_le E hc leads.val hd)),ps,(walkCounts plan hf hS.wl hS.stp.wf).2,hra⟩
    rw [← hNE] at ha
    simp only [eval.query.world.World.global_apps_loop.body]
    have hchl : ch.val.length ≤ a.val :=
      hcnt.trans ((List.length_filter_le _ _).trans (List.length_take_le _ _))
    have hL := wl_cells_places hf hS.wl hS.stp.wf
    by_cases hlt : a < alloc.vec.Vec.len ents
    · simp only [hlt, ↓reduceIte]
      have hlt' : a.val < NE := by simpa using hlt
      obtain ⟨ke, hke⟩ : ∃ ke, ents.val[a.val]? = some ke := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hke, bind_ok]
      obtain ⟨a2, ha2, ha2v⟩ := usize_add_ok (x := a) (y := 1#usize)
        (by have := ents.property; simp; omega)
      have ha2' : a2.val = a.val + 1 := by simpa using ha2v
      have hft := filter_take_succ (fun e => AppLeadE w leads.val d I e) hke
      -- the turns that skip the entry
      have hskip : (¬ AppLeadE w leads.val d I ke) →
          AppsInvL nodes P A N U heapB w wid T rs leads.val ents.val d W0 heap0 ps0 I s
            (W, heap, ch, a2) := by
        intro hno
        refine ⟨ps, by dsimp only; omega, hS, pref, hra, hch, fun k e hk he hk1 hal => ?_, hrf, ?_⟩
        · by_cases hka : k < a.val
          · exact hcov k e hka he hk1 hal
          · have : k = a.val := by dsimp only at hk; omega
            subst this
            rw [hke] at he
            cases he
            exact absurd ⟨hk1, hal⟩ hno
        · dsimp only
          rw [ha2', hft]
          simp only [hno, ↓reduceIte]
          omega
      cases ke with
      | mk key kv =>
      obtain ⟨i, i1, i2⟩ := key
      simp only [uncurry_apply_pair]
      by_cases hid : i = d
      · subst i
        rw [ite_eq_left rfl]
        have hll' : ∀ l f args, w.ctx.evidence.application d.val i1.val =
            some (l, .apply f i1.val args) → f < leads.val.length := fun l f args h => by
          rw [hd] at h; exact hll _ l f args h
        refine spec_bind (with_call (applies_lead_spec (ctx := W0.ctx) hc d i1 leads hll')) ?_
        rintro b ⟨leadsCall,hb⟩
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ha2, bind_ok, spec_ok]
          refine ⟨⟨pref,part,.inr ⟨_,hke,.inr (.inl leadsCall)⟩⟩,hskip fun hal => ?_, by dsimp only; omega⟩
          rw [hd] at hb
          exact Bool.false_ne_true (hb.mpr hal.2)
        | true =>
          simp only [↓reduceIte]
          have hal : AppliesLead w leads.val I.definition i1.val := hd ▸ hb.mp rfl
          have hc' : WCtx nodes W.ctx w := hS.stp.ctx ▸ hc
          refine spec_bind (with_call (app_children_W E h64 hf hwe hc' hS.stp.wf hS.small hS.wl
            (gv_instanceRep_ext hS.stp.ext hs) (readsOk_mono hS.stp.pre hsr) (n := i1) (hnl _ hal)
            hroom4 (hU _ hal))) ?_
          rintro ⟨r, W1, heap1⟩ ⟨call,run,⟨ps1, hS1, hok, herr⟩, hrf1⟩
          dsimp only at hS1 hok herr hrf1 ⊢
          cases r with
          | Err q =>
            simp only [uncurry_apply_pair]
            rw [branch_err', bind_ok]
            simp only [from_residual_err', bind_ok, spec_ok]
            obtain ⟨σ, hσ, hdem, hu⟩ := herr q rfl
            refine ⟨⟨pref,part,.inr ⟨_,hke,.inr (.inr ⟨_,_,_,rfl,leadsCall,call,run plan,rfl⟩)⟩⟩,ps1, hS.trans hS1, fun hh => (by cases hh), fun e he => ?_⟩
            injection he with he
            subst he
            exact ⟨readsAll_mono hS1.stp.pre hra,
              hcnt.trans ((List.take_sublist _ _).filter _).length_le,σ,hσ,⟨i1.val,hal,hdem⟩,hu⟩
          | Ok out =>
            simp only [uncurry_apply_pair]
            rw [branch_ok', bind_ok]
            obtain ⟨⟨hcr, hcin, hcall⟩, -, hone, hord⟩ := hok out rfl
            have hp01 : ps0 <+: ps1 := hS.stp.pre.trans hS1.stp.pre
            have hL1 := wl_cells_places hf hS1.wl hS1.stp.wf
            have hdr : (alloc.vec.Vec.deref out).val = out.val := by simp [alloc.vec.Vec.deref]
            refine spec_bind (with_call (push_reached_spec (ps := ps1) ch (alloc.vec.Vec.deref out)
              (by rw [hdr]; exact hcr) (by rw [hdr]; omega))) ?_
            rintro ch1 ⟨push,ys, hch1, hys⟩
            rw [hdr] at hys
            rw [ha2, bind_ok, spec_ok]
            refine ⟨⟨pref,part,.inr ⟨_,hke,.inr (.inr ⟨_,_,_,rfl,leadsCall,call,run plan,ch1,a2,push,rfl⟩)⟩⟩,
              ⟨ps1, by dsimp only; omega, hS.trans hS1, pref.next (src := out) push, ?_, ?_, ?_, ?_, ?_⟩,
              by dsimp only; omega⟩
            · intro x hx
              rw [hch1] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact readsOk_mono hS1.stp.pre (hra x hx)
              · obtain ⟨y, hy, hxy⟩ := forall₂_mem_left hys hx
                exact sameState_readsOk hxy (hcr y hy)
            · intro x hx
              rw [hch1] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact appChild_mono hS1.stp.ext hS1.stp.pre (hra x hx) (hch x hx)
              · obtain ⟨y, hy, hxy⟩ := forall₂_mem_left hys hx
                obtain ⟨J, hJ, hJa⟩ := hcin y hy
                refine ⟨J, i1.val, hxy.1 ▸ hJ, hal, hJa, fun ρ => ?_⟩
                rw [sameState_holds hxy, hord y hy ρ, holds_iff hp01 hsr]
                rfl
            · intro k e hk he hk1 hale J hJ
              have hk' : k < a2.val := hk
              rw [hch1]
              by_cases hka : k < a.val
              · obtain ⟨x, hx, hxr⟩ := hcov k e hka he hk1 hale J hJ
                exact ⟨x, List.mem_append_left _ hx, gv_instanceRep_ext hS1.stp.ext hxr⟩
              · have : k = a.val := by omega
                subst this
                rw [hke] at he
                cases he
                obtain ⟨y, hy, hyr⟩ := hcall J hJ
                obtain ⟨x, hx, hxy⟩ := forall₂_mem_right hys hy
                exact ⟨x, List.mem_append_right _ hx, hxy.1 ▸ hyr⟩
            · intro x hx
              rw [hch1] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact readsFrom_mono hS1.stp.keeps.1.1.1 (hrf x hx)
              · obtain ⟨y, hy, hxy⟩ := forall₂_mem_left hys hx
                exact sameState_readsFrom hxy (hrf1 out rfl y hy)
            · dsimp only
              rw [hch1, List.length_append, hys.length_eq, ha2', hft]
              have hp : AppLeadE w leads.val d I { key := (d, i1, i2), value := kv } :=
                ⟨rfl, hal⟩
              simp only [hp, ↓reduceIte]
              omega
      · rw [ite_eq_right hid]
        rw [ha2, bind_ok, spec_ok]
        exact ⟨⟨pref,part,.inr ⟨_,hke,.inl hid⟩⟩,hskip fun hp => hid hp.1, by dsimp only; omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : a.val = NE := by
        have : ¬ a.val < NE := by simpa using hlt
        omega
      refine ⟨⟨pref,part,.inl hlt⟩,ps, hS, fun _ => ⟨hra, hch, fun k e hk => hcov k e (by omega), hrf, ?_⟩,
        fun e he => by cases he⟩
      rwa [List.take_of_length_le (by omega)] at hcnt
  · exact ⟨ps0, by simp, WS.refl hw0 h0 hcs0, .start, fun x hx => by simp at hx, fun x hx => by simp at hx,
      fun k e hk => by simp at hk, fun x hx => by simp at hx, by simp⟩

/-- **`World::global_apps` in the ledger** (`global_apps_loop_W`). -/
theorem global_apps_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    (plan : P.queryRoom A N ≤ roomCap)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {W0 : eval.query.world.World} (hc : WCtx nodes W0.ctx w)
    {heap0 : eval.heap.Heap} {ps0 : List Place} (hw0 : WfHeap nodes heap0) (hcs0 : CellsSmall heap0)
    (h0 : WalkState nodes P A N U heapB w wid T rs W0 heap0 ps0)
    {s : eval.query.world.Reached} {I : Instance} (hs : InstanceRep nodes heap0 s.«instance».val I)
    (hsr : ReadsOk ps0 s.reads) {d : Usize} (hd : d.val = I.definition) (leads : Slice Bool)
    (hll : ∀ n l f args, w.ctx.evidence.application I.definition n = some (l, .apply f n args) →
      f < leads.val.length)
    (hnl : ∀ n, AppliesLead w leads.val I.definition n → n < nameLimit)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    (hents : W0.ctx.tables.application_of.entries.val.length < 2 ^ 60)
    (hU : ∀ n, AppliesLead w leads.val I.definition n → AppCover U w T I n) :
    eval.query.world.World.global_apps W0 heap0 d s leads (alloc.vec.Vec.new _) ⦃ fun q =>
      AppHistory W0 heap0 d s leads (appsOf w.ctx.prog A' I.definition) q ∧
      AppsPostL nodes P A N U heapB w wid T rs leads.val W0.ctx.tables.application_of.entries.val d
        W0 heap0 ps0 I s q ⦄ := by
  unfold eval.query.world.World.global_apps
  exact global_apps_loop_W E plan h64 hf hwe hc hw0 hcs0 h0 hs hsr hd leads hll hnl hroom hents hU

end Lemma.Link.QueryWorld
