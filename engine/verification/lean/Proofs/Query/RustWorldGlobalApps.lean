module
public import Proofs.Query.RustWorldGlobalApp

/-! Part C9d of goal 5: the first parts of the global walk of `world.rs`: `push_reached` (copies of
states), `applies_lead` (an application whose applied definition leads to a unit), and
`global_apps` (the instances at those applications of a canonical instance). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## `push_reached` -/

/-- A copy of a state: the same instance, and a set of the same ids. -/
def SameState (y a : eval.query.world.Reached) : Prop :=
  y.«instance» = a.«instance» ∧ ∃ xs, IdSetRep a.reads xs ∧ IdSetRep y.reads xs

theorem sameState_holds {ps : List Place} {y a : eval.query.world.Reached} (h : SameState y a)
    (ρ : Place) : Holds ps y.reads ρ ↔ Holds ps a.reads ρ := by
  obtain ⟨-, xs, ha, hy⟩ := h
  exact holds_copy ha hy

theorem sameState_readsOk {ps : List Place} {y a : eval.query.world.Reached} (h : SameState y a)
    (ha : ReadsOk ps a.reads) : ReadsOk ps y.reads := by
  obtain ⟨-, xs, hxa, hxy⟩ := h
  obtain ⟨ys, hys, hyl⟩ := ha
  have e : xs = ys := hxa.1.symm.trans hys.1
  subst e
  exact ⟨xs, hxy, hyl⟩

/-- **`push_reached`**: `into` followed by a copy of each state of `add`. -/
theorem push_reached_spec {ps : List Place} (into : alloc.vec.Vec eval.query.world.Reached)
    (add : Slice eval.query.world.Reached) (hadd : ReadsAll ps add.val)
    (hroom : into.val.length + add.val.length + ps.length + 2 ≤ Usize.max) :
    eval.query.world.push_reached into add ⦃ r => ∃ ys, r.val = into.val ++ ys ∧
      List.Forall₂ SameState ys add.val ⦄ := by
  unfold eval.query.world.push_reached eval.query.world.push_reached_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.query.world.Reached × Usize =>
      add.val.length + 1 - q.2.val)
    (inv := fun q => q.2.val ≤ add.val.length ∧ ∃ ys, q.1.val = into.val ++ ys ∧
      List.Forall₂ SameState ys (add.val.take q.2.val))
  · rintro ⟨out, i⟩ ⟨hi, ys, hout, hys⟩
    dsimp only at hi hout hys ⊢
    unfold eval.query.world.push_reached_loop.body
    by_cases hlt : i < Slice.len add
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < add.val.length := by simpa using hlt
      obtain ⟨a, ha⟩ : ∃ a, add.val[i.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [slice_index_ok ha, bind_ok]
      have ham : a ∈ add.val := List.mem_of_getElem? ha
      obtain ⟨xs, hxs, hxl⟩ := hadd a ham
      have hxlen := readsOk_length hxs hxl
      step with idSet_copy_spec hxs (by omega) as ⟨rd, hrd⟩
      have hysl : ys.length = i.val := by
        rw [hys.length_eq, List.length_take]; omega
      obtain ⟨out1, ho1, ho1v⟩ := vpush_ok out ({ a with reads := rd } :
        eval.query.world.Reached) (by rw [hout]; simp; omega)
      refine spec_bind_ok ho1 ?_
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok, spec_ok]
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      dsimp only
      refine ⟨by omega, ⟨ys ++ [{ a with reads := rd }], by rw [ho1v, hout]; simp, ?_⟩, by omega⟩
      rw [hi2', List.take_add_one, ha]
      exact List.rel_append hys (List.Forall₂.cons ⟨rfl, xs, hxs, hrd⟩ .nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = add.val.length := by
        have : ¬ i.val < add.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hys
      exact ⟨ys, hout, hys⟩
  · exact ⟨by simp, [], by simp, by simp⟩

/-! ## `applies_lead` -/

/-- The application `n` of the definition `d` applies a definition `f` from which a way leads to a
unit (`leads`). -/
def AppliesLead (w : World) (leads : List Bool) (d n : Nat) : Prop :=
  ∃ l f args, w.ctx.evidence.application d n = some (l, .apply f n args) ∧ leads[f]? = some true

/-- **`applies_lead`**, when every applied definition has its entry in `leads`. -/
theorem applies_lead_spec {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World}
    (hc : WCtx nodes ctx w) (d n : Usize) (leads : Slice Bool)
    (hl : ∀ l f args, w.ctx.evidence.application d.val n.val = some (l, .apply f n.val args) →
      f < leads.val.length) :
    eval.query.world.applies_lead ctx d n leads ⦃ b =>
      b = true ↔ AppliesLead w leads.val d.val n.val ⦄ := by
  have hca := hc.agree
  unfold eval.query.world.applies_lead
  refine spec_bind (Encode.applied_definition_agree ctx d n hca.prog hca.tables hca.shaped hca.wf
    (A := w.ctx.ann)) ?_
  rintro o ⟨hn, hs⟩
  cases o with
  | none =>
    rw [spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨l, f, args, he, -⟩
    exact hn rfl l _ he
  | some f =>
    obtain ⟨l, args, he⟩ := hs f rfl
    have hfl : f.val < leads.val.length := hl l f.val args he
    obtain ⟨b, hb⟩ : ∃ b, leads.val[f.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
    dsimp only
    rw [slice_index_ok hb, spec_ok]
    constructor
    · rintro rfl
      exact ⟨l, f.val, args, he, hb⟩
    · rintro ⟨l', f', args', he', hb'⟩
      have e : Expr.apply f.val n.val args = .apply f' n.val args' := by
        have := he.symm.trans he'
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        exact this.2
      simp only [Expr.apply.injEq] at e
      rw [← e.1, hb] at hb'
      exact Option.some.inj hb'

/-! ## `global_apps` -/

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {x : α} (hx : x ∈ l) : ∃ y ∈ m, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, h⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {y : β} (hy : y ∈ m) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, h⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- The place of the application `n` of the instance `I`. -/
def AppPlace (w : World) (I : Instance) (n : Nat) (ρ : Place) : Prop :=
  ∃ l e, w.ctx.evidence.application I.definition n = some (l, e) ∧ ρ = ⟨I.frameOf l, e⟩

/-- A state at an instance at an application of `I` that leads to a unit, reading what the state
`s` reads and the place of the application. -/
def AppChild (nodes : List ir.program.Node) (w : World) (leads : List Bool) (heap : eval.heap.Heap)
    (ps ps0 : List Place) (I : Instance) (s x : eval.query.world.Reached) : Prop :=
  ∃ J n, InstanceRep nodes heap x.«instance».val J ∧ AppliesLead w leads I.definition n ∧
    AppOf w I n J ∧ ∀ ρ, Holds ps x.reads ρ ↔ Holds ps0 s.reads ρ ∨ AppPlace w I n ρ

theorem appChild_mono {nodes : List ir.program.Node} {w : World} {leads : List Bool}
    {heap heap' : eval.heap.Heap} {ps ps' ps0 : List Place} {I : Instance}
    {s x : eval.query.world.Reached} (he : HeapExtends heap heap') (hp : ps <+: ps')
    (hx : ReadsOk ps x.reads) (h : AppChild nodes w leads heap ps ps0 I s x) :
    AppChild nodes w leads heap' ps' ps0 I s x := by
  obtain ⟨J, n, hJ, hl, ha, hr⟩ := h
  exact ⟨J, n, gv_instanceRep_ext he hJ, hl, ha, fun ρ => by rw [holds_iff hp hx]; exact hr ρ⟩

/-- The invariant of the loop of `global_apps`. -/
def AppsInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (leads : List Bool) (entries : List eval.table.KeyEntry) (d : Usize)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (I : Instance)
    (s : eval.query.world.Reached)
    (q : eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached × Usize) :
    Prop :=
  ∃ ps', q.2.2.2.val ≤ entries.length ∧ Stp nodes w wid T W0 heap0 ps0 q.1 q.2.1 ps' ∧
    load q.1 q.2.1 ps' ≤ (appF g)^[q.2.2.2.val] (load W0 heap0 ps0) ∧
    (CellsSmall heap0 → CellsSmall q.2.1) ∧
    q.2.2.1.val.length ≤ q.2.2.2.val * (appF g)^[q.2.2.2.val] (load W0 heap0 ps0) ∧
    ReadsAll ps' q.2.2.1.val ∧
    (∀ x ∈ q.2.2.1.val, AppChild nodes w leads q.2.1 ps' ps0 I s x) ∧
    (∀ k e, k < q.2.2.2.val → entries[k]? = some e → e.key.1 = d →
      AppliesLead w leads I.definition e.key.2.1.val → ∀ J, AppOf w I e.key.2.1.val J →
        ∃ x ∈ q.2.2.1.val, InstanceRep nodes q.2.1 x.«instance».val J) ∧
    (∀ x ∈ q.2.2.1.val, ReadsFrom q.1 s.reads x.reads)

/-- A copy of a state reads from what the state reads from. -/
theorem sameState_readsFrom {W : eval.query.world.World} {s : eval.query.table.IdSet}
    {y a : eval.query.world.Reached} (h : SameState y a) (ha : ReadsFrom W s a.reads) :
    ReadsFrom W s y.reads := by
  obtain ⟨-, xs, hxa, hxy⟩ := h
  intro x hx
  rw [idsOf_eq hxy] at hx
  exact ha x (by rw [idsOf_eq hxa]; exact hx)

/-- What the loop of `global_apps` gives. -/
def AppsPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (leads : List Bool) (entries : List eval.table.KeyEntry) (d : Usize)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (I : Instance)
    (s : eval.query.world.Reached)
    (r : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.query.world.Reached) : Prop :=
  ∃ ps', Stp nodes w wid T W0 heap0 ps0 r.2.1 r.2.2.1 ps' ∧
    load r.2.1 r.2.2.1 ps' ≤ (appF g)^[entries.length] (load W0 heap0 ps0) ∧
    (CellsSmall heap0 → CellsSmall r.2.2.1) ∧
    (r.1 = .Ok () → r.2.2.2.val.length ≤
        entries.length * (appF g)^[entries.length] (load W0 heap0 ps0) ∧
      ReadsAll ps' r.2.2.2.val ∧ (∀ x ∈ r.2.2.2.val, AppChild nodes w leads r.2.2.1 ps' ps0 I s x) ∧
      (∀ k e, k < entries.length → entries[k]? = some e → e.key.1 = d →
        AppliesLead w leads I.definition e.key.2.1.val → ∀ J, AppOf w I e.key.2.1.val J →
          ∃ x ∈ r.2.2.2.val, InstanceRep nodes r.2.2.1 x.«instance».val J) ∧
      ∀ x ∈ r.2.2.2.val, ReadsFrom r.2.1 s.reads x.reads) ∧
    (∀ e, r.1 = .Err e → ∃ σ, PlaceRep nodes r.2.2.1 e σ ∧
      (∃ n, AppliesLead w leads I.definition n ∧ AppPlace w I n σ) ∧ Unfin r.2.1 ps' σ)

/-- **The loop of `World::global_apps`**: over the entries of `application_of`, the instances at
the applications of the definition of `I` whose applied definition leads to a unit
(`app_children`), each reading what `s` reads and the place of its application; or the place of
such an application, when its record is not known. -/
theorem global_apps_loop_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W0 : eval.query.world.World}
    (hc : WCtx nodes W0.ctx w) {heap0 : eval.heap.Heap} {ps0 : List Place} {T : List Key}
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T)
    {s : eval.query.world.Reached} {I : Instance} (hs : InstanceRep nodes heap0 s.«instance».val I)
    (hsr : ReadsOk ps0 s.reads) {d : Usize} (hd : d.val = I.definition) (leads : Slice Bool)
    (hll : ∀ n l f args, w.ctx.evidence.application I.definition n = some (l, .apply f n args) →
      f < leads.val.length)
    (hnl : ∀ n, AppliesLead w leads.val I.definition n → n < nameLimit)
    (hroom : (W0.ctx.tables.application_of.entries.val.length + 2) *
      (appF g)^[W0.ctx.tables.application_of.entries.val.length] (load W0 heap0 ps0) + 3 ≤
        Usize.max) :
    eval.query.world.World.global_apps_loop W0 heap0 d s leads (alloc.vec.Vec.new _)
      W0.ctx.program W0.ctx.annotations W0.ctx.tables.members W0.ctx.tables.measure_tables
      W0.ctx.tables.unit_rows W0.ctx.tables.size_of W0.ctx.tables.application_of.entries
      W0.ctx.tables.application_of.slots W0.ctx.tables.applications W0.ctx.tables.member_anns
      W0.ctx.tables.unit_ranks W0.ctx.request
      (alloc.vec.Vec.len W0.ctx.tables.application_of.entries) 0#usize ⦃
      AppsPost nodes w wid T g leads.val W0.ctx.tables.application_of.entries.val d W0 heap0 ps0 I
        s ⦄ := by
  set ents := W0.ctx.tables.application_of.entries with hents
  set N := ents.val.length with hN
  set L0 := load W0 heap0 ps0 with hL0
  have hA := grows_appF hg
  have hAi := grows_iterate hA
  unfold eval.query.world.World.global_apps_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.query.world.Reached × Usize => N + 1 - q.2.2.2.val)
    (inv := AppsInv nodes w wid T g leads.val ents.val d W0 heap0 ps0 I s)
  · rintro ⟨W, heap, ch, a⟩ ⟨ps, ha, hS, hl, hcs, hcl, hra, hch, hcov, hrf⟩
    dsimp only at ha hS hl hcs hcl hra hch hcov hrf ⊢
    rw [← hL0] at hl hcl
    rw [← hN] at ha
    unfold eval.query.world.World.global_apps_loop.body
    have hBa : (appF g)^[a.val] L0 ≤ (appF g)^[N] L0 := iterate_le_iterate hA ha L0
    by_cases hlt : a < alloc.vec.Vec.len ents
    · simp only [hlt, ↓reduceIte]
      have hlt' : a.val < N := by simpa using hlt
      obtain ⟨ke, hke⟩ : ∃ ke, ents.val[a.val]? = some ke := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hke, bind_ok]
      obtain ⟨a2, ha2, ha2v⟩ := usize_add_ok (x := a) (y := 1#usize)
        (by have := ents.property; simp; omega)
      have ha2' : a2.val = a.val + 1 := by simpa using ha2v
      have hBa1 : (appF g)^[a.val] L0 ≤ (appF g)^[a2.val] L0 :=
        iterate_le_iterate hA (by omega) L0
      have hBa2 : (appF g)^[a2.val] L0 ≤ (appF g)^[N] L0 := iterate_le_iterate hA (by omega) L0
      -- the turns that skip the entry
      have hskip : (∀ e, ents.val[a.val]? = some e → e.key.1 = d →
          ¬ AppliesLead w leads.val I.definition e.key.2.1.val) →
          AppsInv nodes w wid T g leads.val ents.val d W0 heap0 ps0 I s (W, heap, ch, a2) := by
        intro hno
        unfold AppsInv
        dsimp only
        refine ⟨ps, by omega, hS, hl.trans hBa1, hcs, hcl.trans (Nat.mul_le_mul (by omega) hBa1), hra, hch,
          fun k e hk he hk1 hal => ?_, hrf⟩
        · by_cases hka : k < a.val
          · exact hcov k e hka he hk1 hal
          · have : k = a.val := by omega
            subst this
            exact absurd hal (hno e he hk1)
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
        refine spec_bind (applies_lead_spec (ctx := W0.ctx) hc d i1 leads hll') ?_
        intro b hb
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ha2, bind_ok, spec_ok]
          refine ⟨hskip fun e he _ hal => ?_, by dsimp only; omega⟩
          rw [hke] at he
          cases he
          rw [← hd] at hal
          exact Bool.false_ne_true (hb.mpr hal)
        | true =>
          simp only [↓reduceIte]
          have hal : AppliesLead w leads.val I.definition i1.val := hd ▸ hb.mp rfl
          have hlA : appF g (load W heap ps) ≤ (appF g)^[a2.val] L0 := by
            rw [ha2', Function.iterate_succ_apply']; exact hA.1 hl
          have hc' : WCtx nodes W.ctx w := hS.ctx ▸ hc
          have hNm : (appF g)^[N] L0 ≤ (N + 2) * (appF g)^[N] L0 :=
            Nat.le_mul_of_pos_left _ (by omega)
          refine spec_bind (app_children_spec E hg hK hwe hc' hS.wf hS.rep
            (gv_instanceRep_ext hS.ext hs) (readsOk_mono hS.pre hsr) (n := i1) (hnl _ hal)
            (by omega)) ?_
          rintro ⟨r, W1, heap1⟩ ⟨⟨ps1, hS1, hl1, hok, herr, hcs1⟩, hrf1⟩
          dsimp only at hS1 hl1 hok herr hcs1 hrf1 ⊢
          have hl1' : load W1 heap1 ps1 ≤ (appF g)^[a2.val] L0 := hl1.trans hlA
          cases r with
          | Err q =>
            simp only [uncurry_apply_pair]
            rw [branch_err', bind_ok]
            simp only [from_residual_err', bind_ok, spec_ok]
            obtain ⟨σ, hσ, hdem, hu⟩ := herr q rfl
            refine ⟨ps1, hS.trans hS1, hl1'.trans hBa2, fun h => hcs1 (hcs h), fun hh => (by cases hh),
              fun e he => ?_⟩
            injection he with he
            subst he
            exact ⟨σ, hσ, ⟨i1.val, hal, hdem⟩, hu⟩
          | Ok out =>
            simp only [uncurry_apply_pair]
            rw [branch_ok', bind_ok]
            obtain ⟨⟨hcr, hcin, hcall⟩, hol, hord⟩ := hok out rfl
            have hp01 : ps0 <+: ps1 := hS.pre.trans hS1.pre
            have hc1l : heap1.cells.val.length + ps1.length ≤ load W1 heap1 ps1 := by
              unfold load; omega
            have hdr : (alloc.vec.Vec.deref out).val = out.val := by simp [alloc.vec.Vec.deref]
            have hchN : ch.val.length ≤ N * (appF g)^[N] L0 :=
              hcl.trans (Nat.mul_le_mul (by omega) hBa)
            have hNe : (N + 2) * (appF g)^[N] L0 = N * (appF g)^[N] L0 + 2 * (appF g)^[N] L0 :=
              Nat.add_mul _ _ _
            refine spec_bind (push_reached_spec (ps := ps1) ch (alloc.vec.Vec.deref out)
              (by rw [hdr]; exact hcr) (by rw [hdr]; omega)) ?_
            rintro ch1 ⟨ys, hch1, hys⟩
            rw [hdr] at hys
            rw [ha2, bind_ok, spec_ok]
            refine ⟨⟨ps1, by dsimp only; omega, hS.trans hS1, hl1', fun h => hcs1 (hcs h), ?_, ?_, ?_, ?_, ?_⟩, by dsimp only; omega⟩
            · rw [hch1, List.length_append, hys.length_eq]
              show _ ≤ a2.val * (appF g)^[a2.val] L0
              have e2 : a2.val * (appF g)^[a2.val] L0 =
                  a.val * (appF g)^[a2.val] L0 + (appF g)^[a2.val] L0 := by
                rw [ha2', Nat.succ_mul]
              have : ch.val.length ≤ a.val * (appF g)^[a2.val] L0 :=
                hcl.trans (Nat.mul_le_mul (le_refl _) hBa1)
              omega
            · intro x hx
              rw [hch1] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact readsOk_mono hS1.pre (hra x hx)
              · obtain ⟨y, hy, hxy⟩ := forall₂_mem_left hys hx
                exact sameState_readsOk hxy (hcr y hy)
            · intro x hx
              rw [hch1] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact appChild_mono hS1.ext hS1.pre (hra x hx) (hch x hx)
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
                exact ⟨x, List.mem_append_left _ hx, gv_instanceRep_ext hS1.ext hxr⟩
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
              · exact readsFrom_mono hS1.keeps.1.1.1 (hrf x hx)
              · obtain ⟨y, hy, hxy⟩ := forall₂_mem_left hys hx
                exact sameState_readsFrom hxy (hrf1 out rfl y hy)
      · rw [ite_eq_right hid]
        rw [ha2, bind_ok, spec_ok]
        refine ⟨hskip fun e he hk1 => ?_, by dsimp only; omega⟩
        rw [hke] at he
        cases he
        exact absurd hk1 hid
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : a.val = N := by
        have : ¬ a.val < N := by simpa using hlt
        omega
      refine ⟨ps, hS, by dsimp only; rw [show ents.val.length = a.val from hie.symm]; exact hl, hcs, fun _ => ⟨by dsimp only; rw [show ents.val.length = a.val from hie.symm]; exact hcl, hra, hch,
        fun k e hk => hcov k e (by omega), hrf⟩, fun e he => by cases he⟩
  · refine ⟨ps0, by simp, Stp.refl hw0 h0, by simp, id, by simp, fun x hx => by simp at hx,
      fun x hx => by simp at hx, fun k e hk => by simp at hk, fun x hx => by simp at hx⟩

/-- **`World::global_apps`** from no children (`global_apps_loop_spec`). -/
theorem global_apps_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W0 : eval.query.world.World}
    (hc : WCtx nodes W0.ctx w) {heap0 : eval.heap.Heap} {ps0 : List Place} {T : List Key}
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T)
    {s : eval.query.world.Reached} {I : Instance} (hs : InstanceRep nodes heap0 s.«instance».val I)
    (hsr : ReadsOk ps0 s.reads) {d : Usize} (hd : d.val = I.definition) (leads : Slice Bool)
    (hll : ∀ n l f args, w.ctx.evidence.application I.definition n = some (l, .apply f n args) →
      f < leads.val.length)
    (hnl : ∀ n, AppliesLead w leads.val I.definition n → n < nameLimit)
    (hroom : (W0.ctx.tables.application_of.entries.val.length + 2) *
      (appF g)^[W0.ctx.tables.application_of.entries.val.length] (load W0 heap0 ps0) + 3 ≤
        Usize.max) :
    eval.query.world.World.global_apps W0 heap0 d s leads (alloc.vec.Vec.new _) ⦃
      AppsPost nodes w wid T g leads.val W0.ctx.tables.application_of.entries.val d W0 heap0 ps0 I
        s ⦄ := by
  unfold eval.query.world.World.global_apps
  exact global_apps_loop_spec E hg hK hwe hc hw0 h0 hs hsr hd leads hll hnl hroom

end Lemma.Link.QueryWorld
