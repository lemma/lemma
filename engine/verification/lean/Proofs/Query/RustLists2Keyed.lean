module

public import Proofs.Query.RustLists2KeysList
public import Proofs.Query.RustLists1EndSpec
public import Proofs.Query.RustLists1BodySpec

/-! **`keyed`** of `astep/lists.rs` (lines 566 to 603), `unique` and
`index`.

- `hideR`: the records of the places given, the others hidden (`ARep.empty`); `keys_of_list_spec`
  runs over it.
- `keyed_loop_nil`, `keyed_loop_one`: the loop over the lists of the list rep, none or one (a list
  place that is not `Top` has at most one outcome in a query world).
- `KeyedPrem`: the premises of `keys_of_list_spec` over the pinned list of the operand.
- `keyed_spec`: the list place not given is the error; over a `Top` list place `Top`, reading the
  list (`keyed_top_sets'`); over no list the violations of the list (`keyed_noList`); over one list
  `keys_of_list_spec`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
open Lemma.Link.WorldEnsure (from_halt)

/-! ## The records hidden off the places given -/

open Classical in
/-- The records of the places `ps`, the others hidden. -/
noncomputable def hideR (ps : List Place) (R : Place → ARec) : Place → ARec := fun ρ =>
  if ρ ∈ ps then R ρ else ⟨ARep.empty, [], [], [], false⟩

theorem hideR_of_mem {ps : List Place} {R : Place → ARec} {ρ : Place} (h : ρ ∈ ps) :
    hideR ps R ρ = R ρ := by
  simp [hideR, h]

theorem hideR_hid {ps : List Place} {R : Place → ARec} {ρ : Place} (h : ρ ∉ ps) :
    (hideR ps R ρ).rep = ARep.empty := by
  simp [hideR, h]

theorem forall₂_mem_imp {α β : Type} {P Q : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ P l m → (∀ a b, b ∈ m → P a b → Q a b) →
      List.Forall₂ Q l m
  | [], [], .nil, _ => .nil
  | _ :: _, b :: _, .cons h hs, H =>
    .cons (H _ b List.mem_cons_self h)
      (forall₂_mem_imp hs fun a b' hb' hp => H a b' (List.mem_cons_of_mem _ hb') hp)

theorem forall₂_mem_right {α β : Type} {P : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ P l m) {b : β} (hb : b ∈ m) : ∃ a ∈ l, P a b := by
  induction h with
  | nil => simp at hb
  | @cons a' b' l' m' hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a', List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem readRepsRep_hide {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    (h : ReadRepsRep nodes heap rr ps R) : ReadRepsRep nodes heap rr ps (hideR ps R) :=
  ⟨h.1, forall₂_mem_imp h.2 fun _ π hπ hr => by rw [hideR_of_mem hπ]; exact hr⟩

theorem hide_nodup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps} {ps : List Place}
    {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R) :
    ∀ ρ ∈ ps, (hideR ps R ρ).rep.parts.lists.Nodup ∧ (hideR ps R ρ).rep.parts.insts.Nodup ∧
      (hideR ps R ρ).rep.parts.other.Nodup := by
  intro ρ hρ
  rw [hideR_of_mem hρ]
  obtain ⟨r, -, hr⟩ := forall₂_mem_right h.2 hρ
  exact repRep_parts_nodup hw hr

/-! ## The loop over the lists -/

section Loop

variable (v : alloc.vec.Vec ir.program.Node) (v1 : alloc.vec.Vec Usize)
  (v2 : alloc.vec.Vec ir.program.Definition) (v3 : alloc.vec.Vec ir.program.MeasureDecl)
  (i : Usize) (a : ir.annotations.Annotations) (t : eval.context.Tables)
  (r : eval.request.Request) (heap : eval.heap.Heap) (p : ir.program.Program)
  (a1 : ir.annotations.Annotations) (t1 : eval.context.Tables) (r1 : eval.request.Request)
  (rr : eval.query.astep.ReadReps) (index : Bool) (g : eval.query.astep.Gathered)
  (i1 i2 i3 i4 l : Usize) (lists : alloc.vec.Vec Usize)

/-- The `At` that `keyed_loop` passes to `keys_of_list`. -/
abbrev loopAt : eval.query.astep.lists.At :=
  { ctx := { program := { exprs := { nodes := v, slots := v1 }, definitions := v2, measures := v3,
                          root := i },
             annotations := a, tables := t, request := r },
    look := { ctx := { program := p, annotations := a1, tables := t1, request := r1 }, reps := rr,
              limit := i1 },
    place := { frame := i2, expr := i3 }, rho := { frame := i4, expr := l } }

/-- **No list**: the loop does nothing. -/
theorem keyed_loop_nil (hl : lists.val = []) :
    eval.query.astep.lists.keyed_loop v v1 v2 v3 i a t r heap p a1 t1 r1 rr index g i1 i2 i3 i4 l
      lists none 0#usize ⦃ x => x = (heap, g, none) ⦄ := by
  unfold eval.query.astep.lists.keyed_loop
  apply loop.spec_decr_nat (measure := fun _ => 0)
    (inv := fun x => x = (heap, g, none, 0#usize))
  · rintro x rfl
    unfold eval.query.astep.lists.keyed_loop.body
    simp [core.option.Option.is_none, alloc.vec.Vec.len, hl]
  · rfl

/-- **One list**: the loop runs `keys_of_list` on it once. -/
theorem keyed_loop_one {vI : Usize} (hl : lists.val = [vI])
    {Q : (core.result.Result Unit eval.outcome.Place) × eval.heap.Heap × eval.query.astep.Gathered →
      Prop}
    (hK : eval.query.astep.lists.keys_of_list heap (loopAt v v1 v2 v3 i a t r p a1 t1 r1 rr i1 i2 i3
      i4 l) vI index g ⦃ Q ⦄) :
    eval.query.astep.lists.keyed_loop v v1 v2 v3 i a t r heap p a1 t1 r1 rr index g i1 i2 i3 i4 l
      lists none 0#usize ⦃ x => ∃ y, Q y ∧ x = (y.2.1, y.2.2, needOf y.1) ⦄ := by
  unfold eval.query.astep.lists.keyed_loop
  apply loop.spec_decr_nat (measure := fun x => 1 - x.2.2.2.val)
    (inv := fun x => x = (heap, g, none, 0#usize) ∨
      (x.2.2.2.val = 1 ∧ ∃ y, Q y ∧ x.1 = y.2.1 ∧ x.2.1 = y.2.2 ∧ x.2.2.1 = needOf y.1))
  · rintro ⟨h, g', need, k⟩ hinv
    unfold eval.query.astep.lists.keyed_loop.body
    rcases hinv with hx | ⟨hk, y, hy, rfl, rfl, rfl⟩
    · simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
      have h0 : (0#usize : Usize) < alloc.vec.Vec.len lists := by
        simp [alloc.vec.Vec.len, hl]
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, h0]
      rw [vec_index_ok lists 0#usize vI (by simp [hl]), bind_ok]
      refine spec_bind hK ?_
      rintro ⟨r2, heap1, g1⟩ hy
      cases r2 with
      | Ok u =>
        simp only [Std.uncurry_apply_pair, bind_ok]
        step as ⟨i8, hi8⟩
        refine ⟨Or.inr ⟨by simp [hi8], _, hy, rfl, rfl, rfl⟩, by simp [hi8]⟩
      | Err q =>
        simp only [Std.uncurry_apply_pair, bind_ok]
        step as ⟨i8, hi8⟩
        refine ⟨Or.inr ⟨by simp [hi8], _, hy, rfl, rfl, rfl⟩, by simp [hi8]⟩
    · cases hn : needOf y.1 with
      | some q =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          spec_ok]
        exact ⟨y, hy, by rw [hn]⟩
      | none =>
        have h1 : ¬ k < alloc.vec.Vec.len lists := by
          simp only [alloc.vec.Vec.len, hl]
          intro h
          have h' : k.val < 1 := by scalar_tac
          rw [hk] at h'
          exact absurd h' (by decide)
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, h1, spec_ok]
        exact ⟨y, hy, by rw [hn]⟩
  · exact Or.inl rfl

end Loop

/-! ## `keyed` -/

/-- The scan only needs storage for the pinned operand and its visible records. -/
def KeyedScan (w : World) (ps : List Place) (R : Place → ARec)
    (Φ : Ir.Frame) (l : Expr) (room : List Thunk → Prop) : Prop :=
  (∀ j qs, keyPlaces w.ctx.prog j = some qs → qs.length ≤ 2 ^ 20) ∧
  ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) → v.asList? = some ts →
    ts.length ≤ 2 ^ 30 ∧
    (∀ t ∈ ts, (∀ ρ ∈ t.reads, ρ ∈ ps) → ∀ u ∈ elemVals (repOf (hideR ps R)) t, ∀ j,
      u = .inst j → ∃ qs, keyPlaces w.ctx.prog j = some qs) ∧
    (∀ r ∈ rows1 w.ctx.prog (repOf (hideR ps R)) ts, KeyRangeLast r.2) ∧
    room ts

def KeyedPrem (w : World) (heap : eval.heap.Heap) (ps : List Place) (R : Place → ARec)
    (Φ : Ir.Frame) (l : Expr) : Prop :=
  Usize.max = 2 ^ 64 - 1 ∧ KeyedScan w ps R Φ l (fun ts =>
    heap.cells.val.length + (ts.map (elemGrow w.ctx.prog (repOf (hideR ps R)))).sum ≤ 2 ^ 58 ∧
    (ts.map (elemReads w.ctx.prog (repOf (hideR ps R)))).sum ≤ 2 ^ 56 ∧
    (ts.map fun t => (elemVals (repOf (hideR ps R)) t).length).sum ≤ 2 ^ 56)

theorem KeyedPrem.scan {w heap ps R Φ l} (K : KeyedPrem w heap ps R Φ l) :
    KeyedScan w ps R Φ l (KeyScanRoom w.ctx.prog heap (repOf (hideR ps R))) := by
  refine ⟨K.2.1, fun v ts pin hv => ?_⟩
  obtain ⟨len, keys, last, cells, reads, pool⟩ := K.2.2 v ts pin hv
  exact ⟨len, keys, last, .of_wide K.1 cells reads pool len⟩

/-- **The error of `keyed`**: the list place not given, or (the list place given and pinned to the
list `v`) the error of an element after elements each with a choice. -/
def KeyedErr (nodes : List ir.program.Node) (heap' : eval.heap.Heap) (w : World) (ps : List Place)
    (R : Place → ARec) (Φ : Ir.Frame) (l : Expr) (q : eval.outcome.Place) : Prop :=
  (PlaceRep nodes heap' q ⟨Φ, l⟩ ∧ (⟨Φ, l⟩ : Place) ∉ ps) ∨
  ((⟨Φ, l⟩ : Place) ∈ ps ∧ ∃ v ts, (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) ∧ v.asList? = some ts ∧
    ∃ i t, ts[i]? = some t ∧
      (KR.empty.elems w.ctx.prog (repOf (hideR ps R)) (ts.take i)).every = true ∧
      (∀ t' ∈ ts.take i, ElemLooked ps (hideR ps R) w.ctx.prog t') ∧
      ElemErr nodes heap' ps (hideR ps R) w.ctx.prog t q)

/-- The place of an error of `keyed` is not given. -/
theorem keyedErr_not {nodes : List ir.program.Node} {heap' : eval.heap.Heap} {w : World}
    {ps : List Place} {R : Place → ARec} {Φ : Ir.Frame} {l : Expr} {q : eval.outcome.Place}
    (h : KeyedErr nodes heap' w ps R Φ l q) : ∃ σ, PlaceRep nodes heap' q σ ∧ σ ∉ ps := by
  rcases h with ⟨hq, hn⟩ | ⟨-, v, ts, -, -, i, t, -, -, -, he⟩
  · exact ⟨_, hq, hn⟩
  · rcases he with ⟨ρ, -, hq, hn⟩ | ⟨-, u, -, j, qs, d, σ, -, -, -, hq, hn, -⟩
    · exact ⟨ρ, hq, hn⟩
    · exact ⟨σ, hq, hn⟩

/-- **What `keyed` looked up when it ends `Ok`** (determinism): the list place is given,
and, when it is not `Top`, over each list it may be `keys_of_list` looked up what `KeysDone` says,
with the records off `ps` hidden. -/
def KeyedDone (w : World) (ps : List Place) (R : Place → ARec) (Φ : Ir.Frame) (l : Expr) : Prop :=
  (⟨Φ, l⟩ : Place) ∈ ps ∧ (¬ MayBePresent w ⟨Φ, l⟩ → ∀ v ts, MayOut w ⟨Φ, l⟩ (.val v) →
    v.asList? = some ts → KeysDone ps (hideR ps R) w.ctx.prog ts)

/-- An element whose lookups are given (`ElemLooked`) has no error (`ElemErr`). -/
theorem elemLooked_not_err {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {gv : List Place} {R : Place → ARec} {P : Program} {t : Thunk} {q : eval.outcome.Place}
    (hL : ElemLooked gv R P t) (hE : ElemErr nodes heap gv R P t q) : False := by
  rcases hE with ⟨ρ, hρ, -, hn⟩ | ⟨-, u, hu, j, ps, d, σ, rfl, hk, hd, -, hσ, hpre⟩
  · exact hn (hL.1 ρ hρ)
  · rcases hL.2 _ hu j ps rfl hk with hall | ⟨d', σ', hd', he, hin⟩
    · exact hσ (hall σ (List.mem_of_getElem? hd))
    · by_cases hdd : d ≤ d'
      · apply hσ
        apply hin σ
        rw [List.mem_iff_getElem?]
        exact ⟨d, by rw [List.getElem?_take]; simp only [show d < d' + 1 by omega, ↓reduceIte]; exact hd⟩
      · have hm : σ' ∈ ps.take d := by
          rw [List.mem_iff_getElem?]
          exact ⟨d', by rw [List.getElem?_take]; simp only [show d' < d by omega, ↓reduceIte]; exact hd'⟩
        have := (hpre σ' hm).2
        rw [he] at this
        cases this

/-- **`KeysDone` rules out the error of `keys_of_list`.** -/
theorem keysDone_not_err {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {gv : List Place} {R : Place → ARec} {P : Program} {ts : List Thunk} {q : eval.outcome.Place}
    (hD : KeysDone gv R P ts) {i : Nat} {t : Thunk} (hi : ts[i]? = some t)
    (hev : (KR.empty.elems P (repOf R) (ts.take i)).every = true)
    (hE : ElemErr nodes heap gv R P t q) : False := by
  obtain ⟨k, hk, hkk, hL⟩ := hD
  have hil : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
  by_cases hik : i < k
  · have ht : t ∈ ts.take k := by
      rw [List.mem_iff_getElem?]
      exact ⟨i, by rw [List.getElem?_take]; simp only [hik, ↓reduceIte]; exact hi⟩
    exact elemLooked_not_err (hL t ht) hE
  · rcases hkk with hkk | hkk
    · omega
    · rw [(elems_fields P (repOf R) (ts.take i)).1] at hev
      have hsub : ∀ x ∈ ts.take k, x ∈ ts.take i := fun x hx => by
        rw [List.mem_iff_getElem?] at hx ⊢
        obtain ⟨m, hm⟩ := hx
        rw [List.getElem?_take] at hm
        split at hm
        · exact ⟨m, by rw [List.getElem?_take]; simp only [show m < i by omega, ↓reduceIte]; exact hm⟩
        · cases hm
      unfold keysEvery at hev hkk
      rw [List.all_eq_true] at hev
      rw [List.all_eq_false] at hkk
      obtain ⟨x, hx, hnx⟩ := hkk
      exact hnx (hev x (hsub x hx))

/-- The node of `unique` and `index`, and the flag `index`. -/
theorem keyed_node {nodes : List ir.program.Node} {i : Nat} {x l : Expr} {b : Bool}
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) (h : ExprRep nodes i x) :
    ∃ a : Usize, nodes[i]? = some (if b then .Index a else .Unique a) := by
  rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases h with
    | unique h _ => exact ⟨_, h⟩
  · cases h with
    | index h _ => exact ⟨_, h⟩

/-- **`keyed`** (lines 566 to 603), over the records `R` of the places `ps` given. -/
theorem keyed_spec (hraise : KdRaiseAllR) {w : World} {A : Annotations} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place}
    {R : Place → ARec} {place : eval.outcome.Place} {lI : Usize} {Φ : Ir.Frame} {x l : Expr}
    {b : Bool}
    (hW : QWorld w A) (hpe : PureEnvR ctx heap w.ctx) (hn : WfExprs ctx.program.exprs.nodes.val)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ)
    (hsz : ∀ ρ ∈ ps, (R ρ).rep.size + 2 ≤ Usize.max)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val x)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (K : KeyedScan w ps R Φ l (KeyScanRoom w.ctx.prog heap (repOf (hideR ps R)))) :
    eval.query.astep.lists.keyed ctx heap { ctx, reps := rr, limit } place lI ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2 ∧ CellsSmall r.2 ∧
      (∀ q, r.1 = .Err q → KeyedErr ctx.program.exprs.nodes.val r.2 w ps R Φ l q) ∧
      (∀ res, r.1 = .Ok res → AStepOk ctx.program.exprs.nodes.val w ⟨Φ, x⟩ r.2 res) ∧
      (∀ G, (∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) → v.asList? = some ts →
        keyedListGrow w.ctx.prog (repOf (hideR ps R)) ts ≤ G) →
        r.2.cells.val.length ≤ heap.cells.val.length + G) ∧
      (∀ q, r.1 = .Err q → ¬ KeyedDone w ps R Φ l) ∧
      (∀ res, r.1 = .Ok res → KeyedDone w ps R Φ l) ⦄ := by
  classical
  set nodes := ctx.program.exprs.nodes.val with hnodes
  have hw : WfHeap nodes heap := hpe.2.2.1
  have hcs : CellsSmall heap := hpe.2.2.2.2.1
  have word : 2 ^ 30 ≤ Usize.max := by scalar_tac
  obtain ⟨hkey, hlist⟩ := K
  have hxb' : x = .unique l ∨ x = .index l := by
    rcases hxb with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hng := keyed_notGiven hxb'
  have hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩ := ⟨hΦ, hl⟩
  unfold eval.query.astep.lists.keyed
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists
    (rep_of_spec (look := { ctx, reps := rr, limit }) hn hw hrr hrho)
  rw [hr0, bind_ok]
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact ⟨heapExtends_refl _, hw, hcs, fun q' hq' => by cases hq'; exact Or.inl ⟨hrho, hq⟩,
      (fun res hres => by cases hres), fun G _ => Nat.le_add_right _ _,
      fun _ _ hd => hq hd.1, fun res hres => (by cases hres)⟩
  | Ok val =>
  obtain ⟨hρl, hval⟩ := hok0 val rfl
  have hAl := hA _ hρl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨a, hnode⟩ := keyed_node hxb hop
  rw [vec_index_ok _ _ _ hnode, bind_ok]
  refine spec_bind (Pₘ := fun ix => ix = b) (by cases b <;> exact (spec_ok _).mpr rfl) ?_
  rintro ix rfl
  refine spec_bind (gathered_new_spec nodes heap) ?_
  intro g hg0
  refine spec_bind (may_violation_spec hval) ?_
  rintro bm rfl
  by_cases hmp : MayBePresent w ⟨Φ, l⟩
  · -- a `Top` list place
    obtain ⟨p0, hp0⟩ := hAl.top.mpr hmp
    have hmv : (R ⟨Φ, l⟩).rep.mayViolation = true := by rw [hp0]; rfl
    have htp : (R ⟨Φ, l⟩).rep.isTop = true := by rw [hp0]; rfl
    simp only [hmv, ↓reduceIte]
    refine spec_bind (Pₘ := fun g3 => ∃ C, GatheredRep nodes heap g3 C [⟨Φ, l⟩] true ∧
      Exact (Clo (Union (fun _ => False) RV)) C) ?_ ?_
    · refine spec_bind (violation_rep_spec hval) ?_
      intro r1 hr1
      rw [htp] at hr1
      refine spec_bind (gathered_join_rep_spec hw hg0 (B := topR) hr1
        (by rw [size_empty, size_topR]; omega) exact_empty topR_exact) ?_
      rintro g2 ⟨C, hg2, hC, -⟩
      refine spec_mono (gathered_read_spec hn hw hg2 hrho (by simp only [List.length_nil]; omega)) ?_
      rintro g3 ⟨hg3, -⟩
      simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hg3
      exact ⟨C, hg3, hC⟩
    rintro g3 ⟨C, hg3, hC⟩
    refine spec_bind (lists_of_spec hval) ?_
    intro lists hls
    have hnil : lists.val = [] := by
      rw [repLists_top hAl hmp] at hls
      exact List.forall₂_nil_right_iff.mp hls
    refine spec_bind (keyed_loop_nil (lists := lists) (hl := hnil) ..) ?_
    rintro ⟨heap1, g4, need⟩ hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    subst heap1 g4 need
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (gathered_into_result_spec g3) ?_
    rintro res ⟨hr1, hr2⟩
    rw [spec_ok]
    dsimp only
    refine ⟨heapExtends_refl _, hw, hcs, fun q h => (by cases h), fun res' h => ?_,
      fun G _ => Nat.le_add_right _ _, fun q h => (by cases h),
      fun _ _ => ⟨hρl, fun hn => absurd hmp hn⟩⟩
    cases h
    exact ⟨C, [⟨Φ, l⟩], by rw [hr1]; exact hg3.1, by rw [hr2]; exact hg3.2.1.1, hg3.2.1.2.1,
      keyed_top_sets' hxb' hmp hC fun ρ => List.mem_singleton⟩
  · have hpu : ∀ o o', MayOut w ⟨Φ, l⟩ o → MayOut w ⟨Φ, l⟩ o' → o = o' :=
      fun o o' h h' => qWorld_pinned hW (hg _ hρl) hmp h h'
    have hnt : (R ⟨Φ, l⟩).rep.isTop = false := by
      cases h : (R ⟨Φ, l⟩).rep with
      | top p => exact absurd (hAl.top.mp ⟨p, h⟩) hmp
      | single => rfl
      | plain => rfl
    rcases hL : repLists (R ⟨Φ, l⟩).rep with _ | ⟨v, _ | ⟨v2, rest⟩⟩
    · -- no list
      have hnl := keyed_noList hxb' hAl hmp hL
      cases hmv : (R ⟨Φ, l⟩).rep.mayViolation with
      | true =>
        simp only [↓reduceIte]
        have hs := (mayViolation_iff hAl hmp).mp hmv
        refine spec_bind (Pₘ := fun g3 => ∃ C, GatheredRep nodes heap g3 C [⟨Φ, l⟩] true ∧
          Exact (Clo (Union (fun _ => False) (NoneOut w ⟨Φ, l⟩))) C) ?_ ?_
        · refine spec_bind (violation_rep_spec hval) ?_
          intro r1 hr1
          rw [hnt] at hr1
          simp only [Bool.false_eq_true, ↓reduceIte] at hr1
          refine spec_bind (gathered_join_rep_spec hw hg0 hr1
            (by rw [size_empty, size_final]; omega) exact_empty
            (noneOut_exact hmp hpu hs)) ?_
          rintro g2 ⟨C, hg2, hC, -⟩
          refine spec_mono (gathered_read_spec hn hw hg2 hrho (by simp only [List.length_nil]; omega)) ?_
          rintro g3 ⟨hg3, -⟩
          simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hg3
          exact ⟨C, hg3, hC⟩
        rintro g3 ⟨C, hg3, hC⟩
        refine spec_bind (lists_of_spec hval) ?_
        intro lists hls
        have hnil : lists.val = [] := by
          rw [hL] at hls
          exact List.forall₂_nil_right_iff.mp hls
        refine spec_bind (keyed_loop_nil (lists := lists) (hl := hnil) ..) ?_
        rintro ⟨heap1, g4, need⟩ hx
        simp only [Prod.mk.injEq] at hx
        obtain ⟨h1, h2, h3⟩ := hx
        subst heap1 g4 need
        simp only [Std.uncurry_apply_pair]
        refine spec_bind (gathered_into_result_spec g3) ?_
        rintro res ⟨hr1, hr2⟩
        rw [spec_ok]
        dsimp only
        refine ⟨heapExtends_refl _, hw, hcs, fun q h => (by cases h), fun res' h => ?_,
      fun G _ => Nat.le_add_right _ _, fun q h => (by cases h),
      fun _ _ => ⟨hρl, fun _ v' ts' hv' hts' => by
        have := (mem_repLists hAl hmp v').mpr ⟨⟨ts', hts'⟩, hv'⟩
        rw [hL] at this
        cases this⟩⟩
        cases h
        refine ⟨C, [⟨Φ, l⟩], by rw [hr1]; exact hg3.1, by rw [hr2]; exact hg3.2.1.1,
          hg3.2.1.2.1, astepSets_stepOut hng (exact_congr (clo_congr fun o => ?_) hC) fun ρ => ?_⟩
        · simp [RecordJoin.Union, hnl.1 o]
        · rw [List.mem_singleton, hnl.2 ρ]
          simp [hs]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        have hno : ∀ o, ¬ NoneOut w ⟨Φ, l⟩ o := fun o ho => by
          have := (mayViolation_iff hAl hmp).mpr ⟨o, ho⟩
          rw [hmv] at this
          cases this
        refine spec_bind (lists_of_spec hval) ?_
        intro lists hls
        have hnil : lists.val = [] := by
          rw [hL] at hls
          exact List.forall₂_nil_right_iff.mp hls
        refine spec_bind (keyed_loop_nil (lists := lists) (hl := hnil) ..) ?_
        rintro ⟨heap1, g4, need⟩ hx
        simp only [Prod.mk.injEq] at hx
        obtain ⟨h1, h2, h3⟩ := hx
        subst heap1 g4 need
        simp only [Std.uncurry_apply_pair]
        refine spec_bind (gathered_into_result_spec g) ?_
        rintro res ⟨hr1, hr2⟩
        rw [spec_ok]
        dsimp only
        refine ⟨heapExtends_refl _, hw, hcs, fun q h => (by cases h), fun res' h => ?_,
      fun G _ => Nat.le_add_right _ _, fun q h => (by cases h),
      fun _ _ => ⟨hρl, fun _ v' ts' hv' hts' => by
        have := (mem_repLists hAl hmp v').mpr ⟨⟨ts', hts'⟩, hv'⟩
        rw [hL] at this
        cases this⟩⟩
        cases h
        refine ⟨ARep.empty, [], by rw [hr1]; exact hg0.1, by rw [hr2]; exact hg0.2.1.1,
          hg0.2.1.2.1, astepSets_stepOut hng (exact_congr (clo_congr fun o => ?_) exact_empty)
          fun ρ => ?_⟩
        · rw [hnl.1 o]
          exact ⟨False.elim, fun h => hno o h⟩
        · rw [hnl.2 ρ]
          simp only [List.not_mem_nil, false_iff, not_and]
          rintro ⟨o, ho⟩
          exact absurd ho (hno o)
    · -- one list
      have hmem : v ∈ repLists (R ⟨Φ, l⟩).rep := by rw [hL]; simp
      obtain ⟨⟨ts, hts⟩, hmvv⟩ := (mem_repLists hAl hmp v).mp hmem
      have hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v :=
        fun o => ⟨fun h => hpu o _ h hmvv, fun h => h ▸ hmvv⟩
      have hnv : (R ⟨Φ, l⟩).rep.mayViolation = false := by
        cases h : (R ⟨Φ, l⟩).rep.mayViolation with
        | false => rfl
        | true =>
          obtain ⟨o, ho, hno⟩ := (mayViolation_iff hAl hmp).mp h
          exact absurd ((hpin o).mp ho) (fun he => hno v he)
      simp only [hnv, Bool.false_eq_true, ↓reduceIte, bind_ok]
      refine spec_bind (lists_of_spec hval) ?_
      intro lists hls
      rw [hL] at hls
      obtain ⟨vI, hvI, hlv⟩ : ∃ vI : Usize, ValueRep nodes heap vI.val v ∧ lists.val = [vI] := by
        obtain ⟨vI, rest', hvI, hrest, he⟩ := List.forall₂_cons_right_iff.mp hls
        rw [List.forall₂_nil_right_iff.mp hrest] at he
        exact ⟨vI, hvI, he⟩
      obtain ⟨hlen30, hKP, hlast, scanRoom⟩ := hlist v ts hpin hts
      have hK := keys_of_list_spec hraise
        (loopAt ctx.program.exprs.nodes ctx.program.exprs.slots ctx.program.definitions
          ctx.program.measures ctx.program.root ctx.annotations ctx.tables ctx.request ctx.program
          ctx.annotations ctx.tables ctx.request rr limit place.frame place.expr place.frame lI)
        hn hpe (readRepsRep_hide hrr) hW
        (fun ρ hρ => by rw [hideR_of_mem hρ]; exact hA ρ hρ) hg (hide_nodup hw hrr)
        (fun ρ h => hideR_hid h) (fun ρ hρ => by rw [hideR_of_mem hρ]; exact hsz ρ hρ)
        hxb hpin hts hvI hΦ hrho hKP hkey hlast scanRoom hlen30 hg0
      refine spec_bind (keyed_loop_one (lists := lists) (hl := hlv) (hK := hK) ..) ?_
      rintro ⟨heap1, g1, need⟩ ⟨⟨y1, heapy, gy⟩, ⟨-, hgr, herr, hok, hkd⟩, hx⟩
      simp only [Prod.mk.injEq] at hx
      obtain ⟨h1, h2, h3⟩ := hx
      subst heap1 g1 need
      have hx1 := hgr.1
      have hw1 := hgr.2.1
      have hcs1 := hgr.2.2.2 hcs
      have hG1 : ∀ G, (∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) → v.asList? = some ts →
          keyedListGrow w.ctx.prog (repOf (hideR ps R)) ts ≤ G) →
          heapy.cells.val.length ≤ heap.cells.val.length + G := fun G hG => by
        have h1 := hgr.2.2.1
        dsimp only at h1
        have := hG v ts hpin hts
        omega
      cases y1 with
      | Ok u =>
        simp only [needOf, Std.uncurry_apply_pair]
        refine spec_bind (gathered_into_result_spec gy) ?_
        rintro res ⟨hr1, hr2⟩
        rw [spec_ok]
        dsimp only
        have hdone : KeysDone ps (hideR ps R) w.ctx.prog ts := hkd (by cases u; rfl)
        refine ⟨hx1, hw1, hcs1, fun q h => (by cases h), fun res' h => ?_, hG1, fun q h => (by cases h),
          fun _ _ => ⟨hρl, fun _ v' ts' hv' hts' => by
            obtain rfl : v' = v := by simpa using hpu _ _ hv' hmvv
            rw [hts] at hts'
            cases hts'
            exact hdone⟩⟩
        cases h
        obtain ⟨C, rds, any, hgy, hC, hrds, -⟩ := hok (by cases u; rfl)
        exact ⟨C, rds, by rw [hr1]; exact hgy.1, by rw [hr2]; exact hgy.2.1.1, hgy.2.1.2.1,
          astepSets_stepOut hng hC hrds⟩
      | Err q =>
        simp only [needOf, Std.uncurry_apply_pair]
        rw [spec_ok]
        dsimp only
        refine ⟨hx1, hw1, hcs1, fun q' h => ?_, fun res h => (by cases h), hG1,
          fun _ _ ⟨_, hd⟩ => ?_, fun res h => (by cases h)⟩
        · cases h
          exact Or.inr ⟨hρl, v, ts, hpin, hts, (herr q rfl).2⟩
        · obtain ⟨i, t, hi, hev, -, hE⟩ := (herr q rfl).2
          exact keysDone_not_err (hd hmp v ts hmvv hts) hi hev hE
    · -- two lists or more: none, the list place being pinned
      exfalso
      have hnd := repLists_nodup hw hval
      rw [hL] at hnd
      have h1 := ((mem_repLists hAl hmp v).mp (by rw [hL]; simp)).2
      have h2 := ((mem_repLists hAl hmp v2).mp (by rw [hL]; simp)).2
      have hvv : v = v2 := by
        have := hpu _ _ h1 h2
        simpa using this
      subst hvv
      simp at hnd

end Lemma.Link.QueryLists
