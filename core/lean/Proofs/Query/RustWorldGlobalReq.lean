module
public import Proofs.Query.RustWorldGlobalRead
public import Proofs.QueryFamilyLists
public import Proofs.Encode.IntakeKey
public import Proofs.Query.RustGraphKnownPrefix

/-! Part C9d of goal 5: the request functions of `world.rs` (`rows_given` against `RowsGiven`). The
context of the world agrees with the program of the world of the model (`CtxAgree`), and its request
is that of the world (`RequestRep`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.QueryDepthW

/-- `World::rows_given` at a `given`; it keeps the heap small. -/
theorem rows_given_of_given_small {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World}
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {pi : eval.outcome.Place} {Φ : Frame} (hf : FrameRep nodes heap pi.frame.val Φ)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (u : Usize) (fb : Option Usize) (l : Nat)
    (ofb : Option Expr) (hnode : W.ctx.program.exprs.nodes.val[pi.expr.val]? = some (.Given u fb))
    {X : Expr} (hX : X = .given l ofb) (hu : NatRep u l) (hfb : fb.isNone = ofb.isNone) :
    eval.query.world.World.rows_given W heap pi ⦃ r =>
      HeapStep nodes heap r.2 ∧ (r.1 = true ↔ Family.RowsGiven w ⟨Φ, X⟩) ∧
        (CellsSmall heap → CellsSmall r.2) ⦄ := by
  unfold eval.query.world.World.rows_given
  rw [gv_index_ok hnode, bind_ok]
  dsimp only
  subst hX
  obtain ⟨hul, hl⟩ := hu
  subst hul
  step with gv_frame_instance hf as ⟨inst, hi⟩
  step with gv_instance_argument hi u as ⟨o, ho⟩
  cases o with
  | some t =>
    simp only [Option.isSome_some, ↓reduceIte, spec_ok]
    obtain ⟨T, hT, -⟩ := ho
    refine ⟨HeapGrow.refl hw 2, ?_, fun h => h⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨l', fb', -, -, -, he, ha, -⟩
    simp only [Expr.given.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rw [hT] at ha
    cases ha
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step with gv_instance_definition hi as ⟨d, hd⟩
    obtain ⟨hdv, -⟩ := hd
    step with given_member hca.prog hca.tables d u as ⟨o1, ho1⟩
    rw [hdv] at ho1
    have hnot : ∀ (hc : ∀ D m, w.ctx.prog.definitions[Φ.instance.definition]? = some D →
        D.member u.val = some m → ∀ dd, ¬ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))),
        ¬ Family.RowsGiven w ⟨Φ, .given u.val ofb⟩ := by
      rintro hc ⟨l', fb', D, m, dd, he, -, hD, hm, hT, -⟩
      simp only [Expr.given.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hc D m hD hm dd hT
    cases hD : w.ctx.prog.definitions[Φ.instance.definition]? with
    | none =>
      rw [hD] at ho1
      subst ho1
      simp only [spec_ok]
      refine ⟨HeapGrow.refl hw 2, ?_, fun h => h⟩
      simp only [Bool.false_eq_true, false_iff]
      exact hnot fun D m h => by rw [hD] at h; cases h
    | some D =>
      rw [hD] at ho1
      dsimp only at ho1
      cases hm : D.member u.val with
      | none =>
        rw [hm] at ho1
        subst ho1
        simp only [spec_ok]
        refine ⟨HeapGrow.refl hw 2, ?_, fun h => h⟩
        simp only [Bool.false_eq_true, false_iff]
        exact hnot fun D' m h h' => by
          rw [hD] at h; cases h; rw [hm] at h'; cases h'
      | some md =>
        rw [hm] at ho1
        obtain ⟨m, rfl, hmr⟩ := ho1
        dsimp only
        step with Encode.row_definition_agree m.ty md.ty hmr.2.1 as ⟨o2, ho2n, ho2s⟩
        cases o2 with
        | none =>
          simp only [Option.isNone_none, ↓reduceIte, spec_ok]
          refine ⟨HeapGrow.refl hw 2, ?_, fun h => h⟩
          simp only [Bool.false_eq_true, false_iff]
          exact hnot fun D' m' h h' dd => by
            rw [hD] at h; cases h; rw [hm] at h'; cases h'; exact ho2n rfl dd
        | some f =>
          obtain hT := ho2s f rfl
          simp only [Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte]
          step with gv_instance_path hi as ⟨path, hpath⟩
          obtain ⟨key, heap1, hpush, hst, hkey⟩ := path_push_step (s := .Label u)
            (g := .label u.val) hwe hw hroom hpath ⟨rfl, hl⟩
          rw [hpush, bind_ok]
          have hreq1 := gv_requestRep_ext hst.1 hreq
          have hrg : ∀ (hreqk : (∃ n, w.ctx.req (Φ.instance.path ++ [.label u.val]) =
              some (.rows n)) ∨ ofb = none), Family.RowsGiven w ⟨Φ, .given u.val ofb⟩ :=
            fun hreqk => ⟨u.val, ofb, D, md, f.val, rfl, ho, hD, hm, hT, hreqk⟩
          have hrg' : Family.RowsGiven w ⟨Φ, .given u.val ofb⟩ →
              (∃ n, w.ctx.req (Φ.instance.path ++ [.label u.val]) = some (.rows n)) ∨
                ofb = none := by
            rintro ⟨l', fb', D', m', dd, he, -, hD', hm', -, hr⟩
            simp only [Expr.given.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact hr
          have hfbn : fb.isNone = true ↔ ofb = none := by
            rw [hfb]
            cases ofb <;> simp
          step with given_request_lookup hst.2.1 hreq1 hkey as ⟨o3, ho3⟩
          rcases ho3 with ⟨rfl, hnone⟩ | ⟨v, y, rfl, hy, hsome⟩
          · dsimp only
            rw [spec_ok]
            refine ⟨hst, ?_, fun hs => path_push_small hw hroom hpath hpush hs⟩
            show fb.isNone = true ↔ _
            rw [hfbn]
            constructor
            · intro h; exact hrg (Or.inr h)
            · intro h
              rcases hrg' h with ⟨n, e⟩ | e
              · rw [show Φ.instance.path ++ [Segment.label u.val] =
                  Φ.instance.path ++ [Segment.label u.val] from rfl, hnone] at e
                cases e
              · exact e
          · dsimp only
            obtain ⟨cv, hcv, hrows⟩ := reqVal_rows hy
            rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hcv, bind_ok]
            cases cv with
            | Rows n =>
              simp only [spec_ok]
              obtain ⟨n', rfl⟩ := hrows.mp ⟨n, rfl⟩
              exact ⟨hst, by simp only [true_iff]; exact hrg (Or.inl ⟨n', hsome⟩),
                fun hs => path_push_small hw hroom hpath hpush hs⟩
            | _ =>
              simp only [spec_ok]
              refine ⟨hst, ?_, fun hs => path_push_small hw hroom hpath hpush hs⟩
              show fb.isNone = true ↔ _
              rw [hfbn]
              have hnr : ∀ n, y ≠ .rows n := fun n e => by
                obtain ⟨_, e'⟩ := hrows.mpr ⟨n, e⟩
                cases e'
              constructor
              · intro h; exact hrg (Or.inr h)
              · intro h
                rcases hrg' h with ⟨n, e⟩ | e
                · rw [hsome] at e
                  cases e
                  exact absurd rfl (hnr n)
                · exact e

/-- **`World::rows_given`**: `RowsGiven` of the place; the heap grows by the key of the member,
and stays small (`CellsSmall`). -/
theorem rows_given_spec_small {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World}
    {W : eval.query.world.World} {heap : eval.heap.Heap} (hn : nodes = W.ctx.program.exprs.nodes.val)
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {pi : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap pi π)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.rows_given W heap pi ⦃ r =>
      HeapStep nodes heap r.2 ∧ (r.1 = true ↔ Family.RowsGiven w π) ∧
        (CellsSmall heap → CellsSmall r.2) ⦄ := by
  obtain ⟨hf, hx⟩ := hp
  obtain ⟨Φ, X⟩ := π
  dsimp only at hf hx
  have hx' : ExprRep W.ctx.program.exprs.nodes.val pi.expr.val X := hn ▸ hx
  cases hx' with
  | givenNone h hl =>
    exact rows_given_of_given_small hwe hca hw hreq hf hroom _ none _ none h rfl hl rfl
  | givenSome h hl he =>
    exact rows_given_of_given_small hwe hca hw hreq hf hroom _ (some _) _ (some _) h rfl hl rfl
  | _ =>
    unfold eval.query.world.World.rows_given
    rw [gv_index_ok (by assumption), bind_ok, spec_ok]
    refine ⟨HeapGrow.refl hw 2, ?_, fun h => h⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨l, fb, -, -, -, he, -⟩
    cases he

/-- **`World::rows_given`**: `RowsGiven` of the place; the heap grows by the key of the member. -/
theorem rows_given_spec {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World}
    {W : eval.query.world.World} {heap : eval.heap.Heap} (hn : nodes = W.ctx.program.exprs.nodes.val)
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {pi : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap pi π)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.rows_given W heap pi ⦃ r =>
      HeapStep nodes heap r.2 ∧ (r.1 = true ↔ Family.RowsGiven w π) ⦄ :=
  spec_mono (rows_given_spec_small hwe hn hca hw hreq hp hroom) fun _ h => ⟨h.1, h.2.1⟩

/-! ## The context of a world against its heap -/

/-- **The context of a world of the Rust against its heap**, the sibling of `WCtx` that is indexed
by the heap: what a rule of the machine reads of the context (`StepEnvCore`: `CtxRep`, `WfCtx`)
beyond `CtxAgree` and `RequestRep`. The annotations stand for those of the world, the program and
the annotations are well formed, the request is well formed in the heap, and `nodes` are the
expressions of the program. Every field but `wfReq` is of the context only, which no function of
the world changes (`Stp.ctx`); `wfReq` is kept when the heap is extended (`wHeap_mono`). -/
structure WHeap (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (w : World) : Prop where
  ann : AnnRep ctx.annotations w.ctx.prog w.ctx.ann
  wfProg : WfProgram ctx.program
  wfAnn : WfAnnotations ctx.annotations
  wfReq : WfRequest heap ctx.request
  nodes : nodes = ctx.program.exprs.nodes.val

theorem wHeap_mono {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap heap' : eval.heap.Heap} {w : World} (hext : HeapExtends heap heap')
    (h : WHeap nodes ctx heap w) : WHeap nodes ctx heap' w :=
  ⟨h.ann, h.wfProg, h.wfAnn, Lemma.Machine.wfRequest_mono hext h.wfReq, h.nodes⟩

theorem WHeap.wfExprs {nodes : List ir.program.Node} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {w : World} (h : WHeap nodes ctx heap w) : WfExprs nodes := by
  rw [h.nodes]; exact h.wfProg.1

/-! ## Keys alike but for their positions -/

/-- Two parts of keys alike: equal, or positions of at least 1. -/
def SegAlike (a b : Segment) : Prop :=
  a = b ∨ ∃ i j, a = .position i ∧ b = .position j ∧ 1 ≤ i ∧ 1 ≤ j

/-- Two keys alike but for their positions of at least 1. -/
def Alike (q q' : Key) : Prop := List.Forall₂ SegAlike q q'

theorem segAlike_symm {a b : Segment} (h : SegAlike a b) : SegAlike b a := by
  rcases h with rfl | ⟨i, j, rfl, rfl, hi, hj⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, i, rfl, rfl, hj, hi⟩

theorem alike_symm {q q' : Key} (h : Alike q q') : Alike q' q := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (segAlike_symm h) ih

/-- The split of a relation of a list that ends in an element. -/
theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {a : List α} {x : α} {l : List β}
    (h : List.Forall₂ R (a ++ [x]) l) : ∃ l0 y, l = l0 ++ [y] ∧ List.Forall₂ R a l0 ∧ R x y := by
  induction a generalizing l with
  | nil =>
    cases h with
    | cons h1 h2 =>
      cases h2
      exact ⟨[], _, rfl, .nil, h1⟩
  | cons s a ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨l0, y, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: l0, y, rfl, .cons h1 h3, h4⟩

theorem forall₂_append_one {α β : Type} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) {x : α} {y : β} (hxy : R x y) : List.Forall₂ R (a ++ [x]) (b ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem segAlike_of_matches {s t t' : Segment} (h : Segment.Matches s t)
    (h' : Segment.Matches s t') : SegAlike t t' := by
  rcases s with l | n | j
  · simp only [Segment.Matches] at h h'
    subst h h'
    exact Or.inl rfl
  · simp only [Segment.Matches] at h h'
    subst h h'
    exact Or.inl rfl
  · rcases j with _ | j
    · obtain ⟨i, rfl, hi⟩ := h
      obtain ⟨i', rfl, hi'⟩ := h'
      exact Or.inr ⟨i, i', rfl, rfl, hi, hi'⟩
    · simp only [Segment.Matches] at h h'
      subst h h'
      exact Or.inl rfl

/-- Two keys that one key matches are alike. -/
theorem alike_of_matches {k q q' : Key} (h : Key.Matches k q) (h' : Key.Matches k q') :
    Alike q q' := by
  induction h generalizing q' with
  | nil => cases h'; exact .nil
  | cons hs _ ih =>
    cases h' with
    | cons hs' h2 => exact .cons (segAlike_of_matches hs hs') (ih h2)

/-- A key with no position `0` matches only itself. -/
theorem matches_eq_of_no_zero {k q : Key} (hz : Segment.position 0 ∉ k) (h : Key.Matches k q) :
    q = k := by
  induction h with
  | nil => rfl
  | @cons s t k' q' hs _ ih =>
    simp only [List.mem_cons, not_or] at hz
    rw [ih hz.2]
    congr 1
    rcases s with l | n | j
    · simp only [Segment.Matches] at hs; exact hs.symm
    · simp only [Segment.Matches] at hs; exact hs.symm
    · rcases j with _ | j
      · exact absurd rfl hz.1
      · simp only [Segment.Matches] at hs; exact hs.symm

theorem zeroToOne_of_no_zero {k : Key} (hz : Segment.position 0 ∉ k) : Demand.zeroToOne k = k := by
  unfold Demand.zeroToOne
  conv_rhs => rw [← List.map_id k]
  apply List.map_congr_left
  intro s hs
  have : s ≠ .position 0 := fun e => hz (e ▸ hs)
  simp [this]

/-- **A site alike a site is a site of the same definition.** -/
theorem site_alike {P : Program} {ev : Evidence} {q : Key} {d : Nat} (h : Site P ev q d) :
    ∀ q', Alike q q' → Site P ev q' d := by
  induction h with
  | root => intro q' hq; cases hq; exact .root
  | @app p d n f args hs ha ih =>
    intro q' hq
    obtain ⟨l0, y, rfl, h0, hy⟩ := forall₂_snoc hq
    rcases hy with rfl | ⟨i, j, hi, -⟩
    · exact .app (ih l0 h0) ha
    · cases hi
  | @row p d0 l f j D m hs hD hm hg ht hj ih =>
    intro q' hq
    rw [show p ++ [Segment.label l, .position j] = (p ++ [.label l]) ++ [.position j] by simp] at hq
    obtain ⟨l1, y2, rfl, h1, hy2⟩ := forall₂_snoc hq
    obtain ⟨l0, y1, rfl, h0, hy1⟩ := forall₂_snoc h1
    rcases hy1 with rfl | ⟨i, j', hi, -⟩
    · obtain ⟨j2, rfl, hj2⟩ : ∃ j2, y2 = .position j2 ∧ 1 ≤ j2 := by
        rcases hy2 with rfl | ⟨i, j2, hi, hj2, -, h2⟩
        · exact ⟨j, rfl, hj⟩
        · exact ⟨j2, hj2, h2⟩
      simpa using Site.row (ih l0 h0) hD hm hg ht hj2
    · cases hi

/-- A member sealed at a key is sealed at a key alike it. -/
theorem sealed_alike {P : Program} {ev : Evidence} (hsr : ev.SitesRight P) {p p' : Key} {l : Nat}
    (h : ev.Sealed p l) (ha : Alike p p') : ev.Sealed p' l := by
  obtain ⟨q, d, n, f, args, rfl, hs, ho, hl⟩ := h
  obtain ⟨q', y, rfl, hq, hy⟩ := forall₂_snoc ha
  rcases hy with rfl | ⟨i, j, hi, -⟩
  · exact ⟨q', d, n, f, args, rfl, (hsr q' d).mpr (site_alike ((hsr q d).mp hs) q' hq), ho, hl⟩
  · cases hi

/-- A key with every position `0` made `N`. -/
def subZero (N : Nat) (k : Key) : Key :=
  k.map fun s => if s = .position 0 then .position N else s

theorem matches_subZero (k : Key) {N : Nat} (hN : 1 ≤ N) : Key.Matches k (subZero N k) := by
  induction k with
  | nil => exact .nil
  | cons s k ih =>
    refine .cons ?_ ih
    rcases s with l | n | j
    · simp [Segment.Matches]
    · simp [Segment.Matches]
    · rcases j with _ | j
      · exact ⟨N, by simp, hN⟩
      · simp [Segment.Matches]

theorem subZero_inj {k : Key} (hz : Segment.position 0 ∈ k) {a b : Nat}
    (h : subZero a k = subZero b k) : a = b := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
  have := congrArg (·[i]?) h
  simp [subZero, List.getElem?_map, hi] at this
  exact this

/-- The keys of a request of the heap are finitely many. -/
theorem req_finite {heap : eval.heap.Heap} {rq : eval.request.Request}
    {f : Key → Option Ir.ReqVal} (h : RequestRep heap rq f) : {k | f k ≠ none}.Finite := by
  have hsub : {k | f k ≠ none} ⊆ ⋃ e ∈ {e | e ∈ rq.entries.val}, {k | PathRep heap e.1.val k} := by
    intro k hk
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
    obtain ⟨i, e, he, hp, -, -⟩ := (h.2.1 k x).mp hx
    exact Set.mem_biUnion (List.mem_of_getElem? he) hp
  refine Set.Finite.subset (Set.Finite.biUnion rq.entries.val.finite_toSet (fun e _ => ?_)) hsub
  exact Set.Subsingleton.finite (fun a ha b hb => given_pathRep_functional ha hb)

/-- A key with a position `0` matches keys that a request with finitely many keys does not give. -/
theorem exists_subZero_none {f : Key → Option Ir.ReqVal} (hfin : {k | f k ≠ none}.Finite)
    {P : Key} (hz : Segment.position 0 ∈ P) (l : Nat) :
    ∃ N, 1 ≤ N ∧ f (subZero N P ++ [.label l]) = none := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  have hinj : Function.Injective (fun n : Nat => subZero (n + 1) P ++ [.label l]) := by
    intro a b hab
    have := subZero_inj hz (List.append_cancel_right hab)
    omega
  exact Set.infinite_range_of_injective hinj
    (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hc (n + 1) (by omega)))

/-! ## `supplies` -/

/-- The keys a world may yet supply, by its kind: those of members that a request can supply, and
when it widens a request, of members with a `given` with no fallback that the request does not
supply (`Ctx.wideningCh`, `Ctx.acceptingCh`). -/
def OpenOf (w : World) (wid : Bool) : Prop :=
  ∀ k, w.Open k ↔ ((wid = true → w.ctx.req k = none ∧ w.ctx.evidence.KeyOfNoFallback w.ctx.prog k) ∧
    w.ctx.evidence.KeyOf w.ctx.prog k)

theorem openOf_widening (c : Ctx) (A : Annotations) (L : Limits) (Ch : Place → Prop) :
    OpenOf (c.wideningCh A L Ch) true := by
  intro k
  simp only [Ctx.wideningCh, forall_const]
  exact ⟨fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩, fun ⟨⟨a, b⟩, d⟩ => ⟨a, b, d⟩⟩

theorem openOf_accepting (c : Ctx) (A : Annotations) (L : Limits) (Ch : Place → Prop) :
    OpenOf (c.acceptingCh A L Ch) false := by
  intro k
  simp only [Ctx.acceptingCh, Bool.false_eq_true, false_implies, true_and]
  rfl

/-- What `supplies` decides of the member `l` of the instance at `P`: the key made `1` is of a
member that a request can supply, and, when the world widens a request, the member has a `given`
with no fallback and its key has a position `0` or is not supplied. -/
def SuppliesD (w : World) (wid : Bool) (P : Key) (l : Nat) : Prop :=
  w.ctx.evidence.KeyOf w.ctx.prog (Demand.zeroToOne P ++ [.label l]) ∧
    (wid = true → (∃ d D m, w.ctx.evidence.site (Demand.zeroToOne P) = some d ∧
      w.ctx.prog.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr = .given l none) ∧
      (Segment.position 0 ∈ P ∨ w.ctx.req (P ++ [.label l]) = none))

/-- **`World.Supplies` is what `supplies` decides**: the site and `Sealed` read a position only as
at least 1, and a key with a position `0` matches keys that the request does not give. -/
theorem supplies_iff {w : World} {wid : Bool} (ho : OpenOf w wid)
    (hfin : {k | w.ctx.req k ≠ none}.Finite) (Φ : Frame) (l : Nat) :
    w.Supplies Φ l ↔ SuppliesD w wid Φ.instance.path l := by
  have hsr := Ctx.sitesRight w.ctx
  set P := Φ.instance.path with hP
  set Z := Demand.zeroToOne P with hZ
  have hmZ : Key.Matches P Z := Demand.matches_zeroToOne P
  have hlab : ∀ y, Segment.Matches (.label l) y → y = .label l := by
    intro y hy; simp only [Segment.Matches] at hy; exact hy.symm
  have hkeyZ : ∀ k0, Key.Matches P k0 →
      w.ctx.evidence.KeyOf w.ctx.prog (k0 ++ [.label l]) →
      w.ctx.evidence.KeyOf w.ctx.prog (Z ++ [.label l]) := by
    intro k0 hm0 hk
    obtain ⟨d, D, m, hs, hD, hm, hg, ht, hn⟩ := (Encode.keyOf_snoc _ _ k0 l).mp hk
    have hal : Alike k0 Z := alike_of_matches hm0 hmZ
    refine (Encode.keyOf_snoc _ _ Z l).mpr ⟨d, D, m, (hsr Z d).mpr
      (site_alike ((hsr k0 d).mp hs) Z hal), hD, hm, hg, ht, fun h => hn ?_⟩
    exact sealed_alike hsr h (alike_symm hal)
  constructor
  · rintro ⟨k, hm, hk⟩
    obtain ⟨k0, y, rfl, hm0, hy⟩ := forall₂_snoc hm
    rw [hlab y hy] at hk
    obtain ⟨hwd, hkey⟩ := (ho _).mp hk
    refine ⟨hkeyZ k0 hm0 hkey, fun hwid => ?_⟩
    obtain ⟨hreq, p, l', d, D, m, he, hs, hD, hm', hmg⟩ := hwd hwid
    have he' := List.append_inj' he (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at he'
    obtain ⟨rfl, rfl⟩ := he'
    refine ⟨⟨d, D, m, (hsr Z d).mpr (site_alike ((hsr _ d).mp hs) Z
      (alike_of_matches hm0 hmZ)), hD, hm', hmg⟩, ?_⟩
    by_cases hz : Segment.position 0 ∈ P
    · exact Or.inl hz
    · rw [matches_eq_of_no_zero hz hm0] at hreq
      exact Or.inr hreq
  · rintro ⟨hkey, hwd⟩
    cases wid with
    | false =>
      exact ⟨Z ++ [.label l], forall₂_append_one hmZ (by simp [Segment.Matches]),
        (ho _).mpr ⟨fun h => absurd h (by simp), hkey⟩⟩
    | true =>
      obtain ⟨⟨d, D, m, hsd, hD, hm, hmg⟩, hor⟩ := hwd rfl
      by_cases hz : Segment.position 0 ∈ P
      · obtain ⟨N, hN, hnone⟩ := exists_subZero_none hfin hz l
        have hmN := matches_subZero P hN
        have hal : Alike Z (subZero N P) := alike_of_matches hmZ hmN
        have hsN : w.ctx.evidence.site (subZero N P) = some d :=
          (hsr _ d).mpr (site_alike ((hsr Z d).mp hsd) _ hal)
        obtain ⟨d1, D1, m1, hs1, hD1, hm1, hg1, ht1, hn1⟩ := (Encode.keyOf_snoc _ _ Z l).mp hkey
        refine ⟨subZero N P ++ [.label l], forall₂_append_one hmN (by simp [Segment.Matches]),
          (ho _).mpr ⟨fun _ => ⟨hnone, subZero N P, l, d, D, m, rfl, hsN, hD, hm, hmg⟩, ?_⟩⟩
        exact (Encode.keyOf_snoc _ _ _ l).mpr ⟨d1, D1, m1,
          (hsr _ d1).mpr (site_alike ((hsr Z d1).mp hs1) _ hal), hD1, hm1, hg1, ht1,
          fun h => hn1 (sealed_alike hsr h (alike_symm hal))⟩
      · have hreq : w.ctx.req (P ++ [.label l]) = none := hor.resolve_left hz
        have hZP : Demand.zeroToOne P = P := zeroToOne_of_no_zero hz
        have hmP : Key.Matches P P := by
          have := Demand.matches_zeroToOne P
          rwa [hZP] at this
        rw [hZP] at hkey hsd
        exact ⟨P ++ [.label l], forall₂_append_one hmP (by simp [Segment.Matches]),
          (ho _).mpr ⟨fun _ => ⟨hreq, P, l, d, D, m, rfl, hsd, hD, hm, hmg⟩, hkey⟩⟩


theorem kidsSum_mono_n (h : eval.heap.Heap) {n : Nat} : ∀ {m : Nat}, n ≤ m → kidsSum h n ≤ kidsSum h m
  | 0, hm => by rw [Nat.le_zero.mp hm]
  | m + 1, hm => by
    rcases Nat.lt_or_ge n (m + 1) with hl | hl
    · have := kidsSum_mono_n h (n := n) (m := m) (by omega)
      rw [kidsSum_succ]
      omega
    · rw [show n = m + 1 by omega]

/-- The cells of a heap that grew by at most `k` cells and cells held. -/
theorem heapGrow_cells {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {k : Nat}
    (hw : WfHeap nodes h) (hg : HeapGrow nodes k h h') :
    h'.cells.val.length ≤ h.cells.val.length + k := by
  have h1 := kidsSum_extend hw hg.1 _ (le_refl _)
  have h2 := kidsSum_mono_n h' hg.1.1.length_le
  have h3 := hg.2.2
  omega

/-- `zero_to_one` adds at most `|k|` cells, of keys. -/
theorem zero_to_one_step {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (path : Usize) (k : Key) (hp : PathRep heap path.val k)
    (hroom : heap.cells.val.length + k.length < Usize.max) :
    ∃ (one : Usize) (heap' : eval.heap.Heap), eval.query.canon.zero_to_one heap path = ok (one, heap') ∧
      HeapGrow nodes k.length heap heap' ∧ PathRep heap' one.val (Demand.zeroToOne k) ∧
      heap'.cells.val.length ≤ heap.cells.val.length + k.length ∧ NewPaths heap heap' := by
  obtain ⟨r, hr, hext, hw', hpr, hlen, hnp⟩ :=
    spec_imp_exists (zero_to_one_kids_spec heap hw path k hp hroom)
  refine ⟨r.1, r.2, hr, ⟨hext, hw', ?_⟩, by rw [← map_zeroToOne]; exact hpr, hlen, hnp⟩
  have hb := kidsSum_bound hw hext (newKidsLe_of_paths hnp 0)
  omega

/-- A path without a zero is already its own normalization. -/
def normCells (k : Key) : Nat := if Segment.position 0 ∈ k then k.length else 0

theorem normCells_le (k : Key) : normCells k ≤ k.length := by
  unfold normCells
  split <;> omega

/-- The first normalization and the subsequent bounded pushes are
separate heap extensions. Only the first can intern shared prefixes. -/
def NormalizedGrowth (nodes : List ir.program.Node) (heap out : eval.heap.Heap)
    (k : Key) (pushes : Nat) : Prop :=
  ∃ mid, HeapExtends heap mid ∧ WfHeap nodes mid ∧ NewPrefixes heap mid (Demand.zeroToOne k) ∧
    HeapExtends mid out ∧ out.cells.val.length ≤ mid.cells.val.length + pushes

/-- Only the first normalization can allocate path segments. Both the
normalized path and the member key survive every return from supplies. -/
theorem supplies_cells_paid {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World} {wid : Bool}
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hw : WfHeap nodes heap)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hkind : W.kind = .Widening ↔ wid = true)
    (ho : OpenOf w wid) {frame l : Usize} {Φ : Frame} (hf : FrameRep nodes heap frame.val Φ)
    (hl : l.val < nameLimit) (hroom : 2 * heap.cells.val.length + 6 ≤ Usize.max)
    (charge : Nat) (paid : normCells Φ.instance.path ≤ charge ∨
      ∃ i, PathRep heap i (Demand.zeroToOne Φ.instance.path)) :
    eval.query.world.World.supplies W heap frame l ⦃ r => r.2.1 = W ∧
      HeapGrow nodes (heap.cells.val.length + 4) heap r.2.2 ∧ (CellsSmall heap → CellsSmall r.2.2) ∧
      (r.1 = true ↔ w.Supplies Φ l.val) ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length + charge + 2 ∧
      NormalizedGrowth nodes heap r.2.2 Φ.instance.path 2 ∧
      (∃ i, PathRep r.2.2 i (Demand.zeroToOne Φ.instance.path)) ∧
      ∃ i, PathRep r.2.2 i (Demand.zeroToOne Φ.instance.path ++ [.label l.val]) ⦄ := by
  have hfin := req_finite hreq
  have hiff := supplies_iff ho hfin Φ l.val
  have hsr := Ctx.sitesRight w.ctx
  unfold eval.query.world.World.supplies
  step with gv_frame_instance hf as ⟨i, hi⟩
  step with gv_instance_path hi as ⟨path, hpath⟩
  have hPl : Φ.instance.path.length < heap.cells.val.length :=
    lt_of_le_of_lt (pathRep_length_le hw hpath) hpath.lt
  obtain ⟨one, heap1, hz, hg1, hone, hc1, hnp1⟩ := zero_to_one_step heap hw path _ hpath (by omega)
  have fresh := zero_to_one_new_spec heap hw path _ hpath (by omega)
  rw [hz, spec_ok, map_zeroToOne] at fresh
  have prefixes : NewPrefixes heap heap1 (Demand.zeroToOne Φ.instance.path) :=
    fresh.2.2.2.2.2
  have charge1 : heap1.cells.val.length ≤ heap.cells.val.length + charge := by
    have hit : (∃ i, PathRep heap i (Demand.zeroToOne Φ.instance.path)) ∨
        Φ.instance.path.length ≤ charge := by
      rcases paid with bound | held
      · unfold normCells at bound
        split at bound
        · exact .inr bound
        · rename_i hz
          exact .inl ⟨_, by rwa [zeroToOne_of_no_zero hz]⟩
      · exact .inl held
    rcases hit with ⟨i, held⟩ | len
    · have kept := QueryGraphKnown.zero_to_one_hit hw path _ hpath (j := i) (by rwa [map_zeroToOne])
      rw [hz, spec_ok] at kept
      have eq : heap1 = heap := kept.1
      rw [eq]
      omega
    · omega
  have hcs1 : CellsSmall heap → CellsSmall heap1 := cellsSmall_of_paths hg1.1 hnp1
  rw [hz, bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨k1, heap2, hpush, hst2, hk1⟩ := path_push_step (s := .Label l) (g := .label l.val) hwe
    hg1.2.1 (by omega) hone ⟨rfl, hl⟩
  have hcs2 : CellsSmall heap → CellsSmall heap2 := fun h =>
    path_push_small hg1.2.1 (by omega) hone hpush (hcs1 h)
  rw [hpush, bind_ok]
  have hc2l1 : heap2.cells.val.length ≤ heap1.cells.val.length + 1 := by
    have := path_push_len (s := .Label l) (g := .label l.val) hwe hg1.2.1 (by omega) hone ⟨rfl, hl⟩ hpush; omega
  have hg2 : HeapGrow nodes (heap.cells.val.length + 4) heap heap2 := (hg1.trans hst2).mono (by omega)
  refine spec_bind (Encode.key_of_member_agree W.ctx heap2 hst2.2.1 k1 _ hca hk1) ?_
  rintro ⟨b, heap3⟩ ⟨hh3, hb⟩
  dsimp only at hh3 hb
  subst heap3
  simp only [uncurry_apply_pair]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨by trivial, hg2, hcs2, ?_, by omega,
      ⟨_, hg1.1, hg1.2.1, prefixes, hst2.1, by omega⟩, ⟨_, gv_pathRep_ext hst2.1 hone⟩, _, hk1⟩
    simp only [false_iff]
    intro hs
    exact absurd (hb.mpr (hiff.mp hs).1) (by simp)
  | true =>
    simp only [↓reduceIte]
    have hK : w.ctx.evidence.KeyOf w.ctx.prog (Demand.zeroToOne Φ.instance.path ++ [.label l.val]) :=
      hb.mp rfl
    cases hW : W.kind with
    | Accepting =>
      have hwid : wid = false := by
        cases wid
        · rfl
        · have := hkind.mpr rfl
          rw [hW] at this
          cases this
      subst hwid
      simp only [spec_ok, true_iff]
      exact ⟨by trivial, hg2, hcs2, hiff.mpr ⟨hK, fun h => by cases h⟩, by omega,
      ⟨_, hg1.1, hg1.2.1, prefixes, hst2.1, by omega⟩, ⟨_, gv_pathRep_ext hst2.1 hone⟩, _, hk1⟩
    | Widening =>
      have hwid : wid = true := hkind.mp hW
      subst hwid
      dsimp only
      have hone2 := gv_pathRep_ext hst2.1 hone
      refine spec_bind (Encode.site_agree W.ctx heap2 hst2.2.1 one _ hca hone2) ?_
      intro o ⟨hon, hos⟩
      refine spec_bind (Pₘ := fun nf => (nf = true ↔ ∃ d D m,
          w.ctx.evidence.site (Demand.zeroToOne Φ.instance.path) = some d ∧
          w.ctx.prog.definitions[d]? = some D ∧ D.member l.val = some m ∧
          m.expr = .given l.val none)) ?_ ?_
      · cases o with
        | none =>
          simp only [spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨d, D, m, hs, -⟩
          exact hon rfl d ((hsr _ d).mp hs)
        | some d =>
          dsimp only
          have hsd : w.ctx.evidence.site (Demand.zeroToOne Φ.instance.path) = some d.val :=
            (hsr _ _).mpr (hos d rfl)
          step with given_member hca.prog hca.tables d l as ⟨o1, ho1⟩
          cases hD : w.ctx.prog.definitions[d.val]? with
          | none =>
            rw [hD] at ho1
            subst ho1
            simp only [spec_ok, Bool.false_eq_true, false_iff]
            rintro ⟨d', D, m, hs, hD', -⟩
            rw [hsd] at hs
            cases hs
            rw [hD] at hD'
            cases hD'
          | some D =>
            rw [hD] at ho1
            dsimp only at ho1
            cases hm : D.member l.val with
            | none =>
              rw [hm] at ho1
              subst ho1
              simp only [spec_ok, Bool.false_eq_true, false_iff]
              rintro ⟨d', D', m, hs, hD', hm', -⟩
              rw [hsd] at hs
              cases hs
              rw [hD] at hD'
              cases hD'
              rw [hm] at hm'
              cases hm'
            | some md =>
              rw [hm] at ho1
              obtain ⟨m, rfl, hmr⟩ := ho1
              dsimp only
              refine spec_mono (given_without_fallback_spec W.ctx m.expr l hmr.2.2.2) ?_
              intro nf hnf
              rw [hnf]
              constructor
              · intro h
                exact ⟨d.val, D, md, hsd, hD, hm, h⟩
              · rintro ⟨d', D', m', hs, hD', hm', h⟩
                rw [hsd] at hs
                cases hs
                rw [hD] at hD'
                cases hD'
                rw [hm] at hm'
                cases hm'
                exact h
      · intro nf hnf
        have hpath2 := gv_pathRep_ext hst2.1 (gv_pathRep_ext hg1.1 hpath)
        have hc2 : heap2.cells.val.length ≤ heap.cells.val.length + Φ.instance.path.length + 2 := by
          have := heapGrow_cells hg1.2.1 hst2; omega
        obtain ⟨key, heap4, hpush4, hst4, hkey4⟩ := path_push_step (s := .Label l)
          (g := .label l.val) hwe hst2.2.1 (by omega) hpath2 ⟨rfl, hl⟩
        have hcs4 : CellsSmall heap → CellsSmall heap4 := fun h =>
          path_push_small hst2.2.1 (by omega) hpath2 hpush4 (hcs2 h)
        rw [hpush4, bind_ok]
        have hk14 := gv_pathRep_ext hst4.1 hk1
        have pushes : heap4.cells.val.length ≤ heap1.cells.val.length + 2 := by
          have := path_push_len (s := .Label l) (g := .label l.val) hwe hst2.2.1 (by omega) hpath2 ⟨rfl, hl⟩ hpush4; omega
        have hc4l : heap4.cells.val.length ≤ heap.cells.val.length + charge + 2 := by omega
        have growth : NormalizedGrowth nodes heap heap4 Φ.instance.path 2 :=
          ⟨_, hg1.1, hg1.2.1, prefixes, heapExtends_trans hst2.1 hst4.1, pushes⟩
        simp only [uncurry_apply_pair]
        have hg4 : HeapGrow nodes (heap.cells.val.length + 4) heap heap4 :=
          ((hg1.trans hst2).trans hst4).mono (by omega)
        cases nf with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨by trivial, hg4, hcs4, ?_, hc4l, growth, ⟨_, gv_pathRep_ext hst4.1 hone2⟩, _, hk14⟩
          simp only [false_iff]
          intro hs
          exact absurd (hnf.mpr ((hiff.mp hs).2 rfl).1) (by simp)
        | true =>
          simp only [↓reduceIte]
          refine spec_bind (has_zero_spec heap4 hst4.2.1 path _ (gv_pathRep_ext hst4.1 hpath2)) ?_
          intro b1 hb1
          subst hb1
          by_cases hzz : Segment.position 0 ∈ Φ.instance.path
          · simp only [hzz, decide_true, ↓reduceIte, spec_ok, true_iff]
            exact ⟨by trivial, hg4, hcs4, hiff.mpr ⟨hK, fun _ => ⟨hnf.mp rfl, Or.inl hzz⟩⟩, hc4l, growth, ⟨_, gv_pathRep_ext hst4.1 hone2⟩, _, hk14⟩
          · simp only [hzz, decide_false, Bool.false_eq_true, ↓reduceIte]
            step with given_request_lookup hst4.2.1
              (gv_requestRep_ext (heapExtends_trans (heapExtends_trans hg1.1 hst2.1) hst4.1) hreq)
              hkey4 as ⟨o3, ho3⟩
            rcases ho3 with ⟨rfl, hnone⟩ | ⟨v, y, rfl, -, hsome⟩
            · exact ⟨hg4, hcs4, iff_of_true rfl
                (hiff.mpr ⟨hK, fun _ => ⟨hnf.mp rfl, Or.inr hnone⟩⟩), hc4l, growth, ⟨_, gv_pathRep_ext hst4.1 hone2⟩, _, hk14⟩
            · refine ⟨hg4, hcs4, iff_of_false (by simp) fun hs => ?_, hc4l, growth, ⟨_, gv_pathRep_ext hst4.1 hone2⟩, _, hk14⟩
              rcases ((hiff.mp hs).2 rfl).2 with h | h
              · exact hzz h
              · rw [hsome] at h
                cases h

/-- **`World::supplies`**: `World.Supplies` of the member `l` of the instance of the frame; the world
is kept and the heap grows by keys: at most `|Φ.instance.path| + 2` cells (rd-run-12: `zero_to_one`
at most one a part of the path, and two `path_push`). -/
theorem supplies_cells_spec {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World} {wid : Bool}
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hw : WfHeap nodes heap)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hkind : W.kind = .Widening ↔ wid = true)
    (ho : OpenOf w wid) {frame l : Usize} {Φ : Frame} (hf : FrameRep nodes heap frame.val Φ)
    (hl : l.val < nameLimit) (hroom : 2 * heap.cells.val.length + 6 ≤ Usize.max) :
    eval.query.world.World.supplies W heap frame l ⦃ r => r.2.1 = W ∧
      HeapGrow nodes (heap.cells.val.length + 4) heap r.2.2 ∧ (CellsSmall heap → CellsSmall r.2.2) ∧
      (r.1 = true ↔ w.Supplies Φ l.val) ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length + Φ.instance.path.length + 2 ∧
      ∃ i, PathRep r.2.2 i (Demand.zeroToOne Φ.instance.path ++ [.label l.val]) ⦄ :=
  spec_mono (supplies_cells_paid hwe hca hw hreq hkind ho hf hl hroom _
    (.inl (normCells_le _))) fun _ ⟨eq, grow, small, result, bound, _, _, key⟩ =>
      ⟨eq, grow, small, result, bound, key⟩

/-- **`World::supplies`** (`supplies_cells_spec` without the count of cells). -/
theorem supplies_spec {nodes : List ir.program.Node} (hwe : WfExprs nodes) {w : World} {wid : Bool}
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hw : WfHeap nodes heap)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hkind : W.kind = .Widening ↔ wid = true)
    (ho : OpenOf w wid) {frame l : Usize} {Φ : Frame} (hf : FrameRep nodes heap frame.val Φ)
    (hl : l.val < nameLimit) (hroom : 2 * heap.cells.val.length + 6 ≤ Usize.max) :
    eval.query.world.World.supplies W heap frame l ⦃ r => r.2.1 = W ∧
      HeapGrow nodes (heap.cells.val.length + 4) heap r.2.2 ∧ (CellsSmall heap → CellsSmall r.2.2) ∧
      (r.1 = true ↔ w.Supplies Φ l.val) ⦄ :=
  spec_mono (supplies_cells_spec hwe hca hw hreq hkind ho hf hl hroom)
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Lemma.Link.QueryWorld
