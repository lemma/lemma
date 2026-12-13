module
public import Proofs.Query.SegmentSpace
public import Proofs.Machine.History

public import Proofs.Query.RustSearchMakers
public import Proofs.Query.RustSearchMember
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenOps
public import Proofs.Steps.ListsIntern
public import Proofs.Encode.IntakePaths2
public import Proofs.Heap.Copy

/-! Part C7a of goal 5 (proof plan 2.5): the `given` rules of `astep.rs` that do not search.

- `unbound_given_spec`: none exactly when an argument binds the member; else its label and type.
- `supplied_outcomes_spec`: the outcomes are exactly `Supplied` (`AStep.supplied`), the violation
  `shape` first.
- `open_reads_outcome_spec`: the violation `shape` of `AStep.openReads`.
- `key_rows` is C9a's `key_rows_spec` (RustWorldDemand.lean). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir

/-- What `unbound_given` gives at a `given` place. -/
def UnboundPost (P : Program) (Φ : Frame) (l : Nat) : Option (Usize × ir.syntax.Ty) → Prop
  | none => Φ.instance.argument l ≠ none
  | some (u, t) => Φ.instance.argument l = none ∧ NatRep u l ∧
      ∃ D m, P.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧ TyRep t m.ty

/-- The `given` of a member that no argument binds is a member of the definition of its instance
(typing; the Rust panics otherwise). -/
def GivenDecl (P : Program) (Φ : Frame) (l : Nat) : Prop :=
  Φ.instance.argument l = none →
    ∃ D m, P.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m

theorem unbound_given_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) {heap : eval.heap.Heap}
    {place : eval.outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .given l fb⟩)
    (hdm : GivenDecl P Φ l) :
    eval.query.astep.unbound_given ctx heap place ⦃ r => UnboundPost P Φ l r ⦄ := by
  obtain ⟨hfr, hex⟩ := hpl
  have key : ∀ (u : Usize) (j : Option Usize), ctx.program.exprs.nodes.val[place.expr.val]? =
      some (.Given u j) → NatRep u l →
      eval.query.astep.unbound_given ctx heap place ⦃ r => UnboundPost P Φ l r ⦄ := by
    intro u j hnode hl
    unfold eval.query.astep.unbound_given
    rw [s1_node_index ctx place _ hnode, bind_ok]
    simp only
    step with gv_frame_instance hfr as ⟨inst, hinst⟩
    step with gv_instance_argument hinst u as ⟨o, ho⟩
    cases o with
    | some t =>
      obtain ⟨T, hT', -⟩ := ho
      simp only [Option.isSome_some, ↓reduceIte, spec_ok, UnboundPost]
      rw [← hl.1, hT']
      simp
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [hl.1] at ho
      step with gv_instance_definition hinst as ⟨d, hd⟩
      obtain ⟨D, m, hD, hm⟩ := hdm ho
      step with given_member hp hT d u as ⟨r, hr⟩
      rw [hd.1, hD] at hr
      simp only at hr
      rw [hl.1, hm] at hr
      obtain ⟨mr, rfl, hmr⟩ := hr
      simp only
      rw [HeapSpec.copy_ty_ok, bind_ok, spec_ok]
      exact ⟨ho, hl, D, m, hD, hm, hmr.2.1⟩
  cases hex with
  | givenNone hnode hl => exact key _ _ hnode hl
  | givenSome hnode hl _ => exact key _ _ hnode hl

/-- The rows of a `given` type: a list of instances of one definition, or of rows of one. -/
def RowsOf (T : Ty) (dd : Nat) : Prop := T = .list (.inst {dd}) ∨ T = .list (.row dd)

theorem rowsOf_unique {T : Ty} {a b : Nat} (ha : RowsOf T a) (hb : RowsOf T b) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp_all

/-- The list of the row at the position `0` of the key of a `given` of rows of `dd`. -/
def rowsValue (Φ : Frame) (l dd : Nat) : Outcome :=
  .val (.list [.ready (.inst (.mk dd (Φ.keyOf l ++ [.position 0]) []))])

abbrev SupOut := alloc.vec.Vec eval.outcome.Outcome × eval.heap.Heap

def SupRowWork (h : eval.heap.Heap) (p : eval.outcome.Place) (u dd limit : Usize)
    (out : alloc.vec.Vec eval.outcome.Outcome) (q : SupOut) : Prop :=
  ∃ inst base key h3 path h4 n,
    eval.cells.frame_instance h p.frame = ok inst ∧ eval.cells.instance_path h inst = ok base ∧
    eval.cells.path_push h base (.Label u) = ok (key,h3) ∧
    eval.cells.path_push h3 key (.Position 0#usize) = ok (path,h4) ∧
    eval.query.astep.key_rows h4 path = ok n ∧
    (q.2.cells.val.length ≤ 2^55 → ∃ segs, QueryWorld.SegmentSpace h4 path segs) ∧
    if n ≤ limit then ∃ row h5 v h6 thunk h7 ids value,
      eval.cells.make_instance h4 dd path (alloc.vec.Vec.new _) = ok (row,h5) ∧
      eval.cells.value_inst h5 row = ok (v,h6) ∧ eval.cells.thunk_ready h6 v = ok (thunk,h7) ∧
      eval.copies.one_id thunk = ok ids ∧ ids.val = [thunk] ∧
      eval.cells.value_list h7 ids = ok (value,q.2) ∧
      alloc.vec.Vec.push out (.Val value) = ok q.1
    else q = (out,h4)

def OutcomeWork (ctx : eval.context.Ctx) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (limit : Usize) (q : SupOut) : Prop :=
  (eval.query.astep.unbound_given ctx h p = ok none ∧ q = (alloc.vec.Vec.new _,h)) ∨
  ∃ u ty o h1 out, eval.query.astep.unbound_given ctx h p = ok (some (u,ty)) ∧
    eval.copies.copy_ty ty = ok ty ∧ eval.outcomes.raise ctx h p.frame (.Shape ty) = ok (o,h1) ∧
    alloc.vec.Vec.push (alloc.vec.Vec.new _) o = ok out ∧ out.val = [o] ∧
    (q = (out,h1) ∨ ∃ dd, SupRowWork h1 p u dd limit out q)

/-- The rows part of `supplied_outcomes`: the list of the row at the position `0` when its path
passes through at most `rows_limit` rows. -/
theorem supplied_rows_spec {ctx : eval.context.Ctx}
    (hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val) {heap : eval.heap.Heap}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) {place : eval.outcome.Place} {Φ : Frame}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ) {u : Usize} {l : Nat}
    (hl : NatRep u l) {dd1 : Usize} {dd : Nat} (hdd : NatRep dd1 dd) (rows_limit : Usize)
    {out : alloc.vec.Vec eval.outcome.Outcome} {W : List Outcome}
    (hout : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) out.val W)
    (hlen : out.val.length < Usize.max)
    (hroom : heap.cells.val.length + 8 ≤ Usize.max) :
    (do
      let «instance» ← eval.cells.frame_instance heap place.frame
      let base ← eval.cells.instance_path heap «instance»
      let (key, heap3) ← eval.cells.path_push heap base (eval.heap.Seg.Label u)
      let (path, heap4) ← eval.cells.path_push heap3 key (eval.heap.Seg.Position 0#usize)
      let i ← eval.query.astep.key_rows heap4 path
      if i <= rows_limit
      then
        let (row, heap5) ← eval.cells.make_instance heap4 dd1 path (alloc.vec.Vec.new eval.heap.Arg)
        let (v, heap6) ← eval.cells.value_inst heap5 row
        let (t1, heap7) ← eval.cells.thunk_ready heap6 v
        let v1 ← eval.copies.one_id t1
        let (i1, heap8) ← eval.cells.value_list heap7 v1
        let out1 ← alloc.vec.Vec.push out (eval.outcome.Outcome.Val i1)
        ok (out1, heap8)
      else ok (out, heap4)) ⦃ r =>
      SupRowWork heap place u dd1 rows_limit out r ∧
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 6 ∧ ∃ W', W'.length ≤ 1 ∧
        List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val r.2) r.1.val (W ++ W') ∧
        ∀ x, x ∈ W' ↔ Key.rows (Φ.keyOf l ++ [.position 0]) ≤ rows_limit.val ∧
          x = rowsValue Φ l dd ⦄ := by
  step with QueryWorld.with_call (gv_frame_instance hfr) as
      ⟨inst, frameCall, hinst⟩
  step with QueryWorld.with_call (gv_instance_path hinst) as
      ⟨base, baseCall, hbase⟩
  step with QueryWorld.with_call (Apply.path_push_grew hI hw (by omega) hbase (s := .Label u) (g := .label l) hl) as
      ⟨key, heap3, keyCall, hg3, hkey⟩
  have h3 := hg3.2.2.1
  step with QueryWorld.with_call (Apply.path_push_grew hI hg3.2.1 (by omega) hkey (s := .Position 0#usize)
    (g := .position 0) (by simp [SegRep, NatRep, nameLimit])) as
      ⟨path, heap4, pathCall, hg4, hpath⟩
  have h4 := hg4.2.2.1
  step with QueryWorld.with_call (QueryWorld.key_rows_spec heap4 hg4.2.1 path _ hpath) as
      ⟨i, rowCount, hi⟩
  have hk : Φ.instance.path ++ [Segment.label l] ++ [Segment.position 0] =
      Φ.keyOf l ++ [.position 0] := rfl
  rw [hk] at hi
  have segments (cap : heap4.cells.val.length ≤ 2^55) :
      ∃ segs, QueryWorld.SegmentSpace heap4 path segs := by
    obtain ⟨segs,_,room,_⟩ := spec_imp_exists (QueryWorld.segmentSpace hg4.2.1 hpath cap)
    exact ⟨_,room⟩
  by_cases hc : i ≤ rows_limit
  · simp only [hc, ↓reduceIte]
    step with QueryWorld.with_call (Apply.make_instance_grew hI hg4.2.1 (by omega) hdd hpath (args := alloc.vec.Vec.new _)
      (al := []) .nil (by simp [alloc.vec.Vec.new])) as
      ⟨row, heap5, makeCall, hg5, hrow⟩
    have h5 := hg5.2.2.1
    step with QueryWorld.with_call (Lists.value_inst_spec heap5 row _ hg5.2.1 (by omega) hrow) as
      ⟨v, heap6, valueCall, hg6, hv⟩
    have h6 := hg6.2.2.1
    step with QueryWorld.with_call (Lists.thunk_ready_spec heap6 v _ hg6.2.1 (by omega) hv) as
      ⟨t1, heap7, readyCall, hg7, ht⟩
    have h7 := hg7.2.2.1
    step with QueryWorld.with_call (s1_one_id t1) as
      ⟨v1, oneCall, hv1⟩
    step with QueryWorld.with_call (Lists.value_list_spec heap7 v1 [.ready (.inst (.mk dd (Φ.keyOf l ++ [.position 0]) []))]
      hg7.2.1 (by omega) (by rw [hv1]; simp) (by simp [ids, hv1]; exact ht)) as
      ⟨i1, heap8, listCall, hg8, hlist⟩
    obtain ⟨out1, hpush, hout1⟩ := vpush_ok out (.Val i1) hlen
    simp only [hpush, bind_ok, spec_ok]
    have hg : Lists.Grew ctx.program.exprs.nodes.val heap heap8 6 :=
      ((((((hg3.trans hg4).trans hg5).trans hg6).trans hg7).trans hg8).mono (by omega))
    refine ⟨?_,hg, [rowsValue Φ l dd], by simp, ?_, fun x => ?_⟩
    · refine ⟨inst,base,key,heap3,path,heap4,i,frameCall,baseCall,keyCall,pathCall,rowCount,
        fun cap => segments (((((hg5.trans hg6).trans hg7).trans hg8).1.length_le).trans cap),?_⟩
      rw [ite_eq_left hc]
      exact ⟨row,heap5,v,heap6,t1,heap7,v1,i1,makeCall,valueCall,readyCall,oneCall,hv1,listCall,hpush⟩
    · rw [hout1]
      exact List.rel_append (hout.imp fun _ _ h => gv_outcomeRep_ext hg.1 h) (.cons (.val hlist) .nil)
    · simp only [List.mem_singleton]
      constructor
      · intro hx; exact ⟨by rw [← hi]; scalar_tac, hx⟩
      · exact fun h => h.2
  · simp only [hc, ↓reduceIte, spec_ok]
    have hg : Lists.Grew ctx.program.exprs.nodes.val heap heap4 6 :=
      (hg3.trans hg4).mono (by omega)
    refine ⟨?_,hg, [], by simp, by simpa using hout.imp fun _ _ h => gv_outcomeRep_ext hg.1 h, fun x => ?_⟩
    · refine ⟨inst,base,key,heap3,path,heap4,i,frameCall,baseCall,keyCall,pathCall,rowCount,segments,?_⟩
      rw [ite_eq_right hc]
    simp only [List.not_mem_nil, false_iff, not_and]
    intro h _
    have : i.val ≤ rows_limit.val := by rw [hi]; exact h
    exact hc (by scalar_tac)

/-- `Supplied`: the violation `shape`, or the list of the row of the rows of `dd`. -/
theorem supplied_iff {c : Ctx} {N : Nat} {Φ : Frame} {l : Nat} {T : Ty} (x : Outcome) :
    Supplied c N Φ l T x ↔ x = c.raise Φ (.shape T) ∨
      ∃ dd, RowsOf T dd ∧ Key.rows (Φ.keyOf l ++ [.position 0]) ≤ N ∧ x = rowsValue Φ l dd := by
  constructor
  · intro h
    cases h with
    | shape => exact Or.inl rfl
    | rows hT hN => exact Or.inr ⟨_, hT, hN, rfl⟩
  · rintro (rfl | ⟨dd, hT, hN, rfl⟩)
    · exact .shape
    · exact .rows hT hN

theorem supplied_close {c : Ctx} {N : Nat} {Φ : Frame} {l : Nat} {T : Ty} {W' : List Outcome}
    (h : ∀ x, x ∈ W' ↔
      ∃ dd, RowsOf T dd ∧ Key.rows (Φ.keyOf l ++ [.position 0]) ≤ N ∧ x = rowsValue Φ l dd) :
    (c.raise Φ (.shape T) :: W').head? = some (c.raise Φ (.shape T)) ∧
      ∀ o, o ∈ c.raise Φ (.shape T) :: W' ↔ Supplied c N Φ l T o := by
  refine ⟨rfl, fun o => ?_⟩
  rw [supplied_iff, List.mem_cons, h]

/-- The elements of a sorted vector of one element. -/
theorem setRep_singleton {v : alloc.vec.Vec Usize} {s : Finset Nat} (hs : SetRep v s) (e : Nat) :
    s = {e} ↔ ids v = [e] := by
  obtain ⟨hp, -, rfl⟩ := hs
  constructor
  · intro h
    have hnd : (ids v).Nodup := hp.imp (fun h => Nat.ne_of_lt h)
    have hperm : (ids v).Perm [e] :=
      (List.perm_ext_iff_of_nodup hnd (List.nodup_singleton e)).mpr fun x => by
        rw [← List.mem_toFinset, h]; simp
    exact List.Perm.eq_singleton hperm
  · intro h; rw [h]; rfl

/-- `supplied_outcomes`: none when an argument binds the `given`; else exactly the outcomes
`Supplied` (`AStep.supplied`), the violation `shape` first, with `rows_limit` the row limit. -/
theorem supplied_outcomes_spec {ctx : eval.context.Ctx} {c : Ctx} (hE : RaiseEnv ctx c)
    (hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val) {heap : eval.heap.Heap}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    {place : eval.outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .given l fb⟩)
    (hdm : GivenDecl c.prog Φ l) (rows_limit : Usize)
    (hroom : heap.cells.val.length + 12 ≤ Usize.max) :
    eval.query.astep.supplied_outcomes ctx heap place rows_limit ⦃ r =>
      OutcomeWork ctx heap place rows_limit r ∧ Lists.Grew ctx.program.exprs.nodes.val heap r.2 9 ∧ r.1.val.length ≤ 2 ∧
      (Φ.instance.argument l ≠ none → r.1.val = []) ∧
      ∀ D m, Φ.instance.argument l = none →
        c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
        ∃ W, List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val r.2) r.1.val W ∧
          W.head? = some (c.raise Φ (.shape m.ty)) ∧
          ∀ o, o ∈ W ↔ Supplied c rows_limit.val Φ l m.ty o ⦄ := by
  unfold eval.query.astep.supplied_outcomes
  step with QueryWorld.with_call (unbound_given_spec hE.1 hE.2.2.2 hpl hdm) as ⟨o, unbound, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨.inl ⟨unbound,rfl⟩,(Lists.Grew.refl hw).mono (by omega), by simp, fun _ => rfl, fun D m hb => absurd hb ho⟩
  | some x =>
    obtain ⟨u, ty⟩ := x
    obtain ⟨hb, hl, D, m, hD, hm, hty⟩ := ho
    simp only [HeapSpec.copy_ty_ok, bind_ok]
    obtain ⟨o1, heap1, hr, hext1, hlen1, hsm1, hwf1, hor⟩ :=
      raise_one hE hw hsm (by omega) hpl.1 (r := .Shape ty) (q := .shape m.ty) hty (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens])
    simp only [hr, bind_ok, Std.uncurry_apply_pair]
    obtain ⟨out, hpush, hout⟩ := vpush_ok (alloc.vec.Vec.new eval.outcome.Outcome) o1 (by simp; scalar_tac)
    simp only [hpush, bind_ok]
    have hg1 : Lists.Grew ctx.program.exprs.nodes.val heap heap1 3 :=
      ⟨hext1, hwf1, hlen1, fun _ => hsm1⟩
    have hW : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap1) out.val
        [c.raise Φ (.shape m.ty)] := by
      rw [hout]; exact .cons hor .nil
    have start (q : SupOut) (finish : q = (out,heap1) ∨
        ∃ dd, SupRowWork heap1 place u dd rows_limit out q) : OutcomeWork ctx heap place rows_limit q :=
      .inr ⟨u,ty,o1,heap1,out,unbound,HeapSpec.copy_ty_ok _,hr,hpush,hout,finish⟩
    have huniq : ∀ D' m', c.prog.definitions[Φ.instance.definition]? = some D' →
        D'.member l = some m' → m' = m := by
      intro D' m' hD' hm'
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rfl
    -- no rows: only the violation `shape`
    have none_case : (∀ e, ¬ RowsOf m.ty e) →
        (ok (out, heap1) : Result _) ⦃ r =>
          OutcomeWork ctx heap place rows_limit r ∧ Lists.Grew ctx.program.exprs.nodes.val heap r.2 9 ∧ r.1.val.length ≤ 2 ∧
          (Φ.instance.argument l ≠ none → r.1.val = []) ∧
          ∀ D m', Φ.instance.argument l = none →
            c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m' →
            ∃ W, List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val r.2) r.1.val W ∧
              W.head? = some (c.raise Φ (.shape m'.ty)) ∧
              ∀ o, o ∈ W ↔ Supplied c rows_limit.val Φ l m'.ty o ⦄ := by
      intro hno
      simp only [spec_ok]
      refine ⟨start _ (.inl rfl),hg1.mono (by omega), by simp [hout], fun h => absurd hb h, fun D' m' _ hD' hm' => ?_⟩
      rw [huniq D' m' hD' hm']
      refine ⟨_, hW, supplied_close (W' := []) fun x => ?_⟩
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      exact fun dd h => absurd h (hno dd)
    have some_case : ∀ (dd1 : Usize) (e : Nat), NatRep dd1 e → RowsOf m.ty e →
        (match some dd1 with
        | none => ok (out, heap1)
        | some dd1 => do
          let «instance» ← eval.cells.frame_instance heap1 place.frame
          let base ← eval.cells.instance_path heap1 «instance»
          let (key, heap3) ← eval.cells.path_push heap1 base (eval.heap.Seg.Label u)
          let (path, heap4) ← eval.cells.path_push heap3 key (eval.heap.Seg.Position 0#usize)
          let i ← eval.query.astep.key_rows heap4 path
          if i <= rows_limit
          then
            let (row, heap5) ← eval.cells.make_instance heap4 dd1 path
              (alloc.vec.Vec.new eval.heap.Arg)
            let (v, heap6) ← eval.cells.value_inst heap5 row
            let (t1, heap7) ← eval.cells.thunk_ready heap6 v
            let v1 ← eval.copies.one_id t1
            let (i1, heap8) ← eval.cells.value_list heap7 v1
            let out1 ← alloc.vec.Vec.push out (eval.outcome.Outcome.Val i1)
            ok (out1, heap8)
          else ok (out, heap4) : Result _) ⦃ r =>
          OutcomeWork ctx heap place rows_limit r ∧ Lists.Grew ctx.program.exprs.nodes.val heap r.2 9 ∧ r.1.val.length ≤ 2 ∧
          (Φ.instance.argument l ≠ none → r.1.val = []) ∧
          ∀ D m', Φ.instance.argument l = none →
            c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m' →
            ∃ W, List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val r.2) r.1.val W ∧
              W.head? = some (c.raise Φ (.shape m'.ty)) ∧
              ∀ o, o ∈ W ↔ Supplied c rows_limit.val Φ l m'.ty o ⦄ := by
      intro dd1 e hdd hR
      apply spec_mono (supplied_rows_spec hI hwf1 (HeapSpec.heapExtends_frame hext1 hpl.1) hl hdd rows_limit
        hW (by simp [hout]; scalar_tac) (by omega))
      rintro r ⟨work, hg, W', hW1, hr', hW'⟩
      have hlenr : r.1.val.length ≤ 2 := by
        have := hr'.length_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      refine ⟨start _ (.inr ⟨_,work⟩),(hg1.trans hg).mono (by omega), hlenr, fun h => absurd hb h,
        fun D' m' _ hD' hm' => ?_⟩
      rw [huniq D' m' hD' hm']
      rw [List.singleton_append] at hr'
      refine ⟨_, hr', supplied_close (W' := W') fun x => ?_⟩
      rw [hW']
      constructor
      · rintro ⟨hN, rfl⟩; exact ⟨e, hR, hN, rfl⟩
      · rintro ⟨dd, hR', hN, rfl⟩
        rw [rowsOf_unique hR' hR]
        exact ⟨hN, rfl⟩
    have notRows : ∀ {T : Ty}, (∀ e, T ≠ .list (.inst {e})) → (∀ e, T ≠ .list (.row e)) →
        ∀ e, ¬ RowsOf T e := fun h1 h2 e h => h.elim (h1 e) (h2 e)
    rcases ty with te | te | ⟨tv, tps⟩
    · simp only [bind_ok]
      exact none_case (notRows (fun e h => by rw [h] at hty; exact hty)
        (fun e h => by rw [h] at hty; exact hty))
    · cases te with
      | Inst ds =>
        obtain ⟨s, hs, hsr⟩ : ∃ s, m.ty = .list (.inst s) ∧ SetRep ds s := by
          rcases hmt : m.ty with f | f | f <;> rw [hmt] at hty <;> try exact hty.elim
          cases f <;> try exact hty.elim
          exact ⟨_, rfl, hty⟩
        by_cases h1 : alloc.vec.Vec.len ds = 1#usize
        · have hl1 : ds.val.length = 1 := by
            have := congrArg UScalar.val h1; simpa using this
          obtain ⟨d0, hd0⟩ : ∃ d0, ds.val = [d0] := List.length_eq_one_iff.mp hl1
          have hidx : ds.index_usize 0#usize = ok d0 := Lists.vec_index_usize_ok _ _ _ (by rw [hd0]; rfl)
          simp only [h1, ↓reduceIte, hidx, bind_ok]
          have hids : ids ds = [d0.val] := by simp [ids, hd0]
          refine some_case d0 d0.val ⟨rfl, hsr.2.1 _ (by rw [hids]; simp)⟩ (Or.inl ?_)
          rw [hs, (setRep_singleton hsr d0.val).mpr hids]
        · simp only [h1, ↓reduceIte, bind_ok]
          refine none_case (notRows (fun e h => ?_) (fun e h => by rw [hs] at h; cases h))
          rw [hs] at h
          simp only [Ty.list.injEq, Elem.inst.injEq] at h
          have := (setRep_singleton hsr e).mp h
          apply h1
          have hlen : ds.val.length = 1 := by
            have := congrArg List.length this; simpa [ids] using this
          scalar_tac
      | Row d =>
        simp only [bind_ok]
        obtain ⟨e, hs, hde⟩ : ∃ e, m.ty = .list (.row e) ∧ NatRep d e := by
          rcases hmt : m.ty with f | f | f <;> rw [hmt] at hty <;> try exact hty.elim
          cases f <;> try exact hty.elim
          exact ⟨_, rfl, hty⟩
        exact some_case d e hde (Or.inr hs)
      | _ =>
        simp only [bind_ok]
        exact none_case (notRows (fun e h => by rw [h] at hty; exact hty)
          (fun e h => by rw [h] at hty; exact hty))
    · simp only [bind_ok]
      exact none_case (notRows (fun e h => by rw [h] at hty; exact hty)
        (fun e h => by rw [h] at hty; exact hty))

/-- `open_reads_outcome`: none when an argument binds the `given`; else the violation `shape` of
`AStep.openReads`. -/
theorem open_reads_outcome_spec {ctx : eval.context.Ctx} {c : Ctx} (hE : RaiseEnv ctx c)
    {heap : eval.heap.Heap} (hw : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    {place : eval.outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .given l fb⟩)
    (hdm : GivenDecl c.prog Φ l) (hroom : heap.cells.val.length + 3 < Usize.max) :
    eval.query.astep.open_reads_outcome ctx heap place ⦃ r =>
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 3 ∧
      (Φ.instance.argument l ≠ none → r.1 = none) ∧
      ∀ D m, Φ.instance.argument l = none →
        c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
        ∃ o, r.1 = some o ∧ OutcomeRep ctx.program.exprs.nodes.val r.2 o (c.raise Φ (.shape m.ty)) ⦄ := by
  unfold eval.query.astep.open_reads_outcome
  step with unbound_given_spec hE.1 hE.2.2.2 hpl hdm as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨(Lists.Grew.refl hw).mono (by omega), fun _ => trivial, fun D m hb => absurd hb ho⟩
  | some x =>
    obtain ⟨u, ty⟩ := x
    obtain ⟨hb, hl, D, m, hD, hm, hty⟩ := ho
    obtain ⟨o1, heap1, hr, hext1, hlen1, hsm1, hwf1, hor⟩ :=
      raise_one hE hw hsm hroom hpl.1 (r := .Shape ty) (q := .shape m.ty) hty (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens])
    simp only [hr, bind_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨⟨hext1, hwf1, hlen1, fun _ => hsm1⟩, fun h => absurd hb h,
      fun D' m' _ hD' hm' => ⟨_, rfl, ?_⟩⟩
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact hor

end Lemma.Link.QuerySearch
