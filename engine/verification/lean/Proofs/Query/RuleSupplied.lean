module

public import Proofs.Query.RuleElems
public import Proofs.Query.RustOutcome
public import Proofs.Steps.ListsATop
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenOps

/-! **`World::supplied_rules`** (`world.rs`): what a request that may yet change a `given` may
supply. `astep::supplied_outcomes` gives exactly the outcomes `Supplied`; each is added to the rep
with the elements of its list, and `Top` is joined at the end, as `givenRep` and `suppliedEls` say. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}

/-! ## Raising a violation -/

/-- What raising a violation in the frame of a place needs of the context. -/
def RaiseEnv (ctx : eval.context.Ctx) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧ c.δ = δRust ∧
    TablesRep ctx.program ctx.annotations ctx.tables

theorem raise_one {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap} (hE : RaiseEnv ctx c)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : heap.cells.val.length + 3 < Usize.max) {frame : Usize} {Φ : Frame}
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ) {r : eval.heap.Requirement}
    {q : Requirement} (hq : Lists.RequirementRep ctx.program.exprs.nodes.val heap r q)
    (hqs : HeapSpec.ReqSmall q) :
    ∃ o heap', eval.outcomes.raise ctx heap frame r = .ok (o, heap') ∧ HeapExtends heap heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧ CellsSmall heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o (c.raise Φ q) :=
  Lists.gvRaise_proof ctx heap c frame Φ r q ⟨hE.1, hE.2.1, hwf, hE.2.2.1, hE.2.2.2⟩ hΦ hq hqs hroom hsm

theorem vpush_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w, hw, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x h)
  exact ⟨w, hw, hv⟩

/-! ## `unbound_given` -/

/-- `unbound_given` at a `given`: the type of its member, or none when an argument binds it. -/
theorem unbound_given_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) {place : eval.outcome.Place}
    {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .given l fb⟩) {D : Definition}
    {m : MemberDecl} (hD : P.definitions[Φ.instance.definition]? = some D)
    (hm : D.member l = some m) :
    eval.query.astep.unbound_given ctx heap place ⦃ r =>
      match r with
      | none => Φ.instance.argument l ≠ none
      | some t => Φ.instance.argument l = none ∧ TyRep t m.ty ⦄ := by
  obtain ⟨u, j, hnode, hl⟩ : ∃ u j, ctx.program.exprs.nodes.val[place.expr.val]? =
      some (.Given u j) ∧ NatRep u l := by
    have h := hpl.2
    cases h with
    | givenNone hnode hl => exact ⟨_, _, hnode, hl⟩
    | givenSome hnode hl _ => exact ⟨_, _, hnode, hl⟩
  unfold eval.query.astep.unbound_given
  rw [s1_node_index ctx place _ hnode, bind_ok]
  simp only
  refine spec_bind (gv_frame_instance hpl.1) ?_
  intro inst hinst
  refine spec_bind (gv_instance_argument hinst u) ?_
  intro o ho
  cases o with
  | some t =>
    obtain ⟨T, hT', -⟩ := ho
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, spec_ok]
    rw [← hl.1, hT']
    simp
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [hl.1] at ho
    refine spec_bind (gv_instance_definition hinst) ?_
    intro d hd
    refine spec_bind (given_member hp hT d u) ?_
    intro r hr
    rw [hd.1, hD] at hr
    simp only at hr
    rw [hl.1, hm] at hr
    obtain ⟨mr, rfl, hmr⟩ := hr
    simp only
    rw [HeapSpec.copy_ty_ok, bind_ok, spec_ok]
    exact ⟨ho, hmr.2.1⟩

/-! ## `supplied_outcomes` -/

/-- The rows of a `given` type: a list of instances of one definition, or of rows of one. -/
def RowsOf (T : Ty) (dd : Nat) : Prop := T = .list (.inst {dd}) ∨ T = .list (.row dd)

theorem rowsOf_unique {T : Ty} {a b : Nat} (ha : RowsOf T a) (hb : RowsOf T b) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp_all

/-- The list of the instance that stands for the rows that a request may yet give. -/
def rowsValue (dd : Nat) : Outcome := .val (.list [.ready (.inst (.mk dd rowPath []))])

theorem supplied_iff {w : Late.World} {Φ : Frame} {l : Nat} {T : Ty} (x : Outcome) :
    Supplied w Φ l T x ↔ x = w.ctx.raise Φ (.shape T) ∨ ∃ dd, RowsOf T dd ∧ x = rowsValue dd := by
  constructor
  · intro h
    cases h with
    | shape => exact Or.inl rfl
    | rows hT => exact Or.inr ⟨_, hT, rfl⟩
  · rintro (rfl | ⟨dd, hT, rfl⟩)
    · exact .shape
    · exact .rows hT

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

/-- The list of the possible row, the last part of `supplied_outcomes`. -/
theorem supplied_rows_spec (hwe : WfExprs nodes) (hw : WfHeap nodes heap) {dd1 : Usize} {dd : Nat}
    (hdd : NatRep dd1 dd) {out : alloc.vec.Vec eval.outcome.Outcome} {Os : List Outcome}
    (hout : List.Forall₂ (OutcomeRep nodes heap) out.val Os) (hlen : out.val.length < Usize.max)
    (hroom : heap.cells.val.length + 8 ≤ Usize.max) :
    (do
      let (path, heap3) ← eval.query.astep.row_path heap
      let (row, heap4) ←
        eval.cells.make_instance heap3 dd1 path (alloc.vec.Vec.new eval.heap.Arg)
      let (v, heap5) ← eval.cells.value_inst heap4 row
      let (t1, heap6) ← eval.cells.thunk_ready heap5 v
      let v1 ← eval.copies.one_id t1
      let (i, heap7) ← eval.cells.value_list heap6 v1
      let out1 ← alloc.vec.Vec.push out (eval.outcome.Outcome.Val i)
      ok (out1, heap7)) ⦃ r =>
      Grew nodes heap r.2 5 ∧
        List.Forall₂ (OutcomeRep nodes r.2) r.1.val (Os ++ [rowsValue dd]) ⦄ := by
  have hI := Machine.gvInternAt_of hwe
  unfold eval.query.astep.row_path
  refine spec_bind (Apply.path_push_grew hI hw (by omega) (p := 0#usize) (k := [])
    (s := .Position 0#usize) (g := .position 0) (.nil hw.1) (by simpa [SegRep] using WordRep.of_val 0#usize)) ?_
  rintro ⟨path, heap3⟩ ⟨hg3, hpath⟩
  dsimp only at hg3 hpath
  simp only [uncurry]
  have h3 := hg3.2.2.1
  refine spec_bind (Apply.make_instance_grew hI hg3.2.1 (by omega) hdd hpath
    (args := alloc.vec.Vec.new _) (al := []) .nil (by simp [alloc.vec.Vec.new])) ?_
  rintro ⟨row, heap4⟩ ⟨hg4, hrow⟩
  dsimp only at hg4 hrow
  simp only [uncurry]
  have h4 := hg4.2.2.1
  refine spec_bind (Lists.value_inst_spec heap4 row _ hg4.2.1 (by omega) hrow) ?_
  rintro ⟨v, heap5⟩ ⟨hg5, hv⟩
  dsimp only at hg5 hv
  simp only [uncurry]
  have h5 := hg5.2.2.1
  refine spec_bind (Lists.thunk_ready_spec heap5 v _ hg5.2.1 (by omega) hv) ?_
  rintro ⟨t1, heap6⟩ ⟨hg6, ht⟩
  dsimp only at hg6 ht
  simp only [uncurry]
  have h6 := hg6.2.2.1
  refine spec_bind (s1_one_id t1) ?_
  intro v1 hv1
  refine spec_bind (Lists.value_list_spec heap6 v1 [.ready (.inst (.mk dd rowPath []))]
    hg6.2.1 (by omega) (by rw [hv1]; have := usize_big; simp; omega)
    (by simp [ids, hv1]; exact ht)) ?_
  rintro ⟨i1, heap7⟩ ⟨hg7, hlist⟩
  dsimp only at hg7 hlist
  simp only [uncurry]
  obtain ⟨out1, hpush, hout1⟩ := vpush_ok out (.Val i1) hlen
  simp only [hpush, bind_ok, spec_ok]
  have hg : Grew nodes heap heap7 5 :=
    ((((hg3.trans hg4).trans hg5).trans hg6).trans hg7).mono (by omega)
  refine ⟨hg, ?_⟩
  rw [hout1]
  exact List.rel_append (hout.imp fun _ _ h => heapExtends_outcome hg.1 h) (.cons (.val hlist) .nil)

/-- **`supplied_outcomes`** at a `given` that no argument binds: exactly the outcomes `Supplied`. The
world has possible rows (`rows`) when the member is a list of rows. -/
theorem supplied_outcomes_spec {ctx : eval.context.Ctx} {w : Late.World} (hE : RaiseEnv ctx w.ctx)
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    {place : eval.outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .given l fb⟩)
    (hb : Φ.instance.argument l = none) {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    {rows : Bool} (hrows : ∀ dd, RowsOf m.ty dd → rows = true)
    (hroom : heap.cells.val.length + 12 ≤ Usize.max) :
    eval.query.astep.supplied_outcomes ctx heap place rows ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 8 ∧
      ∃ Os, List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val r.2) r.1.val Os ∧
        ∀ o, o ∈ Os ↔ Supplied w Φ l m.ty o ⦄ := by
  unfold eval.query.astep.supplied_outcomes
  refine spec_bind (unbound_given_spec hE.1 hE.2.2.2 hpl hD hm) ?_
  intro o ho
  cases o with
  | none => exact absurd hb ho
  | some ty =>
    obtain ⟨-, hty⟩ := ho
    simp only [HeapSpec.copy_ty_ok, bind_ok]
    obtain ⟨o1, heap1, hr, hext1, hlen1, hsm1, hwf1, hor⟩ :=
      raise_one hE hw hsm (by omega) hpl.1 (r := .Shape ty) (q := .shape m.ty) hty
        (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens])
    simp only [hr, bind_ok, uncurry]
    obtain ⟨out, hpush, hout⟩ := vpush_ok (alloc.vec.Vec.new eval.outcome.Outcome) o1
      (by simp; scalar_tac)
    simp only [hpush, bind_ok]
    have hg1 : Grew ctx.program.exprs.nodes.val heap heap1 3 :=
      ⟨hext1, hwf1, hlen1, fun _ => hsm1⟩
    have hW : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap1) out.val
        [w.ctx.raise Φ (.shape m.ty)] := by
      rw [hout]; exact .cons hor .nil
    have none_case : (∀ e, ¬ RowsOf m.ty e) →
        (ok (out, heap1) : Result _) ⦃ r =>
          Grew ctx.program.exprs.nodes.val heap r.2 8 ∧
          ∃ Os, List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val r.2) r.1.val Os ∧
            ∀ o, o ∈ Os ↔ Supplied w Φ l m.ty o ⦄ := by
      intro hno
      simp only [spec_ok]
      refine ⟨hg1.mono (by omega), _, hW, fun o => ?_⟩
      rw [supplied_iff, List.mem_singleton]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨dd, h, _⟩ => absurd h (hno dd)⟩
    have some_case : ∀ (dd1 : Usize) (e : Nat), NatRep dd1 e → RowsOf m.ty e →
        (do
          massert rows
          let (path, heap3) ← eval.query.astep.row_path heap1
          let (row, heap4) ←
            eval.cells.make_instance heap3 dd1 path (alloc.vec.Vec.new eval.heap.Arg)
          let (v, heap5) ← eval.cells.value_inst heap4 row
          let (t1, heap6) ← eval.cells.thunk_ready heap5 v
          let v1 ← eval.copies.one_id t1
          let (i, heap7) ← eval.cells.value_list heap6 v1
          let out1 ← alloc.vec.Vec.push out (eval.outcome.Outcome.Val i)
          ok (out1, heap7) : Result _) ⦃ r =>
          Grew ctx.program.exprs.nodes.val heap r.2 8 ∧
          ∃ Os, List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val r.2) r.1.val Os ∧
            ∀ o, o ∈ Os ↔ Supplied w Φ l m.ty o ⦄ := by
      intro dd1 e hdd hR
      rw [hrows e hR]
      simp only [massert, ↓reduceIte, bind_ok]
      refine spec_mono (supplied_rows_spec hE.2.1.1 hwf1 hdd hW
        (by rw [hout]; simp; scalar_tac) (by omega)) ?_
      rintro r ⟨hg, hr'⟩
      refine ⟨(hg1.trans hg).mono (by omega), _, hr', fun o => ?_⟩
      rw [supplied_iff, List.mem_append, List.mem_singleton, List.mem_singleton]
      refine or_congr Iff.rfl ⟨fun h => ⟨e, hR, h⟩, ?_⟩
      rintro ⟨dd, hR', rfl⟩
      rw [rowsOf_unique hR' hR]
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
          have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ds 0#usize =
              ok d0 := Lists.vec_index_ok _ _ _ (by rw [hd0]; rfl)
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

/-! ## The rep and the elements -/

/-- The rep with the outcomes `Os` added in order (`Rep::add`). -/
noncomputable def supAdd (A : ARep) (Os : List Outcome) : ARep :=
  Os.foldl (fun a O => ARep.join eqvV a (ARep.ofOutcome O)) A

/-- The elements of the values among the outcomes `Os` (`add_elements`). -/
def SupEls (Os : List Outcome) (t : Thunk) : Prop :=
  ∃ x, Outcome.val x ∈ Os ∧ t ∈ valEls x

theorem supAdd_snoc (A : ARep) (Os : List Outcome) (O : Outcome) :
    supAdd A (Os ++ [O]) = ARep.join eqvV (supAdd A Os) (ARep.ofOutcome O) := by
  simp [supAdd, List.foldl_append]

/-- A rep that adds no instance and no other value, and is not a rigid value. -/
def NoIO (Y : ARep) : Prop := (∀ r, Y ≠ .single r) ∧ Y.parts.insts = [] ∧ Y.parts.other = []

/-- Joining `Top` forgets the lists: a rep that adds no instance and no other value adds nothing
under `Top`. -/
theorem join_topR_noIO (X : ARep) {Y : ARep} (h : NoIO Y) :
    ARep.Same (ARep.join eqvV (ARep.join eqvV X Y) topR) (ARep.join eqvV X topR) := by
  obtain ⟨hs, hi, ho⟩ := h
  cases Y with
  | single r => exact absurd rfl (hs r)
  | top q =>
    simp only [ARep.parts] at hi ho
    cases X <;>
      simp [ARep.join, topR, AParts.join, AParts.atTop, AParts.empty, ARep.Same, AParts.Same, hi, ho]
  | plain g q =>
    simp only [ARep.parts] at hi ho
    cases X with
    | single r =>
      simp only [ARep.join]
      split_ifs <;>
        simp [topR, AParts.join, AParts.atTop, AParts.empty, ARep.Same, AParts.Same, hi, ho]
    | _ =>
      simp [ARep.join, topR, AParts.join, AParts.atTop, AParts.empty, ARep.Same, AParts.Same, hi, ho]

/-- Outcomes that add no instance and no other value add nothing under `Top`. -/
theorem supAdd_topR {Os : List Outcome} (h : ∀ O ∈ Os, NoIO (ARep.ofOutcome O)) (A : ARep) :
    ARep.Same (ARep.join eqvV (supAdd A Os) topR) (ARep.join eqvV A topR) := by
  induction Os generalizing A with
  | nil => exact ARep.Same.refl _
  | cons O Os ih =>
    have he : supAdd A (O :: Os) = supAdd (ARep.join eqvV A (ARep.ofOutcome O)) Os := rfl
    rw [he]
    exact ARep.Same.trans' (ih (fun O' hO' => h O' (List.mem_cons_of_mem _ hO')) _)
      (join_topR_noIO A (h O List.mem_cons_self))

/-- A list is not rigid. -/
theorem not_rigid_list (ts : List Thunk) : ¬ (Value.list ts).Rigid := by
  intro hr
  cases hr with
  | scalar h => simp [view] at h

theorem rowDef?_eq_some {T : Ty} {dd : Nat} : rowDef? T = some dd ↔ RowsOf T dd := by
  unfold rowDef?
  split
  · rename_i hx
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact Classical.choose_spec hx
    · intro hR; exact rowsOf_unique (Classical.choose_spec hx) hR
  · rename_i hx
    simp only [reduceCtorEq, false_iff]
    exact fun hR => hx ⟨dd, hR⟩

theorem rowDef?_eq_none {T : Ty} : rowDef? T = none ↔ ∀ dd, ¬ RowsOf T dd := by
  unfold rowDef?
  split
  · rename_i hx
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact hx
  · rename_i hx
    simp only [true_iff]
    exact fun dd hR => hx ⟨dd, hR⟩

/-- The outcomes `Supplied` add no instance and no other value: a violation, or a list. -/
theorem noIO_supplied {w : Late.World} {Φ : Frame} {l : Nat} {T : Ty} {o : Outcome}
    (h : Supplied w Φ l T o) : NoIO (ARep.ofOutcome o) := by
  cases h with
  | shape =>
    simp only [Ctx.raise, ARep.ofOutcome]
    split <;> exact ⟨fun r h => (by cases h), rfl, rfl⟩
  | rows hT =>
    simp only [ARep.ofOutcome, not_rigid_list, ↓reduceIte]
    exact ⟨fun r h => (by cases h), rfl, rfl⟩

/-- **The elements of `supplied_rules` are `suppliedEls`**. -/
theorem supEls_iff {w : Late.World} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
    {m : MemberDecl} (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hU : w.Unsettled Φ l m.ty) {Os : List Outcome}
    (hOs : ∀ o, o ∈ Os ↔ Supplied w Φ l m.ty o) (t : Thunk) :
    SupEls Os t ↔ t ∈ suppliedEls w ⟨Φ, .given l fb⟩ := by
  have hmo : memberOf? w Φ.instance l = some m := by simp [memberOf?, hD, hm]
  have hS : SupEls Os t ↔ ∃ dd, RowsOf m.ty dd ∧ t = .ready (.inst (.mk dd rowPath [])) := by
    simp only [SupEls, hOs, supplied_iff]
    constructor
    · rintro ⟨x, hx | ⟨dd, hR, hx⟩, ht⟩
      · simp [Ctx.raise] at hx
      · simp only [rowsValue, Outcome.val.injEq] at hx
        subst hx
        simp only [valEls, Value.asList?, Option.getD_some, List.mem_singleton] at ht
        exact ⟨dd, hR, ht⟩
    · rintro ⟨dd, hR, rfl⟩
      exact ⟨_, Or.inr ⟨dd, hR, rfl⟩, by simp [valEls, Value.asList?]⟩
  rw [hS]
  simp only [suppliedEls, hmo, hb, hU, and_self, ↓reduceIte]
  rcases hrd : rowDef? m.ty with _ | dd0
  · have hno := rowDef?_eq_none.mp hrd
    simp only [List.not_mem_nil, iff_false, not_exists, not_and]
    exact fun dd hR => absurd hR (hno dd)
  · have hR0 := rowDef?_eq_some.mp hrd
    simp only [List.mem_singleton]
    constructor
    · rintro ⟨dd, hR, rfl⟩
      rw [rowsOf_unique hR hR0]
    · rintro rfl
      exact ⟨dd0, hR0, rfl⟩

/-! ## `supplied_rules` -/

/-- **`Rep::add`** of an outcome to a rep that stands for `A` but for the order of its parts. -/
theorem RepOf.add (hw : WfHeap nodes heap) (hfit : Fit heap 64) {a : eval.query.table.Rep}
    {A : ARep} (ha : RepOf nodes heap a A) {o : eval.outcome.Outcome} {O : Outcome}
    (ho : OutcomeRep nodes heap o O) :
    eval.query.table.Rep.add heap a o ⦃ r =>
      RepOf nodes heap r (ARep.join eqvV A (ARep.ofOutcome O)) ⦄ := by
  obtain ⟨C, hC, hCA⟩ := ha
  have h1 := repRep_size hC
  have h3 := usize_big
  unfold Fit at hfit
  refine spec_mono (rep_add_spec hw eqvV (eqvV_iff hw) hC ho (by omega)) ?_
  rintro r ⟨D, hD, hDs⟩
  exact ⟨D, hD, hDs.trans' (hCA.join' eqvV (ARep.Same.refl _))⟩

/-- What the loop of `supplied_rules` gives. -/
def SupPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (Os : List Outcome) (B : ARep)
    (el : eval.query.world.Elems) (E : Thunk → Prop)
    (r : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap × eval.query.table.Rep ×
      eval.query.world.Elems) : Prop :=
  ElemsGrew nodes heap el (fun t => E t ∨ SupEls Os t) (r.1, r.2.1, r.2.2.2) ∧
    ∀ u, r.1 = .Ok u → RepOf nodes r.2.1 r.2.2.1 (ARep.join eqvV (supAdd B Os) topR)

theorem supplied_rules_loop_spec (hw : WfHeap nodes heap) (hfit : Fit heap 64)
    (outs : alloc.vec.Vec eval.outcome.Outcome) {Os : List Outcome}
    (hO : List.Forall₂ (OutcomeRep nodes heap) outs.val Os) {rep : eval.query.table.Rep}
    {B : ARep} (hB : RepOf nodes heap rep B) (el : eval.query.world.Elems) {E : Thunk → Prop}
    (hE : ThunksOf nodes heap el.elems E) :
    eval.query.world.World.supplied_rules_loop heap rep el outs 0#usize ⦃
      SupPost nodes heap Os B el E ⦄ := by
  have hlen : outs.val.length = Os.length := hO.length_eq
  unfold eval.query.world.World.supplied_rules_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.query.table.Rep × eval.query.world.Elems × Usize) =>
      Os.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ Os.length ∧
      ElemsGrew nodes heap el (fun t => E t ∨ SupEls (Os.take q.2.2.2.val) t)
        (.Ok (), q.1, q.2.2.1) ∧
      RepOf nodes q.1 q.2.1 (supAdd B (Os.take q.2.2.2.val)))
  · rintro ⟨h1, rep1, e, i⟩ ⟨hi, ⟨hext, hw1, hsm, hfitk, hfam, hT⟩, hR⟩
    dsimp only at hi hext hw1 hsm hfitk hfam hT hR ⊢
    have hfit1 := hfitk 64 (by omega) hfit
    unfold eval.query.world.World.supplied_rules_loop.body
    dsimp only
    by_cases hlt : i < alloc.vec.Vec.len outs
    · have hil : i.val < outs.val.length := hlt
      have hiv : i.val < Os.length := by omega
      simp only [hlt, ↓reduceIte]
      rw [vec_index_ok (List.getElem?_eq_getElem hil), bind_ok]
      have ho := heapExtends_outcome hext ((List.forall₂_iff_get.mp hO).2 i.val hil hiv)
      simp only [List.get_eq_getElem] at ho
      generalize outs.val[i.val] = o at ho ⊢
      refine spec_bind (hR.add hw1 hfit1 ho) ?_
      intro rep2 hR2
      obtain ⟨i', hi', hi'v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi'' : i'.val = i.val + 1 := by simpa using hi'v
      have htake := List.take_succ_eq_append_getElem hiv
      rw [← supAdd_snoc, ← htake] at hR2
      generalize hOi : Os[i.val] = O at ho htake
      cases ho with
      | @val v x hx =>
        dsimp only
        refine spec_bind (add_elements_spec hw1 hx hT) ?_
        rintro ⟨r, h2, e2⟩ hr
        simp only [uncurry]
        cases r with
        | Err h =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
          exact ⟨hr, fun u hu => by cases hu⟩
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          obtain ⟨hext2, hw2, hsm2, hfit2, hfam2, hT2⟩ := hr
          dsimp only at hext2 hw2 hsm2 hfit2 hfam2 hT2
          rw [hi', bind_ok, spec_ok]
          refine ⟨⟨by dsimp only; omega, ⟨heapExtends_trans hext hext2, hw2,
            fun h => hsm2 (hsm h), fun k hk h => hfit2 k hk (hfitk k hk h), hfam2.trans hfam,
            hT2.congr fun t => ?_⟩, by rw [hi'']; exact hR2.mono hext2⟩, by dsimp only; omega⟩
          rw [hi'', htake]
          simp only [SupEls, List.mem_append, List.mem_singleton]
          constructor
          · rintro (h | ⟨y, hy | hy, ht⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨y, hy, ht⟩)
            · cases hy; exact Or.inr ht
          · rintro ((h | ⟨y, hy, ht⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨y, Or.inl hy, ht⟩
            · exact Or.inr ⟨x, Or.inr rfl, h⟩
      | violation hne hs =>
        dsimp only
        rw [hi', bind_ok, spec_ok]
        refine ⟨⟨by dsimp only; omega, ⟨hext, hw1, hsm, hfitk, hfam, hT.congr fun t => ?_⟩,
          by rw [hi'']; exact hR2⟩, by dsimp only; omega⟩
        rw [hi'', htake]
        simp only [SupEls, List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
    · simp only [hlt, ↓reduceIte]
      have hie : i.val = Os.length := by
        have : ¬ i.val < outs.val.length := hlt
        omega
      rw [hie, List.take_length] at hT hR
      refine spec_bind (parts_empty_spec nodes h1) ?_
      intro pp hpp
      refine spec_bind (hR.join_top hw1 hfit1 hpp) ?_
      intro rep2 hR2
      rw [spec_ok]
      exact ⟨⟨hext, hw1, hsm, hfitk, hfam, hT⟩, fun _ _ => hR2⟩
  · exact ⟨by simp, ⟨heapExtends_refl _, hw, id, fun _ _ h => h, rfl,
      hE.congr fun t => by simp [SupEls]⟩, by simpa [supAdd] using hB⟩

/-- **`World::supplied_rules`** at a `given` that no argument binds and whose value may still change:
the rep is `givenRep`, and the elements gain `suppliedEls`. -/
theorem supplied_rules_spec {w : Late.World} {W : eval.query.world.World}
    (hE : RaiseEnv W.ctx w.ctx) (hN : W.ctx.program.exprs.nodes.val = nodes)
    (hw : WfHeap nodes heap) (hsm : CellsSmall heap) (hfit : Fit heap 16)
    {p : eval.outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hp : PlaceRep nodes heap p ⟨Φ, .given l fb⟩) (hb : Φ.instance.argument l = none)
    {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hU : w.Unsettled Φ l m.ty) (hrows : ∀ dd, RowsOf m.ty dd → W.kind = .Accepting)
    {rep : eval.query.table.Rep} {B : ARep} (hB : RepOf nodes heap rep B)
    {el : eval.query.world.Elems} {E : Thunk → Prop} (hT : ThunksOf nodes heap el.elems E) :
    eval.query.world.World.supplied_rules W heap p rep el ⦃ r => r.2.1 = W ∧
      (∀ h, r.1 = .Err h → h = .Stop .Index) ∧ ∀ u, r.1 = .Ok u →
        HeapExtends heap r.2.2.1 ∧ WfHeap nodes r.2.2.1 ∧ CellsSmall r.2.2.1 ∧ Fit r.2.2.1 24 ∧
        r.2.2.2.2.families = el.families ∧
        ThunksOf nodes r.2.2.1 r.2.2.2.2.elems
          (fun t => E t ∨ t ∈ suppliedEls w ⟨Φ, .given l fb⟩) ∧
        RepOf nodes r.2.2.1 r.2.2.2.1 (givenRep w ⟨Φ, .given l fb⟩ B) ⦄ := by
  subst hN
  have hbig := usize_big
  have hcells : heap.cells.val.length + 12 ≤ Usize.max := by unfold Fit at hfit; omega
  unfold eval.query.world.World.supplied_rules
  obtain ⟨b, hbe, hbk⟩ : ∃ b, eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq W.kind
      .Accepting = ok b ∧ (W.kind = .Accepting → b = true) := by
    cases W.kind <;> simp [eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq,
      eval.query.world.Kind.read_discriminant]
  rw [hbe, bind_ok]
  refine spec_bind (supplied_outcomes_spec hE hw hsm hp hb hD hm
    (fun dd h => hbk (hrows dd h)) hcells) ?_
  rintro ⟨outs, heap1⟩ ⟨hg1, Os, hO, hOs⟩
  dsimp only at hg1 hO
  simp only [uncurry]
  have hfit1 : Fit heap1 64 := (hfit.grew hg1).mono (by omega)
  refine spec_bind (supplied_rules_loop_spec hg1.2.1 hfit1 outs hO (hB.mono hg1.1) el
    (hT.mono hg1.1)) ?_
  rintro ⟨r, heap2, rep2, el2⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [uncurry, spec_ok]
  refine ⟨trivial, ?_, fun u hu => ?_⟩
  · rintro h rfl
    exact h1
  · subst hu
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
    refine ⟨heapExtends_trans hg1.1 a1, a2, a3 (hg1.2.2.2 hsm),
      a4 24 (by omega) ((hfit.grew hg1).mono (by omega)), a5,
      a6.congr fun t => or_congr Iff.rfl (supEls_iff hb hD hm hU hOs t).symm, ?_⟩
    obtain ⟨C, hC, hCs⟩ := h2 () rfl
    refine ⟨C, hC, hCs.trans' ?_⟩
    have hπ : OpenedAt w ⟨Φ, .given l fb⟩ := ⟨l, fb, D, m, rfl, hb, hD, hm, hU⟩
    simp only [givenRep, hπ, ↓reduceIte]
    exact supAdd_topR (fun O hO' => noIO_supplied ((hOs O).mp hO')) B

end Lemma.Link.WorldEnsure
