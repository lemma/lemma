module

public import Proofs.Query.RustLists2LookCopy
public import Proofs.Query.RustLists1Over
public import Proofs.Steps.KeyedPlaces
public import Proofs.Steps.KeyedRaiseAllR

/-! **The places that `unique` and `index` read for the elements of their list**, as
`astep/lists.rs` collects them (`key_places`, `instance_keys`, `element_keys`, `keys_of_list`).

- `valOk`, `valKeys`: whether a value is an instance whose key places all have an outcome, and the
  key places of such an instance; `elemOk`, `elemReads`: whether an element may be keyed, and the
  places it reads, its own and the key places of the instances it may be.
- `RunRep`: a `KeyRun` stands for the places read, and says whether one of them is `Top`.
- `KeyMiss`: a place that the collection asks for: the place of an element, or a key place of an
  instance that an element may be, not given.
- `keys_of_list_spec`: an error is a place missed or the room; otherwise either every element may be
  keyed and the run holds what they read, or one may not. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Link.WorldEnsure (table_room_spec)

/-! ## What an element reads -/

/-- The value `u` is an instance whose key places all have an outcome. -/
def valOk (P : Program) (R : Place → ARep) : Value → Bool
  | .inst j => match keyPlaces P j with
    | some ps => ps.all (fun p => !(R p).isEmptyB)
    | none => false
  | _ => false

/-- The key places of the value `u`, an instance whose key places all have an outcome. -/
def valKeys (P : Program) (R : Place → ARep) (u : Value) : List Place :=
  match u with
  | .inst j => match keyPlaces P j with
    | some ps => if ps.all (fun p => !(R p).isEmptyB) then ps else []
    | none => []
  | _ => []

/-- The values whose instances `element_keys` takes for an element. -/
def elemVals (R : Place → ARep) : Thunk → List Value
  | .ready u => [u]
  | .pending e Ψ => (R ⟨Ψ, e⟩).parts.insts.map .inst

/-- An element may be keyed: it may be a violation, or an instance whose key places all have an
outcome. -/
def elemOk (P : Program) (R : Place → ARep) (t : Thunk) : Bool :=
  elemViolation R t || (elemVals R t).any (valOk P R)

/-- The places that an element reads: its own, and the key places of the instances it may be. -/
def elemReads (P : Program) (R : Place → ARep) (t : Thunk) : List Place :=
  t.reads ++ (elemVals R t).flatMap (valKeys P R)

/-- **The key places that `instance_keys` looks up are given**: all of them, or those up to and with
the first whose set is empty (`reps_in_order`). -/
def KeysLooked (gv : List Place) (R : Place → ARec) (ps : List Place) : Prop :=
  (∀ σ ∈ ps, σ ∈ gv) ∨
    ∃ d σ, ps[d]? = some σ ∧ (R σ).rep.isEmptyB = true ∧ ∀ σ' ∈ ps.take (d + 1), σ' ∈ gv

/-- The places that `element_keys` looks up are given. -/
def ElemLooked (gv : List Place) (R : Place → ARec) (P : Program) (t : Thunk) : Prop :=
  (∀ ρ ∈ t.reads, ρ ∈ gv) ∧ ∀ u ∈ elemVals (repOf R) t, ∀ j ps, u = .inst j →
    keyPlaces P j = some ps → KeysLooked gv R ps

/-- A place that `element_keys` needs and that is not given. -/
def KeyMiss (gv : List Place) (R : Place → ARec) (P : Program) (t : Thunk) (σ : Place) : Prop :=
  σ ∉ gv ∧ (σ ∈ t.reads ∨ (∀ ρ ∈ t.reads, ρ ∈ gv) ∧ ∃ j ps, Value.inst j ∈ elemVals (repOf R) t ∧
    keyPlaces P j = some ps ∧ σ ∈ ps)

/-- An error that is a stop for the indices or a need of a place of `S`. -/
def HaltOf (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S : Place → Prop) :
    eval.query.table.Halt → Prop
  | .Stop s => s = .Index
  | .Need q => ∃ σ, PlaceRep nodes heap q σ ∧ S σ

theorem HaltOf.mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {S T : Place → Prop} {e : eval.query.table.Halt} (h : HaltOf nodes heap S e)
    (hx : HeapExtends heap heap') (hST : ∀ σ, S σ → T σ) : HaltOf nodes heap' T e := by
  cases e with
  | Stop s => exact h
  | Need q =>
    obtain ⟨σ, hq, hs⟩ := h
    exact ⟨σ, placeRep_mono (nodesMono_refl _) hx hq, hST σ hs⟩

/-- A `KeyRun` of the Rust holds the places `rds`; `top0` says whether a place read before may have
a `present` source. -/
def RunRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (R : Place → ARep) (top0 : Bool)
    (run : eval.query.astep.lists.KeyRun) (rds : List Place) : Prop :=
  List.Forall₂ (PlaceRep nodes heap) run.reads.val rds ∧
    run.any_top = (top0 || rds.any fun p => (R p).isTop)

theorem RunRep.mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {R : Place → ARep} {top0 : Bool} {run : eval.query.astep.lists.KeyRun} {rds : List Place}
    (h : RunRep nodes heap R top0 run rds) (hx : HeapExtends heap heap') :
    RunRep nodes heap' R top0 run rds :=
  ⟨h.1.imp fun _ _ hp => placeRep_mono (nodesMono_refl _) hx hp, h.2⟩

/-- The heap with `a` more cells, or up to the room checked. -/
def CellsTo (heap heap' : eval.heap.Heap) (a : Nat) : Prop :=
  heap'.cells.val.length ≤ heap.cells.val.length + a ∨ heap'.cells.val.length ≤ Usize.max / 8 + 1

theorem kept_pureEnv {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx}
    (h : PureEnvR ctx heap c) (hg : Kept ctx.program.exprs.nodes.val heap heap') :
    PureEnvR ctx heap' c :=
  ⟨h.1, h.2.1, hg.2.1, h.2.2.2.1, hg.2.2, h.2.2.2.2.2⟩

theorem mapM_some_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | x :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hr : l.mapM f with
      | none => simp [hx, hr] at h
      | some r' =>
        have h' : y :: r' = r := by simpa [hx, hr] using h
        subst h'
        simp [mapM_some_length f l r' hr]

/-- The key places of an instance are as many as its key. -/
theorem keyLen_of_keyPlaces {P : Program} {j : Instance} {ps : List Place}
    (h : keyPlaces P j = some ps) : P.keyLen j.definition = some ps.length := by
  unfold keyPlaces at h
  unfold Program.keyLen
  cases hD : P.definitions[j.definition]? with
  | none => simp [hD] at h
  | some D =>
    simp only [hD, Option.bind_some] at h
    simp [mapM_some_length _ _ _ h]

/-! ## `key_places` -/

/-- **`key_places`**: the key places of an instance, or the stop for the room. -/
theorem key_places_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hpe : PureEnvR ctx heap c) {inst : Usize} {I : Instance}
    (hI : InstanceRep ctx.program.exprs.nodes.val heap inst.val I) {ps : List Place}
    (hps : keyPlaces c.prog I = some ps) :
    eval.query.astep.lists.key_places ctx heap inst ⦃ r =>
      Kept ctx.program.exprs.nodes.val heap r.2 ∧ CellsTo heap r.2 0 ∧
      (∀ e, r.1 = .Err e → e = .Stop .Index) ∧
      ∀ keys, r.1 = .Ok keys → List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) keys.val ps ⦄ := by
  set nodes := ctx.program.exprs.nodes.val with hnodes
  have hkl := keyLen_of_keyPlaces hps
  unfold eval.query.astep.lists.key_places
  obtain ⟨len, hlen, hlenv⟩ := spec_imp_exists
    (kd_key_len_spec ctx heap c.prog hpe.1 inst I hI (by rw [hkl]; rfl))
  rw [hlen, bind_ok]
  have hlen' : len.val = ps.length := by rw [hkl] at hlenv; simp at hlenv; omega
  unfold eval.query.astep.lists.key_places_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize =>
      ps.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ ps.length ∧ Kept nodes heap x.1 ∧ CellsTo heap x.1 0 ∧
      List.Forall₂ (PlaceRep nodes x.1) x.2.1.val (ps.take x.2.2.val))
  · rintro ⟨h, keys, m⟩ ⟨hm, hg, hc, hk⟩
    simp only at hm hg hc hk ⊢
    unfold eval.query.astep.lists.key_places_loop.body
    by_cases hlt : m < len
    · have hlt' : m.val < ps.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      refine spec_bind (table_room_spec _) ?_
      intro r1 hr1
      cases r1 with
      | Err e =>
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        exact ⟨hg, hc, fun e' he' => by cases he'; exact hr1, fun _ h' => by cases h'⟩
      | Ok u =>
      have hcap : h.cells.val.length ≤ Usize.max / 8 := by simpa using hr1
      simp only [QueryWorld.branch_ok', bind_ok]
      have hbig : 4294967295 ≤ Usize.max := by scalar_tac
      obtain ⟨p, h', hkp, hx, hw', hcs', hl', hp⟩ :=
        keyPlace_at (kept_pureEnv hpe hg) (by omega)
          (instanceRep_mono (nodesMono_refl _) hg.1 hI) hps hlt'
      have hkp' : eval.keyed.key_place (eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables
          ctx.request) h inst m = ok (p, h') := hkp
      rw [hkp', bind_ok]
      simp only [Std.uncurry_apply_pair]
      have hkl : keys.val.length = m.val := by
        have := hk.length_eq
        simp only [List.length_take] at this
        omega
      obtain ⟨keys1, hke, hkeys1⟩ := QueryDecide.push_ok' keys p (by scalar_tac)
      rw [hke, bind_ok]
      obtain ⟨m1, hme, hm1⟩ := Cursor.usize_succ (k := m) (by scalar_tac)
      rw [hme, bind_ok, spec_ok]
      refine ⟨⟨by dsimp only; omega, hg.trans ⟨hx, hw', hcs'⟩, ?_, ?_⟩, by dsimp only; omega⟩
      · unfold CellsTo; dsimp only; omega
      · dsimp only
        rw [hkeys1, hm1, take_succ_of (List.getElem?_eq_getElem hlt')]
        exact List.rel_append (hk.imp fun _ _ hq => placeRep_mono (nodesMono_refl _) hx hq)
          (.cons (hp _ (List.getElem?_eq_getElem hlt')) .nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : m.val = ps.length := by scalar_tac
      rw [hin, List.take_length] at hk
      exact ⟨hg, hc, fun _ h' => (by cases h'), fun ks h' => by cases h'; exact hk⟩
  · exact ⟨by simp, Kept.refl hpe.2.2.1 hpe.2.2.2.2.1, by unfold CellsTo; dsimp only; omega,
      by simp [alloc.vec.Vec.new]⟩

/-! ## `instance_keys` -/

/-- What `reps_in_order` gives decides whether every key place has an outcome. -/
theorem looked_all {R : Place → ARec} {ps : List Place} {m : Nat}
    (hstop : m = ps.length ∨ ∃ σ, ps[m - 1]? = some σ ∧ 0 < m ∧ (R σ).rep.isEmptyB = true) :
    ((ps.take m).map fun σ => (R σ).rep).all (fun a => !a.isEmptyB) =
      ps.all (fun p => !(R p).rep.isEmptyB) := by
  rcases hstop with rfl | ⟨σ, hσ, hm, he⟩
  · simp [List.all_map, Function.comp_def]
  · have h1 : ps.all (fun p => !(R p).rep.isEmptyB) = false := by
      rw [Bool.eq_false_iff]
      intro hall
      have := List.all_eq_true.mp hall σ (List.mem_of_getElem? hσ)
      simp [he] at this
    rw [h1, Bool.eq_false_iff]
    intro hall
    have hmem : σ ∈ ps.take m := List.mem_iff_getElem?.mpr ⟨m - 1, by
      rw [List.getElem?_take]; simp only [show m - 1 < m by omega, ↓reduceIte]; exact hσ⟩
    have := List.all_eq_true.mp hall _ (List.mem_map_of_mem (f := fun σ => (R σ).rep) hmem)
    simp [he] at this

theorem ite_ok_or (b x : Bool) :
    (if b = true then (ok true : Result Bool) else ok x) = ok (b || x) := by
  cases b <;> rfl

/-- **`instance_keys`** of the value id `x` of a value `u`: an instance whose key places all have an
outcome adds them to the run. -/
theorem instance_keys_spec (look : eval.query.astep.Look) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs look.ctx.program.exprs.nodes.val) (hpe : PureEnvR look.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {x : Usize} {u : Value} (hx : ValueRep look.ctx.program.exprs.nodes.val heap x.val u)
    {run : eval.query.astep.lists.KeyRun} {top0 : Bool} {rds : List Place}
    (hrun : RunRep look.ctx.program.exprs.nodes.val heap (repOf R) top0 run rds)
    (hKP : ∀ j, u = .inst j → ∃ ps, keyPlaces c.prog j = some ps) :
    eval.query.astep.lists.instance_keys heap look x run ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧ CellsTo heap r.2.1 0 ∧
      (∀ e, r.1 = .Err e → HaltOf look.ctx.program.exprs.nodes.val r.2.1 (fun σ => σ ∉ gv ∧
        ∃ j ps, u = .inst j ∧ keyPlaces c.prog j = some ps ∧ σ ∈ ps) e) ∧
      (∀ b, r.1 = .Ok b → b = valOk c.prog (repOf R) u ∧ r.2.2.every = run.every ∧
        RunRep look.ctx.program.exprs.nodes.val r.2.1 (repOf R) top0 r.2.2
          (rds ++ valKeys c.prog (repOf R) u) ∧
        ∀ j ps, u = .inst j → keyPlaces c.prog j = some ps → KeysLooked gv R ps) ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  unfold eval.query.astep.lists.instance_keys
  have hw := hpe.2.2.1
  have hcs := hpe.2.2.2.2.1
  have hc0 : CellsTo heap heap 0 := by unfold CellsTo; omega
  by_cases hu : ∃ I, u = .inst I
  · obtain ⟨I, rfl⟩ := hu
    obtain ⟨ps, hps⟩ := hKP I rfl
    obtain ⟨o, ho, k, rfl, hk⟩ := spec_imp_exists
      (kd_instance_of_value_inst (nodes := nodes) heap x I hx)
    rw [ho, bind_ok]
    dsimp only
    refine spec_bind (key_places_spec hpe hk hps) ?_
    rintro ⟨r, heap1⟩ ⟨hg, hc, herr, hok⟩
    dsimp only at hg hc herr hok
    simp only [Std.uncurry_apply_pair]
    have stop : ∀ {e : eval.query.table.Halt} {S : Place → Prop}, e = .Stop .Index →
        HaltOf nodes heap1 S e := fun he => by subst he; rfl
    cases r with
    | Err e =>
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      exact ⟨hg, hc, fun e' he' => by cases he'; exact stop (herr e rfl), fun _ h => by cases h⟩
    | Ok keys =>
    have hkeys := hok keys rfl
    simp only [QueryWorld.branch_ok', bind_ok]
    refine spec_bind (table_room_spec _) ?_
    intro r1 hr1
    cases r1 with
    | Err e =>
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      exact ⟨hg, hc, fun e' he' => by cases he'; exact stop hr1, fun _ h => by cases h⟩
    | Ok _ =>
    have hkl : keys.val.length ≤ Usize.max / 8 := by simpa using hr1
    simp only [QueryWorld.branch_ok', bind_ok]
    refine spec_bind (table_room_spec _) ?_
    intro r2 hr2
    cases r2 with
    | Err e =>
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      exact ⟨hg, hc, fun e' he' => by cases he'; exact stop hr2, fun _ h => by cases h⟩
    | Ok _ =>
    have hrl : run.reads.val.length ≤ Usize.max / 8 := by simpa using hr2
    simp only [QueryWorld.branch_ok', bind_ok]
    refine spec_bind (reps_in_order_spec hn hg.2.1 (readRepsRep_mono hg.1 hrr) hsz
      (v := alloc.vec.Vec.deref keys) (πs := ps)
        (by simpa [alloc.vec.Vec.deref] using hkeys)) ?_
    rintro r3 ⟨herr3, hok3⟩
    cases r3 with
    | Err e =>
      obtain ⟨q, d, σ, rfl, hσ, hq, hσgv, -⟩ := herr3 e rfl
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      refine ⟨hg, hc, fun e' he' => ?_, fun _ h => by cases h⟩
      cases he'
      exact ⟨σ, hq, hσgv, I, ps, rfl, hps, List.mem_of_getElem? hσ⟩
    | Ok val =>
    obtain ⟨m, hm, hin, hreps, -, hstop⟩ := hok3 val rfl
    simp only [QueryWorld.branch_ok', bind_ok]
    have hlooked : KeysLooked gv R ps := by
      by_cases hml : m = ps.length
      · subst hml
        exact Or.inl fun σ hσ => hin σ (by rw [List.take_length]; exact hσ)
      · rcases hstop with h' | ⟨σ, hσ, hm0, he⟩
        · exact absurd h' hml
        · refine Or.inr ⟨m - 1, σ, hσ, he, fun σ' hσ' => hin σ' ?_⟩
          rwa [show m - 1 + 1 = m by omega] at hσ'
    have hlk : ∀ j ps', Value.inst I = .inst j → keyPlaces c.prog j = some ps' →
        KeysLooked gv R ps' := by
      rintro j ps' hj hps'
      cases hj
      rw [hps] at hps'
      cases hps'
      exact hlooked
    refine spec_bind (instance_flags_spec hreps) ?_
    rintro ⟨al, tp⟩ hfl
    simp only [Prod.mk.injEq] at hfl
    obtain ⟨hal, htp⟩ := hfl
    rw [looked_all hstop] at hal
    simp only [Std.uncurry_apply_pair]
    have hok' : valOk c.prog (repOf R) (.inst I) = al := by simp only [valOk, hps]; exact hal.symm
    cases al with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨hg, hc, fun _ h => (by cases h), fun b hb => ?_⟩
      cases hb
      refine ⟨hok'.symm, trivial, ?_, hlk⟩
      have : valKeys c.prog (repOf R) (.inst I) = [] := by
        simp only [valKeys, hps]
        rw [← hal]
        rfl
      rw [this, List.append_nil]
      exact hrun.mono hg.1
    | true =>
      have hml : m = ps.length := by
        rcases hstop with h' | ⟨σ, hσ, -, he⟩
        · exact h'
        · have := List.all_eq_true.mp hal.symm σ (List.mem_of_getElem? hσ)
          simp [he] at this
      subst hml
      rw [List.take_length] at htp
      simp only [↓reduceIte, ite_ok_or, bind_ok]
      refine spec_bind (instance_push_spec run.reads keys (by omega)) ?_
      intro v hv
      rw [spec_ok]
      refine ⟨hg, hc, fun _ h => (by cases h), fun b hb => ?_⟩
      cases hb
      refine ⟨hok'.symm, rfl, ⟨?_, ?_⟩, hlk⟩
      all_goals
        have hvk : valKeys c.prog (repOf R) (.inst I) = ps := by
          simp only [valKeys, hps]
          rw [← hal]
          rfl
        rw [hvk]
      · dsimp only
        rw [hv]
        exact List.rel_append (hrun.mono hg.1).1 hkeys
      · dsimp only
        rw [hrun.2, htp, List.any_append, Bool.or_assoc]
        simp [List.any_map, Function.comp_def]
  · have hu' : ∀ I, u ≠ .inst I := fun I h => hu ⟨I, h⟩
    obtain ⟨o, ho, rfl⟩ := spec_imp_exists
      (kd_instance_of_value_other (nodes := nodes) heap x u hx hu')
    rw [ho, bind_ok]
    simp only [spec_ok]
    refine ⟨Kept.refl hw hcs, hc0, fun _ h => (by cases h), fun b hb => ?_⟩
    cases hb
    have h1 : valOk c.prog (repOf R) u = false := by
      cases u <;> first | rfl | exact absurd rfl (hu' _)
    have h2 : valKeys c.prog (repOf R) u = [] := by
      cases u <;> first | rfl | exact absurd rfl (hu' _)
    rw [h1, h2, List.append_nil]
    exact ⟨rfl, trivial, hrun, fun j ps hj => absurd hj (hu' j)⟩

/-! ## `element_keys` -/

theorem element_keys_loop1_eq : eval.query.astep.lists.element_keys_loop1 =
    eval.query.astep.lists.element_keys_loop0 := rfl

/-- **The loop of `element_keys` over the instances of an element.** -/
theorem instances_loop_spec (look : eval.query.astep.Look) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs look.ctx.program.exprs.nodes.val) (hpe : PureEnvR look.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {xs : alloc.vec.Vec Usize} {us : List Value}
    (hxs : List.Forall₂ (fun (x : Usize) u => ValueRep look.ctx.program.exprs.nodes.val heap x.val u)
      xs.val us)
    {run : eval.query.astep.lists.KeyRun} {top0 : Bool} {rds : List Place} (keyed0 : Bool)
    (hrun : RunRep look.ctx.program.exprs.nodes.val heap (repOf R) top0 run rds)
    (hKP : ∀ j, Value.inst j ∈ us → ∃ ps, keyPlaces c.prog j = some ps) :
    eval.query.astep.lists.element_keys_loop0 heap look.ctx.program look.ctx.annotations
      look.ctx.tables look.ctx.request look.reps run xs keyed0 none 0#usize ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.1 ∧ CellsTo heap r.1 0 ∧
      (∀ e, r.2.2.2 = some e → HaltOf look.ctx.program.exprs.nodes.val r.1 (fun σ => σ ∉ gv ∧
        ∃ j ps, Value.inst j ∈ us ∧ keyPlaces c.prog j = some ps ∧ σ ∈ ps) e) ∧
      (r.2.2.2 = none → r.2.2.1 = (keyed0 || us.any (valOk c.prog (repOf R))) ∧
        r.2.1.every = run.every ∧
        RunRep look.ctx.program.exprs.nodes.val r.1 (repOf R) top0 r.2.1
          (rds ++ us.flatMap (valKeys c.prog (repOf R))) ∧
        ∀ u ∈ us, ∀ j ps, u = .inst j → keyPlaces c.prog j = some ps → KeysLooked gv R ps) ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  set P := c.prog with hP
  have hlen := hxs.length_eq
  unfold eval.query.astep.lists.element_keys_loop0
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.lists.KeyRun × Bool ×
        Option eval.query.table.Halt × Usize => us.length - x.2.2.2.2.val)
    (inv := fun x => x.2.2.2.2.val ≤ us.length ∧ Kept nodes heap x.1 ∧ CellsTo heap x.1 0 ∧
      (∀ e, x.2.2.2.1 = some e → HaltOf nodes x.1 (fun σ => σ ∉ gv ∧
        ∃ j ps, Value.inst j ∈ us ∧ keyPlaces P j = some ps ∧ σ ∈ ps) e) ∧
      (x.2.2.2.1 = none →
        x.2.2.1 = (keyed0 || (us.take x.2.2.2.2.val).any (valOk P (repOf R))) ∧
        x.2.1.every = run.every ∧
        RunRep nodes x.1 (repOf R) top0 x.2.1
          (rds ++ (us.take x.2.2.2.2.val).flatMap (valKeys P (repOf R))) ∧
        ∀ u ∈ us.take x.2.2.2.2.val, ∀ j ps, u = .inst j → keyPlaces P j = some ps →
          KeysLooked gv R ps))
  · rintro ⟨h, rn, kd, halt, j⟩ ⟨hj, hg, hc, herr, hok⟩
    dsimp only at hj hg hc herr hok ⊢
    unfold eval.query.astep.lists.element_keys_loop0.body
    cases halt with
    | some e =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨hg, hc, herr, fun h => by cases h⟩
    | none =>
    obtain ⟨hkd, hev, hrn, hlk⟩ := hok rfl
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    by_cases hlt : j < alloc.vec.Vec.len xs
    · have hlt' : j.val < us.length := by rw [← hlen]; scalar_tac
      obtain ⟨u, hu⟩ : ∃ u, us[j.val]? = some u := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨x, hxv, hxu⟩ := Lists.forall₂_getElem?_right hxs hu
      simp only [hlt, ↓reduceIte]
      rw [HeapSpec.vec_index_ok hxv, bind_ok]
      have hat : eval.query.astep.Look.mk (eval.context.Ctx.mk look.ctx.program
          look.ctx.annotations look.ctx.tables look.ctx.request) look.reps = look := rfl
      rw [hat]
      refine spec_bind (instance_keys_spec look hn (kept_pureEnv hpe hg)
        (readRepsRep_mono hg.1 hrr) hsz (valueRep_mono (nodesMono_refl _) hg.1 hxu) hrn
        (fun j' hj' => hKP j' (hj' ▸ List.mem_of_getElem? hu))) ?_
      rintro ⟨r, heap1, run1⟩ ⟨hg1, hc1, herr1, hok1⟩
      dsimp only at hg1 hc1 herr1 hok1
      simp only [Std.uncurry_apply_pair]
      obtain ⟨j1, hje, hj1⟩ := Cursor.usize_succ (k := j) (by scalar_tac)
      have hg' := hg.trans hg1
      have hc' : CellsTo heap heap1 0 := by unfold CellsTo at *; omega
      cases r with
      | Err e =>
        simp only [bind_ok]
        simp only [Std.uncurry_apply_pair]
        rw [hje, bind_ok, spec_ok]
        refine ⟨⟨by dsimp only; omega, hg', hc', fun e' he' => ?_, fun h => by cases h⟩,
          by dsimp only; omega⟩
        cases he'
        refine (herr1 e rfl).mono (heapExtends_refl _) ?_
        rintro σ ⟨hσ, j', ps, rfl, hps, hm⟩
        exact ⟨hσ, j', ps, List.mem_of_getElem? hu, hps, hm⟩
      | Ok al =>
        obtain ⟨hal, hev1, hrn1, hlk1⟩ := hok1 al rfl
        simp only [ite_ok_or, bind_ok]
        simp only [Std.uncurry_apply_pair]
        rw [hje, bind_ok, spec_ok]
        refine ⟨⟨by dsimp only; omega, hg', hc', fun e' he' => (by cases he'), fun _ => ?_⟩,
          by dsimp only; omega⟩
        dsimp only
        rw [hj1, take_succ_of hu]
        refine ⟨?_, hev1.trans hev, ?_, ?_⟩
        · rw [hkd, hal, List.any_append]
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]
          rfl
        · rw [List.flatMap_append, ← List.append_assoc]
          simpa using hrn1
        · intro u' hu'
          rcases List.mem_append.mp hu' with hu' | hu'
          · exact hlk u' hu'
          · rw [List.mem_singleton.mp hu']
            exact hlk1
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hjl : j.val = us.length := by
        have : us.length ≤ j.val := by rw [← hlen]; scalar_tac
        omega
      rw [hjl, List.take_length] at hkd hrn hlk
      exact ⟨hg, hc, fun e h => (by cases h), fun _ => ⟨hkd, hev, hrn, hlk⟩⟩
  · exact ⟨by simp, Kept.refl hpe.2.2.1 hpe.2.2.2.2.1, by unfold CellsTo; dsimp only; omega,
      fun e h => (by cases h), fun _ => ⟨by simp, rfl, by simpa using hrun, by simp⟩⟩

/-- The instance values of a set, as `element_keys` copies them. -/
theorem parts_insts_vec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {q : AParts} (h : PartsRep nodes heap p q) :
    alloc.slice.Slice.to_vec core.clone.CloneUsize (alloc.vec.Vec.deref p.insts.items) ⦃ v =>
      List.Forall₂ (fun (x : Usize) u => ValueRep nodes heap x.val u) v.val
        (q.insts.map Value.inst) ⦄ := by
  refine spec_mono (Lemma.Link.to_vec_usize_spec _) ?_
  intro v hv
  obtain ⟨-, ⟨is, ⟨his, -⟩, hf⟩, -⟩ := h
  have hv' : v.val = p.insts.items.val := by rw [hv]; simp [alloc.vec.Vec.deref]
  rw [hv', List.forall₂_map_right_iff]
  rw [← his] at hf
  exact List.forall₂_map_left_iff.mp hf

/-- The end of `element_keys`: an error of an instance, or whether the element may be keyed. -/
theorem element_end {heap2 : eval.heap.Heap} {run1 : eval.query.astep.lists.KeyRun} {keyed : Bool}
    {halt : Option eval.query.table.Halt}
    {Q : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.lists.KeyRun → Prop}
    (herr : ∀ e, halt = some e → Q (.Err e, heap2, run1))
    (hok : halt = none → Q (.Ok (), heap2, { run1 with every := run1.every && keyed })) :
    (match halt with
      | none =>
        if run1.every
        then ok (core.result.Result.Ok (), heap2, { run1 with every := keyed })
        else ok (core.result.Result.Ok (), heap2, run1)
      | some q => ok (core.result.Result.Err q, heap2, run1)) ⦃ Q ⦄ := by
  cases halt with
  | some e => exact (spec_ok _).mpr (herr e rfl)
  | none =>
    have h := hok rfl
    cases hev : run1.every with
    | true => rw [hev] at h; simpa using h
    | false =>
      rw [hev] at h
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      have : run1 = { run1 with every := false && keyed } := by
        obtain ⟨a, b, e⟩ := run1
        simp only at hev
        simp [hev]
      rw [this]
      exact h

/-- **`element_keys`** of the element `t` at `k` of the list. -/
theorem element_keys_spec (look : eval.query.astep.Look) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs look.ctx.program.exprs.nodes.val) (hpe : PureEnvR look.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {v : Usize} {xv : Value} {ts : List Thunk}
    (hv : ValueRep look.ctx.program.exprs.nodes.val heap v.val xv) (hts : xv.asList? = some ts)
    {k : Usize} {t : Thunk} (hk : ts[k.val]? = some t)
    {run : eval.query.astep.lists.KeyRun} {top0 : Bool} {rds : List Place}
    (hrun : RunRep look.ctx.program.exprs.nodes.val heap (repOf R) top0 run rds)
    (hroom : heap.cells.val.length + 3 ≤ Usize.max)
    (hKP : (∀ ρ ∈ t.reads, ρ ∈ gv) →
      ∀ j, Value.inst j ∈ elemVals (repOf R) t → ∃ ps, keyPlaces c.prog j = some ps) :
    eval.query.astep.lists.element_keys heap look v k run ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧ CellsTo heap r.2.1 2 ∧
      (∀ e, r.1 = .Err e →
        HaltOf look.ctx.program.exprs.nodes.val r.2.1 (KeyMiss gv R c.prog t) e) ∧
      (r.1 = .Ok () → r.2.2.every = (run.every && elemOk c.prog (repOf R) t) ∧
        RunRep look.ctx.program.exprs.nodes.val r.2.1 (repOf R) top0 r.2.2
          (rds ++ elemReads c.prog (repOf R) t) ∧ ElemLooked gv R c.prog t) ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hw := hpe.2.2.1
  have hkl : k.val < ts.length := (List.getElem?_eq_some_iff.mp hk).1
  unfold eval.query.astep.lists.element_keys
  refine spec_bind (element_spec (nodes := nodes) heap v k xv ts hw (by omega) hv hts hkl) ?_
  rintro ⟨th, heap1⟩ ⟨hg, hth⟩
  dsimp only at hg hth
  simp only [Std.uncurry_apply_pair]
  have htk : ts[k.val] = t := by rw [List.getElem?_eq_getElem hkl] at hk; cases hk; rfl
  rw [htk] at hth
  have hg1 : Kept nodes heap heap1 := grew_kept hg hpe.2.2.2.2.1
  have hc1 : CellsTo heap heap1 2 := Or.inl hg.2.2.1
  refine spec_bind (table_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err e =>
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    exact ⟨hg1, hc1, fun e' he' => by cases he'; cases hr0; rfl, fun h => by cases h⟩
  | Ok _ =>
  have hrl : run.reads.val.length ≤ Usize.max / 8 := by simpa using hr0
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  simp only [QueryWorld.branch_ok', bind_ok]
  have hrun1 := hrun.mono hg1.1
  have hrr1 := readRepsRep_mono hg1.1 hrr
  have hpe1 := kept_pureEnv hpe hg1
  cases t with
  | ready u =>
    have hgiv : ∀ ρ ∈ (Thunk.ready u).reads, ρ ∈ gv := by simp [Thunk.reads]
    obtain ⟨r1, hr1, x, rfl, hx⟩ := spec_imp_exists (thunk_read_ready (nodes := nodes) hth)
    rw [hr1, bind_ok]
    dsimp only
    obtain ⟨insts, put, hinsts⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
      (alloc.vec.Vec.new Usize) x (by simp; scalar_tac))
    rw [put, bind_ok]
    have hxs : List.Forall₂ (fun (x : Usize) u => ValueRep nodes heap1 x.val u) insts.val [u] := by
      rw [hinsts]
      exact .cons hx .nil
    refine spec_bind (instances_loop_spec look hn hpe1 hrr1 hsz hxs false hrun1
      (fun j hj => hKP hgiv j hj)) ?_
    rintro ⟨heap2, run1, keyed, halt⟩ ⟨hg2, hc2, herr, hok⟩
    dsimp only at hg2 hc2 herr hok
    simp only [Std.uncurry_apply_pair]
    have hg' := hg1.trans hg2
    have hc' : CellsTo heap heap2 2 := by unfold CellsTo at *; omega
    refine element_end (fun e he => ?_) (fun he => ?_)
    · refine ⟨hg', hc', fun e' he' => ?_, fun h => by cases h⟩
      cases he'
      refine (herr e he).mono (heapExtends_refl _) ?_
      rintro σ ⟨hσ, h⟩
      exact ⟨hσ, Or.inr ⟨hgiv, h⟩⟩
    · obtain ⟨hkd, hev, hrn, hlk⟩ := hok he
      refine ⟨hg', hc', fun e' he' => (by cases he'), fun _ => ⟨?_, ?_, hgiv, hlk⟩⟩
      · dsimp only
        rw [hev, hkd]
        simp [elemOk, elemViolation, elemVals]
      · refine ⟨?_, ?_⟩
        · simpa [elemReads, Thunk.reads, elemVals] using hrn.1
        · simpa [elemReads, Thunk.reads, elemVals] using hrn.2
  | pending e Ψ =>
    obtain ⟨r1, hr1, p, rfl, hp⟩ := spec_imp_exists (thunk_read_pending (nodes := nodes) hth)
    rw [hr1, bind_ok]
    dsimp only
    obtain ⟨r2, hr2, herr2, hok2⟩ := spec_imp_exists (rep_of_spec hn hg1.2.1 hrr1 hp)
    rw [hr2, bind_ok]
    cases r2 with
    | Err q =>
      obtain ⟨rfl, hq⟩ := (herr2 q).mp rfl
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      refine ⟨hg1, hc1, fun e' he' => ?_, fun h => by cases h⟩
      cases he'
      exact ⟨_, hp, hq, Or.inl (by simp [Thunk.reads])⟩
    | Ok val =>
    obtain ⟨hin, hval⟩ := hok2 val rfl
    have hgiv : ∀ ρ ∈ (Thunk.pending e Ψ).reads, ρ ∈ gv := by
      intro ρ hρ
      simp only [Thunk.reads, List.mem_singleton] at hρ
      subst hρ
      exact hin
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨v1, read, hv1⟩ := QueryDecide.push_ok' run.reads p (by omega)
    rw [read, bind_ok]
    obtain ⟨bt, hbt, hbtv⟩ := spec_imp_exists (rep_is_top_spec hval)
    simp only [hbt, ite_ok_or, bind_ok]
    obtain ⟨b, hbe, hbv⟩ := spec_imp_exists (QueryDecide.may_violation_spec hval)
    rw [hbe, bind_ok]
    refine spec_bind (Pₘ := fun insts : alloc.vec.Vec Usize =>
      List.Forall₂ (fun (x : Usize) u => ValueRep nodes heap1 x.val u) insts.val
        ((R ⟨Ψ, e⟩).rep.parts.insts.map Value.inst)) ?_ ?_
    · split
      · next parts =>
        cases hA : (R ⟨Ψ, e⟩).rep with
        | top q => rw [hA] at hval; exact parts_insts_vec hval
        | single _ => rw [hA] at hval; exact hval.elim
        | plain _ _ => rw [hA] at hval; exact hval.elim
      · next r =>
        cases hA : (R ⟨Ψ, e⟩).rep with
        | top q => rw [hA] at hval; exact hval.elim
        | single _ => simp [ARep.parts, AParts.empty, alloc.vec.Vec.new]
        | plain _ _ => rw [hA] at hval; exact hval.elim
      · next f parts =>
        cases hA : (R ⟨Ψ, e⟩).rep with
        | top q => rw [hA] at hval; exact hval.elim
        | single _ => rw [hA] at hval; exact hval.elim
        | plain g q => rw [hA] at hval; exact parts_insts_vec hval.2
    · intro insts hxs
      have hrun2 : RunRep nodes heap1 (repOf R) top0
          { run with reads := v1, any_top := run.any_top || bt } (rds ++ [⟨Ψ, e⟩]) := by
        refine ⟨by dsimp only; rw [hv1]; exact List.rel_append hrun1.1 (.cons hp .nil), ?_⟩
        dsimp only
        rw [hrun.2, isTop_of hbtv, List.any_append, Bool.or_assoc]
        simp
      rw [element_keys_loop1_eq]
      refine spec_bind (instances_loop_spec look hn hpe1 hrr1 hsz hxs b hrun2
        (fun j hj => hKP hgiv j hj)) ?_
      rintro ⟨heap2, run1, keyed, halt⟩ ⟨hg2, hc2, herr, hok⟩
      dsimp only at hg2 hc2 herr hok
      simp only [Std.uncurry_apply_pair]
      have hg' := hg1.trans hg2
      have hc' : CellsTo heap heap2 2 := by unfold CellsTo at *; omega
      refine element_end (fun e he => ?_) (fun he => ?_)
      · refine ⟨hg', hc', fun e' he' => ?_, fun h => by cases h⟩
        cases he'
        refine (herr e he).mono (heapExtends_refl _) ?_
        rintro σ ⟨hσ, h⟩
        exact ⟨hσ, Or.inr ⟨hgiv, h⟩⟩
      · obtain ⟨hkd, hev, hrn, hlk⟩ := hok he
        refine ⟨hg', hc', fun e' he' => (by cases he'), fun _ => ⟨?_, ?_, hgiv, hlk⟩⟩
        · dsimp only
          rw [hev, hkd, hbv]
          rfl
        · rw [List.append_assoc] at hrn
          exact hrn

/-! ## `keys_of_list` -/

/-- What the elements `ts` read, when every one may be keyed. -/
def listReads (P : Program) (R : Place → ARep) (ts : List Thunk) : List Place :=
  ts.flatMap (elemReads P R)

/-- What the collection over a list gives without an error: every element may be keyed and the run
holds what they read, or an element looked up may not be keyed. -/
def ListRun (nodes : List ir.program.Node) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (P : Program) (top0 : Bool) (ts : List Thunk)
    (run : eval.query.astep.lists.KeyRun) : Prop :=
  (run.every = true ∧ RunRep nodes heap (repOf R) top0 run (listReads P (repOf R) ts) ∧
    ∀ t ∈ ts, ElemLooked gv R P t ∧ elemOk P (repOf R) t = true) ∨
  (run.every = false ∧ ∃ t ∈ ts, ElemLooked gv R P t ∧ elemOk P (repOf R) t = false)

/-- **`keys_of_list`** of a list `v` with the elements `ts`, from a run that holds nothing. -/
theorem keys_of_list_spec (look : eval.query.astep.Look) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs look.ctx.program.exprs.nodes.val) (hpe : PureEnvR look.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {v : Usize} {xv : Value} {ts : List Thunk}
    (hv : ValueRep look.ctx.program.exprs.nodes.val heap v.val xv) (hts : xv.asList? = some ts)
    (hcap : heap.cells.val.length ≤ Usize.max / 8)
    {run : eval.query.astep.lists.KeyRun} {top0 : Bool}
    (hrun : RunRep look.ctx.program.exprs.nodes.val heap (repOf R) top0 run [])
    (hev : run.every = true)
    (hKP : ∀ t ∈ ts, (∀ ρ ∈ t.reads, ρ ∈ gv) →
      ∀ j, Value.inst j ∈ elemVals (repOf R) t → ∃ ps, keyPlaces c.prog j = some ps) :
    eval.query.astep.lists.keys_of_list heap look v run ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ e, r.1 = .Err e → HaltOf look.ctx.program.exprs.nodes.val r.2.1
        (fun σ => ∃ t ∈ ts, KeyMiss gv R c.prog t σ) e) ∧
      (r.1 = .Ok () →
        ListRun look.ctx.program.exprs.nodes.val r.2.1 gv R c.prog top0 ts r.2.2) ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hlen : ts.length ≤ Usize.max / 64 := asList_len_of_small hpe.2.2.2.2.1 hv hts
  unfold eval.query.astep.lists.keys_of_list
  obtain ⟨n, hne, hnl⟩ := spec_imp_exists (length_spec (nodes := nodes) (heap := heap) v hv hts)
  rw [hne, bind_ok]
  unfold eval.query.astep.lists.keys_of_list_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.lists.KeyRun × Usize =>
      ts.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ ts.length ∧ Kept nodes heap x.1 ∧
      x.1.cells.val.length ≤ Usize.max / 8 + 1 + 2 * x.2.2.val ∧
      ListRun nodes x.1 gv R c.prog top0 (ts.take x.2.2.val) x.2.1)
  · rintro ⟨h, rn, k⟩ ⟨hk, hg, hc, hrn⟩
    dsimp only at hk hg hc hrn ⊢
    unfold eval.query.astep.lists.keys_of_list_loop.body
    rcases hrn with ⟨hev1, hrn, hall⟩ | ⟨hev1, t, ht, hlk, hno⟩
    · simp only [hev1, ↓reduceIte]
      by_cases hlt : k < n
      · have hlt' : k.val < ts.length := by scalar_tac
        obtain ⟨t, ht⟩ : ∃ t, ts[k.val]? = some t := ⟨_, List.getElem?_eq_getElem hlt'⟩
        simp only [hlt, ↓reduceIte]
        have hat : eval.query.astep.Look.mk (eval.context.Ctx.mk look.ctx.program
            look.ctx.annotations look.ctx.tables look.ctx.request) look.reps = look := rfl
        rw [hat]
        refine spec_bind (element_keys_spec look hn (kept_pureEnv hpe hg)
          (readRepsRep_mono hg.1 hrr) hsz (valueRep_mono (nodesMono_refl _) hg.1 hv) hts ht hrn
          (by omega) (hKP t (List.mem_of_getElem? ht))) ?_
        rintro ⟨r, heap1, run1⟩ ⟨hg1, hc1, herr, hok⟩
        dsimp only at hg1 hc1 herr hok
        simp only [Std.uncurry_apply_pair]
        have hg' := hg.trans hg1
        cases r with
        | Err e =>
          simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
          refine ⟨hg', fun e' he' => ?_, fun h => by cases h⟩
          cases he'
          exact (herr e rfl).mono (heapExtends_refl _) fun σ hσ =>
            ⟨t, List.mem_of_getElem? ht, hσ⟩
        | Ok _ =>
          obtain ⟨hev2, hrn2, hlk2⟩ := hok rfl
          simp only [QueryWorld.branch_ok', bind_ok]
          obtain ⟨k1, hke, hk1⟩ := Cursor.usize_succ (k := k) (by scalar_tac)
          rw [hke, bind_ok, spec_ok]
          refine ⟨⟨by dsimp only; omega, hg', by dsimp only; unfold CellsTo at hc1; omega, ?_⟩,
            by dsimp only; omega⟩
          dsimp only
          rw [hk1, take_succ_of ht]
          rw [hev1, Bool.true_and] at hev2
          cases hok2 : elemOk c.prog (repOf R) t with
          | true =>
            refine Or.inl ⟨by rw [hev2, hok2], ?_, fun t' ht' => ?_⟩
            · simpa [listReads] using hrn2
            · rcases List.mem_append.mp ht' with ht' | ht'
              · exact hall t' ht'
              · rw [List.mem_singleton.mp ht']
                exact ⟨hlk2, hok2⟩
          | false =>
            exact Or.inr ⟨by rw [hev2, hok2], t, by simp, hlk2, hok2⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hkn : k.val = ts.length := by scalar_tac
        rw [hkn, List.take_length] at hrn hall
        exact ⟨hg, fun e h => (by cases h), fun _ => Or.inl ⟨hev1, hrn, hall⟩⟩
    · simp only [hev1, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨hg, fun e h => (by cases h), fun _ => Or.inr ⟨hev1, t, List.mem_of_mem_take ht, hlk,
        hno⟩⟩
  · refine ⟨by simp, Kept.refl hpe.2.2.1 hpe.2.2.2.2.1, by dsimp only; omega, Or.inl ⟨hev, ?_, ?_⟩⟩
    · simpa [listReads] using hrun
    · simp

/-- **`keys_of_lists`** over no list, or one. -/
theorem keys_of_lists_spec (heap : eval.heap.Heap) (look : eval.query.astep.Look)
    (lists : Slice Usize) (run : eval.query.astep.lists.KeyRun)
    {Q : core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
      eval.query.astep.lists.KeyRun → Prop}
    (h : (lists.val = [] ∧ Q (.Ok (), heap, run)) ∨ ∃ vI, lists.val = [vI] ∧
      eval.query.astep.lists.keys_of_list heap look vI run ⦃ Q ⦄) :
    eval.query.astep.lists.keys_of_lists heap look lists run ⦃ Q ⦄ := by
  unfold eval.query.astep.lists.keys_of_lists eval.query.astep.lists.keys_of_lists_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.lists.KeyRun × Usize => 1 - x.2.2.val)
    (inv := fun x => x = (heap, run, 0#usize) ∨
      (lists.val.length ≤ x.2.2.val ∧ Q (.Ok (), x.1, x.2.1)))
  · rintro ⟨heap1, run1, k⟩ hI
    unfold eval.query.astep.lists.keys_of_lists_loop.body
    have hsl := Slice.len_val lists
    have fin : lists.val.length ≤ k.val → ¬ (k < Slice.len lists) := fun h1 => by scalar_tac
    rcases hI with hI | ⟨hk, hQ⟩
    · simp only [Prod.mk.injEq] at hI
      obtain ⟨rfl, rfl, rfl⟩ := hI
      rcases h with ⟨h0, hQ⟩ | ⟨vI, h1, hP⟩
      · simp only [fin (by rw [h0]; simp), ↓reduceIte, spec_ok]
        exact hQ
      · have hlt : (0#usize : Usize) < Slice.len lists := by
          have : lists.val.length = 1 := by rw [h1]; rfl
          scalar_tac
        simp only [hlt, ↓reduceIte]
        rw [show Slice.index_usize lists 0#usize = ok vI by simp [Slice.index_usize, h1], bind_ok]
        refine spec_bind hP ?_
        rintro ⟨r, heap2, run2⟩ hQ
        simp only [Std.uncurry_apply_pair]
        cases r with
        | Err e =>
          simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
          exact hQ
        | Ok u =>
          simp only [QueryWorld.branch_ok', bind_ok]
          obtain ⟨k1, hke, hk1⟩ := Cursor.usize_succ (k := 0#usize) (by scalar_tac)
          rw [hke, bind_ok, spec_ok]
          have hk1' : k1.val = 1 := by simpa using hk1
          exact ⟨Or.inr ⟨by dsimp only; rw [h1, hk1']; simp, hQ⟩, by dsimp only; rw [hk1']; simp⟩
    · simp only [fin hk, ↓reduceIte, spec_ok]
      exact hQ
  · exact Or.inl rfl

end Lemma.Link.QueryLists
