module
public import Proofs.Machine.BytesKeyFrames

public import Proofs.Query.RustLists2LookCopy
public import Proofs.Steps.KeyedPlaces
public import Proofs.Steps.KeyedRaiseAllR

/-! Part C8 of goal 5, run 5: **`choice_of`** of `astep/lists.rs`, the choice of one instance value
of an element of `unique` or `index`.

- `KR`: the abstract state of a `KeyRun` (the places read, the flags, the starts and the pool);
  `ChoiceRep`, `KeyRunRep`: a Rust `KeyRun` stands for it.
- `KR.add`: what `choice_of` adds for a value `u` (an instance whose key places all have an
  outcome, with the flags of their sets).
- `KeysLooked`: the key places that `choice_of` looks up (`reps_in_order`) are given: all of them,
  or those up to and with the first whose set is empty.
- `choice_keys_spec`: the loop of `key_place` (the heap grows by at most one cell per place).
- `choice_of_spec`: `choice_of` of a value id. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Machine.GlobalBytes

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Link.QueryWorld (branch_ok' branch_err' from_residual_err')

/-! ## The model of a `KeyRun` -/

/-- The abstract state of a `KeyRun`: the places read, `any_top`, `any_violation`, `every`, the
starts of the elements in the pool, and the pool (per choice its instance, key places and whether
every key place may be a value). -/
structure KR where
  reads : List Place
  top : Bool
  viol : Bool
  every : Bool
  starts : List Nat
  pool : List (Instance × List Place × Bool)

/-- A `Choice` of the Rust stands for an entry of the pool. -/
def ChoiceRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (c : eval.query.astep.lists.Choice) (e : Instance × List Place × Bool) : Prop :=
  ValueRep nodes heap c.inst.val (.inst e.1) ∧ List.Forall₂ (PlaceRep nodes heap) c.keys.val e.2.1 ∧
    c.values = e.2.2

/-- A `KeyRun` of the Rust stands for a `KR`. -/
def KeyRunRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (run : eval.query.astep.lists.KeyRun) (S : KR) : Prop :=
  List.Forall₂ (PlaceRep nodes heap) run.reads.val S.reads ∧ run.any_top = S.top ∧
    run.any_violation = S.viol ∧ run.every = S.every ∧ run.starts.val.map (·.val) = S.starts ∧
    List.Forall₂ (ChoiceRep nodes heap) run.pool.val S.pool

theorem choiceRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hx : HeapExtends heap heap') {c : eval.query.astep.lists.Choice}
    {e : Instance × List Place × Bool} (h : ChoiceRep nodes heap c e) : ChoiceRep nodes heap' c e :=
  ⟨valueRep_mono (nodesMono_refl _) hx h.1, h.2.1.imp fun _ _ hp => placeRep_mono (nodesMono_refl _) hx hp, h.2.2⟩

theorem keyRunRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hx : HeapExtends heap heap') {run : eval.query.astep.lists.KeyRun} {S : KR}
    (h : KeyRunRep nodes heap run S) : KeyRunRep nodes heap' run S :=
  ⟨h.1.imp fun _ _ hp => placeRep_mono (nodesMono_refl _) hx hp, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.imp fun _ _ hc => choiceRep_mono hx hc⟩

/-- **What `choice_of` adds** for the value `u` of an element: when `u` is an instance whose key
places all have an outcome (`complete`), the key places read, the flags of their sets, and the
choice. -/
def KR.add (P : Program) (R : Place → ARep) (S : KR) (u : Value) : KR :=
  match u with
  | .inst j =>
    match keyPlaces P j with
    | some ps =>
      if ps.all (fun p => !(R p).isEmptyB) then
        { S with reads := S.reads ++ ps, top := S.top || (ps.map R).any ARep.isTop,
                 viol := S.viol || (ps.map R).any ARep.mayViolation,
                 pool := S.pool ++ [(j, ps, (ps.map R).all ARep.hasValues)] }
      else S
    | none => S
  | _ => S

/-- **The key places that `choice_of` looks up are given**: all of them, or those up to and with
the first whose set is empty (`reps_in_order`). -/
def KeysLooked (gv : List Place) (R : Place → ARec) (ps : List Place) : Prop :=
  (∀ σ ∈ ps, σ ∈ gv) ∨
    ∃ d σ, ps[d]? = some σ ∧ (R σ).rep.isEmptyB = true ∧ ∀ σ' ∈ ps.take (d + 1), σ' ∈ gv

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

theorem pureEnv_of_r {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (h : PureEnvR ctx heap c) (hr : HeapRoom heap) : PureEnv ctx heap c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hr, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ## The loop of `key_place` -/

/-- **The key places of an instance** (lines 744 to 749): one `key_place` per position, the heap
growing by at most one cell each. -/
theorem choice_keys_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hpe : PureEnvR ctx heap c) {inst : Usize} {I : Instance}
    (hI : InstanceRep ctx.program.exprs.nodes.val heap inst.val I) {ps : List Place}
    (hps : keyPlaces c.prog I = some ps) {len : Usize} (hlen : len.val = ps.length)
    (hroom : heap.cells.val.length + ps.length + 2 ^ 45 ≤ Usize.max) :
    eval.query.astep.lists.choice_of_loop0 heap ctx.program ctx.annotations ctx.tables ctx.request
      inst len (alloc.vec.Vec.new eval.outcome.Place) 0#usize ⦃ x =>
      Grew ctx.program.exprs.nodes.val heap x.1 ps.length ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val x.1) x.2.val ps ∧
        (heap.cells.val.length + ps.length ≤ 2^55 → KeyFrames ctx heap inst ps.length x.1) ⦄ := by
  unfold eval.query.astep.lists.choice_of_loop0
  set nodes := ctx.program.exprs.nodes.val with hnodes
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize =>
      ps.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ ps.length ∧ Grew nodes heap x.1 x.2.2.val ∧
      List.Forall₂ (PlaceRep nodes x.1) x.2.1.val (ps.take x.2.2.val) ∧
      (heap.cells.val.length + ps.length ≤ 2^55 → KeyFrames ctx heap inst x.2.2.val x.1))
  · rintro ⟨h, keys, m⟩ ⟨hm, hg, hk, priorKeys⟩
    simp only at hm hg hk ⊢
    unfold eval.query.astep.lists.choice_of_loop0.body
    by_cases hlt : m < len
    · have hlt' : m.val < ps.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hpe' : PureEnv ctx h c :=
        pureEnv_of_r (hpe.grew hg) (by unfold HeapRoom; have := hg.2.2.1; omega)
      obtain ⟨p, h', hkp, hx, hw', hcs', hl', hp⟩ :=
        keyPlace_proof ctx h c inst m I ps hpe' (instanceRep_mono (nodesMono_refl _) hg.1 hI) hps hlt'
      have hkp' : eval.keyed.key_place (eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables
          ctx.request) h inst m = ok (p, h') := hkp
      rw [hkp', bind_ok]
      have hkl : keys.val.length = m.val := by
        have := hk.length_eq
        simp only [List.length_take] at this
        omega
      step as ⟨keys1, hkeys1⟩
      step as ⟨m1, hm1⟩
      have hg' : Grew nodes heap h' (m.val + 1) :=
        ⟨heapExtends_trans hg.1 hx, hw', by have := hg.2.2.1; omega, fun _ => hcs'⟩
      refine ⟨by scalar_tac, by rw [hm1]; exact hg', ?_, ?_, by scalar_tac⟩
      case refine_2 =>
        intro cap
        rw [hm1]
        exact .next (priorKeys cap) (keyPlaceWrite hkp (by have := hg'.2.2.1; omega))
      rw [hkeys1, hm1, take_succ_of (List.getElem?_eq_getElem hlt')]
      exact List.rel_append (hk.imp fun _ _ hq => placeRep_mono (nodesMono_refl _) hx hq)
        (.cons (hp _ (List.getElem?_eq_getElem hlt')) .nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hin : m.val = ps.length := by scalar_tac
      rw [hin, List.take_length] at hk
      exact ⟨by rw [← hin]; exact hg, hk, by intro cap; rw [← hin]; exact priorKeys cap⟩
  · exact ⟨by simp, (Grew.refl hpe.2.2.1).mono (by simp), by simp [alloc.vec.Vec.new], fun _ => .start⟩

/-! ## `choice_of` -/

/-- The cells that `choice_of` of the value `u` makes at most: one per key place. -/
def keyGrow (P : Program) (u : Value) : Nat :=
  match u with
  | .inst j => ((keyPlaces P j).map List.length).getD 0
  | _ => 0

/-- `complete` of `choice_of`: what `reps_in_order` gives decides whether every key place has an
outcome. -/
theorem complete_eq {R : Place → ARec} {ps : List Place} {m : Nat} (hm : m ≤ ps.length)
    (hstop : m = ps.length ∨ ∃ σ, ps[m - 1]? = some σ ∧ 0 < m ∧ (R σ).rep.isEmptyB = true) :
    (decide (m = ps.length) && ((ps.take m).map fun σ => (R σ).rep).all (fun a => !a.isEmptyB)) =
      ps.all (fun p => !(R p).rep.isEmptyB) := by
  by_cases h : m = ps.length
  · subst h
    simp [List.all_map, Function.comp_def]
  · rcases hstop with h' | ⟨σ, hσ, -, he⟩
    · exact absurd h' h
    · simp only [h, decide_false, Bool.false_and]
      symm
      rw [Bool.eq_false_iff]
      intro hall
      have := List.all_eq_true.mp hall σ (List.mem_of_getElem? hσ)
      simp [he] at this

theorem ite_ok_bool (b x : Bool) :
    (if b = true then (ok true : Result Bool) else ok x) = ok (b || x) := by
  cases b <;> rfl

open Lemma.eval.query.astep.lists

/-- Preserve the actual keys before the ordered copy, including a suspended copy. -/
def ChoiceSlice (P : Program) (a : At) (h : eval.heap.Heap) (x : Usize) (grow : Nat) :=
  eval.cells.instance_of_value h x = ok none ∨
    ∃ i j ps len hv keys ans, eval.cells.instance_of_value h x = ok (some i) ∧
      keyPlaces P j = some ps ∧ eval.keyed.key_len a.ctx h i = ok len ∧ len.val = ps.length ∧
      choice_of_loop0 h a.ctx.program a.ctx.annotations a.ctx.tables a.ctx.request i len
        (alloc.vec.Vec.new _) 0#usize = ok (hv,keys) ∧ keys.val.length = ps.length ∧
      reps_in_order a.look keys.deref = ok ans ∧
      (h.cells.val.length + grow ≤ 2^55 → KeyFrames a.ctx h i ps.length hv)

/-- **`choice_of`** of the value id `x` of a value `u` (lines 738 to 778): when `u` is an instance,
its key places are made (`keyGrow` cells at most) and looked up in order (`reps_in_order`); `Ok`
adds `KR.add` and the places looked up are given (`KeysLooked`); `Err` is the first key place not
given, every one before it given with a set that is not empty, and the run is unchanged. -/
theorem choice_of_spec (atc : eval.query.astep.lists.At) {heap : eval.heap.Heap} {c : Ctx}
    (hn : WfExprs atc.ctx.program.exprs.nodes.val) (hpe : PureEnvR atc.ctx heap c)
    {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep atc.ctx.program.exprs.nodes.val heap atc.look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {x : Usize} {u : Value} (hx : ValueRep atc.ctx.program.exprs.nodes.val heap x.val u)
    {run : eval.query.astep.lists.KeyRun} {S : KR}
    (hrun : KeyRunRep atc.ctx.program.exprs.nodes.val heap run S)
    (hKP : ∀ j, u = .inst j → ∃ ps, keyPlaces c.prog j = some ps ∧
      heap.cells.val.length + ps.length + 2 ^ 45 ≤ Usize.max ∧
      S.reads.length + ps.length ≤ Usize.max)
    (hpool : S.pool.length < Usize.max) :
    eval.query.astep.lists.choice_of heap atc x run ⦃ r =>
      ChoiceSlice c.prog atc heap x (keyGrow c.prog u) ∧
      Grew atc.ctx.program.exprs.nodes.val heap r.2.1 (keyGrow c.prog u) ∧
      (r.1 = .Ok () → KeyRunRep atc.ctx.program.exprs.nodes.val r.2.1 r.2.2
          (S.add c.prog (fun p => (R p).rep) u) ∧
        ∀ j ps, u = .inst j → keyPlaces c.prog j = some ps → KeysLooked gv R ps) ∧
      (∀ q, r.1 = .Err q → r.2.2 = run ∧ ∃ j ps d σ, u = .inst j ∧ keyPlaces c.prog j = some ps ∧
        ps[d]? = some σ ∧ PlaceRep atc.ctx.program.exprs.nodes.val r.2.1 q σ ∧ σ ∉ gv ∧
        ∀ σ' ∈ ps.take d, σ' ∈ gv ∧ (R σ').rep.isEmptyB = false) ⦄ := by
  set nodes := atc.ctx.program.exprs.nodes.val with hnodes
  unfold eval.query.astep.lists.choice_of
  have hw := hpe.2.2.1
  by_cases hu : ∃ I, u = .inst I
  · obtain ⟨I, rfl⟩ := hu
    obtain ⟨ps, hps, hroomH, hroomR⟩ := hKP I rfl
    have hgrow : keyGrow c.prog (.inst I) = ps.length := by simp [keyGrow, hps]
    rw [hgrow]
    obtain ⟨o, ho, k, rfl, hk⟩ := spec_imp_exists (kd_instance_of_value_inst (nodes := nodes) heap x I hx)
    rw [ho, bind_ok]
    simp only
    have hkl := keyLen_of_keyPlaces hps
    obtain ⟨len, hlen, hlenv⟩ := spec_imp_exists
      (kd_key_len_spec atc.ctx heap c.prog hpe.1 k I hk (by rw [hkl]; rfl))
    rw [hlen, bind_ok]
    have hlen' : len.val = ps.length := by rw [hkl] at hlenv; simp at hlenv; omega
    obtain ⟨⟨heap1, keys⟩, hl0, hg, hkeys, frames⟩ := spec_imp_exists
      (choice_keys_spec hpe hk hps hlen' hroomH)
    simp only [hl0, bind_ok, Std.uncurry_apply_pair]
    have hw1 := hg.2.1
    have hrr1 := readRepsRep_mono hg.1 hrr
    obtain ⟨r0, hr0, herr, hok⟩ := spec_imp_exists
      (reps_in_order_spec hn hw1 hrr1 hsz (v := alloc.vec.Vec.deref keys) (πs := ps)
        (by simpa [alloc.vec.Vec.deref] using hkeys))
    have slice : ChoiceSlice c.prog atc heap x ps.length :=
      .inr ⟨k,I,ps,len,heap1,keys,r0,ho,hps,hlen,hlen',hl0,hkeys.length_eq,hr0,frames⟩
    rw [hr0, bind_ok]
    cases r0 with
    | Err q =>
      obtain ⟨d, σ, hσ, hq, hσgv, hbefore⟩ := herr q rfl
      simp only [branch_err', bind_ok, from_residual_err']
      rw [spec_ok]
      refine ⟨slice, hg, fun h => (by cases h), fun q' hq' => ?_⟩
      cases hq'
      exact ⟨rfl, I, ps, d, σ, rfl, hps, hσ, hq, hσgv, hbefore⟩
    | Ok val =>
      obtain ⟨m, hm, hin, hreps, -, hstop⟩ := hok val rfl
      simp only [branch_ok', bind_ok]
      have hvl : val.val.length = m := by
        have := hreps.length_eq
        simp only [List.length_map, List.length_take] at this
        omega
      obtain ⟨fl, hfl, hflv⟩ := spec_imp_exists (choice_flags_spec hreps
        (decide (alloc.vec.Vec.len val = alloc.vec.Vec.len keys)))
      rw [hfl, bind_ok]
      have hc0 : decide (alloc.vec.Vec.len val = alloc.vec.Vec.len keys) = decide (m = ps.length) := by
        have hkl2 : keys.val.length = ps.length := hkeys.length_eq
        simp only [alloc.vec.Vec.len, decide_eq_decide]
        constructor
        · intro h
          have := congrArg (·.val) h
          simp only [Usize.ofNatCore_val_eq] at this
          omega
        · intro h
          apply UScalar.eq_of_val_eq
          simp only [Usize.ofNatCore_val_eq]
          omega
      rw [hc0] at hflv
      subst hflv
      have hcomp := complete_eq (R := R) hm hstop
      have hlooked : KeysLooked gv R ps := by
        by_cases hml : m = ps.length
        · subst hml
          exact Or.inl fun σ hσ => hin σ (by rw [List.take_length]; exact hσ)
        · rcases hstop with h' | ⟨σ, hσ, hm0, he⟩
          · exact absurd h' hml
          · refine Or.inr ⟨m - 1, σ, hσ, he, fun σ' hσ' => hin σ' ?_⟩
            rwa [show m - 1 + 1 = m by omega] at hσ'
      simp only [choiceFlags]
      rw [hcomp]
      by_cases hall : ps.all (fun p => !(R p).rep.isEmptyB) = true
      · have hml : m = ps.length := by
          by_contra hml
          rcases hstop with h' | ⟨σ, hσ, -, he⟩
          · exact hml h'
          · have := List.all_eq_true.mp hall σ (List.mem_of_getElem? hσ)
            simp [he] at this
        subst hml
        rw [List.take_length]
        simp only [Std.uncurry_apply_pair, hall, ↓reduceIte, ite_ok_bool, bind_ok]
        obtain ⟨v, hv, hvv⟩ := spec_imp_exists (choice_push_spec run.reads keys (by
          rw [hrun.1.length_eq, hkeys.length_eq]; exact hroomR))
        rw [hv, bind_ok]
        have hpl : run.pool.val.length < Usize.max := by
          rw [hrun.2.2.2.2.2.length_eq]; exact hpool
        step as ⟨v1, hv1⟩
        refine ⟨slice, hg, fun _ => ⟨?_, fun j ps' hj hps' => ?_⟩, fun q hq => by cases hq⟩
        · obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := keyRunRep_mono hg.1 hrun
          simp only [KR.add, hps, hall, ↓reduceIte]
          refine ⟨?_, by simp [hr2], by simp [hr3, List.any_map, Function.comp_def], hr4, hr5, ?_⟩
          · rw [hvv]
            exact List.rel_append hr1 hkeys
          · rw [hv1]
            refine List.rel_append hr6 (.cons ⟨valueRep_mono (nodesMono_refl _) hg.1 hx, hkeys, ?_⟩ .nil)
            simp [List.all_map, Function.comp_def]
        · cases hj
          rw [hps] at hps'
          cases hps'
          exact hlooked
      · have hf : ps.all (fun p => !(R p).rep.isEmptyB) = false := by simpa using hall
        simp only [Std.uncurry_apply_pair, hf, Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨slice, hg, fun _ => ⟨?_, fun j ps' hj hps' => ?_⟩, fun q hq => by cases hq⟩
        · simp only [KR.add, hps, hf, Bool.false_eq_true, ↓reduceIte]
          exact keyRunRep_mono hg.1 hrun
        · cases hj
          rw [hps] at hps'
          cases hps'
          exact hlooked
  · have hu' : ∀ I, u ≠ .inst I := fun I h => hu ⟨I, h⟩
    obtain ⟨o, ho, rfl⟩ := spec_imp_exists (kd_instance_of_value_other (nodes := nodes) heap x u hx hu')
    rw [ho, bind_ok]
    simp only [spec_ok]
    have hadd : S.add c.prog (fun p => (R p).rep) u = S := by
      cases u <;> first | rfl | exact absurd rfl (hu' _)
    have hg0 : keyGrow c.prog u = 0 := by
      cases u <;> first | rfl | exact absurd rfl (hu' _)
    rw [hadd, hg0]
    refine ⟨.inl ho, Grew.refl hw, fun _ => ⟨hrun, fun j ps hj => absurd hj (hu' j)⟩, fun q hq => by cases hq⟩

end Lemma.Link.QueryLists
