module

public import Proofs.Query.RustLists1Elem

/-! Item 2: the loops of `find` of `astep/lists.rs`.

- `fScan_drop`: one step of the conditions that `find` looks at.
- `find_loop0_spec` (lines 407 to 415): the conditions looked at (`fScan`): the first one not given
  is the error; when all are given, their reps. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem fScan_drop {R : Place → ARec} {πs : List Place} {L : Nat} {π : Place}
    (h : πs[L]? = some π) : fScan R (πs.drop L) =
      π :: (if (R π).rep.mayBool false then fScan R (πs.drop (L + 1)) else []) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hlt]
  rfl

/-- What the scan of `find` gives: the error at the first condition looked at that is not given,
or the reps of all the conditions looked at. -/
def FScanPost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (ps : alloc.vec.Vec eval.outcome.Place) (πs : List Place)
    (x : alloc.vec.Vec eval.query.table.Rep × Option eval.query.table.Halt) : Prop :=
  (∀ e, x.2 = some e → ∃ q k π, e = .Need q ∧ (fScan R πs)[k]? = some π ∧ π ∉ gv ∧
    (∀ ρ ∈ (fScan R πs).take k, ρ ∈ gv) ∧ ps.val[k]? = some q) ∧
  (x.2 = none → (∀ ρ ∈ fScan R πs, ρ ∈ gv) ∧
    List.Forall₂ (RepRep nodes heap) x.1.val ((fScan R πs).map fun ρ => (R ρ).rep))

/-- **The scan of `find`** (lines 407 to 415). -/
theorem find_loop0_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {ps : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs) :
    eval.query.astep.lists.find_loop0 heap look.ctx.program look.ctx.annotations look.ctx.tables
      look.ctx.request look.reps ps (alloc.vec.Vec.len ps)
      (alloc.vec.Vec.new eval.query.table.Rep) none true ⦃ x =>
      FScanPost nodes heap gv R ps πs x ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  unfold eval.query.astep.lists.find_loop0
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec eval.query.table.Rep × Option eval.query.table.Halt × Bool =>
      2 * (πs.length - x.1.val.length) + x.2.1.isNone.toNat)
    (inv := fun x => x.1.val.length ≤ πs.length ∧
      List.Forall₂ (RepRep nodes heap) x.1.val ((πs.take x.1.val.length).map fun ρ => (R ρ).rep) ∧
      (∀ ρ ∈ πs.take x.1.val.length, ρ ∈ gv) ∧
      (x.2.1 = none → fScan R πs = πs.take x.1.val.length ++
        (if x.2.2 then fScan R (πs.drop x.1.val.length) else [])) ∧
      (∀ e, x.2.1 = some e → ∃ q π, e = .Need q ∧ (fScan R πs)[x.1.val.length]? = some π ∧ π ∉ gv ∧
        (fScan R πs).take x.1.val.length = πs.take x.1.val.length ∧
        ps.val[x.1.val.length]? = some q))
  · rintro ⟨reps, need, go⟩ ⟨hL, hrs, hgv, hsc, hneed⟩
    dsimp only at hL hrs hgv hsc hneed ⊢
    unfold eval.query.astep.lists.find_loop0.body
    cases need with
    | some q =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      obtain ⟨p, π, rfl, hπ, hπg, htk, hq⟩ := hneed q rfl
      refine ⟨fun q' hq' => ?_, fun h => by cases h⟩
      cases hq'
      refine ⟨p, reps.val.length, π, rfl, hπ, hπg, ?_, hq⟩
      rw [htk]
      exact hgv
    | none =>
      have hsc := hsc rfl
      by_cases hstep : go = true ∧ reps.val.length < πs.length
      · obtain ⟨rfl, hlt⟩ := hstep
        have hlt' : alloc.vec.Vec.len reps < alloc.vec.Vec.len ps := by
          have := alloc.vec.Vec.len_val reps
          have := alloc.vec.Vec.len_val ps
          scalar_tac
        obtain ⟨π, hπ⟩ : ∃ π, πs[reps.val.length]? = some π :=
          ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨q, hq, hqr⟩ := Lemma.Link.forall₂_getElem?' hp hπ
        have hq' : ps.val[(alloc.vec.Vec.len reps).val]? = some q := by
          rw [alloc.vec.Vec.len_val]; exact hq
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hlt',
          Lemma.Machine.scan_vec_index_ok _ _ _ hq', bind_ok]
        have hlook : ({ ctx := { program := look.ctx.program, annotations := look.ctx.annotations,
                                 tables := look.ctx.tables, request := look.ctx.request },
                        reps := look.reps } : eval.query.astep.Look) = look :=
          rfl
        rw [hlook]
        obtain ⟨r1, hr1, hr1e, hr1o⟩ := spec_imp_exists (rep_of_spec hn hw hrr hqr)
        rw [hr1, bind_ok]
        have hsc1 : fScan R πs = πs.take reps.val.length ++
            (π :: (if (R π).rep.mayBool false then fScan R (πs.drop (reps.val.length + 1))
              else [])) := by
          rw [hsc]
          simp only [↓reduceIte]
          rw [fScan_drop hπ]
        cases r1 with
        | Err q' =>
          obtain ⟨hqq, hπg⟩ := (hr1e q').mp rfl
          simp only [spec_ok]
          refine ⟨⟨hL, hrs, hgv, (fun h => by cases h), fun q'' hq'' => ?_⟩, ?_⟩
          · cases hq''
            refine ⟨q, π, hqq, ?_, hπg, ?_, hq⟩
            · rw [hsc1, List.getElem?_append_right (by simp)]
              simp [List.length_take, Nat.min_eq_left hL]
            · rw [hsc1, List.take_left' (by simp; omega)]
          · simp
        | Ok val =>
          obtain ⟨hπg, hvr⟩ := hr1o val rfl
          simp only
          obtain ⟨go1, hgo1, hgo1v⟩ := spec_imp_exists (may_bool_spec hvr false)
          rw [hgo1, bind_ok]
          obtain ⟨r2, hr2, hr2v⟩ := spec_imp_exists (rep_copy_spec hvr (hsz π hπg))
          rw [hr2, bind_ok]
          obtain ⟨reps1, hp1, hp1v⟩ := Lemma.Link.gv_push_ok reps r2 (by
            have := alloc.vec.Vec.len_val ps
            scalar_tac)
          rw [hp1, bind_ok, spec_ok]
          dsimp only
          have htake : πs.take (reps.val.length + 1) = πs.take reps.val.length ++ [π] := by
            rw [List.take_add_one, hπ]; rfl
          rw [hp1v, List.length_append, List.length_singleton]
          refine ⟨⟨by omega, ?_, ?_, fun _ => ?_, fun q h => by cases h⟩, ?_⟩
          · rw [htake, List.map_append]
            exact List.rel_append hrs (List.Forall₂.cons hr2v .nil)
          · rw [htake]
            intro ρ hρ
            rcases List.mem_append.mp hρ with h | h
            · exact hgv ρ h
            · rw [List.mem_singleton.mp h]; exact hπg
          · rw [hsc1, htake, hgo1v, List.append_assoc]
            rfl
          · simp only [Option.isNone_none, Bool.toNat_true]
            omega
      · have hsc' : fScan R πs = πs.take reps.val.length := by
          cases go
          · simpa using hsc
          · have hge : πs.length ≤ reps.val.length := by
              by_contra h
              exact hstep ⟨rfl, by omega⟩
            rw [List.drop_of_length_le hge] at hsc
            simpa [fScan] using hsc
        have hdone : eval.query.astep.lists.find_loop0.body heap look.ctx.program
            look.ctx.annotations look.ctx.tables look.ctx.request look.reps ps
            (alloc.vec.Vec.len ps) reps none go = ok (done (reps, none)) := by
          unfold eval.query.astep.lists.find_loop0.body
          cases go
          · simp
          · have hge : ¬ alloc.vec.Vec.len reps < alloc.vec.Vec.len ps := by
              intro h
              have := alloc.vec.Vec.len_val reps
              have := alloc.vec.Vec.len_val ps
              exact hstep ⟨rfl, by scalar_tac⟩
            simp [hge]
        unfold eval.query.astep.lists.find_loop0.body at hdone
        rw [hdone, spec_ok]
        refine ⟨(fun q h => by cases h), fun _ => ⟨?_, ?_⟩⟩
        · rw [hsc']; exact hgv
        · rw [hsc']; exact hrs
  · refine ⟨by simp, by simp, by simp, fun _ => by simp, fun q h => by cases h⟩

/-! ## The loop of the forced elements (lines 423 to 437) -/

theorem findForced_snoc (r : ARep) : ∀ (rs : List ARep) (fs : List Bool) (f : Bool),
    fs[rs.length]? = some f → findForced (rs ++ [r]) fs = findForced rs fs ++ [r.mayBool true && f]
  | [], f' :: fs, f, h => by
    simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [findForced]
  | [], [], f, h => by simp at h
  | r' :: rs, [], f, h => by simp at h
  | r' :: rs, f' :: fs, f, h => by
    simp only [List.length_cons, List.getElem?_cons_succ] at h
    simp only [List.cons_append, findForced, findForced_snoc r rs fs f h, List.cons_append]

/-- What `forced_of` gave at a condition looked at, by its rep `a` and its element `t`: nothing when
the condition may not be `true`; for a ready thunk its value; for a pending one nothing when the
rep of its place is empty, else that rep and the place. -/
def FoundRel (nodes : List ir.program.Node) (heap : eval.heap.Heap) (R : Place → ARec) (a : ARep)
    (t : Thunk) (o : Option (eval.query.table.Rep × Option eval.outcome.Place)) : Prop :=
  (a.mayBool true = false → o = none) ∧
  (a.mayBool true = true →
    (∀ u, t = .ready u → ∃ r, o = some (r, none) ∧ RepRep nodes heap r (ARep.ofOutcome (.val u))) ∧
    (∀ e Ψ, t = .pending e Ψ → (o = none ↔ (R ⟨Ψ, e⟩).rep.isEmptyB = true) ∧
      ∀ r q, o = some (r, q) → RepRep nodes heap r (R ⟨Ψ, e⟩).rep ∧
        ∃ p, q = some p ∧ PlaceRep nodes heap p ⟨Ψ, e⟩))

/-- The place that forcing the element `j` reads, when its condition may be `true`. -/
def PendAt (As : List ARep) (ts : List Thunk) (j : Nat) (ρ : Place) : Prop :=
  ∃ a e Ψ, As[j]? = some a ∧ a.mayBool true = true ∧ ts[j]? = some (.pending e Ψ) ∧ ρ = ⟨Ψ, e⟩

/-- What the loop of the forced elements gives. -/
def FForcePost (nodes : List ir.program.Node) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (As : List ARep) (ts : List Thunk)
    (x : eval.heap.Heap × Option eval.query.table.Halt × alloc.vec.Vec Bool ×
      alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place))) : Prop :=
  x.1 = heap ∧
  (∀ e, x.2.1 = some e → ∃ q k ρ, e = .Need q ∧ k < As.length ∧ PendAt As ts k ρ ∧ ρ ∉ gv ∧
    PlaceRep nodes heap q ρ ∧ ∀ j ρ', j < k → PendAt As ts j ρ' → ρ' ∈ gv) ∧
  (x.2.1 = none → (∀ j ρ, j < As.length → PendAt As ts j ρ → ρ ∈ gv) ∧
    x.2.2.1.val = findForced As (ts.map (forcesB R)) ∧ x.2.2.2.val.length = As.length ∧
    ∀ (j : Nat) a t o, As[j]? = some a → ts[j]? = some t → x.2.2.2.val[j]? = some o →
      FoundRel nodes heap R a t o)

theorem forcesB_pending (R : Place → ARec) (e : Expr) (Ψ : Ir.Frame) :
    forcesB R (.pending e Ψ) = !(R ⟨Ψ, e⟩).rep.isEmptyB := rfl

/-- **The loop of the forced elements** (lines 423 to 437): over the conditions looked at, with
reps `As`, each that may be `true` has its element forced; the first pending one whose place is not
given is the error; else the flags `forced` are `findForced` and `found` is what `forced_of` gave.
The heap does not change. -/
theorem find_loop1_spec (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {tv : alloc.vec.Vec Usize} {ts : List Thunk}
    (ht : List.Forall₂ (fun (i : Usize) t => ThunkRep nodes heap i.val t) tv.val ts)
    {reps : alloc.vec.Vec eval.query.table.Rep} {As : List ARep}
    (hr : List.Forall₂ (RepRep nodes heap) reps.val As) (hAt : As.length ≤ ts.length) :
    eval.query.astep.lists.find_loop1 heap look.ctx.program look.ctx.annotations look.ctx.tables
      look.ctx.request look.reps tv reps none (alloc.vec.Vec.new Bool)
      (alloc.vec.Vec.new (Option (eval.query.table.Rep × Option eval.outcome.Place))) 0#usize
      ⦃ x => FForcePost nodes heap gv R As ts x ⦄ := by
  have hlA : reps.val.length = As.length := hr.length_eq
  have hlt : tv.val.length = ts.length := ht.length_eq
  unfold eval.query.astep.lists.find_loop1
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × Option eval.query.table.Halt × alloc.vec.Vec Bool ×
      alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place)) × Usize =>
      2 * (As.length - x.2.2.2.2.val) + x.2.1.isNone.toNat)
    (inv := fun x => heap = x.1 ∧ x.2.2.2.2.val ≤ As.length ∧
      (∀ e, x.2.1 = some e → ∃ q k ρ, e = .Need q ∧ k < As.length ∧ PendAt As ts k ρ ∧ ρ ∉ gv ∧
        PlaceRep nodes heap q ρ ∧ ∀ j ρ', j < k → PendAt As ts j ρ' → ρ' ∈ gv) ∧
      (x.2.1 = none → (∀ j ρ, j < x.2.2.2.2.val → PendAt As ts j ρ → ρ ∈ gv) ∧
        x.2.2.1.val = findForced (As.take x.2.2.2.2.val) (ts.map (forcesB R)) ∧
        x.2.2.2.1.val.length = x.2.2.2.2.val ∧
        ∀ (j : Nat) a t o, As[j]? = some a → ts[j]? = some t → x.2.2.2.1.val[j]? = some o →
          FoundRel nodes heap R a t o))
  · rintro ⟨h, need, fv, dv, k⟩ ⟨rfl, hk, hneed, hnone⟩
    dsimp only at hk hneed hnone ⊢
    unfold eval.query.astep.lists.find_loop1.body
    cases need with
    | some q =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      refine (spec_ok _).mpr ?_
      exact ⟨rfl, hneed, fun h => by cases h⟩
    | none =>
      obtain ⟨hpg, hfv, hdl, hdr⟩ := hnone rfl
      by_cases hkA : k.val < As.length
      · have hk' : k < alloc.vec.Vec.len reps := by
          have := alloc.vec.Vec.len_val reps
          scalar_tac
        obtain ⟨a, ha⟩ : ∃ a, As[k.val]? = some a := ⟨_, List.getElem?_eq_getElem hkA⟩
        obtain ⟨t, htk⟩ : ∃ t, ts[k.val]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨r, hrk, hra⟩ := Lemma.Link.forall₂_getElem?' hr ha
        obtain ⟨i2, hi2, hi2t⟩ := Lemma.Link.forall₂_getElem?' ht htk
        obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (may_bool_spec hra true)
        obtain ⟨k1, hk1, hk1v⟩ := Cursor.usize_succ (k := k) (by scalar_tac)
        have hfl : fv.val.length = k.val := by
          rw [hfv, findForced_length_min]; simp; omega
        have hff : (ts.map (forcesB R))[(As.take k.val).length]? = some (forcesB R t) := by
          simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hkA), htk]
        have htk1 : As.take (k.val + 1) = As.take k.val ++ [a] := by
          rw [List.take_add_one, ha]; rfl
        have hlook : ({ ctx := { program := look.ctx.program,
                                 annotations := look.ctx.annotations,
                                 tables := look.ctx.tables, request := look.ctx.request },
                        reps := look.reps } : eval.query.astep.Look) = look :=
          rfl
        -- the next state when the element gave `out` (no need)
        have hnext : ∀ (out : Option (eval.query.table.Rep × Option eval.outcome.Place))
            (fb : Bool) (fv1 : alloc.vec.Vec Bool)
            (dv1 : alloc.vec.Vec (Option (eval.query.table.Rep × Option eval.outcome.Place))),
            fv1.val = fv.val ++ [fb] → dv1.val = dv.val ++ [out] →
            fb = (a.mayBool true && forcesB R t) → FoundRel nodes heap R a t out →
            (∀ ρ, PendAt As ts k.val ρ → ρ ∈ gv) →
            ((∀ e, (none : Option eval.query.table.Halt) = some e → ∃ q k ρ, e = .Need q ∧ k < As.length ∧
              PendAt As ts k ρ ∧ ρ ∉ gv ∧ PlaceRep nodes heap q ρ ∧
              ∀ j ρ', j < k → PendAt As ts j ρ' → ρ' ∈ gv) ∧
            ((none : Option eval.query.table.Halt) = none →
              (∀ j ρ, j < k1.val → PendAt As ts j ρ → ρ ∈ gv) ∧
              fv1.val = findForced (As.take k1.val) (ts.map (forcesB R)) ∧
              dv1.val.length = k1.val ∧
              ∀ (j : Nat) a t o, As[j]? = some a → ts[j]? = some t → dv1.val[j]? = some o →
                FoundRel nodes heap R a t o)) := by
          intro out fb fv1 dv1 hfv1 hdv1 hfb hfr hpk
          refine ⟨(fun q h => by cases h), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
          · intro j ρ hj hp
            rw [hk1v] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact hpg j ρ hj hp
            · exact hpk ρ hp
          · rw [hk1v, htk1, findForced_snoc a _ _ _ hff, hfv1, hfv, hfb]
          · rw [hdv1, hk1v, List.length_append, hdl]; rfl
          · intro j a' t' o ha' ht' ho
            rw [hdv1] at ho
            by_cases hj : j < dv.val.length
            · rw [List.getElem?_append_left hj] at ho
              exact hdr j a' t' o ha' ht' ho
            · have hj' : j = k.val := by
                have := (List.getElem?_eq_some_iff.mp ho).1
                simp only [List.length_append, List.length_singleton] at this
                omega
              subst hj'
              rw [List.getElem?_append_right (by omega), hdl, Nat.sub_self] at ho
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
              rw [ha] at ha'
              rw [htk] at ht'
              cases ha'
              cases ht'
              subst ho
              exact hfr
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hk',
          Lemma.Machine.scan_vec_index_ok _ _ _ hrk, bind_ok, hb1]
        cases hb1t : b1 with
        | false =>
          have hab : a.mayBool true = false := by rw [← hb1v, hb1t]
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨fv1, hfp, hfv1⟩ := Lemma.Link.gv_push_ok fv false (by scalar_tac)
          obtain ⟨dv1, hdp, hdv1⟩ := Lemma.Link.gv_push_ok dv none (by scalar_tac)
          simp only [hfp, hdp, bind_ok, Std.uncurry_apply_pair, hk1]
          refine (spec_ok _).mpr ?_
          refine ⟨⟨rfl, (by show k1.val ≤ As.length; omega), hnext none false fv1 dv1 hfv1 hdv1 (by simp [hab])
            ⟨fun _ => rfl, fun h => by rw [hab] at h; cases h⟩
            (fun ρ ⟨a', e, Ψ, ha', hb', _, _⟩ => by
              rw [ha] at ha'; cases ha'; rw [hab] at hb'; cases hb')⟩, ?_⟩
          simp only [Option.isNone_none, Bool.toNat_true]
          omega
        | true =>
          have hab : a.mayBool true = true := by rw [← hb1v, hb1t]
          simp only [↓reduceIte]
          rw [Lemma.Machine.scan_vec_index_ok _ _ _ hi2, bind_ok, hlook]
          cases t with
          | ready u =>
            obtain ⟨⟨r2, h2⟩, hf2, rfl, ar, rfl, har⟩ :=
              spec_imp_exists (forced_of_ready hw (look := look) hi2t)
            rw [hf2, bind_ok]
            simp only [Std.uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some]
            obtain ⟨fv1, hfp, hfv1⟩ := Lemma.Link.gv_push_ok fv true (by scalar_tac)
            obtain ⟨dv1, hdp, hdv1⟩ := Lemma.Link.gv_push_ok dv (some (ar, none)) (by scalar_tac)
            simp only [hfp, hdp, bind_ok, Std.uncurry_apply_pair, hk1]
            refine (spec_ok _).mpr ?_
            refine ⟨⟨rfl, (by show k1.val ≤ As.length; omega), hnext (some (ar, none)) true fv1 dv1 hfv1 hdv1
              (by simp [hab, forcesB]) ⟨(fun h => by rw [hab] at h; cases h),
                fun _ => ⟨(fun u' hu' => by cases hu'; exact ⟨ar, rfl, har⟩),
                  fun e Ψ h => by cases h⟩⟩
              (fun ρ ⟨a', e, Ψ, _, _, ht', _⟩ => by rw [htk] at ht'; cases ht')⟩, ?_⟩
            simp only [Option.isNone_none, Bool.toNat_true]
            omega
          | pending e Ψ =>
            obtain ⟨⟨r2, h2⟩, hf2, hpost⟩ :=
              spec_imp_exists (forced_of_pending hn hw (look := look) hrr hsz hi2t)
            obtain ⟨rfl, herr, hok⟩ := hpost
            rw [hf2, bind_ok]
            simp only [Std.uncurry_apply_pair]
            have hPk : PendAt As ts k.val ⟨Ψ, e⟩ := ⟨a, e, Ψ, ha, hab, htk, rfl⟩
            cases r2 with
            | Err q =>
              obtain ⟨q0, hq0, hq, hqg⟩ := herr q rfl
              simp only [bind_ok, Std.uncurry_apply_pair, hk1]
              refine (spec_ok _).mpr ?_
              refine ⟨⟨rfl, (by show k1.val ≤ As.length; omega), fun q' hq' => ?_, fun h => by cases h⟩, ?_⟩
              · cases hq'
                exact ⟨q0, k.val, ⟨Ψ, e⟩, hq0, hkA, hPk, hqg, hq, fun j ρ' hj hp => hpg j ρ' hj hp⟩
              · simp only [Option.isNone_some, Bool.toNat_false, Bool.toNat_true]
                omega
            | Ok out =>
              obtain ⟨hg, hnone', hsome⟩ := hok out rfl
              simp only [core.option.Option.is_some]
              obtain ⟨fv1, hfp, hfv1⟩ := Lemma.Link.gv_push_ok fv out.isSome (by scalar_tac)
              obtain ⟨dv1, hdp, hdv1⟩ := Lemma.Link.gv_push_ok dv out (by scalar_tac)
              simp only [hfp, hdp, bind_ok, Std.uncurry_apply_pair, hk1]
              refine (spec_ok _).mpr ?_
              have hfb : out.isSome = (a.mayBool true && forcesB R (.pending e Ψ)) := by
                rw [hab, forcesB_pending, Bool.true_and]
                cases ho : out with
                | none => simp [(hnone'.mp ho)]
                | some y =>
                  have : (R ⟨Ψ, e⟩).rep.isEmptyB ≠ true := fun h => by
                    rw [← hnone', ho] at h; cases h
                  simp only [Option.isSome_some]
                  cases hE : (R ⟨Ψ, e⟩).rep.isEmptyB
                  · rfl
                  · exact absurd hE this
              refine ⟨⟨rfl, (by show k1.val ≤ As.length; omega), hnext out out.isSome fv1 dv1 hfv1 hdv1 hfb
                ⟨(fun h => by rw [hab] at h; cases h),
                  fun _ => ⟨(fun u h => by cases h), fun e' Ψ' h => by
                    cases h; exact ⟨hnone', hsome⟩⟩⟩
                (fun ρ ⟨a', e', Ψ', _, _, ht', hρ⟩ => by
                  rw [htk] at ht'; cases ht'; rw [hρ]; exact hg)⟩, ?_⟩
              simp only [Option.isNone_none, Bool.toNat_true]
              omega
      · have hk' : ¬ k < alloc.vec.Vec.len reps := by
          intro h'
          have := alloc.vec.Vec.len_val reps
          have : k.val < reps.val.length := by scalar_tac
          omega
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hk']
        refine (spec_ok _).mpr ?_
        have hke : k.val = As.length := by omega
        rw [hke, List.take_length] at hfv
        rw [hke] at hpg hdl
        exact ⟨rfl, (fun q h => by cases h), fun _ => ⟨hpg, hfv, hdl, hdr⟩⟩
  · refine ⟨rfl, by simp, (fun q h => by cases h), fun _ => ⟨(fun j ρ hj => by simp at hj), ?_, by simp,
      fun j a t o _ _ ho => by simp at ho⟩⟩
    simp [findForced]

end Lemma.Link.QueryLists
