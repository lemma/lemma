module
public import Proofs.Sites.U10Ranks

/-! The loops of `graph::unit_candidates`: over the definitions, the tables of a site definition
and their rows, the units that have a size and a rank below the member, each once at its first
occurrence (`seen`). They are the units that `Hnf.nameableUnits` lists (`defs_loop_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open eval.query.graph plan.occurrences.Direct.Insts
open Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Ir.Hnf

/-- The values of a unit of the Rust, (definition, measure, unit). -/
def vals3 (x : Usize × Usize × Usize) : Nat × Nat × Nat := (x.1.val, x.2.1.val, x.2.2.val)

theorem vals3_inj {x y : Usize × Usize × Usize} : vals3 x = vals3 y ↔ x = y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  simp only [vals3, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

theorem mem_map_vals3 {x : Usize × Usize × Usize} {l : List (Usize × Usize × Usize)} :
    vals3 x ∈ l.map vals3 ↔ x ∈ l := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h
    rw [vals3_inj] at hxy
    exact hxy ▸ hy
  · exact List.mem_map_of_mem

open Classical in
/-- The filter of `Hnf.nameableUnits`. -/
noncomputable def nq (P : Program) (A : Annotations) (d l : Nat) : Nat × Nat × Nat → Bool :=
  fun x => decide (UnitNameable P A d l x)

open Classical in
theorem nameableUnits_eq (P : Program) (A : Annotations) (d l : Nat) :
    nameableUnits P A d l = (((List.range P.definitions.length).flatMap fun dd =>
      if SiteDef P A dd then tableUnits P dd else []).filter (nq P A d l)).eraseDups := rfl

theorem eraseDups_snoc {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    (l ++ [x]).eraseDups = if x ∈ l then l.eraseDups else l.eraseDups ++ [x] := by
  rw [List.eraseDups_append]
  split
  · simp [List.removeAll, *]
  · simp [List.removeAll, List.eraseDups_cons, *]

/-- The private index is dropped at loop exit. Keep every accepted candidate
in order, including calls whose key was already in the table. -/
inductive UnitHistory : List (Nat × Nat × Nat) → eval.table.KeyTable → Prop
  | start {t} : eval.table.KeyTable.new = ok t → UnitHistory [] t
  | insert {xs t u key added} : UnitHistory xs t →
      t.insert key 0#usize = ok (added,u) → UnitHistory (xs ++ [vals3 key]) u

/-- The units found so far: those of the candidates `S` that pass `q`, each once, and `seen` holds
their keys. -/
def UInv (q : Nat × Nat × Nat → Bool) (S : List (Nat × Nat × Nat))
    (out : List (Usize × Usize × Usize)) (seen : eval.table.KeyTable) : Prop :=
  out.map vals3 = (S.filter q).eraseDups ∧ seen.entries.val.map (·.key) = out ∧
    WfKeyTable seen ∧ out.length ≤ S.length ∧ UnitHistory (S.filter q) seen

theorem uinv_init (q : Nat × Nat × Nat → Bool) (seen : eval.table.KeyTable)
    (init : eval.table.KeyTable.new = ok seen) (he : seen.entries.val = []) (hw : WfKeyTable seen) : UInv q [] [] seen :=
  ⟨by simp, by simp [he], hw, by simp, .start init⟩

theorem uinv_skip {q : Nat × Nat × Nat → Bool} {S : List (Nat × Nat × Nat)}
    {out : List (Usize × Usize × Usize)} {seen : eval.table.KeyTable} (v : Nat × Nat × Nat)
    (hq : q v = false) (h : UInv q S out seen) : UInv q (S ++ [v]) out seen := by
  obtain ⟨h1, h2, h3, h4, history⟩ := h
  refine ⟨?_, h2, h3, by simp; omega, by simpa [List.filter_append, hq] using history⟩
  rw [h1, List.filter_append]
  simp [hq]

theorem uinv_add {q : Nat × Nat × Nat → Bool} {S : List (Nat × Nat × Nat)}
    {out : List (Usize × Usize × Usize)} {seen : eval.table.KeyTable} {x : Usize × Usize × Usize}
    (hq : q (vals3 x) = true) (h : UInv q S out seen) {b1 : Bool} {seen2 : eval.table.KeyTable}
    (call : seen.insert x 0#usize = ok (b1,seen2))
    (hins : Inserted seen x 0#usize (b1, seen2)) (hw : WfKeyTable seen2) :
    UInv q (S ++ [vals3 x]) (if b1 then out ++ [x] else out) seen2 := by
  obtain ⟨h1, h2, h3, h4, history⟩ := h
  have hf : (S ++ [vals3 x]).filter q = S.filter q ++ [vals3 x] := by
    rw [List.filter_append]; simp [hq]
  have next := history.insert call
  rw [← hf] at next
  rcases hins with ⟨rfl, hnew, he⟩ | ⟨rfl, ⟨e, he, hek⟩, rfl⟩
  · have hx : x ∉ out := by
      intro hx
      rw [← h2] at hx
      obtain ⟨e, he', hek⟩ := List.mem_map.mp hx
      exact hnew e he' hek
    have hv : vals3 x ∉ S.filter q := by
      intro hv
      rw [← List.mem_eraseDups, ← h1, mem_map_vals3] at hv
      exact hx hv
    simp only [↓reduceIte]
    refine ⟨?_, ?_, hw, by simp; omega, next⟩
    · rw [hf, eraseDups_snoc]
      simp only [hv, ↓reduceIte, ← h1]
      simp
    · rw [he]; simp [h2]
  · have hx : x ∈ out := by
      rw [← h2]; exact List.mem_map.mpr ⟨e, he, hek⟩
    have hv : vals3 x ∈ S.filter q := by
      rw [← List.mem_eraseDups, ← h1, mem_map_vals3]; exact hx
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, h2, h3, by simp; omega, next⟩
    rw [hf, eraseDups_snoc]
    simp only [hv, ↓reduceIte, h1]

/-- The units of the rows of a table of the Rust. -/
def rowUnits (dd : Nat) (t : ir.program.Table) : List (Nat × Nat × Nat) :=
  t.rows.val.map fun ur => (dd, t.measure.val, ur.name.val)

theorem ctx_eta (ctx : eval.context.Ctx) :
    eval.context.Ctx.mk (ir.program.Program.mk ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root) ctx.annotations ctx.tables ctx.request = ctx := rfl

/-- What the loops need of the context and the rank. -/
structure UEnv (ctx : eval.context.Ctx) (P : Program) (A : Annotations) (d l : Nat)
    (rank : Usize) : Prop where
  prog : ProgramRep ctx.program P
  ann : AnnRep ctx.annotations P A
  tables : TablesRep ctx.program ctx.annotations ctx.tables
  rank : rank.val = (Evidence.ofPlan P A).member d l

/-- The end of a body of a loop: the next index, and the state carried on. -/
theorem step_tail {α β γ : Type} {Q : ControlFlow (α × β × Usize) γ → Prop} (j : Usize)
    (hj : j.val + 1 ≤ Usize.max) (a : α) (b : β)
    (hQ : ∀ j1 : Usize, j1.val = j.val + 1 → Q (cont (a, b, j1))) :
    (do
      let r2 ← j + 1#usize
      ok (cont (a, b, r2)) : Result (ControlFlow (α × β × Usize) γ)) ⦃ Q ⦄ := by
  obtain ⟨j1, hj1e, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
  rw [hj1e, bind_ok, spec_ok]
  exact hQ j1 (by simpa using hj1v)

/-- The loop over the rows of a table. -/
theorem rows_loop_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations} {d l : Nat}
    {rank : Usize} (E : UEnv ctx P A d l rank) (dd : Usize)
    (tb : ir.program.Table)
    (out : alloc.vec.Vec (Usize × Usize × Usize)) (seen : eval.table.KeyTable)
    (S : List (Nat × Nat × Nat)) (r1 : Usize) (hr : r1.val ≤ tb.rows.val.length)
    (hI : UInv (nq P A d l) S out.val seen)
    (hroom : S.length + (tb.rows.val.length - r1.val) < Usize.max) :
    UnitScan.candidate_rows_loop Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _)
      ⟨seen,out⟩ ctx.program.exprs ctx.program.definitions ctx.program.measures ctx.program.root
      ctx.annotations ctx.tables ctx.request rank dd () tb r1 ⦃ p =>
      p.1 = .Ok () ∧ UInv (nq P A d l) (S ++ (rowUnits dd.val tb).drop r1.val)
        p.2.1.units.val p.2.1.seen ⦄ := by
  unfold UnitScan.candidate_rows_loop
  apply loop.spec_decr_nat
    (measure := fun q : UnitScan × plan.occurrences.Direct × Usize =>
      tb.rows.val.length - q.2.2.val)
    (inv := fun q => ∃ S', r1.val ≤ q.2.2.val ∧ q.2.2.val ≤ tb.rows.val.length ∧
      S' ++ (rowUnits dd.val tb).drop q.2.2.val = S ++ (rowUnits dd.val tb).drop r1.val ∧
      UInv (nq P A d l) S' q.1.units.val q.1.seen ∧ S'.length + (tb.rows.val.length - q.2.2.val) < Usize.max)
  · rintro ⟨⟨sn,o⟩, ⟨⟩, j⟩ ⟨S', hj1, hj2, hS', hI', hr'⟩
    dsimp only at hj1 hj2 hS' hI' hr' ⊢
    unfold UnitScan.candidate_rows_loop.body
    by_cases hlt : j < alloc.vec.Vec.len tb.rows
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < tb.rows.val.length := (vec_len_lt tb.rows j).mp hlt
      obtain ⟨ur, hur⟩ : ∃ ur, tb.rows.val[j.val]? = some ur :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hur, bind_ok]
      rw [ctx_eta]
      have hdrop : (rowUnits dd.val tb).drop j.val =
          (dd.val, tb.measure.val, ur.name.val) :: (rowUnits dd.val tb).drop (j.val + 1) := by
        unfold rowUnits
        rw [List.drop_eq_getElem_cons (by simpa using hlt')]
        simp [(List.getElem?_eq_some_iff.mp hur).2]
      have hv : vals3 (dd, tb.measure, ur.name) = (dd.val, tb.measure.val, ur.name.val) := rfl
      have hlen' : S'.length < Usize.max := by omega
      obtain ⟨o1, ho1, ho1v⟩ := spec_imp_exists (size_row_plan E.prog E.tables dd tb.measure ur.name)
      rw [ho1, bind_ok]
      simp only [core.option.Option.is_some]
      -- the step on one unit
      have hrl : tb.rows.val.length ≤ Usize.max := tb.rows.property
      have hcont : ∀ (o' : alloc.vec.Vec (Usize × Usize × Usize)) (s' : eval.table.KeyTable)
          (j1 : Usize), j1.val = j.val + 1 →
          UInv (nq P A d l) (S' ++ [(dd.val, tb.measure.val, ur.name.val)]) o'.val s' →
          (∃ S'', r1.val ≤ j1.val ∧ j1.val ≤ tb.rows.val.length ∧
            S'' ++ (rowUnits dd.val tb).drop j1.val = S ++ (rowUnits dd.val tb).drop r1.val ∧
            UInv (nq P A d l) S'' o'.val s' ∧
            S''.length + (tb.rows.val.length - j1.val) < Usize.max) ∧
          tb.rows.val.length - j1.val < tb.rows.val.length - j.val := by
        intro o' s' j1 hj1v' hp
        refine ⟨⟨S' ++ [(dd.val, tb.measure.val, ur.name.val)], by omega, by omega, ?_, hp,
          by simp; omega⟩, by omega⟩
        rw [hj1v', List.append_assoc, List.singleton_append, ← hdrop, hS']
      have hj1 : j.val + 1 ≤ Usize.max := by omega
      by_cases hb : o1.isSome = true
      · simp only [hb, ↓reduceIte]
        have hs : ((P.definitions[dd.val]?).bind fun D => D.size tb.measure.val ur.name.val).isSome :=
          ho1v.mp hb
        obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists (unit_rank_plan E.ann E.tables dd tb.measure ur.name hs)
        rw [hi2, bind_ok]
        by_cases hlt2 : i2 < rank
        · simp only [hlt2, ↓reduceIte]
          have hq : nq P A d l (dd.val, tb.measure.val, ur.name.val) = true := by
            unfold nq
            simp only [decide_eq_true_eq, UnitNameable]
            refine ⟨hs, ?_⟩
            rw [← hi2v, ← E.rank]
            exact hlt2
          have hroom' : (∀ e ∈ sn.entries.val, e.key ≠ (dd, tb.measure, ur.name)) →
              sn.entries.val.length + 1 ≤ Usize.max := by
            intro _
            have h1 : sn.entries.val.length = o.val.length := by
              rw [← hI'.2.1, List.length_map]
            have := hI'.2.2.2.1
            omega
          obtain ⟨⟨b1, seen2⟩, hins, hinsI, hw2⟩ := spec_imp_exists
            (insert_spec' sn (dd, tb.measure, ur.name) 0#usize hI'.2.2.1 hroom')
          simp only [Lemma_irEvalTableIndexBuffer.remember, hins, uncurry, bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch]
          have hU := uinv_add (x := (dd, tb.measure, ur.name)) hq hI' hins hinsI hw2
          cases b1 with
          | true =>
            simp only [↓reduceIte]
            have hol : o.val.length < Usize.max := by have := hI'.2.2.2.1; omega
            obtain ⟨o2, ho2, ho2v⟩ := spec_imp_exists
              (alloc.vec.Vec.push_spec o (dd, tb.measure, ur.name) hol)
            simp only [Lemma_irPlanTypingSlot.store,ho2,uncurry,bind_ok]
            refine step_tail (α := UnitScan) (β := plan.occurrences.Direct) j hj1 ⟨seen2,o2⟩ () (fun j1 hj1v => hcont o2 seen2 j1 hj1v ?_)
            simp only [↓reduceIte] at hU
            show UInv _ _ o2.val seen2
            rw [ho2v]; exact hU
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine step_tail (α := UnitScan) (β := plan.occurrences.Direct) j hj1 ⟨seen2,o⟩ () (fun j1 hj1v => hcont o seen2 j1 hj1v ?_)
            simp only [Bool.false_eq_true, ↓reduceIte] at hU
            exact hU
        · simp only [hlt2, ↓reduceIte]
          refine step_tail (α := UnitScan) (β := plan.occurrences.Direct) j hj1 ⟨sn,o⟩ () (fun j1 hj1v => hcont o sn j1 hj1v (uinv_skip _ ?_ hI'))
          unfold nq
          simp only [decide_eq_false_iff_not, UnitNameable, not_and]
          intro _ h
          rw [← hi2v, ← E.rank] at h
          exact hlt2 h
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        refine step_tail (α := UnitScan) (β := plan.occurrences.Direct) j hj1 ⟨sn,o⟩ () (fun j1 hj1v => hcont o sn j1 hj1v (uinv_skip _ ?_ hI'))
        unfold nq
        simp only [decide_eq_false_iff_not, UnitNameable, not_and]
        intro hs
        exact absurd (ho1v.mpr hs) hb
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = tb.rows.val.length := by
        have := (vec_len_lt tb.rows j).not.mp hlt; omega
      have hdn : (rowUnits dd.val tb).drop j.val = [] := by
        unfold rowUnits; rw [this]; simp
      rw [hdn, List.append_nil] at hS'
      rw [← hS']
      exact ⟨trivial,hI'⟩
  · exact ⟨S, le_refl _, hr, rfl, hI, hroom⟩

/-- The rows of the tables from `t`, those of a site only. -/
def tabRows (b : Bool) (tables : List ir.program.Table) (t : Nat) : Nat :=
  if b then ((tables.drop t).map fun x => x.rows.val.length).sum else 0

/-- The units of the tables from `t`, those of a site only. -/
def tabUnits (b : Bool) (dd : Nat) (tables : List ir.program.Table) (t : Nat) :
    List (Nat × Nat × Nat) :=
  if b then (tables.drop t).flatMap (rowUnits dd) else []

theorem rowUnits_length (dd : Nat) (t : ir.program.Table) :
    (rowUnits dd t).length = t.rows.val.length := by
  simp [rowUnits]

/-- The loop over the tables of a definition, those of a site only. -/
theorem tables_loop_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations} {d l : Nat}
    {rank : Usize} (E : UEnv ctx P A d l rank) (dd : Usize)
    (D : ir.program.Definition) (hD : ctx.program.definitions.val[dd.val]? = some D)
    (out : alloc.vec.Vec (Usize × Usize × Usize)) (seen : eval.table.KeyTable)
    (S : List (Nat × Nat × Nat)) (t1 : Usize) (ht1 : t1.val ≤ D.tables.val.length)
    (hI : UInv (nq P A d l) S out.val seen)
    (hroom : S.length + tabRows true D.tables.val t1.val < Usize.max) :
    UnitScan.candidate_tables_loop Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _)
      ⟨seen,out⟩ ctx.program ctx.annotations ctx.tables ctx.request rank dd () t1 ⦃ p =>
      p.1 = .Ok () ∧ UInv (nq P A d l) (S ++ tabUnits true dd.val D.tables.val t1.val)
        p.2.1.units.val p.2.1.seen ⦄ := by
  unfold UnitScan.candidate_tables_loop
  apply loop.spec_decr_nat
    (measure := fun q : UnitScan × plan.occurrences.Direct × Usize =>
      D.tables.val.length - q.2.2.val)
    (inv := fun q => ∃ S', t1.val ≤ q.2.2.val ∧ q.2.2.val ≤ D.tables.val.length ∧
      S' ++ tabUnits true dd.val D.tables.val q.2.2.val = S ++ tabUnits true dd.val D.tables.val t1.val ∧
      UInv (nq P A d l) S' q.1.units.val q.1.seen ∧ S'.length + tabRows true D.tables.val q.2.2.val < Usize.max)
  · rintro ⟨⟨sn,o⟩, ⟨⟩, t⟩ ⟨S', ht1', ht2, hS', hI', hr'⟩
    dsimp only at ht1' ht2 hS' hI' hr' ⊢
    unfold UnitScan.candidate_tables_loop.body
    rw [vec_index_ok hD, bind_ok]
    by_cases hlt : t < alloc.vec.Vec.len D.tables
    · simp only [hlt, ↓reduceIte]
      have hlt' : t.val < D.tables.val.length := (vec_len_lt D.tables t).mp hlt
      obtain ⟨tb, htb⟩ : ∃ tb, D.tables.val[t.val]? = some tb :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have htbv : D.tables.val[t.val] = tb := (List.getElem?_eq_some_iff.mp htb).2
      have hdrop : D.tables.val.drop t.val = tb :: D.tables.val.drop (t.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', htbv]
      have hrows : tabRows true D.tables.val t.val =
          tb.rows.val.length + tabRows true D.tables.val (t.val + 1) := by
        simp only [tabRows, ↓reduceIte, hdrop, List.map_cons, List.sum_cons]
      have hunits : tabUnits true dd.val D.tables.val t.val =
          rowUnits dd.val tb ++ tabUnits true dd.val D.tables.val (t.val + 1) := by
        simp only [tabUnits, ↓reduceIte, hdrop, List.flatMap_cons]
      obtain ⟨⟨res, ⟨s1,o1⟩, ⟨⟩⟩, hr, ok, hrI⟩ := spec_imp_exists (rows_loop_spec E dd tb o sn S'
        0#usize (by simp) hI' (by rw [hrows] at hr'; simp; omega))
      dsimp only at ok hrI
      subst res
      unfold UnitScan.candidate_rows
      simp only [vec_index_ok hD,vec_index_ok htb,bind_ok,hr,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      have htl : D.tables.val.length ≤ Usize.max := D.tables.property
      refine step_tail (α := UnitScan) (β := plan.occurrences.Direct) t (by omega) ⟨s1,o1⟩ () (fun t2 ht2v => ?_)
      have hfin : (∃ S'', t1.val ≤ t2.val ∧ t2.val ≤ D.tables.val.length ∧
          S'' ++ tabUnits true dd.val D.tables.val t2.val =
            S ++ tabUnits true dd.val D.tables.val t1.val ∧
          UInv (nq P A d l) S'' o1.val s1 ∧
          S''.length + tabRows true D.tables.val t2.val < Usize.max) ∧
          D.tables.val.length - t2.val < D.tables.val.length - t.val := by
        refine ⟨⟨S' ++ rowUnits dd.val tb, by omega, by omega, ?_, ?_, ?_⟩, by omega⟩
        · rw [ht2v, List.append_assoc, ← hunits, hS']
        · simpa using hrI
        · rw [hrows] at hr'
          rw [ht2v, List.length_append, rowUnits_length]
          omega
      exact hfin
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.val.length := by
        have := (vec_len_lt D.tables t).not.mp hlt; omega
      have hdn : tabUnits true dd.val D.tables.val t.val = [] := by
        simp [tabUnits, this]
      rw [hdn, List.append_nil] at hS'
      rw [← hS']
      exact ⟨trivial,hI'⟩
  · exact ⟨S, le_refl _, ht1, rfl, hI, hroom⟩

/-- The units of the definitions from `dd`, of the site definitions only. -/
def siteRest (s : List Bool) (defs : List ir.program.Definition) (dd : Nat) :
    List (Nat × Nat × Nat) :=
  (List.range' dd (defs.length - dd)).flatMap fun k =>
    if s[k]? = some true then ((defs[k]?).map fun D => D.tables.val.flatMap (rowUnits k)).getD []
    else []

/-- The rows of the definitions from `dd`. -/
def defRowsFrom (defs : List ir.program.Definition) (dd : Nat) : Nat :=
  ((defs.drop dd).map rowsOf).sum

theorem flatMap_rowUnits_length (k : Nat) (D : ir.program.Definition) :
    (D.tables.val.flatMap (rowUnits k)).length = rowsOf D := by
  unfold rowsOf
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro t _
  exact rowUnits_length k t

/-- The loop over the definitions. -/
theorem defs_loop_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations} {d l : Nat}
    {rank : Usize} (E : UEnv ctx P A d l rank) (is_site : alloc.vec.Vec Bool)
    (hsl : is_site.val.length = ctx.program.definitions.val.length)
    (out : alloc.vec.Vec (Usize × Usize × Usize)) (seen : eval.table.KeyTable)
    (S : List (Nat × Nat × Nat)) (dd : Usize) (hdd : dd.val ≤ ctx.program.definitions.val.length)
    (hI : UInv (nq P A d l) S out.val seen)
    (hroom : S.length + defRowsFrom ctx.program.definitions.val dd.val < Usize.max) :
    scan_units_loop Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _)
      ctx.program ctx.annotations ctx.tables ctx.request rank is_site.deref () ⟨seen,out⟩ dd ⦃ r =>
      ∃ units, r.1 = .Ok units ∧
      (∃ seen', UInv (nq P A d l) (S ++ siteRest is_site.val ctx.program.definitions.val dd.val)
        units.val seen') ∧
      (S ++ siteRest is_site.val ctx.program.definitions.val dd.val).length < Usize.max ⦄ := by
  unfold scan_units_loop
  have hn : ctx.program.definitions.val.length ≤ Usize.max := ctx.program.definitions.property
  apply loop.spec_decr_nat
    (measure := fun q : plan.occurrences.Direct × UnitScan × Usize =>
      ctx.program.definitions.val.length - q.2.2.val)
    (inv := fun q => ∃ S', dd.val ≤ q.2.2.val ∧ q.2.2.val ≤ ctx.program.definitions.val.length ∧
      S' ++ siteRest is_site.val ctx.program.definitions.val q.2.2.val =
        S ++ siteRest is_site.val ctx.program.definitions.val dd.val ∧
      UInv (nq P A d l) S' q.2.1.units.val q.2.1.seen ∧
      S'.length + defRowsFrom ctx.program.definitions.val q.2.2.val < Usize.max)
  · rintro ⟨⟨⟩, ⟨sn,o⟩, k⟩ ⟨S', hk1, hk2, hS', hI', hr'⟩
    dsimp only at hk1 hk2 hS' hI' hr' ⊢
    unfold scan_units_loop.body
    by_cases hlt : k < alloc.vec.Vec.len ctx.program.definitions
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < ctx.program.definitions.val.length :=
        (vec_len_lt ctx.program.definitions k).mp hlt
      obtain ⟨D, hD⟩ : ∃ D, ctx.program.definitions.val[k.val]? = some D :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hDv : ctx.program.definitions.val[k.val] = D := (List.getElem?_eq_some_iff.mp hD).2
      obtain ⟨b0, hb0⟩ : ∃ b, is_site.val[k.val]? = some b :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hdrop : ctx.program.definitions.val.drop k.val =
          D :: ctx.program.definitions.val.drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', hDv]
      have hrows : defRowsFrom ctx.program.definitions.val k.val =
          rowsOf D + defRowsFrom ctx.program.definitions.val (k.val + 1) := by
        simp only [defRowsFrom, hdrop, List.map_cons, List.sum_cons]
      have hrest : siteRest is_site.val ctx.program.definitions.val k.val =
          tabUnits b0 k.val D.tables.val 0 ++
            siteRest is_site.val ctx.program.definitions.val (k.val + 1) := by
        unfold siteRest
        have : ctx.program.definitions.val.length - k.val =
            (ctx.program.definitions.val.length - (k.val + 1)) + 1 := by omega
        rw [this, List.range'_succ, List.flatMap_cons, hb0, hD]
        congr 1
        cases b0 <;> simp [tabUnits]
      have htr : tabRows b0 D.tables.val 0 ≤ rowsOf D := by
        cases b0 <;> simp [tabRows, rowsOf]
      have next (o1 : alloc.vec.Vec (Usize × Usize × Usize)) (s1 : eval.table.KeyTable)
          (hrI : UInv (nq P A d l) (S' ++ tabUnits b0 k.val D.tables.val 0) o1.val s1)
          (k2 : Usize) (hk2v : k2.val = k.val + 1) :
          (∃ S'', dd.val ≤ k2.val ∧ k2.val ≤ ctx.program.definitions.val.length ∧
          S'' ++ siteRest is_site.val ctx.program.definitions.val k2.val =
            S ++ siteRest is_site.val ctx.program.definitions.val dd.val ∧
          UInv (nq P A d l) S'' o1.val s1 ∧
          S''.length + defRowsFrom ctx.program.definitions.val k2.val < Usize.max) ∧
          ctx.program.definitions.val.length - k2.val <
            ctx.program.definitions.val.length - k.val := by
        have hlenU : (tabUnits b0 k.val D.tables.val 0).length ≤ rowsOf D := by
          cases b0
          · simp [tabUnits]
          · simp only [tabUnits, ↓reduceIte, List.drop_zero]
            rw [flatMap_rowUnits_length]
        refine ⟨⟨S' ++ tabUnits b0 k.val D.tables.val 0, by omega, by omega, ?_, hrI, ?_⟩,
          by omega⟩
        · rw [hk2v, List.append_assoc, ← hrest, hS']
        · rw [hrows] at hr'
          rw [hk2v, List.length_append]
          omega
      have hb : is_site.deref.val[k.val]? = some b0 := by rw [deref_val]; exact hb0
      rw [slice_index_ok hb, bind_ok]
      cases b0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact step_tail (α := plan.occurrences.Direct) (β := UnitScan) k (by omega) () ⟨sn,o⟩ (next o sn (by simpa [tabUnits] using hI'))
      | true =>
        obtain ⟨⟨res,⟨s1,o1⟩,⟨⟩⟩, hr, ok, hrI⟩ := spec_imp_exists (tables_loop_spec E k D hD
          o sn S' 0#usize (by simp) hI' (by rw [hrows] at hr'; simp; omega))
        dsimp only at ok hrI
        subst res
        simp only [↓reduceIte,UnitScan.candidate_tables,hr,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        exact step_tail (α := plan.occurrences.Direct) (β := UnitScan) k (by omega) () ⟨s1,o1⟩ (next o1 s1 hrI)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = ctx.program.definitions.val.length := by
        have := (vec_len_lt ctx.program.definitions k).not.mp hlt; omega
      have hdn : siteRest is_site.val ctx.program.definitions.val k.val = [] := by
        simp [siteRest, this]
      rw [hdn, List.append_nil] at hS'
      refine ⟨o, rfl, ⟨sn, ?_⟩, ?_⟩
      · rw [← hS']
        exact hI'
      · rw [← hS']
        omega
  · exact ⟨S, le_refl _, hdd, rfl, hI, hroom⟩

theorem rows_map_rep {nodes : List ir.program.Node} {k m : Nat} :
    ∀ {L : List ir.program.UnitRow} {M : List UnitRow}, List.Forall₂ (UnitRowRep nodes) L M →
      (L.map fun ur => (k, m, ur.name.val)) = M.map fun r => (k, m, r.name)
  | _, _, .nil => rfl
  | _, _, .cons hx hr => by simp only [List.map_cons, hx.1.1, rows_map_rep hr]

theorem rowUnits_rep {nodes : List ir.program.Node} {k : Nat} {t : ir.program.Table} {u : Table}
    (h : TableRep nodes t u) : rowUnits k t = u.rows.map fun r => (k, u.measure, r.name) := by
  unfold rowUnits
  rw [h.1.1]
  exact rows_map_rep h.2

theorem tables_flatMap_rep {nodes : List ir.program.Node} {k : Nat} :
    ∀ {L : List ir.program.Table} {M : List Table}, List.Forall₂ (TableRep nodes) L M →
      L.flatMap (rowUnits k) = M.flatMap fun t => t.rows.map fun r => (k, t.measure, r.name)
  | _, _, .nil => rfl
  | _, _, .cons hx hr => by
    simp only [List.flatMap_cons, rowUnits_rep hx, tables_flatMap_rep hr]

theorem defUnits_rep {nodes : List ir.program.Node} {k : Nat} {rd : ir.program.Definition}
    {D : Definition} (h : DefRep nodes rd D) :
    rd.tables.val.flatMap (rowUnits k) =
      D.tables.flatMap fun t => t.rows.map fun r => (k, t.measure, r.name) :=
  tables_flatMap_rep h.2.2

open Classical in
/-- The units of the site definitions of the Rust are those of the Lean, given the marks of
`site_definitions_spec`. -/
theorem siteRest_zero {rp : ir.program.Program} {P : Program} {A : Annotations}
    (hprog : ProgramRep rp P) (s : List Bool)
    (hs : ∀ dd < P.definitions.length, (s[dd]? = some true ↔ SiteDef P A dd)) :
    siteRest s rp.definitions.val 0 = (List.range P.definitions.length).flatMap fun dd =>
      if SiteDef P A dd then tableUnits P dd else [] := by
  have hlen : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  unfold siteRest
  rw [Nat.sub_zero, hlen, ← List.range_eq_range']
  apply List.flatMap_congr
  intro k hk
  have hk' : k < P.definitions.length := List.mem_range.mp hk
  obtain ⟨D, hD⟩ : ∃ D, P.definitions[k]? = some D := ⟨_, List.getElem?_eq_getElem hk'⟩
  obtain ⟨rd, hrd, hrep⟩ := Lemma.Link.forall₂_getElem?' hprog.1 hD
  by_cases hsd : SiteDef P A k
  · have h1 : s[k]? = some true := (hs k hk').mpr hsd
    simp only [h1, hsd, ↓reduceIte, hrd, Option.map_some, Option.getD_some, tableUnits, hD]
    exact defUnits_rep hrep
  · have h1 : ¬ s[k]? = some true := fun h => hsd ((hs k hk').mp h)
    simp only [h1, hsd, ↓reduceIte]

theorem defRowsFrom_zero {rp : ir.program.Program} {P : Program} (hprog : ProgramRep rp P)
    (hP : P.Fits) : defRowsFrom rp.definitions.val 0 + 1 ≤ Usize.max := by
  have := Encode.rows_room hprog hP
  unfold defRowsFrom
  rw [List.drop_zero]
  exact this

end Lemma.Link.RoomUnit
