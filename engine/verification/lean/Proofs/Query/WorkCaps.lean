module

public import Proofs.Query.SizeBase
public import Proofs.Query.SizeAStep
public import Proofs.Query.SiteWalk
public import Proofs.Query.RuleUnits
public import Proofs.Query.ReqValSize
public import Proofs.Sites.U8AppAgree
public import Proofs.Steps.GivenRequest
public import Proofs.Machine.TreeRoom
public import Proofs.WorksFinite

/-! The sizes of the program and of the request that the work of `query` and `must` is counted in, and that
what the Rust reads of them is below these sizes (`progCap_of`, `named_within`). -/

@[expose] public section

open Classical

namespace Lemma.Ir

/-- The most that `f` gives for an item of a list. -/
def mostOf {α : Type} (f : α → Nat) (xs : List α) : Nat := (xs.map f).foldr max 0

theorem le_mostOf {α : Type} (f : α → Nat) {x : α} : ∀ {xs : List α}, x ∈ xs → f x ≤ mostOf f xs
  | y :: ys, h => by
    simp only [mostOf, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (le_mostOf f h).trans (Nat.le_max_right _ _)

/-- The most members of a definition. -/
def Program.mostMembers (P : Program) : Nat := mostOf (·.members.length) P.definitions

/-- The most labels of the key of a definition. -/
def Program.mostKeys (P : Program) : Nat := mostOf (·.key.length) P.definitions

/-- The members of a program. -/
def Program.memberCount (P : Program) : Nat := (P.definitions.map (·.members.length)).sum

/-- The applications of a program: the pairs of a definition and a name that it applies something by. -/
noncomputable def Program.applicationCount (P : Program) (A : Annotations) : Nat :=
  {p : Nat × Nat | P.application A p.1 p.2 ≠ none}.ncard

/-- The most parts of an expression of a program. -/
noncomputable def Program.mostParts (P : Program) : Nat := sSup {n | ∃ e, P.HasExpr e ∧ n = e.parts.length}

theorem Program.parts_le {P : Program} {e : Expr} (h : P.HasExpr e) : e.parts.length ≤ P.mostParts := by
  refine le_csSup (Set.Finite.bddAbove ?_) ⟨e, h, rfl⟩
  refine ((Works.exprs_finite P).image fun e : Expr => e.parts.length).subset ?_
  rintro n ⟨e, h, rfl⟩
  exact ⟨e, h, rfl⟩

/-- The most that `f` gives for a value of a request. -/
noncomputable def Ctx.mostOfValues (c : Ctx) (f : ReqVal → Nat) : Nat :=
  sSup {n | ∃ k rv, c.req k = some rv ∧ n = f rv}

theorem Ctx.le_values {c : Ctx} (hf : {k | c.req k ≠ none}.Finite) (f : ReqVal → Nat) {k : Key} {rv : ReqVal}
    (h : c.req k = some rv) : f rv ≤ c.mostOfValues f := by
  refine le_csSup (Set.Finite.bddAbove ?_) ⟨k, rv, h, rfl⟩
  refine (hf.image fun k => ((c.req k).map f).getD 0).subset ?_
  rintro n ⟨k, rv, h, rfl⟩
  exact ⟨k, by simp [h], by simp [h]⟩

/-- The most cells that a value of a request adds. -/
noncomputable def Ctx.valueCost (c : Ctx) : Nat := c.mostOfValues ReqVal.cost

/-- The most units that a value of a request names. -/
noncomputable def Ctx.valueUnits (c : Ctx) : Nat := c.mostOfValues fun rv => rv.pathsRead.length

/-- The most parts of a path that a value of a request names. -/
noncomputable def Ctx.valuePath (c : Ctx) : Nat := c.mostOfValues fun rv => mostOf List.length rv.pathsRead

end Lemma.Ir

namespace Lemma.Size

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec

variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}

/-! ## The tables -/

theorem keys_of_table (t : eval.table.KeyTable) : t.entries.val.length =
    (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)).length := by simp

/-- An entry of a table is found by its key. -/
theorem entry_found {t : eval.table.KeyTable} {e : eval.table.KeyEntry} (he : e ∈ t.entries.val) :
    keyGet t e.key.1.val e.key.2.1.val e.key.2.2.val ≠ none := by
  rw [keyGet_eq]
  intro h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h e he (by simp [keyIs])

/-- The key of a member is one of the keys of the members. -/
theorem member_key_at {D : Definition} {m : MemberDecl} (hm : m ∈ D.members) : ∀ {Ds : List Definition} (i : Nat)
    {j : Nat}, Ds[j]? = some D → (i + j, m.label, 0) ∈ QueryGraph.memberKeys Ds i
  | [], _, _, h => by simp at h
  | D0 :: Ds, i, j, h => by
    unfold QueryGraph.memberKeys
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, by simp⟩)
    | succ j =>
      refine List.mem_append_right _ ?_
      have := member_key_at hm (i + 1) (j := j) (by simpa using h)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

/-- The entries of the table of members are the members of the program. -/
theorem members_le {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) :
    ctx.tables.members.entries.val.length ≤ P.memberCount := by
  have h1 := QueryGraph.memberKeys_length P.definitions 0
  unfold Program.memberCount
  rw [← h1, keys_of_table]
  refine (hT.1.1.1.subperm fun k hk => ?_).length_le
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  have h := entry_found he
  rw [hT.1.2] at h
  unfold onTwo at h
  split at h
  · rename_i h0
    rw [h0]
    unfold memberAt at h
    cases hD : ctx.program.definitions.val[e.key.1.val]? with
    | none => rw [hD] at h; exact absurd rfl h
    | some rD =>
    rw [hD, Option.bind_some] at h
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨hil, hl, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    obtain ⟨D, hD', hrep⟩ := Lists.forall₂_getElem?_left hp.1 hD
    obtain ⟨m, hm, hmr⟩ := Lists.forall₂_getElem?_left hrep.1 (List.getElem?_eq_getElem hil)
    have hlab : m.label = e.key.2.1.val := by
      have h2 := hmr.1.1
      rw [← h2]
      simpa using hl
    rw [← hlab]
    exact by simpa using member_key_at (List.mem_of_getElem? hm) 0 hD'
  · exact absurd rfl h

/-- The entries of the table of applications are the applications of the program. -/
theorem apps_le {P : Program} {A : Annotations} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hb : PartsBelow ctx.program.exprs.nodes.val) :
    ctx.tables.application_of.entries.val.length ≤ P.applicationCount A := by
  have hA := hT.2.2.2.2.1
  set es := ctx.tables.application_of.entries.val with hes
  have hfin : {p : Nat × Nat | P.application A p.1 p.2 ≠ none}.Finite := by
    refine (List.finite_toSet (es.map fun e => (e.key.1.val, e.key.2.1.val))).subset ?_
    rintro ⟨d, n⟩ h
    obtain ⟨⟨l, x⟩, h⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨e, he, h1, h2⟩ := RoomUnit.app_entry_any hp hT d n l x h
    exact List.mem_map.mpr ⟨e, he, by rw [h1, h2]⟩
  have hzero : ∀ e ∈ es, e.key.2.2.val = 0 := fun e he => by
    have h := entry_found he
    have h1 := hA.2 e.key.1.val e.key.2.1.val e.key.2.2.val
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp h
    rw [hk] at h1
    exact h1.1
  have hnd : (es.map fun e => (e.key.1.val, e.key.2.1.val)).Nodup := by
    have h1 : ((es.map fun e => (e.key.1.val, e.key.2.1.val)).map fun p : Nat × Nat => (p.1, p.2, 0)).Nodup := by
      rw [List.map_map]
      have e1 : es.map ((fun p : Nat × Nat => (p.1, p.2, 0)) ∘ fun e => (e.key.1.val, e.key.2.1.val)) =
          es.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val) :=
        List.map_congr_left fun e he => by simp [hzero e he]
      rw [e1]
      exact hA.1.1
    exact List.Nodup.of_map _ h1
  have hl : es.length = (es.map fun e => (e.key.1.val, e.key.2.1.val)).length := by simp
  unfold Program.applicationCount
  rw [hl, ← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ hfin
  intro p hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (by simpa using hm : p ∈ es.map fun e => (e.key.1.val, e.key.2.1.val))
  obtain ⟨o, ho, hn, hs⟩ := spec_imp_exists (RoomUnit.application_agree_any ctx e.key.1 e.key.2.1 (A := A) hp hT hb)
  obtain ⟨o', ho', hov⟩ := spec_imp_exists (application_spec hT e.key.1 e.key.2.1)
  obtain rfl : o = o' := by rw [ho] at ho'; simpa using ho'
  cases o with
  | some p =>
    obtain ⟨l, x, -, h, -⟩ := hs p.1 p.2 rfl
    exact fun h0 => by rw [show P.application A e.key.1.val e.key.2.1.val = _ from h] at h0; cases h0
  | none =>
    exfalso
    have h1 := entry_found he
    have h2 := hA.2 e.key.1.val e.key.2.1.val e.key.2.2.val
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp h1
    rw [hk] at h2
    obtain ⟨-, D, a, i, r, hD, -, hr, -, hf, -⟩ := h2
    exact hov D hD r (List.mem_of_getElem? hr) _ hf

/-! ## The request -/

/-- A value that the request gives for a path stands for a value of the request. -/
theorem supplied_value (hctx : CtxRep ctx heap c) (hwf : WfHeap ctx.program.exprs.nodes.val heap) {v : Usize}
    (h : Supplied ctx.request v) : ∃ k rv, c.req k = some rv ∧ ReqValRep ctx.request.values.val heap v.val rv := by
  obtain ⟨key, hl⟩ := h
  have hr := hctx.2.2
  have : ∃ k, PathRep heap key.val k := by
    unfold eval.request.Request.lookup at hl
    obtain ⟨o, ho, hv⟩ := spec_imp_exists (given_first_entry ctx.request key)
    rw [ho, bind_ok] at hl
    cases o with
    | none => simp at hl
    | some ix =>
      rw [hr.2.2] at hv
      obtain ⟨hil, hpe, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hv.symm
      obtain ⟨k, x, hk, -⟩ := hr.1 _ (List.getElem_mem hil)
      exact ⟨k, by simpa using (beq_iff_eq.mp hpe) ▸ hk⟩
  obtain ⟨k, hk⟩ := this
  obtain ⟨r, hr1, h2⟩ := spec_imp_exists (given_request_lookup hwf hr hk)
  rw [hl] at hr1
  obtain rfl : some v = r := by simpa using hr1
  rcases h2 with ⟨h, -⟩ | ⟨v', x, h, h3, h4⟩
  · cases h
  · cases h
    exact ⟨k, x, h4, h3⟩

theorem path_in {n p : Nat} {k : Key} (h : PathRep heap p k) (hn : k.length ≤ n) : PathIn heap.cells.val n p := by
  induction h generalizing n with
  | nil h => exact .nil h
  | push h hp hs ih =>
    rw [List.length_append, List.length_singleton] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact .push h (ih (by omega))

/-- What `named` gives for a value of the request is below the sizes of the request, when its values leave
indices. -/
theorem named_within (hctx : CtxRep ctx heap c) (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hfin : {k | c.req k ≠ none}.Finite) (hroom : ¬ Full c.valueCost) {v : Usize} (h : Supplied ctx.request v) :
    Post (eval.query.world.named ctx v) fun fs => fs.val.length ≤ c.valueUnits ∧
      ∀ f ∈ fs.val, PathIn heap.cells.val c.valuePath f.1.val := by
  obtain ⟨k, rv, hk, hrv⟩ := supplied_value hctx hwf h
  have hstep : ReqStepRoom rv := by
    obtain ⟨r, -, hr⟩ := spec_imp_exists (Machine.tree_room_spec hrv)
    cases r with
    | Ok _ => exact hr
    | Err s =>
      exact absurd (Nat.lt_of_lt_of_le hr.2 (Ctx.le_values hfin ReqVal.cost hk)) hroom
  refine post_mono (post_spec (WorldEnsure.named_spec ctx hrv hstep)) fun fs hfs => ⟨?_, fun f hf => ?_⟩
  · rw [hfs.length_eq]
    refine le_trans (le_of_eq ?_) (Ctx.le_values hfin (fun rv => rv.pathsRead.length) hk)
    rw [← Machine.factorsRead_paths, List.length_map]
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
    obtain ⟨g, hg, hr⟩ := Lists.forall₂_getElem?_left hfs hi
    refine path_in hr.1 ?_
    refine le_trans (le_mostOf List.length ?_) (Ctx.le_values hfin (fun rv => mostOf List.length rv.pathsRead) hk)
    rw [← Machine.factorsRead_paths]
    exact List.mem_map_of_mem (List.mem_of_getElem? hg)

/-- What a query reads of the program and the request is below their sizes. -/
theorem progCap_of {C : Caps} (hctx : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hfin : {k | c.req k ≠ none}.Finite) (h1 : C.members = c.prog.mostMembers) (h2 : C.keys = c.prog.mostKeys)
    (h3 : C.apps = c.prog.applicationCount c.ann) (h4 : C.tree = c.valueCost) : ProgCap C ctx where
  members d hd := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    obtain ⟨D, hD, hr⟩ := Lists.forall₂_getElem?_left hctx.1.1 hi
    rw [h1, hr.1.length_eq]
    exact le_mostOf (fun D : Definition => D.members.length) (List.mem_of_getElem? hD)
  keys d hd := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    obtain ⟨D, hD, hr⟩ := Lists.forall₂_getElem?_left hctx.1.1 hi
    have : d.key.val.length = D.key.length := hr.2.1.length_eq
    rw [h2, this]
    exact le_mostOf (fun D : Definition => D.key.length) (List.mem_of_getElem? hD)
  apps := by rw [h3]; exact apps_le hctx.1 hwf.2.2.2.2 (Encode.partsBelow_of_wf hwf.1.1)
  tree v hv := by
    obtain ⟨k, rv, hk, hrv⟩ := supplied_value hctx hwf.2.2.1 hv
    refine post_mono (post_spec (Machine.tree_room_spec hrv)) fun r hr => ?_
    cases r with
    | Ok _ => trivial
    | Err s => rw [h4]; exact Nat.lt_of_lt_of_le hr.2 (Ctx.le_values hfin ReqVal.cost hk)

/-! ## The nodes -/

/-- The nodes of the program have at most as many parts as its expressions. -/
theorem junctions_within (nodes : List ir.program.Node) (P : Program) :
    NodesWithin nodes P junctionLen P.mostParts := by
  intro i n x hn hx hp
  have h := Program.parts_le hp
  have hids : ∀ {v : alloc.vec.Vec Usize} {es : List Expr}, List.Forall₂ (ExprRep nodes) (ids v) es →
      v.val.length = es.length := fun he => by rw [← he.length_eq]; simp [ids]
  cases n with
  | And v =>
    cases hx <;> rename_i h1 <;> rw [hn] at h1 <;> cases h1
    rename_i he
    exact (hids he).le.trans h
  | Or v =>
    cases hx <;> rename_i h1 <;> rw [hn] at h1 <;> cases h1
    rename_i he
    exact (hids he).le.trans h
  | _ => exact Nat.zero_le _

end Lemma.Size
