module
public import Proofs.Query.GraphTrie
public import Proofs.Query.SiteWalkSem
public import Proofs.Query.RustGraphKnownEdges
public import Proofs.Query.RustWorldGlobalLeads
public import Proofs.Steps.GivenContext
public import Proofs.ApplicationFirst
public import Proofs.Sites.U9SiteDefs
import all Aeneas.Std.Core.Core
public import Aeneas.Std.Primitives
public import Proofs.Plan.MeasuresBuiltin
public import Proofs.Machine.PlaceRoom
import all Aeneas.Data.List.List
public import Proofs.Common
public import Proofs.CommonRust

/-! `graph::site_walk` of `engine/src/core/eval/query/graph.rs` on a builder that stands for a
trie. The facts of the program it needs (`siteEdge_lt`, `memBefore_le_members`), the parts it calls
(`has_fallback`, `any_target`, `SiteWalk::node_of`, `SiteWalk::walk`, `SiteWalk::run`), and the
walk: it adds to what the trie spells exactly what `WalkSpells` spells (`site_walk_lang`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph
open plan.occurrences.Direct.Insts

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec
  Lemma.Link.QueryTable

/-! ## Facts of the program -/

section Facts

/-- The definition an application applies is a definition of the program (from `Scoped`). -/
theorem app_target_lt {P : Program} {A : Annotations} (hsh : Shaped P A) (hsc : Scoped P A)
    {d n f : Nat} {l : Option Nat} {args : List (Nat × Expr)}
    (h : P.application A d n = some (l, .apply f n args)) : f < P.definitions.length := by
  have hx : (l, Expr.apply f n args) ∈ P.applicationsAt A d n := List.mem_of_mem_head? h
  obtain ⟨D, hD, r, hr, -, o, ho, -, he, f', args', hf⟩ :=
    (Program.mem_applicationsAt hsh (x := (l, .apply f n args))).mp hx
  simp only [Expr.apply.injEq] at hf
  obtain ⟨rfl, -, rfl⟩ := hf
  have hmem : (d, f, args, o.2.1, o.2.2) ∈ P.applications A := by
    unfold Program.applications Definition.occs Definition.roots
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_zipIdx_iff_getElem?, List.mem_map]
    refine ⟨(D, d), hD, o, ⟨r.2, ⟨r, hr, rfl⟩, ho⟩, ?_⟩
    simp only at he
    simp only [he]
  exact hsc.2.1 _ hmem

/-- A site edge leads to a definition of the program. -/
theorem siteEdge_lt {P : Program} {A : Annotations} (hsh : Shaped P A) (hsc : Scoped P A)
    (hty : WellTyped P A) {d f : Nat} (h : Hnf.SiteEdge P A d f) : f < P.definitions.length := by
  rcases h with ⟨n, l, args, ha⟩ | ⟨D, l, m, hD, hm, -, ht⟩
  · exact app_target_lt hsh hsc ha
  · have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
    have hwf := ((hty.2.2 d D hD).2.1 m hmem).1
    rcases ht with ht | ht
    · rw [ht] at hwf
      exact hwf.2 _ (Finset.mem_singleton_self _)
    · rw [ht] at hwf
      exact hwf.2

end Facts

/-- The keys `(d, label, 0)` of the members of the definitions `Ds` from the position `i`. -/
def memberKeys : List Definition → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | D :: Ds, i => D.members.map (fun m => (i, m.label, 0)) ++ memberKeys Ds (i + 1)

theorem memberKeys_length : ∀ (Ds : List Definition) (i : Nat),
    (memberKeys Ds i).length = (Ds.map fun D => D.members.length).sum
  | [], _ => rfl
  | D :: Ds, i => by
    simp [memberKeys, memberKeys_length Ds (i + 1)]

theorem mem_memberKeys : ∀ (Ds : List Definition) (i : Nat) {k : Nat × Nat × Nat},
    k ∈ memberKeys Ds i → ∃ j D, Ds[j]? = some D ∧ ∃ m ∈ D.members, k = (i + j, m.label, 0)
  | [], _, _, h => by simp [memberKeys] at h
  | D :: Ds, i, k, h => by
    simp only [memberKeys, List.mem_append, List.mem_map] at h
    rcases h with ⟨m, hm, rfl⟩ | h
    · exact ⟨0, D, rfl, m, hm, by simp⟩
    · obtain ⟨j, D', hD', m, hm, rfl⟩ := mem_memberKeys Ds (i + 1) h
      exact ⟨j + 1, D', by simpa using hD', m, hm, by simp; omega⟩

theorem memberKeys_nodup : ∀ (Ds : List Definition) (i : Nat),
    (∀ D ∈ Ds, (D.members.map (·.label)).Nodup) → (memberKeys Ds i).Nodup
  | [], _, _ => List.nodup_nil
  | D :: Ds, i, h => by
    simp only [memberKeys]
    refine List.Nodup.append ?_ (memberKeys_nodup Ds (i + 1) (fun D' hD' => h D'
      (List.mem_cons_of_mem _ hD'))) ?_
    · have hD := h D List.mem_cons_self
      have : D.members.map (fun m => (i, m.label, 0)) =
          (D.members.map (·.label)).map (fun l => (i, l, 0)) := by simp
      rw [this]
      exact hD.map (fun a b hab => by simpa using hab)
    · intro x hx hy
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, D', hD', m', hm', hk⟩ := mem_memberKeys Ds (i + 1) hy
      simp only [Prod.mk.injEq] at hk
      omega

/-- **The members of a program are at most the entries of the table of members** when the labels
of the members of each definition are distinct. -/
theorem memBefore_le_members {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hnd : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
      (D.members.map (·.label)).Nodup) :
    RoomUnit.memBefore P P.definitions.length ≤ ctx.tables.members.entries.val.length := by
  have hlen : (memberKeys P.definitions 0).length = RoomUnit.memBefore P P.definitions.length := by
    rw [memberKeys_length]
    simp [RoomUnit.memBefore]
  rw [← hlen]
  have hnod : (memberKeys P.definitions 0).Nodup := memberKeys_nodup _ _ (fun (D : Definition) hD => by
    obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hD
    exact hnd d D hd)
  have hsub : memberKeys P.definitions 0 ⊆
      ctx.tables.members.entries.val.map (fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) := by
    intro k hk
    obtain ⟨j, D, hD, m, hm, rfl⟩ := mem_memberKeys _ _ hk
    simp only [Nat.zero_add]
    have hne : keyGet ctx.tables.members j m.label 0 ≠ none := by
      rw [hT.1.2]
      simp only [onTwo, ↓reduceIte, memberAt]
      obtain ⟨rD, hrD, hrep⟩ : ∃ rD, ctx.program.definitions.val[j]? = some rD ∧
          DefRep ctx.program.exprs.nodes.val rD D := by
        have h1 := given_forall₂_getElem? hp.1 j
        rw [hD] at h1
        cases h2 : ctx.program.definitions.val[j]? with
        | none => rw [h2] at h1; exact absurd h1 (by simp)
        | some rD => rw [h2] at h1; exact ⟨rD, rfl, h1⟩
      rw [hrD]
      obtain ⟨rm, hrm, hmr⟩ := Lemma.Ir.FFold.forall₂_right_mem hrep.1 hm
      simp only [Option.bind_some, ne_eq, Option.isNone_iff_eq_none.symm, Bool.not_eq_true,
        Option.isNone_eq_false_iff]
      rw [List.findIdx?_isSome, List.any_eq_true]
      have hl : rm.label.val = m.label := hmr.1.1
      exact ⟨rm, hrm, by simp [hl]⟩
    obtain ⟨e, he, h1, h2, h3⟩ := entry_of_keyGet hne
    exact List.mem_map.mpr ⟨e, he, by rw [h1, h2, h3]⟩
  have := (hnod.subperm hsub).length_le
  simpa using this

/-! ## `has_fallback` -/

/-- The expression of a node is a `given` of `l` with a fallback exactly when the node is one. -/
theorem expr_given_iff {nodes : List ir.program.Node} {i : Nat} {x : Expr}
    (he : ExprRep nodes i x) {n : ir.program.Node} (hn : nodes[i]? = some n) (l : Usize) :
    (∃ e, x = .given l.val (some e)) ↔ ∃ u j, n = .Given u (some j) ∧ u.val = l.val := by
  constructor
  · rintro ⟨e, rfl⟩
    cases he with
    | givenSome h hl _ =>
      rw [hn] at h
      exact ⟨_, _, Option.some.inj h, hl.1⟩
  · rintro ⟨u, j, rfl, hu⟩
    cases he <;> simp_all [NatRep]

/-- **`has_fallback`**: the member `l` of `d` is a `given` with a fallback. -/
theorem has_fallback_spec {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (d l : Usize) :
    eval.query.graph.has_fallback ctx d l ⦃ b => (b = true ↔ HasFallback P d.val l.val) ⦄ := by
  unfold eval.query.graph.has_fallback
  refine spec_bind (given_member hp hT d l) ?_
  intro o ho
  cases hD : P.definitions[d.val]? with
  | none =>
    rw [hD] at ho
    dsimp only at ho
    subst ho
    simp only [spec_ok]
    simp [HasFallback, hD]
  | some D =>
    rw [hD] at ho
    dsimp only at ho
    cases hm : D.member l.val with
    | none =>
      rw [hm] at ho
      dsimp only at ho
      subst ho
      simp only [spec_ok]
      simp [HasFallback, hD, hm]
    | some md =>
      rw [hm] at ho
      dsimp only at ho
      obtain ⟨m, rfl, hrep⟩ := ho
      obtain ⟨-, -, -, he, -⟩ := hrep
      have hiff : ∀ b, (b = true ↔ ∃ e, md.expr = .given l.val (some e)) →
          (b = true ↔ HasFallback P d.val l.val) := by
        intro b hb
        rw [hb]
        constructor
        · rintro ⟨e, he'⟩
          exact ⟨D, md, e, hD, hm, he'⟩
        · rintro ⟨D', m', e, hD', hm', he'⟩
          rw [hD] at hD'
          obtain rfl := Option.some.inj hD'
          rw [hm] at hm'
          obtain rfl := Option.some.inj hm'
          exact ⟨e, he'⟩
      refine spec_mono (P₀ := fun b => (b = true ↔ ∃ e, md.expr = .given l.val (some e))) ?_
        (fun b hb => hiff b hb)
      obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node he
      have hg := expr_given_iff he hn l
      dsimp only
      rw [vec_index_ok hn, bind_ok]
      rw [hg]
      cases n <;> try (simp; done)
      rename_i u o
      cases o with
      | none => simp
      | some j =>
        dsimp only
        by_cases hul : u = l
        · subst hul
          simp
        · simp only [hul, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨u', j', h1, h2⟩
          simp only [ir.program.Node.Given.injEq, Option.some.injEq] at h1
          exact hul (h1.1 ▸ UScalar.eq_of_val_eq h2)

/-! ## `any_target` -/

/-- **`any_target`**: some flag is set. -/
theorem any_target_spec (targets : Slice Bool) :
    eval.query.graph.any_target targets ⦃ b => (b = true ↔ true ∈ targets.val) ⦄ := by
  unfold eval.query.graph.any_target eval.query.graph.any_target_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => targets.val.length + 1 - q.2.val -
      (if q.1 then 1 else 0))
    (inv := fun q => q.2.val ≤ targets.val.length ∧
      (q.1 = true ↔ true ∈ targets.val.take q.2.val))
  · rintro ⟨found, i⟩ ⟨hi, hf⟩
    simp only at hi hf ⊢
    unfold eval.query.graph.any_target_loop.body
    cases found with
    | true =>
      simp only [↓reduceIte, spec_ok]
      simp only [true_iff] at hf ⊢
      exact List.mem_of_mem_take hf
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hc : i.val < targets.val.length
      · have hc' : i < Slice.len targets := by
          show i.val < (Slice.len targets).val
          simpa using hc
        simp only [hc', ↓reduceIte]
        obtain ⟨x, hx⟩ : ∃ x, targets.val[i.val]? = some x :=
          ⟨_, List.getElem?_eq_getElem hc⟩
        rw [QueryWorld.slice_index_usize_ok targets i hx, bind_ok]
        obtain ⟨i2, hi2, hi2v'⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        have hi2v : i2.val = i.val + 1 := by rw [hi2v']; simp
        rw [hi2, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · rw [hi2v, List.take_add_one, hx]
          simp only [Option.toList_some, List.mem_append, List.mem_singleton]
          simp only [Bool.false_eq_true, false_iff] at hf
          cases x <;> simp [hf]
        · cases x <;> simp <;> omega
      · have hc' : ¬ i < Slice.len targets := by
          show ¬ i.val < (Slice.len targets).val
          simpa using hc
        simp only [hc', ↓reduceIte, spec_ok]
        have : i.val = targets.val.length := by omega
        rw [this, List.take_length] at hf
        exact hf
  · exact ⟨by simp, by simp⟩

/-! ## The walk -/

/-- The site edges of the Rust: the edge `(seg, f)` of `d` as a part of a key. -/
def EdR (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (d : Nat) (s : Segment)
    (f : Nat) : Prop :=
  ∃ v, E.val[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f ∧
    ((∃ nm : Usize, x.1 = .Application nm ∧ s = .application nm.val) ∨
      (∃ l : Usize, x.1 = .Label l ∧ s = .label l.val))

/-- The definition `f` leads to a target. -/
def LdR (L : alloc.vec.Vec Bool) (f : Nat) : Prop := L.val[f]? = some true

/-- The node of the definition `d` in the table `at`. -/
def AtR (t : eval.table.KeyTable) (d y : Nat) : Prop := keyGet t d 0 0 = some y

/-- The node after the label `l` from the node `x` in the table `after`. -/
def AfR (t : eval.table.KeyTable) (x l a : Nat) : Prop := keyGet t x l 0 = some a

/-- The end node of the builder. -/
def EnR (b : eval.query.graph.GraphBuilder) (y : Nat) : Prop := ∃ n, b.last = some n ∧ n.val = y

/-- The ends of a builder: none without an end node, else the end node. -/
def EndsRep (b : eval.query.graph.GraphBuilder) : Prop :=
  match b.last with
  | none => IdSetRep b.ends []
  | some n => n.val < b.nodes.val ∧ IdSetRep b.ends [n.val]

/-- What the walk keeps, from the builder `b0` it started on: its tables, its nodes new and apart,
the end node kept or new, the edges of `b0` kept and every other edge one of the walk, and the
nodes on the stack those of definitions. -/
structure WInv (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (L : alloc.vec.Vec Bool)
    (ends : eval.query.graph.Ends) (r : Nat) (sel : Nat → Nat → Prop)
    (b0 : eval.query.graph.GraphBuilder) (w : eval.query.graph.SiteWalk)
    (b : eval.query.graph.GraphBuilder) : Prop where
  edges : w.edges = E
  leads : w.leads = L
  ends : w.ends = ends
  tables : GraphTables b
  wf_at : WfKeyTable w.at
  wf_af : WfKeyTable w.after
  count : b0.nodes.val + w.at.entries.val.length + w.after.entries.val.length ≤ b.nodes.val
  at_key : ∀ a c e, keyGet w.at a c e ≠ none → c = 0 ∧ e = 0 ∧ a < E.val.length
  at_lt : ∀ d y, AtR w.at d y → b0.nodes.val ≤ y ∧ y < b.nodes.val
  af_lt : ∀ x l a, AfR w.after x l a → b0.nodes.val ≤ a ∧ a < b.nodes.val
  at_fun : ∀ d d' y, AtR w.at d y → AtR w.at d' y → d = d'
  af_fun : ∀ x x' l l' a, AfR w.after x l a → AfR w.after x' l' a → x = x' ∧ l = l'
  at_af : ∀ d x l y, AtR w.at d y → ¬ AfR w.after x l y
  last : b.last = b0.last ∨ (b0.last = none ∧ ∃ n, b.last = some n ∧ b0.nodes.val ≤ n.val)
  ends_rep : EndsRep b
  en_at : ∀ d y, EnR b y → ¬ AtR w.at d y
  en_af : ∀ x l y, EnR b y → ¬ AfR w.after x l y
  mono : ∀ e ∈ (builderGraph b0).edges, e ∈ (builderGraph b).edges
  sound : ∀ e ∈ (builderGraph b).edges, e ∈ (builderGraph b0).edges ∨
    WEdge sel (EdR E) (LdR L) r (AtR w.at) (AfR w.after) (EnR b) e
  stack_node : ∀ p ∈ w.stack.val, NodeOf r (AtR w.at) p.1.val p.2.val
  stack_len : w.stack.val.length ≤ 1 + w.at.entries.val.length

section Steps

variable {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {L : alloc.vec.Vec Bool}
  {ends : eval.query.graph.Ends} {r : Nat} {sel : Nat → Nat → Prop}
  {b0 : eval.query.graph.GraphBuilder}

/-- The value of a key after an insert of a key without value. -/
theorem get_ins {t : eval.table.KeyTable} {key : Usize × Usize × Usize} {y : Usize}
    {p : Bool × eval.table.KeyTable} (hi : Inserted t key y p)
    (hnone : keyGet t key.1.val key.2.1.val key.2.2.val = none) (a c d x : Nat) :
    keyGet p.2 a c d = some x ↔ keyGet t a c d = some x ∨
      (a = key.1.val ∧ c = key.2.1.val ∧ d = key.2.2.val ∧ x = y.val) := by
  rw [keyGet_inserted hi a c d]
  cases hk : keyGet t a c d with
  | some v =>
    simp only [Option.some_or, Option.some.injEq]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨rfl, rfl, rfl, -⟩)
      · exact h
      · rw [hk] at hnone; cases hnone
  | none =>
    simp only [Option.none_or, reduceCtorEq, false_or]
    split_ifs with hc
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm, rfl⟩
      · rintro ⟨-, -, -, rfl⟩; rfl
    · simp only [false_iff]
      rintro ⟨rfl, rfl, rfl, -⟩
      exact hc ⟨rfl, rfl, rfl⟩

/-- An insert of a key without value adds one entry. -/
theorem ins_len {t : eval.table.KeyTable} {key : Usize × Usize × Usize} {y : Usize}
    {p : Bool × eval.table.KeyTable} (hi : Inserted t key y p)
    (hnone : keyGet t key.1.val key.2.1.val key.2.2.val = none) :
    p.2.entries.val.length = t.entries.val.length + 1 := by
  rcases p with ⟨added, t'⟩
  rcases hi with ⟨-, -, he⟩ | ⟨-, hex, -⟩
  · rw [he]; simp
  · exact absurd hnone (keyGet_some_of_entry hex)

theorem WInv.nodes_ge {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) : b0.nodes.val ≤ b.nodes.val := by
  have := h.count; omega

/-- **`SiteWalk::node_of`**: the node of the definition `f`, a new one pushed on the stack when it
had none. -/

theorem node_of_spec {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) (f : Usize) (hf : f.val < E.val.length)
    (hroom : b.nodes.val + 2 ≤ Usize.max ∧ w.at.entries.val.length + 2 ≤ Usize.max ∧
      w.stack.val.length + 1 < Usize.max) :
    eval.query.graph.SiteWalk.try_node_of Lemma_irEvalTableIndexBuffer
      (Lemma_irPlanTypingSlot _) w b f () ⦃ t => ∃ y, t.1 = .Ok y ∧
      let q := (y,t.2.1,t.2.2.1)
      WInv E L ends r sel b0 q.2.1 q.2.2 ∧ AtR q.2.1.at f.val q.1.val ∧
      q.1.val < q.2.2.nodes.val ∧ q.2.1.after = w.after ∧
      (∀ d y, AtR w.at d y → AtR q.2.1.at d y) ∧
      (∀ p ∈ w.stack.val, p ∈ q.2.1.stack.val) ∧
      (∀ d x, NodeOf r (AtR q.2.1.at) d x →
        NodeOf r (AtR w.at) d x ∨ ∃ p ∈ q.2.1.stack.val, p.1.val = d ∧ p.2.val = x) ∧
      q.2.2.nodes.val ≤ b.nodes.val + 1 ∧ q.2.2.edges = b.edges ∧ q.2.2.pats = b.pats ∧
      q.2.2.last = b.last ∧ (builderGraph q.2.2).edges = (builderGraph b).edges ∧
      q.2.1.at.entries.val.length ≤ w.at.entries.val.length + 1 ∧
      q.2.1.stack.val.length ≤ w.stack.val.length + 1 ∧
      q.2.1.stack.val.length + w.at.entries.val.length =
        w.stack.val.length + q.2.1.at.entries.val.length ⦄ := by
  unfold eval.query.graph.SiteWalk.try_node_of
  refine spec_bind (get_spec w.at (f, 0#usize, 0#usize) h.wf_at) ?_
  intro o ho
  simp only at ho
  cases o with
  | some y =>
    simp only [Option.map_some] at ho
    rw [spec_ok]
    refine ⟨y,rfl,?_⟩
    dsimp only
    have hy : AtR w.at f.val y.val := ho.symm
    exact ⟨h, hy, (h.at_lt _ _ hy).2, rfl, fun _ _ h => h, fun _ h => h,
      fun _ _ h => Or.inl h, by omega, rfl, rfl, rfl, rfl, by omega, by omega, rfl⟩
  | none =>
    simp only [Option.map_none] at ho
    obtain ⟨⟨y, b1⟩, hfr, hy, hn1, hl1, hpa1, hpp1, hpk1, hee1, hek1, hen1⟩ :=
      spec_imp_exists (fresh_spec b (by omega))
    simp only at hy hn1 hl1 hpa1 hpp1 hpk1 hee1 hek1 hen1
    obtain ⟨⟨added, kt⟩, hins, hI, hwkt⟩ := spec_imp_exists (insert_spec w.at (f, 0#usize, 0#usize) y
      h.wf_at (fun _ => by omega))
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec w.stack (f, y) (by omega))
    simp only [hfr,Lemma_irEvalTableIndexBuffer.remember,hins,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,Lemma_irPlanTypingSlot.store,hv,spec_ok]
    refine ⟨y,rfl,?_⟩
    have hnone : keyGet w.at f.val 0 0 = none := ho.symm
    have hget := get_ins hI hnone
    have hlen := ins_len hI hnone
    simp only at hget hlen
    have hyv : y.val = b.nodes.val := by rw [hy]
    have hAt : ∀ d z, AtR kt d z ↔ AtR w.at d z ∨ (d = f.val ∧ z = y.val) := by
      intro d z
      unfold AtR
      rw [hget d 0 0 z]
      simp
    have hgr : (builderGraph b1).edges = (builderGraph b).edges :=
      builderGraph_edges_congr hee1 (fun e _ => by rw [hpp1])
    have hEn : ∀ z, EnR b1 z ↔ EnR b z := fun z => by unfold EnR; rw [hl1]
    have hmonoA : ∀ d z, AtR w.at d z → AtR kt d z := fun d z hz => (hAt d z).mpr (Or.inl hz)
    have hcnt := h.count
    have hvl : v.val.length = w.stack.val.length + 1 := by rw [hvv]; simp
    refine ⟨?_, (hAt _ _).mpr (Or.inr ⟨rfl, rfl⟩), by rw [hyv, hn1]; omega, trivial, hmonoA,
      fun p hp => by rw [hvv]; exact List.mem_append_left _ hp, fun d x hx => ?_, by omega,
      hee1, hpp1, hl1, hgr, by rw [hlen], by omega, by omega⟩
    · refine
        { edges := h.edges
          leads := h.leads
          ends := h.ends
          tables := tables_of h.tables (by omega) hpp1 hpk1 hee1 hek1
          wf_at := hwkt
          wf_af := h.wf_af
          count := by show _ ≤ b1.nodes.val; rw [hlen, hn1]; simp only; omega
          at_key := fun a c e hne => ?_
          at_lt := fun d z hz => ?_
          af_lt := fun x l a ha => by have := h.af_lt x l a ha; rw [hn1]; omega
          at_fun := fun d d' z h1 h2 => ?_
          af_fun := h.af_fun
          at_af := fun d x l z hz ha => ?_
          last := by rw [hl1]; exact h.last
          ends_rep := ?_
          en_at := fun d z hz ha => ?_
          en_af := fun x l z hz => h.en_af x l z ((hEn z).mp hz)
          mono := fun e he => by rw [hgr]; exact h.mono e he
          sound := fun e he => ?_
          stack_node := fun p hp => ?_
          stack_len := by show v.val.length ≤ 1 + kt.entries.val.length
                          rw [hvl, hlen]; have := h.stack_len; omega }
      · rw [keyGet_inserted hI] at hne
        cases hk : keyGet w.at a c e with
        | some z => exact h.at_key a c e (by rw [hk]; simp)
        | none =>
          rw [hk] at hne
          simp only [Option.none_or, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false,
            not_not] at hne
          obtain ⟨rfl, rfl, rfl⟩ := hne
          exact ⟨by simp, by simp, hf⟩
      · rcases (hAt d z).mp hz with hz | ⟨-, rfl⟩
        · have := h.at_lt d z hz; rw [hn1]; omega
        · rw [hyv, hn1]; exact ⟨h.nodes_ge, by omega⟩
      · rcases (hAt d z).mp h1 with h1 | ⟨hd1, hz1⟩ <;>
          rcases (hAt d' z).mp h2 with h2 | ⟨hd2, hz2⟩
        · exact h.at_fun _ _ _ h1 h2
        · have := (h.at_lt _ _ h1).2; omega
        · have := (h.at_lt _ _ h2).2; omega
        · rw [hd1, hd2]
      · rcases (hAt d z).mp hz with hz | ⟨-, rfl⟩
        · exact h.at_af _ _ _ _ hz ha
        · have := (h.af_lt _ _ _ ha).2; omega
      · show EndsRep b1
        unfold EndsRep
        rw [hl1, hen1]
        have := h.ends_rep
        unfold EndsRep at this
        cases hb : b.last with
        | none => rw [hb] at this; exact this
        | some n => rw [hb] at this; exact ⟨by rw [hn1]; omega, this.2⟩
      · rcases (hAt d z).mp ha with ha | ⟨-, rfl⟩
        · exact h.en_at d z ((hEn z).mp hz) ha
        · obtain ⟨n, hn, hnz⟩ := (hEn _).mp hz
          have := h.ends_rep
          unfold EndsRep at this
          rw [hn] at this
          omega
      · rw [hgr] at he
        rcases h.sound e he with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (wEdge_mono hmonoA (fun _ _ _ h => h) (fun z hz => (hEn z).mpr hz) h1)
      · rw [hvv] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact nodeOf_mono hmonoA (h.stack_node p hp)
        · simp only [List.mem_singleton] at hp
          subst hp
          exact Or.inr ((hAt _ _).mpr (Or.inr ⟨rfl, rfl⟩))
    · rcases hx with ⟨h1, h2⟩ | hx
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · rcases (hAt d x).mp hx with hx | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨(f, y), by rw [hvv]; simp, rfl, rfl⟩

end Steps
end Lemma.Link.QueryGraph
