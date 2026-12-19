module
public import Proofs.Query.SiteWalkSem
public import Proofs.Query.RustGraphKnownEdges
public import Proofs.Query.RustWorldGlobalLeads
public import Proofs.Steps.GivenContext
public import Proofs.ApplicationFirst
public import Proofs.Sites.U9SiteDefs
public import Proofs.Plan.TypesBuiltin
public import Proofs.Machine.PlaceRoom
import all Aeneas.Data.List.List

/-! `graph::site_walk` of `engine/src/core/eval/query/graph.rs` on a builder that stands for a
trie. The facts of the program it needs (`siteEdge_lt`, `memBefore_le_members`), the parts it calls
(`has_fallback`, `any_target`, `SiteWalk::node_of`, `SiteWalk::walk`, `SiteWalk::run`), and the
walk: it adds to what the trie spells exactly what `WalkSpells` spells (`site_walk_lang`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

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

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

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
      obtain ⟨rm, hrm, hmr⟩ := forall₂_mem_right hrep.1 hm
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

theorem exprRep_node {nodes : List ir.program.Node} {i : Nat} {x : Expr}
    (he : ExprRep nodes i x) : ∃ n, nodes[i]? = some n := by
  cases he <;> exact ⟨_, by assumption⟩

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
      obtain ⟨-, -, -, he⟩ := hrep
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
      obtain ⟨n, hn⟩ := exprRep_node he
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
    eval.query.graph.SiteWalk.node_of w b f ⦃ q =>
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
  unfold eval.query.graph.SiteWalk.node_of
  refine spec_bind (get_spec w.at (f, 0#usize, 0#usize) h.wf_at) ?_
  intro o ho
  simp only at ho
  cases o with
  | some y =>
    simp only [Option.map_some] at ho
    show (ok (y, w, b) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    dsimp only
    have hy : AtR w.at f.val y.val := ho.symm
    exact ⟨h, hy, (h.at_lt _ _ hy).2, rfl, fun _ _ h => h, fun _ h => h,
      fun _ _ h => Or.inl h, by omega, rfl, rfl, rfl, rfl, by omega, by omega, rfl⟩
  | none =>
    simp only [Option.map_none] at ho
    obtain ⟨⟨y, b1⟩, hfr, hy, hn1, hl1, hpa1, hpp1, hpk1, hee1, hek1, hen1⟩ :=
      spec_imp_exists (fresh_spec b (by omega))
    simp only at hy hn1 hl1 hpa1 hpp1 hpk1 hee1 hek1 hen1
    show (do
      let (y, b1) ← eval.query.graph.GraphBuilder.fresh b
      let (_, kt) ← eval.table.KeyTable.insert w.at (f, 0#usize, 0#usize) y
      let v ← alloc.vec.Vec.push w.stack (f, y)
      ok (y, { w with «at» := kt, stack := v }, b1)) ⦃ _ ⦄
    rw [hfr, bind_ok]
    simp only [uncurry]
    obtain ⟨⟨added, kt⟩, hins, hI, hwkt⟩ := spec_imp_exists (insert_spec w.at (f, 0#usize, 0#usize) y
      h.wf_at (fun _ => by omega))
    rw [hins, bind_ok]
    simp only [uncurry]
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec w.stack (f, y) (by omega))
    rw [hv, bind_ok, spec_ok]
    dsimp only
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
    refine ⟨?_, (hAt _ _).mpr (Or.inr ⟨rfl, rfl⟩), by rw [hyv, hn1]; omega, rfl, hmonoA,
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

/-- **An edge of the walk**: the builder gets it and keeps what the walk keeps. -/
theorem edge_walk_spec {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) {x y : Usize} (hx : x.val < b.nodes.val)
    (hy : y.val < b.nodes.val) (p : eval.query.graph.SegPat)
    (hW : WEdge sel (EdR E) (LdR L) r (AtR w.at) (AfR w.after) (EnR b) (x.val, decodeSegPat p, y.val))
    (hroom : b.pats.val.length + 2 ≤ Usize.max ∧ b.edges.val.length + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.edge b x p y ⦃ q =>
      WInv E L ends r sel b0 w q.2 ∧ (x.val, decodeSegPat p, y.val) ∈ (builderGraph q.2).edges ∧
      (∀ e ∈ (builderGraph b).edges, e ∈ (builderGraph q.2).edges) ∧
      q.2.nodes = b.nodes ∧ q.2.last = b.last ∧
      q.2.edges.val.length ≤ b.edges.val.length + 1 ∧ q.2.pats.val.length ≤ b.pats.val.length + 1 ⦄ := by
  refine spec_mono (edge_raw_spec h.tables hx hy p hroom.1 hroom.2) ?_
  rintro ⟨added, b2⟩ ⟨hn2, hl2, -, hen2, -, hpl2, -, hel2, ht2, hE2, -⟩
  simp only at hn2 hl2 hen2 hpl2 hel2 ht2 hE2
  have hEn : ∀ z, EnR b2 z ↔ EnR b z := fun z => by unfold EnR; rw [hl2]
  refine ⟨?_, (hE2 _).mpr (Or.inr rfl), fun e he => (hE2 e).mpr (Or.inl he), hn2, hl2, hel2, hpl2⟩
  exact
    { h with
      tables := ht2
      count := by rw [hn2]; exact h.count
      at_lt := fun d z hz => by rw [hn2]; exact h.at_lt d z hz
      af_lt := fun a l z hz => by rw [hn2]; exact h.af_lt a l z hz
      last := by rw [hl2]; exact h.last
      ends_rep := by
        have := h.ends_rep
        unfold EndsRep at this ⊢
        rw [hl2, hen2, hn2]
        exact this
      en_at := fun d z hz => h.en_at d z ((hEn z).mp hz)
      en_af := fun a l z hz => h.en_af a l z ((hEn z).mp hz)
      mono := fun e he => (hE2 e).mpr (Or.inl (h.mono e he))
      sound := fun e he => by
        rcases (hE2 e).mp he with he | rfl
        · rcases h.sound e he with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (wEdge_mono (fun _ _ h => h) (fun _ _ _ h => h)
              (fun z hz => (hEn z).mpr hz) h1)
        · exact Or.inr (wEdge_mono (fun _ _ h => h) (fun _ _ _ h => h)
            (fun z hz => (hEn z).mpr hz) hW) }

/-- **The end node in the walk**: the end node of the builder, a new one when it had none. -/
theorem end_walk_spec {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) (hroom : b.nodes.val + 2 ≤ Usize.max) :
    eval.query.graph.GraphBuilder.end_node b ⦃ q =>
      WInv E L ends r sel b0 w q.2 ∧ EnR q.2 q.1.val ∧ q.1.val < q.2.nodes.val ∧
      (∀ z, EnR b z → EnR q.2 z) ∧
      (builderGraph q.2).edges = (builderGraph b).edges ∧ q.2.nodes.val ≤ b.nodes.val + 1 ∧
      q.2.edges = b.edges ∧ q.2.pats = b.pats ⦄ := by
  unfold eval.query.graph.GraphBuilder.end_node
  have hER := h.ends_rep
  unfold EndsRep at hER
  cases hl : b.last with
  | some n =>
    show (ok (n, b) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    dsimp only
    rw [hl] at hER
    exact ⟨h, ⟨n, hl, rfl⟩, hER.1, fun _ h => h, rfl, by omega, rfl, rfl⟩
  | none =>
    simp only
    rw [hl] at hER
    obtain ⟨⟨n, b1⟩, hfr, hn, hn1, hl1, hpa1, hpp1, hpk1, hee1, hek1, hen1⟩ :=
      spec_imp_exists (fresh_spec b (by omega))
    rw [hfr, bind_ok]
    simp only at hn hn1 hl1 hpa1 hpp1 hpk1 hee1 hek1 hen1
    have hends1 : IdSetRep ({ b1 with last := some n } : eval.query.graph.GraphBuilder).ends [] := by
      show IdSetRep b1.ends []; rw [hen1]; exact hER
    obtain ⟨⟨added, b2⟩, hend, -, hends2, hb2⟩ :=
      spec_imp_exists (end_raw_spec hends1 (n := n) (by show n.val < b1.nodes.val; rw [hn]; omega)
        (by simp; scalar_tac))
    show (do
      let (_, self2) ← eval.query.graph.GraphBuilder.end { b1 with last := some n } n
      ok (n, self2)) ⦃ _ ⦄
    rw [hend, bind_ok]
    show (ok (n, b2) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    dsimp only
    simp only at hends2 hb2
    simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hends2
    have hg : (builderGraph b2).edges = (builderGraph b).edges := by
      rw [hb2]
      exact builderGraph_edges_congr hee1 (fun e _ => by rw [hpp1])
    have hnv : n.val = b.nodes.val := by rw [hn]
    have hb2n : b2.nodes.val = b.nodes.val + 1 := by rw [hb2]; show b1.nodes.val = _; rw [hn1]
    have hb2l : b2.last = some n := by rw [hb2]
    have hEn : ∀ z, EnR b2 z ↔ z = n.val := fun z => by
      unfold EnR; rw [hb2l]; simp [eq_comm]
    have hEnb : ∀ z, ¬ EnR b z := fun z hz => by
      obtain ⟨n', hn', -⟩ := hz; rw [hl] at hn'; cases hn'
    have hlast0 : b0.last = none := by
      rcases h.last with h1 | ⟨h1, -⟩
      · rw [← h1, hl]
      · exact h1
    refine ⟨?_, (hEn _).mpr rfl, by omega, fun z hz => absurd hz (hEnb z), hg, by omega,
      by rw [hb2]; exact hee1, by rw [hb2]; exact hpp1⟩
    exact
      { h with
        tables := tables_of h.tables (by omega) (by rw [hb2]; exact hpp1) (by rw [hb2]; exact hpk1)
          (by rw [hb2]; exact hee1) (by rw [hb2]; exact hek1)
        count := by have := h.count; omega
        at_lt := fun d z hz => by have := h.at_lt d z hz; omega
        af_lt := fun a l z hz => by have := h.af_lt a l z hz; omega
        last := Or.inr ⟨hlast0, n, hb2l, by have := h.nodes_ge; omega⟩
        ends_rep := by
          unfold EndsRep
          rw [hb2l]
          exact ⟨by omega, by rw [hb2]; exact hends2⟩
        en_at := fun d z hz ha => by
          rw [(hEn z).mp hz] at ha
          have := (h.at_lt _ _ ha).2
          omega
        en_af := fun a l z hz ha => by
          rw [(hEn z).mp hz] at ha
          have := (h.af_lt _ _ _ ha).2
          omega
        mono := fun e he => by rw [hg]; exact h.mono e he
        sound := fun e he => by
          rw [hg] at he
          rcases h.sound e he with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (wEdge_mono (fun _ _ h => h) (fun _ _ _ h => h)
              (fun z hz => absurd hz (hEnb z)) h1) }

/-- The nodes of the walk are nodes of the builder. -/
theorem WInv.node_lt {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) (h0 : 0 < b0.nodes.val) {d x : Nat}
    (hd : NodeOf r (AtR w.at) d x) : x < b.nodes.val := by
  rcases hd with ⟨-, rfl⟩ | hd
  · have := h.nodes_ge; omega
  · exact (h.at_lt _ _ hd).2

/-- The end node is a node of the builder. -/
theorem WInv.en_lt {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) {y : Nat} (hy : EnR b y) : y < b.nodes.val := by
  obtain ⟨n, hn, rfl⟩ := hy
  have := h.ends_rep
  unfold EndsRep at this
  rw [hn] at this
  exact this.1

/-- **A new node after a label**: a fresh node of the builder, entered in the table `after`. -/
theorem after_insert_inv {w : eval.query.graph.SiteWalk} {b b1 : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) {x l : Usize} {a : Usize} {kt : eval.table.KeyTable}
    {added : Bool} (ha : a = b.nodes) (hn1 : b1.nodes.val = b.nodes.val + 1) (hl1 : b1.last = b.last)
    (hpp1 : b1.pats = b.pats) (hpk1 : b1.pat_index = b.pat_index)
    (hee1 : b1.edges = b.edges) (hek1 : b1.edge_index = b.edge_index) (hen1 : b1.ends = b.ends)
    (hI : Inserted w.after (x, l, 0#usize) a (added, kt)) (hwkt : WfKeyTable kt)
    (hnone : keyGet w.after x.val l.val 0 = none) :
    WInv E L ends r sel b0 { w with after := kt } b1 ∧ AfR kt x.val l.val a.val ∧
      (∀ x' l' a', AfR w.after x' l' a' → AfR kt x' l' a') ∧
      (builderGraph b1).edges = (builderGraph b).edges ∧ (∀ z, EnR b1 z ↔ EnR b z) := by
  have hget := get_ins hI hnone
  have hlen := ins_len hI hnone
  simp only at hget hlen
  have hav : a.val = b.nodes.val := by rw [ha]
  have hAf : ∀ x' l' z, AfR kt x' l' z ↔ AfR w.after x' l' z ∨
      (x' = x.val ∧ l' = l.val ∧ z = a.val) := by
    intro x' l' z
    unfold AfR
    rw [hget x' l' 0 z]
    simp
  have hgr : (builderGraph b1).edges = (builderGraph b).edges :=
    builderGraph_edges_congr hee1 (fun e _ => by rw [hpp1])
  have hEn : ∀ z, EnR b1 z ↔ EnR b z := fun z => by unfold EnR; rw [hl1]
  have hmono : ∀ x' l' z, AfR w.after x' l' z → AfR kt x' l' z :=
    fun x' l' z hz => (hAf x' l' z).mpr (Or.inl hz)
  have hcnt := h.count
  refine ⟨?_, (hAf _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩), hmono, hgr, hEn⟩
  refine
    { edges := h.edges
      leads := h.leads
      ends := h.ends
      tables := tables_of h.tables (by omega) hpp1 hpk1 hee1 hek1
      wf_at := h.wf_at
      wf_af := hwkt
      count := by
        show b0.nodes.val + w.at.entries.val.length + kt.entries.val.length ≤ b1.nodes.val
        rw [hlen, hn1]; omega
      at_key := h.at_key
      at_lt := fun d z hz => by have := h.at_lt d z hz; rw [hn1]; omega
      af_lt := fun x' l' z hz => ?_
      at_fun := h.at_fun
      af_fun := fun x1 x2 l1 l2 z h1 h2 => ?_
      at_af := fun d x' l' z hz ha' => ?_
      last := by rw [hl1]; exact h.last
      ends_rep := ?_
      en_at := fun d z hz => h.en_at d z ((hEn z).mp hz)
      en_af := fun x' l' z hz ha' => ?_
      mono := fun e he => by rw [hgr]; exact h.mono e he
      sound := fun e he => ?_
      stack_node := h.stack_node
      stack_len := h.stack_len }
  · rcases (hAf x' l' z).mp hz with hz | ⟨-, -, rfl⟩
    · have := h.af_lt _ _ _ hz; rw [hn1]; omega
    · rw [hav, hn1]; exact ⟨h.nodes_ge, by omega⟩
  · rcases (hAf _ _ z).mp h1 with h1 | ⟨hx1, hl1', hz1⟩ <;>
      rcases (hAf _ _ z).mp h2 with h2 | ⟨hx2, hl2', hz2⟩
    · exact h.af_fun _ _ _ _ _ h1 h2
    · have := (h.af_lt _ _ _ h1).2; omega
    · have := (h.af_lt _ _ _ h2).2; omega
    · exact ⟨by rw [hx1, hx2], by rw [hl1', hl2']⟩
  · rcases (hAf _ _ z).mp ha' with ha' | ⟨-, -, rfl⟩
    · exact h.at_af _ _ _ _ hz ha'
    · have := (h.at_lt _ _ hz).2; omega
  · show EndsRep b1
    unfold EndsRep
    rw [hl1, hen1]
    have := h.ends_rep
    unfold EndsRep at this
    cases hb : b.last with
    | none => rw [hb] at this; exact this
    | some n => rw [hb] at this; exact ⟨by rw [hn1]; omega, this.2⟩
  · rcases (hAf _ _ z).mp ha' with ha' | ⟨-, -, rfl⟩
    · exact h.en_af _ _ _ ((hEn z).mp hz) ha'
    · have := h.en_lt ((hEn _).mp hz); omega
  · rw [hgr] at he
    rcases h.sound e he with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (wEdge_mono (fun _ _ h => h) hmono (fun z hz => (hEn z).mpr hz) h1)

end Steps

/-! ## The loop over the site edges of a node -/

/-- What a part of the walk keeps from the walk `ws` and builder `bs` it started on: the tables and
the edges grow, the stack keeps its entries, and a new node of a definition is on the stack. -/
structure Grows (r : Nat) (ws w : eval.query.graph.SiteWalk) (bs b : eval.query.graph.GraphBuilder) :
    Prop where
  ats : ∀ d y, AtR ws.at d y → AtR w.at d y
  af : ∀ x l a, AfR ws.after x l a → AfR w.after x l a
  en : ∀ y, EnR bs y → EnR b y
  graph : ∀ e ∈ (builderGraph bs).edges, e ∈ (builderGraph b).edges
  stack : ∀ p ∈ ws.stack.val, p ∈ w.stack.val
  fresh : ∀ d x, NodeOf r (AtR w.at) d x →
    NodeOf r (AtR ws.at) d x ∨ ∃ p ∈ w.stack.val, p.1.val = d ∧ p.2.val = x

theorem Grows.refl (r : Nat) (w : eval.query.graph.SiteWalk) (b : eval.query.graph.GraphBuilder) :
    Grows r w w b b :=
  ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ _ h => Or.inl h⟩

theorem Grows.trans {r : Nat} {w1 w2 w3 : eval.query.graph.SiteWalk}
    {b1 b2 b3 : eval.query.graph.GraphBuilder} (h1 : Grows r w1 w2 b1 b2)
    (h2 : Grows r w2 w3 b2 b3) : Grows r w1 w3 b1 b3 where
  ats := fun d y h => h2.ats d y (h1.ats d y h)
  af := fun x l a h => h2.af x l a (h1.af x l a h)
  en := fun y h => h2.en y (h1.en y h)
  graph := fun e h => h2.graph e (h1.graph e h)
  stack := fun p h => h2.stack p (h1.stack p h)
  fresh := fun d x h => by
    rcases h2.fresh d x h with h | ⟨p, hp, hp1, hp2⟩
    · rcases h1.fresh d x h with h | ⟨p, hp, hp1, hp2⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, h2.stack p hp, hp1, hp2⟩
    · exact Or.inr ⟨p, hp, hp1, hp2⟩

/-- The entry `e` of the site edges of `d` has its edges from the node `x`. -/
def EntryDone (L : alloc.vec.Vec Bool) (sel : Nat → Nat → Prop) (d x : Nat)
    (w : eval.query.graph.SiteWalk) (b : eval.query.graph.GraphBuilder)
    (e : eval.heap.Seg × Usize) : Prop :=
  LdR L e.2.val →
    (∀ nm : Usize, e.1 = .Application nm → ∃ y, AtR w.at e.2.val y ∧
      (x, SegPat.application nm.val, y) ∈ (builderGraph b).edges) ∧
    (∀ l : Usize, e.1 = .Label l → (sel d l.val → ∃ y, EnR b y ∧
        (x, SegPat.label l.val, y) ∈ (builderGraph b).edges) ∧
      ∃ a y, AfR w.after x l.val a ∧ AtR w.at e.2.val y ∧
        (x, SegPat.label l.val, a) ∈ (builderGraph b).edges ∧
        (a, SegPat.anyPosition, y) ∈ (builderGraph b).edges)

theorem entryDone_mono {L : alloc.vec.Vec Bool} {sel : Nat → Nat → Prop} {r d x : Nat}
    {w w' : eval.query.graph.SiteWalk} {b b' : eval.query.graph.GraphBuilder}
    (hg : Grows r w w' b b') {e : eval.heap.Seg × Usize} (h : EntryDone L sel d x w b e) :
    EntryDone L sel d x w' b' e := by
  intro hl
  obtain ⟨h1, h2⟩ := h hl
  refine ⟨fun nm hnm => ?_, fun l hl' => ?_⟩
  · obtain ⟨y, hy, hin⟩ := h1 nm hnm
    exact ⟨y, hg.ats _ _ hy, hg.graph _ hin⟩
  · obtain ⟨h3, a, y, ha, hy, hi1, hi2⟩ := h2 l hl'
    refine ⟨fun hs => ?_, a, y, hg.af _ _ _ ha, hg.ats _ _ hy, hg.graph _ hi1, hg.graph _ hi2⟩
    obtain ⟨z, hz, hin⟩ := h3 hs
    exact ⟨z, hg.en _ hz, hg.graph _ hin⟩

/-- What the loop over the site edges `v` of the node `x` of `d` keeps at the entry `j`, from the
walk `ws` and the builder `bs` it started on. -/
structure LInv (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (L : alloc.vec.Vec Bool)
    (ends : eval.query.graph.Ends) (r : Nat) (sel : Nat → Nat → Prop)
    (b0 : eval.query.graph.GraphBuilder) (v : alloc.vec.Vec (eval.heap.Seg × Usize)) (d x : Nat)
    (ws : eval.query.graph.SiteWalk) (bs : eval.query.graph.GraphBuilder)
    (w : eval.query.graph.SiteWalk) (b : eval.query.graph.GraphBuilder) (j : Nat) : Prop where
  inv : WInv E L ends r sel b0 w b
  grows : Grows r ws w bs b
  le : j ≤ v.val.length
  done : ∀ i e, i < j → v.val[i]? = some e → EntryDone L sel d x w b e
  nodes : b.nodes.val ≤ bs.nodes.val + 3 * j
  edges : b.edges.val.length ≤ bs.edges.val.length + 3 * j
  pats : b.pats.val.length ≤ bs.pats.val.length + 3 * j
  bal : w.stack.val.length + ws.at.entries.val.length = ws.stack.val.length + w.at.entries.val.length

/-- The walk of the fields that the loop over the site edges gives back. -/
def ofParts (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × alloc.vec.Vec Bool ×
    eval.query.graph.Ends × eval.table.KeyTable × eval.table.KeyTable ×
    alloc.vec.Vec (Usize × Usize) × eval.query.graph.GraphBuilder) : eval.query.graph.SiteWalk :=
  { edges := q.1, leads := q.2.1, ends := q.2.2.1, «at» := q.2.2.2.1, after := q.2.2.2.2.1,
    stack := q.2.2.2.2.2.1 }

/-- The ends of all labels. -/
def isAllE : eval.query.graph.Ends → Bool
  | .All => true
  | .Fallback => false

theorem ends_eq_all' (e : eval.query.graph.Ends) :
    eval.query.graph.Ends.Insts.CoreCmpPartialEqEnds.eq e .All = ok (isAllE e) := by
  cases e <;> simp [eval.query.graph.Ends.Insts.CoreCmpPartialEqEnds.eq,
    eval.query.graph.Ends.read_discriminant, isAllE]

section Loop

variable {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {L : alloc.vec.Vec Bool}
  {ends : eval.query.graph.Ends} {r : Nat} {sel : Nat → Nat → Prop}
  {b0 : eval.query.graph.GraphBuilder}

/-- **The end node and the edge of a label to it.** -/
theorem end_edge_walk_spec {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) (h0 : 0 < b0.nodes.val) {d x l f : Usize}
    (hd : NodeOf r (AtR w.at) d.val x.val) (hEd : EdR E d.val (.label l.val) f.val)
    (hLd : LdR L f.val) (hs : sel d.val l.val)
    (hroom : b.nodes.val + 2 ≤ Usize.max ∧ b.pats.val.length + 2 ≤ Usize.max ∧
      b.edges.val.length + 2 ≤ Usize.max) :
    (do
      let (e, b5) ← eval.query.graph.GraphBuilder.end_node b
      let (_, b6) ← eval.query.graph.GraphBuilder.edge b5 x (eval.query.graph.SegPat.Label l) e
      ok b6) ⦃ b' =>
      WInv E L ends r sel b0 w b' ∧ Grows r w w b b' ∧
      (∃ y, EnR b' y ∧ (x.val, SegPat.label l.val, y) ∈ (builderGraph b').edges) ∧
      b'.nodes.val ≤ b.nodes.val + 1 ∧ b'.edges.val.length ≤ b.edges.val.length + 1 ∧
      b'.pats.val.length ≤ b.pats.val.length + 1 ⦄ := by
  obtain ⟨⟨e, b5⟩, hend, hI5, hen5, he5, hEn5, hgr5, hn5, hee5, hpp5⟩ :=
    spec_imp_exists (end_walk_spec h hroom.1)
  simp only at hI5 hen5 he5 hEn5 hgr5 hn5 hee5 hpp5
  simp only [hend, bind_ok, uncurry]
  obtain ⟨⟨ad, b6⟩, hed, hI6, hin6, hkeep6, hn6, hl6, hel6, hpl6⟩ := spec_imp_exists
    (edge_walk_spec hI5 (x := x) (y := e) (hI5.node_lt h0 hd) he5 (.Label l)
      (Or.inl ⟨d.val, hd, Or.inr ⟨l.val, f.val, hEd, hLd, rfl, Or.inl ⟨hs, hen5⟩⟩⟩)
      ⟨by rw [hpp5]; exact hroom.2.1, by rw [hee5]; exact hroom.2.2⟩)
  simp only at hI6 hin6 hkeep6 hn6 hl6 hel6 hpl6
  simp only [hed, bind_ok, uncurry, spec_ok]
  have hEn6 : ∀ z, EnR b5 z → EnR b6 z := fun z hz => by unfold EnR at hz ⊢; rw [hl6]; exact hz
  refine ⟨hI6, ⟨fun _ _ h => h, fun _ _ _ h => h, fun z hz => hEn6 z (hEn5 z hz),
    fun e he => hkeep6 e (by rw [hgr5]; exact he), fun _ h => h, fun _ _ h => Or.inl h⟩,
    ⟨e.val, hEn6 _ hen5, hin6⟩, by rw [hn6]; exact hn5, by rw [← hee5]; exact hel6,
    by rw [← hpp5]; exact hpl6⟩

/-- **The loop over the site edges `v` of the node `x` of `d`**: every entry gets its edges. -/
theorem walk_loop_spec {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsel : ∀ d l, sel d l ↔ (ends = .All ∨ HasFallback P d l))
    (hE : ∀ v ∈ E.val, v.val.length ≤ Usize.max / 32 ∧
      ∀ e ∈ v.val, e.2.val < E.val.length ∧ ∀ k, e.1 ≠ .Position k)
    (hL : L.val.length = E.val.length) (h0 : 0 < b0.nodes.val)
    {ws w : eval.query.graph.SiteWalk} {bs b : eval.query.graph.GraphBuilder} {d x : Usize}
    {v : alloc.vec.Vec (eval.heap.Seg × Usize)} (hv : E.val[d.val]? = some v)
    (hd : NodeOf r (AtR ws.at) d.val x.val)
    (hroom : bs.nodes.val ≤ Usize.max / 8 ∧ bs.edges.val.length ≤ Usize.max / 8 ∧
      bs.pats.val.length ≤ Usize.max / 8)
    (j : Usize) (h : LInv E L ends r sel b0 v d.val x.val ws bs w b j.val) :
    eval.query.graph.SiteWalk.walk_loop w ctx.program ctx.annotations ctx.tables ctx.request b d x
      j ⦃ q => LInv E L ends r sel b0 v d.val x.val ws bs (ofParts q) q.2.2.2.2.2.2 v.val.length ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  obtain ⟨hvl, hvE⟩ := hE v (List.mem_of_getElem? hv)
  unfold eval.query.graph.SiteWalk.walk_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.graph.SiteWalk × eval.query.graph.GraphBuilder × Usize) =>
      v.val.length - q.2.2.val)
    (inv := fun q => LInv E L ends r sel b0 v d.val x.val ws bs q.1 q.2.1 q.2.2.val)
  · rintro ⟨w, b, j⟩ h
    dsimp only at h ⊢
    unfold eval.query.graph.SiteWalk.walk_loop.body
    have hI := h.inv
    have hwv : w.edges.val[d.val]? = some v := by rw [hI.edges]; exact hv
    rw [vec_index_ok hwv, bind_ok]
    by_cases hj : j.val < v.val.length
    · have hj' : j < alloc.vec.Vec.len v := by
        show j.val < (alloc.vec.Vec.len v).val
        simpa using hj
      simp only [hj', ↓reduceIte]
      obtain ⟨⟨seg, f⟩, hsf⟩ : ∃ e, v.val[j.val]? = some e := ⟨_, List.getElem?_eq_getElem hj⟩
      have hmem : (seg, f) ∈ v.val := List.mem_of_getElem? hsf
      rw [vec_index_ok hsf, bind_ok]
      simp only [uncurry]
      obtain ⟨hfE, hnp⟩ := hvE _ hmem
      simp only at hfE hnp
      obtain ⟨bl, hbl⟩ : ∃ bl, L.val[f.val]? = some bl :=
        ⟨_, List.getElem?_eq_getElem (by rw [hL]; exact hfE)⟩
      have hwl : w.leads.val[f.val]? = some bl := by rw [hI.leads]; exact hbl
      rw [vec_index_ok hwl, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by scalar_tac)
      have hj1v' : j1.val = j.val + 1 := by rw [hj1v]; simp
      have hdw : NodeOf r (AtR w.at) d.val x.val := nodeOf_mono h.grows.ats hd
      have hb : b.nodes.val + 8 ≤ Usize.max / 2 ∧ b.edges.val.length + 8 ≤ Usize.max / 2 ∧
          b.pats.val.length + 8 ≤ Usize.max / 2 := by
        have := h.nodes; have := h.edges; have := h.pats; omega
      have hcnt := hI.count
      have hstl := hI.stack_len
      refine spec_bind (Pₘ := fun q : eval.query.graph.SiteWalk × eval.query.graph.GraphBuilder =>
        WInv E L ends r sel b0 q.1 q.2 ∧ Grows r w q.1 b q.2 ∧
        EntryDone L sel d.val x.val q.1 q.2 (seg, f) ∧ q.2.nodes.val ≤ b.nodes.val + 3 ∧
        q.2.edges.val.length ≤ b.edges.val.length + 3 ∧
        q.2.pats.val.length ≤ b.pats.val.length + 3 ∧
        q.1.stack.val.length + w.at.entries.val.length =
          w.stack.val.length + q.1.at.entries.val.length) ?hm ?hk
      case hk =>
        rintro ⟨w', b'⟩ ⟨hI', hg', hdone', hn', he', hp', hbal'⟩
        simp only at hn' he' hp' hbal'
        simp only [hj1, bind_ok, uncurry, spec_ok]
        refine ⟨⟨hI', h.grows.trans hg', by omega, fun i e hi hie => ?_, by have := h.nodes; omega,
          by have := h.edges; omega, by have := h.pats; omega, by have := h.bal; omega⟩, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i < j.val + 1) with hi | rfl
        · exact entryDone_mono hg' (h.done i e hi hie)
        · rw [hsf] at hie
          cases hie
          exact hdone'
      case hm =>
        cases bl with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact ⟨hI, Grows.refl r w b, fun hl => by simp [LdR, hbl] at hl, by omega, by omega,
            by omega, trivial⟩
        | true =>
          simp only [↓reduceIte]
          have hLd : LdR L f.val := hbl
          cases seg with
          | Position k => exact absurd rfl (hnp k)
          | Application nm =>
            have hEd : EdR E d.val (.application nm.val) f.val :=
              ⟨v, hv, _, hmem, rfl, Or.inl ⟨nm, rfl, rfl⟩⟩
            obtain ⟨⟨y, w1, b1⟩, hno, hI1, hat1, hy1, haf1, hatm1, hst1, hfr1, hn1, hee1, hpp1, hl1,
              hgr1, -, -, hbal1⟩ := spec_imp_exists (node_of_spec hI f hfE ⟨by omega, by omega, by omega⟩)
            simp only at hI1 hat1 hy1 haf1 hatm1 hst1 hfr1 hn1 hee1 hpp1 hl1 hgr1 hbal1
            simp only [hno, bind_ok, uncurry]
            obtain ⟨⟨ad, b2⟩, hed, hI2, hin2, hkeep2, hn2, hl2, hel2, hpl2⟩ := spec_imp_exists
              (edge_walk_spec hI1 (x := x) (y := y)
                (hI1.node_lt h0 (nodeOf_mono hatm1 hdw)) hy1 (.Application nm)
                (Or.inl ⟨d.val, nodeOf_mono hatm1 hdw, Or.inl ⟨nm.val, f.val, hEd, hLd, rfl, hat1⟩⟩)
                ⟨by rw [hpp1]; omega, by rw [hee1]; omega⟩)
            simp only at hI2 hin2 hkeep2 hn2 hl2 hel2 hpl2
            simp only [hed, bind_ok, uncurry, spec_ok]
            refine ⟨hI2, ⟨hatm1, fun _ _ _ h => by rw [haf1]; exact h,
              fun z hz => by unfold EnR at hz ⊢; rw [hl2, hl1]; exact hz,
              fun e he => hkeep2 e (by rw [hgr1]; exact he), hst1, hfr1⟩,
              fun _ => ⟨fun nm' hnm' => ?_, fun l hl => by simp at hl⟩,
              by rw [hn2]; omega, by rw [hee1] at hel2; omega, by rw [hpp1] at hpl2; omega, hbal1⟩
            simp only [eval.heap.Seg.Application.injEq] at hnm'
            subst hnm'
            exact ⟨y.val, hat1, hin2⟩
          | Label l =>
            have hEd : EdR E d.val (.label l.val) f.val :=
              ⟨v, hv, _, hmem, rfl, Or.inr ⟨l, rfl, rfl⟩⟩
            simp only [ends_eq_all', bind_ok]
            refine spec_bind (Pₘ := fun b4 : eval.query.graph.GraphBuilder =>
              WInv E L ends r sel b0 w b4 ∧ Grows r w w b b4 ∧
              (sel d.val l.val → ∃ y, EnR b4 y ∧ (x.val, SegPat.label l.val, y) ∈ (builderGraph b4).edges) ∧
              b4.nodes.val ≤ b.nodes.val + 1 ∧ b4.edges.val.length ≤ b.edges.val.length + 1 ∧
              b4.pats.val.length ≤ b.pats.val.length + 1) ?h4 ?k4
            case h4 =>
              by_cases hall : w.ends = .All
              · have hs : sel d.val l.val := (hsel _ _).mpr (Or.inl (hI.ends ▸ hall))
                have hal : isAllE w.ends = true := by rw [hall]; rfl
                simp only [hal, ↓reduceIte]
                exact spec_mono (end_edge_walk_spec hI h0 hdw hEd hLd hs ⟨by omega, by omega, by omega⟩)
                  (fun b' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun _ => h3, h4⟩)
              · have hal : isAllE w.ends = false := by
                  cases hw : w.ends
                  · exact absurd hw hall
                  · rfl
                simp only [hal, Bool.false_eq_true, ↓reduceIte]
                refine spec_bind (has_fallback_spec hp hT d l) ?_
                intro b5 hb5
                cases b5 with
                | true =>
                  have hs : sel d.val l.val := (hsel _ _).mpr (Or.inr (hb5.mp rfl))
                  simp only [↓reduceIte]
                  exact spec_mono (end_edge_walk_spec hI h0 hdw hEd hLd hs ⟨by omega, by omega, by omega⟩)
                    (fun b' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun _ => h3, h4⟩)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
                  refine ⟨hI, Grows.refl r w b, fun hs => ?_, by omega, by omega, by omega⟩
                  rcases (hsel _ _).mp hs with hs | hs
                  · exact absurd (hI.ends.trans hs) hall
                  · simp only [Bool.false_eq_true, false_iff] at hb5
                    exact absurd hs hb5
            case k4 =>
              intro b4 ⟨hI4, hg4, hsel4, hn4, he4, hp4⟩
              have hcnt4 := hI4.count
              refine spec_bind (get_spec w.after (x, l, 0#usize) hI4.wf_af) ?_
              intro o ho
              refine spec_bind (Pₘ := fun q : eval.table.KeyTable × eval.query.graph.GraphBuilder × Usize =>
                WInv E L ends r sel b0 { w with after := q.1 } q.2.1 ∧
                Grows r w { w with after := q.1 } b q.2.1 ∧ AfR q.1 x.val l.val q.2.2.val ∧
                (sel d.val l.val → ∃ y, EnR q.2.1 y ∧
                  (x.val, SegPat.label l.val, y) ∈ (builderGraph q.2.1).edges) ∧
                q.2.1.nodes.val ≤ b.nodes.val + 2 ∧ q.2.1.edges.val.length ≤ b.edges.val.length + 1 ∧
                q.2.1.pats.val.length ≤ b.pats.val.length + 1) ?h5 ?k5
              case h5 =>
                cases o with
                | some a2 =>
                  simp only [Option.map_some] at ho
                  simp only [spec_ok]
                  exact ⟨hI4, hg4, ho.symm, hsel4, by omega, he4, hp4⟩
                | none =>
                  simp only [Option.map_none] at ho
                  obtain ⟨⟨a2, b6⟩, hfr, ha2, hn6, hl6, -, hpp6, hpk6, hee6, hek6, hen6⟩ :=
                    spec_imp_exists (fresh_spec b4 (by omega))
                  simp only at ha2 hn6 hl6 hpp6 hpk6 hee6 hek6 hen6
                  obtain ⟨⟨added, kt⟩, hins, hIns, hwkt⟩ := spec_imp_exists
                    (insert_spec w.after (x, l, 0#usize) a2 hI4.wf_af (fun _ => by omega))
                  simp only [hfr, hins, bind_ok, uncurry, spec_ok]
                  obtain ⟨hI6, haf6, hafm6, hgr6, hEn6⟩ :=
                    after_insert_inv hI4 ha2 hn6 hl6 hpp6 hpk6 hee6 hek6 hen6 hIns hwkt ho.symm
                  refine ⟨hI6, hg4.trans ⟨fun _ _ h => h, hafm6, fun z hz => (hEn6 z).mpr hz,
                    fun e he => by rw [hgr6]; exact he, fun _ h => h, fun _ _ h => Or.inl h⟩,
                    haf6, fun hs => ?_, by omega, by rw [hee6]; exact he4, by rw [hpp6]; exact hp4⟩
                  obtain ⟨z, hz, hin⟩ := hsel4 hs
                  exact ⟨z, (hEn6 z).mpr hz, by rw [hgr6]; exact hin⟩
              case k5 =>
                rintro ⟨kt, b5, a1⟩ ⟨hI5, hg5, haf5, hsel5, hn5, he5, hp5⟩
                simp only at hI5 hg5 haf5 hsel5 hn5 he5 hp5
                have hd5 : NodeOf r (AtR ({ w with after := kt } : eval.query.graph.SiteWalk).at)
                    d.val x.val := hdw
                obtain ⟨⟨ad, b6⟩, hed, hI6, hin6, hkeep6, hn6, hl6, hel6, hpl6⟩ := spec_imp_exists
                  (edge_walk_spec hI5 (x := x) (y := a1) (hI5.node_lt h0 hd5)
                    (hI5.af_lt _ _ _ haf5).2 (.Label l)
                    (Or.inl ⟨d.val, hd5, Or.inr ⟨l.val, f.val, hEd, hLd, rfl, Or.inr haf5⟩⟩)
                    ⟨by omega, by omega⟩)
                simp only at hI6 hin6 hkeep6 hn6 hl6 hel6 hpl6
                simp only [hed, bind_ok, uncurry]
                have hcnt6 := hI6.count
                have hstl6 := hI6.stack_len
                have hn6' : b6.nodes.val = b5.nodes.val := by rw [hn6]
                simp only at hcnt6 hstl6
                obtain ⟨⟨y, w7, b7⟩, hno, hI7, hat7, hy7, haf7, hatm7, hst7, hfr7, hn7, hee7, hpp7,
                  hl7, hgr7, -, -, hbal7⟩ := spec_imp_exists (node_of_spec hI6 f hfE
                    ⟨by omega, by show w.at.entries.val.length + 2 ≤ Usize.max; omega,
                      by show w.stack.val.length + 1 < Usize.max; omega⟩)
                simp only at hI7 hat7 hy7 haf7 hatm7 hst7 hfr7 hn7 hee7 hpp7 hl7 hgr7 hbal7
                simp only [hno, bind_ok, uncurry]
                have haf7' : AfR w7.after x.val l.val a1.val := by rw [haf7]; exact haf5
                obtain ⟨⟨ad', b8⟩, hed8, hI8, hin8, hkeep8, hn8, hl8, hel8, hpl8⟩ := spec_imp_exists
                  (edge_walk_spec hI7 (x := a1) (y := y) (hI7.af_lt _ _ _ haf7').2 hy7
                    .AnyPosition
                    (Or.inr ⟨x.val, l.val, d.val, f.val, haf7', rfl, nodeOf_mono hatm7 hd5, hEd,
                      hLd, hat7⟩)
                    ⟨by rw [hpp7]; omega, by rw [hee7]; omega⟩)
                simp only at hI8 hin8 hkeep8 hn8 hl8 hel8 hpl8
                simp only [hed8, bind_ok, uncurry, spec_ok]
                have hEn68 : ∀ z, EnR b6 z → EnR b8 z := fun z hz => by
                  unfold EnR at hz ⊢; rw [hl8, hl7]; exact hz
                have hEn58 : ∀ z, EnR b5 z → EnR b8 z := fun z ⟨n, hn, hnz⟩ =>
                  hEn68 z ⟨n, by rw [hl6]; exact hn, hnz⟩
                have hn8' : b8.nodes.val = b7.nodes.val := by rw [hn8]
                have hg58 : ∀ e ∈ (builderGraph b5).edges, e ∈ (builderGraph b8).edges :=
                  fun e he => hkeep8 e (by rw [hgr7]; exact hkeep6 e he)
                have hg68 : ∀ e ∈ (builderGraph b6).edges, e ∈ (builderGraph b8).edges :=
                  fun e he => hkeep8 e (by rw [hgr7]; exact he)
                refine ⟨hI8, hg5.trans ⟨hatm7, fun _ _ _ h => by rw [haf7]; exact h, hEn58, hg58,
                  hst7, hfr7⟩, fun _ => ⟨fun nm hnm => by simp at hnm, fun l' hl' => ?_⟩,
                  by omega, by rw [hee7] at hel8; omega, by rw [hpp7] at hpl8; omega, hbal7⟩
                simp only [eval.heap.Seg.Label.injEq] at hl'
                subst hl'
                refine ⟨fun hs => ?_, a1.val, y.val, haf7', hat7, hg68 _ hin6, hin8⟩
                obtain ⟨z, hz, hin⟩ := hsel5 hs
                exact ⟨z, hEn58 z hz, hg58 _ hin⟩
    · have hj' : ¬ j < alloc.vec.Vec.len v := by
        show ¬ j.val < (alloc.vec.Vec.len v).val
        simpa using hj
      simp only [hj', ↓reduceIte, spec_ok]
      have hjv : j.val = v.val.length := by have := h.le; omega
      rw [← hjv]
      exact h
  · exact h

/-- A definition with a node is a definition of the program. -/
theorem WInv.def_lt {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) (hr : r < E.val.length) {d x : Nat}
    (hd : NodeOf r (AtR w.at) d x) : d < E.val.length := by
  rcases hd with ⟨rfl, -⟩ | hd
  · exact hr
  · exact (h.at_key d 0 0 (by unfold AtR at hd; rw [hd]; simp)).2.2

/-- The table `at` has at most one entry per definition. -/
theorem WInv.at_le {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) : w.at.entries.val.length ≤ E.val.length := by
  have := entries_le h.wf_at ((List.range E.val.length).map fun a => (a, 0, 0)) (by
    intro a c e hne
    obtain ⟨rfl, rfl, ha⟩ := h.at_key a c e hne
    exact List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)
  simpa using this

/-- **`SiteWalk::walk`**: the site edges of the node `x` of `d` that lead to a target get their
edges. -/
theorem walk_spec {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsel : ∀ d l, sel d l ↔ (ends = .All ∨ HasFallback P d l))
    {en : Nat} (hen : en ≤ Usize.max / 32) (hE : ∀ v ∈ E.val, v.val.length ≤ en ∧
      ∀ e ∈ v.val, e.2.val < E.val.length ∧ ∀ k, e.1 ≠ .Position k)
    (hL : L.val.length = E.val.length) (h0 : 0 < b0.nodes.val) (hr : r < E.val.length)
    {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) {d x : Usize} (hd : NodeOf r (AtR w.at) d.val x.val)
    (hroom : b.nodes.val ≤ Usize.max / 8 ∧ b.edges.val.length ≤ Usize.max / 8 ∧
      b.pats.val.length ≤ Usize.max / 8) :
    eval.query.graph.SiteWalk.walk w ctx b d x ⦃ q =>
      WInv E L ends r sel b0 q.1 q.2 ∧ Grows r w q.1 b q.2 ∧
      DoneE sel (EdR E) (LdR L) (AtR q.1.at) (AfR q.1.after) (EnR q.2)
        (· ∈ (builderGraph q.2).edges) d.val x.val ∧
      q.2.nodes.val ≤ b.nodes.val + 3 * en ∧
      q.2.edges.val.length ≤ b.edges.val.length + 3 * en ∧
      q.2.pats.val.length ≤ b.pats.val.length + 3 * en ∧
      q.1.stack.val.length + w.at.entries.val.length =
        w.stack.val.length + q.1.at.entries.val.length ⦄ := by
  unfold eval.query.graph.SiteWalk.walk
  have hdE := h.def_lt hr hd
  obtain ⟨v, hv⟩ : ∃ v, E.val[d.val]? = some v := ⟨_, List.getElem?_eq_getElem hdE⟩
  have hvl := (hE v (List.mem_of_getElem? hv)).1
  refine spec_bind (walk_loop_spec hp hT hsel
    (fun v hv => ⟨(hE v hv).1.trans hen, (hE v hv).2⟩) hL h0 hv hd hroom 0#usize
    ⟨h, Grows.refl r w b, by simp, fun i e hi => absurd hi (by simp), by simp, by simp, by simp,
      rfl⟩) ?_
  rintro ⟨eE, lL, en1, ta, tf, st, b'⟩ hq
  simp only [uncurry, spec_ok]
  refine ⟨hq.inv, hq.grows, ?_, by have := hq.nodes; simp only at this; omega,
    by have := hq.edges; simp only at this; omega, by have := hq.pats; simp only at this; omega,
    hq.bal⟩
  intro s f' hs hf'
  obtain ⟨v', hv', e, he, hef, hseg⟩ := hs
  rw [hv] at hv'
  cases hv'
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hil : i < v.val.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hdone := hq.done i e hil hi (by unfold LdR; rw [hef]; exact hf')
  rcases hseg with ⟨nm, h1, rfl⟩ | ⟨lab, h1, rfl⟩
  · refine ⟨fun n hn => ?_, fun l hl => by cases hl⟩
    cases hn
    obtain ⟨y, hy, hin⟩ := hdone.1 nm h1
    exact ⟨y, by rw [← hef]; exact hy, hin⟩
  · refine ⟨fun n hn => (by cases hn), fun l hl => ?_⟩
    cases hl
    obtain ⟨h3, a, y, ha, hy, h4, h5⟩ := hdone.2 lab h1
    exact ⟨h3, a, y, ha, by rw [← hef]; exact hy, h4, h5⟩

end Loop

/-! ## The stack of the walk -/

/-- Each node of a definition is on the stack or has its edges. -/
def Cover (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (L : alloc.vec.Vec Bool)
    (sel : Nat → Nat → Prop) (r : Nat) (w : eval.query.graph.SiteWalk)
    (b : eval.query.graph.GraphBuilder) : Prop :=
  ∀ d x, NodeOf r (AtR w.at) d x → (∃ p ∈ w.stack.val, p.1.val = d ∧ p.2.val = x) ∨
    DoneE sel (EdR E) (LdR L) (AtR w.at) (AfR w.after) (EnR b) (· ∈ (builderGraph b).edges) d x

/-- The size of a builder after a step of the walk that found room. -/
def Bounded (b : eval.query.graph.GraphBuilder) : Prop :=
  b.nodes.val ≤ Usize.max / 8 + 3 * (Usize.max / 32) ∧
  b.edges.val.length ≤ Usize.max / 8 + 3 * (Usize.max / 32) ∧
  b.pats.val.length ≤ Usize.max / 8 + 3 * (Usize.max / 32)

/-- What a builder grew by since the walk `w0` is paid by the nodes of the stack that were walked: each
of them has at most `en` site edges, and each gives at most 3 nodes, 3 edges and 3 parts. -/
def Paid (en : Nat) (w0 w : eval.query.graph.SiteWalk) (b0 b : eval.query.graph.GraphBuilder) : Prop :=
  ∀ m ∈ [(b0.nodes.val, b.nodes.val), (b0.edges.val.length, b.edges.val.length),
      (b0.pats.val.length, b.pats.val.length)],
    m.2 + 3 * en * (w.stack.val.length + w0.at.entries.val.length) ≤
      m.1 + 3 * en * (w0.stack.val.length + w.at.entries.val.length)

theorem Paid.max_le {en n : Nat} {w0 w : eval.query.graph.SiteWalk} {b0 b : eval.query.graph.GraphBuilder}
    (h : Paid en w0 w b0 b) (h0 : w0.stack.val.length ≤ 1 + w0.at.entries.val.length)
    (hn : w.at.entries.val.length ≤ n) : max b.nodes.val (max b.edges.val.length b.pats.val.length) ≤
      max b0.nodes.val (max b0.edges.val.length b0.pats.val.length) + 3 * en * (n + 1) := by
  have key : ∀ m ∈ [(b0.nodes.val, b.nodes.val), (b0.edges.val.length, b.edges.val.length),
      (b0.pats.val.length, b.pats.val.length)], m.2 ≤ m.1 + 3 * en * (n + 1) := by
    intro m hm
    have h1 := h m hm
    have h2 : 3 * en * (w0.stack.val.length + w.at.entries.val.length) ≤
        3 * en * ((n + 1) + (w.stack.val.length + w0.at.entries.val.length)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add (3 * en) (n + 1)] at h2
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at key
  omega

theorem Paid.step {en : Nat} {w0 w w1 w2 : eval.query.graph.SiteWalk}
    {b0 b b2 : eval.query.graph.GraphBuilder} (h : Paid en w0 w b0 b)
    (h1 : w1.stack.val.length + 1 = w.stack.val.length) (ha : w1.at = w.at)
    (hb : w2.stack.val.length + w1.at.entries.val.length = w1.stack.val.length + w2.at.entries.val.length)
    (hn : b2.nodes.val ≤ b.nodes.val + 3 * en) (he : b2.edges.val.length ≤ b.edges.val.length + 3 * en)
    (hp : b2.pats.val.length ≤ b.pats.val.length + 3 * en) : Paid en w0 w2 b0 b2 := by
  rw [ha] at hb
  have e1 : 3 * en * (w2.stack.val.length + w0.at.entries.val.length) + 3 * en * w.at.entries.val.length +
      3 * en = 3 * en * (w.stack.val.length + w0.at.entries.val.length) +
        3 * en * w2.at.entries.val.length := by
    rw [← Nat.mul_add, ← Nat.mul_succ, ← Nat.mul_add]
    congr 1; omega
  unfold Paid at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h ⊢
  simp only [Nat.mul_add (3 * en) w0.stack.val.length] at h ⊢
  omega

/-- The walk of the fields that `SiteWalk::run` gives back. -/
def ofRun (q : core.result.Result Unit eval.storage.Stop ×
    alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × alloc.vec.Vec Bool ×
    eval.query.graph.Ends × eval.table.KeyTable × eval.table.KeyTable ×
    alloc.vec.Vec (Usize × Usize) × eval.query.graph.GraphBuilder) : eval.query.graph.SiteWalk :=
  ofParts q.2

theorem stack_split' {α : Type} {st : List α} (hn : 0 < st.length) :
    ∃ x, st[st.length - 1]? = some x ∧ st = st.take (st.length - 1) ++ [x] := by
  refine ⟨st[st.length - 1], List.getElem?_eq_getElem (by omega), ?_⟩
  have := List.take_append_drop (st.length - 1) st
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)] at this
  exact this.symm

/-- A table whose values all stay in a second one has no more entries. -/
theorem at_len_mono {t t' : eval.table.KeyTable} (hw : WfKeyTable t)
    (hk : ∀ a c e, keyGet t a c e ≠ none → c = 0 ∧ e = 0)
    (hm : ∀ d y, keyGet t d 0 0 = some y → keyGet t' d 0 0 = some y) :
    t.entries.val.length ≤ t'.entries.val.length := by
  have := entries_le hw (t'.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val))
    (by
      intro a c e hne
      obtain ⟨rfl, rfl⟩ := hk a c e hne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨en, hen, h1, h2, h3⟩ := entry_of_keyGet (t := t') (by rw [hm a y hy]; simp)
      exact List.mem_map.mpr ⟨en, hen, by rw [h1, h2, h3]⟩)
  simpa using this

section Run

variable {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {L : alloc.vec.Vec Bool}
  {ends : eval.query.graph.Ends} {r : Nat} {sel : Nat → Nat → Prop}
  {b0 : eval.query.graph.GraphBuilder}

/-- The walk without the top of its stack. -/
theorem WInv.pop {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) {st : alloc.vec.Vec (Usize × Usize)}
    (hst : st.val = w.stack.val.take (w.stack.val.length - 1)) :
    WInv E L ends r sel b0 { w with stack := st } b :=
  { h with
    stack_node := fun p hp => h.stack_node p (by
      rw [hst] at hp; exact List.mem_of_mem_take hp)
    stack_len := by
      show st.val.length ≤ 1 + w.at.entries.val.length
      rw [hst]; have := h.stack_len; simp; omega }

/-- **The loop of `SiteWalk::run`**: until the stack is empty, or it stops for the room. -/
theorem run_loop_spec {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsel : ∀ d l, sel d l ↔ (ends = .All ∨ HasFallback P d l))
    {en : Nat} (hen : en ≤ Usize.max / 32) (hE : ∀ v ∈ E.val, v.val.length ≤ en ∧
      ∀ e ∈ v.val, e.2.val < E.val.length ∧ ∀ k, e.1 ≠ .Position k)
    (hL : L.val.length = E.val.length) (h0 : 0 < b0.nodes.val) (hr : r < E.val.length)
    {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) (hc : Cover E L sel r w b) :
    eval.query.graph.SiteWalk.run_loop w ctx.program ctx.annotations ctx.tables ctx.request b
      ⦃ q => match q.1 with
        | .Ok _ => WInv E L ends r sel b0 (ofRun q) q.2.2.2.2.2.2.2 ∧ (ofRun q).stack.val = [] ∧
            Cover E L sel r (ofRun q) q.2.2.2.2.2.2.2 ∧ (Bounded q.2.2.2.2.2.2.2 ∨ q.2.2.2.2.2.2.2 = b)
        | .Err s => s = .Index ∧ Usize.max / 8 <
            max b.nodes.val (max b.edges.val.length b.pats.val.length) + 3 * en * (E.val.length + 1) ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  unfold eval.query.graph.SiteWalk.run_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.graph.SiteWalk × eval.query.graph.GraphBuilder) =>
      q.1.stack.val.length + 2 * (E.val.length - q.1.at.entries.val.length))
    (inv := fun q => WInv E L ends r sel b0 q.1 q.2 ∧ Cover E L sel r q.1 q.2 ∧
      (Bounded q.2 ∨ q.2 = b) ∧ Paid en w q.1 b q.2)
  · rintro ⟨w', b'⟩ ⟨hI, hc, hbd, hpd⟩
    dsimp only at hI hc hbd hpd ⊢
    have hmax := hpd.max_le h.stack_len hI.at_le
    unfold eval.query.graph.SiteWalk.run_loop.body
    unfold alloc.vec.Vec.is_empty
    rw [bind_ok]
    by_cases hemp : w'.stack.length = 0
    · simp only [hemp, decide_true, ↓reduceIte, spec_ok]
      have hnil : w'.stack.val = [] := List.eq_nil_of_length_eq_zero hemp
      exact ⟨hI, hnil, hc, hbd⟩
    · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (Machine.room_spec _) ?_
      rintro (u1 | s1) hr1
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine spec_bind (Machine.room_spec _) ?_
        rintro (u2 | s2) hr2
        · simp only [bind_ok]
          refine spec_bind (Machine.room_spec _) ?_
          rintro (u3 | s3) hr3
          · simp only [bind_ok]
            simp only at hr1 hr2 hr3
            rw [alloc.vec.Vec.len_val] at hr2 hr3
            simp only [alloc.vec.Vec.length] at hr2 hr3
            have hn : 0 < w'.stack.val.length := by
              have : w'.stack.length = w'.stack.val.length := rfl
              omega
            obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len w'.stack) (y := 1#usize)
              (by simp; omega)
            rw [hi, bind_ok]
            have hiv' : i.val = w'.stack.val.length - 1 := by simpa using hiv
            obtain ⟨⟨dU, xU⟩, htop, hsplit⟩ := stack_split' hn
            rw [← hiv'] at htop
            rw [vec_index_ok htop, bind_ok]
            simp only [uncurry]
            obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
              (alloc.vec.Vec.resize_spec (BuiltinClone (Usize × Usize)) w'.stack i (0#usize, 0#usize)
                (Tt_builtin_clone _ _))
            rw [hst1, bind_ok]
            have hst1v' : st1.val = w'.stack.val.take (w'.stack.val.length - 1) := by
              rw [hst1v, hiv']
              simp [List.resize, Nat.sub_eq_zero_of_le (show w'.stack.val.length - 1 ≤ w'.stack.val.length by omega)]
            have hIp := hI.pop hst1v'
            have hdU : NodeOf r (AtR w'.at) dU.val xU.val :=
              hI.stack_node (dU, xU) (by rw [hsplit]; simp)
            refine spec_bind (walk_spec hp hT hsel hen hE hL h0 hr hIp hdU ⟨hr1, hr2, hr3⟩) ?_
            rintro ⟨w2, b2⟩ ⟨hI2, hg2, hdone2, hn2, he2, hp2, hbal2⟩
            simp only at hI2 hg2 hdone2 hn2 he2 hp2 hbal2
            simp only [uncurry, spec_ok]
            have hA := at_len_mono hI.wf_at (fun a c e hne => ⟨(hI.at_key a c e hne).1,
              (hI.at_key a c e hne).2.1⟩) (fun d y hy => hg2.ats d y hy)
            have hA2 := hI2.at_le
            have hst1l : st1.val.length = w'.stack.val.length - 1 := by rw [hst1v', List.length_take]; omega
            refine ⟨⟨hI2, fun d x hx => ?_, Or.inl ⟨by omega, by omega, by omega⟩,
              hpd.step (w1 := { w' with stack := st1 }) (by show st1.val.length + 1 = _; omega) rfl hbal2 hn2 he2 hp2⟩, ?_⟩
            · rcases hg2.fresh d x hx with hx | hx
              · rcases hc d x hx with ⟨p, hp, hp1, hp2⟩ | hx
                · rw [hsplit] at hp
                  rcases List.mem_append.mp hp with hp | hp
                  · rw [← hst1v'] at hp
                    exact Or.inl ⟨p, hg2.stack p hp, hp1, hp2⟩
                  · simp only [List.mem_singleton] at hp
                    subst hp
                    subst hp1
                    subst hp2
                    exact Or.inr hdone2
                · exact Or.inr (doneE_mono hg2.ats hg2.af hg2.en hg2.graph hx)
              · exact Or.inl hx
            · omega
          · simp only at hr3
            simpa [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] using
              ⟨hr3.1, by have := hr3.2; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this; omega⟩
        · simp only at hr2
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using
              ⟨hr2.1, by have := hr2.2; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this; omega⟩
      · simp only at hr1
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] using
              ⟨hr1.1, by have := hr1.2; omega⟩
  · exact ⟨h, hc, Or.inr rfl, fun m hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> exact Nat.le_refl _⟩

/-- **`SiteWalk::run`**: until the stack is empty, or it stops for the room. -/
theorem run_spec {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsel : ∀ d l, sel d l ↔ (ends = .All ∨ HasFallback P d l))
    {en : Nat} (hen : en ≤ Usize.max / 32) (hE : ∀ v ∈ E.val, v.val.length ≤ en ∧
      ∀ e ∈ v.val, e.2.val < E.val.length ∧ ∀ k, e.1 ≠ .Position k)
    (hL : L.val.length = E.val.length) (h0 : 0 < b0.nodes.val) (hr : r < E.val.length)
    {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) (hc : Cover E L sel r w b) :
    eval.query.graph.SiteWalk.run w ctx b ⦃ q => match q.1 with
        | .Ok _ => WInv E L ends r sel b0 q.2.1 q.2.2 ∧ q.2.1.stack.val = [] ∧
            Cover E L sel r q.2.1 q.2.2 ∧ (Bounded q.2.2 ∨ q.2.2 = b)
        | .Err s => s = .Index ∧ Usize.max / 8 <
            max b.nodes.val (max b.edges.val.length b.pats.val.length) + 3 * en * (E.val.length + 1) ⦄ := by
  unfold eval.query.graph.SiteWalk.run
  refine spec_bind (run_loop_spec hp hT hsel hen hE hL h0 hr h hc) ?_
  rintro ⟨res, eE, lL, en1, ta, tf, st, b'⟩ hq
  simp only [uncurry, spec_ok]
  cases res with
  | Ok u => exact hq
  | Err s => exact hq

end Run

end Lemma.Link.QueryGraph
