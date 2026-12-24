module
public import Proofs.Query.SiteNode
import all Aeneas.Std.Core.Core
import all Aeneas.Data.List.List

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph
open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec
open plan.occurrences.Direct.Insts
section Steps
open Lemma.Link.QueryTable

variable {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {L : alloc.vec.Vec Bool}
  {ends : eval.query.graph.Ends} {r : Nat} {sel : Nat → Nat → Prop}
  {b0 : eval.query.graph.GraphBuilder}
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
  unfold eval.query.graph.GraphBuilder.end_node eval.query.graph.GraphBuilder.try_end_node
  have hER := h.ends_rep
  unfold EndsRep at hER
  cases hl : b.last with
  | some n =>
    simp only [uncurry,bind_ok,plan.types.copied]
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
    have he := direct_builder_result
      (call := eval.query.graph.GraphBuilder.try_end directIds { b1 with last := some n } n ()) hend
    simp only [directIds] at he
    simp only [he,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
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


theorem direct_edge_call {b dst : eval.query.graph.GraphBuilder} {x y : Usize}
    {p : eval.query.graph.SegPat} {added : Bool}
    (call : b.edge x p y = ok (added,dst)) :
    b.try_edge Lemma_irEvalQueryGraphEdgeBuffer x p y () = ok (.Ok added,dst,()) :=
  direct_builder_result call

/-- A selected label first attaches its terminal edge. -/
theorem end_edge_walk_spec {ctx : eval.context.Ctx} {P : Program} {w : eval.query.graph.SiteWalk} {b : eval.query.graph.GraphBuilder}
    (h : WInv E L ends r sel b0 w b) (h0 : 0 < b0.nodes.val) {d x l f : Usize}
    (hd : NodeOf r (AtR w.at) d.val x.val) (hEd : EdR E d.val (.label l.val) f.val)
    (hLd : LdR L f.val) (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hsel : ∀ d l, sel d l ↔ (ends = .All ∨ HasFallback P d l))
    (hroom : b.nodes.val + 2 ≤ Usize.max ∧ b.pats.val.length + 2 ≤ Usize.max ∧
      b.edges.val.length + 2 ≤ Usize.max) :
    w.try_site_end Lemma_irEvalQueryGraphEdgeBuffer ctx b d x l () ⦃ q =>
      q.1 = .Ok () ∧ let b' := q.2.1
      WInv E L ends r sel b0 w b' ∧ Grows r w w b b' ∧
      (sel d.val l.val → ∃ y, EnR b' y ∧ (x.val, SegPat.label l.val, y) ∈ (builderGraph b').edges) ∧
      b'.nodes.val ≤ b.nodes.val + 1 ∧ b'.edges.val.length ≤ b.edges.val.length + 1 ∧
      b'.pats.val.length ≤ b.pats.val.length + 1 ⦄ := by
  by_cases hs : sel d.val l.val
  case neg =>
    have ha : ends ≠ .All := fun eq => hs ((hsel _ _).mpr (.inl eq))
    have no : isAllE w.ends = false := by rw [h.ends]; cases ends; exact (ha rfl).elim; rfl
    obtain ⟨test,call,means⟩ := spec_imp_exists (has_fallback_spec hp hT d l)
    have skip : test = false := Bool.eq_false_iff.mpr fun eq => hs ((hsel _ _).mpr (.inr (means.mp eq)))
    simp only [eval.query.graph.SiteWalk.try_site_end,ends_eq_all',no,bind_ok,
      Bool.false_eq_true,↓reduceIte,call,skip,spec_ok]
    exact ⟨trivial,h,Grows.refl r w b,fun h => absurd h hs,by omega,by omega,by omega⟩
  obtain ⟨⟨e, b5⟩, hend, hI5, hen5, he5, hEn5, hgr5, hn5, hee5, hpp5⟩ :=
    spec_imp_exists (end_walk_spec h hroom.1)
  simp only at hI5 hen5 he5 hEn5 hgr5 hn5 hee5 hpp5
  have terminal := direct_builder_result (call := b.try_end_node Lemma_irEvalTableIndexBuffer ()) hend
  obtain ⟨⟨ad, b6⟩, hed, hI6, hin6, hkeep6, hn6, hl6, hel6, hpl6⟩ := spec_imp_exists
    (edge_walk_spec hI5 (x := x) (y := e) (hI5.node_lt h0 hd) he5 (.Label l)
      (Or.inl ⟨d.val, hd, Or.inr ⟨l.val, f.val, hEd, hLd, rfl, Or.inl ⟨hs, hen5⟩⟩⟩)
      ⟨by rw [hpp5]; exact hroom.2.1, by rw [hee5]; exact hroom.2.2⟩)
  simp only at hI6 hin6 hkeep6 hn6 hl6 hel6 hpl6
  have edge := direct_edge_call hed
  have done : w.try_site_end Lemma_irEvalQueryGraphEdgeBuffer ctx b d x l () = ok (.Ok (),b6,()) := by
    unfold eval.query.graph.SiteWalk.try_site_end
    rw [ends_eq_all',bind_ok,h.ends]
    cases ends with
    | All =>
      simp only [isAllE,↓reduceIte,terminal,edge,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    | Fallback =>
      obtain ⟨test,call,means⟩ := spec_imp_exists (has_fallback_spec hp hT d l)
      have yes := means.mpr (((hsel _ _).mp hs).resolve_left (by simp))
      simp only [isAllE,Bool.false_eq_true,↓reduceIte,call,yes,terminal,edge,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
  rw [done,spec_ok]
  have hEn6 : ∀ z, EnR b5 z → EnR b6 z := fun z hz => by unfold EnR at hz ⊢; rw [hl6]; exact hz
  refine ⟨rfl,hI6, ⟨fun _ _ h => h, fun _ _ _ h => h, fun z hz => hEn6 z (hEn5 z hz),
    fun e he => hkeep6 e (by rw [hgr5]; exact he), fun _ h => h, fun _ _ h => Or.inl h⟩,
    fun _ => ⟨e.val, hEn6 _ hen5, hin6⟩, by rw [hn6]; exact hn5, by rw [← hee5]; exact hel6,
    by rw [← hpp5]; exact hpl6⟩

end Loop
end Lemma.Link.QueryGraph
