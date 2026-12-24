module
public import Proofs.Query.SiteStep
import all Aeneas.Std.Core.Core
import all Aeneas.Data.List.List

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph
open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec
open plan.occurrences.Direct.Insts
open Lemma.Link.QueryTable
section Loop

variable {E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))} {L : alloc.vec.Vec Bool}
  {ends : eval.query.graph.Ends} {r : Nat} {sel : Nat → Nat → Prop}
  {b0 : eval.query.graph.GraphBuilder}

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
    (hroom : bs.nodes.val ≤ heapRoom ∧ bs.edges.val.length ≤ heapRoom ∧
      bs.pats.val.length ≤ heapRoom)
    (j : Usize) (h : LInv E L ends r sel b0 v d.val x.val ws bs w b j.val) :
    eval.query.graph.SiteWalk.try_walk_loop Lemma_irEvalQueryGraphEdgeBuffer (Lemma_irPlanTypingSlot _) w ctx.program ctx.annotations ctx.tables ctx.request b d x
      () j ⦃ q => q.1 = .Ok () ∧ LInv E L ends r sel b0 v d.val x.val ws bs q.2.1 q.2.2.1 v.val.length ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  obtain ⟨hvl, hvE⟩ := hE v (List.mem_of_getElem? hv)
  unfold eval.query.graph.SiteWalk.try_walk_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.graph.SiteWalk × eval.query.graph.GraphBuilder × Unit × Usize) =>
      v.val.length - q.2.2.2.val)
    (inv := fun q => LInv E L ends r sel b0 v d.val x.val ws bs q.1 q.2.1 q.2.2.2.val)
  · rintro ⟨w, b, ⟨⟩, j⟩ h
    dsimp only at h ⊢
    unfold eval.query.graph.SiteWalk.try_walk_loop.body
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
      have advance : ∀ (w' : eval.query.graph.SiteWalk) (b' : eval.query.graph.GraphBuilder),
          WInv E L ends r sel b0 w' b' → Grows r w w' b b' →
          EntryDone L sel d.val x.val w' b' (seg,f) → b'.nodes.val ≤ b.nodes.val + 3 →
          b'.edges.val.length ≤ b.edges.val.length + 3 → b'.pats.val.length ≤ b.pats.val.length + 3 →
          w'.stack.val.length + w.at.entries.val.length = w.stack.val.length + w'.at.entries.val.length →
          LInv E L ends r sel b0 v d.val x.val ws bs w' b' j1.val ∧
          v.val.length - j1.val < v.val.length - j.val := by
        intro w' b' hI' hg' hdone' hn' he' hp' hbal'
        refine ⟨⟨hI', h.grows.trans hg', by omega, fun i e hi hie => ?_, by have := h.nodes; omega,
          by have := h.edges; omega, by have := h.pats; omega, by have := h.bal; omega⟩, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i < j.val + 1) with hi | rfl
        · exact entryDone_mono hg' (h.done i e hi hie)
        · rw [hsf] at hie
          cases hie
          exact hdone'
      cases bl with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte,hj1,bind_ok,spec_ok]
        exact advance w b hI (Grows.refl r w b) (fun hl => by simp [LdR,hbl] at hl)
          (by omega) (by omega) (by omega) rfl
      | true =>
        simp only [ite_true]
        refine spec_bind (site_link_spec hp hT hsel hI h0 hv hdw hmem hfE hnp hbl hb) ?_
        rintro ⟨r1,w1,b1,⟨⟩⟩ ⟨eq,hI1,grows,done,hn,he,hp1,bal⟩
        change r1 = .Ok () at eq
        subst r1
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,hj1,spec_ok]
        exact advance w1 b1 hI1 grows done hn he hp1 bal
    · have hj' : ¬ j < alloc.vec.Vec.len v := by
        show ¬ j.val < (alloc.vec.Vec.len v).val
        simpa using hj
      simp only [hj', ↓reduceIte, spec_ok]
      have hjv : j.val = v.val.length := by have := h.le; omega
      rw [← hjv]
      exact ⟨trivial,h⟩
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
    (hroom : b.nodes.val ≤ heapRoom ∧ b.edges.val.length ≤ heapRoom ∧
      b.pats.val.length ≤ heapRoom) :
    eval.query.graph.SiteWalk.try_walk Lemma_irEvalQueryGraphEdgeBuffer (Lemma_irPlanTypingSlot _) w ctx b d x () ⦃ t =>
      t.1 = .Ok () ∧ let q := (t.2.1,t.2.2.1)
      WInv E L ends r sel b0 q.1 q.2 ∧ Grows r w q.1 b q.2 ∧
      DoneE sel (EdR E) (LdR L) (AtR q.1.at) (AfR q.1.after) (EnR q.2)
        (· ∈ (builderGraph q.2).edges) d.val x.val ∧
      q.2.nodes.val ≤ b.nodes.val + 3 * en ∧
      q.2.edges.val.length ≤ b.edges.val.length + 3 * en ∧
      q.2.pats.val.length ≤ b.pats.val.length + 3 * en ∧
      q.1.stack.val.length + w.at.entries.val.length =
        w.stack.val.length + q.1.at.entries.val.length ⦄ := by
  unfold eval.query.graph.SiteWalk.try_walk
  have hdE := h.def_lt hr hd
  obtain ⟨v, hv⟩ : ∃ v, E.val[d.val]? = some v := ⟨_, List.getElem?_eq_getElem hdE⟩
  have hvl := (hE v (List.mem_of_getElem? hv)).1
  refine spec_mono (walk_loop_spec hp hT hsel
    (fun v hv => ⟨(hE v hv).1.trans hen, (hE v hv).2⟩) hL h0 hv hd hroom 0#usize
    ⟨h, Grows.refl r w b, by simp, fun i e hi => absurd hi (by simp), by simp, by simp, by simp,
      rfl⟩) ?_
  rintro ⟨res,w1,b1,⟨⟩⟩ ⟨eq,hq⟩
  refine ⟨eq,?_⟩
  dsimp only at hq ⊢
  refine ⟨hq.inv, hq.grows, ?_, by have := hq.nodes; omega,
    by have := hq.edges; omega, by have := hq.pats; omega,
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
  b.nodes.val ≤ heapRoom + 3 * (Usize.max / 32) ∧
  b.edges.val.length ≤ heapRoom + 3 * (Usize.max / 32) ∧
  b.pats.val.length ≤ heapRoom + 3 * (Usize.max / 32)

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
    eval.query.graph.SiteWalk.try_run_loop Lemma_irEvalQueryGraphEdgeBuffer (Lemma_irPlanTypingSlot _) w ctx.program ctx.annotations ctx.tables ctx.request b ()
      ⦃ q => match q.1 with
        | .Ok _ => WInv E L ends r sel b0 q.2.1 q.2.2.1 ∧ q.2.1.stack.val = [] ∧
            Cover E L sel r q.2.1 q.2.2.1 ∧ (Bounded q.2.2.1 ∨ q.2.2.1 = b) ∧
            Paid en w q.2.1 b q.2.2.1
        | .Err s => s = .Index ∧ heapRoom <
            max b.nodes.val (max b.edges.val.length b.pats.val.length) + 3 * en * (E.val.length + 1) ⦄ := by
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  unfold eval.query.graph.SiteWalk.try_run_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.graph.SiteWalk × eval.query.graph.GraphBuilder × Unit) =>
      q.1.stack.val.length + 2 * (E.val.length - q.1.at.entries.val.length))
    (inv := fun q => WInv E L ends r sel b0 q.1 q.2.1 ∧ Cover E L sel r q.1 q.2.1 ∧
      (Bounded q.2.1 ∨ q.2.1 = b) ∧ Paid en w q.1 b q.2.1)
  · rintro ⟨w', b', ⟨⟩⟩ ⟨hI, hc, hbd, hpd⟩
    dsimp only at hI hc hbd hpd ⊢
    have hmax := hpd.max_le h.stack_len hI.at_le
    unfold eval.query.graph.SiteWalk.try_run_loop.body
    unfold alloc.vec.Vec.is_empty
    rw [bind_ok]
    by_cases hemp : w'.stack.length = 0
    · simp only [hemp, decide_true, ↓reduceIte, spec_ok]
      have hnil : w'.stack.val = [] := List.eq_nil_of_length_eq_zero hemp
      exact ⟨hI, hnil, hc, hbd, hpd⟩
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
                (meas_builtin_clone _ _))
            rw [hst1, bind_ok]
            have hst1v' : st1.val = w'.stack.val.take (w'.stack.val.length - 1) := by
              rw [hst1v, hiv']
              simp [List.resize, Nat.sub_eq_zero_of_le (show w'.stack.val.length - 1 ≤ w'.stack.val.length by omega)]
            have hIp := hI.pop hst1v'
            have hdU : NodeOf r (AtR w'.at) dU.val xU.val :=
              hI.stack_node (dU, xU) (by rw [hsplit]; simp)
            refine spec_bind (walk_spec hp hT hsel hen hE hL h0 hr hIp hdU ⟨hr1, hr2, hr3⟩) ?_
            rintro ⟨r2,w2,b2,⟨⟩⟩ ⟨eq,hI2, hg2, hdone2, hn2, he2, hp2, hbal2⟩
            simp only at hI2 hg2 hdone2 hn2 he2 hp2 hbal2
            change r2 = .Ok () at eq
            subst r2
            simp only [uncurry,bind_ok,spec_ok]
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
    eval.query.graph.SiteWalk.try_run Lemma_irEvalQueryGraphEdgeBuffer (Lemma_irPlanTypingSlot _) w ctx b () ⦃ q => match q.1 with
        | .Ok _ => WInv E L ends r sel b0 q.2.1 q.2.2.1 ∧ q.2.1.stack.val = [] ∧
            Cover E L sel r q.2.1 q.2.2.1 ∧ (Bounded q.2.2.1 ∨ q.2.2.1 = b) ∧
            Paid en w q.2.1 b q.2.2.1
        | .Err s => s = .Index ∧ heapRoom <
            max b.nodes.val (max b.edges.val.length b.pats.val.length) + 3 * en * (E.val.length + 1) ⦄ := by
  exact run_loop_spec hp hT hsel hen hE hL h0 hr h hc

end Run
end Lemma.Link.QueryGraph
