module
public import Proofs.Sites.U6SiteEdgesLoops

/-! `graph::site_edges` with the parts of the edges. `site_edges_spec` (Room)
says that every site edge of the Lean has an edge of the Rust to the same definition; the site walk
of `known` reads the part of each edge too, so here: every application of a definition has an edge
with its name, and every `given` list of rows has an edge with its label (`site_edges_seg_spec`).
The loops are those of `site_edges_loop1_spec` and `site_edges_loop2_spec` with this invariant
(`ESeg`); the edges are then those of `site_edges_spec` (the function is the same). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.QueryGraphKnown

open Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.RoomSpan Lemma.Link.HeapSpec Lemma.Ir.Hnf
  Lemma.Link.RoomUnit

/-- The edges while `site_edges` runs, with their parts: the applications of the first `apps`
entries of the table have an edge with their name, and the first `rows d` members of each
definition `d` that make a row edge have an edge with their label. -/
def ESeg (P : Program) (A : Annotations) (entries : List eval.table.KeyEntry)
    (out : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (apps : Nat) (rows : Nat → Nat) : Prop :=
  out.length = P.definitions.length ∧ ∀ d v, out[d]? = some v →
    (∀ k < apps, ∀ e, entries[k]? = some e → e.key.1.val = d → ∀ l f args,
      (Evidence.ofPlan P A).application d e.key.2.1.val = some (l, .apply f e.key.2.1.val args) →
      ∃ x ∈ v.val, x.1 = .Application e.key.2.1 ∧ x.2.val = f) ∧
    ∀ D, P.definitions[d]? = some D → ∀ j < rows d, ∀ f, RowEdgeAt D j f →
      ∃ m, D.members[j]? = some m ∧ ∃ x ∈ v.val, (∃ lab : Usize, x.1 = .Label lab ∧ lab.val = m.label) ∧
        x.2.val = f

theorem eseg_push {P : Program} {A : Annotations} {entries : List eval.table.KeyEntry}
    {out : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {apps : Nat} {rows : Nat → Nat}
    (h : ESeg P A entries out apps rows) {d : Nat} {v v' : alloc.vec.Vec (eval.heap.Seg × Usize)}
    {x : eval.heap.Seg × Usize} (hv : out[d]? = some v) (hv' : v'.val = v.val ++ [x]) :
    ESeg P A entries (out.set d v') apps rows := by
  obtain ⟨hl, hall⟩ := h
  refine ⟨by rw [List.length_set]; exact hl, fun d' w hw => ?_⟩
  by_cases hd : d' = d
  · subst hd
    have hdl : d' < out.length := (List.getElem?_eq_some_iff.mp hv).1
    rw [List.getElem?_set_self hdl] at hw
    obtain rfl := Option.some.inj hw
    obtain ⟨h2, h3⟩ := hall d' v hv
    refine ⟨fun k hk e he hed l f args ha => ?_, fun D hD j hj f hf => ?_⟩
    · obtain ⟨y, hy, hyf⟩ := h2 k hk e he hed l f args ha
      exact ⟨y, by rw [hv']; exact List.mem_append_left _ hy, hyf⟩
    · obtain ⟨m, hm, y, hy, hyf⟩ := h3 D hD j hj f hf
      exact ⟨m, hm, y, by rw [hv']; exact List.mem_append_left _ hy, hyf⟩
  · rw [List.getElem?_set_ne (Ne.symm hd)] at hw
    exact hall d' w hw

theorem eseg_apps_succ {P : Program} {A : Annotations} {entries : List eval.table.KeyEntry}
    {out : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {apps : Nat} {rows : Nat → Nat}
    (h : ESeg P A entries out apps rows)
    (hnew : ∀ e, entries[apps]? = some e → ∀ v, out[e.key.1.val]? = some v → ∀ l f args,
      (Evidence.ofPlan P A).application e.key.1.val e.key.2.1.val =
        some (l, .apply f e.key.2.1.val args) →
      ∃ x ∈ v.val, x.1 = .Application e.key.2.1 ∧ x.2.val = f) :
    ESeg P A entries out (apps + 1) rows := by
  obtain ⟨hl, hall⟩ := h
  refine ⟨hl, fun d v hv => ?_⟩
  obtain ⟨h2, h3⟩ := hall d v hv
  refine ⟨fun k hk e he hed l f args ha => ?_, h3⟩
  by_cases hka : k < apps
  · exact h2 k hka e he hed l f args ha
  · have : k = apps := by omega
    subst this
    subst hed
    exact hnew e he v hv l f args ha

theorem eseg_rows_succ {P : Program} {A : Annotations} {entries : List eval.table.KeyEntry}
    {out : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {apps : Nat} {rows : Nat → Nat}
    (h : ESeg P A entries out apps rows) (d : Nat)
    (hnew : ∀ D v, P.definitions[d]? = some D → out[d]? = some v → ∀ f,
      RowEdgeAt D (rows d) f → ∃ m, D.members[rows d]? = some m ∧ ∃ x ∈ v.val,
        (∃ lab : Usize, x.1 = .Label lab ∧ lab.val = m.label) ∧ x.2.val = f) :
    ESeg P A entries out apps (Function.update rows d (rows d + 1)) := by
  obtain ⟨hl, hall⟩ := h
  refine ⟨hl, fun d' v hv => ?_⟩
  obtain ⟨h2, h3⟩ := hall d' v hv
  refine ⟨h2, fun D hD j hj f hf => ?_⟩
  by_cases hd : d' = d
  · subst hd
    rw [Function.update_self] at hj
    by_cases hjr : j < rows d'
    · exact h3 D hD j hjr f hf
    · have : j = rows d' := by omega
      subst this
      exact hnew D v hD hv f hf
  · rw [Function.update_of_ne hd] at hj
    exact h3 D hD j hj f hf

/-- The second loop: the edges of the applications, with their names. -/
theorem seg_loop1_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hA : AppAgree ctx P A) (n : Usize) (hn : n.val = P.definitions.length)
    (hroom : ctx.tables.application_of.entries.val.length < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (i1 : Usize)
    (hi : i1.val ≤ ctx.tables.application_of.entries.val.length)
    (hinv : ESeg P A ctx.tables.application_of.entries.val out.val i1.val (fun _ => 0))
    (hcount : edgeCount out.val ≤ i1.val) :
    eval.query.graph.fill_site_edges_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request out n ctx.tables.application_of.entries i1 ⦃ out' =>
      ESeg P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (fun _ => 0) ∧
      edgeCount out'.val ≤ ctx.tables.application_of.entries.val.length ⦄ := by
  unfold eval.query.graph.fill_site_edges_loop0 eval.query.graph.fill_site_edges_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      ctx.tables.application_of.entries.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ctx.tables.application_of.entries.val.length ∧
      ESeg P A ctx.tables.application_of.entries.val q.1.val q.2.val (fun _ => 0) ∧
      edgeCount q.1.val ≤ q.2.val)
  · rintro ⟨o, k⟩ ⟨hk, hI, hc⟩
    dsimp only at hk hI hc ⊢
    by_cases hkl : k.val < ctx.tables.application_of.entries.val.length
    · have hkl' : k < alloc.vec.Vec.len ctx.tables.application_of.entries :=
        (vec_len_lt _ k).mpr hkl
      simp only [hkl', ↓reduceIte]
      obtain ⟨ke, hke⟩ : ∃ ke, ctx.tables.application_of.entries.val[k.val]? = some ke :=
        ⟨_, List.getElem?_eq_getElem hkl⟩
      rw [vec_index_ok hke, bind_ok]
      rcases hkey : ke.key with ⟨kd, kn, kc⟩
      by_cases hdn : kd.val < n.val
      · have hdn' : kd < n := by scalar_tac
        simp only [uncurry_apply_pair]
        simp only [hdn', ↓reduceIte, Std.bind_assoc]
        refine spec_bind (hA.agree kd kn) ?_
        rintro o2 ⟨hnone, hsome⟩
        cases o2 with
        | none =>
          simp only [bind_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, by omega, by omega⟩
          rw [hk1]
          refine eseg_apps_succ hI fun e he v hv l f args ha => ?_
          rw [hke] at he
          obtain rfl := Option.some.inj he
          rw [hkey] at ha
          exact absurd ha (hnone rfl l _)
        | some f =>
          obtain ⟨l0, args0, ha0⟩ := hsome f rfl
          obtain ⟨v, hv⟩ : ∃ v, o.val[kd.val]? = some v :=
            ⟨_, List.getElem?_eq_getElem (by rw [hI.1]; omega)⟩
          simp only []
          rw [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut kd hv]
          simp only [bind_ok]
          have hvl : v.val.length < Usize.max := by
            have := le_sum_of_getElem? (fun v : alloc.vec.Vec (eval.heap.Seg × Usize) =>
              v.val.length) o.val kd.val v hv
            unfold edgeCount at hc
            omega
          step with alloc.vec.Vec.push_spec v _ hvl as ⟨v5, hv5⟩
          step as ⟨k1, hk1⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hk1, alloc.vec.Vec.set_val_eq]
            refine eseg_apps_succ (eseg_push hI hv hv5) fun e he w hw l f' args ha => ?_
            rw [hke] at he
            obtain rfl := Option.some.inj he
            rw [hkey] at ha hw ⊢
            dsimp only at ha hw ⊢
            rw [ha0] at ha
            simp only [Option.some.injEq, Prod.mk.injEq, Expr.apply.injEq] at ha
            have hkdl : kd.val < o.val.length := (List.getElem?_eq_some_iff.mp hv).1
            rw [List.getElem?_set_self hkdl] at hw
            obtain rfl := Option.some.inj hw
            exact ⟨(eval.heap.Seg.Application kn, f), by rw [hv5]; simp, rfl, ha.2.1⟩
          · rw [hk1, alloc.vec.Vec.set_val_eq]
            unfold edgeCount at hc ⊢
            rw [sum_set_succ (fun v : alloc.vec.Vec (eval.heap.Seg × Usize) => v.val.length)
              o.val kd.val v v5 hv (by rw [hv5]; simp)]
            omega
      · have hdn' : ¬ kd < n := by scalar_tac
        simp only [uncurry_apply_pair]
        simp only [hdn', ↓reduceIte, bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega, by omega⟩
        rw [hk1]
        refine eseg_apps_succ hI fun e he v hv l f args ha => ?_
        rw [hke] at he
        obtain rfl := Option.some.inj he
        rw [hkey] at hv
        have := (List.getElem?_eq_some_iff.mp hv).1
        rw [hI.1] at this
        exact absurd this (by dsimp only; omega)
    · have hkl' : ¬ k < alloc.vec.Vec.len ctx.tables.application_of.entries := by
        rw [vec_len_lt]; exact hkl
      simp only [hkl', ↓reduceIte, spec_ok]
      have : k.val = ctx.tables.application_of.entries.val.length := by omega
      rw [← this]
      exact ⟨hI, hc⟩
  · exact ⟨hi, hinv, hcount⟩

/-- The loop over the members of a definition: the edges of its rows, with their labels. -/
theorem seg_loop2_loop0_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (d : Usize) (hd : d.val < P.definitions.length) (base : Nat)
    (hbase : base + memLen P d.val < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (i1 : Usize)
    (hi : i1.val ≤ memLen P d.val)
    (hinv : ESeg P A ctx.tables.application_of.entries.val out.val
      ctx.tables.application_of.entries.val.length (rowsAt P d.val i1.val))
    (hcount : edgeCount out.val ≤ base + i1.val) :
    eval.query.graph.fill_site_edges_loop1_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request out d i1 ⦃ out' =>
      ESeg P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (rowsAt P (d.val + 1) 0) ∧
      edgeCount out'.val ≤ base + memLen P d.val ⦄ := by
  obtain ⟨rd, D, hrd, hD, hdr⟩ := def_at ctx.program P hprog d.val hd
  have hlen : rd.members.val.length = memLen P d.val := by
    unfold memLen; rw [hD]; simpa using hdr.1.length_eq
  unfold eval.query.graph.fill_site_edges_loop1_loop0 eval.query.graph.fill_site_edges_loop1_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      memLen P d.val - q.2.val)
    (inv := fun q => q.2.val ≤ memLen P d.val ∧
      ESeg P A ctx.tables.application_of.entries.val q.1.val
        ctx.tables.application_of.entries.val.length (rowsAt P d.val q.2.val) ∧
      edgeCount q.1.val ≤ base + q.2.val)
  · rintro ⟨o, k⟩ ⟨hk, hI, hc⟩
    dsimp only at hk hI hc ⊢
    rw [vec_index_ok hrd, bind_ok]
    by_cases hkl : k.val < memLen P d.val
    · have hkl' : k < alloc.vec.Vec.len rd.members := (vec_len_lt _ k).mpr (by omega)
      simp only [hkl', ↓reduceIte]
      obtain ⟨rm, hrm⟩ : ∃ rm, rd.members.val[k.val]? = some rm :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨m, hm, hmrep⟩ : ∃ m, D.members[k.val]? = some m ∧
          MemberRep ctx.program.exprs.nodes.val rm m := by
        have := Lemma.Link.Encode.forall₂_getElem?' hdr.1 k.val
        rw [hrm] at this
        cases hm : D.members[k.val]? with
        | none => rw [hm] at this; exact this.elim
        | some m => rw [hm] at this; exact ⟨m, rfl, this⟩
      have hrk : rowsAt P d.val k.val d.val = k.val := by simp [rowsAt]
      refine spec_bind (row_edge_spec hT d k hrd hdr hrm) ?_
      rintro o2 ⟨hnone, hsome⟩
      cases o2 with
      | none =>
        simp only [bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, by omega, by omega⟩
        rw [hk1, ← rowsAt_succ]
        refine eseg_rows_succ hI d.val fun D' v hD' hv f hf => ?_
        rw [hD] at hD'
        obtain rfl := Option.some.inj hD'
        rw [hrk] at hf
        exact absurd hf (hnone rfl f)
      | some x =>
        obtain ⟨s, fu⟩ := x
        obtain ⟨hs, hre⟩ := hsome s fu rfl
        subst hs
        obtain ⟨v, hv⟩ : ∃ v, o.val[d.val]? = some v :=
          ⟨_, List.getElem?_eq_getElem (by rw [hI.1]; omega)⟩
        simp only []
        rw [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut d hv]
        simp only [bind_ok]
        have hvl : v.val.length < Usize.max := by
          have := le_sum_of_getElem? (fun v : alloc.vec.Vec (eval.heap.Seg × Usize) =>
            v.val.length) o.val d.val v hv
          unfold edgeCount at hc
          omega
        step with alloc.vec.Vec.push_spec v _ hvl as ⟨v5, hv5⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hk1, alloc.vec.Vec.set_val_eq, ← rowsAt_succ]
          refine eseg_rows_succ (eseg_push hI hv hv5) d.val fun D' w hD' hw f hf => ?_
          rw [hD] at hD'
          obtain rfl := Option.some.inj hD'
          rw [hrk] at hf ⊢
          have hdl : d.val < o.val.length := (List.getElem?_eq_some_iff.mp hv).1
          rw [List.getElem?_set_self hdl] at hw
          obtain rfl := Option.some.inj hw
          obtain ⟨mm, hmm, -, -, hty⟩ := hf
          obtain ⟨mm', hmm', -, -, hty'⟩ := hre
          rw [hmm] at hmm'
          obtain rfl := Option.some.inj hmm'
          rw [hm] at hmm
          obtain rfl := Option.some.inj hmm
          refine ⟨m, hm, (eval.heap.Seg.Label rm.label, fu), by rw [hv5]; simp,
            ⟨rm.label, rfl, hmrep.1.1⟩, ?_⟩
          rcases hty with h1 | h1 <;> rcases hty' with h2 | h2 <;> rw [h1] at h2 <;>
            simp_all
        · rw [hk1, alloc.vec.Vec.set_val_eq]
          unfold edgeCount at hc ⊢
          rw [sum_set_succ (fun v : alloc.vec.Vec (eval.heap.Seg × Usize) => v.val.length)
            o.val d.val v v5 hv (by rw [hv5]; simp)]
          omega
    · have hkl' : ¬ k < alloc.vec.Vec.len rd.members := by
        rw [vec_len_lt]; omega
      simp only [hkl', ↓reduceIte, spec_ok]
      have : k.val = memLen P d.val := by omega
      rw [this, rowsAt_next] at hI
      exact ⟨hI, by omega⟩
  · exact ⟨hi, hinv, hcount⟩

/-- The loop over the definitions: the edges of the rows, with their labels. -/
theorem seg_loop2_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (n : Usize) (hn : n.val = P.definitions.length)
    (hroom : ctx.tables.application_of.entries.val.length +
      memBefore P P.definitions.length < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (d : Usize)
    (hd : d.val ≤ P.definitions.length)
    (hinv : ESeg P A ctx.tables.application_of.entries.val out.val
      ctx.tables.application_of.entries.val.length (rowsAt P d.val 0))
    (hcount : edgeCount out.val ≤ ctx.tables.application_of.entries.val.length + memBefore P d.val) :
    eval.query.graph.fill_site_edges_loop1 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request out n d ⦃ out' =>
      ESeg P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (rowsAt P P.definitions.length 0) ⦄ := by
  unfold eval.query.graph.fill_site_edges_loop1 eval.query.graph.fill_site_edges_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      ESeg P A ctx.tables.application_of.entries.val q.1.val
        ctx.tables.application_of.entries.val.length (rowsAt P q.2.val 0) ∧
      edgeCount q.1.val ≤ ctx.tables.application_of.entries.val.length + memBefore P q.2.val)
  · rintro ⟨o, k⟩ ⟨hk, hI, hc⟩
    dsimp only at hk hI hc ⊢
    by_cases hkn : k.val < P.definitions.length
    · have hkn' : k < n := by scalar_tac
      simp only [hkn', ↓reduceIte]
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[k.val]? = some D := ⟨_, List.getElem?_eq_getElem hkn⟩
      have hml : memLen P k.val = D.members.length := by unfold memLen; rw [hD]; rfl
      have hsucc : memBefore P (k.val + 1) = memBefore P k.val + memLen P k.val := by
        unfold memBefore; rw [sum_take_succ _ _ hD, hml]
      have hle : memBefore P (k.val + 1) ≤ memBefore P P.definitions.length := by
        unfold memBefore; rw [List.take_length]; exact sum_take_le _ _ _
      step with seg_loop2_loop0_spec ctx P A hT hprog k hkn
        (ctx.tables.application_of.entries.val.length + memBefore P k.val) (by omega) o 0#usize
        (by simp) (by simpa using hI) (by simpa using hc) as ⟨o1, hI1, hc1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, by rw [hk1]; exact hI1, by rw [hk1, hsucc]; omega, by omega⟩
    · have hkn' : ¬ k < n := by scalar_tac
      simp only [hkn', ↓reduceIte, spec_ok]
      have : k.val = P.definitions.length := by omega
      rw [this] at hI
      exact hI
  · exact ⟨hd, hinv, hcount⟩

/-- **`site_edges` with the parts of the edges**: the post of `site_edges_spec`, and every
application of a definition has an edge with its name, every `given` list of rows of a definition
an edge with its label. -/
theorem site_edges_seg_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (hA : AppAgree ctx P A)
    (hroom : ctx.tables.application_of.entries.val.length +
      memBefore P P.definitions.length < Usize.max) :
    eval.query.graph.site_edges ctx ⦃ out =>
      out.val.length = P.definitions.length ∧
      (∀ d v, out.val[d]? = some v → ∀ x ∈ v.val, EdgeOk P A d x) ∧
      (∀ d f, SiteEdge P A d f → ∃ v, out.val[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f) ∧
      edgeCount out.val < Usize.max ∧
      edgeCount out.val ≤ ctx.tables.application_of.entries.val.length +
        memBefore P P.definitions.length ∧
      (∀ d n l f args, (Evidence.ofPlan P A).application d n = some (l, .apply f n args) →
        ∃ v, out.val[d]? = some v ∧ ∃ x ∈ v.val, (∃ nm : Usize, x.1 = .Application nm ∧
          nm.val = n) ∧ x.2.val = f) ∧
      (∀ (d : Nat) (D : Definition) (l : Nat) (m : MemberDecl) (f : Nat),
        P.definitions[d]? = some D → D.member l = some m → m.expr.IsGiven →
        (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) →
        ∃ v, out.val[d]? = some v ∧ ∃ x ∈ v.val, (∃ lab : Usize, x.1 = .Label lab ∧
          lab.val = l) ∧ x.2.val = f) ⦄ := by
  obtain ⟨out0, he0, hpost⟩ := spec_imp_exists (site_edges_spec ctx P A hT hprog hA hroom)
  rw [he0, spec_ok]
  refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2, ?_⟩
  have hlen : ctx.program.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hn : (alloc.vec.Vec.len ctx.program.definitions).val = P.definitions.length := by
    rw [alloc.vec.Vec.len_val]; exact hlen
  have hS : eval.query.graph.site_edges ctx ⦃ out => ESeg P A ctx.tables.application_of.entries.val
      out.val ctx.tables.application_of.entries.val.length (rowsAt P P.definitions.length 0) ⦄ := by
    unfold eval.query.graph.site_edges eval.query.graph.fill_site_edges
    step with site_edges_loop0_spec (alloc.vec.Vec.len ctx.program.definitions)
      (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp) as ⟨o0, hl0, he0'⟩
    have hI0 : ESeg P A ctx.tables.application_of.entries.val o0.val 0 (fun _ => 0) := by
      refine ⟨by rw [hl0, hn], fun d v hv => ?_⟩
      exact ⟨fun k hk => absurd hk (by omega), fun D _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    step with seg_loop1_spec ctx P A hA _ hn (by omega) o0 0#usize (by simp) hI0
      (by simp [edgeCount_empty _ he0']) as ⟨o1, hI1, hc1⟩
    have hr0 : (fun _ : Nat => 0) = rowsAt P 0 0 := by
      funext d'; unfold rowsAt; simp
    rw [hr0] at hI1
    exact seg_loop2_spec ctx P A hT hprog _ hn hroom o1 0#usize (by simp) hI1
      (by simp [memBefore]; exact hc1)
  obtain ⟨out1, he1, hI⟩ := spec_imp_exists hS
  rw [he0] at he1
  have he1' : out0 = out1 := by simpa using he1
  subst he1'
  rw [rowsAt_all] at hI
  obtain ⟨hl2, hall⟩ := hI
  refine ⟨fun d nm l f args ha => ?_, fun d D l m f hD hm hg ht => ?_⟩
  · obtain ⟨e, he, hed, hen⟩ := hA.entry d nm l _ ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hdl : d < out0.val.length := by
      rw [hl2]
      obtain ⟨⟨D, hD⟩, -⟩ := Program.application_apply (P := P) (A := A) (d := d) (n := nm) ha
      exact (List.getElem?_eq_some_iff.mp hD).1
    refine ⟨out0.val[d], List.getElem?_eq_getElem hdl, ?_⟩
    rw [← hen] at ha
    obtain ⟨x, hx, h1, h2⟩ := (hall d _ (List.getElem?_eq_getElem hdl)).1 k hk _
      (List.getElem?_eq_getElem hk) hed l f args ha
    exact ⟨x, hx, ⟨_, h1, hen⟩, h2⟩
  · obtain ⟨i, hidx, hmi⟩ := (find?_iff_findIdx? _ D.members m).mp hm
    have hl : m.label = l := by simpa using List.find?_some hm
    have hil : i < D.members.length := (List.getElem?_eq_some_iff.mp hmi).1
    have hdl : d < out0.val.length := by rw [hl2]; exact (List.getElem?_eq_some_iff.mp hD).1
    refine ⟨out0.val[d], List.getElem?_eq_getElem hdl, ?_⟩
    obtain ⟨m', hm', x, hx, ⟨lab, h1, h2⟩, h3⟩ := (hall d _ (List.getElem?_eq_getElem hdl)).2 D hD i
      (by unfold memLen; rw [hD]; simpa using hil) f ⟨m, hmi, by rw [hl]; exact hidx, hg, ht⟩
    rw [hmi] at hm'
    obtain rfl := Option.some.inj hm'
    exact ⟨x, hx, ⟨lab, h1, by rw [h2, hl]⟩, h3⟩

end Lemma.Link.QueryGraphKnown
