module
public import Proofs.Room.U5SiteEdges

/-! The loops of `graph::site_edges` and `site_edges_spec`: the edges are `EdgesRep`, and their
number is at most the entries of the table of applications and the members of the program. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.RoomSpan Lemma.Link.HeapSpec Lemma.Ir.Hnf

/-- The number of edges. -/
def edgeCount (out : List (alloc.vec.Vec (eval.heap.Seg × Usize))) : Nat :=
  (out.map fun v => v.val.length).sum

/-- The first loop: an empty list of edges for each definition. -/
theorem site_edges_loop0_spec (n : Usize)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (d : Usize)
    (hd : d.val ≤ n.val) (hout : out.val.length = d.val) (he : ∀ v ∈ out.val, v.val = []) :
    eval.query.graph.site_edges_loop0 n out d ⦃ out' =>
      out'.val.length = n.val ∧ ∀ v ∈ out'.val, v.val = [] ⦄ := by
  unfold eval.query.graph.site_edges_loop0 eval.query.graph.site_edges_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length = q.2.val ∧ ∀ v ∈ q.1.val, v.val = [])
  · rintro ⟨o, k⟩ ⟨hk, hol, hoe⟩
    dsimp only at hk hol hoe ⊢
    by_cases hkn : k.val < n.val
    · have hkn' : k < n := by scalar_tac
      simp only [hkn', ↓reduceIte]
      step with alloc.vec.Vec.push_spec o _ (by scalar_tac) as ⟨o1, ho1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, by rw [ho1, hk1]; simp [hol], ?_, by omega⟩
      intro v hv
      rw [ho1] at hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hoe v hv
      · simp only [List.mem_singleton] at hv
        rw [hv]; rfl
    · have hkn' : ¬ k < n := by scalar_tac
      simp only [hkn', ↓reduceIte, spec_ok]
      exact ⟨by omega, hoe⟩
  · exact ⟨hd, hout, he⟩

theorem edgeCount_empty (out : List (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (he : ∀ v ∈ out, v.val = []) : edgeCount out = 0 := by
  unfold edgeCount
  induction out with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun v hv => he v (List.mem_cons_of_mem _ hv)), he a (List.mem_cons_self)]
    rfl

/-- The second loop: the edges of the applications. -/
theorem site_edges_loop1_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hA : AppAgree ctx P A) (n : Usize) (hn : n.val = P.definitions.length)
    (hroom : ctx.tables.application_of.entries.val.length < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (i1 : Usize)
    (hi : i1.val ≤ ctx.tables.application_of.entries.val.length)
    (hinv : EInv P A ctx.tables.application_of.entries.val out.val i1.val (fun _ => 0))
    (hcount : edgeCount out.val ≤ i1.val) :
    eval.query.graph.site_edges_loop1 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request n out i1 ⦃ out' =>
      EInv P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (fun _ => 0) ∧
      edgeCount out'.val ≤ ctx.tables.application_of.entries.val.length ⦄ := by
  unfold eval.query.graph.site_edges_loop1 eval.query.graph.site_edges_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      ctx.tables.application_of.entries.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ctx.tables.application_of.entries.val.length ∧
      EInv P A ctx.tables.application_of.entries.val q.1.val q.2.val (fun _ => 0) ∧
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
          refine einv_apps_succ hI fun e he v hv l f args ha => ?_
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
          have hx : EdgeOk P A kd.val (eval.heap.Seg.Application kn, f) :=
            Or.inl ⟨kn, rfl, l0, args0, ha0⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hk1, alloc.vec.Vec.set_val_eq]
            refine einv_apps_succ (einv_push hI hv hv5 hx) fun e he w hw l f' args ha => ?_
            rw [hke] at he
            obtain rfl := Option.some.inj he
            rw [hkey] at ha hw
            dsimp only at ha hw
            rw [ha0] at ha
            simp only [Option.some.injEq, Prod.mk.injEq, Expr.apply.injEq] at ha
            have hkdl : kd.val < o.val.length := (List.getElem?_eq_some_iff.mp hv).1
            rw [List.getElem?_set_self hkdl] at hw
            obtain rfl := Option.some.inj hw
            exact ⟨(eval.heap.Seg.Application kn, f), by rw [hv5]; simp, ha.2.1⟩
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
        refine einv_apps_succ hI fun e he v hv l f args ha => ?_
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

/-- The members done while the loop of the rows runs at the member `i` of the definition `d`. -/
def rowsAt (P : Program) (d i : Nat) (d' : Nat) : Nat :=
  if d' < d then memLen P d' else if d' = d then i else 0

theorem rowsAt_succ (P : Program) (d i : Nat) :
    Function.update (rowsAt P d i) d (rowsAt P d i d + 1) = rowsAt P d (i + 1) := by
  funext d'
  unfold rowsAt
  by_cases h : d' = d
  · subst h; simp
  · rw [Function.update_of_ne h]
    simp [h]

theorem rowsAt_next (P : Program) (d : Nat) : rowsAt P d (memLen P d) = rowsAt P (d + 1) 0 := by
  funext d'
  unfold rowsAt
  by_cases h1 : d' < d
  · simp [h1, show d' < d + 1 by omega]
  · by_cases h2 : d' = d
    · subst h2; simp
    · simp [h1, h2, show ¬ d' < d + 1 by omega]

/-- A row edge is a site edge. -/
theorem edgeOk_row {P : Program} {A : Annotations} {d : Nat} {D : Definition}
    (hD : P.definitions[d]? = some D) {i : Nat} {lab : Usize} {f : Usize}
    {m : MemberDecl} (hm : D.members[i]? = some m) (hl : lab.val = m.label)
    (h : RowEdgeAt D i f.val) : EdgeOk P A d (eval.heap.Seg.Label lab, f) := by
  obtain ⟨m', hm', hidx, hg, ht⟩ := h
  have hmm : m' = m := by rw [hm] at hm'; exact (Option.some.inj hm').symm
  subst hmm
  refine Or.inr ⟨lab, D, m', rfl, hD, ?_, hg, ht⟩
  rw [hl]
  exact (find?_iff_findIdx? _ D.members m').mpr ⟨i, hidx, hm⟩

/-- The loop over the members of a definition: the edges of its rows. -/
theorem site_edges_loop2_loop0_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (d : Usize) (hd : d.val < P.definitions.length) (base : Nat)
    (hbase : base + memLen P d.val < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (i1 : Usize)
    (hi : i1.val ≤ memLen P d.val)
    (hinv : EInv P A ctx.tables.application_of.entries.val out.val
      ctx.tables.application_of.entries.val.length (rowsAt P d.val i1.val))
    (hcount : edgeCount out.val ≤ base + i1.val) :
    eval.query.graph.site_edges_loop2_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request out d i1 ⦃ out' =>
      EInv P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (rowsAt P (d.val + 1) 0) ∧
      edgeCount out'.val ≤ base + memLen P d.val ⦄ := by
  obtain ⟨rd, D, hrd, hD, hdr⟩ := def_at ctx.program P hprog d.val hd
  have hlen : rd.members.val.length = memLen P d.val := by
    unfold memLen; rw [hD]; simpa using hdr.1.length_eq
  unfold eval.query.graph.site_edges_loop2_loop0 eval.query.graph.site_edges_loop2_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      memLen P d.val - q.2.val)
    (inv := fun q => q.2.val ≤ memLen P d.val ∧
      EInv P A ctx.tables.application_of.entries.val q.1.val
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
        refine einv_rows_succ hI d.val fun D' v hD' hv f hf => ?_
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
        have hx : EdgeOk P A d.val (eval.heap.Seg.Label rm.label, fu) :=
          edgeOk_row hD hm hmrep.1.1 hre
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hk1, alloc.vec.Vec.set_val_eq, ← rowsAt_succ]
          refine einv_rows_succ (einv_push hI hv hv5 hx) d.val fun D' w hD' hw f hf => ?_
          rw [hD] at hD'
          obtain rfl := Option.some.inj hD'
          rw [hrk] at hf
          have hdl : d.val < o.val.length := (List.getElem?_eq_some_iff.mp hv).1
          rw [List.getElem?_set_self hdl] at hw
          obtain rfl := Option.some.inj hw
          obtain ⟨mm, hmm, -, -, hty⟩ := hf
          obtain ⟨mm', hmm', -, -, hty'⟩ := hre
          rw [hmm] at hmm'
          obtain rfl := Option.some.inj hmm'
          refine ⟨(eval.heap.Seg.Label rm.label, fu), by rw [hv5]; simp, ?_⟩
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

/-- The members of the first `d` definitions. -/
def memBefore (P : Program) (d : Nat) : Nat :=
  ((P.definitions.take d).map fun D => D.members.length).sum

/-- The loop over the definitions: the edges of the rows. -/
theorem site_edges_loop2_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (n : Usize) (hn : n.val = P.definitions.length)
    (hroom : ctx.tables.application_of.entries.val.length +
      memBefore P P.definitions.length < Usize.max)
    (out : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (d : Usize)
    (hd : d.val ≤ P.definitions.length)
    (hinv : EInv P A ctx.tables.application_of.entries.val out.val
      ctx.tables.application_of.entries.val.length (rowsAt P d.val 0))
    (hcount : edgeCount out.val ≤ ctx.tables.application_of.entries.val.length + memBefore P d.val) :
    eval.query.graph.site_edges_loop2 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots
      ctx.tables.applications ctx.tables.member_anns ctx.tables.unit_ranks
      ctx.request n out d ⦃ out' =>
      EInv P A ctx.tables.application_of.entries.val out'.val
        ctx.tables.application_of.entries.val.length (rowsAt P P.definitions.length 0) ∧
      edgeCount out'.val ≤ ctx.tables.application_of.entries.val.length +
        memBefore P P.definitions.length ⦄ := by
  unfold eval.query.graph.site_edges_loop2 eval.query.graph.site_edges_loop2.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)) × Usize) =>
      P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      EInv P A ctx.tables.application_of.entries.val q.1.val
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
      step with site_edges_loop2_loop0_spec ctx P A hT hprog k hkn
        (ctx.tables.application_of.entries.val.length + memBefore P k.val) (by omega) o 0#usize
        (by simp) (by simpa using hI) (by simpa using hc) as ⟨o1, hI1, hc1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, by rw [hk1]; exact hI1, by rw [hk1, hsucc]; omega, by omega⟩
    · have hkn' : ¬ k < n := by scalar_tac
      simp only [hkn', ↓reduceIte, spec_ok]
      have : k.val = P.definitions.length := by omega
      rw [this] at hI hc
      exact ⟨hI, hc⟩
  · exact ⟨hd, hinv, hcount⟩

/-- `rowsAt` past the last definition counts every member. -/
theorem rowsAt_all (P : Program) : rowsAt P P.definitions.length 0 = memLen P := by
  funext d'
  unfold rowsAt memLen
  by_cases h : d' < P.definitions.length
  · simp [h]
  · rw [List.getElem?_eq_none (by omega)]
    simp [h]

/-- **`site_edges`**: for every definition, its edges are site edges, every site edge of the Lean
(`Hnf.SiteEdge`) has one to the same definition, and the edges are no more than the entries of the
table of applications and the members. -/
theorem site_edges_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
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
        memBefore P P.definitions.length ⦄ := by
  have hlen : ctx.program.definitions.val.length = P.definitions.length := hprog.1.length_eq
  unfold eval.query.graph.site_edges
  have hn : (alloc.vec.Vec.len ctx.program.definitions).val = P.definitions.length := by
    rw [alloc.vec.Vec.len_val]; exact hlen
  step with site_edges_loop0_spec (alloc.vec.Vec.len ctx.program.definitions)
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp) as ⟨o0, hl0, he0⟩
  have hI0 : EInv P A ctx.tables.application_of.entries.val o0.val 0 (fun _ => 0) := by
    refine ⟨by rw [hl0, hn], fun d v hv => ?_⟩
    have := he0 v (List.mem_of_getElem? hv)
    refine ⟨fun x hx => (by rw [this] at hx; simp at hx), fun k hk => absurd hk (by omega),
      fun D _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  step with site_edges_loop1_spec ctx P A hA _ hn (by omega) o0 0#usize (by simp) hI0
    (by simp [edgeCount_empty _ he0]) as ⟨o1, hI1, hc1⟩
  have hr0 : (fun _ : Nat => 0) = rowsAt P 0 0 := by
    funext d'; unfold rowsAt; simp
  rw [hr0] at hI1
  step with site_edges_loop2_spec ctx P A hT hprog _ hn hroom o1 0#usize (by simp) hI1
    (by simp [memBefore]; exact hc1) as ⟨o2, hI2, hc2⟩
  rw [rowsAt_all] at hI2
  obtain ⟨hl2, hall⟩ := hI2
  refine ⟨hl2, fun d v hv => (hall d v hv).1, fun d f he => ?_, by omega, hc2⟩
  rcases he with ⟨nm, l, args, ha⟩ | ⟨D, l, m, hD, hm, hg, ht⟩
  · obtain ⟨e, he, hed, hen⟩ := hA.entry d nm l _ ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hdl : d < o2.val.length := by
      rw [hl2]
      exact (List.getElem?_eq_some_iff.mp (show P.definitions[d]? = _ from
        (Option.isSome_iff_exists.mp (by
          obtain ⟨⟨D, hD⟩, -⟩ := Program.application_apply (P := P) (A := A) (d := d) (n := nm) ha
          rw [hD]; rfl)).choose_spec)).1
    refine ⟨o2.val[d], List.getElem?_eq_getElem hdl, ?_⟩
    rw [← hen] at ha
    exact (hall d _ (List.getElem?_eq_getElem hdl)).2.1 k hk _ (List.getElem?_eq_getElem hk) hed
      l f args ha
  · obtain ⟨i, hidx, hmi⟩ := (find?_iff_findIdx? _ D.members m).mp hm
    have hl : m.label = l := by simpa using List.find?_some hm
    have hil : i < D.members.length := (List.getElem?_eq_some_iff.mp hmi).1
    have hdl : d < o2.val.length := by rw [hl2]; exact (List.getElem?_eq_some_iff.mp hD).1
    refine ⟨o2.val[d], List.getElem?_eq_getElem hdl, ?_⟩
    refine (hall d _ (List.getElem?_eq_getElem hdl)).2.2 D hD i
      (by unfold memLen; rw [hD]; simpa using hil) f ⟨m, hmi, ?_, hg, ht⟩
    rw [hl]; exact hidx

end Lemma.Link.RoomUnit
