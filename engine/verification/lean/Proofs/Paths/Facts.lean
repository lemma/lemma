module
public import Proofs.Paths.Run
public import Proofs.Plan.RowArguments
public import Proofs.Paths.Above
public import Proofs.Encode.IntakeSealed
public import Specification.Link.Steps

/-! The facts of paths (`paths::Paths`): what the facts of a path say of its key (`FactsRep`), what
the facts held say (`PathsInv`), and the functions that read them: `known`, `sealed` and
`row_class`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Ir

/-- A run has one end. -/
theorem Run.det {P : Program} {ev : Evidence} {d q q' : Nat} {k : Key} (h : Run P ev d k q)
    (h' : Run P ev d k q') : q = q' :=
  (h.prefix h' (List.append_nil k).symm).nil_eq

end Lemma.Ir

namespace Lemma.Link.PathsSpec

open Lemma.Ir Lemma.Link Lemma.Link.Encode Lemma.Link.HeapSpec

/-! ## What the context gives -/

/-- `may_supply`: the member is a `given` of a type that a request can supply. -/
theorem may_supply_agree {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hca : CtxAgree ctx P A) (d l : Usize) :
    eval.intake.may_supply ctx d l ⦃ r => r = true ↔ ∃ D m, P.definitions[d.val]? = some D ∧
      D.member l.val = some m ∧ m.expr.IsGiven ∧ m.ty.Suppliable ⦄ := by
  unfold eval.intake.may_supply
  refine spec_bind (given_member hca.prog hca.tables d l) ?_
  intro o ho
  rcases hDl : P.definitions[d.val]? with _ | D
  · rw [hDl] at ho
    simp only at ho
    subst ho
    simp
  · rw [hDl] at ho
    simp only at ho
    rcases hmm : D.member l.val with _ | md
    · rw [hmm] at ho
      simp only at ho
      subst ho
      simp [hmm]
    · rw [hmm] at ho
      simp only at ho
      obtain ⟨m, rfl, hmr⟩ := ho
      simp only
      refine spec_bind (is_given_agree _ m md hmr) ?_
      intro b1 hb1
      by_cases hb1t : b1 = true
      · simp only [hb1t, ↓reduceIte]
        refine spec_mono (suppliable_agree m.ty md.ty hmr.2.1) ?_
        intro b2 hb2
        rw [hb2]
        constructor
        · intro h
          exact ⟨D, md, rfl, hmm, hb1.mp hb1t, h⟩
        · rintro ⟨D', m', hD, hm, -, hs⟩
          cases hD
          rw [hmm] at hm
          cases hm
          exact hs
      · simp only [hb1t, Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
        rintro ⟨D', m', hD, hm, hg, -⟩
        cases hD
        rw [hmm] at hm
        cases hm
        exact hb1t (hb1.mpr hg)

/-- `may_yet_be_given`: the member of the site is a `given` without a fallback. -/
theorem may_yet_be_given_agree {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hca : CtxAgree ctx P A) (site : Option Usize) (l : Usize) :
    eval.given.may_yet_be_given ctx site l ⦃ r => r = true ↔ ∃ d D m, site = some d ∧
      P.definitions[d.val]? = some D ∧ D.member l.val = some m ∧ m.expr = .given l.val none ⦄ := by
  unfold eval.given.may_yet_be_given
  cases site with
  | none => simp
  | some d =>
    simp only
    refine spec_bind (given_member hca.prog hca.tables d l) ?_
    intro o ho
    rcases hDl : P.definitions[d.val]? with _ | D
    · rw [hDl] at ho
      simp only at ho
      subst ho
      simp [hDl]
    · rw [hDl] at ho
      simp only at ho
      rcases hmm : D.member l.val with _ | md
      · rw [hmm] at ho
        simp only at ho
        subst ho
        simp [hDl, hmm]
      · rw [hmm] at ho
        simp only at ho
        obtain ⟨m, rfl, hmr⟩ := ho
        have hiff : (∃ d' D' m', some d = some d' ∧ P.definitions[d'.val]? = some D' ∧
            D'.member l.val = some m' ∧ m'.expr = .given l.val none) ↔
            md.expr = .given l.val none := by
          constructor
          · rintro ⟨d', D', m', hd, hD, hm, he⟩
            cases hd
            rw [hDl] at hD
            cases hD
            rw [hmm] at hm
            cases hm
            exact he
          · intro he
            exact ⟨d, D, md, rfl, hDl, hmm, he⟩
        rw [hiff]
        obtain ⟨_, _, _, hex, _⟩ := hmr
        generalize md.expr = ex at hex ⊢
        simp only
        have hlt : m.expr.val < ctx.program.exprs.nodes.val.length := by
          cases hex <;> rename_i hn <;> exact (List.getElem?_eq_some_iff.mp hn).1
        step as ⟨nd, hnd⟩
        have hnode : ctx.program.exprs.nodes.val[m.expr.val]? = some nd := by
          rw [List.getElem?_eq_getElem hlt, hnd]
        cases hex with
        | givenNone hn hl =>
          rw [hn] at hnode
          cases hnode
          simp only [spec_ok, decide_eq_true_eq, Expr.given.injEq, and_true]
          constructor
          · intro h; rw [← hl.1, h]
          · intro h; exact UScalar.eq_of_val_eq (by rw [hl.1]; exact h)
        | givenSome hn hl he =>
          rw [hn] at hnode
          cases hnode
          simp
        | _ =>
          rename_i hn
          rw [hn] at hnode
          cases hnode
          simp

/-- `row_made`: whether the request gives the row `j` of the list at a key, and none when it has
no value for the key. -/
theorem row_made_agree {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ctx : eval.context.Ctx} {c : Ctx} (hw : WfHeap nodes heap)
    (hr : RequestRep heap ctx.request c.req) {key : Usize} (j : Usize) {k : Key}
    (hk : PathRep heap key.val k) :
    eval.given.row_made ctx key j ⦃ r => match r with
      | none => c.req k = none
      | some b => c.req k ≠ none ∧
          (b = true ↔ ∃ n, c.req k = some (.rows n) ∧ 1 ≤ j.val ∧ j.val ≤ n) ⦄ := by
  unfold eval.given.row_made
  refine spec_bind (given_request_lookup hw hr hk) ?_
  intro o ho
  rcases ho with ⟨rfl, hnone⟩ | ⟨v, x, rfl, hx, hsome⟩
  · simpa using hnone
  · simp only
    have hne : c.req k ≠ none := by rw [hsome]; simp
    cases hx with
    | rows h hn =>
      rw [vec_index_ok h, bind_ok]
      simp only
      rename_i n nl
      by_cases h1 : 1#usize ≤ j
      · simp only [h1, ↓reduceIte, spec_ok]
        refine ⟨hne, ?_⟩
        rw [hsome]
        simp only [Option.some.injEq, ReqVal.rows.injEq, exists_eq_left', decide_eq_true_eq]
        have h1' : 1 ≤ j.val := by scalar_tac
        constructor
        · intro h; exact ⟨h1', by rw [← hn.1]; scalar_tac⟩
        · rintro ⟨-, h⟩; rw [← hn.1] at h; scalar_tac
      · simp only [h1, ↓reduceIte, spec_ok]
        refine ⟨hne, ?_⟩
        have h1' : ¬ 1 ≤ j.val := by scalar_tac
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro n _ h
        exact absurd h h1'
    | _ =>
      rename_i h
      rw [vec_index_ok h, bind_ok]
      simp only [spec_ok]
      refine ⟨hne, ?_⟩
      rw [hsome]
      simp

/-! ## The facts of a path -/

/-- What the facts of a path say of its key `k`: whether it holds the position `0`, whether it is
at or below the position `0` of the root, the definition of the instance site at the key with
every position `0` made `1`, and how an amount that names it reads it. -/
structure FactsRep (c : Ctx) (heap : eval.heap.Heap) (f : eval.paths.PathFacts) (k : Key) :
    Prop where
  zero : f.zero = true ↔ Segment.position 0 ∈ k
  possible : f.possible = true ↔ ∃ rest, k = Segment.position 0 :: rest
  site : match f.site with
    | none => ∀ q, ¬ Run c.prog c.evidence c.prog.root (Key.one k) q
    | some d => Run c.prog c.evidence c.prog.root (Key.one k) d.val
  cls : ClassRep c heap f.class k

/-- What the functions of the facts read: a well formed heap, the context and the request. -/
structure PEnv (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) : Prop where
  hw : WfHeap nodes heap
  agree : CtxAgree ctx c.prog c.ann
  req : RequestRep heap ctx.request c.req

/-- The facts held are those of the paths `ps`, the empty path first: the facts of a path are those
of its key, the path above a path held is held, and every path held is a path of the heap. -/
structure PathsInv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (paths : eval.paths.Paths) (ps : List Usize) : Prop where
  root : paths.root = ctx.program.root
  ix : IxRep paths.index ps
  len : paths.facts.val.length = ps.length
  zero : ps ≠ [] → 0#usize ∈ ps
  facts : ∀ (i : Nat) (p : Usize) (f : eval.paths.PathFacts), ps[i]? = some p →
    paths.facts.val[i]? = some f → ∀ k, PathRep heap p.val k → FactsRep c heap f k
  closed : ∀ p ∈ ps, ∀ (before : Usize) (s : eval.heap.Seg),
    heap.cells.val[p.val]? = some (.PathPush before s) → before ∈ ps
  rep : ∀ p ∈ ps, ∃ k, PathRep heap p.val k

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
  {c : Ctx} {paths : eval.paths.Paths} {ps : List Usize}

/-- The facts of the empty path. -/
theorem empty_spec (E : PEnv nodes ctx heap c) (hroot : paths.root = ctx.program.root) :
    eval.paths.Paths.empty paths ⦃ f => FactsRep c heap f [] ⦄ := by
  unfold eval.paths.Paths.empty
  simp only [spec_ok]
  refine ⟨by simp, by simp, ?_, Ctx.PathMade.nil c⟩
  simp only [Key.one_nil]
  rw [hroot, E.agree.prog.2.2.1.1]
  exact .nil _

/-- The path above a path held, or above the empty path, is held or is the empty path. -/
theorem parent_held (E : PEnv nodes ctx heap c) (I : PathsInv ctx heap c paths ps) {p : Usize}
    (h : p ∈ ps ∨ p = 0#usize) (before : Usize) (s : eval.heap.Seg)
    (hc : heap.cells.val[p.val]? = some (.PathPush before s)) : before ∈ ps ∨ before = 0#usize := by
  rcases h with h | rfl
  · exact .inl (I.closed p h before s hc)
  · have := E.hw.1
    rw [show (0#usize : Usize).val = 0 from rfl] at hc
    rw [this] at hc
    cases hc

/-- `known` gives the facts of a path that is held, or of the empty path. -/
theorem known_spec (E : PEnv nodes ctx heap c) (I : PathsInv ctx heap c paths ps) (path : Usize)
    (k : Key) (hk : PathRep heap path.val k) (hin : path ∈ ps ∨ path = 0#usize) :
    eval.paths.Paths.known paths path ⦃ f => FactsRep c heap f k ⦄ := by
  unfold eval.paths.Paths.known
  by_cases h0 : path = 0#usize
  · simp only [h0, ↓reduceIte]
    subst h0
    have hk0 : k = [] := pathRep_zero E.hw.1 (by simpa using hk)
    subst hk0
    exact empty_spec E I.root
  · simp only [h0, ↓reduceIte]
    have hin' : path ∈ ps := hin.resolve_right h0
    refine spec_bind (ix_get I.ix path) ?_
    intro o ho
    cases o with
    | none => exact absurd hin' ho
    | some i =>
      simp only at ho ⊢
      have hi : i.val < paths.facts.val.length := by
        rw [I.len]; exact (List.getElem?_eq_some_iff.mp ho).1
      rw [vec_index_ok (List.getElem?_eq_getElem hi)]
      simp only [spec_ok]
      exact I.facts i.val path _ ho (List.getElem?_eq_getElem hi) k hk

/-! ## Sealed members -/

/-- A member bound by an application or by the owner of a recursive row.
The site check treats every unknown position as the first row. -/
def SealedOne (c : Ctx) (k : Key) (l : Nat) : Prop :=
  (∃ q d n o f args, k = q ++ [Segment.application n] ∧
    Run c.prog c.evidence c.prog.root (Key.one q) d ∧
    c.evidence.application d n = some (o, .apply f n args) ∧ l ∈ args.map Prod.fst) ∨
  (∃ q d list j, k = (q ++ [.label list]) ++ [.position j] ∧
    Run c.prog c.evidence c.prog.root (Key.one q) d ∧
    l ∈ (c.prog.rowArguments d list).map Prod.fst)

theorem row_binds_agree (self : eval.context.Ctx) (d list label : Usize)
    {P : Program} {A : Annotations} (h : CtxAgree self P A) :
    self.row_binds d list label ⦃ r => r = true ↔
      label.val ∈ (P.rowArguments d.val list.val).map Prod.fst ⦄ := by
  unfold eval.context.Ctx.row_binds Program.rowArguments
  refine spec_bind (given_member h.prog h.tables d list) ?_
  intro o ho
  cases hd : P.definitions[d.val]? with
  | none => simp [hd] at ho ⊢; subst o; simp
  | some D =>
    cases hm : D.member list.val with
    | none => simp [hd,hm] at ho ⊢; subst o; simp
    | some m =>
      rw [hd] at ho
      simp only [hm] at ho
      obtain ⟨rm,rfl,rep⟩ := ho
      have len : rm.row_arguments.len.val = m.rowArguments.length := by
        simpa using rep.2.2.2.2.length_eq
      refine spec_mono (binds_before_spec rep.2.2.2.2 label rm.row_arguments.len len.le) ?_
      intro r hr
      simpa [len,hm] using hr

private theorem snoc_eq {p q : Key} {a b : Segment} :
    p ++ [a] = q ++ [b] ↔ p = q ∧ a = b := by
  constructor
  · intro h
    obtain ⟨rfl,he⟩ := List.append_inj' h rfl
    exact ⟨rfl,by simpa using he⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem site_eq_run (c : Ctx) (q : Key) (d : Nat) :
    c.evidence.site q = some d ↔ Run c.prog c.evidence c.prog.root q d :=
  (Evidence.ofPlan_sitesRight c.prog c.ann q d).trans site_iff_run

/-- A key without the position `0` is sealed as the evidence says. -/
theorem sealedOne_iff {k : Key} {l : Nat} (hz : Segment.position 0 ∉ k) :
    SealedOne c k l ↔ c.evidence.Sealed k l := by
  constructor
  · rintro (⟨q,d,n,o,f,args,rfl,hrun,hap,hl⟩ | ⟨q,d,list,j,rfl,hrun,hl⟩)
    · rw [Key.one_of_not_mem (fun h => hz (List.mem_append_left _ h))] at hrun
      exact .inl ⟨q,d,n,f,args,rfl,(site_eq_run c q d).mpr hrun,⟨o,hap⟩,hl⟩
    · have hq : Segment.position 0 ∉ q := fun h =>
        hz (List.mem_append_left _ (List.mem_append_left _ h))
      rw [Key.one_of_not_mem hq] at hrun
      exact .inr ⟨q,d,list,j,by simp,(site_eq_run c q d).mpr hrun,hl⟩
  · rintro (⟨q,d,n,f,args,rfl,hsite,⟨o,hap⟩,hl⟩ | ⟨q,d,list,j,rfl,hsite,hl⟩)
    · refine .inl ⟨q,d,n,o,f,args,rfl,?_,hap,hl⟩
      rw [Key.one_of_not_mem (fun h => hz (List.mem_append_left _ h))]
      exact (site_eq_run c q d).mp hsite
    · refine .inr ⟨q,d,list,j,by simp,?_,hl⟩
      rw [Key.one_of_not_mem (fun h => hz (List.mem_append_left _ h))]
      exact (site_eq_run c q d).mp hsite

/-- `Paths::sealed` of a path whose path above is held. -/
theorem sealed_spec (E : PEnv nodes ctx heap c) (I : PathsInv ctx heap c paths ps)
    (path l : Usize) (k : Key) (hk : PathRep heap path.val k)
    (hpar : ∀ (before : Usize) (s : eval.heap.Seg),
      heap.cells.val[path.val]? = some (.PathPush before s) → before ∈ ps ∨ before = 0#usize) :
    eval.paths.Paths.sealed paths ctx heap path l ⦃ r => r = true ↔ SealedOne c k l.val ⦄ := by
  unfold eval.paths.Paths.sealed
  cases hk with
  | nil hn =>
    rw [given_index_cell heap path _ hn, bind_ok]
    simp [SealedOne]
  | @push _ before s kp g hn hpp hs =>
    rw [given_index_cell heap path _ hn, bind_ok]
    have held := hpar before _ hn
    cases s with
    | Label l' =>
      cases g <;> simp [SegRep] at hs
      simp only [spec_ok,SealedOne,snoc_eq]
      simp
    | Position j =>
      cases g <;> simp [SegRep] at hs
      simp only
      cases hpp with
      | nil hz =>
        rw [given_index_cell heap before _ hz,bind_ok]
        simp only [spec_ok,SealedOne,snoc_eq]
        simp
      | @push _ owner u q tag cell pathrep link =>
        rw [given_index_cell heap before _ cell,bind_ok]
        cases u with
        | Label list =>
          have he : tag = Segment.label list.val := by
            cases tag <;> simp [SegRep,NatRep] at link ⊢; exact link.1.symm
          subst tag
          simp only
          refine spec_bind (known_spec E I owner q pathrep (parent_held E I held _ _ cell)) ?_
          intro f hf
          have site := hf.site
          rcases eq : f.site with _ | d
          · rw [eq] at site
            simp only [spec_ok,SealedOne,snoc_eq]
            simp [site]
          · rw [eq] at site
            simp only
            refine spec_mono (row_binds_agree ctx d list l E.agree) ?_
            intro r hr
            simp only [hr,SealedOne,snoc_eq]
            simp
            constructor
            · exact fun h => ⟨d.val,site,h⟩
            · rintro ⟨k,run,h⟩
              obtain rfl := run.det site
              exact h
        | Position _ | Application _ =>
          cases tag <;> simp [SegRep] at link
          simp only [spec_ok,SealedOne,snoc_eq]; simp
    | Application n =>
      have hg : g = Segment.application n.val := by
        revert hs; cases g <;> simp [SegRep, NatRep]; intro h _; exact h.symm
      subst hg
      have noRow : ¬ ∃ q d list j, kp ++ [Segment.application n.val] =
          (q ++ [.label list]) ++ [.position j] ∧
          Run c.prog c.evidence c.prog.root (Key.one q) d ∧
          l.val ∈ (c.prog.rowArguments d list).map Prod.fst := by
        simp only [snoc_eq]; simp
      simp only [SealedOne,noRow,or_false]
      refine spec_bind (known_spec E I before kp hpp (hpar before _ hn)) ?_
      intro fb hfb
      have hsite := hfb.site
      rcases hfs : fb.site with _ | d
      · rw [hfs] at hsite
        simp only [spec_ok]
        refine ⟨fun h => by simp at h, ?_⟩
        rintro ⟨q, d, n', o, f, args, h, hrun, _⟩
        obtain ⟨rfl, -⟩ := List.append_inj' h rfl
        exact (hsite d hrun).elim
      · rw [hfs] at hsite
        simp only
        refine spec_mono (application_binds_agree ctx d n l E.agree) ?_
        intro r hr
        rw [hr]
        constructor
        · rintro ⟨o, f, args, hap, hl⟩
          exact ⟨kp, d.val, n.val, o, f, args, rfl, hsite, hap, hl⟩
        · rintro ⟨q, d', n', o, f, args, h, hrun, hap, hl⟩
          obtain ⟨rfl, hn'⟩ := List.append_inj' h rfl
          simp only [List.cons.injEq, Segment.application.injEq, and_true] at hn'
          subst hn'
          obtain rfl := hrun.det hsite
          exact ⟨o, f, args, hap, hl⟩

/-! ## The class of a row -/

/-- `row_class`: how a path is read that ends in the row `j` of the list of the member `l` at the
path `owner`, whose rows above the request makes. -/
theorem row_class_spec (E : PEnv nodes ctx heap c) (I : PathsInv ctx heap c paths ps)
    (owner l key j : Usize) (q' : Key) (ho : PathRep heap owner.val q')
    (hown : owner ∈ ps ∨ owner = 0#usize)
    (hkey : PathRep heap key.val (q' ++ [.label l.val]))
    (hl : NatRep l l.val) (hmade : c.PathMade (q' ++ [.label l.val])) :
    eval.paths.Paths.row_class paths ctx heap owner l key j ⦃ r =>
      ClassRep c heap r (q' ++ [.label l.val, .position j.val]) ⦄ := by
  unfold eval.paths.Paths.row_class
  refine spec_bind (row_made_agree E.hw E.req j hkey) ?_
  intro o hro
  cases o with
  | some b =>
    simp only at hro ⊢
    obtain ⟨hne, hb⟩ := hro
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte, spec_ok]
      exact Ctx.pathMade_snoc_row.mpr ⟨hmade.prefix, hb.mp hbt⟩
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
      rintro (h | h)
      · exact hbt (hb.mpr (Ctx.pathMade_snoc_row.mp h).2)
      · exact Ctx.not_pending_row hmade hne h
  | none =>
    simp only at hro ⊢
    have hnotmade : ¬ c.PathMade (q' ++ [.label l.val, .position j.val]) := by
      intro h
      obtain ⟨n, hn, -⟩ := (Ctx.pathMade_snoc_row.mp h).2
      rw [hro] at hn
      cases hn
    refine spec_bind (known_spec E I owner q' ho hown) ?_
    intro o1 ho1
    by_cases hz : o1.zero = true
    · simp only [hz, ↓reduceIte, bind_ok]
      refine spec_bind (may_yet_be_given_agree E.agree none l) ?_
      intro b hb
      have hbf : b = false := by
        cases b with
        | false => rfl
        | true => obtain ⟨d, D, m, hd, -⟩ := hb.mp rfl; cases hd
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rintro (h | h)
      · exact hnotmade h
      · obtain ⟨-, d, D, m, hsite, -⟩ := (Ctx.pathPending_row hmade).mp h
        exact ((site_eq_run c q' d).mp hsite).not_zero (ho1.zero.mp hz)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, bind_ok]
      have hq0 : Segment.position 0 ∉ q' := fun h => hz (ho1.zero.mpr h)
      have hone : Key.one q' = q' := Key.one_of_not_mem hq0
      have hsite := ho1.site
      rw [hone] at hsite
      refine spec_bind (may_yet_be_given_agree E.agree o1.site l) ?_
      intro b hb
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        obtain ⟨d, D, m, hd, hD, hm, hexpr⟩ := hb.mp hbt
        rw [hd] at hsite
        simp only at hsite
        refine spec_bind (sealed_spec E I owner l q' ho (parent_held E I hown)) ?_
        intro b1 hb1
        rw [sealedOne_iff hq0] at hb1
        by_cases hb1t : b1 = true
        · simp only [hb1t, ↓reduceIte, spec_ok]
          rintro (h | h)
          · exact hnotmade h
          · obtain ⟨-, d', D', m', -, -, -, -, hns⟩ := (Ctx.pathPending_row hmade).mp h
            exact hns (hb1.mp hb1t)
        · simp only [hb1t, Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨q', l.val, j.val, [], ho, hl, by simp, hmade.prefix, hro, ?_⟩
          have := (Ctx.pathPending_row (j := j.val) hmade).mpr
            ⟨hro, d.val, D, m, (site_eq_run c q' d.val).mpr hsite, hD, hm, hexpr,
              fun hs => hb1t (hb1.mpr hs)⟩
          simpa using this
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
        rintro (h | h)
        · exact hnotmade h
        · obtain ⟨-, d', D', m', hs', hD', hm', hexpr', -⟩ := (Ctx.pathPending_row hmade).mp h
          have hrun := (site_eq_run c q' d').mp hs'
          rcases hfs : o1.site with _ | d
          · rw [hfs] at hsite
            exact hsite d' hrun
          · rw [hfs] at hsite
            simp only at hsite
            obtain rfl := hrun.det hsite
            exact hbt (hb.mpr ⟨d, D', m', hfs, hD', hm', hexpr'⟩)

end Lemma.Link.PathsSpec
