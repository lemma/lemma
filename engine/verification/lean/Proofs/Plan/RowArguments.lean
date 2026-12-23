module
public import Proofs.Plan.PremisesDeclared
public import Proofs.Plan.PremisesGlue
public import Proofs.Plan.TypingRustMeasures
public import Proofs.Plan.TypesSame3
public import Proofs.Plan.RankingBase
public import Proofs.Plan.MeasuresBase

/-! A row argument names a unique ordinary child input and a typed owner
member. Equal ranks may follow only the immediate owner, and only at a
rank with no projection in the opposite direction. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

variable {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {roots index : Option eval.table.KeyTable}
    {es : Slice plan.occurrences.Occurrence} {D : Definition} {dl : Nat}

theorem row_rank_spec (hAll : AnnRepAll ra A)
    (root : ∀ t, roots = some t → KeyTableRep t (onTwo (memberAnnAt ra)))
    (d l : Usize) :
    plan.premises.row_rank ra roots d l ⦃ r => r.val = (A.member d.val l.val).rank ⦄ := by
  unfold plan.premises.row_rank
  cases roots with
  | none =>
    refine spec_bind (rk_member_ann hAll d l) ?_
    intro a ha
    obtain ⟨_,read,rank⟩ := ha.rank
    rw [read]; exact (spec_ok _).mpr rank
  | some t =>
    refine spec_bind (rk_root_annotation hAll (root t rfl) d l) ?_
    intro a ha
    obtain ⟨_,read,rank⟩ := ha.rank
    rw [read]; exact (spec_ok _).mpr rank

theorem binds_before_spec {m : ir.program.Member} {args : List (Nat × Nat)}
    (rep : List.Forall₂ (fun x y => NatRep x.1 y.1 ∧ NatRep x.2 y.2) m.row_arguments.val args)
    (target k : Usize) (size : k.val ≤ args.length) :
    m.binds_before target k ⦃ r => r = true ↔ target.val ∈ (args.take k.val).map Prod.fst ⦄ := by
  have scan := Meas.scan_any_spec (n := k.val) (by scalar_tac)
    (ir.program.Member.binds_before_loop.body m target k)
    (fun i => do
      let (x,_) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × Usize)) m.row_arguments i
      ok (x = target))
    (P := fun i => ∃ a, args[i]? = some a ∧ a.1 = target.val) ?_ ?_ false 0#usize (by simp)
  · refine spec_mono scan ?_
    intro b hb
    rw [hb]
    simp only [Bool.false_eq_true,false_or,List.mem_map]
    constructor
    · rintro ⟨j,_,hj,a,get,eq⟩
      exact ⟨a,List.mem_of_getElem? (i := j) (by rw [List.getElem?_take,ite_eq_left hj]; exact get),eq⟩
    · rintro ⟨a,mem,eq⟩
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
      rw [List.getElem?_take] at get
      split at get
      · exact ⟨i,by simp,by assumption,a,get,eq⟩
      · contradiction
  · intro found i hi
    have cmp : i < k ↔ i.val < k.val := by scalar_tac
    simp [ir.program.Member.binds_before_loop.body,cmp,Std.bind_assoc]
    split_ifs <;> try rfl
    congr 1
    funext p
    cases p; simp
  · intro i hi
    have lt : i.val < args.length := by omega
    obtain ⟨p,hp,rel⟩ := Lemma.Machine.scan_forall₂_get? rep _ _ (List.getElem?_eq_getElem lt)
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ hp]
    have eq : p.1 = target ↔ args[i.val].1 = target.val := by
      rw [← rel.1.1]
      exact ⟨by rintro rfl; rfl, UScalar.eq_of_val_eq⟩
    simp [eq,List.getElem?_eq_getElem lt,uncurry]

theorem descend_defs_spec (hAll : AnnRepAll ra A)
    (root : ∀ t, roots = some t → KeyTableRep t (onTwo (memberAnnAt ra)))
    {defs : alloc.vec.Vec Usize} {S : Finset Nat} (rep : SetRep defs S)
    (rank label : Usize) :
    plan.premises.descends_at_loop0_loop0 ra roots rank false label defs 0#usize
      ⦃ r => r = true ↔ ∃ d ∈ S, (A.member d label.val).rank = rank.val ⦄ := by
  have scan := Meas.scan_any_spec (n := defs.val.length) defs.property
    (plan.premises.descends_at_loop0_loop0.body ra roots rank label defs)
    (fun i => do
      let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) defs i
      let r ← plan.premises.row_rank ra roots x label
      ok (r = rank))
    (P := fun i => ∃ x, defs.val[i]? = some x ∧ (A.member x.val label.val).rank = rank.val)
    ?_ ?_ false 0#usize (by simp)
  · refine spec_mono scan ?_
    intro r hr
    rw [hr,rep.2.2]
    simp only [Bool.false_eq_true,false_or,List.mem_toFinset,ids,List.mem_map]
    constructor
    · rintro ⟨i,_,_,x,get,eq⟩
      exact ⟨x.val,⟨x,List.mem_of_getElem? get,rfl⟩,eq⟩
    · rintro ⟨_,⟨x,mem,rfl⟩,eq⟩
      obtain ⟨i,lt,get⟩ := List.getElem_of_mem mem
      exact ⟨i,by simp,lt,x,by rw [List.getElem?_eq_getElem lt,get],eq⟩
  · intro found i hi
    have cmp : i < defs.len ↔ i.val < defs.val.length := by scalar_tac
    simp [plan.premises.descends_at_loop0_loop0.body,cmp,Std.bind_assoc]
  · intro i hi
    rw [Lemma.Machine.scan_vec_index_ok _ _ _ (List.getElem?_eq_getElem hi)]
    obtain ⟨r,call,eq⟩ := spec_imp_exists (row_rank_spec hAll root defs.val[i.val] label)
    have cmp : r = rank ↔ (A.member defs.val[i.val].val label.val).rank = rank.val := by
      rw [← eq]; exact ⟨by rintro rfl; rfl,UScalar.eq_of_val_eq⟩
    simp [call,cmp,List.getElem?_eq_getElem hi]

private def projectsAt (A : Annotations) (rank : Nat) : Expr → Prop
  | .project _ l S _ => ∃ d ∈ S, (A.member d l).rank = rank
  | _ => False

private def projected (ra : ir.annotations.Annotations) (roots : Option eval.table.KeyTable)
    (rank : Usize) : ir.program.Node → Result Bool
  | .Project _ label defs _ => plan.premises.descends_at_loop0_loop0 ra roots rank false label defs 0#usize
  | _ => ok false

private theorem projected_spec (hAll : AnnRepAll ra A)
    (root : ∀ t, roots = some t → KeyTableRep t (onTwo (memberAnnAt ra)))
    {nodes : List ir.program.Node} {i : Nat} {n : ir.program.Node} {x : Expr}
    (rep : ExprRep nodes i x) (get : nodes[i]? = some n) (rank : Usize) :
    projected ra roots rank n ⦃ b => b = true ↔ projectsAt A rank.val x ⦄ := by
  cases rep with
  | @project _ _ label _ _ _ _ _ _ read he hl hs =>
    rw [read] at get
    cases get
    simpa [projected,projectsAt,hl.1] using descend_defs_spec hAll root hs rank label
  | _ =>
    have heq : ∃ v, nodes[i]? = some v ∧ (∀ j l ds t, v ≠ .Project j l ds t) := by
      exact ⟨_, by assumption, by intro _ _ _ _ h; cases h⟩
    obtain ⟨v,hv,non⟩ := heq
    have same := Option.some.inj (hv.symm.trans get)
    subst n
    have clear : projected ra roots rank v = ok false := by
      cases v <;> first | rfl | exact absurd rfl (non _ _ _ _)
    rw [clear]
    simp [spec_ok,projectsAt]

theorem descends_at_spec (hAll : AnnRepAll ra A)
    (root : ∀ t, roots = some t → KeyTableRep t (onTwo (memberAnnAt ra)))
    (entries : List.Forall₂ (OccurrenceRep rp ra) es.val (D.occs A dl)) (rank : Usize) :
    plan.premises.descends_at rp ra roots es rank
      ⦃ r => r = true ↔ ¬ RecursiveRows.InheritedRank D A dl rank.val ⦄ := by
  have scan := Meas.scan_any_spec (n := es.val.length) es.property
    (plan.premises.descends_at_loop0.body rp ra roots es rank)
    (fun j => do
      let o ← Slice.index_usize es j
      let k ← plan.ann_rank ra o.ann
      if k = rank then
        let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
          rp.exprs.nodes o.expr
        projected ra roots rank n
      else ok false)
    (P := fun i => ∃ x, (D.occs A dl)[i]? = some x ∧ x.2.2.rank = rank.val ∧
        projectsAt A rank.val x.1) ?_ ?_ false 0#usize (by simp)
  · refine spec_mono scan ?_
    intro r hr
    rw [hr]
    simp only [Bool.false_eq_true,false_or]
    constructor
    · rintro ⟨i,_,_,⟨e,b,a⟩,get,eq,proj⟩ safe
      cases e with
      | project =>
        obtain ⟨d,mem,hit⟩ := proj
        exact safe _ _ _ _ _ _ (List.mem_of_getElem? get) eq d mem hit
      | _ => exact proj.elim
    · intro bad
      unfold RecursiveRows.InheritedRank at bad
      push Not at bad
      obtain ⟨e,l,S,T,b,a,mem,eq,d,inside,hit⟩ := bad
      obtain ⟨i,lt,get⟩ := List.getElem_of_mem mem
      refine ⟨i,by simp,by rw [entries.length_eq]; exact lt, (.project e l S T,b,a),?_,eq,d,inside,hit⟩
      rw [List.getElem?_eq_getElem lt,get]
  · intro found j hi
    have cmp : j < es.len ↔ j.val < es.val.length := by scalar_tac
    cases found with
    | true => simp [plan.premises.descends_at_loop0.body]
    | false =>
      simp only [plan.premises.descends_at_loop0.body,Bool.false_eq_true,ite_false,cmp,Std.bind_assoc]
      split
      · congr 1
        funext o
        congr 1
        funext k
        split
        · rw [Std.bind_assoc]
          congr 1
          funext n
          cases n <;> simp [projected]
        · simp
      · rfl
  · intro j hj
    have lt : j.val < (D.occs A dl).length := by rw [← entries.length_eq]; exact hj
    obtain ⟨o,get,rep⟩ := Lemma.Machine.scan_forall₂_get? entries _ _ (List.getElem?_eq_getElem lt)
    obtain ⟨k,read,eq⟩ := rep.2.2.rank
    rw [typ_slice_index _ _ _ get]
    simp [read,List.getElem?_eq_getElem lt]
    by_cases same : k = rank
    · obtain ⟨n,node⟩ := rep.1.node
      rw [same] at eq
      simp only [same,ite_true,Lemma.Machine.vec_index_usize_ok _ _ _ node,bind_ok,← eq,true_and]
      exact projected_spec hAll root rep.1 node rank
    · have diff : k.val ≠ rank.val := fun h => same (UScalar.eq_of_val_eq h)
      simp [same,← eq,diff]

theorem row_member_given {i : Usize} {x : Expr} (rep : ExprRep rp.exprs.nodes.val i.val x) :
    plan.premises.is_given_node rp i ⦃ r => r = true ↔ x.IsGiven ⦄ := by
  obtain ⟨n,get⟩ := rep.node
  refine spec_mono (PremIsGiven_spec rp i n get) ?_
  intro r hr
  rw [hr,← PremGiven_of_rep rep,get]
  simp

private theorem row_key {v : alloc.vec.Vec Usize} {xs : List Nat}
    (rep : List.Forall₂ NatRep v.val xs) (u : Usize) :
    plan.types.contains v.deref u ⦃ r => r = true ↔ u.val ∈ xs ⦄ := by
  refine spec_mono (PremContains_spec _ _) ?_
  intro r hr
  rw [hr]
  simp only [deref_val]
  constructor
  · rintro ⟨i,lt,get⟩
    obtain ⟨x,hx,eq⟩ := QuerySearch.forall₂_mem_left rep (List.mem_of_getElem? get)
    rw [eq.1]; exact hx
  · intro mem
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨x,hx,eq⟩ := Lemma.Machine.scan_forall₂_get? rep _ _ get
    exact ⟨i,(List.getElem?_eq_some_iff.mp hx).choose,by rw [← UScalar.eq_of_val_eq eq.1]; exact hx⟩

private theorem row_transfer {e : ir.syntax.Elem} {E : Elem} (rep : ElemRep e E) :
    PremIsInst e = false ↔ E.NoInstance := by
  cases e <;> cases E <;> simp [PremIsInst,ElemRep,Elem.NoInstance] at rep ⊢

private def CheckStep (i : Usize) (p : Prop) : ControlFlow Usize Bool → Prop
  | done b => b = false ∧ ¬ p
  | cont j => j.val = i.val + 1 ∧ p

private theorem row_order (hAll : AnnRepAll ra A)
    (root : ∀ t, roots = some t → KeyTableRep t (onTwo (memberAnnAt ra)))
    (entries : List.Forall₂ (OccurrenceRep rp ra) es.val (D.occs A dl))
    (d row x y i : Usize) (room : i.val < Usize.max) (recFlag : Bool) :
    (do
      let parent ← plan.premises.row_rank ra roots d y
      let child ← plan.premises.row_rank ra roots row x
      if parent > child then ok (done false)
      else if parent = child then
        if recFlag then
          let bad ← plan.premises.descends_at rp ra roots es parent
          if bad then ok (done false)
          else let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else let j ← i + 1#usize; ok (cont j)) ⦃ r =>
        CheckStep i ((A.member d.val y.val).rank < (A.member row.val x.val).rank ∨
          (recFlag = true ∧ (A.member d.val y.val).rank = (A.member row.val x.val).rank ∧
            RecursiveRows.InheritedRank D A dl (A.member d.val y.val).rank)) r ⦄ := by
  obtain ⟨p,hp,pe⟩ := spec_imp_exists (row_rank_spec hAll root d y)
  obtain ⟨c,hc,ce⟩ := spec_imp_exists (row_rank_spec hAll root row x)
  obtain ⟨j,inc,eq⟩ := spec_imp_exists (show (i + 1#usize) ⦃ z => z.val = i.val + 1 ⦄ by step*)
  simp only [hp,hc,bind_ok,← pe,← ce]
  by_cases greater : p > c
  · have gt : p.val > c.val := greater
    simp [greater,spec_ok,CheckStep,not_lt_of_ge gt.le,gt.ne']
  by_cases same : p = c
  · subst c
    cases recFlag with
    | false => simp [CheckStep,spec_ok]
    | true =>
      obtain ⟨bad,call,hit⟩ := spec_imp_exists (descends_at_spec hAll root entries p)
      cases bad <;> simp [call,CheckStep,spec_ok,inc,eq] at hit ⊢ <;> exact hit
  · have lt : p.val < c.val := by scalar_tac
    simp [greater,same,lt,CheckStep,spec_ok,inc,eq]

private def rowCheck (D R : Definition) (A : Annotations) (d r : Nat)
    (m : MemberDecl) (i : Nat) : Prop :=
  ∃ a, m.rowArguments[i]? = some a ∧ a.1 ∉ (m.rowArguments.take i).map Prod.fst ∧
    RecursiveRows.Assignments D R A d r m [a]

private theorem rowChecks_iff {R : Definition} {r : Nat} {m : MemberDecl} :
    (∀ i, 0 ≤ i → i < m.rowArguments.length → rowCheck D R A dl r m i) ↔
      RecursiveRows.Assignments D R A dl r m m.rowArguments := by
  constructor
  · intro each
    constructor
    · rw [List.nodup_iff_getElem?_ne_getElem?]
      intro i j lt endBound eq
      rw [List.length_map] at endBound
      obtain ⟨a,get,unique,_⟩ := each j (Nat.zero_le _) endBound
      apply unique
      apply List.mem_of_getElem? (i := i)
      rw [List.getElem?_map,List.getElem?_take,ite_eq_left lt]
      rw [List.getElem?_map,List.getElem?_map,get] at eq
      exact eq
    · intro a mem
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨b,hb,_,check⟩ := each i (Nat.zero_le _) (List.getElem?_eq_some_iff.mp get).choose
      cases Option.some.inj (get.symm.trans hb)
      exact check.2 a (by simp)
  · rintro ⟨unique,checks⟩ i _ lt
    have get := List.getElem?_eq_getElem lt
    refine ⟨_,get,?_,⟨by simp,?_⟩⟩
    case refine_2 =>
      intro a mem
      cases List.mem_singleton.mp mem
      exact checks _ (List.getElem_mem lt)
    intro mem
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_map,List.getElem?_take] at hj
    split at hj
    · exact (List.nodup_iff_getElem?_ne_getElem?.mp unique j i (by assumption) (by simpa using lt))
        (by rwa [List.getElem?_map,List.getElem?_map,get])
    · contradiction

private theorem row_check_step (hAll : AnnRepAll ra A)
    (source : MemberSource rp index)
    (root : ∀ t, roots = some t → KeyTableRep t (onTwo (memberAnnAt ra)))
    (entries : List.Forall₂ (OccurrenceRep rp ra) es.val (D.occs A dl))
    {d row i : Usize} {rd rr : ir.program.Definition} {R : Definition}
    {rm : ir.program.Member} {m : MemberDecl} {recursive : Bool}
    (hd : d.val = dl)
    (owner : rp.definitions.val[d.val]? = some rd) (ownerRep : DefRep rp.exprs.nodes.val rd D)
    (child : rp.definitions.val[row.val]? = some rr) (childRep : DefRep rp.exprs.nodes.val rr R)
    (member : MemberRep rp.exprs.nodes.val rm m)
    (flag : recursive = true ↔ dl = row.val ∧ m.ty = .list (.row row.val))
    (lt : i.val < m.rowArguments.length) :
    plan.premises.row_arguments_ok_loop.body index roots rp.exprs rp.definitions rp.measures rp.root
      ra es d rm.row_arguments rm.label rm.ty rm.about rm.expr rm.row_arguments row recursive i
      ⦃ r => CheckStep i (rowCheck D R A dl row.val m i.val) r ⦄ := by
  have pairs := member.2.2.2.2
  obtain ⟨⟨x,y⟩,get,rel⟩ := Lemma.Machine.scan_forall₂_get? pairs _ _ (List.getElem?_eq_getElem lt)
  have size := pairs.length_eq
  have cmp : ¬ i ≥ rm.row_arguments.len := by
    have := alloc.vec.Vec.len_val rm.row_arguments
    scalar_tac
  obtain ⟨bound,btest,bok⟩ := spec_imp_exists (binds_before_spec pairs x i lt.le)
  unfold plan.premises.row_arguments_ok_loop.body
  simp only [cmp,ite_false,Lemma.Machine.scan_vec_index_ok _ _ _ get,bind_ok,uncurry,btest]
  have xeq : x.val = m.rowArguments[i.val].1 := rel.1.1
  have yeq : y.val = m.rowArguments[i.val].2 := rel.2.1
  rw [xeq,List.map_take] at bok
  cases bound with
  | true => simp [spec_ok,CheckStep,rowCheck,List.getElem?_eq_getElem lt,bok.mp rfl]
  | false =>
    have free := mt bok.mpr Bool.false_ne_true
    obtain ⟨key,keytest,keyok⟩ := spec_imp_exists (row_key childRep.2.1 x)
    simp only [Bool.false_eq_true,ite_false,Lemma.Machine.scan_vec_index_ok _ _ _ child,
      bind_ok,keytest]
    rw [xeq] at keyok
    cases key with
    | true =>
      simp [spec_ok,CheckStep,rowCheck,List.getElem?_eq_getElem lt,RecursiveRows.Assignments,keyok.mp rfl]
    | false =>
      have nonkey := mt keyok.mpr Bool.false_ne_true
      obtain ⟨whereChild,findChild,hc⟩ := spec_imp_exists (scopeA_find_member childRep x)
      simp only [Bool.false_eq_true,ite_false,typ_declaration source child,findChild,bind_ok]
      rw [xeq] at hc
      cases whereChild with
      | none =>
        simp [spec_ok,CheckStep,rowCheck,List.getElem?_eq_getElem lt,RecursiveRows.Assignments,hc]
      | some ci =>
        obtain ⟨t,ct,targetLookup⟩ := hc
        obtain ⟨rawChild,readChild,childDecl⟩ := Lemma.Machine.scan_forall₂_get? childRep.1 _ _ ct
        obtain ⟨whereOwner,findOwner,ho⟩ := spec_imp_exists (scopeA_find_member ownerRep y)
        simp only [Lemma.Machine.scan_vec_index_ok _ _ _ readChild,typ_declaration source owner,
          findOwner,bind_ok]
        rw [yeq] at ho
        cases whereOwner with
        | none =>
          simp [spec_ok,CheckStep,rowCheck,List.getElem?_eq_getElem lt,RecursiveRows.Assignments,ho]
        | some oi =>
          obtain ⟨v,ov,mv⟩ := ho
          obtain ⟨rawOwner,readOwner,ownerDecl⟩ := Lemma.Machine.scan_forall₂_get? ownerRep.1 _ _ ov
          obtain ⟨input,givenTest,givenOk⟩ := spec_imp_exists
            (row_member_given (rp := rp) (i := rawChild.expr) childDecl.2.2.2.1)
          simp only [Lemma.Machine.scan_vec_index_ok _ _ _ owner,Lemma.Machine.scan_vec_index_ok _ _ _ readOwner,
            bind_ok,givenTest]
          cases input with
          | false =>
            simp [spec_ok,CheckStep,rowCheck,List.getElem?_eq_getElem lt,RecursiveRows.Assignments,
              targetLookup,mt givenOk.mpr Bool.false_ne_true]
          | true =>
            obtain ⟨same,test,equiv⟩ := TypesSameTy_proof _ _ _ _ ownerDecl.2.1 childDecl.2.1
            simp only [ite_true,test,bind_ok]
            cases same with
            | false =>
              simp [spec_ok,CheckStep,rowCheck,List.getElem?_eq_getElem lt,RecursiveRows.Assignments,
                targetLookup,mv,mt equiv.mpr Bool.false_ne_true]
            | true =>
              have room : i.val < Usize.max := by have := rm.row_arguments.property; omega
              have order := row_order hAll root entries d row x y i room recursive
              simp only [xeq,yeq,hd] at order
              have typed := childDecl.2.1
              simp [rowCheck,List.getElem?_eq_getElem lt,RecursiveRows.Assignments,free,
                nonkey,targetLookup,mv,givenOk.mp rfl,equiv.mp rfl]
              cases tp : rawChild.ty with
              | Keyed =>
                rw [tp] at typed
                cases ty : t.ty <;> simp [ty,TyRep,RecursiveRows.Transferable,CheckStep,spec_ok] at typed ⊢
              | Elem e | List e =>
                rw [tp] at typed
                simp only [PremInstance_spec]
                have transferable : PremIsInst e = false ↔ RecursiveRows.Transferable t.ty := by
                  cases ty : t.ty <;> simp [ty,TyRep,RecursiveRows.Transferable] at typed ⊢
                  exact row_transfer typed
                cases inst : PremIsInst e with
                | true =>
                  have no := mt transferable.mpr (by simp [inst])
                  simp [no,CheckStep,spec_ok]
                | false =>
                  simp only [bind_ok,Bool.false_eq_true,ite_false,transferable.mp inst,true_and]
                  simpa [flag,and_assoc] using order

private theorem row_checks (hAll : AnnRepAll ra A)
    (source : MemberSource rp index)
    (root : ∀ t, roots = some t → KeyTableRep t (onTwo (memberAnnAt ra)))
    (entries : List.Forall₂ (OccurrenceRep rp ra) es.val (D.occs A dl))
    {d row : Usize} {rd rr : ir.program.Definition} {R : Definition}
    {rm : ir.program.Member} {m : MemberDecl} {recursive : Bool}
    (hd : d.val = dl)
    (owner : rp.definitions.val[d.val]? = some rd) (ownerRep : DefRep rp.exprs.nodes.val rd D)
    (child : rp.definitions.val[row.val]? = some rr) (childRep : DefRep rp.exprs.nodes.val rr R)
    (member : MemberRep rp.exprs.nodes.val rm m)
    (flag : recursive = true ↔ dl = row.val ∧ m.ty = .list (.row row.val)) :
    plan.premises.row_arguments_ok_loop index roots rp.exprs rp.definitions rp.measures rp.root
      ra es d rm.row_arguments rm.label rm.ty rm.about rm.expr rm.row_arguments row recursive 0#usize
      ⦃ r => r = true ↔ RecursiveRows.Assignments D R A dl row.val m m.rowArguments ⦄ := by
  unfold plan.premises.row_arguments_ok_loop
  have scan := scopeA_all_loop (n := m.rowArguments.length)
    (plan.premises.row_arguments_ok_loop.body index roots rp.exprs rp.definitions rp.measures rp.root
      ra es d rm.row_arguments rm.label rm.ty rm.about rm.expr rm.row_arguments row recursive)
    (P := rowCheck D R A dl row.val m) ?_ ?_ 0#usize (by simp)
  · exact spec_mono scan (fun _ h => h.trans rowChecks_iff)
  · intro i lt
    refine spec_mono (row_check_step hAll source root entries hd owner ownerRep child childRep
      member flag lt) ?_
    intro r hr
    cases r <;> exact hr
  · intro i done
    have ge : i ≥ rm.row_arguments.len := by
      have := member.2.2.2.2.length_eq
      have := alloc.vec.Vec.len_val rm.row_arguments
      scalar_tac
    simp [plan.premises.row_arguments_ok_loop.body,ge]

theorem row_arguments_ok_spec (hI : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    (source : MemberSource rp index)
    (root : ∀ t, roots = some t → KeyTableRep t (onTwo (memberAnnAt ra)))
    (entries : List.Forall₂ (OccurrenceRep rp ra) es.val (D.occs A dl))
    {d mi : Usize} {m : MemberDecl}
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) (hm : D.members[mi.val]? = some m) :
    plan.premises.row_arguments_ok index roots rp ra es d mi
      ⦃ r => r = true ↔ P.RowArgumentsOk A dl m ⦄ := by
  obtain ⟨rd,owner,ownerRep⟩ := PremDef_of_rep hI.1 hd hD
  obtain ⟨rm,read,member⟩ := Lemma.Machine.scan_forall₂_get? ownerRep.1 _ _ hm
  have count := member.2.2.2.2.length_eq
  unfold plan.premises.row_arguments_ok
  simp only [Lemma.Machine.scan_vec_index_ok _ _ _ owner,Lemma.Machine.scan_vec_index_ok _ _ _ read,
    bind_ok,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,count]
  simp only [List.length_eq_zero_iff]
  by_cases empty : m.rowArguments = []
  · simp [empty,Program.RowArgumentsOk,spec_ok]
  obtain ⟨isGiven,test,yes⟩ := spec_imp_exists (row_member_given (rp := rp) (i := rm.expr) member.2.2.2.1)
  simp only [empty,decide_false,Bool.false_eq_true,ite_false,test,bind_ok]
  cases isGiven with
  | false =>
    have no := mt yes.mpr Bool.false_ne_true
    simp [Program.RowArgumentsOk,spec_ok,no,empty]
  | true =>
    obtain ⟨o,call,eq⟩ := spec_imp_exists (PremRowsOf_spec rm.ty)
    have shape := PremRowsOf_rep member.2.1
    simp only [ite_true,call,bind_ok]
    cases o with
    | none =>
      have no : ∀ r, ¬ (m.ty = .list (.inst {r}) ∨ m.ty = .list (.row r)) := by
        intro r valid
        obtain ⟨u,found,_⟩ := (shape r).mpr valid
        rw [← eq] at found
        contradiction
      simp only [spec_ok,Bool.false_eq_true,false_iff]
      intro admitted
      obtain ⟨_,r,_,_,_,_,ty,_⟩ := admitted empty
      exact no r ty
    | some row =>
      have ok : P.RowArgumentsOk A dl m ↔ ∃ R, P.definitions[row.val]? = some R ∧
          RecursiveRows.Assignments D R A dl row.val m m.rowArguments := by
        constructor
        · intro admitted
          obtain ⟨_,r,E,R,he,hr,ty,checked⟩ := admitted empty
          cases Option.some.inj (hD.symm.trans he)
          obtain ⟨u,found,hval⟩ := (shape r).mpr ty
          cases Option.some.inj (eq.trans found)
          subst r
          exact ⟨R,hr,checked⟩
        · rintro ⟨R,hr,checked⟩ _
          exact ⟨yes.mp rfl,row.val,D,R,hD,hr,(shape _).mp ⟨row,eq.symm,rfl⟩,checked⟩
      have defs := hI.1.1.length_eq
      have len := alloc.vec.Vec.len_val rp.definitions
      by_cases endDefs : row ≥ rp.definitions.len
      · have none := List.getElem?_eq_none (show P.definitions.length ≤ row.val by scalar_tac)
        simp [endDefs,spec_ok,ok,none]
      have inside : row.val < P.definitions.length := by scalar_tac
      obtain ⟨rr,child,childRep⟩ :=
        Lemma.Machine.scan_forall₂_get? hI.1.1 _ _ (List.getElem?_eq_getElem inside)
      simp only [endDefs,ite_false,ok,List.getElem?_eq_getElem inside]
      have check (recursive : Bool) := row_checks hAll source root entries hd.1 owner ownerRep child childRep member (recursive := recursive)
      by_cases same : d = row
      · have isRow := (shape _).mp ⟨row,eq.symm,rfl⟩
        have typed := member.2.1
        have sameDef : dl = row.val := hd.1.symm.trans (congrArg UScalar.val same)
        rcases isRow with inst | recTy
        · have ready := check (recursive := false) (by simp [inst])
          rw [inst] at typed
          cases ty : rm.ty with
          | List e =>
            rw [ty] at typed
            cases e with
            | Inst => simpa [same,ty] using ready
            | _ => simp [TyRep,ElemRep] at typed
          | _ => simp [ty,TyRep] at typed
        · have ready := check (recursive := true) (by simp [recTy,sameDef])
          rw [recTy] at typed
          cases ty : rm.ty with
          | List e =>
            rw [ty] at typed
            cases e with
            | Row => simpa [same,ty] using ready
            | _ => simp [TyRep,ElemRep] at typed
          | _ => simp [ty,TyRep] at typed
      · have diff : dl ≠ row.val := by rw [← hd.1]; exact fun e => same (UScalar.eq_of_val_eq e)
        simpa [same] using check (recursive := false) (by simp [diff])

end Lemma.Link
