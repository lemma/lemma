module

public import Proofs.Query.SizeAStep
public import Proofs.Query.SizeStep
public import Proofs.Query.RustAStep

/-! The searches of the abstract step of a made place add at most what the runs of its rule add
(`StepSearch`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.MemoSpec
open Lemma.Link.QueryAStep Lemma.Link.QueryLists Lemma.Link.Follow Lemma.Link.WorldEnsure Lemma.Link.Lists

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
  {ctx : eval.context.Ctx} {rr : eval.query.astep.ReadReps} {heap : eval.heap.Heap}
  {gv : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
  {more : alloc.vec.Vec eval.outcome.Place} {N W L C : Nat}

/-- What a call that has a result has shown. -/
theorem spec_out {α : Type} {x : Result α} {Q : α → Prop} (h : WP.spec x Q) {a : α}
    (e : x = .ok a) : Q a := (post_spec h).out e

/-- A made place whose rule is followed over the sets of made places. -/
structure StepAt (w : Late.World) (w₀ : World) (A : Annotations) (S : Start) (ctx : eval.context.Ctx)
    (rr : eval.query.astep.ReadReps) (heap : eval.heap.Heap) (gv : List Place) (R : Place → ARec)
    (place : eval.outcome.Place) (π : Place) (N W L C : Nat) : Prop where
  world : QWorld w A
  reps : RepsAt w A ⟨ctx, rr⟩ heap gv R
  place : PlaceAt w A ctx.program.exprs.nodes.val heap place π
  known : KnownOk ctx.program.exprs.nodes.val heap w π rr.followed
  seen : Seen w w₀ A S
  made : Late.MadeP w A S π
  sets : ∀ ρ ∈ gv, Late.MadeP w A S ρ
  bounds : RuleBounds w₀ A S N W L C

/-- A search at the place, over a heap that is kept. -/
theorem StepAt.search (H : StepAt w w₀ A S ctx rr heap gv R place π N W L C) {heap' : eval.heap.Heap}
    {mode : eval.query.astep.Mode} {fixedR : List eval.outcome.Entry} {F : List Entry}
    {R' : Place → ARec}
    (P : SearchAt w A ⟨ctx, rr⟩ heap' gv R' place π mode fixedR F)
    (hc : modeOf' mode = .cond → ∃ d bs ty, π.expr = .choose d bs ty)
    (hF : ∀ e ∈ F, Late.MadeP w A S e.place) (fixed : Slice eval.outcome.Entry)
    (hfx : fixed.val = fixedR) (more : alloc.vec.Vec eval.outcome.Place)
    (hmore : more.val.length ≤ heapRoom) :
    Post (eval.query.astep.search heap' ⟨ctx, rr⟩ place mode fixed more)
      (SearchSize heap' fixed.val.length more.val.length N) :=
  eval_query_astep_search P ⟨H.seen, hc, H.sets, hF⟩ H.made H.bounds fixed hfx more hmore

/-- A search that reads the sets as they are, with nothing fixed. -/
theorem StepAt.plain (H : StepAt w w₀ A S ctx rr heap gv R place π N W L C)
    {mode : eval.query.astep.Mode} (P : SearchAt w A ⟨ctx, rr⟩ heap gv R place π mode [] [])
    (hc : modeOf' mode = .cond → ∃ d bs ty, π.expr = .choose d bs ty)
    (hmore : more.val.length ≤ heapRoom) :
    PlainSearch ⟨ctx, rr⟩ place mode heap more N := by
  intro s hs
  have h := H.search P hc (by simp) s hs more hmore
  rw [hs] at h
  exact h

/-- The node of an expression is the one of its form. -/
local macro "node_at " hx:ident " with " hn:ident : tactic =>
  `(tactic| (cases $hx:ident <;> (rename (_[_]? = some _) => hh; rw [hh] at $hn:ident; cases $hn:ident <;> clear hh)))

/-- The places of the operands of a fold. -/
theorem foldOf_rep (P : RepsAt w A ⟨ctx, rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place π) {n : ir.program.Node}
    (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    {ps : alloc.vec.Vec eval.outcome.Place} (hf : FoldOf ctx heap place ps n) :
    ∃ πs, foldOperands w.ctx π = some πs ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) ps.val πs := by
  obtain ⟨hΦ, hx⟩ := Q.rep
  have hsz := Q.size
  obtain ⟨Φ, x⟩ := π
  dsimp only at hΦ hx hsz
  have one : ∀ {a : Usize} {e : Expr}, ExprRep ctx.program.exprs.nodes.val a.val e →
      (∃ v, eval.copies.one_id a = .ok v ∧
        eval.reads.places_of place.frame (alloc.vec.Vec.deref v) = .ok ps) →
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) ps.val [⟨Φ, e⟩] := by
    rintro a e ha ⟨v, h1, h2⟩
    have hv := spec_out (s1_one_id a) h1
    exact spec_out (Lists.places_of_rep place.frame Φ (alloc.vec.Vec.deref v) [e] hΦ (by
      simp only [alloc.vec.Vec.deref, hv]; exact .cons ha .nil)) h2
  have two : ∀ {a b : Usize} {e f : Expr}, ExprRep ctx.program.exprs.nodes.val a.val e →
      ExprRep ctx.program.exprs.nodes.val b.val f → (∃ v, eval.copies.two_ids a b = .ok v ∧
        eval.reads.places_of place.frame (alloc.vec.Vec.deref v) = .ok ps) →
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) ps.val [⟨Φ, e⟩, ⟨Φ, f⟩] := by
    rintro a b e f ha hb ⟨v, h1, h2⟩
    have hv := spec_out (Lemma.Link.s1_two_ids a b) h1
    exact spec_out (Lists.places_of_rep place.frame Φ (alloc.vec.Vec.deref v) [e, f] hΦ (by
      simp only [alloc.vec.Vec.deref, hv]; exact .cons ha (.cons hb .nil))) h2
  cases n <;> try exact hf.elim
  all_goals node_at hx with hn
  case Prim.prim.refl he =>
    exact ⟨_, rfl, spec_out (Lists.places_of_rep place.frame Φ _ _ hΦ (forall₂_ids he)) hf⟩
  case Range.range.refl ha hb => exact ⟨_, rfl, two ha hb hf⟩
  case Member.member.refl ha hb => exact ⟨_, rfl, two ha hb hf⟩
  case Lower.lower.refl ha => exact ⟨_, rfl, one ha hf⟩
  case Upper.upper.refl ha => exact ⟨_, rfl, one ha hf⟩
  case SizeOf.sizeOf.refl hm hu =>
    obtain ⟨i, d, e, v, h1, h2, h3, h4, h5⟩ := hf
    obtain ⟨j, hfi, hjI⟩ := s1_frame_inst heap hΦ
    rw [hfi] at h1
    cases Result.ok_injective h1
    obtain ⟨d', hdef, hd⟩ := s1_inst_def heap hjI
    rw [hdef] at h2
    cases Result.ok_injective h2
    obtain ⟨D, x, hD, hx, hr⟩ := (spec_out (Apply.size_row_char P.env.ctxRep.1 P.env.wf.2.2.2.2 d _ _)
      h3).1 e rfl
    rw [hd.1] at hD
    rw [hm.1, hu.1] at hx
    exact ⟨[⟨Φ, x⟩], by simp only [foldOperands, hD, hx, Option.bind_some, Option.map_some],
      one hr ⟨v, h4, h5⟩⟩

/-- The set of a place given. -/
theorem rep_at (P : RepsAt w A ⟨ctx, rr⟩ heap gv R) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p ρ) {r : eval.query.table.Rep}
    (h : eval.query.astep.lists.rep_of ⟨ctx, rr⟩ p = .ok (.Ok r)) :
    ρ ∈ gv ∧ RepRep ctx.program.exprs.nodes.val heap r (R ρ).rep :=
  (spec_out (rep_of_spec P.env.wf.1.1 P.env.wf.2.2.1 P.reps hp) h).2 r rfl

/-- The lists of a set that is not `Top` are the one value of its place. -/
theorem list_at (P : RepsAt w A ⟨ctx, rr⟩ heap gv R) {ρ : Place} (hρ : ρ ∈ gv)
    {r : eval.query.table.Rep} (hr : RepRep ctx.program.exprs.nodes.val heap r (R ρ).rep)
    (ht : eval.query.table.Rep.is_top r = .ok false) {vs : alloc.vec.Vec Usize}
    (hl : eval.query.astep.lists.lists_of r = .ok vs) {v : Usize} (hv : v ∈ vs.val) :
    ¬ Late.MayBePresent w ρ ∧ ¬ w.Changes ρ ∧ ∃ v' ts, v'.asList? = some ts ∧
      (∀ o, Late.MayOut w ρ o ↔ o = .val v') ∧
      ValueRep ctx.program.exprs.nodes.val heap v.val v' ∧
      Outcome.val v' ∈ witnesses w.ctx ρ (R ρ).rep .values := by
  have hA := P.recs _ hρ
  have hnt : ¬ Late.MayBePresent w ρ := fun hm => by
    have := (spec_out (rep_is_top_spec hr) ht).mpr (hA.top.mpr hm)
    cases this
  have hlv := spec_out (lists_of_spec hr) hl
  rcases pinned_lists hA hnt (fun _ _ => Family.pinned P.env.fam (P.goods _ hρ) hnt)
    (repLists_nodup P.env.wf.2.2.1 hr) with hnil | ⟨v', ts, hv1, hts, hpin, -⟩
  · rw [hnil] at hlv
    rw [List.forall₂_nil_right_iff.mp hlv] at hv
    cases hv
  · rw [hv1] at hlv
    obtain ⟨vI, u', hx, hnil', hlv'⟩ := List.forall₂_cons_right_iff.mp hlv
    rw [hlv', List.forall₂_nil_right_iff.mp hnil', List.mem_singleton] at hv
    subst hv
    exact ⟨hnt, fun hc => hnt (P.env.fam.changes _ hc), v', ts, hts, hpin, hx,
      list_witness_values w.ctx ρ (by rw [hv1]; exact List.mem_singleton_self _)⟩

/-- The search of an operator over the elements of its list. -/
theorem element_search {Φ : Ir.Frame} {x l e : Expr}
    (H : StepAt w w₀ A S ctx rr heap gv R place ⟨Φ, x⟩ N W L C) (hX : EwX x l e)
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    {lI eI : Usize} (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (he : ExprRep ctx.program.exprs.nodes.val eI.val e) {r : eval.query.table.Rep}
    (h1 : eval.query.astep.lists.rep_of ⟨ctx, rr⟩ { place with expr := lI } = .ok (.Ok r))
    (h2 : eval.query.table.Rep.is_top r = .ok false) {vs : alloc.vec.Vec Usize}
    (h3 : eval.query.astep.lists.lists_of r = .ok vs) {vI : Usize} (hvI : vI ∈ vs.val) :
    ElementSearch ⟨ctx, ⟨ctx, rr⟩, place, { place with expr := lI }⟩ heap vI eI more N := by
  intro heap1 tsI ps more1 f s more0 a1 a2 a3 a4 a5
  have P := H.reps
  have Q := H.place
  have hwn : WfExprs ctx.program.exprs.nodes.val := P.env.wf.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := P.env.wf.2.2.1
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hrho : PlaceRep ctx.program.exprs.nodes.val heap { place with expr := lI } ⟨Φ, l⟩ :=
    ⟨Q.rep.1, hl⟩
  obtain ⟨hρ, hr⟩ := rep_at P hrho h1
  obtain ⟨hnt, hch, v, ts, hts, hpin, hv, hwit⟩ := list_at P hρ hr h2 h3 hvI
  have hroom : ListRoom heap := ⟨hcap, P.env.small⟩
  have LA : ListAt w A ⟨ctx, ⟨ctx, rr⟩, place, { place with expr := lI }⟩ heap gv R Φ x l vI v ts :=
    ⟨P, rfl, Q, hroom, hrho, hρ, hwit, hv, hts, hpin, hch⟩
  obtain ⟨hG1, -, hpv⟩ := spec_out
    (element_places_spec hw hwn hroom place vI eI hv hts Q.rep.1 Q.rep.2 he) a1
  dsimp only at hG1 hpv
  obtain ⟨hx1, hw1, -, hcs1f⟩ := hG1
  have hk1 : Kept ctx.program.exprs.nodes.val heap heap1 := ⟨hx1, hw1, hcs1f hroom.2⟩
  have hrr1 := readRepsRep_mono hx1 P.reps
  have hel := elementPlaces_length (op := x) (Φ := Φ) (ts := ts) (cond := e)
  have hn30 : ts.length ≤ stepRoom := hroom.asList_len hv hts
  obtain ⟨-, -, -, -, -, hall, -, -⟩ := spec_out (need_in_order_spec hwn hw1 hrr1
    (ps := alloc.vec.Vec.deref ps) (by rw [Lemma.Proofs.deref_val]; exact hpv) more (by omega)) a2
  have hin := fun ρ hρ => (hall rfl ρ hρ).1
  have hfl := spec_out (ew_loop0_spec hwn hw1 _ _ _ _ hrr1 hpv hin) a3
  simp only [foldFlags, Prod.mk.injEq] at hfl
  have S0 := ew_searchAt LA hX fun ρ hρ q hq => by
    have := List.any_eq_false.mp hfl.2.1.symm _ (List.mem_map_of_mem hρ)
    rw [hq] at this
    exact this rfl
  have S1 : SearchAt w A ⟨ctx, rr⟩ heap1 gv R place ⟨Φ, x⟩ .Values
      [{ place := { place with expr := lI }, outcome := .Val vI }] (ewF ⟨Φ, l⟩ v) :=
    { toRepsAt := S0.toRepsAt.mono hk1
      toPlaceAt := S0.toPlaceAt.mono hx1
      fam := S0.fam
      step := S0.step
      keyed := S0.keyed
      fix := S0.fix
      fixRep := .cons ⟨placeRep_mono (nodesMono_refl _) hx1 hrho, .val (heapExtends_value hx1 hv)⟩ .nil
      fixLen := S0.fixLen
      known := S0.known.mono hx1 (fun _ _ h => h)
      values := S0.values }
  have h := H.search S1 (fun h => nomatch h) (fun e' he' => by
    obtain rfl := List.mem_singleton.mp he'
    exact H.sets _ hρ) s a4 more0 (by omega)
  rw [a4, a5] at h
  exact h

/-- The search of `unique` and `index`, over the keys of the elements of the list. -/
theorem keyed_search {Φ : Ir.Frame} {x l : Expr} {b : Bool}
    (H : StepAt w w₀ A S ctx rr heap gv R place ⟨Φ, x⟩ N W L C)
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    {lI : Usize} (hl : ExprRep ctx.program.exprs.nodes.val lI.val l) :
    KeyedSearch ⟨ctx, rr⟩ place lI heap more N := by
  intro r t vs heap1 run ds heap2 es s a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have P := H.reps
  have Q := H.place
  have F := P.env.fam
  have hwn : WfExprs ctx.program.exprs.nodes.val := P.env.wf.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := P.env.wf.2.2.1
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hrho : PlaceRep ctx.program.exprs.nodes.val heap { place with expr := lI } ⟨Φ, l⟩ :=
    ⟨Q.rep.1, hl⟩
  obtain ⟨hρ, hr⟩ := rep_at P hrho a1
  have ht := spec_out (rep_is_top_spec hr) a2
  have hlv := spec_out (lists_of_spec hr) a3
  obtain ⟨hK, -, hev, -⟩ := spec_out (keyed_collect_spec (more := more) F P Q
    (hx.imp And.left And.left) hρ hcap (by rw [Lemma.Proofs.deref_val]; exact hlv)
    (repLists_nodup hw hr) ht) a4
  dsimp only at hK hev
  obtain ⟨πs, hreads, hk⟩ := hev () rfl a6
  rw [a6, a7] at hk
  have hlπ : πs.length ≤ stepRoom := by rw [← hreads.length_eq]; exact a5
  cases hk with
  | fixed nt places looked =>
    have P1 := P.mono hK
    have hds := spec_out (distinct_spec hwn hK.2.1 (ps := alloc.vec.Vec.deref run.reads)
      (by rw [Lemma.Proofs.deref_val]; exact hreads) (by omega)) a8
    have hdl : πs.eraseDups.length ≤ πs.length :=
      ((nodup_eraseDups πs).subperm fun _ hr => List.mem_eraseDups.mp hr).length_le
    obtain ⟨hK2, -, hok2⟩ := spec_out (first_outcomes_spec P1 (v := alloc.vec.Vec.deref ds)
      (by rw [Lemma.Proofs.deref_val]; exact hds) (fun r hr => by
        obtain ⟨h1, -, h2⟩ := places r (List.mem_eraseDups.mp hr)
        exact ⟨h1, h2⟩) (by omega)) a9
    dsimp only at hK2 hok2
    obtain ⟨F', hF, hFp, hFw⟩ := hok2 es rfl
    have hmemF : ∀ e ∈ F', e.place ∈ πs := fun e he =>
      List.mem_eraseDups.mp (hFp ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
    have KF : KeyedFix w A gv R ⟨Φ, l⟩ F' :=
      { fix := ⟨by rw [hFp]; exact nodup_eraseDups πs,
          fun e he => P.recs _ (places _ (hmemF e he)).1,
          fun e he => P.goods _ (places _ (hmemF e he)).1, hFw⟩
        given := fun e he => (places _ (hmemF e he)).1
        absent := fun e he => (places _ (hmemF e he)).2.1
        listIn := hρ
        list := nt
        looked := fun v ts h1 h2 => (looked v ts h1 h2).2.2
        places := fun v ts h1 h2 r hr => by
          rw [(looked v ts h1 h2).2.1] at hr
          have : r ∈ F'.map (·.place) := by rw [hFp]; exact List.mem_eraseDups.mpr hr
          exact List.mem_map.mp this
        room := fun v ts h1 h2 => by
          rw [(looked v ts h1 h2).2.1]
          have := (looked v ts h1 h2).1
          omega }
    have hFl : F'.length ≤ heapRoom := by
      have := congrArg List.length hFp
      rw [List.length_map] at this
      omega
    have h := H.search (keyed_searchAt F (P1.mono hK2) (Q.mono (hK.trans hK2).1) hx KF hF hFl)
      (fun h => nomatch h) (fun e he => H.sets _ (places _ (hmemF e he)).1) s a10 more hmore
    rw [a10] at h
    exact h

/-- **The searches of the abstract step of a made place.** -/
theorem StepAt.searches (H : StepAt w w₀ A S ctx rr heap gv R place π N W L C)
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom)
    {n : ir.program.Node} (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some n) :
    StepSearch ctx heap rr place more n N := by
  have P := H.reps
  have Q := H.place
  have F := P.env.fam
  have hwn : WfExprs ctx.program.exprs.nodes.val := P.env.wf.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := P.env.wf.2.2.1
  refine ⟨fun hp => ?_, fun a b d he => ?_, fun l fb he => ?_, fun ps b hf => ?_, ?_, ?_⟩
  · refine H.plain ?_ (fun h => nomatch h) hmore
    obtain ⟨Φ, x⟩ := π
    have hx := Q.rep.2
    dsimp only at hx
    cases n <;> simp only [passNode, Bool.false_eq_true] at hp
    all_goals node_at hx with hn
    case Map.map.refl => exact map_searchAt P Q
    case First.first.refl => exact end_searchAt (first := true) P Q
    case Last.last.refl => exact end_searchAt (first := false) P Q
    case Lookup.lookup.refl => exact lookup_searchAt P Q
    all_goals exact searchAt_plain P Q trivial (fun _ _ h => nomatch h) rfl
  · subst he
    obtain ⟨Φ, x⟩ := π
    have hx := Q.rep.2
    dsimp only at hx
    node_at hx with hn
    exact H.plain (searchAt_plain P Q trivial (fun _ _ h => nomatch h) rfl) (fun _ => ⟨_, _, _, rfl⟩) hmore
  · subst he
    obtain ⟨Φ, x⟩ := π
    have hx := Q.rep.2
    dsimp only at hx
    obtain ⟨l', fb', rfl⟩ : ∃ l' fb', x = .given l' fb' := by
      node_at hx with hn <;> exact ⟨_, _, rfl⟩
    obtain ⟨es, h1, h2, h3, h4, h5, h6⟩ := given_met F.hyp P.env.ann Q.good H.known
    have Sr : SearchAt w A ⟨ctx, rr⟩ heap gv (metR w gv es R) place ⟨Φ, .given l' fb'⟩ .Pass
        rr.followed.met.val es :=
      { toRepsAt := metR_repsAt P
        toPlaceAt := Q
        fam := Or.inl (Or.inl trivial)
        step := searchStep_pass
        keyed := fun _ h => by rcases h with h | h <;> cases h
        fix := metR_fix H.world P.recs h2 h3 (fun e he => (h4 e he).1) _
        fixRep := h1
        fixLen := h5.trans (Nat.div_le_div_left (by decide) (by decide))
        known := h6
        values := fun h => by cases h }
    have h := H.search Sr (fun h => nomatch h) (fun e he => ⟨(h4 e he).1, (h4 e he).2 _ (Late.madeCheck_world H.seen.table)⟩) _ (Lemma.Proofs.deref_val rr.followed.met) more hmore
    rw [Lemma.Proofs.deref_val] at h
    exact h
  · intro f m h0 hm
    obtain ⟨πs, hfo, hps⟩ := foldOf_rep P Q hn hf
    obtain ⟨-, hfl⟩ := (spec_out (strict_fold_loop0_spec hwn hw P.reps hps) h0).1 rfl
    simp only [foldFlags, Prod.mk.injEq] at hfl
    have hpre : readPrefix gv R πs = πs := (readPrefix_self_or_stop πs).resolve_right
      fun ⟨ρ, hρ, hs⟩ => List.any_eq_false.mp hfl.1.symm _ (List.mem_map_of_mem hρ) hs.2
    rw [hpre] at hfl
    exact H.plain (foldSearchAt P Q hfo hfl.2.1.symm) (fun h => nomatch h) (by omega)
  · intro x hb r h1 h2 vs h3 v hv n' e hn' he
    obtain rfl : n = n' := Option.some.inj (hn.symm.trans hn')
    obtain ⟨Φ, y⟩ := π
    have hx := Q.rep.2
    dsimp only at hx
    cases n <;> try exact he.elim
    all_goals
      simp only [EveryNode] at he
      simp only [bodyList, Option.some.injEq] at hb
      subst he hb
      node_at hx with hn
    case Filter.filter.refl ha hb => exact element_search H (.inl rfl) hcap hmore ha hb h1 h2 h3 hv
    case Sort.sort.refl ha hb =>
      exact element_search H (.inr (.inl ⟨_, rfl⟩)) hcap hmore ha hb h1 h2 h3 hv
    case Sum.sum.refl ha hb _ =>
      exact element_search H (.inr (.inr (.inl ⟨_, rfl⟩))) hcap hmore ha hb h1 h2 h3 hv
    case Product.product.refl ha hb =>
      exact element_search H (.inr (.inr (.inr rfl))) hcap hmore ha hb h1 h2 h3 hv
  · rintro x hb
    obtain ⟨Φ, y⟩ := π
    have hx := Q.rep.2
    dsimp only at hx
    rcases hb with rfl | rfl <;> node_at hx with hn
    · case _ ha => exact keyed_search H (.inl ⟨rfl, rfl⟩) hcap hmore ha
    · case _ ha => exact keyed_search H (.inr ⟨rfl, rfl⟩) hcap hmore ha

end Lemma.Size
