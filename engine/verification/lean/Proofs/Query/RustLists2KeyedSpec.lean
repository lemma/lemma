module
public import Proofs.Query.DirectOperators

public import Proofs.Query.KeyBatch

/-! **`keyed_spec`**, the whole `keyed` of `astep/lists.rs` (`unique` and `index`).

The list place not given is the error. A place needed and not given while the keys are collected is
the list's element or a key place of an instance that an element may be, both below the place. Then
(`KRun`):

- an element that can not be keyed: no run, so nothing;
- the list place or a place collected may have a `present` source: every outcome is a violation, a
  boolean or a table, so the rep is `topR`; the reads are the list and the places collected;
- else each place collected has one outcome, and the step over these outcomes (`KeyedFix`) gives the
  classes and the reads of the abstract step. The search needs no place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {place : eval.outcome.Place}
  {lI : Usize} {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec}
  {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {x l : Expr} {b : Bool}


/-! ## The rule -/

/-- What `unique` and `index` give when no place is missing: the rep is exact for the closure of the
outcomes of the abstract step; the reads are its reads, or the list alone when the list place may be
present. -/
def KeyedOk (nodes : List ir.program.Node) (w : Late.World) (π ρl : Place)
    (heap' : eval.heap.Heap) (res : eval.query.astep.AResult) : Prop :=
  ∃ sv rds, RepRep nodes heap' res.rep sv ∧ List.Forall₂ (PlaceRep nodes heap') res.reads.val rds ∧
    rds.Nodup ∧ Exact (Clo (StepOut w π)) sv ∧
    (¬ Late.MayBePresent w ρl → ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, Late.AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
    (Late.MayBePresent w ρl → ∀ ρ, ρ ∈ rds ↔ ρ = ρl)

/-- The post of `keyed`. -/
def KeyedPost (nodes : List ir.program.Node) (w : Late.World) (A : Annotations) (heap : eval.heap.Heap)
    (gv : List Place) (π ρl : Place) (more : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result eval.query.astep.AResult eval.query.table.Halt × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  Kept nodes heap r.2.1 ∧ (∀ e, r.1 = .Err e → AskErr nodes w A gv π r.2.1 more r.2.2 e) ∧
  (∀ res, r.1 = .Ok res → r.2.2.val = more.val ∧ KeyedOk nodes w π ρl r.2.1 res)

/-- **The search of `unique` and `index`**: every place collected is fixed. -/
theorem keyed_searchAt (F0 : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {F : List Entry}
    (K : KeyedFix w A gv R ⟨Φ, l⟩ F) {fixedR : List eval.outcome.Entry}
    (hF : List.Forall₂ (EntryRep look.ctx.program.exprs.nodes.val heap) fixedR F)
    (hlen : F.length ≤ heapRoom) :
    SearchAt w A look heap gv R place ⟨Φ, x⟩ .Pass fixedR F where
  toRepsAt := P
  toPlaceAt := Q
  fam := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hx.imp And.left And.left⟩)))))
  step := searchStep_pass
  keyed := by
    intro le hle M hM hW v ts rs os h1 h2 h3
    have : le = l := by
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hle with h | h <;> cases h <;> rfl
    subst this
    exact keyed_room F0 P.recs P.goods K hM hW h1 h2 h3
  fix := K.fix
  fixRep := hF
  fixLen := hlen
  known := fun l' fb rv h => by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases h
  values := fun h => by cases h

open Lemma.eval.query.astep

set_option maxHeartbeats 1500000 in
theorem keyed_with_storage {M : Type} {buf : SearchBuffer M} {step : SearchStep M}
    {rows : eval.cells.RowBuffer M} {frames : eval.cells.FrameBuffer M}
    {reps : plan.typing.Slot M eval.query.table.Rep} {entries : plan.typing.Slot M eval.outcome.Entry}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {state : M}
    {cost budget : Nat}
    (calls : KeyCalls buf step rows frames reps entries live denied w A look heap gv R
      place Φ x l more cost budget) (start : live state)
    (F0 : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l)
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom) :
    lists.try_keyed buf step rows frames reps entries heap look place lI more state ⦃ r =>
      (live r.2.2.2 ∧ directKeyed heap look place lI more = ok (r.1,r.2.1,r.2.2.1) ∧
        KeyedPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ,x⟩ ⟨Φ,l⟩ more
        (r.1,r.2.1,r.2.2.1)) ∨ ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason ⦄ := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hn : WfExprs nodes := P.env.wf.1.1
  have hw : WfHeap nodes heap := P.env.wf.2.2.1
  have hcs : CellsSmall heap := P.env.small
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hx' : x = .unique l ∨ x = .index l := hx.imp And.left And.left
  have hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩ := ⟨Q.rep.1, hl⟩
  generalize eq : directKeyed heap look place lI more = normal
  unfold directKeyed eval.query.astep.lists.try_keyed at eq
  unfold eval.query.astep.lists.try_keyed
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists (rep_of_spec hn hw P.reps hrho)
  rw [hr0, bind_ok] at eq ⊢
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    simp only [QueryWorld.branch_err',QueryWorld.from_residual_err',bind_ok,uncurry] at eq
    refine .inl ⟨start,eq.symm,Kept.refl hw hcs, fun e' he => ?_, fun res hres => by cases hres⟩
    cases he
    exact askErr_one hrho ⟨hq, wanted_list F0 Q.good (keyed_listOf hx)⟩
  | Ok val =>
    obtain ⟨hρl, hval⟩ := hok0 val rfl
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨t, hte, ht⟩ := spec_imp_exists (rep_is_top_spec hval)
    obtain ⟨lists, hls, hlv⟩ := spec_imp_exists (lists_of_spec (nodes := nodes) (heap := heap) hval)
    rw [hte, bind_ok, hls, bind_ok]
    refine spec_bind (collect_with_storage (more := more) F0 P Q hx' hρl hcap
      hlv (repLists_nodup hw hval) ht cost budget calls.fits calls.bound calls.row start) ?_
    rintro ⟨r1,heap1,run,mid⟩ (⟨active,collect,hK,suspended,limit,herr,hev,hno⟩ | ⟨reason,no,stop⟩)
    case inr =>
      dsimp only at no
      subst r1
      simp only [uncurry,spec_ok]
      exact .inr ⟨reason,rfl,stop⟩
    dsimp only at collect
    simp only [QueryWorld.branch_ok',bind_ok,hte,hls] at eq
    erw [collect,bind_ok] at eq
    simp only [uncurry] at eq
    dsimp only at hK suspended herr hev hno
    simp only [Std.uncurry_apply_pair]
    cases r1 with
    | Err e' =>
      cases e' with
      | Stop reason =>
        simp only [bind_ok,uncurry] at eq
        exact (spec_ok _).mpr (.inl ⟨active,eq.symm,hK,
          fun e he => by cases he; exact herr _ rfl, fun res hres => by cases hres⟩)
      | Need first =>
        obtain ⟨id,v,ts,one,fixed,may,rep,list,added⟩ := suspended first rfl
        have len : lists.len = 1#usize := by
          have : lists.val.length = 1 := by rw [one]; rfl
          scalar_tac
        have pick : Slice.index_usize lists 0#usize = ok id := by simp [Slice.index_usize,one]
        simp only [bind_ok,len,↓reduceIte,pick] at eq ⊢
        refine spec_bind (calls.suspend F0 P Q hx' hρl fixed may rep list hK added
          active hmore (herr (.Need first) rfl)) ?_
        rintro ⟨r,dst,out,next⟩ (⟨alive,call,kept,post⟩ | ⟨reason,no,stop⟩)
        case inr =>
          dsimp only at no
          subst r
          simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
          exact .inr ⟨reason,rfl,stop⟩
        dsimp only at call post
        erw [call,bind_ok] at eq
        cases r <;>
          simp only [uncurry,QueryWorld.branch_err',QueryWorld.branch_ok',bind_ok,
            QueryWorld.from_residual_err',spec_ok] at eq ⊢ <;>
          exact .inl ⟨alive,eq.symm,kept,fun e he => by cases he; exact post,fun res hres => by cases hres⟩
    | Ok u =>
      have hlr := alloc.vec.Vec.len_val run.reads
      obtain ⟨r2,room,hr2⟩ := spec_imp_exists (table_step_room_spec (alloc.vec.Vec.len run.reads))
      simp only [bind_ok,room] at eq
      rw [room,bind_ok]
      cases r2 with
      | Err e' =>
        simp only at hr2
        subst hr2
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',uncurry] at eq
        exact .inl ⟨active,eq.symm,hK, fun e'' he => by cases he; rfl, fun res hres => by cases hres⟩
      | Ok u2 =>
        simp only at hr2
        simp only [QueryWorld.branch_ok', bind_ok]
        simp only [QueryWorld.branch_ok',bind_ok] at eq
        cases hevr : run.every with
        | false =>
          -- an element that can not be keyed
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨πs, hk⟩ := hno u rfl hevr
          rw [hevr] at hk
          cases hk with
          | none pin list no =>
            have hno' : ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → ¬ Valid w M rs := fun M rs o h1 h2 => by
              obtain ⟨rk, os, hKW, -, -⟩ := keys_inv hx pin list h1 h2
              exact no ((keysW_exists _).mp ⟨rk, os, hKW⟩)
            obtain ⟨g0, hg0e, hg0⟩ := spec_imp_exists (gathered_new_spec nodes heap1)
            obtain ⟨next,⟨g,create,paid,direct⟩ | ⟨reason,no,stop⟩⟩ := calls.blank mid active
            case inr =>
              simp only [no,uncurry,Lemma.eval.query.astep.lists.allocated,QueryWorld.branch_err',bind_ok,
                QueryWorld.from_residual_err',spec_ok]
              exact .inr ⟨reason,rfl,stop⟩
            cases ok_injective (direct.symm.trans hg0e)
            simp only [create,uncurry,Lemma.eval.query.astep.lists.allocated,QueryWorld.branch_ok',bind_ok]
            obtain ⟨res,into,hr1,hr2⟩ := spec_imp_exists (gathered_into_result_spec g0)
            rw [into,bind_ok,spec_ok]
            simp only [hevr,Bool.false_eq_true,↓reduceIte] at eq
            erw [direct_gather,hg0e,bind_ok] at eq
            simp only [bind_ok,uncurry,Lemma.eval.query.astep.lists.allocated,QueryWorld.branch_ok',into] at eq
            refine .inl ⟨paid,eq.symm,hK, fun q hq => (by cases hq), fun res' hres' => ?_⟩
            simp only [core.result.Result.Ok.injEq] at hres'
            subst hres'
            refine ⟨rfl, ARep.empty, [], by rw [hr1]; exact hg0.1, by rw [hr2]; exact hg0.2.1.1,
              List.nodup_nil, exact_congr (clo_congr fun o => ⟨False.elim,
                fun ⟨M, rs, h, hV⟩ => hno' M rs o h hV⟩) exact_empty,
              fun _ ρ => ⟨fun h => (by cases h), fun ⟨M, rs, o, h, hV, _⟩ => (hno' M rs o h hV).elim⟩,
              fun hp => ?_⟩
            obtain ⟨o, ho, hpo⟩ := hp
            cases (pin o).mp ho
            exact absurd rfl (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpo _)
        | true =>
          simp only [↓reduceIte]
          obtain ⟨πs, hreads, hk⟩ := hev u rfl hevr
          rw [hevr] at hk
          have hlπ : πs.length ≤ stepRoom := by
            have h1 := hreads.length_eq
            have h2 : run.reads.val.length ≤ stepRoom := le_of_eq_of_le hlr.symm hr2
            omega
          obtain ⟨added,cap⟩ := limit rfl hevr
          have fits : πs.length ≤ budget := by rw [← hreads.length_eq]; exact cap
          have borrowed : List.Forall₂ (PlaceRep nodes heap1) (alloc.vec.Vec.deref run.reads).val πs :=
            by rw [Lemma.Proofs.deref_val]; exact hreads
          have hw1 := hK.2.1
          have hrho1 := placeRep_mono (nodesMono_refl nodes) hK.1 hrho
          simp only [hevr,↓reduceIte] at eq
          cases hat : run.any_top with
          | true =>
            simp only [↓reduceIte]
            rw [hat] at hk
            refine spec_bind (calls.top mid heap1 _ _ _ _ active hw1 hrho1 borrowed fits hlπ) ?_
            rintro ⟨result,next⟩ (⟨paid,res,yes,direct⟩ | ⟨reason,no,stop⟩)
            case inr =>
              simp only [uncurry,spec_ok]
              exact .inr ⟨reason,no,stop⟩
            dsimp only at yes
            subst result
            obtain ⟨C,rds,hC1,hrd,hnd,hC,hrds⟩ :=
              (post_spec (top_reading_spec hn hw1 hrho1 borrowed (by omega))).out direct
            simp only [uncurry,spec_ok]
            simp only [hat,↓reduceIte] at eq
            erw [direct_read_top,direct,bind_ok] at eq
            simp only [bind_ok,uncurry] at eq
            refine .inl ⟨paid,eq.symm,hK, fun q hq => (by cases hq), fun res' hres' => ?_⟩
            simp only [core.result.Result.Ok.injEq] at hres'
            subst hres'
            cases hk with
            | topList top nil =>
              subst nil
              refine ⟨rfl, C, rds, hC1, hrd, hnd, keyed_top_exact hx ?_ hC, fun h => absurd top h,
                fun _ ρ => by rw [hrds]; simp⟩
              obtain ⟨p, hp, hpp⟩ := top
              obtain ⟨h1, h2⟩ := keyed_none_run hx hp (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp)
              exact ⟨p, ⟨_, _, h1, h2⟩, hpp⟩
            | topKey nt pin list all reads top =>
              obtain ⟨r, hr, hrp⟩ := top
              obtain ⟨t', ht', hrt⟩ := (reads r).mp hr
              refine ⟨rfl, C, rds, hC1, hrd, hnd, keyed_top_exact hx
                ((keys_present hx pin (not_cutAt_of_pin F0.tops pin) list).mpr ⟨all, t', ht', r, hrt, hrp⟩) hC, fun _ ρ => ?_,
                fun h => absurd h nt⟩
              rw [hrds, keys_reads hx pin (not_cutAt_of_pin F0.tops pin) list, reads]
              exact ⟨fun h => ⟨all, h⟩, fun h => h.2⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hat] at hk
            cases hk with
            | fixed nt places looked =>
              have P1 := P.mono hK
              refine spec_bind (calls.distinct mid heap1 _ _ active hw1 borrowed fits hlπ) ?_
              rintro ⟨result,next⟩ (⟨paid,ds,yes,direct,hds⟩ | ⟨reason,no,stop⟩)
              case inr =>
                dsimp only at no
                subst result
                simp only [uncurry,Lemma.eval.query.astep.lists.allocated,QueryWorld.branch_err',bind_ok,
                  QueryWorld.from_residual_err',spec_ok]
                exact .inr ⟨reason,rfl,stop⟩
              dsimp only at yes
              subst result
              simp only [uncurry,Lemma.eval.query.astep.lists.allocated,QueryWorld.branch_ok',bind_ok]
              simp only [hat,Bool.false_eq_true,↓reduceIte] at eq
              erw [direct_distinct,direct,bind_ok] at eq
              simp only [bind_ok,uncurry,Lemma.eval.query.astep.lists.allocated,QueryWorld.branch_ok'] at eq
              have hdl : πs.eraseDups.length ≤ πs.length :=
                ((nodup_eraseDups πs).subperm fun _ hr => List.mem_eraseDups.mp hr).length_le
              refine spec_bind (first_with_storage P1 (v := alloc.vec.Vec.deref ds)
                (by rw [Lemma.Proofs.deref_val]; exact hds) (fun r hr => by
                  obtain ⟨h1, -, h2⟩ := places r (List.mem_eraseDups.mp hr)
                  exact ⟨h1, h2⟩) (by omega)
                (calls.first heap1 _ hK added (hdl.trans fits)) paid) ?_
              rintro ⟨r3,heap2,after⟩ (⟨funded,first,le,hK2,herr2,hok2⟩ | ⟨reason,no,stop⟩)
              case inr =>
                dsimp only at no
                subst r3
                simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
                exact .inr ⟨reason,rfl,stop⟩
              dsimp only at hK2 herr2 hok2
              simp only [Std.uncurry_apply_pair]
              dsimp only at first
              erw [first,bind_ok] at eq
              simp only [uncurry] at eq
              cases r3 with
              | Err e' =>
                cases herr2 e' rfl
                simp only [QueryWorld.branch_err',bind_ok, QueryWorld.from_residual_err', spec_ok]
                simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',uncurry] at eq
                exact .inl ⟨funded,eq.symm,hK.trans hK2, fun e'' he => by cases he; rfl, fun res hres => by cases hres⟩
              | Ok es =>
                obtain ⟨F, hF, hFp, hFw⟩ := hok2 es rfl
                have P2 := P1.mono hK2
                have Q2 := Q.mono (hK.trans hK2).1
                have hmemF : ∀ e ∈ F, e.place ∈ πs := fun e he =>
                  List.mem_eraseDups.mp (hFp ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
                have KF : KeyedFix w A gv R ⟨Φ, l⟩ F :=
                  { fix := ⟨by rw [hFp]; exact nodup_eraseDups πs,
                      fun e he => P.recs _ (places _ (hmemF e he)).1,
                      fun e he => P.goods _ (places _ (hmemF e he)).1, hFw⟩
                    given := fun e he => (places _ (hmemF e he)).1
                    absent := fun e he => (places _ (hmemF e he)).2.1
                    listIn := hρl
                    list := nt
                    looked := fun v ts h1 h2 => (looked v ts h1 h2).2.2
                    places := fun v ts h1 h2 r hr => by
                      rw [(looked v ts h1 h2).2.1] at hr
                      have : r ∈ F.map (·.place) := by rw [hFp]; exact List.mem_eraseDups.mpr hr
                      exact List.mem_map.mp this
                    room := fun v ts h1 h2 => by
                      rw [(looked v ts h1 h2).2.1]
                      have := (looked v ts h1 h2).1
                      omega }
                have Sr := keyed_searchAt F0 P2 Q2 hx KF hF (by
                  have := congrArg List.length hFp
                  simp only [List.length_map] at this
                  omega)
                simp only [QueryWorld.branch_ok',bind_ok]
                have fl : es.val.length ≤ budget := by
                  rw [hF.length_eq,← List.length_map (f := Entry.place),hFp]
                  exact hdl.trans fits
                dsimp only at le added
                refine spec_bind (calls.search after heap2 es F funded (by omega) fl KF.given Sr) ?_
                rintro ⟨res,heap3,more3,last⟩ (⟨done,ordinary,hpost⟩ | ⟨reason,no,stop⟩)
                case inr =>
                  dsimp only at no
                  subst res
                  simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
                  exact .inr ⟨reason,rfl,stop⟩
                dsimp only at hpost
                simp only [uncurry]
                dsimp only at ordinary
                simp only [QueryWorld.branch_ok',bind_ok] at eq
                erw [direct_search,ordinary,bind_ok] at eq
                simp only [uncurry,bind_ok] at eq
                cases res with
                | Err e' =>
                  simp only [QueryWorld.branch_err',bind_ok,
                    QueryWorld.from_residual_err', spec_ok]
                  simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',uncurry] at eq
                  refine .inl ⟨done,eq.symm,(hK.trans hK2).trans hpost.1, fun e'' he => ?_, fun res hres => by cases hres⟩
                  cases he
                  cases e' with
                  | Stop s => exact hpost.2
                  | Need q =>
                    obtain ⟨-, σ, ms, tl, -, -, hiff, -⟩ := hpost
                    obtain ⟨hσ, M, rs, o, k, hM, hs, hk, hpre⟩ :=
                      Sr.miss_step ((hiff σ).mp List.mem_cons_self)
                    exact absurd (keyed_wit_reads F0 P.recs P.goods KF hx hM hs hk
                      fun j hj r hr => (hpre j hj r hr).2) hσ
                | Ok g =>
                  obtain ⟨hK3, rfl, ⟨-, a, rs, hg, hex, hrd, -⟩, -⟩ := Sr.ok hpost
                  simp only [QueryWorld.branch_ok',bind_ok]
                  obtain ⟨res,into,hr1,hr2⟩ := spec_imp_exists (gathered_into_result_spec g)
                  rw [into,bind_ok,spec_ok]
                  simp only [QueryWorld.branch_ok',into,bind_ok,uncurry] at eq
                  refine .inl ⟨done,eq.symm,(hK.trans hK2).trans hK3, fun e'' he => (by cases he), fun res' hres' => ?_⟩
                  simp only [core.result.Result.Ok.injEq] at hres'
                  subst hres'
                  exact ⟨rfl, a, rs, by rw [hr1]; exact hg.1, by rw [hr2]; exact hg.2.1.1,
                    hg.2.1.2.1, keyed_wit_exact F0 P.recs P.goods KF hx hex,
                    fun _ ρ => (hrd ρ).trans (keyed_wit_read F0 P.recs P.goods KF hx ρ),
                    fun h => absurd h nt⟩

/-- **`keyed`** of `astep/lists.rs`: `unique` or `index` at `place`, its list at the node `lI`. -/
theorem keyed_spec (F0 : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l)
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom) :
    Lemma.Link.QueryLists.directKeyed heap look place lI more ⦃ r =>
      KeyedPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ ⟨Φ, l⟩ more r ⦄ := by
  obtain ⟨cost,budget,flow⟩ := direct_keys P hcap hmore place Φ x l
  unfold Lemma.Link.QueryLists.directKeyed
  refine spec_bind (keyed_with_storage flow trivial F0 P Q hl hx hcap hmore) ?_
  rintro ⟨res,h,m,s⟩ (⟨_,_,post⟩ | ⟨_,_,fail⟩)
  · exact (spec_ok _).mpr post
  · exact fail.elim

end Lemma.Link.QueryLists
