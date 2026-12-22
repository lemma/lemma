module
public import Proofs.Steps.ListsStepAppend
public import Proofs.Steps.ListsFound
public import Proofs.Steps.StepProject
public import Proofs.Steps.GivenSpecs
public import Proofs.Steps.GivenStep

/-! The rule of `first` and `last` (`step_end`): the first or the last thunk of
the list, taken with `element`, then forced. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

/-- The thunk of a list that `first` and `last` take. -/
def pickEnd (first : Bool) (ts : List Ir.Thunk) : Option Ir.Thunk :=
  if first then ts.head? else ts.getLast?

/-- The position of the element that `first` and `last` take, in a list of `n` elements. -/
def endIndex (first : Bool) (n : Nat) : Nat := if first then 0 else n - 1

theorem pickEnd_eq (first : Bool) (ts : List Ir.Thunk) :
    pickEnd first ts = ts[endIndex first ts.length]? := by
  cases first
  · simp [pickEnd, endIndex, List.getLast?_eq_getElem?]
  · simp [pickEnd, endIndex, List.head?_eq_getElem?]


/-- The selected thunk has the same outcome and reads as forcing it
independently. The list operand precedes any pending read. -/
theorem end_force_eq {h : eval.heap.Heap} {memo : eval.outcome.Memo}
    {t : Usize} {g : eval.reads.Forced} (p : eval.outcome.Place)
    (read : eval.reads.force h memo t = ok g) :
    ∃ s, eval.steps_lists.end_force directMap.planpremisesTableBufferSelfPlaceInst
      h memo p t () = ok (.Ok s,()) ∧
      match g with
      | .Need q => s = .Need q 0#usize
      | .Got rt o => ∃ rs : alloc.vec.Vec eval.outcome.Place, s = .Done rs o ∧
          rs.val = p :: rt.val := by
  unfold eval.reads.force at read
  obtain ⟨pick,run,rest⟩ := (HeapSpec.bind_eq_ok ..).mp read
  unfold eval.steps_lists.end_force
  simp only [run,bind_ok]
  cases pick with
  | Ok v =>
    cases ok_injective rest
    obtain ⟨rs,one,val⟩ := direct_one_read p
    exact ⟨.Done rs (.Val v),by simp [one,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rs,rfl,val⟩
  | Err q =>
    dsimp only at rest
    obtain ⟨hit,get,rest⟩ := (HeapSpec.bind_eq_ok ..).mp rest
    simp only [get,bind_ok]
    cases hit with
    | none =>
      cases ok_injective rest
      exact ⟨_,rfl,rfl⟩
    | some o =>
      dsimp only at rest
      obtain ⟨rt,single,rest⟩ := (HeapSpec.bind_eq_ok ..).mp rest
      cases ok_injective rest
      obtain ⟨rs,two,entries⟩ := spec_imp_exists (s1_two_places p q)
      obtain ⟨one,oneRun,entries1⟩ := spec_imp_exists (lb_one_read q)
      unfold eval.steps_lists.one_read at oneRun
      rw [single] at oneRun
      cases ok_injective oneRun
      refine ⟨.Done rs o,?_,rs,rfl,by rw [entries,entries1]⟩
      unfold eval.copies.two_places alloc.vec.Vec.with_capacity at two
      obtain ⟨rr,push,rest⟩ := (HeapSpec.bind_eq_ok ..).mp two
      simp [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,push,rest,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem end_force_char (hF : Helper.force) {ctx : eval.context.Ctx} {heap2 : eval.heap.Heap}
    {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry}
    (hE2 : StepEnvCore ctx heap2 c memo es)
    (t : Usize) (T : Ir.Thunk) (hT : ThunkRep ctx.program.exprs.nodes.val heap2 t.val T)
    (p : eval.outcome.Place) (π : Place)
    (hpp : PlaceRep ctx.program.exprs.nodes.val heap2 p π) :
    ∃ s, eval.steps_lists.end_force directMap.planpremisesTableBufferSelfPlaceInst
        heap2 memo p t () = ok (.Ok s,()) ∧
      match s with
      | .Need q _ => (∃ πq, PlaceRep ctx.program.exprs.nodes.val heap2 q πq) ∧
          ∀ πq, PlaceRep ctx.program.exprs.nodes.val heap2 q πq →
            ∃ e Φ', T = .pending e Φ' ∧ πq = ⟨Φ', e⟩ ∧ Memo.ofEntries es πq = none
      | .Done rs o => ∃ rt o', Forces (Memo.ofEntries es) T rt o' ∧
          DoneRep ctx.program.exprs.nodes.val heap2 rs o (π :: rt) o' := by
  obtain ⟨hgot,_,hneed,⟨g,hgr⟩,hgn⟩ := hF ctx heap2 c memo es t T hE2 hT
  obtain ⟨s,run,rel⟩ := end_force_eq p hgr
  refine ⟨s,run,?_⟩
  cases g with
  | Need q =>
    subst s
    exact ⟨hgn q hgr,hneed q hgr⟩
  | Got rt o =>
    obtain ⟨rs,rfl,hreads⟩ := rel
    obtain ⟨rs',o',hdr,hfor⟩ := hgot rt o hgr
    refine ⟨rs',o',hfor,?_,hdr.2⟩
    rw [hreads]
    exact .cons hpp hdr.1

theorem end_post {nodes : List ir.program.Node} {heap heap2 : eval.heap.Heap} {c : Ctx}
    {es : List Entry} {Φ : Frame} {le : Expr} {x : Value} {ts' : List Ir.Thunk} {first : Bool}
    {T : Ir.Thunk} (hg : Grew nodes heap heap2 3) (hx' : x.asList? = some ts') (hne : ts' ≠ [])
    (hpick : pickEnd first ts' = some T) (r : eval.outcome.Stepped × eval.heap.Heap)
    (hr : r.2 = heap2 ∧
      match r.1 with
      | .Need q _ => (∃ πq, PlaceRep nodes heap2 q πq) ∧
          ∀ πq, PlaceRep nodes heap2 q πq →
            ∃ e Φ', T = .pending e Φ' ∧ πq = ⟨Φ', e⟩ ∧ Memo.ofEntries es πq = none
      | .Done rs o => ∃ rt o', Forces (Memo.ofEntries es) T rt o' ∧
          DoneRep nodes heap2 rs o (⟨Φ, le⟩ :: rt) o') :
    Grew nodes heap r.2 3 ∧ ∃ ts, x.asList? = some ts ∧
      (ts = [] → ∃ rs o, r.1 = .Done rs o ∧
        DoneRep nodes r.2 rs o [⟨Φ, le⟩] (c.raise Φ .listNotEmpty)) ∧
      ∀ t, pickEnd first ts = some t →
        (∃ rt o' rs o, Forces (Memo.ofEntries es) t rt o' ∧ r.1 = .Done rs o ∧
          DoneRep nodes r.2 rs o (⟨Φ, le⟩ :: rt) o') ∨
        (∃ q k πq, r.1 = .Need q k ∧ PlaceRep nodes r.2 q πq ∧
          ∃ e Φ', t = .pending e Φ' ∧ πq = ⟨Φ', e⟩ ∧ Memo.ofEntries es πq = none) := by
  obtain ⟨hr2, hmatch⟩ := hr
  rw [hr2]
  refine ⟨hg, ts', hx', fun h => absurd h hne, fun t ht => ?_⟩
  rw [hpick] at ht
  cases ht
  cases hr1 : r.1 with
  | Need q k =>
    rw [hr1] at hmatch
    obtain ⟨⟨πq, hπq⟩, hmq⟩ := hmatch
    exact Or.inr ⟨q, k, πq, rfl, hπq, hmq πq hπq⟩
  | Done rs o =>
    rw [hr1] at hmatch
    obtain ⟨rt, o', hfor, hdr⟩ := hmatch
    exact Or.inl ⟨rt, o', rs, o, hfor, rfl, hdr⟩

theorem step_end_char (hF : Helper.force) (hR : GvRaise)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (place : eval.outcome.Place) (l : Usize) (first : Bool) (Φ : Frame) (le : Expr)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hle : ExprRep ctx.program.exprs.nodes.val l.val le) (hroom : ListRoom heap) :
    (∃ v, Memo.ofEntries es ⟨Φ, le⟩ = some (.val v) ∧ v.asList? = none ∧
      ∃ e, eval.steps_lists.step_end ctx heap memo place l first = .fail e) ∨
    eval.steps_lists.step_end ctx heap memo place l first ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 3 ∧
      match Memo.ofEntries es ⟨Φ, le⟩, r.1 with
      | none, .Need p _ => PlaceRep ctx.program.exprs.nodes.val r.2 p ⟨Φ, le⟩
      | some (.violation ss hs), .Done rs o =>
        DoneRep ctx.program.exprs.nodes.val r.2 rs o [⟨Φ, le⟩] (.violation ss hs)
      | some (.val v), s => ∃ ts, v.asList? = some ts ∧
          (ts = [] → ∃ rs o, s = .Done rs o ∧
            DoneRep ctx.program.exprs.nodes.val r.2 rs o [⟨Φ, le⟩]
              (c.raise Φ .listNotEmpty)) ∧
          ∀ t, pickEnd first ts = some t →
            (∃ rt o' rs o, Forces (Memo.ofEntries es) t rt o' ∧ s = .Done rs o ∧
              DoneRep ctx.program.exprs.nodes.val r.2 rs o (⟨Φ, le⟩ :: rt) o') ∨
            (∃ q k πq, s = .Need q k ∧ PlaceRep ctx.program.exprs.nodes.val r.2 q πq ∧
              ∃ e Φ', t = .pending e Φ' ∧ πq = ⟨Φ', e⟩ ∧ Memo.ofEntries es πq = none)
      | _, _ => False ⦄ := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hlo := list_operand_spec heap memo es place.frame l Φ le hmemo hwf hprog hΦ hle hroom
  unfold eval.steps_lists.step_end eval.steps_lists.try_step_end
  rcases hlo with ⟨v, hv, hn, e, he⟩ | hlo
  · left
    exact ⟨v, hv, hn, e, by simp [he]⟩
  · right
    obtain ⟨⟨lr, heap1⟩, hr, hh1, hmatch⟩ := spec_imp_exists hlo
    have hh1' : heap1 = heap := hh1
    subst hh1'
    simp only [hr, Std.bind_ok,uncurry]
    have hg0 : Grew ctx.program.exprs.nodes.val heap1 heap1 3 := (Grew.refl hwf).mono (by omega)
    cases lr with
    | Need p =>
      simp only [bind_ok,uncurry,spec_ok]
      refine ⟨hg0, ?_⟩
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hmatch; exact hmatch
      | some om => rw [hm] at hmatch; cases om <;> exact hmatch.elim
    | Pass p o =>
      obtain ⟨v,run,hv⟩ := direct_one_read p
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
      refine ⟨hg0, ?_⟩
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | val x => rw [hm] at hmatch; exact hmatch.elim
        | violation ss hs =>
          rw [hm] at hmatch
          have hv' : v.val = [p] := hv
          exact ⟨by rw [hv']; exact .cons hmatch.1 .nil, hmatch.2⟩
    | Elements p v n =>
      cases hm : Memo.ofEntries es ⟨Φ, le⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
        | val x =>
          rw [hm] at hmatch
          obtain ⟨hpp, hvx, ts', hx', hn, hlts⟩ := hmatch
          have hlen2 : heap1.cells.val.length + 3 < Usize.max := by have := hroom.slack; omega
          by_cases hn0 : n = 0#usize
          · have hts' : ts' = [] := by
              apply List.eq_nil_of_length_eq_zero
              rw [← hn, hn0]; rfl
            simp only [hn0, ↓reduceIte]
            obtain ⟨o2, heap2, hr2, hext2, hlen2', hcs2, hw2, hor⟩ :=
              hR ctx heap1 c place.frame Φ eval.heap.Requirement.ListNotEmpty .listNotEmpty
                ⟨hE.1.1, hE.2.1.1, hwf, hE.2.2.2.1, hE.2.1.2.2.2.2⟩ hΦ trivial
                (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]) hlen2 hroom.2
            obtain ⟨reads,run,hreads'⟩ := direct_one_read p
            simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
              plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsEndBuffer.empty_list,hr2,spec_ok]
            refine ⟨⟨hext2, hw2, by omega, fun _ => hcs2⟩, ts', hx',
              fun _ => ⟨reads, o2, rfl, ?_⟩, fun t ht => ?_⟩
            · exact ⟨by rw [hreads']; exact .cons (Lemma.Link.HeapSpec.heapExtends_place hext2 hpp) .nil, hor⟩
            · subst hts'; simp [pickEnd] at ht
          · have hne : ts' ≠ [] := by
              intro h
              apply hn0
              apply UScalar.eq_of_val_eq
              rw [hn, h]; rfl
            have hlpos : 0 < ts'.length := List.length_pos_of_ne_nil hne
            simp only [hn0, ↓reduceIte]
            obtain ⟨i,index,hi⟩ : ∃ i : Usize,
                (if first then ok 0#usize else n - 1#usize) = ok i ∧
                i.val = endIndex first ts'.length := by
              cases first
              · obtain ⟨i,sub,hi⟩ := spec_imp_exists (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
                exact ⟨i,sub,by simp [endIndex,hi,hn]⟩
              · exact ⟨_,rfl,rfl⟩
            have below : i.val < ts'.length := by
              rw [hi]
              unfold endIndex
              split <;> omega
            obtain ⟨⟨t,heap2⟩,read,hg2,hT⟩ := spec_imp_exists
              (element_spec heap1 v i x ts' hwf (by omega) hvx hx' below)
            have hE2 := Lemma.Link.ga_stepEnv_ext hE.core hg2.1 hg2.2.1
            obtain ⟨s,run,post⟩ := end_force_char hF hE2 t _ hT p ⟨Φ, le⟩
              (Lemma.Link.HeapSpec.heapExtends_place hg2.1 hpp)
            have hpick : pickEnd first ts' = some ts'[i.val] := by
              rw [pickEnd_eq,← hi,List.getElem?_eq_getElem below]
            simp only [index,direct_element read,run,uncurry,bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
            exact end_post (c := c) (es := es) (Φ := Φ) (le := le)
              (hg2.mono (by omega)) hx' hne hpick (s,heap2) ⟨rfl,post⟩

/-- The expression of `first` or of `last`. -/
def endExpr (first : Bool) (x : Expr) : Expr := if first then .first x else .last x

theorem end_step_none {c : Ctx} {M : Memo} (first : Bool) {Φ : Frame} {x : Expr} {o : Outcome}
    (hl : M ⟨Φ, x⟩ = some o) (hn : o.NoValue) : Step c M ⟨Φ, endExpr first x⟩ [⟨Φ, x⟩] o := by
  cases first
  · exact Step.lastNone hl hn
  · exact Step.firstNone hl hn

theorem end_step_empty {c : Ctx} {M : Memo} (first : Bool) {Φ : Frame} {x : Expr} {v : Value}
    (hl : M ⟨Φ, x⟩ = some (.val v)) (hv : v.asList? = some []) :
    Step c M ⟨Φ, endExpr first x⟩ [⟨Φ, x⟩] (c.raise Φ .listNotEmpty) := by
  cases first
  · exact Step.lastEmpty hl hv
  · exact Step.firstEmpty hl hv

theorem end_step_force {c : Ctx} {M : Memo} (first : Bool) {Φ : Frame} {x : Expr} {v : Value}
    {ts : List Ir.Thunk} {T : Ir.Thunk} {rt : List Place} {o : Outcome}
    (hl : M ⟨Φ, x⟩ = some (.val v)) (hv : v.asList? = some ts) (hp : pickEnd first ts = some T)
    (hf : Forces M T rt o) : Step c M ⟨Φ, endExpr first x⟩ (⟨Φ, x⟩ :: rt) o := by
  cases first
  · exact Step.last hl hv (by simpa [pickEnd] using hp) hf
  · cases ts with
    | nil => simp [pickEnd] at hp
    | cons a r =>
      simp only [pickEnd, ↓reduceIte, List.head?_cons, Option.some.injEq] at hp
      subst hp
      exact Step.first hl hv hf

theorem end_step_inv {c : Ctx} {M : Memo} (first : Bool) {Φ : Frame} {x : Expr} {rs : List Place}
    {o : Outcome} (h : Step c M ⟨Φ, endExpr first x⟩ rs o) :
    (M ⟨Φ, x⟩ = some o ∧ o.NoValue ∧ rs = [⟨Φ, x⟩]) ∨
    (∃ v, M ⟨Φ, x⟩ = some (.val v) ∧ v.asList? = some [] ∧ rs = [⟨Φ, x⟩] ∧
      o = c.raise Φ .listNotEmpty) ∨
    (∃ v ts T rt, M ⟨Φ, x⟩ = some (.val v) ∧ v.asList? = some ts ∧ pickEnd first ts = some T ∧
      Forces M T rt o ∧ rs = ⟨Φ, x⟩ :: rt) := by
  cases first
  · simp only [endExpr, Bool.false_eq_true, ↓reduceIte] at h
    cases h with
    | last hl hv ht hf => exact Or.inr (Or.inr ⟨_, _, _, _, hl, hv, by simpa [pickEnd] using ht, hf, rfl⟩)
    | lastEmpty hl hv => exact Or.inr (Or.inl ⟨_, hl, hv, rfl, rfl⟩)
    | lastNone hl hn => exact Or.inl ⟨hl, hn, rfl⟩
  · simp only [endExpr, ↓reduceIte] at h
    cases h with
    | first hl hv hf => exact Or.inr (Or.inr ⟨_, _, _, _, hl, hv, by simp [pickEnd], hf, rfl⟩)
    | firstEmpty hl hv => exact Or.inr (Or.inl ⟨_, hl, hv, rfl, rfl⟩)
    | firstNone hl hn => exact Or.inl ⟨hl, hn, rfl⟩




theorem end_first_read {c : Ctx} {M : Memo} (first : Bool) {Φ : Frame} {x : Expr} {rs : List Place}
    {o : Outcome} (h : Step c M ⟨Φ, endExpr first x⟩ rs o) : ∃ post, rs = ⟨Φ, x⟩ :: post := by
  rcases end_step_inv first h with ⟨_, _, h1⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, rt, _, _, _, _, h1⟩
  · exact ⟨[], h1⟩
  · exact ⟨[], h1⟩
  · exact ⟨rt, h1⟩

theorem end_need_ok {c : Ctx} {M M' : Memo} (first : Bool)
    (hext : ∀ x v, M x = some v → M' x = some v) {Φ : Frame} {x : Expr} {v : Value}
    {ts : List Ir.Thunk} {T : Ir.Thunk} {e' : Expr} {Φ' : Frame}
    (hm : M ⟨Φ, x⟩ = some (.val v)) (hv : v.asList? = some ts) (hp : pickEnd first ts = some T)
    (hT : T = .pending e' Φ') (hnone : M ⟨Φ', e'⟩ = none) {rs' : List Place} {o' : Outcome}
    (hstep : Step c M' ⟨Φ, endExpr first x⟩ rs' o') :
    ∃ pre post, rs' = pre ++ ⟨Φ', e'⟩ :: post ∧ M ⟨Φ', e'⟩ = none ∧ ∀ r ∈ pre, M r ≠ none := by
  have h1 := hext _ _ hm
  rcases end_step_inv first hstep with ⟨hl, hn, _⟩ | ⟨v', hl, hv', _⟩ | ⟨v', ts', T', rt, hl, hv', hp', hf, hrs⟩
  · rw [h1] at hl; cases hl; exact absurd rfl (hn v)
  · rw [h1] at hl; cases hl
    rw [hv] at hv'; cases hv'
    subst_vars
    simp [pickEnd] at hp
  · rw [h1] at hl; cases hl
    rw [hv] at hv'; cases hv'
    rw [hp] at hp'; cases hp'
    subst hT
    cases hf with
    | pending hh =>
      refine ⟨[⟨Φ, x⟩], [], by simp [hrs], hnone, ?_⟩
      intro r hr
      simp at hr; subst hr; rw [hm]; simp

theorem pickEnd_some (first : Bool) (ts : List Ir.Thunk) (h : ts ≠ []) :
    ∃ t, pickEnd first ts = some t := by
  cases ts with
  | nil => exact absurd rfl h
  | cons a r =>
    cases first
    · exact ⟨_, by simp only [pickEnd, Bool.false_eq_true, ↓reduceIte]; exact List.getLast?_eq_some_getLast (by simp)⟩
    · exact ⟨a, by simp [pickEnd]⟩


theorem stepAt_firstLast (hF : Helper.force) (hR : GvRaise) : StepRefines.firstLast := by
  apply stepAt_of_body
  intro ctx heap c memo es place π hE hpl hfam
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  obtain ⟨Φ, e⟩ := π
  have hΦ := hpl.1
  have hop := hpl.2
  simp only at hΦ hop
  obtain ⟨first, x, hex⟩ : ∃ first x, e = endExpr first x := by
    cases e <;> simp only [Fam.firstLast] at hfam
    · exact ⟨true, _, rfl⟩
    · exact ⟨false, _, rfl⟩
  subst hex
  obtain ⟨a, hle, hRe⟩ : ∃ a, ExprRep ctx.program.exprs.nodes.val a.val x ∧
      eval.steps.step ctx heap memo place 0#usize = eval.steps_lists.step_end ctx heap memo place a first := by
    cases first
    · simp only [endExpr, Bool.false_eq_true, ↓reduceIte] at hop
      cases hop
      rename_i a hn hx
      exact ⟨a, hx, step_eq_last hn⟩
    · simp only [endExpr, ↓reduceIte] at hop
      cases hop
      rename_i a hn hx
      exact ⟨a, hx, step_eq_first hn⟩
  rw [hRe]
  have hch := step_end_char hF hR hE place a first Φ x hΦ hle (listRoom_of_env hE)
  apply stepBody_of_char
  · intro s heap' hok
    rcases hch with ⟨v, hv, hn, e', he⟩ | hspec
    · rw [he] at hok; simp at hok
    · obtain ⟨⟨s0, h0⟩, hr0, hg, hpost⟩ := spec_imp_exists hspec
      have hrr : (s0, h0) = (s, heap') := by rw [hr0] at hok; simpa using hok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrr
      have hgl : h0.cells.val.length ≤ heap.cells.val.length + 3 := hg.2.2.1
      refine ⟨hg.1, hg.2.1, hg.2.2.2 hE.2.2.2.2.2.2.2.2, ?_⟩
      cases s0 with
      | Done rs o =>
        cases hm : Memo.ofEntries es ⟨Φ, x⟩ with
        | none => rw [hm] at hpost; exact hpost.elim
        | some om =>
          cases om with
          | violation ss hs =>
            rw [hm] at hpost
            exact ⟨_, _, hpost, end_step_none first hm (by simp [Outcome.NoValue]), by omega⟩
          | val v =>
            rw [hm] at hpost
            obtain ⟨ts, hv, hemp, hpk⟩ := hpost
            by_cases hts : ts = []
            · subst hts
              obtain ⟨rs1, o1, hs, hd⟩ := hemp rfl
              have hs' := eval.outcome.Stepped.Done.inj hs
              obtain ⟨rfl, rfl⟩ := hs'
              exact ⟨_, _, hd, end_step_empty first hm hv, by omega⟩
            · obtain ⟨t, ht⟩ := pickEnd_some first ts hts
              rcases hpk t ht with ⟨rt, o', rs1, o1, hfor, hs, hd⟩ | ⟨q, k, πq, hs, _⟩
              · have hs' := eval.outcome.Stepped.Done.inj hs
                obtain ⟨rfl, rfl⟩ := hs'
                exact ⟨_, _, hd, end_step_force first hm hv ht hfor, by omega⟩
              · cases hs
      | Need q k =>
        cases hm : Memo.ofEntries es ⟨Φ, x⟩ with
        | none =>
          rw [hm] at hpost
          refine ⟨⟨_, hpost⟩, by omega, fun πq hπq M' rs' o' hext' hstep => ?_⟩
          have : πq = ⟨Φ, x⟩ := Lists.placeFun hπq hpost
          subst this
          obtain ⟨post, hpost'⟩ := end_first_read first hstep
          exact ⟨[], post, by simpa using hpost', hm, by simp⟩
        | some om =>
          cases om with
          | violation ss hs => rw [hm] at hpost; exact hpost.elim
          | val v =>
            rw [hm] at hpost
            obtain ⟨ts, hv, hemp, hpk⟩ := hpost
            by_cases hts : ts = []
            · subst hts
              obtain ⟨rs1, o1, hs, hd⟩ := hemp rfl
              cases hs
            · obtain ⟨t, ht⟩ := pickEnd_some first ts hts
              rcases hpk t ht with ⟨rt, o', rs1, o1, hfor, hs, hd⟩ | ⟨q', k', πq, hs, hπq, e', Φ', hT, hπeq, hnone⟩
              · cases hs
              · have hq : q' = q := (eval.outcome.Stepped.Need.inj hs).1.symm
                subst hq
                refine ⟨⟨πq, hπq⟩, by omega, fun πq2 hπ2 M' rs' o' hext' hstep => ?_⟩
                have : πq2 = πq := Lists.placeFun hπ2 hπq
                subst this
                subst hπeq
                exact end_need_ok first hext' hm hv ht hT hnone hstep
  · rintro ⟨rs, o, hstep⟩
    rcases hch with ⟨v, hv, hn, e', he⟩ | hspec
    · exfalso
      rcases end_step_inv first hstep with ⟨hl, hn', _⟩ | ⟨v', hl, hv', _⟩ | ⟨v', ts, T, rt, hl, hv', _, _, _⟩
      · rw [hv] at hl; cases hl; exact hn' v rfl
      · rw [hv] at hl; cases hl; rw [hv'] at hn; cases hn
      · rw [hv] at hl; cases hl; rw [hv'] at hn; cases hn
    · obtain ⟨⟨s0, h0⟩, hr0, hext, hpost⟩ := spec_imp_exists hspec
      cases s0 with
      | Done rs1 o1 => exact ⟨rs1, o1, h0, hr0⟩
      | Need q k =>
        exfalso
        rcases end_step_inv first hstep with ⟨hl, hn', _⟩ | ⟨v', hl, hv', _⟩ | ⟨v', ts, T, rt, hl, hv', hpk, hfor, _⟩
        · rw [hl] at hpost
          cases o with
          | val x' => exact hn' x' rfl
          | violation ss hs => exact hpost.elim
        · rw [hl] at hpost
          obtain ⟨ts, hv, hemp, hpk⟩ := hpost
          rw [hv'] at hv; cases hv
          obtain ⟨rs1, o1, hs, hd⟩ := hemp rfl
          cases hs
        · rw [hl] at hpost
          obtain ⟨ts0, hv0, hemp, hpk0⟩ := hpost
          rw [hv'] at hv0; cases hv0
          rcases hpk0 T hpk with ⟨rt', o', rs1, o1, hfor', hs, hd⟩ | ⟨q', k', πq, hs, hπq, e', Φ', hT, hπeq, hnone⟩
          · cases hs
          · subst hT
            cases hfor with
            | pending hh => rw [hπeq] at hnone; rw [hnone] at hh; cases hh
  · rintro ⟨M', rs', o', hext, hstep⟩
    rcases hch with ⟨v, hv, hn, e', he⟩ | hspec
    · exfalso
      have h1 := hext _ _ hv
      rcases end_step_inv first hstep with ⟨hl, hn', _⟩ | ⟨v', hl, hv', _⟩ | ⟨v', ts, T, rt, hl, hv', _, _, _⟩
      · rw [h1] at hl; cases hl; exact hn' v rfl
      · rw [h1] at hl; cases hl; rw [hv'] at hn; cases hn
      · rw [h1] at hl; cases hl; rw [hv'] at hn; cases hn
    · obtain ⟨⟨s0, h0⟩, hr0, hext', hpost⟩ := spec_imp_exists hspec
      exact ⟨s0, h0, hr0⟩

end Lemma.Link.Lists
