module
public import Proofs.Steps.ListsBRun2
public import Proofs.Steps.ListsBSide

/-! Package S3 part B: `StepRefines.filter`, `StepRefines.sort` and `StepRefines.sumProduct`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

theorem lb_stepAt_of_body {fam : Expr → Prop}
    (h : ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c L memo es →
      PlaceRep ctx.program.exprs.nodes.val heap place π → fam π.expr →
      StepBody ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place 0#usize) heap) :
    StepAt fam := fun ctx heap c L memo es place π hE hpl hfam _ _ _ => h ctx heap c L memo es place π hE hpl hfam

theorem lb_stepAt_of_body_prem {fam : Expr → Prop}
    (h : ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
      (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
      StepEnv ctx heap c L memo es →
      PlaceRep ctx.program.exprs.nodes.val heap place π → fam π.expr →
      StepSide c (Memo.ofEntries es) π →
      StepBody ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place 0#usize) heap) :
    StepAt fam := fun ctx heap c L memo es place π hE hpl hfam _ _ hP => h ctx heap c L memo es place π hE hpl hfam hP

/-- The rule of a place of one of the four kinds. -/
theorem ew_stepBody {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (Φ : Frame) (e l body : Expr) (xl xb : Usize)
    (kind : eval.steps_lists.Kind) (F : List Thunk → List Value → Option Outcome)
    (g : Nat → Nat)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val e)
    (hl : ExprRep ctx.program.exprs.nodes.val xl.val l)
    (hb : ExprRep ctx.program.exprs.nodes.val xb.val body)
    (hg : ∀ n, g n ≤ 4 * n + 3) (S : List Value → Prop)
    (hTail : EWTailSpec ctx heap place kind F g S)
    (hS : ∀ x ts' os' xs, Memo.ofEntries es ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts' →
      Gets (Memo.ofEntries es) (elementPlaces e Φ ts' body) os' →
      os'.mapM Outcome.value? = some xs → S xs)
    (hdisp : eval.steps.step ctx heap memo place 0#usize =
      eval.steps_lists.step_elementwise ctx heap memo place { l := xl, expr := xb } kind 0#usize)
    (hiff : ∀ M rs o, Step c M ⟨Φ, e⟩ rs o ↔ EWRule M Φ e l body F rs o) :
    StepBody ctx.program.exprs.nodes.val c es ⟨Φ, e⟩ (eval.steps.step ctx heap memo place 0#usize) heap := by
  rw [hdisp]
  have hrun := ew_run hE place Φ e l body xl xb kind F g hΦ hop hl hb hg S hTail hS
  apply stepBody_of_char
  · intro s heap' hR
    rcases hrun with ⟨hN, e', hfail⟩ | hspec
    · rw [hfail] at hR; simp at hR
    · obtain ⟨r, hr, hpost⟩ := spec_imp_exists hspec
      rw [hr] at hR
      have hrr : r = (s, heap') := by simpa using hR
      subst hrr
      obtain ⟨hext, hwf, hsm, hm⟩ := hpost
      refine ⟨hext, hwf, hsm, ?_⟩
      cases s with
      | Done rs o =>
        obtain ⟨rs', o', hd, hrule, hlen⟩ := hm
        exact ⟨rs', o', hd, (hiff _ _ _).mpr hrule, hlen⟩
      | Need q =>
        obtain ⟨hex, hlen, hcond⟩ := hm
        have hlen' : heap'.cells.val.length ≤ heap.cells.val.length + 3 := hlen
        refine ⟨hex, by omega, fun πq hπq M' rs' o' hext' hstep => ?_⟩
        exact hcond πq hπq M' rs' o' hext' ((hiff _ _ _).mp hstep)
  · rintro ⟨rs, o, hstep⟩
    rcases hrun with ⟨hN, e', hfail⟩ | hspec
    · exact absurd ((hiff _ _ _).mp hstep) (hN _ (fun x v h => h) rs o)
    · obtain ⟨⟨s, heap'⟩, hr, hpost⟩ := spec_imp_exists hspec
      obtain ⟨hext, hwf, hsm, hm⟩ := hpost
      cases s with
      | Done rs1 o1 => exact ⟨rs1, o1, heap', hr⟩
      | Need q =>
        exfalso
        obtain ⟨⟨πq, hπq⟩, hlen, hcond⟩ := hm
        obtain ⟨pre, post, h1, h2, h3⟩ := hcond πq hπq _ rs o (fun x v h => h)
          ((hiff _ _ _).mp hstep)
        obtain ⟨x, hx⟩ := Step.defd hstep πq (by rw [h1]; simp)
        rw [h2] at hx
        cases hx
  · rintro ⟨M', rs', o', hext, hstep⟩
    rcases hrun with ⟨hN, e', hfail⟩ | hspec
    · exact absurd ((hiff _ _ _).mp hstep) (hN M' hext rs' o')
    · obtain ⟨⟨s, heap'⟩, hr, hpost⟩ := spec_imp_exists hspec
      exact ⟨s, heap', hr⟩

theorem ewTailSpec_filter {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) (place : eval.outcome.Place) :
    EWTailSpec ctx heap place eval.steps_lists.Kind.Filter
      (fun ts vs => some (.val (.list (keep ts vs)))) (fun _ => 1) (fun _ => True) := by
  rintro ts vs reads1 ts' xs hts hvs hn hxl -
  right
  refine ⟨_, rfl, ?_⟩
  exact spec_mono (ewTail_filter hP place ts vs reads1 ts' xs hts hvs hn)
    (fun r ⟨o, heap3, hr, hor, hg⟩ => ⟨o, heap3, hr, hor, hg⟩)

theorem ewTailSpec_sort {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (desc : Bool) :
    EWTailSpec ctx heap place (eval.steps_lists.Kind.Sort desc)
      (fun ts vs => some (.val (.list (sortThunks desc ts vs)))) (fun _ => 1)
      (fun xs => ∃ K : Elem, K.Ordered ∧ ∀ x ∈ xs, x.OfElem K) := by
  rintro ts vs reads1 ts' xs hts hvs hn hxl hK
  right
  refine ⟨_, rfl, ?_⟩
  exact spec_mono (ewTail_sort hP place desc ts vs reads1 ts' xs hts hvs hn hK)
    (fun r ⟨o, heap3, hr, hor, hg⟩ => ⟨o, heap3, hr, hor, hg⟩)

theorem ewTailSpec_sum {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (Φ : Frame)
    (ty : ir.syntax.Elem) (T : Elem)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hT : ElemRep ty T) :
    EWTailSpec ctx heap place (eval.steps_lists.Kind.Sum ty)
      (fun _ vs => sumOut c Φ T vs) (fun n => 4 * n + 1) (FoldSide .add T) := by
  intro ts vs reads1 ts' xs hts hvs hn hxl hside
  exact ewTail_sum hP place Φ ty T ts vs reads1 xs hΦ hT hvs hside

theorem ewTailSpec_product {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (hP : PureEnv ctx heap c) (place : eval.outcome.Place) (Φ : Frame)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ) :
    EWTailSpec ctx heap place eval.steps_lists.Kind.Product
      (fun _ vs => productOut c Φ vs) (fun n => 4 * n + 3) (fun xs => ∃ T, FoldSide .mul T xs) := by
  intro ts vs reads1 ts' xs hts hvs hn hxl hside
  obtain ⟨T, hside⟩ := hside
  exact ewTail_product hP place Φ ts vs reads1 xs hΦ hvs T hside

theorem filter_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hE : StepEnv ctx heap c L memo es)
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : Fam.filter π.expr)
    : StepBody ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place 0#usize) heap := by
  obtain ⟨Φ, e⟩ := π
  have hΦ := hpl.1
  simp only at hΦ
  cases e <;> simp only [Fam.filter] at hfam
  case filter le ce =>
    have hop := hpl.2
    simp only at hop
    cases hpl.2 with
    | filter hn hx hy =>
      exact ew_stepBody hE place Φ (.filter le ce) le ce _ _ eval.steps_lists.Kind.Filter _ _
        hΦ hop hx hy (fun n => by omega) _ (ewTailSpec_filter (lb_pureEnv_self hE) place)
        (fun _ _ _ _ _ _ _ _ => trivial)
        (step_eq_filter hn) (fun M rs o => ew_filter_iff c M Φ le ce rs o)

theorem stepAt_filter : StepRefines.filter := by
  apply lb_stepAt_of_body
  intro ctx heap c L memo es place π hE hpl hfam
  exact filter_body hE hpl hfam

theorem sort_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hE : StepEnv ctx heap c L memo es)
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : Fam.sort π.expr)
  (sort : ∀ l k dir, π.expr = .sort l k dir → ∀ (x : Value) (ts : List Thunk) (os : List Outcome)
    (xs : List Value), Memo.ofEntries es ⟨π.frame, l⟩ = some (.val x) → x.asList? = some ts →
    Gets (Memo.ofEntries es) (elementPlaces (.sort l k dir) π.frame ts k) os → os.mapM Outcome.value? = some xs →
    ∃ K : Elem, K.Ordered ∧ ∀ x ∈ xs, x.OfElem K)
    : StepBody ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place 0#usize) heap := by
  obtain ⟨Φ, e⟩ := π
  have hΦ := hpl.1
  simp only at hΦ
  cases e <;> simp only [Fam.sort] at hfam
  case sort le ke dir =>
    have hop := hpl.2
    simp only at hop
    cases hpl.2 with
    | sort hn hx hy =>
      rename_i d
      cases d with
      | Asc =>
        exact ew_stepBody hE place Φ (.sort le ke (directionIr .Asc)) le ke _ _
          (eval.steps_lists.Kind.Sort false) _ _
          hΦ hop hx hy (fun n => by omega) _ (ewTailSpec_sort (lb_pureEnv_self hE) place false)
          (sort _ _ _ rfl)
          (step_eq_sort hn) (fun M rs o => ew_sort_iff c M Φ le ke (directionIr .Asc) rs o)
      | Desc =>
        exact ew_stepBody hE place Φ (.sort le ke (directionIr .Desc)) le ke _ _
          (eval.steps_lists.Kind.Sort true) _ _
          hΦ hop hx hy (fun n => by omega) _ (ewTailSpec_sort (lb_pureEnv_self hE) place true)
          (sort _ _ _ rfl)
          (step_eq_sort hn) (fun M rs o => ew_sort_iff c M Φ le ke (directionIr .Desc) rs o)

theorem stepAt_sort : StepRefines.sort := by
  apply lb_stepAt_of_body_prem
  intro ctx heap c L memo es place π hE hpl hfam hEx
  exact sort_body hE hpl hfam hEx.sort

theorem sumProduct_body {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hE : StepEnv ctx heap c L memo es)
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : Fam.sumProduct π.expr)
  (sum : ∀ l b ty, π.expr = .sum l b ty → ∀ (x : Value) (ts : List Thunk) (os : List Outcome)
    (xs : List Value), Memo.ofEntries es ⟨π.frame, l⟩ = some (.val x) → x.asList? = some ts →
    Gets (Memo.ofEntries es) (elementPlaces (.sum l b ty) π.frame ts b) os → os.mapM Outcome.value? = some xs →
    Lists.FoldSide .add ty xs)
  (product : ∀ l b, π.expr = .product l b → ∀ (x : Value) (ts : List Thunk) (os : List Outcome)
    (xs : List Value), Memo.ofEntries es ⟨π.frame, l⟩ = some (.val x) → x.asList? = some ts →
    Gets (Memo.ofEntries es) (elementPlaces (.product l b) π.frame ts b) os → os.mapM Outcome.value? = some xs →
    ∃ T, Lists.FoldSide .mul T xs)
    : StepBody ctx.program.exprs.nodes.val c es π (eval.steps.step ctx heap memo place 0#usize) heap := by
  obtain ⟨Φ, e⟩ := π
  have hΦ := hpl.1
  simp only at hΦ
  cases e <;> simp only [Fam.sumProduct] at hfam
  case sum le be ty =>
    have hop := hpl.2
    simp only at hop
    cases hpl.2 with
    | sum hn hx hy ht =>
      exact ew_stepBody hE place Φ (.sum le be ty) le be _ _ (eval.steps_lists.Kind.Sum _)
        (fun _ vs => sumOut c Φ ty vs) (fun n => 4 * n + 1)
        hΦ hop hx hy (fun n => by omega) _
        (ewTailSpec_sum (lb_pureEnv_self hE) place Φ _ ty hΦ ht)
        (sum _ _ _ rfl)
        (step_eq_sum hn) (fun M rs o => ew_sum_iff c M Φ le be ty rs o)
  case product le be =>
    have hop := hpl.2
    simp only at hop
    cases hpl.2 with
    | product hn hx hy =>
      exact ew_stepBody hE place Φ (.product le be) le be _ _ eval.steps_lists.Kind.Product
        (fun _ vs => productOut c Φ vs) (fun n => 4 * n + 3)
        hΦ hop hx hy (fun n => by omega) _
        (ewTailSpec_product (lb_pureEnv_self hE) place Φ hΦ)
        (product _ _ rfl)
        (step_eq_product hn) (fun M rs o => ew_product_iff c M Φ le be rs o)

theorem stepAt_sumProduct : StepRefines.sumProduct := by
  apply lb_stepAt_of_body_prem
  intro ctx heap c L memo es place π hE hpl hfam hEx
  exact sumProduct_body hE hpl hfam hEx.sum hEx.product

end Lemma.Link.Lists
