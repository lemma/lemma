module

public import Proofs.Query.DirectCompute
public import Proofs.Query.ShareGuard
public import Proofs.Query.WorldForce
public import Proofs.Query.ComputeSpecs
public import Proofs.QueryRecordSource

/-! **`World::compute`** (`world.rs`) at a good place of a stage of the query (`Stage`): the exact record of the place (`compute_spec`), from the contracts of its rules
(`ComputeSpecs`) and `Record.aRecord_rep`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.WorldId (from_err)
open plan.occurrences.Direct.Insts

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {π : Place}

/-! ## The sets of the record as lists -/

theorem forall₂_choose {α β : Type} {g : α → β → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, g x y) → ∃ ys, List.Forall₂ g xs ys
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys⟩ := forall₂_choose fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, .cons hy hys⟩

theorem forall₂_mem {α β : Type} {g : α → β → Prop} (hg : ∀ x y y', g x y → g x y' → y = y')
    {xs : List α} {ys : List β} (h : List.Forall₂ g xs ys) (y : β) :
    y ∈ ys ↔ ∃ x ∈ xs, g x y := by
  induction h with
  | nil => simp
  | @cons a b _ _ h1 _ ih =>
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, hy⟩)
      · exact ⟨a, List.mem_cons_self, h1⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hy⟩
    · rintro ⟨x, hx, hy⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (hg _ _ _ hy h1)
      · exact Or.inr ⟨x, hx, hy⟩

/-- The record `r` of the Rust stands for the exact record of the place `π` (`RecAt`), and each of its
elements comes from one of `R` or `E`, or is of its own rep (`Sourced`). -/
def SourcedRec (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (w : Late.World) (R E : Place → ARec) (π : Place)
    (r : eval.query.table.Record) : Prop :=
  ∃ a, RecAt nodes heap ps ws w π r a ∧ Sourced w R E a

theorem SourcedRec.exact {heap : eval.heap.Heap} {ps : List Place} {ws : eval.query.ways.Ways}
    {r : eval.query.table.Record} (h : SourcedRec nodes heap ps ws w R E π r) :
    ExactRec nodes heap ps ws w π r := ⟨h.choose, h.choose_spec.1⟩

/-- **The record of the Rust** whose parts stand for those of an exact record is exact, with room to
be copied. -/
theorem exactRec_of {heap : eval.heap.Heap} {ps : List Place} {ws : eval.query.ways.Ways}
    (hfit : Fit heap 0) (hpl : ps.length ≤ heapRoom)
    (hwl : ws.ways.val.length ≤ heapRoom) {r : eval.query.table.Record} {a : ARec}
    (ha : Late.ARec.Rep w π a) (hsrc : Sourced w R E a) (h1 : RepOf nodes heap r.rep a.rep)
    (h2 : ThunksOf nodes heap r.elems (· ∈ a.elems)) (h3 : PlacesOf ps r.families (· ∈ a.families))
    {S1 S2 : Place → Prop} (h4 : PlacesOf ps r.reads S1) (h5 : WaysOf ps ws r.ways S2)
    (h6 : ∀ ρ, ρ ∈ a.reads ↔ S1 ρ ∨ S2 ρ) (h7 : r.global = a.global) :
    SourcedRec nodes heap ps ws w R E π r := by
  have l2 := h2.length
  have l3 := h3.length
  have l4 := h4.length
  obtain ⟨C, hC, hCs⟩ := h1
  have l1 := repRep_size hC
  obtain ⟨xs, hxs, hxt, hxE⟩ := h2
  obtain ⟨ts, hts⟩ := forall₂_choose hxt
  obtain ⟨fs, hfs, hfl, hfE⟩ := h3
  obtain ⟨qs, hqs⟩ := forall₂_choose (g := fun i ρ => ps[i]? = some ρ) (xs := fs)
    fun x hx => ⟨_, List.getElem?_eq_getElem (hfl x hx)⟩
  obtain ⟨rs, hrs, hrl, hrE⟩ := h4
  obtain ⟨ys, hys, hyl, hyE⟩ := h5
  have hsame : ARec.Same ⟨C, ts, qs, a.reads, a.global⟩ a := by
    refine ⟨hCs, fun t => ?_, fun σ => ?_, fun _ => Iff.rfl, rfl⟩
    · have h := forall₂_mem (g := fun i t => ThunkRep nodes heap i t)
        (fun _ _ _ h h' => Lists.thunkFun h _ h') hts t
      exact h.trans (hxE t).symm
    · have h := forall₂_mem (g := fun i ρ => ps[i]? = some ρ)
        (fun _ _ _ h h' => Option.some.inj (h.symm.trans h')) hqs σ
      exact h.trans (hfE σ).symm
  refine ⟨⟨C, ts, qs, a.reads, a.global⟩, ⟨⟨hC, ⟨xs, hxs, hts⟩, ⟨fs, hfs, hqs⟩,
    ⟨rs, ys, hrs, hys, hrl, fun ρ => ?_⟩, h7⟩, Lemma.Ir.ARec.Rep.of_same hsame ha, fun j hj => ?_, ?_⟩,
    fun t ht => (hsrc t ((hsame.2.1 t).mp ht)).imp_right fun h => h.imp_right fun h => h.imp_right
      fun ⟨v, hv, h⟩ => ⟨v, (Lemma.Link.QueryTable.listsOf_same hCs v).mpr hv, h⟩⟩
  · show ρ ∈ a.reads ↔ _
    rw [h6 ρ, hrE ρ, hyE ρ]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨x, h, Or.inl hx⟩
      · exact ⟨i, hi, Or.inr h⟩
    · rintro ⟨i, hi, h | h⟩
      · exact Or.inl ⟨i, h, hi⟩
      · exact Or.inr ⟨i, hi, h⟩
  · rw [hys.1] at hj
    exact hyl j hj
  · have l5 : r.ways.items.val.length ≤ ws.ways.val.length := by
      rw [idSetRep_length hys]
      exact nodup_lt_length hys.2.1 hyl
    have e1 : ts.length = r.elems.items.val.length := by rw [← hts.length_eq, idSetRep_length hxs]
    have e2 : qs.length = r.families.items.val.length := by
      rw [← hqs.length_eq, idSetRep_length hfs]
    have hbig := usize_big
    unfold Fit at hfit
    unfold recSize ARec.size
    dsimp only
    omega

/-! ## The record -/

/-- A place that reading a unit of a supplied value reads: the place is a `given` that no argument
binds. -/
theorem supRead_given {w : Late.World} {ρ : Place} (h : SupRead w π ρ) :
    ¬ Place.Flows π ρ ∧ ∃ l fb, π.expr = .given l fb := by
  obtain ⟨Φ, l, fb, D, m, rv, f, rs, rfl, hb, -⟩ := h
  refine ⟨?_, l, fb, rfl⟩
  rintro ⟨e, Ψ, he, -⟩
  simp only at he
  rw [hb] at he
  cases he

/-- The places that `elements` passes on are the same with the units that a supplied value names
among the reads. -/
theorem elemSrcs_reads {w : Late.World} {rd rd' : List Place}
    (h : ∀ ρ, ρ ∈ rd' ↔ ρ ∈ rd ∨ SupRead w π ρ) (ρ : Place) :
    ρ ∈ elemSrcs w R π rd' ↔ ρ ∈ elemSrcs w R π rd := by
  have h1 : ρ ∈ passSrc π rd' ↔ ρ ∈ passSrc π rd := by
    simp only [passSrc, List.mem_filter, decide_eq_true_eq, h]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_right fun h1 => (supRead_given h1).1 h2, h2⟩,
      fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩⟩
  have h2 : ρ ∈ memberSrc w R π rd' ↔ ρ ∈ memberSrc w R π rd := by
    unfold memberSrc
    split
    · rename_i e l ds ty heq
      simp only [List.mem_filter, decide_eq_true_eq, h]
      refine and_congr_right fun _ => ⟨fun h => h.resolve_right fun h => ?_, Or.inl⟩
      obtain ⟨-, l', fb, h⟩ := supRead_given h
      rw [heq] at h
      cases h
    · exact Iff.rfl
  simp only [elemSrcs, List.mem_append, h1, h2]

/-- The places whose records `compute` adds: the fallback, and those of `elements`. -/
theorem mem_srcs {w : Late.World} {rd rd' : List Place}
    (h : ∀ ρ, ρ ∈ rd' ↔ ρ ∈ rd ∨ SupRead w π ρ) (ρ : Place) :
    ρ ∈ srcs w R π rd' ↔ ρ ∈ fallbackSrc w R π ∨ ρ ∈ elemSrcs w R π rd := by
  rw [← elemSrcs_reads h]
  simp only [srcs, elemSrcs, List.mem_append]
  tauto

/-- What the rules of `compute` before `elements` give makes the rep of the record exact. -/
theorem compute_rep_exact (hS : Stage c w) (hg : Late.GoodP w c.ann π) {C : ARep}
    {sr : List Place} (hst : StepHyp w π C sr)
    (hU : UsesL w R π) (hT : LateTable w R E) :
    Exact (Late.MayOut w π) (aComputeRep w C R E π) := by
  obtain ⟨S, hC, hS1, hS2, -, -, hS3⟩ := hst
  have F := hS.fam
  exact aComputeRep_exact hC hS1 hS2 hS3
    { elem := fun lp hl => ⟨hU.elemList lp hl, (hU.elemList lp hl).readyCovered,
        fun e Ψ h => hT.pRep fun hc => hU.elemElems hc lp hl e Ψ h⟩
      pick := hU.pickList
      pickElems := fun l hx hm => ⟨hU.pickList l hx, (hU.pickList l hx).readyCovered,
        fun e Ψ h => hT.pRep fun hc => hU.pickElems hc l hx hm e Ψ h⟩
      bodyList := hU.bodyList
      body := hU.body
      changes := fun l b hb => F.fix _ (F.ranked.operand (l := l) hg (Or.inl (by simp [hb]))).1 }

/-- The fields of `Record.Hyp` from what the rules of `compute` give. `rd` are the places read but
for the units that a supplied value names. -/
theorem hyp_of (hS : Stage c w) (hg : Late.GoodP w c.ann π) {C : ARep}
    {sr ur rd : List Place} (hst : StepHyp w π C sr)
    (hur : ∀ ρ, ρ ∈ ur ↔ SupRead w π ρ)
    (hrd : ∀ ρ, ρ ∈ readsOf w sr ur R π ↔
      ρ ∈ rd ∨ SupRead w π ρ)
    (hU : UsesL w R π) (hT : LateTable w R E)
    (hfb : ∀ l e, π.expr = .given l (some e) → π.frame.instance.argument l = none →
      w.ctx.req (π.frame.keyOf l) = none →
      Late.ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩))
    (hE : ElemUses w R π rd) :
    ∃ S, Hyp w c.ann S C sr ur R E π := by
  obtain ⟨S, hC, hS1, hS2, hsrAll, hsr, hS3⟩ := hst
  have F := hS.fam
  have hcomp : ∀ ρ, Late.MayRead' w π ρ → ¬ Late.OpenGiven w π →
      (∀ l fb, π.expr = .given l fb → ¬ SupRead w π ρ) → ρ ∈ rd := by
    intro ρ h hn hns
    rcases reads_complete F hU hsrAll hur h with h | h
    · rcases (hrd ρ).mp h with h | h
      · exact h
      · obtain ⟨-, l, fb, he⟩ := supRead_given h
        exact absurd h (hns l fb he)
    · exact absurd (openRead_openGiven h.2) hn
  refine ⟨S,
    { F := F
      good := hg
      rows := hS.pinned
      st := hC
      S1 := hS1
      S2 := hS2
      S3 := hS3
      table := hT
      srAll := hsrAll
      sr := hsr
      ur := hur
      uses :=
        { hU with
          pass := fun ρ h hf => hE.pass ρ (hcomp ρ h (fun hn => openGiven_noFlow hn hf)
            fun _ _ _ hs => (supRead_given hs).1 hf) hf
          operand := hE.operand
          member := fun e l ds ty j m he hj hm h => hE.member e l ds ty j m he hj hm
            (hcomp _ h (fun hn => ?_) fun l' fb he' => ?_)
          fallback := hfb
          endElem := hE.endElem
          findCond := hE.findCond
          findElem := hE.findElem } }⟩
  · obtain ⟨l', fb, he'⟩ := openGiven_expr hn
    rw [he] at he'
    cases he'
  · rw [he] at he'
    cases he'

/-! ## The reads of a place -/

/-- The reads of the record, with those of the units that a supplied value names apart. -/
theorem readsOf_mem {sr ur : List Place} (hur : ∀ ρ, ρ ∈ ur ↔ SupRead w π ρ) (ρ : Place) :
    ρ ∈ readsOf w sr ur R π ↔
      ρ ∈ sr ++ elemReads w R π ++ pickReads w R π ++ bodyReads R π ++ keyReads w R π ∨
        SupRead w π ρ := by
  rw [← hur ρ]
  simp only [readsOf, List.mem_append]
  tauto

/-- What the rules before `elements` read is read by the place. -/
theorem stepReads_may (hS : Stage c w) (hg : Late.GoodP w c.ann π) {C : ARep} {sr : List Place}
    (hst : StepHyp w π C sr) (hU : UsesL w R π) {ρ : Place}
    (hρ : ρ ∈ sr ++ elemReads w R π ++ pickReads w R π ++ bodyReads R π ++ keyReads w R π) :
    Late.MayRead' w π ρ := by
  simp only [List.mem_append] at hρ
  refine mayReadOwn_mayRead ?_
  rcases hρ with (((h | h) | h) | h) | h
  · obtain ⟨S, -, -, -, -, hsr', -⟩ := hst
    obtain ⟨M, rs, o, h1, h2, h3⟩ := hsr' ρ h
    exact .step h1 h2 h3
  · exact elemReads_own hU h
  · exact pickReads_own hU h
  · exact bodyReads_own hS.fam hg hU h
  · exact keyReads_own hU h


/-- The place `ρ` is read late by the rules of `π` in a world with late reads: a pending element of the
list of an unknown element or of a list picked from that may still change, or the member of the
instance at `rowPath` that the operand of a projection may be (`lateSrc`). -/
def LateRead (w : Late.World) (π ρ : Place) : Prop :=
  (∃ lp, elemList? π = some lp ∧ Late.ElemFrom w lp (.pending ρ.expr ρ.frame)) ∨
  (∃ l, π.expr.picksFrom? = some l ∧ Late.MayBePresent w ⟨π.frame, l⟩ ∧
    Late.ElemFrom w ⟨π.frame, l⟩ (.pending ρ.expr ρ.frame)) ∨
  ∃ e l ds ty J, π.expr = .project e l ds ty ∧ Late.MayBePresent w ⟨π.frame, e⟩ ∧
    Late.MayOut w ⟨π.frame, e⟩ (.val (.inst J)) ∧ J.path = rowPath ∧ memberPlace? w l J = some ρ

theorem lateSrc_of {ρ : Place} (hU : UsesL w R π)
    (hO : ∀ e l ds ty, π.expr = .project e l ds ty →
      Late.ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩)) (h : LateRead w π ρ) : ρ ∈ lateSrc w R π := by
  unfold lateSrc
  rcases h with ⟨lp, hl, h⟩ | ⟨l, hl, hm, h⟩ | ⟨e, l, ds, ty, J, he, hm, hJ, hp, hρ⟩
  · refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [hl]
    exact mem_pendingPlaces.mpr (pending_mem (hU.elemList lp hl) h)
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [hl, (Lemma.Ir.AbsStep.rep_isTop (hU.pickList l hl)).mpr hm, ↓reduceIte]
    exact mem_pendingPlaces.mpr (pending_mem (hU.pickList l hl) h)
  · refine List.mem_append_right _ ?_
    have hr := hO e l ds ty he
    simp only [he, (Lemma.Ir.AbsStep.rep_isTop hr).mpr hm, ↓reduceIte, List.mem_filterMap, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨J, ⟨(hr.insts J).mp hJ, hp⟩, hρ⟩

/-! ## `compute` -/

/-- The elements of the record that `compute` gives. -/
theorem mem_elems {w : Late.World} {C : ARep} {sr ur rd : List Place}
    (h : ∀ ρ, ρ ∈ readsOf w sr ur R π ↔ ρ ∈ rd ∨ SupRead w π ρ) (t : Thunk) :
    t ∈ (aCompute w C sr ur R E π).elems ↔
      ((False ∨ t ∈ suppliedEls w π ∨ t ∈ givenRowsEls w C π ∨
        ∃ ρ ∈ fallbackSrc w R π, t ∈ (R ρ).elems) ∨ t ∈ mapEls R π) ∨
      t ∈ elemsOfVals (listsOf (aComputeRep w C R E π)) ∨
      (∃ ρ ∈ elemSrcs w R π rd, t ∈ (R ρ).elems) ∨ t ∈ lateEls w R E π := by
  simp only [aCompute, directEls, List.mem_append, List.mem_flatMap, mem_srcs h,
    or_and_right, exists_or]
  generalize (∃ x ∈ fallbackSrc w R π, t ∈ (R x).elems) = p
  generalize (∃ x ∈ elemSrcs w R π rd, t ∈ (R x).elems) = q
  tauto

/-- The families of the record that `compute` gives. -/
theorem mem_families {w : Late.World} {C : ARep} {sr ur rd : List Place}
    (h : ∀ ρ, ρ ∈ readsOf w sr ur R π ↔ ρ ∈ rd ∨ SupRead w π ρ) (σ : Place) :
    σ ∈ (aCompute w C sr ur R E π).families ↔
      ((False ∨ ∃ ρ ∈ fallbackSrc w R π, σ ∈ (R ρ).families) ∨
        ∃ ρ ∈ elemSrcs w R π rd, σ ∈ (R ρ).families) ∨
      ((aComputeRep w C R E π).isTop = true ∧ ¬ RowsGiven w π) ∧ σ = π := by
  simp only [aCompute, List.mem_append, List.mem_flatMap, mem_srcs h, or_and_right,
    exists_or, List.mem_ite_nil_right, List.mem_singleton, false_or]

/-- The place itself is a family of its record when it may be present and its lists are not
concrete (`RowsGiven`). -/
theorem self_family_spec (hS : Stage c w) {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {id : Usize}
    (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 64) {rep : eval.query.table.Rep} {D B : ARep}
    (hD : RepRep nodes heap rep D) (same : (∃ P, D = .top P) ↔ B.isTop = true)
    {el : eval.query.world.Elems} {F : Place → Prop} (hF : PlacesOf ps el.families F) :
    eval.query.world.World.add_family Lemma_irEvalStepsApplicationBuffer directIds
      W heap id pi rep el () ⦃ x =>
        x.1 = .Ok () ∧ Lists.Grew nodes heap x.2.1 1 ∧
        x.2.2.1.elems = el.elems ∧ PlacesOf ps x.2.2.1.families fun σ =>
          F σ ∨ (B.isTop = true ∧ ¬ RowsGiven w π) ∧ σ = π ⦄ := by
  unfold eval.query.world.World.add_family
  refine spec_bind (rep_is_top_spec hD) ?_
  intro top test
  have htop := test.trans same
  cases top with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hnt : ¬ B.isTop = true := fun h => by cases htop.mpr h
    refine ⟨trivial, (Lists.Grew.refl A.known.wf).mono (by omega), trivial, hF.congr fun σ => ?_⟩
    simp only [hnt, Bool.false_eq_true, false_and, or_false]
  | true =>
    simp only [↓reduceIte]
    have ht := htop.mp rfl
    refine spec_bind (rows_given_spec hS A hfit) ?_
    rintro ⟨r, heap10, ⟨⟩⟩ ⟨⟨b1, rfl, hb1⟩, hg10⟩
    dsimp only at hb1 hg10
    simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases b1 with
    | true =>
      simp only [↓reduceIte, spec_ok]
      refine ⟨trivial, hg10, trivial, hF.congr fun σ => ?_⟩
      simp only [hb1.mp rfl, not_true_eq_false, and_false, false_and, or_false]
    | false =>
      have hnr : ¬ RowsGiven w π := fun h => by cases hb1.mpr h
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨⟨b2, is⟩, hie, his⟩ := spec_imp_exists
        (hF.insert A.known.core.placesRoom A.at_)
      rw [direct_insert_id,hie]
      simp only [uncurry,bind_ok,spec_ok]
      refine ⟨trivial, hg10, trivial, his.congr fun σ => ?_⟩
      simp only [ht, hnr, not_false_eq_true, true_and]


set_option maxHeartbeats 4000000 in
/-- **`World::compute`** at a good place in its known world: the exact record of the place. -/
theorem compute_known (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {id : Usize}
    (K : Known nodes c w R E id.val W heap ps) (hπ : ps[id.val]? = some π)
    (hg : Late.GoodP w c.ann π) :
    WorldStorage.directCompute W heap id ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2 fun t ps' =>
        (∃ full, Resolves w r.2.1 t full ∧ (t.shared = true → t.elems.items.val = []) ∧ SourcedRec nodes r.2.2 ps' r.2.1.ways w R E π full) ∧
        (w.cut → ∀ ρ, LateRead w π ρ → InLater r.2.1 ps' ρ) ∧ Fit r.2.2 0 ⦄ := by
  have hW := K.core
  unfold WorldStorage.directCompute
  refine spec_bind (Pₘ := fun r =>
    Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2.1 fun t ps' =>
      (∃ full, Resolves w r.2.1 t full ∧ (t.shared = true → t.elems.items.val = []) ∧ SourcedRec nodes r.2.2.1 ps' r.2.1.ways w R E π full) ∧
      (w.cut → ∀ ρ, LateRead w π ρ → InLater r.2.1 ps' ρ) ∧ Fit r.2.2.1 0) ?_ ?_
  swap
  · rintro ⟨r,t,g,⟨⟩⟩ h
    simpa only [uncurry,spec_ok] using h
  unfold eval.query.world.World.try_compute
  refine spec_bind (world_room_spec hW) ?_
  intro r0 hr0
  cases r0 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    subst hr0
    rfl
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine spec_bind (placeTable_place_spec hW.table hπ) ?_
  rintro pi ⟨hpi, -⟩
  have A : At nodes c w R E id.val π pi W heap ps := ⟨K, hπ, hg, hpi⟩
  -- `named_by`
  rw [try_named_eq,Std.bind_assoc]
  refine spec_bind (named_by_spec hS hrep hδ A hr0.1) ?_
  rintro ⟨r1, W1, heap1⟩ hr1
  simp only [uncurry,bind_ok]
  cases r1 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact hr1.err
  | Ok t1 =>
  obtain ⟨known, ways⟩ := t1
  obtain ⟨ps1, n1, M1, K1, hknown, hways⟩ := hr1
  dsimp only at M1 K1 hknown hways
  have A1 := A.next M1 K1
  simp only [bind_ok]
  refine spec_bind (world_room_spec K1.core) ?_
  intro r2 hr2
  cases r2 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    subst hr2
    rfl
  | Ok _ =>
  simp only [bind_ok]
  -- `step_of`
  rw [WorldStorage.try_step_eq,Std.bind_assoc]
  refine spec_bind (step_of_spec hS hrep hδ A1 hr2.1 hknown) ?_
  rintro ⟨r3, W2, heap2⟩ hr3
  simp only [uncurry,bind_ok]
  cases r3 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact (hr3.err (Q' := _)).after M1
  | Ok a =>
  obtain ⟨ps2, n2, M2', K2, C, sr, hC, hsr, hst⟩ := hr3
  dsimp only at M2' K2 hC hsr
  have A2 := A1.next M2' K2
  have M2 := M1.trans M2'
  simp only [bind_ok]
  refine spec_bind (world_room_spec K2.core) ?_
  intro r4 hr4
  cases r4 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    subst hr4
    rfl
  | Ok _ =>
  simp only [bind_ok]
  have hCsize : C.size + 2 ≤ Usize.max := by
    have h1 := repRep_size hC
    have h2 := hr4.1
    have h3 := usize_big
    unfold Fit at h2
    omega
  obtain ⟨rep,cp,hrep0⟩ := spec_imp_exists (rep_copy_spec hC hCsize)
  obtain ⟨reads,ns,hreads0⟩ := spec_imp_exists idSet_new_spec
  rw [Lemma.Link.WorldStorage.inputs_eq _ _ cp ns, Std.bind_assoc]
  refine spec_bind (insert_ids_spec A2 (qs := alloc.vec.Vec.deref a.reads)
    (by simpa [alloc.vec.Vec.deref] using hsr) (PlacesOf.empty hreads0)) ?_
  rintro ⟨r5, W3, reads1, ⟨⟩⟩ hr5
  simp only [uncurry]
  cases r5 with
  | Err h =>
    simp only [uncurry, bind_ok, from_halt, spec_ok]
    exact hr5.err.after M2
  | Ok _ =>
  obtain ⟨ps3, n3, M3', K3, hreads1⟩ := hr5
  dsimp only at M3' K3 hreads1
  have A3 := A2.next M3' K3
  have M3 := M2.trans M3'
  simp only [uncurry, bind_ok]
  -- `given_rules`
  refine spec_bind (given_rules_spec hS hrep hδ A3 hr4.1 hC hst ⟨C, hrep0, ARep.Same.refl _⟩
    (el := { elems := reads, families := reads }) (T0 := fun _ => False) (F := fun _ => False)
    ⟨ThunksOf.empty hreads0, PlacesOf.empty hreads0⟩) ?_
  rintro ⟨r6, W4, heap3, rep1, el, ⟨⟩⟩ hr6
  simp only [uncurry]
  cases r6 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact hr6.err.after M3
  | Ok global =>
  obtain ⟨ps4, n4, M4', K4, hglobal, hrep1, hel, hfb⟩ := hr6
  dsimp only at M4' K4 hrep1 hel
  have A4 := A3.next M4' K4
  have M4 := M3.trans M4'
  have hreads4 := hreads1.mono M4'.step.places
  simp only [bind_ok]
  refine spec_bind (world_room_spec K4.core) ?_
  intro r7 hr7
  cases r7 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    subst hr7
    rfl
  | Ok _ =>
  simp only [bind_ok]
  -- `element_rules`
  refine spec_bind (element_rules_spec hS A4 hr7.1 hrep1 hreads4) ?_
  rintro ⟨r8, W5, heap4, rep2, reads2, ⟨⟩⟩ ⟨hh4, hr8⟩
  dsimp only at hh4 hr8
  subst hh4
  simp only [uncurry]
  cases r8 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact hr8.err.after M4
  | Ok _ =>
  obtain ⟨ps5, n5, M5', K5, hrep2, hreads2, hu1, hu2⟩ := hr8
  have A5 := A4.next M5' K5
  have M5 := M4.trans M5'
  simp only [bind_ok]
  -- `pick_rules`
  refine spec_bind (pick_rules_spec hS A5 hr7.1 hrep2 hreads2) ?_
  rintro ⟨r9, W6, heap5, rep3, reads3, ⟨⟩⟩ ⟨hh5, hr9⟩
  dsimp only at hh5 hr9
  subst hh5
  simp only [uncurry]
  cases r9 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact hr9.err.after M5
  | Ok _ =>
  obtain ⟨ps6, n6, M6', K6, hrep3, hreads3, hu3, hu4⟩ := hr9
  have A6 := A5.next M6' K6
  have M6 := M5.trans M6'
  simp only [bind_ok]
  -- `body_rules`
  refine spec_bind (body_rules_spec hS A6 hr7.1 hrep3 hreads3
    (hel.mono (heapExtends_refl _) (M5'.step.places.trans M6'.step.places))) ?_
  rintro ⟨r10, W7, heap6, rep4, reads4, el1, ⟨⟩⟩ hr10
  simp only [uncurry]
  cases r10 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact hr10.err.after M6
  | Ok _ =>
  obtain ⟨ps7, n7, M7', K7, hfit7, hrep4, hreads5, hel1, hu5, hu6⟩ := hr10
  dsimp only at M7' K7 hfit7 hrep4 hreads5 hel1
  have A7 := A6.next M7' K7
  have M7 := M6.trans M7'
  simp only [bind_ok]
  -- `key_rules`
  refine spec_bind (key_rules_spec hS A7 hfit7 hreads5) ?_
  rintro ⟨r11, W8, heap7, reads6, ⟨⟩⟩ hr11
  simp only [uncurry]
  cases r11 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact hr11.err.after M7
  | Ok _ =>
  obtain ⟨ps8, n8, M8', K8, hreads7, hu7, hu8⟩ := hr11
  dsimp only at M8' K8 hreads7
  have A8 := A7.next M8' K8
  have M8 := M7.trans M8'
  simp only [bind_ok]
  refine spec_bind (world_room_spec K8.core) ?_
  intro r12 hr12
  cases r12 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    subst hr12
    rfl
  | Ok _ =>
  simp only [bind_ok]
  have hU : UsesL w R π := ⟨hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩
  have hex := compute_rep_exact hS hg hst hU K8.table
  -- the reads: `rd` in the set `reads6`, and the units of a supplied value along the ways
  have hwaysLt := hways
  obtain ⟨ur, hur⟩ : ∃ ur : List Place, ∀ ρ, ρ ∈ ur ↔ SupRead w π ρ := by
    refine ⟨ps1.filter fun ρ => decide (SupRead w π ρ), fun ρ => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨ys, -, -, hy⟩ := hways
    obtain ⟨i, hi, -⟩ := (hy ρ).mp h
    exact List.mem_of_getElem? hi
  have hrdR : PlacesOf ps8 reads6 (· ∈ sr ++ elemReads w R π ++ pickReads w R π ++ bodyReads R π ++
      keyReads w R π) :=
    hreads7.congr fun σ => by simp only [List.mem_append]; tauto
  have hrdAll : ∀ ρ, ρ ∈ readsOf w sr ur R π ↔
      ρ ∈ sr ++ elemReads w R π ++ pickReads w R π ++ bodyReads R π ++
        keyReads w R π ∨ SupRead w π ρ := by
    intro ρ
    exact readsOf_mem hur ρ
  have hrdMay : ∀ ρ ∈ sr ++ elemReads w R π ++ pickReads w R π ++ bodyReads R π ++
      keyReads w R π, Late.MayRead' w π ρ := by
    exact fun ρ hρ => stepReads_may hS hg hst hU hρ
  refine spec_bind (share_spec A8 rep4 hrdR) ?_
  rintro (_|_) share
  case true =>
    obtain ⟨wide,⟨label,hnamed⟩,i,ρ,p,f,g,left,right,x,one,pos,hit,done,get,localCopy,
      plain,src,lx,rx⟩ := share rfl
    obtain ⟨full,res,hp⟩ := K8.recs _ _ _ pos done get
    have eq : full = p := res.elim And.right fun h => (Bool.noConfusion (h.1.symm.trans localCopy))
    subst full
    have uses : ElemUses w R π (sr ++ elemReads w R π ++ pickReads w R π ++ bodyReads R π ++
        keyReads w R π) := by
      refine ⟨fun σ mem _ => ?_,?_,?_,?_,?_,?_⟩
      · rw [(hit σ).mp mem]; exact hp.2.1
      all_goals simp [hnamed]
    obtain ⟨S, H⟩ := hyp_of hS hg hst hur hrdAll hU K8.table hfb uses
    obtain ⟨D,hD,same⟩ := hrep4.mono M8'.step.heap
    let a := { aCompute w C sr ur R E π with rep := D }
    have ha : Late.ARec.Rep w π a := Lemma.Ir.ARec.Rep.of_same (b := aCompute w C sr ur R E π)
      ⟨same,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,rfl⟩ (aRecord_rep H)
    have onlyRead : ∀ σ, σ ∈ a.reads ↔ σ = ρ := by
      intro σ
      change σ ∈ readsOf w sr ur R π ↔ _
      rw [hrdAll,hit]
      exact or_iff_left (fun h => by obtain ⟨l,fb,hg⟩ := (supRead_given h).2; simp [hnamed] at hg)
    have localOnly : a.global = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨Φ,l,fb,_,_,e,-⟩ := ha.global.mp h
      rw [e] at hnamed
      cases hnamed
    have copy : Late.ARec.Rep w π (fromProducer a (R ρ)) := by
      have ha' : Late.ARec.Rep w ⟨π.frame,.name label⟩ a := by rw [← hnamed]; exact ha
      have lrep : RepRep nodes heap7 (.Plain f left) a.rep := plain ▸ hD
      have rrep : RepRep nodes heap7 (.Plain g right) (R ρ).rep := src ▸ hp.1.1
      have h := name_fromProducer_id wide ha' hp.2.1 onlyRead localOnly lrep rrep lx rx
      rw [← hnamed] at h
      exact h
    have empty : el1.elems.items.val = [] := by
      obtain ⟨ids,idsRep,valid,mem⟩ := hel1.1
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      have h : k.val ∈ ids := by rw [← idsRep.1]; exact List.mem_map_of_mem hk
      obtain ⟨t,ht⟩ := valid k.val h
      have impossible := (mem t).mpr ⟨_,h,ht⟩
      simp [suppliedEls,givenRowsEls,mapEls,fallbackSrc,hnamed] at impossible
    have nt : rep4.is_top = ok false := by rw [plain]; rfl
    simp only [↓reduceIte,eval.query.world.World.add_family,nt,bind_ok,uncurry,
      Bool.false_eq_true]
    refine spec_bind (world_room_spec K8.core) ?_
    intro result room
    cases result with
    | Err h =>
      simp only [bind_ok,from_halt,spec_ok]
      subst room
      rfl
    | Ok _ =>
    simp only [bind_ok,spec_ok]
    refine ⟨ps8,_,M8,K8,?_,fun hc => (wide hc).elim,room.1⟩
    refine ⟨_,.inr ⟨rfl,wide,i,p,one,done,get,localCopy,nt,rfl⟩,fun _ => empty,?_⟩
    have M18 := ((((((M2'.trans M3').trans M4').trans M5').trans M6').trans M7').trans M8')
    refine exactRec_of room.1 room.2.1 room.2.2 copy (fun t ht => .inl ⟨ρ,ht⟩)
      ⟨D,hD,ARep.Same.refl _⟩ ?_ ?_ hrdR
      (hways.mono M18.step.places K1.core.ways K8.core.ways M18.step.ways) hrdAll ?_
    · obtain ⟨xs,hxs,ht⟩ := hp.1.2.1
      exact thunksOf_list hxs ht
    · obtain ⟨fs,hfs,rel⟩ := hp.1.2.2.1
      refine ⟨fs,hfs,fun k hk => ?_,forall₂_mem (fun _ _ _ h h' => Option.some.inj (h.symm.trans h')) rel⟩
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hk
      obtain ⟨σ,-,h⟩ := Lemma.Ir.forall₂_getElem? rel hj
      exact List.getElem?_eq_some_iff.mp h |>.choose
    · exact Bool.eq_iff_iff.mpr (hglobal.trans ha.global.symm)
  simp only [Bool.false_eq_true,↓reduceIte]
  -- `elements`
  refine spec_bind (elements_spec hS A8 hr12.1 (hrep4.mono M8'.step.heap) hex hrdR hrdMay hu4
    (hel1.mono M8'.step.heap M8'.step.places)) ?_
  rintro ⟨r13, W9, heap8, el2, ⟨⟩⟩ hr13
  simp only [uncurry]
  cases r13 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact hr13.err.after M8
  | Ok _ =>
  obtain ⟨ps9, n9, M9', K9, hfit9, hel2, hE, hlate⟩ := hr13
  dsimp only at M9' K9 hfit9 hel2
  have A9 := A8.next M9' K9
  have M9 := M8.trans M9'
  simp only [bind_ok]
  obtain ⟨S, H⟩ := hyp_of hS hg hst hur hrdAll hU K8.table hfb hE
  have hrec := aRecord_rep H
  have hrep9 := (hrep4.mono M8'.step.heap).mono M9'.step.heap
  obtain ⟨D, hD, hDs⟩ := hrep9
  have htop : (∃ P, D = .top P) ↔ (aComputeRep w C R E π).isTop = true := by
    rw [hDs.top_iff, isTop_eq_true_iff]
    rfl
  refine spec_bind (self_family_spec hS A9 hfit9 hD htop hel2.2) ?_
  rintro ⟨res, heap9, el3, ⟨⟩⟩ ⟨rfl, ⟨hext9, hwf9, hlen9, hsm9⟩, hels, hfam⟩
  dsimp only at hext9 hwf9 hels hfam
  simp only [uncurry,bind_ok]
  obtain ⟨M10', A10⟩ := A9.grow hext9 hwf9 (hsm9 A9.known.core.small)
  have M10 := M9.trans M10'
  have K10 := A10.known
  refine spec_bind (world_room_spec K10.core) ?_
  intro r14 hr14
  cases r14 with
  | Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    subst hr14
    rfl
  | Ok _ =>
  simp only [bind_ok, spec_ok]
  refine ⟨ps9, _, M10, K10, ?_, fun hc ρ hρ =>
    (hlate hc ρ (lateSrc_of hU hE.operand hρ)).move M10', hr14.1⟩
  have M19 : Move nodes c w id.val W1 heap1 ps1 W9 heap9 ps9 _ :=
    (((((((M2'.trans M3').trans M4').trans M5').trans M6').trans M7').trans M8').trans M9').trans
      M10'
  refine ⟨_,.inl ⟨rfl,rfl⟩,by simp,?_⟩
  refine exactRec_of hr14.1 hr14.2.1 hr14.2.2 hrec (aCompute_sourced H)
    ⟨D, WorldMono.repRep_mono hext9 hD, hDs⟩ ?_ (hfam.congr (mem_families hrdAll))
    (hrdR.mono M9'.step.places)
    (hways.mono M19.step.places K1.core.ways K10.core.ways M19.step.ways) (fun ρ => ?_) ?_
  · show ThunksOf nodes heap9 el3.elems _
    rw [hels]
    exact (hel2.1.mono hext9).congr (mem_elems (C := C) (E := E) hrdAll)
  · exact hrdAll ρ
  · show global = decide (Late.OpenGiven w π)
    by_cases h : Late.OpenGiven w π
    · simp only [h, decide_true]; exact hglobal.mpr h
    · simp only [h, decide_false]
      cases global with
      | true => exact absurd (hglobal.mp rfl) h
      | false => rfl

/-- **`World::compute`** at a good place, the places asked for at which are finished: the exact
record of the place, with every place that it reads late in `World::later`, on a heap with room; or
the places that it
needs first, below it in the order of the demand, and the places asked for at it, each once; or a
stop for the indices. -/
theorem compute_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldCore nodes c w W heap ps) (hwf : WfHeap nodes heap)
    (hwanted : W.wanted.val = []) {id : Usize}
    (hasked : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes W heap ps p)
    (hπ : ps[id.val]? = some π) (hg : Late.GoodP w c.ann π) :
    WorldStorage.directCompute W heap id ⦃ r => ∃ R E : Place → ARec,
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 r.2.2 fun t ps' =>
        (∃ full, Resolves w r.2.1 t full ∧ ExactRec nodes r.2.2 ps' r.2.1.ways w π full) ∧
        (w.cut → ∀ ρ, LateRead w π ρ → InLater r.2.1 ps' ρ) ∧ Fit r.2.2 0 ⦄ := by
  obtain ⟨R, E, K⟩ := exists_known hW hwf hwanted hasked
  exact spec_mono (compute_known hS hrep hδ K hπ hg) fun r h =>
    ⟨R, E, h.mono fun _ _ h => ⟨by obtain ⟨full,res,_,src⟩ := h.1; exact ⟨full,res,src.exact⟩, h.2⟩⟩

end Lemma.Link.WorldEnsure
