module

public import Proofs.Query.SizeRecords
public import Proofs.Query.SizeSeen
public import Proofs.WorksWorlds

/-! **The numbers of the work of a query are those of finite sets** (`bounds`): a query of a place
follows finitely many rules, each with finitely many outcomes at each of finitely many places. So
`World.places`, `World.instances`, `World.runs`, `World.width`, `World.listLen` and `World.cost` bound what
they count, in the world of the requests that widen a request (`bounds_wide`) and in that of the requests
that a plan may accept (`bounds_possible`). -/

@[expose] public section

open Classical

namespace Lemma.Size

open Lemma.Ir Lemma.Link Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.FrameHold
open Lemma.Ir.Works

variable {w : World} {A : Annotations} {S : Start} {c : Ctx}

/-- What makes the counts finite: the made places and instances are, and a made place that has no violation
`present` has one outcome. -/
structure Countable (w : World) (A : Annotations) (S : Start) : Prop where
  places : {π | MadeP w A S π}.Finite
  insts : {i | MadeI w A S i}.Finite
  pinned : ∀ {π o o'}, MadeP w A S π → ¬ MayBePresent w π → MayOut w π o → MayOut w π o' → o = o'

/-- The outcomes that some rule is followed with at `q`. -/
def Tried (w : World) (A : Annotations) (S : Start) (q : Place) (o : Outcome) : Prop :=
  ∃ π, w.Tries A S π q o

theorem tried_finite (h : Countable w A S) {q : Place} (hq : MadeP w A S q) : {o | Tried w A S q o}.Finite := by
  have h1 : {o | ¬ MayBePresent w q ∧ MayOut w q o}.Finite :=
    Set.Subsingleton.finite fun a ha b hb => h.pinned hq ha.1 ha.2 hb.2
  have h2 := h.insts.image fun i => Outcome.val (.inst i)
  refine ((h1.union h2).union (Set.toFinite {w.ctx.raise q.frame .listNotEmpty, w.ctx.raise q.frame .present,
    .val (.bool true), .val (.bool false)})).subset ?_
  rintro o ⟨π, ⟨hp, ⟨v, rfl, hv⟩ | ⟨rfl, -⟩⟩ | ⟨hp, rfl | ⟨-, b, rfl⟩ | ⟨i, rfl, -, hi⟩⟩⟩
  · exact Or.inl (Or.inl ⟨hp, hv⟩)
  · exact Or.inr (by simp)
  · exact Or.inr (by simp)
  · exact Or.inr (by cases b <;> simp)
  · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)

/-- Lists without duplicates over a finite set are finitely many. -/
theorem nodup_finite {α : Type} {s : Set α} (hs : s.Finite) : {l : List α | l.Nodup ∧ ∀ x ∈ l, x ∈ s}.Finite := by
  have := hs.fintype
  refine ((List.finite_length_le s (Fintype.card s)).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hn, hm⟩
  lift l to List s using hm
  exact ⟨l, (List.Nodup.of_map _ hn).length_le_card, rfl⟩

theorem trial_finite (h : Countable w A S) (π : Place) : {es | Trial w A S π es}.Finite := by
  have he : (⋃ q ∈ {π | MadeP w A S π}, (fun o => Entry.mk q o []) '' {o | Tried w A S q o}).Finite :=
    h.places.biUnion fun q hq => (tried_finite h hq).image _
  refine (nodup_finite he).subset fun es T => ⟨T.nodup.of_map, fun e hm => ?_⟩
  refine Set.mem_biUnion (T.made e hm) ⟨e.outcome, ⟨π, T.tries e hm⟩, ?_⟩
  have := T.reads e hm
  cases e
  cases this
  rfl

/-- **The counts bound what they count.** -/
theorem bounds (h : Countable w A S) : Bounds w A S (w.places A S) (w.instances A S) (w.runs A S) (w.width A S)
    (w.listLen A S) (w.cost A S) where
  places := ⟨h.places, le_rfl⟩
  insts := ⟨h.insts, le_rfl⟩
  pinned := h.pinned
  runs {π F} hm hF := by
    refine ⟨(trial_finite h π).subset fun es hr => run_trial hF hr, le_csSup (Set.Finite.bddAbove ?_)
      ⟨π, F, hm, hF, rfl⟩⟩
    refine (h.places.biUnion fun π _ => (trial_finite h π).image
      fun F => ∑ᶠ es ∈ {es | RuleRun w A S π F es}, w.ctx.runCost π es).subset ?_
    rintro n ⟨π, F, hm, hF, rfl⟩
    exact Set.mem_biUnion (show π ∈ {π | MadeP w A S π} from hm) ⟨F, hF, rfl⟩
  width {π es rs o} hm hT hs := by
    have hb : BddAbove {n | ∃ π es rs o, MadeP w A S π ∧ Trial w A S π es ∧
        Step w.ctx (Memo.ofEntries es) π rs o ∧ (n = rs.length ∨ n = o.listLen)} := by
      refine Set.Finite.bddAbove ((h.places.biUnion fun π _ => (trial_finite h π).biUnion
        (t := fun es => {n | ∃ rs o, Step w.ctx (Memo.ofEntries es) π rs o ∧
          (n = rs.length ∨ n = o.listLen)}) fun es _ => ?_).subset ?_)
      · by_cases hex : ∃ rs o, Step w.ctx (Memo.ofEntries es) π rs o
        · obtain ⟨rs, o, hs⟩ := hex
          refine (Set.toFinite {rs.length, o.listLen}).subset ?_
          rintro n ⟨rs', o', hs', hn⟩
          obtain ⟨rfl, rfl⟩ := Step.det (Lemma.Ir.Memo.Agree.refl' _) hs hs'
          exact hn
        · refine Set.finite_empty.subset ?_
          rintro n ⟨rs, o, hs, -⟩
          exact hex ⟨rs, o, hs⟩
      · rintro n ⟨π, es, rs, o, hm, hT, hs, hn⟩
        exact Set.mem_biUnion (show π ∈ {π | MadeP w A S π} from hm)
          (Set.mem_biUnion (show es ∈ {es | Trial w A S π es} from hT) ⟨rs, o, hs, hn⟩)
    exact ⟨le_csSup hb ⟨π, es, rs, o, hm, hT, hs, Or.inl rfl⟩, le_csSup hb ⟨π, es, rs, o, hm, hT, hs, Or.inr rfl⟩⟩
  list {π q o} hq ht := by
    refine le_csSup (Set.Finite.bddAbove ?_) ⟨π, q, o, hq, ht, rfl⟩
    refine (h.places.biUnion fun q hq => (tried_finite h hq).image Outcome.listLen).subset ?_
    rintro n ⟨π, q, o, hq, ht, rfl⟩
    exact Set.mem_biUnion (show q ∈ {π | MadeP w A S π} from hq) ⟨o, ⟨π, ht⟩, rfl⟩
  cost {π} hm := by
    refine le_csSup (Set.Finite.bddAbove ?_) ⟨π, hm, rfl⟩
    refine (h.places.image fun π => suppliedCost w.ctx π + shapeCost π).subset ?_
    rintro n ⟨π, hm, rfl⟩
    exact ⟨π, hm, rfl⟩

/-- The requests that widen a request. -/
theorem countable_wide (hS : Setup c c.ann) (Φ : Frame) : Countable (c.widening c.ann) c.ann Φ.start where
  places := widening_finite hS Φ
  insts := insts_all (widening_lists hS) (acyclic hS.structural) (start_finite _ Φ) hS.intake.finite
  pinned hm hn h h' := Family.pinned (famW_widening hS) (Late.goodP_whole.mpr hm.1)
    (fun ⟨p, h1, h2⟩ => hn ⟨p, (Late.mayOut_whole _).mp h1, h2⟩) ((Late.mayOut_whole _).mpr h)
    ((Late.mayOut_whole _).mpr h')

/-- The requests that a plan may accept. -/
theorem countable_possible (hS : Setup c c.ann) {Φ₀ : Frame} (h₀ : HoldF (cleanCheck c.prog c.ann) Φ₀) :
    Countable (c.possible c.ann) c.ann Φ₀.start where
  places := possible_finite hS h₀
  insts := insts_all (possible_lists hS h₀)
    (acyclic (w := c.possible c.ann) (TS.setup_none hS).structural) (start_finite _ Φ₀)
    (Set.finite_empty.subset fun k h => h rfl)
  pinned {π o o'} hm hn h h' := by
    have h₀' : HoldB (cleanCheck c.prog c.ann) (.frame Φ₀) := h₀
    have hcl := made_cleanF hS
      (fun i h => (show HoldI (cleanCheck c.prog c.ann) i from HoldB.within (x := .inst i) h h₀').holds)
      (fun Ψ h => clean_of_hold (HoldB.within (x := .frame Ψ) h h₀')) hm.2
    have R := first_round hS c.rowDepth
    have hg : Late.GoodP (first c c.rowDepth) c.ann π := first_good hm.1 hcl
    have into : ∀ {o}, Late.MayOut (first c c.rowDepth) π o → MayOut (c.possible c.ann) π o :=
      fun h => Deeper.mayOut (n := c.rowDepth) (Late.MayOut.into R (Late.Settled.start c c.rowDepth).into hg h)
    have hn' : ¬ Late.MayBePresent (first c c.rowDepth) π := fun ⟨p, h1, h2⟩ => hn ⟨p, into h1, h2⟩
    have back : ∀ {o}, MayOut (c.possible c.ann) π o → Late.MayOut (first c c.rowDepth) π o := fun h =>
      ((R.at π hg).cov (Deeper.mayOut (n := 0) h)).resolve_right hn'
    exact Family.pinned R.fam hg hn' (back h) (back h')

end Lemma.Size
