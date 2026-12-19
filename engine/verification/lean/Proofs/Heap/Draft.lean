module
public import Proofs.Heap.Parts
public import Proofs.Heap.RepInj

/-! The representations of a cell read through `view`: the cell `i` stands for a value, thunk,
instance, frame, key, subject or source exactly when the draft that it is does
(`valueRep_iff_view`, ...). The drafts of numbers are those of `number_draft` (`numDraft`). -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link


/-! ## Numbers and measures -/

/-- The draft of a number (`number_draft`). -/
def numDraft : math.rationals.Rational → eval.heap.NumberDraft
  | .Small s => .Small s
  | .Large p => .Large p.negative (alloc.vec.Vec.deref p.numerator.limbs)
      (alloc.vec.Vec.deref p.denominator.limbs)

theorem number_draft_eq (r : math.rationals.Rational) :
    eval.heap.number_draft r = ok (numDraft r) := by
  cases r <;> rfl

theorem numberDraftOf_fun {heap : eval.heap.Heap} {x : eval.heap.Number}
    {y y' : eval.heap.NumberDraft} (h : NumberDraftOf heap x y) (h' : NumberDraftOf heap x y') :
    y = y' := by
  cases x <;> cases y <;> cases y' <;> simp only [NumberDraftOf] at h h'
  · rw [← h, ← h']
  · obtain ⟨h1, -, -, h4, h5⟩ := h
    obtain ⟨h1', -, -, h4', h5'⟩ := h'
    rw [← h1, ← h1', Slice.ext _ _ (h4.trans h4'.symm), Slice.ext _ _ (h5.trans h5'.symm)]

/-- The number of a cell is a representation exactly when the cell reads as its draft. -/
theorem numberRep_iff (heap : eval.heap.Heap) (x : eval.heap.Number)
    (r : math.rationals.Rational) : NumberRep heap x r ↔ NumberDraftOf heap x (numDraft r) := by
  cases x with
  | Small s =>
    cases r with
    | Small t =>
      simp only [NumberRep, numDraft, NumberDraftOf, math.rationals.Rational.Small.injEq]
      exact eq_comm
    | Large p => simp [NumberRep, numDraft, NumberDraftOf]
  | Large neg s n =>
    cases r with
    | Small t => simp [NumberRep, numDraft, NumberDraftOf]
    | Large p =>
      simp only [NumberRep, numDraft, NumberDraftOf, math.rationals.Rational.Large.injEq,
        deref_val]
      constructor
      · rintro ⟨p', rfl, h1, h2, h3, h4, h5⟩
        exact ⟨h1.symm, h2, h3, h4, h5⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨p, rfl, h1.symm, h2, h3, h4, h5⟩

theorem numberRep_iff_of_draft {heap : eval.heap.Heap} {x : eval.heap.Number}
    {y : eval.heap.NumberDraft} (hx : NumberDraftOf heap x y) {r : math.rationals.Rational} :
    NumberRep heap x r ↔ y = numDraft r :=
  ⟨fun h => numberDraftOf_fun hx ((numberRep_iff _ _ _).mp h),
    fun e => (numberRep_iff _ _ _).mpr (e ▸ hx)⟩

/-- A strictly increasing list below `n` has at most `n` elements. -/
theorem pairwise_lt_length_le {l : List Nat} {n : Nat} (h : l.Pairwise (· < ·))
    (hl : ∀ a ∈ l, a < n) : l.length ≤ n := by
  have hnd : l.Nodup := h.imp (fun {a b} hab hba => by rw [hba] at hab; exact lt_irrefl _ hab)
  have hsub : l.toFinset ⊆ Finset.range n := by
    intro a ha
    simpa using hl a (List.mem_toFinset.mp ha)
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at this

/-- The length of a dimension of the heap. -/
theorem dimListRep_length {v : List (Usize × I64)} {d : Dimension} (h : DimListRep v d) :
    v.length ≤ measureLimit := by
  have h1 := pairwise_lt_length_le (n := measureLimit) h.1 (by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact (h.2.1 p hp).1)
  simpa using h1

/-- The measure of an amount as a draft. -/
def MeasDraftRep : eval.heap.MeasDraft → Meas → Prop
  | .Ratio, .ratio => True
  | .Dimension d, .dimension e => DimListRep d.val e
  | _, _ => False

theorem cellMeasRep_iff {heap : eval.heap.Heap} {m : eval.heap.Measure} {md : eval.heap.MeasDraft}
    (hm : MeasDraftOf heap m md) {n : Meas} : CellMeasRep heap m n ↔ MeasDraftRep md n := by
  cases m <;> cases md <;> cases n <;> simp only [MeasDraftOf, CellMeasRep, MeasDraftRep] at hm ⊢
  rw [← hm.2]
  exact ⟨fun h => h.2, fun h => ⟨hm.1, h⟩⟩

/-! ## Drafts as representations -/

/-- The lengths of the lists of values a requirement holds. -/
def reqValueLens : Requirement → List Nat
  | .insideDomain _ ws => [ws.length]
  | .precisionEnough _ ws => [ws.length]
  | .match_ ws => [ws.length]
  | .keysDistinct k => [k.length]
  | .stated _ ws => [ws.length]
  | _ => []

/-- A requirement holds lists of values within an eighth of the indices (the operands of a primitive or of a
`violate`, or the key of a row of a table). -/
def ReqSmall (q : Requirement) : Prop := ∀ k ∈ reqValueLens q, k ≤ Usize.max / 8

section Reps

variable (nodes : List ir.program.Node) (heap : eval.heap.Heap)

/-- The value that a draft stands for, its parts in the heap. -/
def ValueDraftRep : eval.heap.Draft → Value → Prop
  | .Bool b, .bool b' => b = b'
  | .Num y, .num q => ∃ r, y = numDraft r ∧ Rational.Valid r ∧ Rational.toQ r = q
  | .Amount y m, .amt q n =>
    (∃ r, y = numDraft r ∧ Rational.Valid r ∧ Rational.toQ r = q) ∧ MeasDraftRep m n
  | .Radical id dim, .radical (.single d a) D =>
    DimListRep dim.val D ∧ 0 ≤ d ∧
    ValueRep nodes heap id.constant.val (.num a.constant) ∧
    ValueRep nodes heap id.coefficient.val (.num a.coefficient) ∧
    ValueRep nodes heap id.radicand.val (.num d)
  | .Pair id dim, .radical (.pair d e a) D =>
    DimListRep dim.val D ∧ 0 ≤ d ∧ 0 ≤ e ∧
    ValueRep nodes heap id.base.constant.val (.num a.constant.constant) ∧
    ValueRep nodes heap id.base.coefficient.val (.num a.constant.coefficient) ∧
    ValueRep nodes heap id.base.radicand.val (.num d) ∧
    ValueRep nodes heap id.coefficient.val (.num a.coefficient.constant) ∧
    ValueRep nodes heap id.mixed.val (.num a.coefficient.coefficient) ∧
    ValueRep nodes heap id.radicand.val (.num e)
  | .Text w, .text ps => w.val.map (·.val) = ps
  | .Range a b, .range x y => ValueRep nodes heap a.val x ∧ ValueRep nodes heap b.val y
  | .List l, .list ts => List.Forall₂ (ThunkRep nodes heap) (l.val.map (·.val)) ts
  | .Inst j, .inst I => InstanceRep nodes heap j.val I
  | .Keyed rs vs, .keyed rl => RowsRep nodes heap (vs.val.map (·.val)) rs.val rl
  | _, _ => False

/-- The thunk that a draft stands for. -/
def ThunkDraftRep : eval.heap.Draft → Thunk → Prop
  | .Ready v, .ready x => ValueRep nodes heap v.val x
  | .Pending e f, .pending x Φ => ExprRep nodes e.val x ∧ FrameRep nodes heap f.val Φ
  | _, _ => False

/-- The instance that a draft stands for. -/
def InstanceDraftRep : eval.heap.Draft → Instance → Prop
  | .Instance d p a, .mk dl k al =>
    NatRep d dl ∧ PathRep heap p.val k ∧ InstArgsRep nodes heap a.val al
  | _, _ => False

/-- The frame that a draft stands for. -/
def FrameDraftRep : eval.heap.Draft → Frame → Prop
  | .FrameRoot j o, .mk I [] ol => InstanceRep nodes heap j.val I ∧ OptNatRep o ol
  | .Frame j o b p, .mk I (((t, n), e) :: bl) ol =>
    InstanceRep nodes heap j.val I ∧ OptNatRep o ol ∧ ThunkRep nodes heap b.thunk.val t ∧
      WordRep b.position n ∧ ExprRep nodes b.operator.val e ∧ FrameRep nodes heap p.val (.mk I bl ol)
  | _, _ => False

/-- The key that a draft stands for. -/
def PathDraftRep : eval.heap.Draft → Key → Prop
  | .PathEnd, k => k = []
  | .PathPush p s, k => ∃ k0 g, k = k0 ++ [g] ∧ PathRep heap p.val k0 ∧ SegRep s g
  | _, _ => False

/-- The subject that a draft stands for. -/
def SubjectDraftRep : eval.heap.Draft → Subject → Prop
  | .Subject p m e, s => PathRep heap p.val s.path ∧ OptNatRep m s.member ∧
      List.Forall₂ (EnclosingRep nodes) e.val s.binders
  | _, _ => False

/-- The requirement that the draft of a requirement stands for. -/
def ReqDraftRep : eval.heap.ReqDraft → Requirement → Prop
  | .Present, .present => True
  | .Shape t, .shape T => TyRep t T
  | .DivisorNotZero, .divisorNotZero => True
  | .StepPositive u, .stepPositive v => ValueRep nodes heap u.val v
  | .InsideDomain o a, .insideDomain op ws =>
    opIr o = op ∧ List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) ws
  | .WithinExactLimit o, .withinExactLimit op => opIr o = op
  | .PrecisionEnough o a, .precisionEnough op ws =>
    opIr o = op ∧ List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) ws
  | .ScalePositive m u y, .scalePositive m' u' s =>
    NatRep m m' ∧ NatRep u u' ∧ ∃ q, y = numDraft q ∧ Rational.Valid q ∧ Rational.toQ q = s
  | .ListNotEmpty, .listNotEmpty => True
  | .ExactScalePositive m u x, .exactScalePositive m' u' v =>
    NatRep m m' ∧ NatRep u u' ∧ ValueRep nodes heap x.val v
  | .CountWhole u, .countWhole v => ValueRep nodes heap u.val v
  | .Match a, .match_ ws => List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) ws
  | .KeyContainsValue u, .keyContainsValue v => ValueRep nodes heap u.val v
  | .KeysDistinct a, .keysDistinct x => List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) x
  | .Stated g a, .stated g' ws =>
    NatRep g g' ∧ List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) ws
  | _, _ => False

/-- The source that a draft stands for. -/
def SourceDraftRep : eval.heap.Draft → Source → Prop
  | .Source j r, s => SubjectRep nodes heap j.val s.subject ∧ ReqDraftRep nodes heap r s.requirement
  | _, _ => False

/-- The sources of a violation that a draft stands for. -/
def SourcesDraftRep : eval.heap.Draft → List Source → Prop
  | .Violation l, ss => List.Forall₂ (SourceRep nodes heap) (l.val.map (·.val)) ss
  | _, _ => False

end Reps

section View

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat} {c : eval.heap.Cell}
  {d : eval.heap.Draft}

/-- The requirement of a cell is a representation exactly when its draft is. -/
theorem reqRep_iff_draft {r : eval.heap.Req} {rd : eval.heap.ReqDraft} (hr : ReqDraftOf heap r rd)
    {q : Requirement} : ReqRep nodes heap r q ↔ ReqDraftRep nodes heap rd q := by
  cases r <;> cases rd <;> simp only [ReqDraftOf] at hr <;> cases q <;>
    simp only [ReqRep, ReqDraftRep]
  case Shape.Shape.shape u t T =>
    exact ⟨fun ⟨t', ht, hT⟩ => by rw [hr] at ht; cases ht; exact hT, fun hT => ⟨t, hr, hT⟩⟩
  case StepPositive.StepPositive.stepPositive => rw [hr]
  case ExactScalePositive.ExactScalePositive.exactScalePositive =>
    obtain ⟨rfl, rfl, rfl⟩ := hr
    rfl
  case CountWhole.CountWhole.countWhole => rw [hr]
  case KeyContainsValue.KeyContainsValue.keyContainsValue => rw [hr]
  case WithinExactLimit.WithinExactLimit.withinExactLimit => rw [hr]
  case InsideDomain.InsideDomain.insideDomain =>
    obtain ⟨rfl, hs, ha⟩ := hr
    unfold spanIds
    rw [← ha]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs, h.2⟩⟩
  case PrecisionEnough.PrecisionEnough.precisionEnough =>
    obtain ⟨rfl, hs, ha⟩ := hr
    unfold spanIds
    rw [← ha]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs, h.2⟩⟩
  case Match.Match.match_ =>
    obtain ⟨hs, ha⟩ := hr
    unfold spanIds
    rw [← ha]
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  case Stated.Stated.stated =>
    obtain ⟨rfl, hs, ha⟩ := hr
    unfold spanIds
    rw [← ha]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs, h.2⟩⟩
  case KeysDistinct.KeysDistinct.keysDistinct =>
    obtain ⟨hs, ha⟩ := hr
    unfold spanIds
    rw [← ha]
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  case ScalePositive.ScalePositive.scalePositive =>
    obtain ⟨rfl, rfl, hx⟩ := hr
    simp only [numberRep_iff_of_draft hx]

/-- The cell `i` stands for a value exactly when its draft does. -/
theorem valueRep_iff_view (hc : heap.cells.val[i]? = some c) (hv : eval.heap.view heap c = ok d)
    {v : Value} : ValueRep nodes heap i v ↔ ValueDraftRep nodes heap d v := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  constructor
  · intro h
    cases h with
    | bool h0 =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ValueDraftRep]
      exact hd.symm
    | num h0 hr hv' hq =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ValueDraftRep]
      exact ⟨_, numberDraftOf_fun hd ((numberRep_iff _ _ _).mp hr), hv', hq⟩
    | amt h0 hr hv' hq hm =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ValueDraftRep]
      exact ⟨⟨_, numberDraftOf_fun hd.1 ((numberRep_iff _ _ _).mp hr), hv', hq⟩,
        (cellMeasRep_iff hd.2).mp hm⟩
    | radical h0 hm hd0 c k r =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd
      obtain ⟨rfl,_,eq⟩ := hd
      exact ⟨by rw [eq]; exact hm.2,hd0,c,k,r⟩
    | pair h0 hm hd0 he c k r z t u =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd
      obtain ⟨rfl,_,eq⟩ := hd
      exact ⟨by rw [eq]; exact hm.2,hd0,he,c,k,r,z,t,u⟩
    | text h0 hs hp =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ValueDraftRep]
      rw [hd.2]
      exact hp
    | range h0 hx hy =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ValueDraftRep]
      rw [← hd.1, ← hd.2]
      exact ⟨hx, hy⟩
    | list h0 hs ht =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ValueDraftRep]
      rw [hd.2]
      exact ht
    | inst h0 hj =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ValueDraftRep]
      rw [← hd]
      exact hj
    | keyed h0 hs hv hr =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ValueDraftRep]
      rw [hd.2.1, hd.2.2.2]
      exact hr
  · intro h
    cases v
    case radical x D =>
      cases x <;> cases d <;> simp only [ValueDraftRep] at h
      all_goals cases c <;> simp only [CellDraft] at hd
      · obtain ⟨rfl,span,eq⟩ := hd
        obtain ⟨dm,nn,c,k,r⟩ := h
        exact .radical hc ⟨span,eq ▸ dm⟩ nn c k r
      · obtain ⟨rfl,span,eq⟩ := hd
        obtain ⟨dm,nn,ne,c,k,r,z,t,u⟩ := h
        exact .pair hc ⟨span,eq ▸ dm⟩ nn ne c k r z t u
    all_goals cases d <;> simp only [ValueDraftRep] at h
    all_goals cases c <;> simp only [CellDraft] at hd
    all_goals first
      | (subst_vars; exact .bool hc)
      | (obtain ⟨r, rfl, hv', hq⟩ := h
         exact .num hc ((numberRep_iff _ _ _).mpr hd) hv' hq)
      | (obtain ⟨⟨r, rfl, hv', hq⟩, hm⟩ := h
         exact .amt hc ((numberRep_iff _ _ _).mpr hd.1) hv' hq ((cellMeasRep_iff hd.2).mpr hm))
      | exact .text hc hd.1 (by rw [← hd.2]; exact h)
      | (obtain ⟨rfl, rfl⟩ := hd; exact .range hc h.1 h.2)
      | exact .list hc hd.1 (by unfold spanIds; rw [← hd.2]; exact h)
      | (subst hd; exact .inst hc h)
      | exact .keyed hc hd.1 hd.2.2.1 (by unfold spanIds; rw [← hd.2.1, ← hd.2.2.2]; exact h)

/-- The cell `i` stands for a thunk exactly when its draft does. -/
theorem thunkRep_iff_view (hc : heap.cells.val[i]? = some c) (hv : eval.heap.view heap c = ok d)
    {t : Thunk} : ThunkRep nodes heap i t ↔ ThunkDraftRep nodes heap d t := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  constructor
  · intro h
    cases h with
    | ready h0 hx =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ThunkDraftRep]
      rw [← hd]
      exact hx
    | pending h0 he hf =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [ThunkDraftRep]
      rw [← hd.1, ← hd.2]
      exact ⟨he, hf⟩
  · intro h
    cases d <;> cases t <;> simp only [ThunkDraftRep] at h
    all_goals cases c <;> simp only [CellDraft] at hd
    · subst hd; exact .ready hc h
    · obtain ⟨rfl, rfl⟩ := hd; exact .pending hc h.1 h.2

/-- The cell `i` stands for an instance exactly when its draft does. -/
theorem instanceRep_iff_view (hc : heap.cells.val[i]? = some c)
    (hv : eval.heap.view heap c = ok d) {I : Instance} :
    InstanceRep nodes heap i I ↔ InstanceDraftRep nodes heap d I := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  constructor
  · intro h
    cases h with
    | mk h0 hdl hp hs ha =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [InstanceDraftRep]
      obtain ⟨rfl, rfl, -, e⟩ := hd
      rw [e]
      exact ⟨hdl, hp, ha⟩
  · intro h
    cases d <;> cases I <;> simp only [InstanceDraftRep] at h
    cases c <;> simp only [CellDraft] at hd
    obtain ⟨rfl, rfl, hs, e⟩ := hd
    exact .mk hc h.1 h.2.1 hs (by rw [← e]; exact h.2.2)

/-- The cell `i` stands for a frame exactly when its draft does. -/
theorem frameRep_iff_view (hc : heap.cells.val[i]? = some c) (hv : eval.heap.view heap c = ok d)
    {Φ : Frame} : FrameRep nodes heap i Φ ↔ FrameDraftRep nodes heap d Φ := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  constructor
  · intro h
    cases h with
    | root h0 hj ho =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [FrameDraftRep]
      obtain ⟨rfl, rfl⟩ := hd
      exact ⟨hj, ho⟩
    | cons h0 hj ho ht hn he hp =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [FrameDraftRep]
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hd
      exact ⟨hj, ho, ht, hn, he, hp⟩
  · intro h
    cases d <;> cases Φ <;> simp only [FrameDraftRep] at h
    all_goals (rename_i bs _; cases bs <;> simp only at h)
    all_goals cases c <;> simp only [CellDraft] at hd
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := hd; exact .root hc h.1 h.2)
      | (obtain ⟨rfl, rfl, rfl, rfl⟩ := hd
         exact .cons hc h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

/-- The cell `i` stands for a key exactly when its draft does. -/
theorem pathRep_iff_view (hc : heap.cells.val[i]? = some c) (hv : eval.heap.view heap c = ok d)
    {k : Key} : PathRep heap i k ↔ PathDraftRep heap d k := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  constructor
  · intro h
    cases h with
    | nil h0 =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [PathDraftRep]
    | push h0 hp hs =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [PathDraftRep]
      obtain ⟨rfl, rfl⟩ := hd
      exact ⟨_, _, rfl, hp, hs⟩
  · intro h
    cases d <;> simp only [PathDraftRep] at h
    all_goals cases c <;> simp only [CellDraft] at hd
    · subst h; exact .nil hc
    · obtain ⟨rfl, rfl⟩ := hd
      obtain ⟨k0, g, rfl, hp, hs⟩ := h
      exact .push hc hp hs

/-- The cell `i` stands for a subject exactly when its draft does. -/
theorem subjectRep_iff_view (hc : heap.cells.val[i]? = some c)
    (hv : eval.heap.view heap c = ok d) {s : Subject} :
    SubjectRep nodes heap i s ↔ SubjectDraftRep nodes heap d s := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  constructor
  · intro h
    cases h with
    | mk h0 hp hm hs hb =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [SubjectDraftRep]
      obtain ⟨rfl, rfl, -, e⟩ := hd
      rw [e]
      exact ⟨hp, hm, hb⟩
  · intro h
    cases d <;> simp only [SubjectDraftRep] at h
    cases c <;> simp only [CellDraft] at hd
    obtain ⟨rfl, rfl, hs, e⟩ := hd
    rw [e] at h
    exact .mk hc h.1 h.2.1 hs h.2.2

/-- The cell `i` stands for a source exactly when its draft does. -/
theorem sourceRep_iff_view (hc : heap.cells.val[i]? = some c) (hv : eval.heap.view heap c = ok d)
    {s : Source} : SourceRep nodes heap i s ↔ SourceDraftRep nodes heap d s := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  constructor
  · intro h
    cases h with
    | mk h0 hs hr =>
      cases hc.symm.trans h0
      cases d <;> simp only [CellDraft] at hd; simp only [SourceDraftRep]
      obtain ⟨rfl, hq⟩ := hd
      exact ⟨hs, (reqRep_iff_draft hq).mp hr⟩
  · intro h
    cases d <;> simp only [SourceDraftRep] at h
    cases c <;> simp only [CellDraft] at hd
    obtain ⟨rfl, hq⟩ := hd
    exact .mk hc h.1 ((reqRep_iff_draft hq).mpr h.2)

/-- The cell `i` stands for the sources of a violation exactly when its draft does. -/
theorem sourcesRep_iff_view (hc : heap.cells.val[i]? = some c) (hv : eval.heap.view heap c = ok d)
    {ss : List Source} : SourcesRep nodes heap i ss ↔ SourcesDraftRep nodes heap d ss := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  constructor
  · rintro ⟨s, h0, -, hs⟩
    cases hc.symm.trans h0
    cases d <;> simp only [CellDraft] at hd; simp only [SourcesDraftRep]
    unfold spanIds at hs
    rw [hd.2]
    exact hs
  · intro h
    cases d <;> simp only [SourcesDraftRep] at h
    cases c <;> simp only [CellDraft] at hd
    refine ⟨_, hc, hd.1, ?_⟩
    unfold spanIds
    rw [← hd.2]
    exact h

end View

end Lemma.Link.HeapSpec
