module
public import Proofs.Heap.Draft
public import Proofs.Heap.Slots

/-! Two drafts whose parts are cells below `n` and which stand for one value, thunk, instance,
frame, key, subject or source are equal, when the cells below `n` stand for different things
(`UniqBelow`) and the values of the tables are laid out by their rows (`DraftValid`). A cell that
`Heap::intern` adds is therefore no draft of an old cell that stands for what it stands for. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-! ## The parts and the validity of a draft -/

/-- The ids of the heap that the draft of a requirement holds. -/
def reqDraftParts : eval.heap.ReqDraft → List Nat
  | .StepPositive u => [u.val]
  | .InsideDomain _ a => a.val.map (·.val)
  | .PrecisionEnough _ a => a.val.map (·.val)
  | .ExactScalePositive _ _ u | .CountWhole u => [u.val]
  | .Match a => a.val.map (·.val)
  | .KeyContainsValue u => [u.val]
  | .KeysDistinct a => a.val.map (·.val)
  | .Stated _ a => a.val.map (·.val)
  | _ => []

/-- The ids of the heap that a draft holds (`cellParts` of the cell it is: `cellParts_view`). -/
def draftParts : eval.heap.Draft → List Nat
  | .Radical id _ => [id.constant.val, id.coefficient.val, id.radicand.val]
  | .Pair id _ => [id.base.constant.val, id.base.coefficient.val, id.base.radicand.val, id.coefficient.val, id.mixed.val, id.radicand.val]
  | .PathPush p _ => [p.val]
  | .Range a b => [a.val, b.val]
  | .List l => l.val.map (·.val)
  | .Inst j => [j.val]
  | .Keyed rs vs => rs.val.map (·.instance.val) ++ vs.val.map (·.val)
  | .Ready v => [v.val]
  | .Pending _ f => [f.val]
  | .Instance _ p a => p.val :: a.val.map (·.thunk.val)
  | .FrameRoot j _ => [j.val]
  | .Frame j _ b p => [j.val, b.thunk.val, p.val]
  | .Subject p _ _ => [p.val]
  | .Source s r => s.val :: reqDraftParts r
  | .Violation l => l.val.map (·.val)
  | _ => []

/-- A draft is valid (`CellValid` of the cell it is: `cellValid_iff_view`): its numbers are drafts
of valid numbers and the values of a table are laid out by its rows. -/
def DraftValid (heap : eval.heap.Heap) : eval.heap.Draft → Prop
  | .Num y => ∃ r, y = numDraft r ∧ Rational.Valid r
  | .Amount y _ => ∃ r, y = numDraft r ∧ Rational.Valid r
  | .Keyed rs vs => KeyedLayout heap 0 rs.val (vs.val.map (·.val))
  | .Source _ (.ScalePositive _ _ y) => ∃ r, y = numDraft r ∧ Rational.Valid r
  | _ => True

/-- A draft that holds expressions of the program: a pending thunk, a frame with a binder, or a
subject. Only for these does interning compare ids of expressions. -/
def NeedsExprs : eval.heap.Draft → Prop
  | .Pending _ _ | .Frame _ _ _ _ | .Subject _ _ _ => True
  | _ => False

section View

variable {heap : eval.heap.Heap} {c : eval.heap.Cell} {d : eval.heap.Draft}

theorem reqParts_view {r : eval.heap.Req} {rd : eval.heap.ReqDraft} (hr : ReqDraftOf heap r rd) :
    reqParts heap r = reqDraftParts rd := by
  cases r <;> cases rd <;> simp only [ReqDraftOf] at hr <;> simp only [reqParts, reqDraftParts]
  all_goals first
    | rw [hr]
    | (unfold spanIds; rw [hr.2.2])
    | rw [hr.2.2]
    | (unfold spanIds; rw [hr.2])

/-- The parts of a cell are those of its draft. -/
theorem cellParts_view (hv : eval.heap.view heap c = ok d) : cellParts heap c = draftParts d := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  cases c <;> cases d <;> simp only [CellDraft] at hd <;> simp only [cellParts, draftParts]
  all_goals first
    | (obtain ⟨rfl, _⟩ := hd; rfl)
    | (obtain ⟨rfl, rfl, rfl, rfl⟩ := hd; rfl)
    | (obtain ⟨rfl, rfl, -, e⟩ := hd; rw [e])
    | (obtain ⟨rfl, hr⟩ := hd; rw [reqParts_view hr])
    | obtain ⟨rfl, rfl⟩ := hd
    | (unfold spanIds; rw [hd.2.1, hd.2.2.2])
    | (unfold spanIds; rw [hd.2])

/-- A cell is valid exactly when its draft is. -/
theorem cellValid_iff_view (hv : eval.heap.view heap c = ok d) : CellValid heap c ↔ DraftValid heap d := by
  have hd := (view_eq_ok_iff _ _ _).mp hv
  cases c <;> cases d <;> simp only [CellDraft] at hd <;> simp only [CellValid, DraftValid]
  case Num.Num => simp only [numberRep_iff_of_draft hd]
  case Amount.Amount => simp only [numberRep_iff_of_draft hd.1]
  case Keyed.Keyed => unfold spanIds; rw [hd.2.1, hd.2.2.2]
  case Source.Source j r j' rd =>
    obtain ⟨rfl, hr⟩ := hd
    cases r <;> cases rd <;> simp only [ReqDraftOf] at hr
    all_goals first
      | exact Iff.rfl
      | exact exists_congr fun r => and_congr_left' (numberRep_iff_of_draft hr.2.2)

end View

/-! ## Distinct cells below a bound -/

/-- The cells below `n` stand for different keys, values, thunks, instances, frames and subjects. -/
structure UniqBelow (nodes : List ir.program.Node) (heap : eval.heap.Heap) (n : Nat) : Prop where
  path : ∀ i j k, PathRep heap i k → PathRep heap j k → i < n → j < n → i = j
  value : ∀ i j v, ValueRep nodes heap i v → ValueRep nodes heap j v → i < n → j < n → i = j
  thunk : ∀ i j t, ThunkRep nodes heap i t → ThunkRep nodes heap j t → i < n → j < n → i = j
  inst : ∀ i j I, InstanceRep nodes heap i I → InstanceRep nodes heap j I → i < n → j < n → i = j
  frame : ∀ i j Φ, FrameRep nodes heap i Φ → FrameRep nodes heap j Φ → i < n → j < n → i = j
  subject : ∀ i j s, SubjectRep nodes heap i s → SubjectRep nodes heap j s → i < n → j < n →
    i = j
  source : ∀ i j s, SourceRep nodes heap i s → SourceRep nodes heap j s → i < n → j < n → i = j

/-- In an extension of a heap that keeps its invariant, the old cells stand for different things. -/
theorem HeapInv.uniqBelow {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hw : HeapInv nodes h) (hh : HeapExtends h h') :
    UniqBelow nodes h' h.cells.val.length := by
  have hd := hw.down hh
  exact ⟨fun i j k a b hi hj => hw.path i j k (hd.path a hi) (hd.path b hj),
    fun i j v a b hi hj => hw.value i j v (hd.value a hi) (hd.value b hj),
    fun i j v a b hi hj => hw.thunk i j v (hd.thunk a hi) (hd.thunk b hj),
    fun i j v a b hi hj => hw.inst i j v (hd.inst a hi) (hd.inst b hj),
    fun i j v a b hi hj => hw.frame i j v (hd.frame a hi) (hd.frame b hj),
    fun i j v a b hi hj => hw.subject i j v (hd.subject a hi) (hd.subject b hj),
    fun i j v a b hi hj => hw.source i j v (hd.source a hi) (hd.source b hj)⟩

/-! ## Equal data -/

theorem usizes_ext {l l' : List Usize} (h : l.map (·.val) = l'.map (·.val)) : l = l' :=
  (List.map_injective_iff.mpr (fun (x y : Usize) (hxy : x.val = y.val) => usize_ext hxy)) h

theorem slice_usizes_ext {a b : Slice Usize} (h : a.val.map (·.val) = b.val.map (·.val)) : a = b :=
  Slice.ext _ _ (usizes_ext h)

theorem opt_ext {o o' : Option Usize} {ol : Option Nat} (h : OptNatRep o ol) (h' : OptNatRep o' ol) :
    o = o' := by
  cases o <;> cases o' <;> cases ol <;> simp only [OptNatRep] at h h'
  all_goals first | rfl | exact congrArg some (usize_ext (h.1.trans h'.1.symm))

theorem seg_ext {a b : eval.heap.Seg} {g : Segment} (ha : SegRep a g) (hb : SegRep b g) : a = b := by
  cases a <;> cases b <;> cases g <;> simp only [SegRep] at ha hb
  all_goals (congr 1; exact usize_ext (ha.1.trans hb.1.symm))

theorem natRep_ext {a b : Usize} {n : Nat} (ha : NatRep a n) (hb : NatRep b n) : a = b :=
  usize_ext (ha.1.trans hb.1.symm)

theorem opIr_inj {o p : ir.syntax.Op} (h : opIr o = opIr p) : o = p := by
  cases o <;> cases p <;> simp [opIr] at h ⊢

/-- Two lists of ids below `n` that stand for one list are equal when the ids below `n` stand for
different things. -/
theorem forall₂_unique {α : Type} {R : Nat → α → Prop} {n : Nat}
    (hu : ∀ i j x, R i x → R j x → i < n → j < n → i = j) {l l' : List Nat} {xs : List α}
    (h : List.Forall₂ R l xs) (h' : List.Forall₂ R l' xs) (hl : ∀ x ∈ l, x < n)
    (hl' : ∀ x ∈ l', x < n) : l = l' := by
  induction h generalizing l' with
  | nil => cases h'; rfl
  | cons h1 _ ih =>
    cases h' with
    | cons h1' h2' =>
      rw [hu _ _ _ h1 h1' (hl _ List.mem_cons_self) (hl' _ List.mem_cons_self),
        ih h2' (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          (fun x hx => hl' x (List.mem_cons_of_mem _ hx))]

theorem measDraft_unique {m m' : eval.heap.MeasDraft} {N : Meas} (hm : MeasDraftRep m N)
    (hm' : MeasDraftRep m' N) : m = m' := by
  cases m <;> cases m' <;> cases N <;> simp only [MeasDraftRep] at hm hm'
  · rfl
  · exact congrArg _ (Slice.ext _ _ ((dim_inj hm hm').mpr rfl))

/-- Two lists of enclosings that stand for one list are equal when the expressions are distinct. -/
theorem enclosings_inj {nodes : List ir.program.Node} (he : ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j) :
    ∀ (a a' : List eval.heap.Enclosing) (bl : List (Expr × Nat)),
    List.Forall₂ (EnclosingRep nodes) a bl → List.Forall₂ (EnclosingRep nodes) a' bl → a = a'
  | [], _, _, h, h' => by cases h; cases h'; rfl
  | x :: xs, a', _, h, h' => by
    cases h with
    | cons h1 hr =>
      cases h' with
      | @cons x' _ xs' _ h1' hr' =>
        have e1 : x.operator = x'.operator := usize_ext (he _ _ _ h1.1 h1'.1)
        have e2 : x.position = x'.position := usize_ext (h1.2.1.trans h1'.2.1.symm)
        rw [enclosings_inj he xs xs' _ hr hr']
        cases x; cases x'; simp only at e1 e2; rw [e1, e2]

section Unique

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {n : Nat}
  (hu : UniqBelow nodes heap n)
include hu

theorem UniqBelow.args : ∀ (a a' : List eval.heap.Arg) (al : List (Nat × Thunk)),
    InstArgsRep nodes heap a al → InstArgsRep nodes heap a' al →
    (∀ x ∈ a, x.thunk.val < n) → (∀ x ∈ a', x.thunk.val < n) → a = a'
  | [], _, _, h, h', _, _ => by cases h; cases h'; rfl
  | x :: xs, a', _, h, h', hl, hl' => by
    cases h with
    | cons hn ht hr =>
      cases h' with
      | @cons x' xs' _ _ _ hn' ht' hr' =>
        have e1 : x.label = x'.label := natRep_ext hn hn'
        have e2 : x.thunk = x'.thunk := usize_ext (hu.thunk _ _ _ ht ht'
          (hl _ List.mem_cons_self) (hl' _ List.mem_cons_self))
        rw [UniqBelow.args xs xs' _ hr hr' (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          (fun y hy => hl' y (List.mem_cons_of_mem _ hy))]
        cases x; cases x'; simp only at e1 e2; rw [e1, e2]

/-- The rows of two tables laid out from the position `o` of their values, which stand for the
same rows, are equal, and so are their values from `o`. -/
theorem UniqBelow.rows : ∀ (rs rs' : List eval.heap.Row) (V V' : List Nat) (o : Nat)
    (rl : List (Instance × List Value)),
    KeyedLayout heap o rs (V.drop o) → KeyedLayout heap o rs' (V'.drop o) →
    RowsRep nodes heap V rs rl → RowsRep nodes heap V' rs' rl →
    (∀ x ∈ V, x < n) → (∀ x ∈ V', x < n) → (∀ r ∈ rs, r.instance.val < n) →
    (∀ r ∈ rs', r.instance.val < n) → rs = rs' ∧ V.drop o = V'.drop o
  | [], rs', V, V', o, rl, hk, hk', hr, hr', _, _, _, _ => by
    cases hr
    cases hr'
    simp only [KeyedLayout] at hk hk'
    exact ⟨rfl, hk.trans hk'.symm⟩
  | r :: rs, rs', V, V', o, rl, hk, hk', hr, hr', hV, hV', hI, hI' => by
    cases hr with
    | @cons _ _ _ I ks rest hi hs hkv hrest =>
      cases hr' with
      | @cons _ r' rs1' _ _ _ hi' hs' hkv' hrest' =>
        cases e : V.drop o with
        | nil => rw [e] at hk; simp only [KeyedLayout] at hk
        | cons v W =>
          cases e' : V'.drop o with
          | nil => rw [e'] at hk'; simp only [KeyedLayout] at hk'
          | cons v' W' =>
            rw [e] at hk
            rw [e'] at hk'
            simp only [KeyedLayout] at hk hk'
            obtain ⟨hc, hst, hkl, hk⟩ := hk
            obtain ⟨hc', hst', hkl', hk'⟩ := hk'
            have hW : V.drop (o + 1) = W := by rw [← List.tail_drop, e]; rfl
            have hW' : V'.drop (o + 1) = W' := by rw [← List.tail_drop, e']; rfl
            have hvV : v ∈ V := List.mem_of_mem_drop (by rw [e]; exact List.mem_cons_self)
            have hvV' : v' ∈ V' := List.mem_of_mem_drop (by rw [e']; exact List.mem_cons_self)
            have ei : r.instance = r'.instance := usize_ext (hu.inst _ _ _ hi hi'
              (hI _ List.mem_cons_self) (hI' _ List.mem_cons_self))
            have ev : v = v' := hu.value _ _ _ (.inst hc hi) (.inst hc' (ei ▸ hi'))
              (hV _ hvV) (hV' _ hvV')
            have hl1 := hkv.length_eq
            have hl2 := hkv'.length_eq
            simp only [List.length_take, List.length_drop] at hl1 hl2
            have ekl : r.key_len = r'.key_len := usize_ext (by omega)
            have est : r.key_start = r'.key_start := usize_ext (by omega)
            have er : r = r' := by
              cases r; cases r'; simp only at ei ekl est; rw [ei, ekl, est]
            subst er
            rw [hst] at hkv hkv'
            rw [hW] at hkv
            rw [hW'] at hkv'
            have ekeys := forall₂_unique hu.value hkv hkv'
              (fun x hx => hV x (List.mem_of_mem_drop (hW ▸ List.mem_of_mem_take hx)))
              (fun x hx => hV' x (List.mem_of_mem_drop (hW' ▸ List.mem_of_mem_take hx)))
            have hd1 : W.drop r.key_len.val = V.drop (o + 1 + r.key_len.val) := by
              rw [← hW, List.drop_drop]
            have hd2 : W'.drop r.key_len.val = V'.drop (o + 1 + r.key_len.val) := by
              rw [← hW', List.drop_drop]
            rw [hd1] at hk
            rw [hd2] at hk'
            obtain ⟨ers, eV⟩ := UniqBelow.rows rs rs1' V V' _ rest hk hk' hrest hrest' hV hV'
              (fun x hx => hI x (List.mem_cons_of_mem _ hx))
              (fun x hx => hI' x (List.mem_cons_of_mem _ hx))
            refine ⟨by rw [ers], ?_⟩
            rw [ev, ← List.take_append_drop r.key_len.val W, ← List.take_append_drop r.key_len.val W',
              ekeys, hd1, hd2, eV]

/-- Two drafts with parts below `n`, valid, that stand for one value are equal. -/
theorem UniqBelow.value_draft {d d' : eval.heap.Draft} {v : Value}
    (hp : ∀ j ∈ draftParts d, j < n) (hp' : ∀ j ∈ draftParts d', j < n)
    (hl : DraftValid heap d) (hl' : DraftValid heap d')
    (h1 : ValueDraftRep nodes heap d v) (h2 : ValueDraftRep nodes heap d' v) : d = d' := by
  cases v
  case radical x D =>
    cases x <;> cases d <;> simp only [ValueDraftRep] at h1 <;> cases d' <;>
      simp only [ValueDraftRep] at h2
    · rename_i id dim other dim'
      obtain ⟨dm,_,a, b, c⟩ := h1
      obtain ⟨dn,_,A, B, C⟩ := h2
      have dims := Slice.ext _ _ ((dim_inj dm dn).mpr rfl)
      have ha := usize_ext (hu.value _ _ _ a A (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))
      have hb := usize_ext (hu.value _ _ _ b B (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))
      have hc := usize_ext (hu.value _ _ _ c C (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))
      cases id; cases other
      simp only at ha hb hc
      subst_vars; rfl
    · rename_i id dim other dim'
      obtain ⟨dm,_,_,a, b, c, d, e, f⟩ := h1
      obtain ⟨dn,_,_,A, B, C, D, E, F⟩ := h2
      have dims := Slice.ext _ _ ((dim_inj dm dn).mpr rfl)
      have ha := usize_ext (hu.value _ _ _ a A (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))
      have hb := usize_ext (hu.value _ _ _ b B (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))
      have hc := usize_ext (hu.value _ _ _ c C (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))
      have hd := usize_ext (hu.value _ _ _ d D (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))
      have he := usize_ext (hu.value _ _ _ e E (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))
      have hf := usize_ext (hu.value _ _ _ f F (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))
      obtain ⟨⟨_,_,_⟩,_,_,_⟩ := id
      obtain ⟨⟨_,_,_⟩,_,_,_⟩ := other
      simp only at ha hb hc hd he hf
      subst_vars; rfl
  all_goals cases d <;> simp only [ValueDraftRep] at h1; cases d' <;>
    simp only [ValueDraftRep] at h2
  case bool.Bool.Bool => rw [h1, h2]
  case num.Num.Num =>
    obtain ⟨r, rfl, hv, hq⟩ := h1
    obtain ⟨r', rfl, hv', hq'⟩ := h2
    rw [hv.unique hv' (hq.trans hq'.symm)]
  case amt.Amount.Amount m m' =>
    obtain ⟨⟨r, rfl, hv, hq⟩, hm⟩ := h1
    obtain ⟨⟨r', rfl, hv', hq'⟩, hm'⟩ := h2
    rw [hv.unique hv' (hq.trans hq'.symm), measDraft_unique hm hm']
  case text.Text.Text w w' =>
    exact congrArg _ (Slice.ext _ _ ((List.map_injective_iff.mpr
      (fun (x y : U32) (hxy : x.val = y.val) => UScalar.eq_of_val_eq hxy)) (h1.trans h2.symm)))
  case range.Range.Range a b a' b' =>
    have ea := hu.value _ _ _ h1.1 h2.1 (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts]))
    have eb := hu.value _ _ _ h1.2 h2.2 (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts]))
    rw [usize_ext ea, usize_ext eb]
  case list.List.List l l' =>
    exact congrArg _ (slice_usizes_ext (forall₂_unique hu.thunk h1 h2
      (fun x hx => hp x (by simpa [draftParts] using hx))
      (fun x hx => hp' x (by simpa [draftParts] using hx))))
  case inst.Inst.Inst =>
    rw [usize_ext (hu.inst _ _ _ h1 h2 (hp _ (by simp [draftParts]))
      (hp' _ (by simp [draftParts])))]
  case keyed.Keyed.Keyed rs vs rs' vs' =>
    have hV : ∀ x ∈ vs.val.map (·.val), x < n := fun x hx =>
      hp x (by simp only [draftParts]; exact List.mem_append_right _ hx)
    have hV' : ∀ x ∈ vs'.val.map (·.val), x < n := fun x hx =>
      hp' x (by simp only [draftParts]; exact List.mem_append_right _ hx)
    have hI : ∀ r ∈ rs.val, r.instance.val < n := fun r hr =>
      hp _ (by simp only [draftParts]; exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    have hI' : ∀ r ∈ rs'.val, r.instance.val < n := fun r hr =>
      hp' _ (by simp only [draftParts]; exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    obtain ⟨ers, evs⟩ := hu.rows rs.val rs'.val _ _ 0 _ hl hl' h1 h2 hV hV' hI hI'
    simp only [List.drop_zero] at evs
    rw [Slice.ext _ _ ers, slice_usizes_ext evs]

/-- Two drafts with parts below `n` that stand for one thunk are equal. -/
theorem UniqBelow.thunk_draft {d d' : eval.heap.Draft} {t : Thunk}
    (hex : NeedsExprs d → ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j) (hp : ∀ j ∈ draftParts d, j < n) (hp' : ∀ j ∈ draftParts d', j < n)
    (h1 : ThunkDraftRep nodes heap d t) (h2 : ThunkDraftRep nodes heap d' t) : d = d' := by
  cases d <;> cases t <;> simp only [ThunkDraftRep] at h1 <;> cases d' <;>
    simp only [ThunkDraftRep] at h2
  case Ready.ready.Ready =>
    rw [usize_ext (hu.value _ _ _ h1 h2 (hp _ (by simp [draftParts]))
      (hp' _ (by simp [draftParts])))]
  case Pending.pending.Pending =>
    rw [usize_ext (hex trivial _ _ _ h1.1 h2.1), usize_ext (hu.frame _ _ _ h1.2 h2.2
      (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))]

/-- Two drafts with parts below `n` that stand for one key are equal. -/
theorem UniqBelow.path_draft {d d' : eval.heap.Draft} {k : Key}
    (hp : ∀ j ∈ draftParts d, j < n) (hp' : ∀ j ∈ draftParts d', j < n)
    (h1 : PathDraftRep heap d k) (h2 : PathDraftRep heap d' k) : d = d' := by
  cases d <;> simp only [PathDraftRep] at h1 <;> cases d' <;> simp only [PathDraftRep] at h2
  · rfl
  · obtain ⟨k0, g, rfl, -, -⟩ := h2; simp at h1
  · obtain ⟨k0, g, rfl, -, -⟩ := h1; simp at h2
  · obtain ⟨k0, g, rfl, hk, hs⟩ := h1
    obtain ⟨k0', g', e, hk', hs'⟩ := h2
    obtain ⟨rfl, eg⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, and_true] at eg
    subst eg
    rw [usize_ext (hu.path _ _ _ hk hk' (hp _ (by simp [draftParts]))
      (hp' _ (by simp [draftParts]))), seg_ext hs hs']

/-- Two drafts with parts below `n` that stand for one instance are equal. -/
theorem UniqBelow.instance_draft {d d' : eval.heap.Draft} {I : Instance}
    (hp : ∀ j ∈ draftParts d, j < n) (hp' : ∀ j ∈ draftParts d', j < n)
    (h1 : InstanceDraftRep nodes heap d I) (h2 : InstanceDraftRep nodes heap d' I) : d = d' := by
  cases d <;> cases I <;> simp only [InstanceDraftRep] at h1; cases d' <;>
    simp only [InstanceDraftRep] at h2
  obtain ⟨hd, hk, ha⟩ := h1
  obtain ⟨hd', hk', ha'⟩ := h2
  rw [natRep_ext hd hd', usize_ext (hu.path _ _ _ hk hk' (hp _ (by simp [draftParts]))
    (hp' _ (by simp [draftParts]))), Slice.ext _ _ (hu.args _ _ _ ha ha'
    (fun x hx => hp _ (by simp only [draftParts]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
    (fun x hx => hp' _ (by simp only [draftParts]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩))))]

/-- Two drafts with parts below `n` that stand for one frame are equal. -/
theorem UniqBelow.frame_draft {d d' : eval.heap.Draft} {Φ : Frame}
    (hex : NeedsExprs d → ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j) (hp : ∀ j ∈ draftParts d, j < n) (hp' : ∀ j ∈ draftParts d', j < n)
    (h1 : FrameDraftRep nodes heap d Φ) (h2 : FrameDraftRep nodes heap d' Φ) : d = d' := by
  obtain ⟨I, bs, ol⟩ := Φ
  cases bs with
  | nil =>
    cases d <;> simp only [FrameDraftRep] at h1; cases d' <;> simp only [FrameDraftRep] at h2
    rw [usize_ext (hu.inst _ _ _ h1.1 h2.1 (hp _ (by simp [draftParts]))
      (hp' _ (by simp [draftParts]))), opt_ext h1.2 h2.2]
  | cons x bl =>
    obtain ⟨⟨t, m⟩, e⟩ := x
    cases d <;> simp only [FrameDraftRep] at h1; cases d' <;> simp only [FrameDraftRep] at h2
    obtain ⟨hj, ho, ht, hn, he, hf⟩ := h1
    obtain ⟨hj', ho', ht', hn', he', hf'⟩ := h2
    rename_i j o b p j' o' b' p'
    have eb : b = b' := by
      have e1 := usize_ext (hu.thunk _ _ _ ht ht' (hp _ (by simp [draftParts]))
        (hp' _ (by simp [draftParts])))
      have e2 := usize_ext (hn.1.trans hn'.1.symm)
      have e3 := usize_ext (hex trivial _ _ _ he he')
      cases b; cases b'; simp only at e1 e2 e3; rw [e1, e2, e3]
    rw [usize_ext (hu.inst _ _ _ hj hj' (hp _ (by simp [draftParts]))
      (hp' _ (by simp [draftParts]))), opt_ext ho ho', eb,
      usize_ext (hu.frame _ _ _ hf hf' (hp _ (by simp [draftParts])) (hp' _ (by simp [draftParts])))]

/-- Two drafts with parts below `n` that stand for one subject are equal. -/
theorem UniqBelow.subject_draft {d d' : eval.heap.Draft} {s : Subject}
    (hex : NeedsExprs d → ∀ i j e, ExprRep nodes i e → ExprRep nodes j e → i = j) (hp : ∀ j ∈ draftParts d, j < n) (hp' : ∀ j ∈ draftParts d', j < n)
    (h1 : SubjectDraftRep nodes heap d s) (h2 : SubjectDraftRep nodes heap d' s) : d = d' := by
  cases d <;> simp only [SubjectDraftRep] at h1; cases d' <;> simp only [SubjectDraftRep] at h2
  rw [usize_ext (hu.path _ _ _ h1.1 h2.1 (hp _ (by simp [draftParts]))
    (hp' _ (by simp [draftParts]))), opt_ext h1.2.1 h2.2.1,
    Slice.ext _ _ (enclosings_inj (hex trivial) _ _ _ h1.2.2 h2.2.2)]

theorem UniqBelow.req_draft {r r' : eval.heap.ReqDraft} {q : Requirement}
    (hp : ∀ j ∈ reqDraftParts r, j < n) (hp' : ∀ j ∈ reqDraftParts r', j < n)
    (h1 : ReqDraftRep nodes heap r q) (h2 : ReqDraftRep nodes heap r' q) : r = r' := by
  have hvs : ∀ {a b : Slice Usize} {ws : List Value},
      List.Forall₂ (ValueRep nodes heap) (a.val.map (·.val)) ws →
      List.Forall₂ (ValueRep nodes heap) (b.val.map (·.val)) ws →
      (∀ x ∈ a.val.map (·.val), x < n) → (∀ x ∈ b.val.map (·.val), x < n) → a = b :=
    fun h h' hl hl' => slice_usizes_ext (forall₂_unique hu.value h h' hl hl')
  cases q <;> cases r <;> simp only [ReqDraftRep] at h1 <;> cases r' <;>
    simp only [ReqDraftRep] at h2
  case shape.Shape.Shape => rw [(ty_inj h1 h2).mpr rfl]
  case stepPositive.StepPositive.StepPositive =>
    rw [usize_ext (hu.value _ _ _ h1 h2 (hp _ (by simp [reqDraftParts]))
      (hp' _ (by simp [reqDraftParts])))]
  case exactScalePositive.ExactScalePositive.ExactScalePositive =>
    rw [natRep_ext h1.1 h2.1, natRep_ext h1.2.1 h2.2.1,
      usize_ext (hu.value _ _ _ h1.2.2 h2.2.2 (hp _ (by simp [reqDraftParts]))
        (hp' _ (by simp [reqDraftParts])))]
  case countWhole.CountWhole.CountWhole =>
    rw [usize_ext (hu.value _ _ _ h1 h2 (hp _ (by simp [reqDraftParts]))
      (hp' _ (by simp [reqDraftParts])))]
  case keyContainsValue.KeyContainsValue.KeyContainsValue =>
    rw [usize_ext (hu.value _ _ _ h1 h2 (hp _ (by simp [reqDraftParts]))
      (hp' _ (by simp [reqDraftParts])))]
  case insideDomain.InsideDomain.InsideDomain =>
    rw [opIr_inj (h1.1.trans h2.1.symm), hvs h1.2 h2.2 hp hp']
  case withinExactLimit.WithinExactLimit.WithinExactLimit => rw [opIr_inj (h1.trans h2.symm)]
  case precisionEnough.PrecisionEnough.PrecisionEnough =>
    rw [opIr_inj (h1.1.trans h2.1.symm), hvs h1.2 h2.2 hp hp']
  case match_.Match.Match => rw [hvs h1 h2 hp hp']
  case stated.Stated.Stated => rw [natRep_ext h1.1 h2.1, hvs h1.2 h2.2 hp hp']
  case keysDistinct.KeysDistinct.KeysDistinct => rw [hvs h1 h2 hp hp']
  case scalePositive.ScalePositive.ScalePositive =>
    obtain ⟨hm, hu', r, rfl, hv, hq⟩ := h1
    obtain ⟨hm', hu'', r', rfl, hv', hq'⟩ := h2
    rw [natRep_ext hm hm', natRep_ext hu' hu'', hv.unique hv' (hq.trans hq'.symm)]
  all_goals rfl

/-- Two drafts with parts below `n` that stand for one source are equal. -/
theorem UniqBelow.source_draft {d d' : eval.heap.Draft} {s : Source}
    (hp : ∀ j ∈ draftParts d, j < n) (hp' : ∀ j ∈ draftParts d', j < n)
    (h1 : SourceDraftRep nodes heap d s) (h2 : SourceDraftRep nodes heap d' s) : d = d' := by
  cases d <;> simp only [SourceDraftRep] at h1; cases d' <;> simp only [SourceDraftRep] at h2
  rw [usize_ext (hu.subject _ _ _ h1.1 h2.1 (hp _ (by simp [draftParts]))
    (hp' _ (by simp [draftParts]))), hu.req_draft
    (fun x hx => hp x (by simp only [draftParts]; exact List.mem_cons_of_mem _ hx))
    (fun x hx => hp' x (by simp only [draftParts]; exact List.mem_cons_of_mem _ hx)) h1.2 h2.2]

/-- Two drafts with parts below `n` that stand for the sources of one violation are equal. -/
theorem UniqBelow.sources_draft {d d' : eval.heap.Draft} {ss : List Source}
    (hp : ∀ j ∈ draftParts d, j < n) (hp' : ∀ j ∈ draftParts d', j < n)
    (h1 : SourcesDraftRep nodes heap d ss) (h2 : SourcesDraftRep nodes heap d' ss) : d = d' := by
  cases d <;> simp only [SourcesDraftRep] at h1; cases d' <;> simp only [SourcesDraftRep] at h2
  rw [slice_usizes_ext (forall₂_unique hu.source h1 h2 (fun x hx => hp x hx)
    (fun x hx => hp' x hx))]

end Unique

end Lemma.Link.HeapSpec
