module
public import Proofs.Machine.History
public import Proofs.Query.RustCanon
public import Proofs.Heap.Complete
public import Proofs.Heap.InternKeyed
public import Proofs.Steps.KeyedIndex
public import Proofs.Bytes.KeyedSize
public import Proofs.Heap.Frame
import all Aeneas.Data.Coinductive.ITreeWP.DWLP

/-! `Renamer::build` of `engine/src/core/eval/query/canon.rs`: the cell from the swaps
of the cells it holds.

A draft `d'` is a draft `d` renamed by `fk` when every cell that `d` holds is renamed to the cell
that `d'` holds in its place, and the rest is equal (`DraftRenamed`); the draft `d'` then stands for
what `d` stands for, renamed (`valueDraftRep_renamed`, ...). `build` makes such a draft from the
cells of the memo, and interns it, or gives the cell itself when the memo renames every cell it
holds to itself (`build_spec`). The keys of every table of a well formed heap have a range at
most at their last part (`wfHeap_keyRangeLast`), so that the index of a renamed table is made. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryCanon

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren

/-! ## Kinds of cells -/

/-- The kind of a cell: a key, a value, a thunk, an instance, a frame, or none of these. -/
def cellKind : eval.heap.Cell → Nat
  | .PathEnd | .PathPush _ _ => 0
  | .Radical _ _ | .Pair _ _ => 1
  | .Bool _ | .Num _ | .Amount _ _ | .Text _ | .Range _ _ | .List _ | .Inst _ | .Keyed _ _ => 1
  | .Ready _ | .Pending _ _ => 2
  | .Instance _ _ _ => 3
  | .FrameRoot _ _ | .Frame _ _ _ _ => 4
  | _ => 5

section Kinds

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}

theorem _root_.Lemma.Link.PathRep.kind {k : Key} (h : PathRep heap i k) :
    ∃ c, heap.cells.val[i]? = some c ∧ cellKind c = 0 := by
  cases h <;> exact ⟨_, ‹_›, rfl⟩

theorem _root_.Lemma.Link.ValueRep.kind {v : Value} (h : ValueRep nodes heap i v) :
    ∃ c, heap.cells.val[i]? = some c ∧ cellKind c = 1 := by
  cases h <;> exact ⟨_, ‹_›, rfl⟩

theorem _root_.Lemma.Link.ThunkRep.kind {t : Thunk} (h : ThunkRep nodes heap i t) :
    ∃ c, heap.cells.val[i]? = some c ∧ cellKind c = 2 := by
  cases h <;> exact ⟨_, ‹_›, rfl⟩

theorem _root_.Lemma.Link.InstanceRep.kind {I : Instance} (h : InstanceRep nodes heap i I) :
    ∃ c, heap.cells.val[i]? = some c ∧ cellKind c = 3 := by
  cases h; exact ⟨_, ‹_›, rfl⟩

theorem _root_.Lemma.Link.FrameRep.kind {Φ : Frame} (h : FrameRep nodes heap i Φ) :
    ∃ c, heap.cells.val[i]? = some c ∧ cellKind c = 4 := by
  cases h <;> exact ⟨_, ‹_›, rfl⟩

theorem kind_ne {a b : Nat}
    (ha : ∃ c, heap.cells.val[i]? = some c ∧ cellKind c = a)
    (hb : ∃ c, heap.cells.val[i]? = some c ∧ cellKind c = b) (h : a ≠ b) : False := by
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨c', hc', rfl⟩ := hb
  cases Lists.cell_eq hc hc'
  exact h rfl

/-! ## A renamed cell stands for what the cell stands for, renamed -/

variable {fk : Key → Key} {j x : Nat}

theorem renamed_path (hr : CellRenamed nodes heap fk j x) {k : Key} (hp : PathRep heap j k) :
    PathRep heap x (fk k) := by
  rcases hr with ⟨k', a, b⟩ | ⟨v, a, -⟩ | ⟨t, a, -⟩ | ⟨I, a, -⟩ | ⟨Φ, a, -⟩
  · rw [Lists.pathFun hp _ a]; exact b
  · exact (kind_ne hp.kind a.kind (by decide)).elim
  · exact (kind_ne hp.kind a.kind (by decide)).elim
  · exact (kind_ne hp.kind a.kind (by decide)).elim
  · exact (kind_ne hp.kind a.kind (by decide)).elim

theorem renamed_value (hr : CellRenamed nodes heap fk j x) {v : Value}
    (hv : ValueRep nodes heap j v) : ValueRep nodes heap x (rV fk v) := by
  rcases hr with ⟨k, a, -⟩ | ⟨v', a, b⟩ | ⟨t, a, -⟩ | ⟨I, a, -⟩ | ⟨Φ, a, -⟩
  · exact (kind_ne hv.kind a.kind (by decide)).elim
  · rw [Lists.valueFun hv _ a]; exact b
  · exact (kind_ne hv.kind a.kind (by decide)).elim
  · exact (kind_ne hv.kind a.kind (by decide)).elim
  · exact (kind_ne hv.kind a.kind (by decide)).elim

theorem renamed_thunk (hr : CellRenamed nodes heap fk j x) {t : Thunk}
    (ht : ThunkRep nodes heap j t) : ThunkRep nodes heap x (rT fk t) := by
  rcases hr with ⟨k, a, -⟩ | ⟨v', a, -⟩ | ⟨t', a, b⟩ | ⟨I, a, -⟩ | ⟨Φ, a, -⟩
  · exact (kind_ne ht.kind a.kind (by decide)).elim
  · exact (kind_ne ht.kind a.kind (by decide)).elim
  · rw [Lists.thunkFun ht _ a]; exact b
  · exact (kind_ne ht.kind a.kind (by decide)).elim
  · exact (kind_ne ht.kind a.kind (by decide)).elim

theorem renamed_instance (hr : CellRenamed nodes heap fk j x) {I : Instance}
    (hI : InstanceRep nodes heap j I) : InstanceRep nodes heap x (rI fk I) := by
  rcases hr with ⟨k, a, -⟩ | ⟨v', a, -⟩ | ⟨t', a, -⟩ | ⟨I', a, b⟩ | ⟨Φ, a, -⟩
  · exact (kind_ne hI.kind a.kind (by decide)).elim
  · exact (kind_ne hI.kind a.kind (by decide)).elim
  · exact (kind_ne hI.kind a.kind (by decide)).elim
  · rw [Lists.instanceFun hI _ a]; exact b
  · exact (kind_ne hI.kind a.kind (by decide)).elim

theorem renamed_frame (hr : CellRenamed nodes heap fk j x) {Φ : Frame}
    (hΦ : FrameRep nodes heap j Φ) : FrameRep nodes heap x (rF fk Φ) := by
  rcases hr with ⟨k, a, -⟩ | ⟨v', a, -⟩ | ⟨t', a, -⟩ | ⟨I', a, -⟩ | ⟨Φ', a, b⟩
  · exact (kind_ne hΦ.kind a.kind (by decide)).elim
  · exact (kind_ne hΦ.kind a.kind (by decide)).elim
  · exact (kind_ne hΦ.kind a.kind (by decide)).elim
  · exact (kind_ne hΦ.kind a.kind (by decide)).elim
  · rw [Lists.frameFun hΦ _ a]; exact b

end Kinds

/-! ## Drafts renamed -/

section Drafts

variable (nodes : List ir.program.Node) (heap : eval.heap.Heap) (fk : Key → Key)

/-- A row renamed: its instance renamed, its key at the same place. -/
def RowRenamed (r r' : eval.heap.Row) : Prop :=
  CellRenamed nodes heap fk r.instance.val r'.instance.val ∧ r'.key_start = r.key_start ∧
    r'.key_len = r.key_len

/-- An argument renamed: its thunk renamed, the same label. -/
def ArgRenamed (a a' : eval.heap.Arg) : Prop :=
  CellRenamed nodes heap fk a.thunk.val a'.thunk.val ∧ a'.label = a.label

/-- The draft `d'` is the draft `d` with every cell it holds renamed by `fk`, and the rest equal. -/
def DraftRenamed : eval.heap.Draft → eval.heap.Draft → Prop
  | .Bool b, d' => d' = .Bool b
  | .Num y, d' => d' = .Num y
  | .Amount y m, d' => d' = .Amount y m
  | .Text w, d' => d' = .Text w
  | .Range a b, .Range a' b' =>
    CellRenamed nodes heap fk a.val a'.val ∧ CellRenamed nodes heap fk b.val b'.val
  | .List l, .List l' => List.Forall₂ (CellRenamed nodes heap fk) (l.val.map (·.val))
    (l'.val.map (·.val))
  | .Inst j, .Inst j' => CellRenamed nodes heap fk j.val j'.val
  | .Keyed rs vs, .Keyed rs' vs' => List.Forall₂ (RowRenamed nodes heap fk) rs.val rs'.val ∧
    List.Forall₂ (CellRenamed nodes heap fk) (vs.val.map (·.val)) (vs'.val.map (·.val))
  | .Ready v, .Ready v' => CellRenamed nodes heap fk v.val v'.val
  | .Pending e f, .Pending e' f' => e' = e ∧ CellRenamed nodes heap fk f.val f'.val
  | .Instance d p a, .Instance d' p' a' => d' = d ∧ CellRenamed nodes heap fk p.val p'.val ∧
    List.Forall₂ (ArgRenamed nodes heap fk) a.val a'.val
  | .FrameRoot j o, .FrameRoot j' o' => CellRenamed nodes heap fk j.val j'.val ∧ o' = o
  | .Frame j o b p, .Frame j' o' b' p' => CellRenamed nodes heap fk j.val j'.val ∧ o' = o ∧
    CellRenamed nodes heap fk b.thunk.val b'.thunk.val ∧ b'.position = b.position ∧
    b'.operator = b.operator ∧ CellRenamed nodes heap fk p.val p'.val
  | _, _ => False

end Drafts

section DraftReps

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {fk : Key → Key}

theorem forall₂_ren {α β γ δ : Type} {R : α → β → Prop} {P : α → γ → Prop} {Q : β → δ → Prop}
    {f : γ → δ} (h : ∀ a b y, R a b → P a y → Q b (f y)) :
    ∀ {l : List α} {l' : List β} {ys : List γ}, List.Forall₂ R l l' → List.Forall₂ P l ys →
      List.Forall₂ Q l' (ys.map f)
  | [], [], [], _, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons hr hrs, .cons hp hps => .cons (h _ _ _ hr hp) (forall₂_ren h hrs hps)

theorem instArgs_renamed :
    ∀ {xs xs' : List eval.heap.Arg} {al : List (Nat × Thunk)},
      List.Forall₂ (ArgRenamed nodes heap fk) xs xs' → InstArgsRep nodes heap xs al →
      InstArgsRep nodes heap xs' (rArgs fk al)
  | [], [], [], _, _ => by simp only [rArgs]; exact .nil
  | _ :: _, _ :: _, _ :: _, .cons ⟨hc, hlab⟩ hrs, .cons hl ht hr => by
    simp only [rArgs]
    exact .cons (by rw [hlab]; exact hl) (renamed_thunk hc ht) (instArgs_renamed hrs hr)

theorem rowsRep_renamed {VS VS' : List Nat}
    (hV : List.Forall₂ (CellRenamed nodes heap fk) VS VS') :
    ∀ {rs rs' : List eval.heap.Row} {rl : List (Instance × List Value)},
      List.Forall₂ (RowRenamed nodes heap fk) rs rs' → RowsRep nodes heap VS rs rl →
      RowsRep nodes heap VS' rs' (rRows fk rl)
  | [], [], [], _, _ => by simp only [rRows]; exact .nil
  | _ :: _, _ :: _, _ :: _, .cons ⟨hc, hst, hln⟩ hrs, .cons hi hs hk hr => by
    simp only [rRows, rVs_eq]
    refine .cons (renamed_instance hc hi) ?_ ?_ (rowsRep_renamed hV hrs hr)
    · rw [hst, hln, ← hV.length_eq]; exact hs
    · rw [hst, hln]
      exact forall₂_ren (P := ValueRep nodes heap) (Q := ValueRep nodes heap)
        (fun _ _ _ a b => renamed_value a b) (List.forall₂_take _ (List.forall₂_drop _ hV)) hk

/-- A draft renamed stands for the value of the draft, renamed. -/
theorem valueDraftRep_renamed {d d' : eval.heap.Draft} (hd : DraftRenamed nodes heap fk d d')
    {v : Value} (hv : ValueDraftRep nodes heap d v) : ValueDraftRep nodes heap d' (rV fk v) := by
  cases d <;> cases v <;> simp only [ValueDraftRep] at hv <;> simp only [DraftRenamed] at hd
  all_goals first
    | (subst hd; simp only [ValueDraftRep, rV]; exact hv)
    | cases d'
  all_goals simp only at hd
  all_goals simp only [ValueDraftRep, rV]
  all_goals first
    | exact ⟨renamed_value hd.1 hv.1, renamed_value hd.2 hv.2⟩
    | (rw [rTs_eq]
       exact forall₂_ren (P := ThunkRep nodes heap) (Q := ThunkRep nodes heap)
        (fun _ _ _ a b => renamed_thunk a b) hd hv)
    | exact renamed_instance hd hv
    | exact rowsRep_renamed hd.2 hd.1 hv

/-- A draft renamed stands for the thunk of the draft, renamed. -/
theorem thunkDraftRep_renamed {d d' : eval.heap.Draft} (hd : DraftRenamed nodes heap fk d d')
    {t : Thunk} (ht : ThunkDraftRep nodes heap d t) : ThunkDraftRep nodes heap d' (rT fk t) := by
  cases d <;> cases t <;> simp only [ThunkDraftRep] at ht
  all_goals cases d'
  all_goals simp only [DraftRenamed] at hd
  all_goals simp only [ThunkDraftRep, rT]
  · exact renamed_value hd ht
  · rw [hd.1]; exact ⟨ht.1, renamed_frame hd.2 ht.2⟩

/-- A draft renamed stands for the instance of the draft, renamed. -/
theorem instanceDraftRep_renamed {d d' : eval.heap.Draft} (hd : DraftRenamed nodes heap fk d d')
    {I : Instance} (hI : InstanceDraftRep nodes heap d I) :
    InstanceDraftRep nodes heap d' (rI fk I) := by
  cases d <;> cases I <;> simp only [InstanceDraftRep] at hI
  cases d' <;> simp only [DraftRenamed] at hd
  simp only [InstanceDraftRep, rI]
  obtain ⟨rfl, hp, ha⟩ := hd
  exact ⟨hI.1, renamed_path hp hI.2.1, instArgs_renamed ha hI.2.2⟩

/-- A draft renamed stands for the frame of the draft, renamed. -/
theorem frameDraftRep_renamed {d d' : eval.heap.Draft} (hd : DraftRenamed nodes heap fk d d')
    {Φ : Frame} (hΦ : FrameDraftRep nodes heap d Φ) : FrameDraftRep nodes heap d' (rF fk Φ) := by
  obtain ⟨I, bs, ol⟩ := Φ
  cases d <;> cases bs <;> simp only [FrameDraftRep] at hΦ
  all_goals cases d'
  all_goals simp only [DraftRenamed] at hd
  all_goals simp only [FrameDraftRep, rF, rBs]
  · obtain ⟨hj, rfl⟩ := hd
    exact ⟨renamed_instance hj hΦ.1, hΦ.2⟩
  · obtain ⟨hj, rfl, ht, hn, he, hp⟩ := hd
    obtain ⟨hI, ho, ht', hn', he', hp'⟩ := hΦ
    refine ⟨renamed_instance hj hI, ho, renamed_thunk ht ht', by rw [hn]; exact hn',
      by rw [he]; exact he', ?_⟩
    have := renamed_frame hp hp'
    simpa only [rF] using this

/-- Radical coefficients are heap references, but never keys to rename.
The renamer keeps their parent cell without rebuilding a draft. -/
def DraftKindOk : eval.heap.Draft → Prop
  | .Radical _ _ | .Pair _ _ => False
  | .PathEnd | .PathPush _ _ | .Subject _ _ _ | .Source _ _ | .Violation _ => False
  | _ => True

theorem draftKindOk_of_rep {d : eval.heap.Draft}
    (hn : ∀ x dim, ¬ ValueDraftRep nodes heap d (.radical x dim))
    (hk : (∃ v, ValueDraftRep nodes heap d v) ∨ (∃ t, ThunkDraftRep nodes heap d t) ∨
      (∃ I, InstanceDraftRep nodes heap d I) ∨ (∃ Φ, FrameDraftRep nodes heap d Φ)) :
    DraftKindOk d := by
  rcases hk with ⟨v, h⟩ | ⟨t, h⟩ | ⟨I, h⟩ | ⟨⟨I, bs, o⟩, h⟩
  · cases v
    case radical x dim => exact (hn x dim h).elim
    all_goals cases d <;> simp [ValueDraftRep, DraftKindOk] at h ⊢
  · cases d <;> cases t <;> simp [ThunkDraftRep, DraftKindOk] at h ⊢
  · cases d <;> cases I <;> simp [InstanceDraftRep, DraftKindOk] at h ⊢
  · cases d <;> cases bs <;> simp [FrameDraftRep, DraftKindOk] at h ⊢

/-- A draft whose cells are each renamed to itself is renamed to itself. -/
theorem draftRenamed_refl {d : eval.heap.Draft} (hk : DraftKindOk d)
    (h : ∀ j ∈ draftParts d, CellRenamed nodes heap fk j j) : DraftRenamed nodes heap fk d d := by
  cases d <;> simp only [DraftKindOk] at hk <;> simp only [DraftRenamed]
  case Range a b => exact ⟨h _ (by simp [draftParts]), h _ (by simp [draftParts])⟩
  case List l => exact List.forall₂_same.mpr fun j hj => h j (by simpa [draftParts] using hj)
  case Inst j => exact h _ (by simp [draftParts])
  case Keyed rs vs =>
    refine ⟨List.forall₂_same.mpr fun r hr => ⟨h _ ?_, rfl, rfl⟩,
      List.forall₂_same.mpr fun j hj => h j ?_⟩
    · simp only [draftParts, List.mem_append, List.mem_map]
      exact Or.inl ⟨r, hr, rfl⟩
    · simp only [draftParts, List.mem_append]
      exact Or.inr hj
  case Ready v => exact h _ (by simp [draftParts])
  case Pending e f => exact ⟨trivial, h _ (by simp [draftParts])⟩
  case Instance d p a =>
    refine ⟨trivial, h _ (by simp [draftParts]), List.forall₂_same.mpr fun x hx => ⟨h _ ?_, rfl⟩⟩
    simp only [draftParts, List.mem_cons, List.mem_map]
    exact Or.inr ⟨x, hx, rfl⟩
  case FrameRoot j o => exact ⟨h _ (by simp [draftParts]), trivial⟩
  case Frame j o b p =>
    exact ⟨h _ (by simp [draftParts]), trivial, h _ (by simp [draftParts]), trivial, trivial,
      h _ (by simp [draftParts])⟩

/-- The cell `id` that stands for something and whose view is `d`, and a cell `x` whose view is a
draft `d'` that is `d` renamed: `x` is `id` renamed. -/
theorem renamed_of_views {id x : Nat} {c c' : eval.heap.Cell} {d d' : eval.heap.Draft}
    (hc : heap.cells.val[id]? = some c) (hv : eval.heap.view heap c = ok d)
    (hc' : heap.cells.val[x]? = some c') (hv' : eval.heap.view heap c' = ok d')
    (hd : DraftRenamed nodes heap fk d d') (hs : Stands nodes heap id) :
    CellRenamed nodes heap fk id x := by
  rcases hs with ⟨k, h⟩ | ⟨v, h⟩ | ⟨t, h⟩ | ⟨I, h⟩ | ⟨Φ, h⟩
  · have h' := (pathRep_iff_view hc hv).mp h
    cases d <;> simp only [PathDraftRep] at h' <;> simp [DraftRenamed] at hd
  · exact Or.inr (Or.inl ⟨v, h, (valueRep_iff_view hc' hv').mpr
      (valueDraftRep_renamed hd ((valueRep_iff_view hc hv).mp h))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, h, (thunkRep_iff_view hc' hv').mpr
      (thunkDraftRep_renamed hd ((thunkRep_iff_view hc hv).mp h))⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨I, h, (instanceRep_iff_view hc' hv').mpr
      (instanceDraftRep_renamed hd ((instanceRep_iff_view hc hv).mp h))⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Φ, h, (frameRep_iff_view hc' hv').mpr
      (frameDraftRep_renamed hd ((frameRep_iff_view hc hv).mp h))⟩)))

/-- The draft of a cell that stands for something but no key is of a kind that is renamed. -/
theorem draftKindOk_of_stands {id : Nat} {c : eval.heap.Cell} {d : eval.heap.Draft}
    (hc : heap.cells.val[id]? = some c) (hv : eval.heap.view heap c = ok d)
    (hs : Stands nodes heap id) (hnp : ∀ k, ¬ PathRep heap id k)
    (hn : ∀ x dim, ¬ ValueDraftRep nodes heap d (.radical x dim)) : DraftKindOk d := by
  rcases hs with ⟨k, h⟩ | ⟨v, h⟩ | ⟨t, h⟩ | ⟨I, h⟩ | ⟨Φ, h⟩
  · exact (hnp k h).elim
  · exact draftKindOk_of_rep hn (Or.inl ⟨v, (valueRep_iff_view hc hv).mp h⟩)
  · exact draftKindOk_of_rep hn (Or.inr (Or.inl ⟨t, (thunkRep_iff_view hc hv).mp h⟩))
  · exact draftKindOk_of_rep hn (Or.inr (Or.inr (Or.inl ⟨I, (instanceRep_iff_view hc hv).mp h⟩)))
  · exact draftKindOk_of_rep hn (Or.inr (Or.inr (Or.inr ⟨Φ, (frameRep_iff_view hc hv).mp h⟩)))

end DraftReps

/-! ## The loops of `build` -/

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} {a : α} {b : β}
    (h : List.Forall₂ R l m) (hr : R a b) : List.Forall₂ R (l ++ [a]) (m ++ [b]) :=
  List.rel_append h (List.Forall₂.cons hr List.Forall₂.nil)

/-- The first loop of `build`: the cell of the memo of every cell `ks` holds, and whether each is
the cell itself. -/
theorem build_loop0_spec {r : eval.query.canon.Renamer} (hw : WfKeyTable r.memo)
    (s : eval.query.canon.Swap) (ks : alloc.vec.Vec Usize)
    (hall : ∀ j ∈ ks.val, ∃ x, memoGet r s j.val = some x) :
    eval.query.canon.Renamer.build_loop0 r s ks (alloc.vec.Vec.new Usize) true 0#usize ⦃ res =>
      List.Forall₂ (fun (j x : Usize) => memoGet r s j.val = some x.val) ks.val res.1.val ∧
      res.2 = decide (res.1.val = ks.val) ⦄ := by
  unfold eval.query.canon.Renamer.build_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Bool × Usize) => ks.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ks.val.length ∧ q.1.val.length = q.2.2.val ∧
      List.Forall₂ (fun (j x : Usize) => memoGet r s j.val = some x.val)
        (ks.val.take q.2.2.val) q.1.val ∧ q.2.1 = decide (q.1.val = ks.val.take q.2.2.val))
  · rintro ⟨m, sm, k⟩ ⟨hk, hml, hm, hsm⟩
    simp only at hk hml hm hsm ⊢
    unfold eval.query.canon.Renamer.build_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len ks
    · have hlt' : k.val < ks.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨j, hj⟩
      obtain ⟨x0, hx0⟩ := hall j (by rw [hj]; exact List.getElem_mem hlt')
      step with renamer_get_spec hw s j hx0 as ⟨x, hx⟩
      have hml' : m.val.length < Usize.max := by
        have := ks.property; omega
      have htake : ks.val.take (k.val + 1) = ks.val.take k.val ++ [j] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt', hj]; rfl
      have hlen : m.val.length = (ks.val.take k.val).length := by simp [hml]; omega
      split
      · rename_i hsame
        step as ⟨m1, hm1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, by simp [hm1]; omega, ?_, ?_, by omega⟩
        · rw [hk1, htake, hm1]
          exact forall₂_snoc hm (by rw [hx0, hx])
        · have hmeq : m.val = ks.val.take k.val := by simpa [hsame] using hsm
          rw [hk1, htake, hm1, hmeq]
          simp
      · rename_i hsame
        step as ⟨m1, hm1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, by simp [hm1]; omega, ?_, ?_, by omega⟩
        · rw [hk1, htake, hm1]
          exact forall₂_snoc hm (by rw [hx0, hx])
        · have hmne : m.val ≠ ks.val.take k.val := by simpa [hsame] using hsm
          rw [hk1, htake, hm1]
          simp only [false_eq_decide_iff]
          intro h
          exact hmne (List.append_inj_left h hlen)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hks : k.val = ks.val.length := by
        have : ¬ k.val < ks.val.length := by simpa using hlt
        omega
      rw [hks, List.take_length] at hm hsm
      exact ⟨hm, hsm⟩
  · exact ⟨by simp, by simp, by simp, by simp⟩

/-- A row with another instance. -/
def rowWith (r : eval.heap.Row) (m : Usize) : eval.heap.Row := ⟨m, r.key_start, r.key_len⟩

/-- An argument with another thunk. -/
def argWith (a : eval.heap.Arg) (m : Usize) : eval.heap.Arg := ⟨a.label, m⟩

/-- The second loop of `build`: the rows with the instances of the memo. -/
theorem build_loop1_spec (mapped : alloc.vec.Vec Usize) (old : alloc.vec.Vec eval.heap.Row)
    (hlen : old.val.length ≤ mapped.val.length) :
    eval.query.canon.Renamer.build_loop1 mapped old (alloc.vec.Vec.new eval.heap.Row) 0#usize
      ⦃ res => res.val = List.zipWith rowWith old.val mapped.val ⦄ := by
  unfold eval.query.canon.Renamer.build_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Row × Usize) => old.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ old.val.length ∧
      q.1.val = (List.zipWith rowWith old.val mapped.val).take q.2.val)
  · rintro ⟨rs, k⟩ ⟨hk, hrs⟩
    simp only at hk hrs ⊢
    unfold eval.query.canon.Renamer.build_loop1.body
    by_cases hlt : k < alloc.vec.Vec.len old
    · have hlt' : k.val < old.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨m, hm⟩
      step as ⟨r, hr⟩
      have hrl : rs.val.length < Usize.max := by
        rw [hrs]; have := old.property; simp; omega
      step as ⟨rs1, hrs1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hrs1, hrs, hk1, List.take_add_one]
      have hz : (List.zipWith rowWith old.val mapped.val)[k.val]? = some (rowWith r m) := by
        subst hm hr
        simp [hlt', show k.val < mapped.val.length by omega]
      rw [hz]
      rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hks : k.val = old.val.length := by
        have : ¬ k.val < old.val.length := by simpa using hlt
        omega
      rw [hrs, hks, List.take_of_length_le (by simp)]
  · exact ⟨by simp, by simp⟩

/-- The third loop of `build`: the arguments with the thunks of the memo, after the path. -/
theorem build_loop2_spec (mapped : alloc.vec.Vec Usize) (old : alloc.vec.Vec eval.heap.Arg)
    (hlen : old.val.length + 1 ≤ mapped.val.length) :
    eval.query.canon.Renamer.build_loop2 mapped old (alloc.vec.Vec.new eval.heap.Arg) 0#usize
      ⦃ res => res.val = List.zipWith argWith old.val (mapped.val.drop 1) ⦄ := by
  unfold eval.query.canon.Renamer.build_loop2
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Arg × Usize) => old.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ old.val.length ∧
      q.1.val = (List.zipWith argWith old.val (mapped.val.drop 1)).take q.2.val)
  · rintro ⟨ag, k⟩ ⟨hk, has⟩
    simp only at hk has ⊢
    unfold eval.query.canon.Renamer.build_loop2.body
    by_cases hlt : k < alloc.vec.Vec.len old
    · have hlt' : k.val < old.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨a, ha⟩
      step as ⟨k1, hk1⟩
      step as ⟨m, hm⟩
      have hal : ag.val.length < Usize.max := by
        rw [has]; have := old.property; simp; omega
      step as ⟨ag1, has1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [has1, has, hk1, List.take_add_one]
      have hz : (List.zipWith argWith old.val (mapped.val.drop 1))[k.val]? =
          some (argWith a m) := by
        subst ha hm
        have e : k1.val = k.val + 1 := by omega
        simp only [e, List.getElem?_zipWith, List.getElem?_drop]
        rw [List.getElem?_eq_getElem hlt',
          List.getElem?_eq_getElem (show 1 + k.val < mapped.val.length by omega)]
        simp [Nat.add_comm]
      rw [hz]
      rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hks : k.val = old.val.length := by
        have : ¬ k.val < old.val.length := by simpa using hlt
        omega
      rw [has, hks, List.take_of_length_le (by simp)]
  · exact ⟨by simp, by simp⟩

/-! ## The keys of a table of a well formed heap have a range at most at their last part -/

unseal Result in
/-- Every result `ok` of a loop is of an invariant that the results `ok` of its body keep. -/
theorem loop_ok_inv {α β : Type} {f : α → Result (ControlFlow α β)} (I : α → Prop) (Q : β → Prop)
    (h : ∀ x, I x → ∀ r, f x = ok r →
      (match r with | .cont x' => I x' | .done y => Q y))
    {x : α} (hx : I x) {z : β} (hz : loop f x = ok z) : Q z := by
  have key : ∀ x, I x → Aeneas.Data.Coinductive.DWLP failFree (loop f x) (fun z _ => Q z) () := by
    refine loop.fixpoint_induct f
      (fun F => ∀ x, I x → Aeneas.Data.Coinductive.DWLP failFree (F x) (fun z _ => Q z) ()) ?_ ?_
    · exact Lean.Order.admissible_pi_apply _ fun x => Lean.Order.admissible_pi _ fun _ =>
        Aeneas.Data.Coinductive.DWLP.admissible failFree (fun z _ => Q z) ()
    · intro F hF x hx
      refine Aeneas.Data.Coinductive.DWLP.bind (Q₁ := fun r _ => f x = ok r)
        (dwlp_of_ok (f x) _ fun _ h => h) ?_
      rintro r ⟨⟩ hr
      have := h x hx r hr
      cases r with
      | cont x' => exact hF x' this
      | done y => exact Aeneas.Data.Coinductive.DWLP.ret_iff.mpr this
  exact ok_of_dwlp (key x hx) hz

theorem slice_index_eq_ok {α : Type} {v : Slice α} {u : Usize} {x : α}
    (h : Slice.index_usize v u = ok x) : v.val[u.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    rw [ok.injEq] at h
    subst h
    simpa using hy

theorem vec_index_eq_ok {α : Type} {v : alloc.vec.Vec α} {u : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v u = ok x) :
    v.val[u.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  exact (vec_index_usize_eq_ok_iff _ _ _).mp h

theorem usize_add_eq_ok {x y z : Usize} (h : x + y = ok z) (hb : x.val + y.val ≤ Usize.max) :
    z.val = x.val + y.val := by
  obtain ⟨z', hz', hv⟩ := usize_add_ok hb
  rw [hz', ok.injEq] at h
  subst h
  exact hv

/-- `check_range_last` gives `ok` only for a key with no range but at its last part. -/
theorem check_range_last_ok {heap : eval.heap.Heap} {key : Slice Usize}
    (h : eval.keyed.check_range_last heap key = ok ()) :
    ∀ k (hk : k + 1 < key.val.length) (a b : Usize),
      heap.cells.val[(key.val[k]'(by omega)).val]? ≠ some (.Range a b) := by
  unfold eval.keyed.check_range_last eval.keyed.check_range_last_loop at h
  refine loop_ok_inv
    (I := fun (k : Usize) => k.val + 1 ≤ Usize.max ∧
      ∀ j (hj : j < k.val) (hk : j + 1 < key.val.length) (a b : Usize),
      heap.cells.val[(key.val[j]'(by omega)).val]? ≠ some (.Range a b))
    (Q := fun _ => ∀ k (hk : k + 1 < key.val.length) (a b : Usize),
      heap.cells.val[(key.val[k]'(by omega)).val]? ≠ some (.Range a b)) ?_
    ⟨by simp; scalar_tac, fun j hj => absurd hj (by simp)⟩ h
  rintro k ⟨hkl, hI⟩ r hr
  unfold eval.keyed.check_range_last_loop.body at hr
  obtain ⟨i, hi, hr⟩ := (bind_eq_ok _ _ _).mp hr
  have hiv := usize_add_eq_ok hi hkl
  dsimp only at hr
  split at hr
  · rename_i hlt
    have hlt' : k.val + 1 < key.val.length := by
      have : i.val < key.val.length := by simpa using hlt
      simp at hiv; omega
    obtain ⟨i2, hi2, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨c, hc, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨c', hm, hr⟩ := (bind_eq_ok _ _ _).mp hr
    have hi2' := slice_index_eq_ok hi2
    have hc' := vec_index_eq_ok hc
    rw [ok.injEq] at hr
    subst hr
    have hkey := key.property
    refine ⟨by simp at hiv; omega, fun j hj hk a b => ?_⟩
    by_cases hjk : j < k.val
    · exact hI j hjk hk a b
    · have hje : j = k.val := by simp at hiv; omega
      subst hje
      rw [List.getElem?_eq_getElem (by omega)] at hi2'
      simp only [Option.some.injEq] at hi2'
      rw [hi2', hc']
      intro e
      cases e
      simp at hm
  · rename_i hge
    rw [ok.injEq] at hr
    subst hr
    intro j hk a b
    have : ¬ i.val < key.val.length := by simpa using hge
    simp at hiv
    exact hI j (by omega) hk a b

/-- `keyed_index` gives `ok` only when the key of every row is checked by `check_range_last`. -/
theorem keyed_index_checked {heap : eval.heap.Heap} {rows : Slice eval.heap.Row}
    {vs : Slice Usize} {L : eval.keyed.KeyedIndex} (h : eval.keyed.keyed_index heap rows vs = ok L) :
    ∀ i (hi : i < rows.val.length), ∃ key, eval.keyed.key_of vs rows.val[i] = ok key ∧
      eval.keyed.check_range_last heap key = ok () := by
  unfold eval.keyed.keyed_index at h
  obtain ⟨kt, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st, hst, -⟩ := (bind_eq_ok _ _ _).mp h
  unfold eval.keyed.keyed_index_loop0 at hst
  refine loop_ok_inv
    (I := fun (q : eval.table.KeyTable × alloc.vec.Vec (alloc.vec.Vec Usize) ×
        alloc.vec.Vec (Option Usize) × alloc.vec.Vec (Usize × Usize) × eval.table.KeyTable ×
        alloc.vec.Vec (Option Usize) × Usize) =>
      ∀ j (hj : j < q.2.2.2.2.2.2.val) (hl : j < rows.val.length), ∃ key,
        eval.keyed.key_of vs rows.val[j] = ok key ∧ eval.keyed.check_range_last heap key = ok ())
    (Q := fun _ => ∀ i (hi : i < rows.val.length), ∃ key, eval.keyed.key_of vs rows.val[i] = ok key ∧
      eval.keyed.check_range_last heap key = ok ()) ?_ (fun j hj => absurd hj (by simp)) hst
  rintro ⟨kt2, v3, v4, v5, kt3, sp, i⟩ hI r hr
  simp only at hI hr
  unfold eval.keyed.keyed_index_loop0.body at hr
  dsimp only at hr
  split at hr
  · rename_i hlt
    have hlt' : i.val < rows.val.length := by simpa using hlt
    obtain ⟨r0, h0, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨key, hkey, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨u, hchk, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨⟨ok1, ranges⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨i2, hi2, hr⟩ := (bind_eq_ok _ _ _).mp hr
    rw [ok.injEq] at hr
    subst hr
    have hrl := rows.property
    have hiv := usize_add_eq_ok hi2 (by simp; omega)
    have h0' := slice_index_eq_ok h0
    rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at h0'
    intro j hj hl
    simp only at hj
    by_cases hji : j < i.val
    · exact hI j hji hl
    · have hje : j = i.val := by simp at hiv; omega
      subst hje
      refine ⟨key, by rw [h0']; exact hkey, ?_⟩
      cases u
      exact hchk
  · rename_i hge
    rw [ok.injEq] at hr
    subst hr
    intro j hl
    have : ¬ i.val < rows.val.length := by simpa using hge
    exact hI j (by omega) hl

/-- The keys of every table of a well formed heap have a range at most at their last part: the
index of the table that `LookupsAgree` gives is made by `keyed_index`, which checks it. -/
theorem wfHeap_keyRangeLast {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} {rl : List (Instance × List Value)}
    (hv : ValueRep nodes heap i (.keyed rl)) : ∀ r ∈ rl, KeyRangeLast r.2 := by
  cases hv with
  | keyed h0 hs hsv hr =>
    rename_i sp v
    obtain ⟨j, L, rs, ws, -, -, hrs, hws, hki⟩ := hw.lookups.2.2 i sp v h0
    have hrs' : rs.val = spanOf heap.rows.val sp := by
      unfold eval.heap.Heap.rows_of at hrs
      exact ((range_of_eq_ok_iff _ _ _).mp hrs).2
    have hws' : ws.val.map (·.val) = spanIds heap v := by
      unfold eval.heap.Heap.ids_of at hws
      unfold spanIds
      rw [((range_of_eq_ok_iff _ _ _).mp hws).2]
    have hchk := keyed_index_checked hki
    rw [← hrs', ← hws'] at hr
    clear hrs' hws' h0 hs hsv hrs hws hki
    intro r hr'
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hr'
    have hml : m < rs.val.length := by rw [kd_rowsRep_length hr]; exact hm
    obtain ⟨key, hkey, hc⟩ := hchk m hml
    obtain ⟨key', hkey', hrep⟩ := spec_imp_exists (kd_key_of_rep rs ws rl hr m hml)
    rw [hkey, ok.injEq] at hkey'
    subst hkey'
    have hk : kdKeyOf rl m = rl[m].2 := by
      simp [kdKeyOf, List.getElem?_eq_getElem hm]
    rw [hk] at hrep
    intro k v hv hk1 a b e
    subst e
    have hkl : k < key.val.length := by
      have := hrep.length_eq; simp at this; rw [this]; exact (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨hj2, hvr⟩ := kd_forall₂_getElem hrep (j := k) (by simpa using hkl)
    simp only [List.getElem_map] at hvr
    obtain ⟨hk2, hve⟩ := List.getElem_of_getElem? hv
    rw [hve] at hvr
    cases hvr with
    | range h0 _ _ =>
      exact check_range_last_ok hc k (by have := hrep.length_eq; simp at this; omega) _ _ h0

/-! ## The cells that new cells hold -/

/-- The cells that `h'` has and `h` has not each hold at most `m` cells, as `kids` gives them. -/
def NewKidsLe (h h' : eval.heap.Heap) (m : Nat) : Prop :=
  ∀ (q : Nat) (c : eval.heap.Cell), h.cells.val.length ≤ q → h'.cells.val[q]? = some c →
    (cellKids h' c).length ≤ m

theorem newKidsLe_refl (h : eval.heap.Heap) (m : Nat) : NewKidsLe h h m := by
  intro q c hq hc
  have := (List.getElem?_eq_some_iff.mp hc).1
  omega

theorem newKidsLe_mono {h h' : eval.heap.Heap} {m m' : Nat} (a : NewKidsLe h h' m)
    (hm : m ≤ m') : NewKidsLe h h' m' :=
  fun q c hq hc => (a q c hq hc).trans hm

/-- Cells of keys hold no cells, as `kids` gives them. -/
theorem newKidsLe_of_paths {h h' : eval.heap.Heap} (a : NewPaths h h') (m : Nat) :
    NewKidsLe h h' m := by
  intro q c hq hc
  obtain ⟨p, sg, rfl⟩ := a q c hq hc
  simp [cellKids]

/-- The cells of an old heap hold the same cells in an extension of it, for their ranges lie in
their chunks (`WfHeap`). -/
theorem newKidsLe_trans {nodes : List ir.program.Node} {h h1 h2 : eval.heap.Heap}
    (hw1 : WfHeap nodes h1) (he : HeapExtends h1 h2) {m : Nat} (a : NewKidsLe h h1 m)
    (b : NewKidsLe h1 h2 m) : NewKidsLe h h2 m := by
  intro q c hq hc
  by_cases hl : q < h1.cells.val.length
  · obtain ⟨t, ht⟩ := he.1
    rw [← ht, List.getElem?_append_left hl] at hc
    have e : cellKids h2 c = cellKids h1 c := by
      cases c
      case PathPush | Radical | Pair => rfl
      all_goals exact cellParts_extend he (hw1.inv.index.spans hc)
    rw [e]
    exact a q c hq hc
  · exact b q c (by omega) hc

theorem cellKids_length_le (h : eval.heap.Heap) (c : eval.heap.Cell) :
    (cellKids h c).length ≤ (cellParts h c).length := by
  cases c
  case PathPush | Radical | Pair => simp [cellKids]
  all_goals exact le_refl _

/-- `Heap::intern` of a draft adds at most one cell, which holds the cells of the draft. -/
theorem newKidsLe_intern {heap heap' : eval.heap.Heap} {id : Usize} {d : eval.heap.Draft}
    {c : eval.heap.Cell} (hc : heap'.cells.val[id.val]? = some c)
    (hv : eval.heap.view heap' c = ok d)
    (hcase : heap' = heap ∨
      ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id.val = heap.cells.val.length) :
    NewKidsLe heap heap' (draftParts d).length := by
  intro q c' hq hc'
  rcases hcase with rfl | ⟨c0, hcells, hid⟩
  · have := (List.getElem?_eq_some_iff.mp hc').1
    omega
  · have hq' : q = heap.cells.val.length := by
      have := (List.getElem?_eq_some_iff.mp hc').1
      rw [hcells] at this
      simp at this
      omega
    subst hq'
    rw [← hid, hc, Option.some.injEq] at hc'
    subst hc'
    rw [← cellParts_view hv]
    exact cellKids_length_le _ _

/-- A heap extended by cells of keys only stays small. -/
theorem cellsSmall_of_paths {h h' : eval.heap.Heap} (he : HeapExtends h h') (a : NewPaths h h')
    (hs : CellsSmall h) : CellsSmall h' := by
  intro c hc
  obtain ⟨t, ht⟩ := he.1
  obtain ⟨q, hq⟩ := List.getElem_of_mem hc
  by_cases hl : q < h.cells.val.length
  · have e : h'.cells.val[q]? = h.cells.val[q]? := by rw [← ht, List.getElem?_append_left hl]
    rw [List.getElem?_eq_getElem hq.1, hq.2, List.getElem?_eq_getElem hl] at e
    exact (Option.some.inj e) ▸ CellSmall.mono (hs _ (List.getElem_mem hl)) he.1.length_le
  · obtain ⟨p, sg, rfl⟩ := a q c (by omega) (by rw [List.getElem?_eq_getElem hq.1, hq.2])
    trivial

/-! ## What a renamed draft needs to be interned -/

section Intern

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {fk : Key → Key}

theorem cellRenamed_lt {j x : Nat} (h : CellRenamed nodes heap fk j x) :
    x < heap.cells.val.length := by
  rcases h with ⟨_, -, b⟩ | ⟨_, -, b⟩ | ⟨_, -, b⟩ | ⟨_, -, b⟩ | ⟨_, -, b⟩ <;> exact b.lt

theorem stands_extend {h h' : eval.heap.Heap} (he : HeapExtends h h') {i : Nat}
    (hs : Stands nodes h i) : Stands nodes h' i := by
  rcases hs with ⟨k, a⟩ | ⟨v, a⟩ | ⟨t, a⟩ | ⟨I, a⟩ | ⟨Φ, a⟩
  · exact Or.inl ⟨k, heapExtends_path he a⟩
  · exact Or.inr (Or.inl ⟨v, heapExtends_value he a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, heapExtends_thunk he a⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨I, heapExtends_instance he a⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Φ, heapExtends_frame he a⟩)))

/-- Every cell of a renamed draft is a cell renamed. -/
theorem draftRenamed_parts {d d' : eval.heap.Draft} (hd : DraftRenamed nodes heap fk d d') :
    ∀ x ∈ draftParts d', ∃ j, CellRenamed nodes heap fk j x := by
  intro x hx
  have back : ∀ {l l' : List Nat}, List.Forall₂ (CellRenamed nodes heap fk) l l' → x ∈ l' →
      ∃ j, CellRenamed nodes heap fk j x := fun h hx => forall₂_left_ex h.flip hx
  cases d <;> cases d' <;> simp only [DraftRenamed, reduceCtorEq] at hd <;> simp [draftParts] at hx
  case Range.Range => rcases hx with rfl | rfl; exacts [⟨_, hd.1⟩, ⟨_, hd.2⟩]
  case List.List => exact back hd (by simpa using hx)
  case Inst.Inst => subst hx; exact ⟨_, hd⟩
  case Keyed.Keyed =>
    rcases hx with ⟨r', hr', rfl⟩ | hx
    · obtain ⟨r, hr⟩ := forall₂_left_ex hd.1.flip hr'
      exact ⟨_, hr.1⟩
    · exact back hd.2 (by simpa using hx)
  case Ready.Ready => subst hx; exact ⟨_, hd⟩
  case Pending.Pending => subst hx; exact ⟨_, hd.2⟩
  case Instance.Instance =>
    rcases hx with rfl | ⟨a', ha', rfl⟩
    · exact ⟨_, hd.2.1⟩
    · obtain ⟨a, ha⟩ := forall₂_left_ex hd.2.2.flip ha'
      exact ⟨_, ha.1⟩
  case FrameRoot.FrameRoot => subst hx; exact ⟨_, hd.1⟩
  case Frame.Frame =>
    rcases hx with rfl | rfl | rfl
    exacts [⟨_, hd.1⟩, ⟨_, hd.2.2.1⟩, ⟨_, hd.2.2.2.2.2⟩]

theorem forall₂_mono_ {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ S l m
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hr hrs => .cons (h _ _ hr) (forall₂_mono_ h hrs)

/-- A renamed draft stays renamed when the heap is extended. -/
theorem draftRenamed_extend {h h' : eval.heap.Heap} (he : HeapExtends h h')
    {d d' : eval.heap.Draft} (hd : DraftRenamed nodes h fk d d') : DraftRenamed nodes h' fk d d' := by
  have c := fun {i j : Nat} (x : CellRenamed nodes h fk i j) => cellRenamed_extend he x
  cases d <;> cases d' <;> simp only [DraftRenamed, reduceCtorEq] at hd ⊢
  all_goals first
    | exact hd
    | exact ⟨c hd.1, c hd.2⟩
    | exact forall₂_mono_ (fun _ _ x => c x) hd
    | exact c hd
    | exact ⟨forall₂_mono_ (fun _ _ x => ⟨c x.1, x.2⟩) hd.1, forall₂_mono_ (fun _ _ x => c x) hd.2⟩
    | exact ⟨hd.1, c hd.2⟩
    | exact ⟨hd.1, c hd.2.1, forall₂_mono_ (fun _ _ x => ⟨c x.1, x.2⟩) hd.2.2⟩
    | exact ⟨c hd.1, hd.2.1, c hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, c hd.2.2.2.2.2⟩
    | exact ⟨c hd.1, hd.2⟩

/-- A renamed draft holds the expressions of the draft. -/
theorem draftRenamed_inRange {d d' : eval.heap.Draft} (hd : DraftRenamed nodes heap fk d d')
    {n : Nat} (hr : DraftInRange n d) : DraftInRange n d' := by
  cases d <;> cases d' <;> simp only [DraftRenamed, reduceCtorEq] at hd <;>
    simp only [DraftInRange] at hr ⊢
  · rw [hd.1]; exact hr
  · rw [hd.2.2.2.2.1]; exact hr

/-- A renamed draft that is no table is valid when the draft is. -/
theorem draftRenamed_valid {d d' : eval.heap.Draft} (hd : DraftRenamed nodes heap fk d d')
    (hk : KeysFit d) (hv : DraftValid heap d) : DraftValid heap d' := by
  cases d <;> simp only [KeysFit] at hk <;> simp only [DraftRenamed] at hd
  all_goals first
    | (subst hd; exact hv)
    | (cases d' <;> first | (simp only at hd; done) | simp only [DraftValid])

/-- A renamed draft is a table exactly when the draft is. -/
theorem draftRenamed_keysFit {d d' : eval.heap.Draft} (hd : DraftRenamed nodes heap fk d d')
    (hk : KeysFit d) : KeysFit d' := by
  cases d <;> simp only [KeysFit] at hk <;> simp only [DraftRenamed] at hd
  all_goals first
    | (subst hd; trivial)
    | (cases d' <;> first | (simp only at hd; done) | trivial)

/-- The values of a renamed table are laid out by its renamed rows. -/
theorem layout_renamed (hw : WfHeap nodes heap) :
    ∀ {rs rs' : List eval.heap.Row} {vs vs' : List Nat} {o : Nat},
      (∀ r ∈ rs, ∃ I, InstanceRep nodes heap r.instance.val I) →
      List.Forall₂ (RowRenamed nodes heap fk) rs rs' →
      List.Forall₂ (CellRenamed nodes heap fk) vs vs' →
      KeyedLayout heap o rs vs → KeyedLayout heap o rs' vs'
  | [], [], vs, vs', o, _, .nil, hv, hl => by
    simp only [KeyedLayout] at hl ⊢
    subst hl
    cases hv
    rfl
  | r :: rs, r' :: rs', [], vs', o, _, .cons _ _, _, hl => by simp [KeyedLayout] at hl
  | r :: rs, r' :: rs', v :: vs, v' :: vs', o, hI, .cons ⟨hc, hst, hln⟩ hrs, .cons hv hvs, hl => by
    simp only [KeyedLayout] at hl ⊢
    obtain ⟨h0, hs, hlen, hl'⟩ := hl
    obtain ⟨I, hIr⟩ := hI r (List.mem_cons_self ..)
    have hval := renamed_value hv (ValueRep.inst h0 hIr)
    simp only [rV] at hval
    cases hval with
    | inst h1 hj =>
      have e := hw.inv.inst _ _ _ hj (renamed_instance hc hIr)
      refine ⟨by rw [h1, usize_ext e], by rw [hst]; exact hs, by rw [hln, ← hvs.length_eq]; exact hlen,
        ?_⟩
      rw [hln]
      exact layout_renamed hw (fun x hx => hI x (List.mem_cons_of_mem _ hx)) hrs
        (List.forall₂_drop _ hvs) hl'

/-- A key with a range at most at its last part keeps it when renamed. -/
theorem keyRangeLast_rV (key : List Value) (h : KeyRangeLast key) :
    KeyRangeLast (key.map (rV fk)) := by
  intro k v hv hk a b e
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  cases w <;> simp only [rV, reduceCtorEq] at e
  exact h k _ hw (by simpa using hk) _ _ rfl

/-- A renamed draft holds as many cells as the draft. -/
theorem draftRenamed_length {d d' : eval.heap.Draft} (hd : DraftRenamed nodes heap fk d d') :
    (draftParts d').length = (draftParts d).length := by
  cases d <;> cases d' <;> simp only [DraftRenamed, reduceCtorEq] at hd <;>
    simp only [draftParts, List.length_map, List.length_cons, List.length_append, List.length_nil]
  all_goals first
    | (simpa using hd.length_eq.symm)
    | (have e1 := hd.1.length_eq; have e2 := hd.2.length_eq
       simp only [List.length_map] at e1 e2; omega)
    | (have e1 := hd.2.2.length_eq; omega)

/-- A renamed draft holds as many cells as the cell of the draft, as `kids` gives them. -/
theorem draftRenamed_kids {c : eval.heap.Cell} {d d' : eval.heap.Draft}
    (hv : eval.heap.view heap c = ok d) (hd : DraftRenamed nodes heap fk d d') :
    (draftParts d').length = (cellKids heap c).length := by
  rw [draftRenamed_length hd]
  have hcd := (view_eq_ok_iff _ _ _).mp hv
  cases c
  case PathPush | Radical | Pair =>
    cases d <;> simp only [CellDraft] at hcd
    cases d' <;> simp [DraftRenamed] at hd
  all_goals rw [← cellParts_view hv]; rfl

/-- A draft renamed from the view of a cell of a small heap is small: its lists, tables, texts,
dimensions and arguments are as long as those of the cell. -/
theorem draftSmall_renamed {id : Nat} {c : eval.heap.Cell} {d d' : eval.heap.Draft}
    (hs : CellsSmall heap) (hc : heap.cells.val[id]? = some c)
    (hv : eval.heap.view heap c = ok d) (hd : DraftRenamed nodes heap fk d d') :
    DraftSmall heap.cells.val.length d' := by
  have hsc := hs c (List.mem_of_getElem? hc)
  have hcd := (view_eq_ok_iff _ _ _).mp hv
  cases c <;> cases d <;> simp only [CellDraft] at hcd <;> cases d' <;>
    simp only [DraftRenamed, DraftSmall, reduceCtorEq] at hd ⊢
  all_goals simp only [CellSmall] at hsc
  case Amount.Amount.Amount m _ md _ md' =>
    simp only [eval.heap.Draft.Amount.injEq] at hd
    rw [hd.2]
    obtain ⟨-, hm⟩ := hcd
    cases m <;> cases md <;> simp only [MeasDraftOf] at hm
    case Ratio.Ratio => trivial
    case Dimension.Dimension s dd =>
      show dd.val.length ≤ nameLimit
      rw [hm.2, spanOf_length hm.1]
      exact hsc
  case Text.Text.Text =>
    simp only [eval.heap.Draft.Text.injEq] at hd
    subst hd
    rw [hcd.2, spanOf_length hcd.1]
    exact hsc
  case List.List.List =>
    have e := hd.length_eq
    simp only [List.length_map] at e
    rw [← e, hcd.2, spanOf_length hcd.1]
    exact hsc
  case Keyed.Keyed.Keyed =>
    have e := hd.1.length_eq
    have e' := hd.2.length_eq
    simp only [List.length_map] at e'
    rw [← e, ← e', hcd.2.1, spanOf_length hcd.1, hcd.2.2.2, spanOf_length hcd.2.2.1]
    exact hsc
  case Instance.Instance.Instance =>
    rw [← hd.2.2.length_eq, hcd.2.2.2, spanOf_length hcd.2.2.1]
    exact hsc

/-- `Heap::intern` of a renamed draft that is no table: a cell renamed, in a well formed
extension of the heap with at most one more cell. -/
theorem intern_renamed_spec (hw : WfHeap nodes heap) (hwe : WfExprs nodes) {id : Nat}
    {c : eval.heap.Cell} {d d' : eval.heap.Draft} (hc : heap.cells.val[id]? = some c)
    (hv : eval.heap.view heap c = ok d) (hs : Stands nodes heap id)
    (hd : DraftRenamed nodes heap fk d d') (hk : KeysFit d)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.heap.Heap.intern heap d' ⦃ res => HeapExtends heap res.2 ∧ WfHeap nodes res.2 ∧
      CellRenamed nodes res.2 fk id res.1.val ∧
      res.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
      NewKidsLe heap res.2 (cellKids heap c).length ∧ (CellsSmall heap → CellsSmall res.2) ⦄ := by
  have hval := draftRenamed_valid hd hk ((cellValid_iff_view hv).mp (hw.inv.valid id c hc))
  have hr := draftRenamed_inRange hd ((cellInRange_view hv _).mp (hw.inv.inRange id c hc))
  have hp : ∀ j ∈ draftParts d', j < heap.cells.val.length := fun j hj => by
    obtain ⟨i, hi⟩ := draftRenamed_parts hd j hj
    exact cellRenamed_lt hi
  obtain ⟨x, h', heq, hext, hw', hlen, ⟨c', hc', hv'⟩, -, hcase⟩ :=
    heap_intern_spec heap d' hw (fun _ => hwe) hroom hval hp hr (draftRenamed_keysFit hd hk)
  rw [heq, spec_ok]
  exact ⟨hext, hw', renamed_of_views (hext.cell hc) (view_extend hext hv) hc' hv'
    (draftRenamed_extend hext hd) (stands_extend hext hs), hlen,
    newKidsLe_mono (newKidsLe_intern hc' hv' hcase) (le_of_eq (draftRenamed_kids hv hd)),
    fun hs0 => cellsSmall_intern hs0 (draftSmall_renamed hs0 hc hv hd) ⟨c', hc', hv'⟩ hcase⟩

end Intern

/-! ## `build` -/

theorem forall₂_map_both {α β γ δ : Type} {P : α → β → Prop} {R : γ → δ → Prop} {f : α → γ}
    {g : β → δ} (h : ∀ a b, P a b → R (f a) (g b)) :
    ∀ {l : List α} {m : List β}, List.Forall₂ P l m → List.Forall₂ R (l.map f) (m.map g)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hp hps => .cons (h _ _ hp) (forall₂_map_both h hps)

section Build

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {fk : Key → Key}

/-- A cell that stands for something, no key, whose cells are each renamed to themselves, is
renamed to itself. -/
theorem same_renamed {id : Nat} {c : eval.heap.Cell} {d : eval.heap.Draft}
    (hc : heap.cells.val[id]? = some c) (hv : eval.heap.view heap c = ok d)
    (hs : Stands nodes heap id) (hnp : cellKind c ≠ 0)
    (hall : ∀ j ∈ cellKids heap c, CellRenamed nodes heap fk j j) :
    CellRenamed nodes heap fk id id := by
  have hnp' : ∀ k, ¬ PathRep heap id k := fun k h =>
    kind_ne h.kind ⟨c, hc, rfl⟩ (Ne.symm hnp)
  by_cases hr : ∃ x dim, ValueDraftRep nodes heap d (.radical x dim)
  · obtain ⟨x,dim,h⟩ := hr
    have rep := (valueRep_iff_view hc hv).mpr h
    exact .inr (.inl ⟨_,rep,rep⟩)
  have ok := draftKindOk_of_stands hc hv hs hnp' (fun x dim h => hr ⟨x,dim,h⟩)
  refine renamed_of_views hc hv hc hv (draftRenamed_refl ok ?_) hs
  rw [← cellParts_view hv]
  have eq : cellKids heap c = cellParts heap c := by
    have hcd := (view_eq_ok_iff _ _ _).mp hv
    cases c
    case PathPush => contradiction
    case Radical | Pair => cases d <;> simp [CellDraft, DraftKindOk] at hcd ok
    all_goals rfl
  rwa [← eq]


/-- A cell of a key that stands for something stands for a key. -/
theorem path_of_stands {id : Nat} {c : eval.heap.Cell} (hc : heap.cells.val[id]? = some c)
    (hk : cellKind c = 0) (hs : Stands nodes heap id) : ∃ k, PathRep heap id k := by
  rcases hs with ⟨k, h⟩ | ⟨v, h⟩ | ⟨t, h⟩ | ⟨I, h⟩ | ⟨Φ, h⟩
  · exact ⟨k, h⟩
  all_goals exact (kind_ne h.kind ⟨c, hc, hk⟩ (by decide)).elim

end Build

theorem forall₂_argWith {nodes : List ir.program.Node} {heap : eval.heap.Heap} {fk : Key → Key} :
    ∀ {old : List eval.heap.Arg} {rest : List Usize},
      List.Forall₂ (CellRenamed nodes heap fk) (old.map (·.thunk.val)) (rest.map (·.val)) →
      List.Forall₂ (ArgRenamed nodes heap fk) old (List.zipWith argWith old rest)
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons ⟨h, rfl⟩ (forall₂_argWith hs)

theorem forall₂_rowWith {nodes : List ir.program.Node} {heap : eval.heap.Heap} {fk : Key → Key} :
    ∀ {old : List eval.heap.Row} {ms : List Usize},
      List.Forall₂ (CellRenamed nodes heap fk) (old.map (·.instance.val))
        ((ms.take old.length).map (·.val)) →
      List.Forall₂ (RowRenamed nodes heap fk) old (List.zipWith rowWith old ms)
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, .cons h hs => .cons ⟨h, rfl, rfl⟩ (forall₂_rowWith hs)

/-- The selected operation, before the result is inserted in the memo.
The table case retains the renamed representation on the input heap. -/
inductive BuildOp where
  | keep
  | swap
  | draft (d : eval.heap.Draft)
  | table (rows : Slice eval.heap.Row) (values : Slice Usize)

/-- The selected operation is fixed by the cell and the actual mapping.
In particular, a hit returning the original id cannot stand in for the
unchanged branch when the build loop reported a change. -/
def BuildChoice (h : eval.heap.Heap) (mapped : List Usize) (same : Bool)
    (c : eval.heap.Cell) : BuildOp → Prop
  | .keep => cellKind c ≠ 0 ∧ same = true
  | .swap => cellKind c = 0
  | .draft d => same ≠ true ∧ match c,d with
    | .Range .., .Range a b => mapped = [a,b]
    | .List .., .List v => v.val = mapped
    | .Inst .., .Inst i | .Ready .., .Ready i => mapped = [i]
    | .Pending e _, .Pending f i => e = f ∧ mapped = [i]
    | .FrameRoot _ o, .FrameRoot i u => o = u ∧ mapped = [i]
    | .Frame _ o b _, .Frame i u v j => o = u ∧ v = { b with thunk := v.thunk } ∧
        mapped = [i,v.thunk,j]
    | .Instance d _ a, .Instance e i args => d = e ∧ (∃ rest, mapped = i :: rest) ∧
        args.val = List.zipWith argWith (spanOf h.args.val a) (mapped.drop 1)
    | _,_ => False
  | .table rows values => same ≠ true ∧ match c with
    | .Keyed rr _ => rows.val = List.zipWith rowWith (spanOf h.rows.val rr) mapped ∧
        values.val = mapped.drop (spanOf h.rows.val rr).length
    | _ => False

def SelectedBuild (r : eval.query.canon.Renamer) (h : eval.heap.Heap) (s : eval.query.canon.Swap)
    (id : Usize) (c : eval.heap.Cell) (op : BuildOp) : Prop :=
  ∃ ks mapped same, eval.query.canon.kids h id = ok ks ∧
    eval.query.canon.Renamer.build_loop0 r s ks (alloc.vec.Vec.new _) true 0#usize = ok (mapped,same) ∧
    BuildChoice h mapped.val same c op

def BuildRun (nodes : List ir.program.Node) (h : eval.heap.Heap) (s : eval.query.canon.Swap)
    (id x : Usize) (hv : eval.heap.Heap) : BuildOp → Prop
  | .keep => x = id ∧ hv = h
  | .swap => eval.query.canon.swap_path h s id = ok (x,hv)
  | .draft d => h.intern d = ok (x,hv) ∧ (∀ i t, d ≠ .Source i (.Shape t))
  | .table rows values => eval.keyed.intern_table h rows values = ok (x,hv) ∧
      (CellsSmall h → DraftSmall h.cells.val.length (.Keyed rows values)) ∧
      ∃ rl, RowsRep nodes h (values.val.map (·.val)) rows.val rl ∧ ∀ r ∈ rl, KeyRangeLast r.2

/-- THE SPEC of `Renamer::build`: for a cell that stands for something and every cell of which
the memo has, the cell renamed by the swap of the roots `Ra` and `Rb`, in a well formed extension
of the heap; the memo is unchanged. It adds at most `Kp + max |Ra| |Rb| + 1` cells, for `Kp` a bound
on the key of the cell, if it is one. -/
theorem build_kp_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) {r : eval.query.canon.Renamer}
    (hr : RenamerRep nodes heap r) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (id : Usize)
    {c : eval.heap.Cell} (hc : heap.cells.val[id.val]? = some c) (hs : Stands nodes heap id.val)
    (hkids : ∀ j ∈ cellKids heap c, ∃ x, memoGet r s j = some x)
    (hroomk : (cellKids heap c).length + 2 ≤ Usize.max) {Kp : Nat}
    (hKp : ∀ k, PathRep heap id.val k → k.length ≤ Kp)
    (hroom : heap.cells.val.length + Kp + max Ra.length Rb.length + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.build r heap s id ⦃ res => res.2.1 = r ∧ HeapExtends heap res.2.2 ∧
      WfHeap nodes res.2.2 ∧ CellRenamed nodes res.2.2 (swapK Ra Rb) id.val res.1.val ∧
      res.2.2.cells.val.length ≤ heap.cells.val.length + Kp + max Ra.length Rb.length + 1 ∧
      NewKidsLe heap res.2.2 (cellKids heap c).length ∧ (CellsSmall heap → CellsSmall res.2.2) ∧
        ∃ op, SelectedBuild r heap s id c op ∧ BuildRun nodes heap s id res.1 res.2.2 op ⦄ := by
  unfold eval.query.canon.Renamer.build
  rw [vec_index_ok hc, bind_ok]
  obtain ⟨hko, hkst⟩ := stands_kids hw hs hc
  refine spec_bind (QueryWorld.with_call (kids_spec heap id hc hko (by omega))) ?_
  rintro ks ⟨read,hks⟩
  have hall : ∀ j ∈ ks.val, ∃ x, memoGet r s j.val = some x := fun j hj =>
    hkids j.val (by rw [← hks]; exact List.mem_map_of_mem hj)
  refine spec_bind (QueryWorld.with_call (build_loop0_spec hr.1 s ks hall)) ?_
  rintro ⟨mapped, same⟩ ⟨loopCall,hmap,hsame⟩
  simp only at hmap hsame
  simp only [uncurry_apply_pair]
  have hCR : List.Forall₂ (CellRenamed nodes heap (swapK Ra Rb)) (cellKids heap c)
      (mapped.val.map (·.val)) := by
    rw [← hks]
    exact forall₂_map_both (fun j x h => memoGet_renamed hr ha hb h) hmap
  obtain ⟨d, hv⟩ := hw.inv.index.view hc
  have hcd := (view_eq_ok_iff _ _ _).mp hv
  have hsameR : same = true → ∀ j ∈ cellKids heap c,
      CellRenamed nodes heap (swapK Ra Rb) j j := by
    intro h
    rw [h] at hsame
    have e : mapped.val = ks.val := of_decide_eq_true hsame.symm
    rw [e, hks] at hCR
    exact List.forall₂_same.mp hCR
  have hcl : heap.cells.val.length + 2 ≤ Usize.max := by omega
  have hidl : id.val < heap.cells.val.length := lt_of_cell hc
  -- the cell itself, when the memo renames every cell it holds to itself
  have hself : same = true → cellKind c ≠ 0 →
      CellRenamed nodes heap (swapK Ra Rb) id.val id.val := fun h hk =>
    same_renamed hc hv hs hk (hsameR h)
  have fin : ∀ (m : Result (Usize × eval.heap.Heap)), m ⦃ res => HeapExtends heap res.2 ∧
      WfHeap nodes res.2 ∧ CellRenamed nodes res.2 (swapK Ra Rb) id.val res.1.val ∧
      res.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
      NewKidsLe heap res.2 (cellKids heap c).length ∧ (CellsSmall heap → CellsSmall res.2) ⦄ →
      (∀ x hv, m = ok (x,hv) → ∃ op, BuildChoice heap mapped.val same c op ∧ BuildRun nodes heap s id x hv op) →
      (do let (id1, heap1) ← m; ok (id1, r, heap1)) ⦃ res => res.2.1 = r ∧
        HeapExtends heap res.2.2 ∧ WfHeap nodes res.2.2 ∧
        CellRenamed nodes res.2.2 (swapK Ra Rb) id.val res.1.val ∧
        res.2.2.cells.val.length ≤ heap.cells.val.length + Kp + max Ra.length Rb.length + 1 ∧
        NewKidsLe heap res.2.2 (cellKids heap c).length ∧ (CellsSmall heap → CellsSmall res.2.2) ∧
        ∃ op, SelectedBuild r heap s id c op ∧ BuildRun nodes heap s id res.1 res.2.2 op ⦄ := by
    intro m hm run
    refine spec_bind (QueryWorld.with_call hm) ?_
    rintro ⟨x, h'⟩ ⟨call, hext, hw', hcr, hlen, hnk, hcs⟩
    obtain ⟨op,choice,action⟩ := run x h' call
    exact (spec_ok (x, r, h')).mpr ⟨rfl, hext, hw', hcr, hlen.trans (by omega), hnk, hcs,
      op,⟨ks,mapped,same,read,loopCall,choice⟩,action⟩
  have same_ok : ∀ hk : cellKind c ≠ 0, same = true →
      (ok (id, r, heap) : Result (Usize × eval.query.canon.Renamer × eval.heap.Heap)) ⦃ res =>
        res.2.1 = r ∧ HeapExtends heap res.2.2 ∧ WfHeap nodes res.2.2 ∧
        CellRenamed nodes res.2.2 (swapK Ra Rb) id.val res.1.val ∧
        res.2.2.cells.val.length ≤ heap.cells.val.length + Kp + max Ra.length Rb.length + 1 ∧
        NewKidsLe heap res.2.2 (cellKids heap c).length ∧ (CellsSmall heap → CellsSmall res.2.2) ∧
        ∃ op, SelectedBuild r heap s id c op ∧ BuildRun nodes heap s id res.1 res.2.2 op ⦄ :=
    fun hk h => (spec_ok _).mpr ⟨rfl, heapExtends_refl _, hw, hself h hk,
      show heap.cells.val.length ≤ _ by omega, newKidsLe_refl _ _, (fun h => h), .keep,
      ⟨ks,mapped,same,read,loopCall,hk,h⟩,rfl,rfl⟩
  cases c
  case Bool | Num | Amount | Radical | Pair | Text =>
    have hk0 : ks.val = [] := by simpa [cellKids, cellParts] using hks
    have hm0 : mapped.val = [] := by
      have := hCR.length_eq
      simpa [cellKids, cellParts] using this.symm
    have hst : same = true := by rw [hsame, hk0, hm0]; rfl
    subst hst
    simp only [massert, ↓reduceIte, bind_ok]
    exact same_ok (by simp [cellKind]) rfl
  case Range a b =>
    simp only
    split
    · rename_i h
      exact same_ok (by simp [cellKind]) h
    · rename_i changed
      cases d <;> simp only [CellDraft] at hcd
      obtain ⟨rfl, rfl⟩ := hcd
      simp only [cellKids, cellParts] at hCR
      rcases hmv : mapped.val with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, rest⟩⟩⟩ <;> rw [hmv] at hCR <;>
        simp at hCR
      rw [vec_index_ok (x := m0) (by simp [hmv]), bind_ok,
        vec_index_ok (x := m1) (by simp [hmv]), bind_ok]
      exact fin _ (intern_renamed_spec hw hwe hc hv hs (d' := .Range m0 m1) ⟨hCR.1, hCR.2⟩
        trivial hcl)
        (fun _ _ call => ⟨.draft (.Range m0 m1),⟨changed,hmv⟩,call,by intros i t eq; cases eq⟩)
  case PathEnd | PathPush =>
    obtain ⟨k, hk⟩ := path_of_stands hc rfl hs
    have hkl := hKp k hk
    refine spec_bind (QueryWorld.with_call (swap_path_spec heap hw s id ha hb hk (by omega))) ?_
    rintro ⟨x, h'⟩ ⟨call, hext, hw', hp', hlen, hnp⟩
    refine (spec_ok (x, r, h')).mpr ?_
    exact ⟨rfl, hext, hw', Or.inl ⟨k, heapExtends_path hext hk, hp'⟩, hlen.trans (by omega),
      newKidsLe_of_paths hnp _, cellsSmall_of_paths hext hnp, .swap,
      ⟨ks,mapped,same,read,loopCall,rfl⟩,call⟩
  case List sp =>
    simp only
    split
    · rename_i h
      exact same_ok (by simp [cellKind]) h
    · rename_i changed
      cases d <;> simp only [CellDraft] at hcd
      rename_i l
      simp only [cellKids, cellParts, spanIds] at hCR
      rw [← hcd.2] at hCR
      exact fin _ (intern_renamed_spec hw hwe hc hv hs (d' := .List (alloc.vec.Vec.deref mapped))
        (by simpa [DraftRenamed, deref_val] using hCR) trivial hcl)
        (fun _ _ call => ⟨.draft (.List mapped.deref),⟨changed,deref_val _⟩,call,by intros i t eq; cases eq⟩)
  case Inst j =>
    simp only
    split
    · rename_i h
      exact same_ok (by simp [cellKind]) h
    · rename_i changed
      cases d <;> simp only [CellDraft] at hcd
      simp only [cellKids, cellParts] at hCR
      rcases hmv : mapped.val with _ | ⟨m0, _ | ⟨m1, rest⟩⟩ <;> rw [hmv] at hCR <;> simp at hCR
      rw [vec_index_ok (x := m0) (by simp [hmv]), bind_ok]
      subst hcd
      exact fin _ (intern_renamed_spec hw hwe hc hv hs (d' := .Inst m0) hCR trivial hcl)
        (fun _ _ call => ⟨.draft (.Inst m0),⟨changed,hmv⟩,call,by intros i t eq; cases eq⟩)
  case Ready j =>
    simp only
    split
    · rename_i h
      exact same_ok (by simp [cellKind]) h
    · rename_i changed
      cases d <;> simp only [CellDraft] at hcd
      simp only [cellKids, cellParts] at hCR
      rcases hmv : mapped.val with _ | ⟨m0, _ | ⟨m1, rest⟩⟩ <;> rw [hmv] at hCR <;> simp at hCR
      rw [vec_index_ok (x := m0) (by simp [hmv]), bind_ok]
      subst hcd
      exact fin _ (intern_renamed_spec hw hwe hc hv hs (d' := .Ready m0) hCR trivial hcl)
        (fun _ _ call => ⟨.draft (.Ready m0),⟨changed,hmv⟩,call,by intros i t eq; cases eq⟩)
  case Pending e f =>
    simp only
    split
    · rename_i h
      exact same_ok (by simp [cellKind]) h
    · rename_i changed
      cases d <;> simp only [CellDraft] at hcd
      simp only [cellKids, cellParts] at hCR
      rcases hmv : mapped.val with _ | ⟨m0, _ | ⟨m1, rest⟩⟩ <;> rw [hmv] at hCR <;> simp at hCR
      rw [vec_index_ok (x := m0) (by simp [hmv]), bind_ok]
      obtain ⟨rfl, rfl⟩ := hcd
      exact fin _ (intern_renamed_spec hw hwe hc hv hs (d' := .Pending e m0) ⟨rfl, hCR⟩ trivial
        hcl)
        (fun _ _ call => ⟨.draft (.Pending e m0),⟨changed,⟨rfl,hmv⟩⟩,call,by intros i t eq; cases eq⟩)
  case FrameRoot j o =>
    simp only
    split
    · rename_i h
      exact same_ok (by simp [cellKind]) h
    · rename_i changed
      cases d <;> simp only [CellDraft] at hcd
      simp only [cellKids, cellParts] at hCR
      rcases hmv : mapped.val with _ | ⟨m0, _ | ⟨m1, rest⟩⟩ <;> rw [hmv] at hCR <;> simp at hCR
      rw [vec_index_ok (x := m0) (by simp [hmv]), bind_ok]
      obtain ⟨rfl, rfl⟩ := hcd
      exact fin _ (intern_renamed_spec hw hwe hc hv hs (d' := .FrameRoot m0 o) ⟨hCR, rfl⟩ trivial
        hcl)
        (fun _ _ call => ⟨.draft (.FrameRoot m0 o),⟨changed,⟨rfl,hmv⟩⟩,call,by intros i t eq; cases eq⟩)
  case Frame j o b p =>
    simp only
    split
    · rename_i h
      exact same_ok (by simp [cellKind]) h
    · rename_i changed
      cases d <;> simp only [CellDraft] at hcd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hcd
      simp only [cellKids, cellParts] at hCR
      rcases hmv : mapped.val with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, rest⟩⟩⟩⟩ <;>
        rw [hmv] at hCR <;> simp at hCR
      rw [vec_index_ok (x := m0) (by simp [hmv]), bind_ok, vec_index_ok (x := m1) (by simp [hmv]),
        bind_ok, vec_index_ok (x := m2) (by simp [hmv]), bind_ok]
      exact fin _ (intern_renamed_spec hw hwe hc hv hs (d' := .Frame m0 o { b with thunk := m1 } m2)
        ⟨hCR.1, rfl, hCR.2.1, rfl, rfl, hCR.2.2⟩ trivial hcl)
        (fun _ _ call => ⟨.draft (.Frame m0 o { b with thunk := m1 } m2),
          ⟨changed,⟨rfl,rfl,hmv⟩⟩,call,by intros i t eq; cases eq⟩)
  case Subject | Source | Violation => simp [KidsOk] at hko
  case Instance dd p a =>
    simp only
    split
    · rename_i h
      exact same_ok (by simp [cellKind]) h
    · rename_i changed
      cases d <;> simp only [CellDraft] at hcd
      obtain ⟨rfl, rfl, -, ha'⟩ := hcd
      simp only [cellKids, cellParts] at hCR
      simp only [KidsOk] at hko
      rcases hmv : mapped.val with _ | ⟨m0, rest⟩ <;> rw [hmv] at hCR <;> simp only [List.map_nil,
        List.map_cons, List.forall₂_cons] at hCR
      · cases hCR
      refine spec_bind (args_of_spec heap a hko) ?_
      intro s1 hs1
      refine spec_bind (alloc.slice.Slice.to_vec_spec _ s1 (fun x _ => rfl)) ?_
      intro old hold
      have hold' : old.val = spanOf heap.args.val a := by rw [← hs1, hold]; rfl
      have hl2 : old.val.length + 1 ≤ mapped.val.length := by
        have := hCR.2.length_eq
        rw [hmv, hold']
        simp at this ⊢
        omega
      refine spec_bind (build_loop2_spec mapped old hl2) ?_
      intro args hargs
      rw [vec_index_ok (x := m0) (by simp [hmv]), bind_ok]
      refine fin _ (intern_renamed_spec hw hwe hc hv hs
        (d' := .Instance dd m0 (alloc.vec.Vec.deref args)) ⟨rfl, hCR.1, ?_⟩ trivial hcl)
        (fun _ _ call => ⟨.draft (.Instance dd m0 args.deref),⟨changed,⟨rfl,⟨rest,hmv⟩,by
          rw [deref_val,hargs,hold']⟩⟩,call,by intros i t eq; cases eq⟩)
      rw [deref_val, hargs, ha', hmv, ← hold']
      simp only [List.drop_succ_cons, List.drop_zero]
      rw [← hold'] at hCR
      exact forall₂_argWith hCR.2
  case Keyed rr vv =>
    simp only
    split
    · rename_i h
      exact same_ok (by simp [cellKind]) h
    · rename_i changed
      cases d <;> simp only [CellDraft] at hcd
      rename_i rsd vsd
      obtain ⟨-, hrsd, -, hvsd⟩ := hcd
      simp only [KidsOk] at hko
      -- the table that the cell stands for
      obtain ⟨rl, hvrep⟩ : ∃ rl, ValueRep nodes heap id.val (.keyed rl) := by
        rcases hs with ⟨k, h⟩ | ⟨v, h⟩ | ⟨t, h⟩ | ⟨I, h⟩ | ⟨Φ, h⟩
        · exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim
        · have h' := (valueRep_iff_view hc hv).mp h
          cases v <;> simp only [ValueDraftRep] at h'
          exact ⟨_, h⟩
        all_goals exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim
      have hdrep := (valueRep_iff_view hc hv).mp hvrep
      simp only [ValueDraftRep] at hdrep
      refine spec_bind (rows_of_spec heap rr hko.1) ?_
      intro s1 hs1
      refine spec_bind (alloc.slice.Slice.to_vec_spec _ s1 (fun x _ => rfl)) ?_
      intro old hold
      have hold' : old.val = rsd.val := by rw [hrsd, ← hs1, hold]; rfl
      simp only [cellKids, cellParts, spanIds] at hCR
      rw [← hrsd, ← hvsd, ← hold'] at hCR
      have hlen := hCR.length_eq
      simp only [List.length_append, List.length_map] at hlen
      refine spec_bind (build_loop1_spec mapped old (by omega)) ?_
      intro rows hrows
      have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Usize) mapped
          { start := alloc.vec.Vec.len old } = ok (Slice.drop mapped.slice old.len) := by
        simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
        split
        · rfl
        · rename_i hb
          exfalso
          apply hb
          have e : (alloc.vec.Vec.len old).val = old.val.length := alloc.vec.Vec.len_val old
          show (alloc.vec.Vec.len old).val ≤ mapped.val.length
          omega
      rw [hix, bind_ok]
      refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ (fun x _ => rfl)) ?_
      intro values hvalues
      have hvals : values.val = mapped.val.drop old.val.length := by
        have := congrArg Slice.val hvalues
        show values.slice.val = _
        rw [← this]
        simp
        rfl
      -- the renamed draft
      have hCR1 := List.forall₂_take old.val.length hCR
      have hCR2 := List.forall₂_drop old.val.length hCR
      rw [List.take_left' (by simp), ← List.map_take] at hCR1
      rw [List.drop_left' (by simp), ← List.map_drop] at hCR2
      have hdr : DraftRenamed nodes heap (swapK Ra Rb) (.Keyed rsd vsd)
          (.Keyed (alloc.vec.Vec.deref rows) (alloc.vec.Vec.deref values)) := by
        refine ⟨?_, ?_⟩
        · rw [deref_val, hrows, ← hold']
          exact forall₂_rowWith hCR1
        · rw [deref_val, hvals]
          exact hCR2
      have hrows' : RowsRep nodes heap ((alloc.vec.Vec.deref values).val.map (·.val))
          (alloc.vec.Vec.deref rows).val (rRows (swapK Ra Rb) rl) := by
        have := valueDraftRep_renamed hdr (v := .keyed rl) (by simpa only [ValueDraftRep] using hdrep)
        simpa only [ValueDraftRep, rV] using this
      have hlast : ∀ x ∈ rRows (swapK Ra Rb) rl, KeyRangeLast x.2 := by
        intro x hx
        rw [rRows_eq] at hx
        obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
        exact keyRangeLast_rV _ (wfHeap_keyRangeLast hw hvrep x0 hx0)
      have hkl : (cellKids heap (.Keyed rr vv)).length = old.val.length + vsd.val.length := by
        simp [cellKids, cellParts, spanIds, hold', hrsd, hvsd]
      have hrl : (alloc.vec.Vec.deref rows).val.length + 2 ≤ Usize.max := by
        rw [deref_val, hrows]
        simp only [List.length_zipWith]
        omega
      obtain ⟨L, hL, hidx⟩ := spec_imp_exists (kd_keyed_index_spec heap (alloc.vec.Vec.deref rows)
        (alloc.vec.Vec.deref values) _ hrows' hlast hrl)
      have hlay : DraftValid heap (.Keyed (alloc.vec.Vec.deref rows) (alloc.vec.Vec.deref values)) :=
        layout_renamed hw (rows_stand _ _ hdrep) hdr.1 hdr.2
          ((cellValid_iff_view hv).mp (hw.inv.valid _ _ hc))
      have hp : ∀ j ∈ draftParts (.Keyed (alloc.vec.Vec.deref rows) (alloc.vec.Vec.deref values)),
          j < heap.cells.val.length := fun j hj => by
        obtain ⟨i, hi⟩ := draftRenamed_parts hdr j hj
        exact cellRenamed_lt hi
      refine fin _ (spec_mono (intern_keyed_spec heap _ _ hw hcl hlay hp ⟨L, hL, Lemma.Proofs.KdIdx.sized hidx⟩) ?_)
        (fun _ _ call => ⟨.table _ _,⟨changed,⟨by rw [deref_val,hrows,hold',hrsd],
          by rw [deref_val,hvals,hold',hrsd]⟩⟩,call,fun small => draftSmall_renamed small hc hv hdr,
          _,hrows',hlast⟩)
      rintro ⟨x, h'⟩ ⟨table, e, hext, hw', hlen', ⟨c', hc', hv'⟩, -, hcase⟩
      simp only at e hc' hv' hext hw' hlen' hcase ⊢
      subst e
      exact ⟨hext, hw', renamed_of_views (hext.cell hc) (view_extend hext hv) hc' hv'
        (draftRenamed_extend hext hdr) (stands_extend hext hs), hlen',
        newKidsLe_mono (newKidsLe_intern hc' hv' hcase) (le_of_eq (draftRenamed_kids hv hdr)),
        fun hs0 => cellsSmall_intern hs0 (draftSmall_renamed hs0 hc hv hdr) ⟨c', hc', hv'⟩ hcase⟩


/-- THE SPEC of `Renamer::build` with the key of the cell bounded by its id
(`pathRep_length_le`). -/
theorem build_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) {r : eval.query.canon.Renamer}
    (hr : RenamerRep nodes heap r) {s : eval.query.canon.Swap} {Ra Rb : Key}
    (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb) (id : Usize)
    {c : eval.heap.Cell} (hc : heap.cells.val[id.val]? = some c) (hs : Stands nodes heap id.val)
    (hkids : ∀ j ∈ cellKids heap c, ∃ x, memoGet r s j = some x)
    (hroomk : (cellKids heap c).length + 2 ≤ Usize.max)
    (hroom : heap.cells.val.length + id.val + Ra.length + Rb.length + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.build r heap s id ⦃ res => res.2.1 = r ∧ HeapExtends heap res.2.2 ∧
      WfHeap nodes res.2.2 ∧ CellRenamed nodes res.2.2 (swapK Ra Rb) id.val res.1.val ∧
      res.2.2.cells.val.length ≤ heap.cells.val.length + id.val + Ra.length + Rb.length + 1 ∧
      NewKidsLe heap res.2.2 (cellKids heap c).length ∧ (CellsSmall heap → CellsSmall res.2.2) ⦄ :=
  spec_mono (build_kp_spec hw hwe hr ha hb id hc hs hkids hroomk
    (fun _ hk => pathRep_length_le hw hk) (by omega)) fun _ ⟨eq, he, wf, ren, hc', hn, hcs, _⟩ =>
      ⟨eq, he, wf, ren, by omega, hn, hcs⟩

end Lemma.Link.QueryCanon
