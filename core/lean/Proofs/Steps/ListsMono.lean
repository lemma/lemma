module
public import Proofs.Steps.ListsSrcFun

/-! Package S3: the representations of the heap do not change when cells are added. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem getElem?_ext {cs cs' : List eval.heap.Cell} (hp : cs <+: cs') {i : Nat}
    {c : eval.heap.Cell} (h : cs[i]? = some c) : cs'[i]? = some c := by
  obtain ⟨t, rfl⟩ := hp
  have := (List.getElem?_eq_some_iff.mp h)
  rw [List.getElem?_append_left this.1]; exact h

theorem pathMono {cs cs' : List eval.heap.Cell} (hp : cs <+: cs') {i : Nat} {k : Key}
    (h : PathRep cs i k) : PathRep cs' i k := by
  induction h with
  | nil h => exact .nil (getElem?_ext hp h)
  | push h hp' hs ih => exact .push (getElem?_ext hp h) ih hs

/-- Representations are kept when cells are added. -/
theorem repMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {i : Nat} {v : Value} (h : ValueRep nodes cs i v) :
    ValueRep nodes cs' i v := by
  refine ValueRep.rec (motive_1 := fun i v _ => ValueRep nodes cs' i v)
    (motive_2 := fun i t _ => ThunkRep nodes cs' i t)
    (motive_3 := fun i I _ => InstanceRep nodes cs' i I)
    (motive_4 := fun i Φ _ => FrameRep nodes cs' i Φ)
    (motive_5 := fun a b _ => InstArgsRep nodes cs' a b)
    (motive_6 := fun a b _ => BindsRep nodes cs' a b)
    (motive_7 := fun a b _ => RowsRep nodes cs' a b)
    (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes cs') a b)
    (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes cs') a b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i b h; exact .bool (getElem?_ext hp h)
  · intro i r q h hv hq; exact .num (getElem?_ext hp h) hv hq
  · intro i r m q n h hv hq hm; exact .amt (getElem?_ext hp h) hv hq hm
  · intro i v ps h hp'; exact .text (getElem?_ext hp h) hp'
  · intro i a b x y h hx hy ihx ihy; exact .range (getElem?_ext hp h) ihx ihy
  · intro i v ts h ht ih; exact .list (getElem?_ext hp h) ih
  · intro i j I h hj ih; exact .inst (getElem?_ext hp h) ih
  · intro i rows rl h hr ih; exact .keyed (getElem?_ext hp h) ih
  · intro i v x h hv ih; exact .ready (getElem?_ext hp h) ih
  · intro i e f x Φ h he hf ih; exact .pending (getElem?_ext hp h) he ih
  · intro i d p args dl k al h hd hp' ha ih
    exact .mk (getElem?_ext hp h) hd (pathMono hp hp') ih
  · intro i j bs o I bl ol h hj hb ho ihj ihb; exact .mk (getElem?_ext hp h) ihj ihb ho
  · exact .nil
  · intro a xs l t rest hl ht hr iht ihr; exact .cons hl iht ihr
  · exact .nil
  · intro b xs t j e rest ht hj he hr iht ihr; exact .cons iht hj he ihr
  · exact .nil
  · intro r xs I ks rest hi hk hr ihi ihk ihr; exact .cons ihi ihk ihr
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2


theorem thunkMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {i : Nat} {v : Ir.Thunk} (h : ThunkRep nodes cs i v) :
    ThunkRep nodes cs' i v := by
  refine ThunkRep.rec (motive_1 := fun i v _ => ValueRep nodes cs' i v)
    (motive_2 := fun i t _ => ThunkRep nodes cs' i t)
    (motive_3 := fun i I _ => InstanceRep nodes cs' i I)
    (motive_4 := fun i Φ _ => FrameRep nodes cs' i Φ)
    (motive_5 := fun a b _ => InstArgsRep nodes cs' a b)
    (motive_6 := fun a b _ => BindsRep nodes cs' a b)
    (motive_7 := fun a b _ => RowsRep nodes cs' a b)
    (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes cs') a b)
    (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes cs') a b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i b h; exact .bool (getElem?_ext hp h)
  · intro i r q h hv hq; exact .num (getElem?_ext hp h) hv hq
  · intro i r m q n h hv hq hm; exact .amt (getElem?_ext hp h) hv hq hm
  · intro i v ps h hp'; exact .text (getElem?_ext hp h) hp'
  · intro i a b x y h hx hy ihx ihy; exact .range (getElem?_ext hp h) ihx ihy
  · intro i v ts h ht ih; exact .list (getElem?_ext hp h) ih
  · intro i j I h hj ih; exact .inst (getElem?_ext hp h) ih
  · intro i rows rl h hr ih; exact .keyed (getElem?_ext hp h) ih
  · intro i v x h hv ih; exact .ready (getElem?_ext hp h) ih
  · intro i e f x Φ h he hf ih; exact .pending (getElem?_ext hp h) he ih
  · intro i d p args dl k al h hd hp' ha ih
    exact .mk (getElem?_ext hp h) hd (pathMono hp hp') ih
  · intro i j bs o I bl ol h hj hb ho ihj ihb; exact .mk (getElem?_ext hp h) ihj ihb ho
  · exact .nil
  · intro a xs l t rest hl ht hr iht ihr; exact .cons hl iht ihr
  · exact .nil
  · intro b xs t j e rest ht hj he hr iht ihr; exact .cons iht hj he ihr
  · exact .nil
  · intro r xs I ks rest hi hk hr ihi ihk ihr; exact .cons ihi ihk ihr
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2


theorem instanceMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {i : Nat} {v : Instance} (h : InstanceRep nodes cs i v) :
    InstanceRep nodes cs' i v := by
  refine InstanceRep.rec (motive_1 := fun i v _ => ValueRep nodes cs' i v)
    (motive_2 := fun i t _ => ThunkRep nodes cs' i t)
    (motive_3 := fun i I _ => InstanceRep nodes cs' i I)
    (motive_4 := fun i Φ _ => FrameRep nodes cs' i Φ)
    (motive_5 := fun a b _ => InstArgsRep nodes cs' a b)
    (motive_6 := fun a b _ => BindsRep nodes cs' a b)
    (motive_7 := fun a b _ => RowsRep nodes cs' a b)
    (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes cs') a b)
    (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes cs') a b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i b h; exact .bool (getElem?_ext hp h)
  · intro i r q h hv hq; exact .num (getElem?_ext hp h) hv hq
  · intro i r m q n h hv hq hm; exact .amt (getElem?_ext hp h) hv hq hm
  · intro i v ps h hp'; exact .text (getElem?_ext hp h) hp'
  · intro i a b x y h hx hy ihx ihy; exact .range (getElem?_ext hp h) ihx ihy
  · intro i v ts h ht ih; exact .list (getElem?_ext hp h) ih
  · intro i j I h hj ih; exact .inst (getElem?_ext hp h) ih
  · intro i rows rl h hr ih; exact .keyed (getElem?_ext hp h) ih
  · intro i v x h hv ih; exact .ready (getElem?_ext hp h) ih
  · intro i e f x Φ h he hf ih; exact .pending (getElem?_ext hp h) he ih
  · intro i d p args dl k al h hd hp' ha ih
    exact .mk (getElem?_ext hp h) hd (pathMono hp hp') ih
  · intro i j bs o I bl ol h hj hb ho ihj ihb; exact .mk (getElem?_ext hp h) ihj ihb ho
  · exact .nil
  · intro a xs l t rest hl ht hr iht ihr; exact .cons hl iht ihr
  · exact .nil
  · intro b xs t j e rest ht hj he hr iht ihr; exact .cons iht hj he ihr
  · exact .nil
  · intro r xs I ks rest hi hk hr ihi ihk ihr; exact .cons ihi ihk ihr
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2


theorem frameMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {i : Nat} {v : Frame} (h : FrameRep nodes cs i v) :
    FrameRep nodes cs' i v := by
  refine FrameRep.rec (motive_1 := fun i v _ => ValueRep nodes cs' i v)
    (motive_2 := fun i t _ => ThunkRep nodes cs' i t)
    (motive_3 := fun i I _ => InstanceRep nodes cs' i I)
    (motive_4 := fun i Φ _ => FrameRep nodes cs' i Φ)
    (motive_5 := fun a b _ => InstArgsRep nodes cs' a b)
    (motive_6 := fun a b _ => BindsRep nodes cs' a b)
    (motive_7 := fun a b _ => RowsRep nodes cs' a b)
    (motive_8 := fun a b _ => List.Forall₂ (ThunkRep nodes cs') a b)
    (motive_9 := fun a b _ => List.Forall₂ (ValueRep nodes cs') a b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i b h; exact .bool (getElem?_ext hp h)
  · intro i r q h hv hq; exact .num (getElem?_ext hp h) hv hq
  · intro i r m q n h hv hq hm; exact .amt (getElem?_ext hp h) hv hq hm
  · intro i v ps h hp'; exact .text (getElem?_ext hp h) hp'
  · intro i a b x y h hx hy ihx ihy; exact .range (getElem?_ext hp h) ihx ihy
  · intro i v ts h ht ih; exact .list (getElem?_ext hp h) ih
  · intro i j I h hj ih; exact .inst (getElem?_ext hp h) ih
  · intro i rows rl h hr ih; exact .keyed (getElem?_ext hp h) ih
  · intro i v x h hv ih; exact .ready (getElem?_ext hp h) ih
  · intro i e f x Φ h he hf ih; exact .pending (getElem?_ext hp h) he ih
  · intro i d p args dl k al h hd hp' ha ih
    exact .mk (getElem?_ext hp h) hd (pathMono hp hp') ih
  · intro i j bs o I bl ol h hj hb ho ihj ihb; exact .mk (getElem?_ext hp h) ihj ihb ho
  · exact .nil
  · intro a xs l t rest hl ht hr iht ihr; exact .cons hl iht ihr
  · exact .nil
  · intro b xs t j e rest ht hj he hr iht ihr; exact .cons iht hj he ihr
  · exact .nil
  · intro r xs I ks rest hi hk hr ihi ihk ihr; exact .cons ihi ihk ihr
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2
  · exact .nil
  · intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2

theorem valuesMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {l : List Nat} {a : List Value}
    (h : List.Forall₂ (ValueRep nodes cs) l a) : List.Forall₂ (ValueRep nodes cs') l a :=
  h.imp fun _ _ hx => repMono hp hx

theorem thunksMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {l : List Nat} {a : List Ir.Thunk}
    (h : List.Forall₂ (ThunkRep nodes cs) l a) : List.Forall₂ (ThunkRep nodes cs') l a :=
  h.imp fun _ _ hx => thunkMono hp hx

theorem subjectMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {i : Nat} {s : Subject} (h : SubjectRep nodes cs i s) :
    SubjectRep nodes cs' i s := by
  cases h with
  | mk h hp' hm hb => exact .mk (getElem?_ext hp h) (pathMono hp hp') hm hb

theorem reqMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {r : eval.heap.Req} {q : Requirement} (h : ReqRep nodes cs r q) :
    ReqRep nodes cs' r q := by
  cases r <;> cases q <;> simp only [ReqRep] at h ⊢ <;> first
    | exact h
    | exact repMono hp h
    | exact ⟨h.1, valuesMono hp h.2⟩
    | exact valuesMono hp h
    | exact ⟨valuesMono hp h.1, valuesMono hp h.2⟩

theorem sourceMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {i : Nat} {s : Source} (h : SourceRep nodes cs i s) :
    SourceRep nodes cs' i s := by
  cases h with
  | mk h hs hr => exact .mk (getElem?_ext hp h) (subjectMono hp hs) (reqMono hp hr)

theorem sourcesMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {l : List Nat} {a : List Source}
    (h : List.Forall₂ (SourceRep nodes cs) l a) : List.Forall₂ (SourceRep nodes cs') l a :=
  h.imp fun _ _ hx => sourceMono hp hx

theorem outcomeMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {o : eval.outcome.Outcome} {x : Outcome} (h : OutcomeRep nodes cs o x) :
    OutcomeRep nodes cs' o x := by
  cases h with
  | val hv => exact .val (repMono hp hv)
  | violation hne h => exact .violation hne (sourcesMono hp h)

theorem placeMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {p : eval.outcome.Place} {x : Place} (h : PlaceRep nodes cs p x) :
    PlaceRep nodes cs' p x :=
  ⟨frameMono hp h.1, h.2⟩

theorem placesMono {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell}
    (hp : cs <+: cs') {l : List eval.outcome.Place} {a : List Place}
    (h : List.Forall₂ (PlaceRep nodes cs) l a) : List.Forall₂ (PlaceRep nodes cs') l a :=
  h.imp fun _ _ hx => placeMono hp hx

end Lemma.Link.Lists
