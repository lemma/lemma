module
public import Proofs.Query.KeyElementWrites
public import Proofs.Query.KeyOutcomeWrites
public import Proofs.Query.KeyTopWrites
public import Proofs.Query.AndOrChecked
public import Proofs.Query.SearchChecked
public import Proofs.Query.RustLists2KeyedSpec

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Merge QueryLists QuerySearch QueryDecide Lemma.eval PlanRoom QueryTable
open Lemma.eval.query.table Lemma.eval.query.astep Lemma.eval.query.astep.lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place stride : Usize} {bound : Nat}
    {w : Late.World} {A : Annotations} {look : Look} {loc : outcome.Place}
    {h : heap.Heap} {gv : List Place} {R : Place → ARec}
    {Φ : Frame} {t : Expr} {ks : List Expr}

open AbsStep QueryDepthW QueryDepthW.Family RecordJoin

open WorldEnsure
variable {more : alloc.vec.Vec outcome.Place} {x : Expr} {cost budget : Nat}

/-- The list and the row allowance are charged independently of the
    representation of the current heap. -/
structure KeyRoom (m : Machine) (place stride dense witness : Usize)
    (w : Late.World) (look : Look) (h : heap.Heap) (gv : List Place) (R : Place → ARec)
    (Φ : Frame) (t : Expr) (cost budget bound : Nat) : Prop where
  fits : ∀ v ts (id : Usize), ⟨Φ,t⟩ ∈ gv → ¬ Late.MayBePresent w ⟨Φ,t⟩ →
      Late.MayOut w ⟨Φ,t⟩ (.val v) →
    ValueRep look.ctx.program.exprs.nodes.val h id.val v → v.asList? = some ts →
    ts.length * cost ≤ budget
  charge : ∀ (u : Thunk), (∀ ρ ∈ u.reads, ρ ∈ gv) →
    2 + (elemVals (repOf R) u).length * w.ctx.prog.maxKey ≤ cost
  two : 2 ≤ cost
  base : h.cells.val.length + 6 * budget + 1 ≤ bound
  count : ∀ ρ ∈ gv, (R ρ).rep.size ≤ bound
  room : bound + 2 ≤ Usize.max
  cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)
  items : 65536 * 16 < 2 ^ (m.bits - 1)
  places : bound * place.val < 2 ^ (m.bits - 1)
  reps : w.ctx.prog.maxKey * stride.val < 2 ^ (m.bits - 1)
  witnesses : ∀ r ∈ look.reps.reps.val, (3 + repLen r) * witness.val < 2 ^ (m.bits - 1)
  entries : budget * dense.val < 2 ^ (m.bits - 1)

set_option maxHeartbeats 800000 in
theorem MergeHost.key_calls {cell item header size dense witness : Usize}
    (b : MergeHost host m live word entry)
    (strict : StrictHost host m live) (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (outcomes : SlotsAt outcome.Outcome host m live witness)
    (entries : SlotsAt outcome.Entry host m live dense)
    (width : m.bits = Usize.numBits) (P : RepsAt w A look h gv R)
    (layout : KeyRoom m place stride dense witness w look h gv R Φ t cost budget bound)
    (pending : more.val.length + budget + 1 ≤ bound)
    (search : ∀ (dst : heap.Heap) (ds : alloc.vec.Vec outcome.Entry) (F : List Entry),
      dst.cells.val.length ≤ h.cells.val.length + 6 * budget → ds.val.length ≤ budget →
      (∀ e ∈ F, e.place ∈ gv) →
      ∀ (q : SearchAt w A look dst gv R loc ⟨Φ,x⟩ .Pass ds.val F) s xs,
      live s xs → Passed m xs →
      try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host) dst look loc .Pass
        (alloc.vec.Vec.deref ds) more s ⦃ MatchedSearch m live xs q.loop look loc more .Pass (alloc.vec.Vec.deref ds) ⦄) :
    KeyCalls (SearchBuffer.Blanket host) (SearchStep.Blanket host)
      (eval.cells.RowBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket query.table.Rep host) (plan.typing.Slot.Blanket outcome.Entry host)
      (ScanActive m live prior) (ScanDenied m prior) w A look h gv R loc Φ x t more cost budget := by
  have room := layout.room
  have base := layout.base
  have start : 16 * 8 < 2 ^ (m.bits - 1) := lt_of_le_of_lt (by decide) layout.items
  have hn := P.env.wf.1.1
  refine ⟨?_,layout.fits,layout.charge,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · intro dst inst count total few
      exact strict.key_fields slots width _ _ (by omega)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.cells)
        (lt_of_le_of_lt (by decide) layout.items)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.places)
    · rintro s dst g p π ⟨xs,ax,active,grants⟩ hw hg hp
      obtain ⟨ys,ay,next,run⟩ := b.gather_read slots width active grants hn hw hg hp
        (by simp; omega) room layout.cells start layout.places
      rcases run with ⟨out,save,ready,paid,read⟩ | ⟨reason,discard,no,stop⟩
      · exact ⟨next,.inl ⟨out,save,ScanActive.extend ax ⟨ys,ay,ready,paid⟩,read⟩⟩
      · exact ⟨next,.inr ⟨reason,discard,no,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩⟩
    · rintro s dst g rs ps πs ⟨xs,ax,active,grants⟩ hw hg hp few _
      obtain ⟨ys,ay,next,run⟩ := b.read_bodies slots width active grants hn hw hp hg
        (by omega) room layout.cells start layout.places
      rcases run with ⟨out,save,ready,paid,read⟩ | ⟨reason,discard,no,stop⟩
      · exact ⟨next,.inl ⟨out,save,ScanActive.extend ax ⟨ys,ay,ready,paid⟩,read⟩⟩
      · exact ⟨next,.inr ⟨reason,discard,no,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩⟩
    · intro s ps active few v p dst len push
      exact slots.append_place width prior (by omega) layout.places s v p dst active (by omega) push
  · intro vI v ts k u dst n mem fixed may hv list get kept added reads
    have lt := List.getElem?_eq_some_iff.mp get
    have next := Nat.mul_le_mul_right cost (Nat.succ_le_of_lt lt.choose)
    rw [Nat.succ_mul] at next
    have fit := next.trans (layout.fits v ts vI mem fixed may hv list)
    exact b.element_calls strict slots reps rows width hn (P.mono kept).env.wf.2.2.1
      (P.mono kept).reps layout.count room layout.cells (lt_of_le_of_lt (by decide) layout.items)
      layout.places layout.reps (valueRep_mono (nodesMono_refl _) kept.1 hv) list get
      layout.two (layout.charge u) (by omega) (by omega)
  · rintro s ⟨xs,ax,here,paid⟩
    obtain ⟨ys,cy,next,⟨g,create,ready,pass,direct⟩ | ⟨reason,no,stop⟩⟩ :=
      b.gather_start width here paid
    all_goals have ay := ax.append (cy.layout (by have := layout.cells; omega) start)
    · exact ⟨next,.inl ⟨g,create,⟨_,ay,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,direct⟩⟩
    · exact ⟨next,.inr ⟨reason,no,_,ay,by rwa [← List.append_assoc]⟩⟩
  · intro s dst p π ps πs active hw hr hp len small
    exact b.key_top slots width active hn hw hr hp (by omega) room layout.cells start layout.places
  · rintro s dst ps πs ⟨xs,ax,here,paid⟩ hw hp len small
    obtain ⟨ys,ay,next,run⟩ := b.distinct_replay slots width here paid hn hw hp (by omega)
      (by have := layout.cells; omega) start
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.places)
    rcases run with ⟨ds,call,valid,pass,ordinary,rep⟩ | ⟨reason,call,stop⟩
    · rw [call,spec_ok]
      exact .inl ⟨ScanActive.extend ax ⟨ys,ay,valid,pass⟩,ds,rfl,ordinary,rep⟩
    · rw [call,spec_ok]
      exact .inr ⟨reason,rfl,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩
  · intro dst n kept added len
    exact strict.first_calls outcomes entries width (P.mono kept) (by omega)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ len) layout.entries)
      (by have := layout.cells; omega) layout.items layout.witnesses
  · rintro s dst ds F ⟨xs,ax,here,paid⟩ added len seen q
    refine spec_mono (search dst ds F added len seen q s _ here paid) ?_
    rintro ⟨r,out,ms,next⟩ ⟨ys,ay,⟨valid,pass,matchCall,_,post⟩ | ⟨reason,no,stop,_⟩⟩
    · refine .inl ⟨ScanActive.extend ax ⟨ys,ay,valid,pass⟩,?_,post⟩
      unfold directSearch
      change try_search _ _ dst look loc .Pass _ more () = _ at matchCall
      rw [matchCall,bind_ok]
      rfl
    · exact .inr ⟨reason,no,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩

end Lemma.Ir.Execution
