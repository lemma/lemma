module
public import Proofs.Machine.BytesWorld
public import Proofs.Query.RustMustEntry

/-! Storage of the accepting machine. The waiting vector is indexed by place id.
The potential bounds both growing vectors even when a pop retains the stack allocation. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand
open Lemma.Link.QueryMust Lemma.Link.QueryWorld Lemma.Link.RoomLedger

namespace Lemma.Machine

def KeySetRoom : eval.query.machine.KeySet → Prop
  | .All => True
  | .Keys s => SetRoom s

theorem keySetRoom {heap : eval.heap.Heap} {ks : eval.query.machine.KeySet} {S : Set Key}
    (h : KSet heap ks S) (bytes : HeapBytes heap) : KeySetRoom ks := by
  cases ks with
  | All => trivial
  | Keys s =>
    obtain ⟨xs,rep,paths,-⟩ := h
    exact setRoom_of_count rep ((ids_length_le rep.2.1 paths).trans (cells_le_of_bytes bytes))

/-- The id vector returned by the machine is the item buffer of the last set. -/
def MustBuffers (ctx : eval.context.Ctx) (base : eval.heap.Heap) (place : eval.outcome.Place)
    (rows : Usize) (out : eval.query.machine.MustKeys) (last : eval.heap.Heap) : Prop :=
  ∃ depth W0 W ks,
    eval.query.world.World.new ctx .Accepting rows depth = .ok W0 ∧
    eval.query.machine.must W0 base place = .ok (out,W,last) ∧
    WorldBytes W last ∧ out = mkOf ks ∧ KeySetRoom ks

structure MustLoopBytes (W : eval.query.world.World) (heap : eval.heap.Heap)
    (kt : eval.table.KeyTable) (sets : alloc.vec.Vec eval.query.machine.KeySet)
    (wt : alloc.vec.Vec Bool) (st : alloc.vec.Vec Usize) : Prop where
  world : WorldBytes W heap
  index : IndexRoom kt
  values : VecFits sets.val.length bKeySet
  waiting : VecFits wt.val.length 1
  stack : VecFits st.val.length idBytes
  keys : ∀ a i s, keyGet kt a 0 0 = some i → sets.val[i]? = some s → KeySetRoom s

/-- Count computed and waiting places against the physical vector, including
the slots retained from earlier tables. -/
theorem pot_places (D : Finset Place) (ps : List Place) (kt : eval.table.KeyTable)
    (wt : List Bool) (st : List Usize) : pot D ps kt wt st ≤ 6 * ps.length + 1 := by
  have cp : D.filter (CP ps kt) ⊆ ps.toFinset := by
    intro π h
    obtain ⟨c,hc,-⟩ := (Finset.mem_filter.mp h).2
    exact List.mem_toFinset.mpr (List.mem_of_getElem? hc)
  have wp : D.filter (WtP ps wt) ⊆ ps.toFinset := by
    intro π h
    obtain ⟨c,hc,-⟩ := (Finset.mem_filter.mp h).2
    exact List.mem_toFinset.mpr (List.mem_of_getElem? hc)
  have := (Finset.card_le_card cp).trans ps.toFinset_card_le
  have := (Finset.card_le_card wp).trans ps.toFinset_card_le
  have := topNew_le kt wt st
  unfold pot
  omega

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- Every state of the must loop, at its own table. The stack bound includes
all the additional projection operands which a turn may push. -/
theorem mustLoopBytes (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (count : ∀ T, MRun c A L e T → ∑ π ∈ MDcR hs ht he T, (1 + nd (c.accepting A L) π) ≤
      Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows)
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {β : Type} [Preorder β]
    {m : Place → β} {D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T}
    (hn : WfExprs nodes) (repr : (c.accepting A L).ctx.Representable)
    (inv : LIL nodes Λ ctx (c.accepting A L) A (MRun c A L e)
      (fun t => AskedMust (c.accepting A L) t e.place) m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T)
    (plan : Λ.P.queryRoom Λ.A Λ.N ≤ roomCap) :
    MustLoopBytes W heap kt sets wt st ∧
    VecFits (Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows) idBytes := by
  have world := worldBytes inv.step.stateL hn repr plan
  have nr := (world_counts inv.step.stateL).2.1
  have cap := (RoomCount.queryRoom_terms Λ.P Λ.A Λ.N).2.2.1.trans plan
  unfold bRecord roomCap at cap
  have run := inv.step.state.run
  have paid := count T run
  have limit := (RoomCount.close_terms_lt hs.planned.hroom).2.2.2.1
  have stack : st.val.length ≤ Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows := by
    rcases List.eq_nil_or_concat st.val with empty | ⟨xs,t,last⟩
    · simp [empty]
    rw [List.concat_eq_append] at last
    obtain ⟨σ,π,hπ,-⟩ := inv.stk t (by rw [last]; simp)
    have top := inv.top_len (D' := MDcR hs ht he T) (fun σ π ask done =>
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        ⟨T,run,Or.inr ⟨σ,mustM_stack ask,done⟩⟩,T,σ,run,List.prefix_refl T,ask,done⟩) last hπ
    rw [last,List.length_append,List.length_singleton]
    omega
  have budget : VecFits (Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows) idBytes := by
    unfold VecFits idBytes isizeMax
    omega
  have potBound := pot_places D ps kt wt.val st.val
  have values := inv.setsl.trans potBound
  have entries := inv.entl.trans potBound
  have waiting := inv.wtl
  refine ⟨⟨world,indexRoom_of_count (by omega),?_,?_,VecFits.mono budget stack le_rfl,?_⟩,budget⟩
  · unfold VecFits isizeMax bKeySet
    omega
  · unfold VecFits isizeMax
    omega
  · intro a i s get atIndex
    obtain ⟨-,-,π,s',-,found,keys⟩ := inv.rep.2 a 0 0 i get
    have eq := Option.some.inj (found.symm.trans atIndex)
    subst s'
    exact keySetRoom keys world.buffers.heap

end Lemma.Machine
