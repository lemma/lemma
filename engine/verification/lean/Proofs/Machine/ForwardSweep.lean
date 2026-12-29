module
public import Proofs.Machine.PlacedSem

@[expose] public section

namespace Lemma.Ir

/-- The queued producer has the same value and a strictly earlier memo entry. -/
def SweepSource (es : List Entry) (p q : Place) : Prop :=
  ∃ i j : Nat, i < j ∧ (es.map Entry.place)[i]? = some q ∧ (es.map Entry.place)[j]? = some p ∧
    ∃ v, Memo.ofEntries es p = some (.val v) ∧ Memo.ofEntries es q = some (.val v)

/-- An edge goes on the queue directly or through an earlier producer of the value. -/
def SweepEdge (c : Ctx) (es : List Entry) (queue : List Place) (p x : Place) : Prop :=
  x ∈ queue ∨ ∃ q ∈ queue, SweepSource es p q ∧
    ∃ v, Memo.ofEntries es p = some (.val v) ∧ (FoundBy c v x ∨ SizedBy c v x)

structure SweepEdges (c : Ctx) (es : List Entry) (queue : List Place) (p : Place) : Prop where
  sound : ∀ x ∈ queue, PlacedStep c es p x
  cover : ∀ x, PlacedStep c es p x → SweepEdge c es queue p x

variable {c : Ctx} {es : List Entry} {qs ys : List Place} {p x : Place}

theorem SweepEdges.direct (all : ∀ x, x ∈ qs ↔ PlacedStep c es p x) : SweepEdges c es qs p :=
  ⟨fun x => (all x).mp, fun x h => .inl ((all x).mpr h)⟩

theorem SweepEdges.forward (reads : ∀ x, x ∈ qs ↔ MayRead c (Memo.ofEntries es) p x)
    (source : ∃ q ∈ qs, SweepSource es p q) : SweepEdges c es qs p := by
  obtain ⟨q,mem,src⟩ := source
  refine ⟨fun x h => .inl ((reads x).mp h),?_⟩
  rintro x (read | value)
  · exact .inl ((reads x).mpr read)
  · exact .inr ⟨q,mem,src,value⟩

theorem SweepEdge.enlarge (h : SweepEdge c es qs p x) (incl : ∀ q ∈ qs, q ∈ ys) :
    SweepEdge c es ys p x := by
  rcases h with mem | ⟨q,mem,src,found⟩
  · exact .inl (incl _ mem)
  · exact .inr ⟨q,incl _ mem,src,found⟩

theorem SweepEdge.append (h : SweepEdge c es qs p x) (new : List Entry) :
    SweepEdge c (es ++ new) qs p x := by
  rcases h with mem | ⟨q,mem,⟨i,j,lt,a,b,v,hp,hq⟩,w,hw,found⟩
  · exact .inl mem
  refine .inr ⟨q,mem,⟨i,j,lt,?_,?_,v,ofEntries_le_append es new _ _ hp,
    ofEntries_le_append es new _ _ hq⟩,w,ofEntries_le_append es new _ _ hw,found⟩
  · rwa [List.map_append,List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1]
  · rwa [List.map_append,List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]

/-- At the end of the queue, following forwarded values ends at a direct sweep. -/
theorem sweep_closed (valid : IsAnswer c es)
    (closed : ∀ p ∈ qs, ∀ x, PlacedStep c es p x → SweepEdge c es qs p x)
    (inQueue : p ∈ qs) (step : PlacedStep c es p x) : x ∈ qs := by
  have earlier : ∀ n : Nat, ∀ y ∈ qs, (es.map Entry.place)[n]? = some y →
      PlacedStep c es y x → x ∈ qs := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y mem entry edge
      rcases closed y mem x edge with hit | ⟨q,hq,⟨i,j,lt,a,b,v,hy,hv⟩,w,hw,found⟩
      · exact hit
      have eq := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp entry).1 valid.1).mp
        (entry.trans b.symm)
      rw [hy] at hw
      cases hw
      exact ih i (by omega) q hq a (.inr ⟨_,hv,found⟩)
  rcases closed p inQueue x step with hit | ⟨q,hq,⟨i,_,_,a,_,v,hp,hv⟩,w,hw,found⟩
  · exact hit
  rw [hp] at hw
  cases hw
  exact earlier i q hq a (.inr ⟨_,hv,found⟩)

end Lemma.Ir
