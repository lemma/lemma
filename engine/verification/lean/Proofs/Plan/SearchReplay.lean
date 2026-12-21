module
public import Proofs.Plan.SearchVisit

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Encode TableSpec Lemma.Bytes eval.context

/-- Discovery retains the pre-write vectors. A root push and the first visit
of a node are the only places where these buffers can change capacity. -/
inductive SearchTrail where
  | empty
  | root (stack : eval.stacks.IdStack)
  | visit (s : ApplicationSearch) (d : Usize) (node : ir.program.Node)
  | seq (first rest : SearchTrail)

namespace SearchTrail

def events (g : SearchGrowth) (word entry app : Usize) : SearchTrail → List Event
  | .empty => []
  | .root stack => g.pushes word.val stack.items.val.length stack.top.val 1
  | .visit s d node => visitEvents g word entry app s d node
  | .seq first rest => first.events g word entry app ++ rest.events g word entry app

def Observed {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry app : Usize) (g : SearchGrowth) :
    SearchTrail → List Event → Prop
  | .empty, _ => True
  | .root stack, prior => ∀ {state}, live state prior → Passed m prior →
      g.stack.At host m live word state prior stack.items
  | .visit s d node, prior => VisitReady host m live word entry app g prior s d node
  | .seq first rest, prior =>
      first.Observed host m live word entry app g prior ∧
      rest.Observed host m live word entry app g (prior ++ first.events g word entry app)

end SearchTrail

/-- All hosts replay the same requests. The continuation can inspect the
result only after every allocation in this segment has succeeded. -/
def SearchReplay (fits : Prop) (out : ApplicationSearch)
    (call : ∀ {M : Type}, eval.storage.Storage M → M →
      Result (core.result.Result Unit eval.storage.Stop × ApplicationSearch × M)) : Prop :=
  ∀ (g : SearchGrowth) (word entry app : Usize), ∃ trail : SearchTrail,
    let events := trail.events g word entry app
    (fits → word.val ≤ 8 → entry.val ≤ 32 → app.val ≤ 24 → Addressable Usize.numBits events) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
      {state : M} {prior : List Event}, SearchPlatform host m live word →
        trail.Observed host m live word entry app g prior →
        live state prior → Passed m prior → SearchResult m live (prior ++ events) out (call host state)

theorem pushes_layout (g : SearchGrowth) {word high top count : Nat}
    (width : word ≤ 8) (room : top + count ≤ nodeLimit) :
    Addressable Usize.numBits (g.pushes word high top count) := by
  unfold SearchGrowth.pushes
  by_cases spare : top + count ≤ high
  · simp [Nat.sub_eq_zero_of_le spare,Growth.writes,Addressable]
  apply Growth.writes_layout
  have := Nat.mul_le_mul_left (high + (top + count - high)) width
  unfold nodeLimit nameLimit wordLimit at room
  have platform : Usize.numBits = System.Platform.numBits := by simp [Usize.numBits]
  rw [platform]
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] at room ⊢ <;>
    norm_num at room ⊢ <;> omega

theorem visit_layout (g : SearchGrowth) {word entry app : Usize} {s : ApplicationSearch}
    {d : Usize} {node : ir.program.Node}
    (width : word.val ≤ 8) (index : entry.val ≤ 32) (application : app.val ≤ 24)
    (room : s.stack.top.val + (partsOutside node).length ≤ nodeLimit)
    (small : s.table.entries.val.length + 1 < nodeLimit) :
    Addressable Usize.numBits (visitEvents g word entry app s d node) := by
  unfold visitEvents
  refine Addressable.append ?_ (pushes_layout g width room)
  cases appName node with
  | none => simp [Addressable]
  | some label =>
    have n := Nat.mul_le_mul_left (s.table.entries.val.length + 1) index
    have a := Nat.mul_le_mul_left (s.table.entries.val.length + 1) application
    have w := Nat.mul_le_mul_left (grownSlots s.table.slots.val.length) width
    have lim := grownSlots_le s.table.slots.val.length
    have platform : Usize.numBits = System.Platform.numBits := by simp [Usize.numBits]
    have bound : 64 * (s.table.entries.val.length + 1) < 2 ^ Usize.numBits := by
      have count := small.trans_le (Nat.min_le_right nameLimit (wordLimit / 64))
      unfold wordLimit at count
      rw [platform]
      omega
    have half : 2 ^ Usize.numBits = 2 * 2 ^ (Usize.numBits - 1) := by
      rw [platform]
      rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> norm_num
    rw [half] at bound
    unfold SearchGrowth.record indexedEvents
    unfold Growth.push appendEvents freshEvents
    split_ifs <;> simp [Addressable] <;> omega

abbrev SearchCall := ∀ {M : Type}, eval.storage.Storage M → M →
  Result (core.result.Result Unit eval.storage.Stop × ApplicationSearch × M)

theorem SearchReplay.done {fits : Prop} {out : ApplicationSearch} {call : SearchCall}
    (finish : ∀ {M : Type} (host : eval.storage.Storage M) state,
      call host state = ok (.Ok (),out,state)) : SearchReplay fits out call := by
  intro g word entry app
  refine ⟨.empty,by simp [SearchTrail.events,Addressable],?_⟩
  intro M host m live state prior physical obs here passed
  rw [SearchTrail.events,List.append_nil]
  exact ⟨state,.inl ⟨finish host state,here,passed⟩⟩

theorem SearchReplay.prepend {fits : Prop} {mid out : ApplicationSearch}
    {first rest call : SearchCall} (head : SearchReplay fits mid first)
    (tail : SearchReplay fits out rest)
    (success : ∀ {M : Type} (host : eval.storage.Storage M) state next,
      first host state = ok (.Ok (),mid,next) → call host state = rest host next)
    (failure : ∀ {M : Type} (host : eval.storage.Storage M) state next reason partialState,
      first host state = ok (.Err reason,partialState,next) →
        call host state = ok (.Err reason,partialState,next)) :
    SearchReplay fits out call := by
  intro g word entry app
  obtain ⟨xs,a,h⟩ := head g word entry app
  obtain ⟨ys,b,t⟩ := tail g word entry app
  refine ⟨.seq xs ys,fun f w e v => (a f w e v).append (b f w e v),?_⟩
  intro M host m live state prior physical obs here passed
  rw [SearchTrail.events,← List.append_assoc]
  rw [SearchTrail.Observed] at obs
  obtain ⟨next,step⟩ := h physical obs.1 here passed
  rcases step with ⟨run,alive,pass⟩ | ⟨reason,s,run,stop⟩
  · dsimp only
    rw [success host state next run]
    exact t physical obs.2 alive pass
  · exact ⟨next,.inr ⟨reason,s,failure host state next reason s run,stop.extend (ys.events g word entry app)⟩⟩

theorem SearchReplay.same {fits : Prop} {out : ApplicationSearch} {call rest : SearchCall}
    (tail : SearchReplay fits out rest)
    (eq : ∀ {M : Type} (host : eval.storage.Storage M) state, call host state = rest host state) :
    SearchReplay fits out call := by
  have : @call = @rest := by funext M h s; exact eq h s
  rw [this]
  exact tail

end Lemma.Link.PlanRoom
