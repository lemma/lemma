module
public import Proofs.Query.RustSearchChoices
public import Proofs.ExecutionMerge
public import Proofs.Memo.Checked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open QuerySearch PlanRoom Lemma.eval Lemma.eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word place entry witness : Usize}
    {c : Choices} {memo : outcome.Memo} {ws : Slice outcome.Outcome} {p : outcome.Place}

structure ChoiceHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word place entry witness : Usize) : Prop where
  words : SlotsAt Usize host m live word
  places : SlotsAt outcome.Place host m live place
  entries : SlotsAt outcome.Entry host m live entry
  index : FreshHost Usize host m live word
  outcomes : SlotsAt outcome.Outcome host m live witness

/-- Only the added witnesses and one more choice must fit. Retained capacity
after backtracking can differ in every array. -/
structure ChoiceRoom (bits : Nat) (word place entry witness : Usize) (c : Choices)
    (memo : outcome.Memo) (ws : Slice outcome.Outcome) : Prop where
  pool : (c.pool.val.length + ws.val.length) * witness.val < 2 ^ (bits - 1)
  places : (c.places.val.length + 1) * place.val < 2 ^ (bits - 1)
  spans : (c.places.val.length + 1) * word.val < 2 ^ (bits - 1)
  entries : (memo.entries.val.length + 1) * entry.val < 2 ^ (bits - 1)
  index : (4 * (memo.entries.val.length + 1)) * word.val < 2 ^ (bits - 1)

private abbrev Opened (M : Type) := core.result.Result Unit storage.Stop ×
    alloc.vec.Vec outcome.Place × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
    alloc.vec.Vec Usize × alloc.vec.Vec outcome.Outcome × outcome.Memo × M

private def ChoiceTrace (memo : outcome.Memo) (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (checked : Result (Opened M)) (ordinary : Result (Opened Unit)) : Prop :=
  ∃ writes, Addressable m.bits writes ∧ ∃ next ps ss es ts pool out,
    (checked = ok (.Ok (),ps,ss,es,ts,pool,out,next) ∧ live next (prior ++ writes) ∧
      Passed m (prior ++ writes) ∧ ordinary = ok (.Ok (),ps,ss,es,ts,pool,out,())) ∨
    ∃ reason, checked = ok (.Err reason,ps,ss,es,ts,pool,out,next) ∧ out = memo ∧
      GrowthStop m (prior ++ writes) reason

private theorem ChoiceTrace.extend {checked : Result (Opened M)} {ordinary : Result (Opened Unit)}
    {writes : List Event} (fits : Addressable m.bits writes)
    (tail : ChoiceTrace memo m live (prior ++ writes) checked ordinary) :
    ChoiceTrace memo m live prior checked ordinary := by
  obtain ⟨ys,bill,rest⟩ := tail
  exact ⟨_,fits.append bill,by rwa [← List.append_assoc]⟩

private theorem ChoiceTrace.stop {checked : Result (Opened M)} {ordinary : Result (Opened Unit)}
    {writes : List Event} {reason : storage.Stop} {ps ss es ts pool}
    (fits : Addressable m.bits writes) (denied : GrowthStop m (prior ++ writes) reason)
    (call : checked = ok (.Err reason,ps,ss,es,ts,pool,memo,state)) :
    ChoiceTrace memo m live prior checked ordinary :=
  ⟨_,fits,_,_,_,_,_,_,_,.inr ⟨_,call,rfl,denied⟩⟩

private theorem ChoiceHost.open_loop {state : M} {prior : List Event}
    (b : ChoiceHost host m live word place entry witness)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (layout : ChoiceRoom m.bits word place entry witness c memo ws)
    {fs : List QuerySearch.Frame} (frames : ChoicesRep c fs) (space : fs.length < Usize.max)
    (someWitness : ws.val ≠ []) (absent : memo.index_of p = ok none)
    (push : ∀ o, ws.val[0]? = some o → ∃ out, memo.push ⟨p,o⟩ = ok out)
    (v : alloc.vec.Vec outcome.Outcome) (i : Usize)
    (atIndex : v.val.length = c.pool.val.length + i.val)
    (room : c.pool.val.length + ws.val.length ≤ Usize.max) :
    ChoiceTrace memo m live prior
      (Choices.try_open_loop (ChoiceBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Outcome host) (plan.typing.Slot.Blanket outcome.Place host)
        (plan.typing.Slot.Blanket Usize host) c.places c.starts c.ends c.taken
        v memo p ws state c.pool.len i)
      (Choices.try_open_loop directChoices (directSlot _) (directSlot _) (directSlot _)
        c.places c.starts c.ends c.taken v memo p ws () c.pool.len i) := by
  unfold Choices.try_open_loop
  rw [loop.eq_1,loop.eq_1]
  dsimp only
  rw [Choices.try_open_loop.body,Choices.try_open_loop.body]
  by_cases done : i ≥ Slice.len ws
  · obtain ⟨hp,_,hs,he,ht,_⟩ := frames
    have plen : c.places.val.length = fs.length := by simp [hp]
    simp only [done,ite_true]
    obtain ⟨g1,s1,r1⟩ := SlotsAt.write b.places width here paid p
      (by omega : c.places.val.length < Usize.max)
    have fit1 : Addressable m.bits (g1.push place.val c.places.val.length) :=
      Growth.push_layout g1 (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.places)
    rcases r1 with ⟨dst1,write1,eq1,here1,paid1⟩ | ⟨reason,write1,stop⟩
    case inr =>
      apply ChoiceTrace.stop (state := s1) (pool := v)
        (ps := c.places) (ss := c.starts) (es := c.ends) (ts := c.taken) fit1 stop
      simp [plan.typing.Slot.Blanket,write1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    apply ChoiceTrace.extend fit1
    simp only [plan.typing.Slot.Blanket,write1,directSlot,Lemma_irPlanTypingSlot.store,eq1,
      bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨g2,s2,r2⟩ := SlotsAt.write b.words width here1 paid1 c.pool.len
      (by omega : c.starts.val.length < Usize.max)
    have fit2 : Addressable m.bits (g2.push word.val c.starts.val.length) :=
      Growth.push_layout g2 (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.spans)
    rcases r2 with ⟨dst2,write2,eq2,here2,paid2⟩ | ⟨reason,write2,stop⟩
    case inr =>
      apply ChoiceTrace.stop (state := s2) (pool := v)
        (ps := dst1) (ss := c.starts) (es := c.ends) (ts := c.taken) fit2 stop
      simp [write2,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    apply ChoiceTrace.extend fit2
    simp only [write2,eq2,
      bind_ok,uncurry]
    obtain ⟨g3,s3,r3⟩ := SlotsAt.write b.words width here2 paid2 v.len
      (by omega : c.ends.val.length < Usize.max)
    have fit3 : Addressable m.bits (g3.push word.val c.ends.val.length) :=
      Growth.push_layout g3 (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.spans)
    rcases r3 with ⟨dst3,write3,eq3,here3,paid3⟩ | ⟨reason,write3,stop⟩
    case inr =>
      apply ChoiceTrace.stop (state := s3) (pool := v)
        (ps := dst1) (ss := dst2) (es := c.ends) (ts := c.taken) fit3 stop
      simp [write3,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    apply ChoiceTrace.extend fit3
    simp only [write3,eq3,
      bind_ok,uncurry]
    obtain ⟨g4,s4,r4⟩ := SlotsAt.write b.words width here3 paid3 c.pool.len
      (by omega : c.taken.val.length < Usize.max)
    have fit4 : Addressable m.bits (g4.push word.val c.taken.val.length) :=
      Growth.push_layout g4 (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.spans)
    rcases r4 with ⟨dst4,write4,eq4,here4,paid4⟩ | ⟨reason,write4,stop⟩
    case inr =>
      apply ChoiceTrace.stop (state := s4) (pool := v)
        (ps := dst1) (ss := dst2) (es := dst3) (ts := c.taken) fit4 stop
      simp [write4,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    apply ChoiceTrace.extend fit4
    simp only [write4,eq4,
      bind_ok,uncurry]
    obtain ⟨o,first⟩ : ∃ o, ws.val[0]? = some o := by
      cases h : ws.val with
      | nil => exact absurd h someWitness
      | cons a _ => exact ⟨a,rfl⟩
    rw [HeapSpec.slice_index_ok (u := 0#usize) first]
    obtain ⟨out,ordinary⟩ := push o first
    obtain ⟨g,observed⟩ := b.entries memo.entries here4
    have bill := memoWrite_layout (capacity := g.capacity memo.entries.val.length)
      (slots := memo.slots.val.length) layout.entries layout.index
    obtain ⟨last,⟨call,active,granted⟩ | ⟨reason,call,stop⟩⟩ :=
      MemoSpec.checked_push width b.index observed here4 paid4 absent ordinary
    · refine ⟨_,bill,last,dst1,dst2,dst3,dst4,v,out,.inl ⟨?_,active,granted,?_⟩⟩
      · simp [ChoiceBuffer.Blanket,ChoiceBuffer.Blanket.publish,call,uncurry]
      · simp [directChoices,Lemma_irEvalQueryAstepChoiceBuffer.publish,ordinary,uncurry]
    · apply ChoiceTrace.stop (state := last) (pool := v)
        (ps := dst1) (ss := dst2) (es := dst3) (ts := dst4) bill stop
      simp [ChoiceBuffer.Blanket,ChoiceBuffer.Blanket.publish,call,uncurry]
  have lt : i.val < ws.val.length := by scalar_tac
  simp only [done,ite_false,HeapSpec.slice_index_ok (List.getElem?_eq_getElem lt),bind_ok]
  obtain ⟨g,s,r⟩ := SlotsAt.write b.outcomes width here paid ws.val[i.val]
    (by omega : v.val.length < Usize.max)
  have fits : Addressable m.bits (g.push witness.val v.val.length) :=
    Growth.push_layout g (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.pool)
  rcases r with ⟨dst,write,eq,active,pass⟩ | ⟨reason,write,stop⟩
  case inr =>
    apply ChoiceTrace.stop (state := s) (pool := v)
        (ps := c.places) (ss := c.starts) (es := c.ends) (ts := c.taken) fits stop
    simp [plan.typing.Slot.Blanket,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  apply ChoiceTrace.extend fits
  obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have pushed := alloc.vec.Vec.push_spec v ws.val[i.val] (by omega)
  rw [eq,spec_ok] at pushed
  simp only [plan.typing.Slot.Blanket,write,directSlot,Lemma_irPlanTypingSlot.store,eq,
    bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc]
  exact b.open_loop width active pass layout frames space someWitness absent push dst j
    (by rw [pushed]; simp; scalar_tac) room
termination_by ws.val.length - i.val
decreasing_by scalar_tac

/-- A new search choice is visible on the memo only after its complete
span has been written. The input memo survives every failed write. -/
theorem ChoiceHost.open_checked (b : ChoiceHost host m live word place entry witness)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (layout : ChoiceRoom m.bits word place entry witness c memo ws)
    {fs : List QuerySearch.Frame} {fixed : List outcome.Entry}
    (frames : ChoicesRep c fs) (mem : MemoAt memo fixed fs) (someWitness : ws.val ≠ [])
    (fresh : ∀ (k : Nat) (x : outcome.Entry), memo.entries.val[k]? = some x → x.place ≠ p)
    (room : c.pool.val.length + ws.val.length ≤ Usize.max)
    (depth : fixed.length + fs.length + 2 ≤ Usize.max) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      Choices.try_open (ChoiceBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Outcome host) (plan.typing.Slot.Blanket outcome.Place host)
        (plan.typing.Slot.Blanket Usize host) c memo p ws state ⦃ r => r.2.2.2 = next ∧
        match r.1 with
        | .Ok () => live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
            Choices.open c memo p ws = ok (r.2.1,r.2.2.1) ∧
            ChoicesRep r.2.1 (fs ++ [⟨p,ws.val,0⟩]) ∧
            MemoAt r.2.2.1 fixed (fs ++ [⟨p,ws.val,0⟩]) ∧
            memo.entries.val <+: r.2.2.1.entries.val
        | .Err reason => r.2.2.1 = memo ∧ reason = .Refused ∧ GrowthStop m (prior ++ writes) reason ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              m.grants (prior ++ before) bytes = false ⦄ := by
  obtain ⟨index,find,found⟩ := spec_imp_exists (MemoSpec.index_of_spec memo p mem.1.1)
  have absent : memo.index_of p = ok none := by
    cases index with
    | none => exact find
    | some i =>
      obtain ⟨e,he,eq⟩ := found
      exact absurd eq (fresh _ e he)
  have push : ∀ o, ws.val[0]? = some o → ∃ out, memo.push ⟨p,o⟩ = ok out := by
    intro o first
    obtain ⟨es,eq,relation⟩ := mem.2.2
    have length := relation.length_eq
    obtain ⟨out,call,_⟩ := spec_imp_exists (MemoSpec.push_ord_spec memo ⟨p,o⟩ mem.1 fresh
      (by rw [eq]; simp; omega))
    exact ⟨out,call⟩
  obtain ⟨writes,space,next,ps,ss,es,ts,pool,out,success | ⟨reason,call,same,stop⟩⟩ :=
    b.open_loop width here paid layout frames (by omega) someWitness absent push c.pool 0#usize
      (by simp) room
  all_goals
    refine ⟨writes,space,next,?_⟩
    unfold Choices.try_open
    dsimp only
  · obtain ⟨call,active,granted,ordinary⟩ := success
    have direct : Choices.open c memo p ws = ok (⟨ps,ss,es,ts,pool⟩,out) := by
      unfold Choices.open Choices.try_open
      dsimp only
      rw [ordinary]
      simp [uncurry,plan.types.copied]
    have spec := open_spec c memo fixed fs frames mem p ws someWitness fresh room depth
    rw [direct,spec_ok] at spec
    simp only [call,bind_ok,uncurry,spec_ok]
    exact ⟨trivial,active,granted,direct,spec⟩
  · obtain ⟨refused,witnessed⟩ := stop.denied paid space
    simp only [call,bind_ok,uncurry,spec_ok]
    exact ⟨trivial,same,refused,stop,witnessed⟩

end Lemma.Ir.Execution
