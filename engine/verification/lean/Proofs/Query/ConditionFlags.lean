module
public import Proofs.Query.InspectionScan
public import Proofs.Query.SplitGuards

@[expose] public section

namespace Lemma.Ir

/-- A forward scan can inspect every read of the current row through
    the marks already computed for the preceding memo prefix. -/
theorem IsAnswer.marked_prefix {c : Ctx} {es : List Entry} (answer : IsAnswer c es)
    (mark : List Place → Entry → List Place) (target : Place → Prop) [DecidablePred target]
    (step : ∀ (i : Nat) e prior, es[i]? = some e →
      (∀ q ∈ e.reads, q ∈ prior ↔ target q) →
      mark prior e = if target e.place then e.place :: prior else prior)
    (n : Nat) (bound : n ≤ es.length) :
    ((es.take n).foldl mark []).length ≤ n ∧
    ∀ π, π ∈ (es.take n).foldl mark [] ↔ HasEntry (es.take n) π ∧ target π := by
  induction n with
  | zero => simp [HasEntry]
  | succ n ih =>
    obtain ⟨len,correct⟩ := ih (by omega)
    have lt : n < es.length := bound
    have entry := List.getElem?_eq_getElem lt
    have next := step n _ ((es.take n).foldl mark []) entry (by
      intro q read
      obtain ⟨i,e,hi,get,loc⟩ := read_earlier answer entry read
      have inside : HasEntry (es.take n) q :=
        ⟨e,List.mem_iff_getElem?.mpr ⟨i,by rw [List.getElem?_take_of_lt hi,get]⟩,loc⟩
      exact (correct q).trans (and_iff_right inside))
    rw [List.take_succ_eq_append_getElem lt]
    have place : ∀ π, HasEntry (es.take n ++ [es[n]]) π ↔
        HasEntry (es.take n) π ∨ π = es[n].place := by
      intro π
      simp only [HasEntry,List.mem_append,List.mem_singleton,or_and_right,exists_or]
      simp [eq_comm]
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,next]
    split
    · rename_i hit
      refine ⟨by simpa using len,fun π => ?_⟩
      rw [List.mem_cons,correct,place]
      by_cases eq : π = es[n].place
      · simp [eq,hit]
      · simp [eq]
    · rename_i miss
      refine ⟨by omega,fun π => ?_⟩
      rw [correct,place]
      by_cases eq : π = es[n].place
      · simp [eq,miss]
      · simp [eq]

namespace ConditionAt

/-- Only forwarding reads identify conditions. A fallback can read a
 different condition even when this invocation happens to return it. -/
def forwards (π : Place) : Bool :=
  match π.expr with
  | .name _ | .binder _ => true
  | .given l _ => (π.frame.instance.argument l).isSome
  | _ => false

variable {c : Ctx} {g π : Place} {M : Memo} {rs : List Place} {o : Outcome}

theorem forwarding (step : Step c M π rs o) :
    ConditionAt c.prog g π ↔ π = g ∨ forwards π = true ∧ ∃ q ∈ rs, ConditionAt c.prog g q := by
  constructor
  · intro same
    cases same with
    | here => exact .inl rfl
    | «name» hd hm next =>
      exact .inr ⟨rfl,_,(InspectionScan.Edge.name hd hm).read step,next⟩
    | argument binding next =>
      exact .inr ⟨by simp [forwards,binding],_,(InspectionScan.Edge.bound binding).read step,next⟩
    | binder binding next =>
      exact .inr ⟨rfl,_,(InspectionScan.Edge.binder binding).read step,next⟩
  · rintro (rfl | ⟨forward,q,mem,next⟩)
    · exact .here
    rcases π with ⟨Φ,e⟩
    unfold forwards at forward
    dsimp only at forward
    split at forward
    · cases step with
      | «name» hd hm read =>
        obtain rfl := List.mem_singleton.mp mem
        exact .name hd hm next
    · cases step with
      | binder binding force =>
        cases force with
        | ready => cases mem
        | pending =>
          obtain rfl := List.mem_singleton.mp mem
          exact .binder binding next
    · cases step with
      | givenBound binding force =>
        cases force with
        | ready => cases mem
        | pending =>
          obtain rfl := List.mem_singleton.mp mem
          exact .argument binding next
      | givenSupplied h | givenFallback h | givenPresent h => simp [h] at forward
    · contradiction

variable [DecidableEq Place] {es : List Entry}

def mark (g : Place) (flags : List Place) (e : Entry) : List Place :=
  if e.place = g ∨ forwards e.place = true ∧ e.reads.any (fun q => decide (q ∈ flags)) = true
  then e.place :: flags else flags

def flags (es : List Entry) (g : Place) := es.foldl (mark g) []

theorem marked_prefix (answer : IsAnswer c es) (g : Place) (n : Nat) (bound : n ≤ es.length) :
    (flags (es.take n) g).length ≤ n ∧
    ∀ π, π ∈ flags (es.take n) g ↔ HasEntry (es.take n) π ∧ ConditionAt c.prog g π := by
  classical
  refine IsAnswer.marked_prefix answer (mark g) (ConditionAt c.prog g) ?_ n bound
  intro i e prior get earlier
  have same : (e.place = g ∨ forwards e.place = true ∧
      e.reads.any (fun q => decide (q ∈ prior)) = true) ↔ ConditionAt c.prog g e.place := by
    rw [forwarding (answer.2 i _ get)]
    simp only [List.any_eq_true,decide_eq_true_eq]
    exact or_congr_right (and_congr_right fun _ =>
      exists_congr fun q => and_congr_right fun read => earlier q read)
  unfold mark
  simp only [same]

theorem flags_spec (answer : IsAnswer c es) (g : Place) :
    (flags es g).length ≤ es.length ∧
    ∀ π, π ∈ flags es g ↔ HasEntry es π ∧ ConditionAt c.prog g π := by
  simpa only [List.take_length] using marked_prefix answer g es.length le_rfl

/-- A flag is evidence about the place, not merely a coincidence of
observed values. It remains valid for any other answer to the program. -/
theorem flag_read {t : Ctx} {ts : List Entry} (answer : IsAnswer c es)
    (same : t.prog = c.prog) (other : IsAnswer t ts) (flag : π ∈ flags es g)
    (found : Memo.ofEntries ts π = some o) : Memo.ofEntries ts g = some o := by
  have aligned := ((flags_spec answer g).2 π).mp flag
  exact (show ConditionAt t.prog g π from same.symm ▸ aligned.2).read other found

end ConditionAt
end Lemma.Ir
