module
public import Proofs.AnswerFinal
public import Proofs.F1.Answer
public import Proofs.F1.ExactAmount

@[expose] public section

namespace Lemma.Link.F1

open Lemma.Ir

/-- A partial answer and a replay for explanations may store entries in
different orders. The enclosing answer establishes the instance type of each
size frame. The actual row read supplies its value and strict positivity. -/
theorem answer_size_factor {c : Ctx} {A : Annotations} {L : Limits} {es E : List Entry}
    (setup : Setup c A L) (ans : IsAnswer c es) (ref : IsAnswer c E)
    (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (sub : ∀ e ∈ es, HasEntry E e.place)
    (Φ : Frame) (m u : Nat) (v : Value)
    (get : Memo.ofEntries es ⟨Φ,.sizeOf m u⟩ = some (.val v)) :
    ∃ x, scaleFactor v = some x := by
  obtain ⟨e,mem,place,out⟩ := Lemma.F1.ofEntries_mem get
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨e',mem',same⟩ := sub e mem
  have framed := framed_all' setup ref all e' mem'
  rw [same,place] at framed
  rcases framed with ⟨_,_,_,_,_,_,T,typed⟩ | ⟨_,_,j,eq,hj,_⟩
  · exact (typed.not_sizeOf trivial).elim
  cases eq
  have step := ans.2 i e idx
  rw [place,out] at step
  generalize e.reads = rs at step
  cases step with
  | sizeOf _ defn size read result =>
    obtain ⟨q,mag,pos,eq⟩ := sizeOut_val result
    rw [eq] at read
    obtain ⟨t,r,tab,row,_,_,rfl⟩ := Definition.size_spec size
    have ty := ((setup.planned.haccepted.htyped.2.2 _ _ defn).2.2 t tab r row).1
    have val := soundIn_take infra families setup ans i _ _ read _ _ _ _ _
      (infra.frameOfInstance _ _ _ hj).2 (Occ.size defn tab row) ty
    exact scaleFactor_of_sizeTy val mag pos

theorem ScaleInputs.of_answer {c : Ctx} {A : Annotations} {L : Limits} {es E : List Entry}
    (setup : Setup c A L) (ans : IsAnswer c es) (ref : IsAnswer c E)
    (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (sub : ∀ e ∈ es, HasEntry E e.place) {names : List (Nat × Nat)}
    {os sizes : List Outcome} {xs : List Value} {count : Nat}
    (small : count ≤ 2 ^ 51) (len : os.length = count)
    (reads : Gets (Memo.ofEntries es) (sizePlaces names os) sizes)
    (values : (os ++ sizes).mapM Outcome.value? = some xs) :
    ScaleInputs (xs.drop count) count :=
  ScaleInputs.of_reads small len reads values (answer_size_factor setup ans ref all sub)

end Lemma.Link.F1
