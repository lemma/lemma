module
public import Specification.Ir.InspectionScan
public import Proofs.Query.InspectionRequired
public import Proofs.Machine.Order
public import Proofs.Query.DecisionPasses
public import Proofs.Veto.RecoveryExact

@[expose] public section

namespace Lemma.Ir.InspectionScan

variable {c : Ctx} {A : Annotations} {π ρ : Place} {k : Key} {P : Program}
    {M : Memo} {rs : List Place} {o : Outcome} {es : List Entry}

/-- A dependency for settling an inspection is present in the ordinary
answer, even when the operand returned a mixture of causes. -/
theorem Edge.read (edge : Edge c.prog π ρ) (step : Step c M π rs o) : ρ ∈ rs := by
  cases edge with
  | «name» definition member =>
    cases step with
    | «name» d m lookup =>
      rw [definition] at d
      cases d
      rw [member] at m
      cases m
      exact List.mem_cons_self
  | strict part => exact step.strictRead part
  | stated part =>
    cases step
    exact List.mem_map.mpr ⟨_,part,rfl⟩
  | inspect => cases step; exact List.mem_cons_self
  | bound binding =>
    cases step with
    | givenBound b force =>
      rw [binding] at b
      cases b
      cases force
      exact List.mem_cons_self
    | givenSupplied b | givenFallback b | givenPresent b => rw [binding] at b; cases b
  | binder binding =>
    cases step with
    | binder b force =>
      rw [binding] at b
      cases b
      cases force
      exact List.mem_cons_self

theorem decompose :
    InspectionRequired P π k ↔ Leaf π k ∨ ∃ ρ, Edge P π ρ ∧ InspectionRequired P ρ k := by
  constructor
  · intro required
    cases required with
    | given free => exact .inl ⟨_,rfl,free,rfl⟩
    | «name» d m h => exact .inr ⟨_,.name d m,h⟩
    | strict p h => exact .inr ⟨_,.strict p,h⟩
    | stated p h => exact .inr ⟨_,.stated p,h⟩
    | inspect h => exact .inr ⟨_,.inspect,h⟩
    | bound b h => exact .inr ⟨_,.bound b,h⟩
    | binder b h => exact .inr ⟨_,.binder b,h⟩
  · rintro (leaf | ⟨ρ,edge,h⟩)
    · obtain ⟨Φ,x⟩ := π
      obtain ⟨l,rfl,free,rfl⟩ := leaf
      exact .given free
    · cases edge with
      | «name» d m => exact .name d m h
      | strict p => exact .strict p h
      | stated p => exact .stated p h
      | inspect => exact .inspect h
      | bound b => exact .bound b h
      | binder b => exact .binder b h

def owes (P : Program) (s : State) (k : Key) : Prop :=
  k ∈ s.keys ∨ ∃ π ∈ s.waiting, InspectionRequired P π k

theorem visit_owes (e : Entry) (s : State) :
    owes P (visit P e s) k ↔ owes P s k := by
  constructor
  · rintro ((hit | ⟨active,leaf⟩) | ⟨ρ,⟨old,_⟩ | ⟨active,edge⟩,needed⟩)
    · exact .inl hit
    · exact .inr ⟨_,active,decompose.mpr (.inl leaf)⟩
    · exact .inr ⟨_,old,needed⟩
    · exact .inr ⟨_,active,decompose.mpr (.inr ⟨_,edge,needed⟩)⟩
  · rintro (hit | ⟨ρ,active,needed⟩)
    · exact .inl (.inl hit)
    by_cases same : ρ = e.place
    · subst ρ
      rcases decompose.mp needed with leaf | ⟨q,edge,operand⟩
      · exact .inl (.inr ⟨active,leaf⟩)
      · exact .inr ⟨q,.inr ⟨active,edge⟩,operand⟩
    · exact .inr ⟨_,.inl ⟨active,same⟩,needed⟩

theorem earlier_visit (answer : IsAnswer c es) {n : Nat} (lt : n < es.length) (s : State)
    (earlier : ∀ ρ ∈ s.waiting, ∃ i e, i < n+1 ∧ es[i]? = some e ∧ e.place = ρ) :
    ∀ ρ ∈ (visit c.prog es[n] s).waiting,
      ∃ i e, i < n ∧ es[i]? = some e ∧ e.place = ρ := by
  have entry : es[n]? = some es[n] := List.getElem?_eq_getElem lt
  rintro ρ (⟨old,diff⟩ | ⟨_,edge⟩)
  · obtain ⟨i,e,before,get,rfl⟩ := earlier _ old
    refine ⟨i,e,?_,get,rfl⟩
    by_contra later
    obtain rfl : i = n := by omega
    rw [entry] at get
    cases get
    exact diff rfl
  · exact read_earlier answer entry (edge.read (answer.2 n _ entry))

theorem prefix_result (answer : IsAnswer c es) (n : Nat) (limit : n ≤ es.length) (s : State)
    (earlier : ∀ ρ ∈ s.waiting, ∃ i e, i < n ∧ es[i]? = some e ∧ e.place = ρ) :
    let done := (es.take n).foldr (visit c.prog) s
    done.waiting = ∅ ∧ ∀ k, k ∈ done.keys ↔ owes c.prog s k := by
  induction n generalizing s with
  | zero =>
    have empty : s.waiting = ∅ := by
      ext ρ
      constructor
      · intro hit
        obtain ⟨i,_,lt,-⟩ := earlier _ hit
        omega
      · simp
    simp [owes,empty]
  | succ n ih =>
    have lt : n < es.length := limit
    have next := earlier_visit answer lt s earlier
    have step := ih (by omega) _ next
    rw [List.take_succ_eq_append_getElem lt,List.foldr_append,List.foldr_cons,List.foldr_nil]
    exact ⟨step.1,fun k => (step.2 k).trans (visit_owes _ _)⟩

theorem exact_keys (answer : IsAnswer c es) (entry : HasEntry es π) :
    (run c.prog es π).waiting = ∅ ∧
    ∀ k, k ∈ (run c.prog es π).keys ↔ InspectionRequired c.prog π k := by
  obtain ⟨e,he,rfl⟩ := entry
  obtain ⟨i,hi,get⟩ := List.getElem_of_mem he
  have result := prefix_result answer es.length le_rfl ⟨{e.place},∅⟩ (by
    rintro ρ h
    obtain rfl : ρ = e.place := h
    exact ⟨i,e,hi,by rw [List.getElem?_eq_getElem hi,get],rfl⟩)
  simpa [run,owes] using result

/-- At inspection itself every independent guard pass has exactly the
same result. There is no need to run or merge guard passes for this root. -/
theorem split_iff {g : Place} {r : GuardResult} {Φ : Frame} {x : Expr} :
    SplitRequired c A g r ⟨Φ,.isVeto x⟩ k ↔ InspectionRequired c.prog ⟨Φ,x⟩ k := by
  constructor
  · intro h
    cases h with
    | base required => exact ((inspection_base_analysis _ _ _ _).2 k required).elim
    | strict part _ => simp [Expr.strictParts,Expr.bodyOp?] at part
    | inspect operand => exact operand
  · exact .inspect

theorem refined_iff {Φ : Frame} {x : Expr} {guards : Set Place} :
    RefinedRequired c A ⟨Φ,.isVeto x⟩ guards k ↔ InspectionRequired c.prog ⟨Φ,x⟩ k := by
  constructor
  · rintro (base | ⟨g,_,all⟩)
    · exact ((inspection_base_analysis _ _ _ _).2 k base).elim
    · exact split_iff.mp (all (.decision true))
  · exact InspectionRequired.refined

theorem inspection_result {Φ : Frame} {x : Expr} (answer : IsAnswer c es)
    (entry : HasEntry es ⟨Φ,.isVeto x⟩) (guards : Set Place) :
    k ∈ (run c.prog es ⟨Φ,.isVeto x⟩).keys ↔ RefinedRequired c A ⟨Φ,.isVeto x⟩ guards k := by
  rw [(exact_keys answer entry).2,refined_iff]
  constructor
  · intro h
    cases h with
    | inspect operand => exact operand
    | strict part _ => simp [Expr.strictParts,Expr.bodyOp?] at part
  · exact .inspect

theorem exact_tree {D : Definition} {expr : Expr} {uses : List Nat} {out : Nat}
    (tree : InspectionTree D expr uses) (setup : Setup c A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.isVeto expr⟩)
    (answer : IsAnswer c es) (entry : HasEntry es ⟨c.rootInstance.frame out,.isVeto expr⟩) :
    let π : Place := ⟨c.rootInstance.frame out,.isVeto expr⟩
    (k ∈ (run c.prog es π).keys ↔ ∃ i ∈ uses, k = [.label i]) ∧
    (k ∈ (run c.prog es π).keys ↔ SemanticRequired c A π k) := by
  intro π
  obtain ⟨_,_,mandatory,meaning⟩ := tree.exact_inputs setup definition root ∅ k
  have found := (inspection_result (A := A) (k := k) answer entry ∅).trans mandatory
  exact ⟨found,found.trans meaning.symm⟩

theorem preserves {Φ : Frame} {x : Expr} (setup : Setup c A) (answer : IsAnswer c es)
    (entry : HasEntry es ⟨Φ,.isVeto x⟩) :
    let π : Place := ⟨Φ,.isVeto x⟩
    (RequiredByForm c A π k → k ∈ (run c.prog es π).keys) ∧
    (k ∈ (run c.prog es π).keys → SemanticRequired c A π k) := by
  intro π
  have found := inspection_result (A := A) (k := k) answer entry ∅
  have bounds := conditional_bounds (π := π) (k := k) setup ∅
  exact ⟨found.mpr ∘ bounds.2.2.1,bounds.2.2.2 ∘ found.mp⟩

/-- At most one key is inserted per visited entry. The bound also covers
all intermediate states of the reverse scan. -/
theorem key_space (P : Program) (es : List Entry) (s : State) (finite : s.keys.Finite) :
    let dst := es.foldr (visit P) s
    dst.keys.Finite ∧ dst.keys.ncard ≤ s.keys.ncard + es.length := by
  induction es with
  | nil => exact ⟨finite,by simp⟩
  | cons e es ih =>
    let t := es.foldr (visit P) s
    by_cases leaf : ∃ k, Leaf e.place k
    case neg =>
      have sub : (visit P e t).keys ⊆ t.keys := by
        rintro k (old | ⟨_,fresh⟩)
        · exact old
        · exact (leaf ⟨k,fresh⟩).elim
      exact ⟨ih.1.subset sub,(Set.ncard_le_ncard sub ih.1).trans
        (ih.2.trans (Nat.add_le_add_left (by simp) _))⟩
    obtain ⟨k,l,form,_,eq⟩ := leaf
    have sub : (visit P e t).keys ⊆ insert k t.keys := by
      rintro r (old | ⟨_,label,form',_,eq'⟩)
      · exact .inr old
      · rw [form] at form'
        cases form'
        exact .inl (eq'.symm.trans eq)
    have src : t.keys.Finite := ih.1
    have cap := (Set.ncard_le_ncard sub (src.insert _)).trans (Set.ncard_insert_le _ _)
    exact ⟨(src.insert _).subset sub,cap.trans (by
      rw [List.length_cons,← Nat.add_assoc]
      exact Nat.add_le_add_right ih.2 _)⟩

/-- After visiting the suffix all marks belong to the unvisited prefix.
The logical frontier and the keys together never exceed the memo length. -/
theorem scan_space (answer : IsAnswer c es) (entry : HasEntry es π)
    (n : Nat) (bound : n ≤ es.length) :
    let t := run c.prog (es.drop n) π
    (∀ ρ ∈ t.waiting, ∃ i e, i < n ∧ es[i]? = some e ∧ e.place = ρ) ∧
    t.waiting.Finite ∧ t.keys.Finite ∧ t.waiting.ncard + t.keys.ncard ≤ es.length := by
  classical
  intro t
  have unvisited : ∀ ρ ∈ t.waiting, ∃ i e, i < n ∧ es[i]? = some e ∧ e.place = ρ := by
    unfold t
    induction bound using Nat.decreasingInduction with
    | self =>
      obtain ⟨e,he,rfl⟩ := entry
      obtain ⟨i,hi,get⟩ := List.getElem_of_mem he
      simp only [run,List.drop_length,List.foldr_nil,Set.mem_singleton_iff]
      rintro _ rfl
      exact ⟨i,e,hi,by rw [List.getElem?_eq_getElem hi,get],rfl⟩
    | of_succ n lt ih =>
      rw [List.drop_eq_getElem_cons lt]
      exact earlier_visit answer lt _ ih
  let places := (es.take n).map Entry.place
  have sub : t.waiting ⊆ (places.toFinset : Set Place) := by
    intro ρ mark
    obtain ⟨i,e,lt,get,rfl⟩ := unvisited _ mark
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.mem_of_getElem?
      (by rw [List.getElem?_take_of_lt lt]; exact get),rfl⟩)
  have size := Set.ncard_le_ncard sub places.toFinset.finite_toSet
  rw [Set.ncard_coe_finset] at size
  have front : t.waiting.ncard ≤ n := by
    simpa [places,Nat.min_eq_left bound] using size.trans places.toFinset_card_le
  have keys := key_space c.prog (es.drop n) ⟨{π},∅⟩ Set.finite_empty
  refine ⟨unvisited,places.toFinset.finite_toSet.subset sub,keys.1,?_⟩
  have outputs : t.keys.ncard ≤ es.length - n := by simpa [t,run] using keys.2
  omega

/-- A public caller can ask about any entry, including one strictly before
the last root. Later entries cannot affect this scan. -/
theorem report_at {i : Nat} {e : Entry} {Φ : Frame} {x : Expr} (answer : IsAnswer c es)
    (entry : es[i]? = some e) (root : e.place = ⟨Φ,.isVeto x⟩) :
    let full := run c.prog es e.place
    let atRoot := run c.prog (es.take (i+1)) e.place
    atRoot.waiting = ∅ ∧ atRoot.keys = full.keys ∧
      ∀ k, k ∈ atRoot.keys ↔ ReportedRequired c A e.place k := by
  intro full atRoot
  have limit : i+1 ≤ es.length := (List.getElem?_eq_some_iff.mp entry).1
  have result := prefix_result answer (i+1) limit ⟨{e.place},∅⟩ (by
    rintro ρ h
    obtain rfl : ρ = e.place := h
    exact ⟨i,e,by omega,entry,rfl⟩)
  have present : HasEntry es e.place := ⟨e,List.mem_of_getElem? entry,rfl⟩
  have agree : atRoot.keys = full.keys := by
    ext k
    exact (by simpa [owes,atRoot,run] using result.2 k : k ∈ atRoot.keys ↔ InspectionRequired c.prog e.place k).trans
      ((exact_keys answer present).2 k).symm
  refine ⟨result.1,agree,fun k => ?_⟩
  rw [agree]
  unfold full
  rw [root] at present ⊢
  exact (inspection_result (A := A) answer present ∅).trans refined_iff

end Lemma.Ir.InspectionScan
