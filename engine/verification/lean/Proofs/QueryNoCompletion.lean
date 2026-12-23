module
public import Proofs.QueryTheorems
public import Proofs.QueryUnavoidable
public import Proofs.StabilityTotal

@[expose] public section

namespace Lemma.Ir

/-- No valid completion gives this place a value. Other places of the same
request can still succeed, and this place can still gain or lose sources. -/
def NoCompletion (c : Ctx) (A : Annotations) (π : Place) : Prop :=
  ∀ t, Extends c t → ¬ SuccessfulInput c A π t

namespace NoCompletion

variable {c t : Ctx} {A : Annotations} {π : Place} {Φ : Frame}
  {es : List Entry} {i : Nat} {o : Outcome}

private theorem of_step
    (block : ∀ t, Extends c t → Setup t A → ∀ es, TotalLaw t es →
      ∀ i rs o, Step t (Memo.ofEntries (es.take i)) π rs o → o.NoValue) :
    NoCompletion c A π := by
  rintro t ext ⟨setup, _, _, _, es, law, e, he, place, v, value⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have step := law.1.2 i e hi
  rw [place] at step
  exact block t ext setup es law i _ _ step v value

theorem read (blocked : NoCompletion c A π) (ext : Extends c t)
    (setup : Setup t A) (law : TotalLaw t es)
    (lookup : Memo.ofEntries (es.take i) π = some o) : o.NoValue := by
  obtain ⟨j,e,_,get,rfl,rfl⟩ := Memo.ofEntries_take lookup
  exact fun v value => blocked t ext ⟨setup,ext.1,ext.2.1,ext.2.2.1,
    es,law,e,List.mem_iff_getElem?.mpr ⟨j,get⟩,rfl,v,value⟩

theorem stated {goal : Nat} {args : List Expr} {ty : Ty} :
    NoCompletion c A ⟨Φ, .violate goal args ty⟩ := by
  apply of_step
  intro t ext setup entries law j rs out step
  cases step with
  | violate _ rule =>
    refine strict_raise_noValue ?_ rule
    intro vs result eq
    cases eq
    exact QueryDepthW.Rank.RKR.raise_noValue _ _ _

theorem operand {e p : Expr} (part : p ∈ e.strictParts)
    (blocked : NoCompletion c A ⟨Φ,p⟩) : NoCompletion c A ⟨Φ,e⟩ := by
  apply of_step
  intro t ext setup entries law j rs out step
  exact step.strictPart part fun _ h => blocked.read ext setup law h

theorem reference {l : Nat} {D : Definition} {m : MemberDecl}
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m)
    (blocked : NoCompletion c A ⟨Φ.instance.frame l,m.expr⟩) :
    NoCompletion c A ⟨Φ,.name l⟩ := by
  apply of_step
  intro t ext setup entries law j rs out step
  cases step with
  | «name» d h read =>
    rw [ext.1,definition] at d
    cases d
    rw [member] at h
    cases h
    exact blocked.read ext setup law read

theorem guard {test body d : Expr} {bs : List (Expr × Expr)} {ty : Ty}
    (blocked : NoCompletion c A ⟨Φ,test⟩) :
    NoCompletion c A ⟨Φ,.choose d (bs ++ [(test,body)]) ty⟩ := by
  apply of_step
  intro t ext setup entries law j rs out step
  cases step with
  | choose h =>
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at h
    cases h with
    | isTrue hc _ | isFalse hc _ => exact absurd rfl (blocked.read ext setup law hc _)
    | other _ no => exact no

/-- A guard actually read in the source-producing answer keeps its
Boolean value in every completion that reads it. -/
private theorem guard_value {before : List Entry} {e : Entry} {b : Bool}
    (setup : Setup c A) (law : TotalLaw c before) (entry : e ∈ before)
    (value : e.outcome = .val (.bool b)) (ext : Extends c t)
    (valid : Setup t A) (total : TotalLaw t es)
    (lookup : Memo.ofEntries (es.take i) e.place = some o) :
    o = .val (.bool b) := by
  obtain ⟨j,a,_,get,place,rfl⟩ := Memo.ofEntries_take lookup
  exact (stabilityTotal c t A before es setup valid law total ext e entry a
    (List.mem_iff_getElem?.mpr ⟨j,get⟩) place.symm).1 _ value

/-- Only the branch selected when the source appeared needs to be
impossible. The alternative can still produce a value. -/
theorem selected {test body d : Expr} {ty : Ty} {e : Entry} {b : Bool}
    (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es)
    (place : e.place = ⟨Φ,test⟩) (value : e.outcome = .val (.bool b))
    (blocked : NoCompletion c A ⟨Φ,if b then body else d⟩) :
    NoCompletion c A ⟨Φ,.choose d [(test,body)] ty⟩ := by
  apply of_step
  intro t ext valid entries total j rs out step
  have fixed : ∀ o, Memo.ofEntries (entries.take j) ⟨Φ,test⟩ = some o →
      o = .val (.bool b) := by
    rw [← place]
    exact fun _ => guard_value setup law entry value ext valid total
  cases step with
  | choose h =>
    rw [List.reverse_singleton] at h
    cases h with
    | isTrue hc hb =>
      cases fixed _ hc
      exact blocked.read ext valid total hb
    | isFalse hc rest =>
      cases fixed _ hc
      cases rest with
      | default hd => exact blocked.read ext valid total hd
    | other _ no => exact no

theorem extends_to (blocked : NoCompletion c A π) (ext : Extends c t) :
    NoCompletion t A π := by
  intro u tu success
  have cu := ext.trans tu
  exact blocked u cu ⟨success.1,cu.1,cu.2.1,cu.2.2.1,success.2.2.2.2⟩

end NoCompletion

/-- A missing key which can enable a conditional comes from the guard
or from an alternative which can succeed. The guard remains observable
even when only one alternative is viable. -/
theorem SemanticNeeded.choose_using {c : Ctx} {A : Annotations} {Φ : Frame}
    {test body d : Expr} {ty : Ty} {k : Key} (setup : Setup c A)
    {F : Place → Prop}
    (used : ∀ {r es} {i : Nat} {e : Entry} {ρ : Place}, Extends c r → Setup r A →
      TotalLaw r es → es[i]? = some e → e.place = ⟨Φ,.choose d [(test,body)] ty⟩ →
      ρ ∈ e.reads → SourceDemand c A ρ k → F ρ)
    (needed : SemanticNeeded c A ⟨Φ,.choose d [(test,body)] ty⟩ k) :
    F ⟨Φ,test⟩ ∨
    (F ⟨Φ,body⟩ ∧ ¬ NoCompletion c A ⟨Φ,body⟩) ∨
    (F ⟨Φ,d⟩ ∧ ¬ NoCompletion c A ⟨Φ,d⟩) := by
  obtain ⟨r,es,cr,valid,law,_,⟨e,he,place,s,source,present,key⟩,t,rt,success,_⟩ := needed
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp he
  have step := law.1.2 i e get
  generalize hreads : e.reads = reads at step
  rw [place] at step
  have origin : ∀ π, Memo.ofEntries (es.take i) π = some e.outcome →
      π ∈ reads → F π := by
    intro π read mem
    refine used cr valid law get place (hreads.symm ▸ mem) ?_
    obtain ⟨j,a,_,found,eq,out⟩ := Memo.ofEntries_take read
    rw [← out] at source
    obtain ⟨k',key',demand⟩ := source_coverage c r A es setup valid law cr a
      (List.mem_iff_getElem?.mpr ⟨j,found⟩) s source present
    rw [key] at key'
    cases key'
    rwa [eq] at demand
  have viable : ∀ b : Bool, Memo.ofEntries (es.take i) ⟨Φ,test⟩ = some (.val (.bool b)) →
      ¬ NoCompletion c A ⟨Φ,if b then body else d⟩ := by
    intro b read blocked
    obtain ⟨j,a,_,found,eq,out⟩ := Memo.ofEntries_take read
    exact NoCompletion.selected (ty := ty) (body := body) (d := d) valid law
      (List.mem_iff_getElem?.mpr ⟨j,found⟩) eq out (blocked.extends_to cr) t rt success
  cases step with
  | choose h =>
    rw [List.reverse_singleton] at h
    cases h with
    | isTrue hc hb => exact .inr (.inl ⟨origin _ hb (by simp),viable true hc⟩)
    | isFalse hc rest =>
      cases rest with
      | default hd => exact .inr (.inr ⟨origin _ hd (by simp),viable false hc⟩)
    | other hc _ => exact .inl (origin _ hc (by simp))

theorem SemanticNeeded.choose {c : Ctx} {A : Annotations} {Φ : Frame}
    {test body d : Expr} {ty : Ty} {k : Key} (setup : Setup c A)
    (needed : SemanticNeeded c A ⟨Φ,.choose d [(test,body)] ty⟩ k) :
    SourceDemand c A ⟨Φ,test⟩ k ∨
    (SourceDemand c A ⟨Φ,body⟩ k ∧ ¬ NoCompletion c A ⟨Φ,body⟩) ∨
    (SourceDemand c A ⟨Φ,d⟩ k ∧ ¬ NoCompletion c A ⟨Φ,d⟩) := by
  exact needed.choose_using setup (F := fun ρ => SourceDemand c A ρ k)
    (fun _ _ _ _ _ _ demand => demand)

end Lemma.Ir
