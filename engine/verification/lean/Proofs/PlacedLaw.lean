module
public import Proofs.PlacedIn
public import Proofs.Explains
public import Proofs.Defined
public import Proofs.AnswerExtend

/-! The places of a request and the law of `total`: the rule of an entry reads, by the memo of all
the entries, what the entry reads; an answer that gives every place of `PlacedIn` an entry gives
every place of the request (`Placed`) one; and such an answer, each entry of which is of `PlacedIn`
or read later, meets `TotalLaw`. -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {es : List Entry}

/-- A rule keeps its reads and its outcome in a memo that holds the outcomes of the memo. -/
theorem Step.mono_memo {M M' : Memo} (hM : ∀ π o, M π = some o → M' π = some o) {π : Place}
    {rs : List Place} {o : Outcome} (h : Step c M π rs o) : Step c M' π rs o := by
  refine Step.congr h ?_
  intro r hr
  obtain ⟨x, hx⟩ := Step.defd h r hr
  rw [hx, hM r x hx]

/-- The rule of an entry gives its outcome from its reads by the memo of all the entries. -/
theorem step_full (hA : IsAnswer c es) {i : Nat} {e : Entry} (hi : es[i]? = some e) :
    Step c (Memo.ofEntries es) e.place e.reads e.outcome :=
  Step.mono_memo (fun _ _ h => ofEntries_take_some h) (hA.2 i e hi)

/-- What the rule of a place may read in a memo, it may read in a memo that holds its outcomes. -/
theorem MayRead.mono {M M' : Memo} (hM : ∀ π o, M π = some o → M' π = some o) {π ρ : Place}
    (h : MayRead c M π ρ) : MayRead c M' π ρ :=
  match h with
  | .part hp => .part hp
  | .element hb hl hv ht => .element hb (hM _ _ hl) hv ht
  | .read hs hr => .read (Step.mono_memo hM hs) hr

mutual

/-- A place of `PlacedIn` stays one when entries are added. -/
theorem PlacedIn.append {new : List Entry} {π : Place} (h : PlacedIn c es π) :
    PlacedIn c (es ++ new) π :=
  match π, h with
  | _, .root hr => .root hr
  | _, .read hπ ⟨e, he, hp⟩ hr =>
    .read (PlacedIn.append hπ) ⟨e, List.mem_append_left _ he, hp⟩
      (hr.mono fun _ _ h => ofEntries_append_some h)
  | _, .list hπ hv ht he => .list (PlacedIn.append hπ) (ofEntries_append_some hv) ht he
  | _, .inst hv hj hD hm => .inst (PlacedInValue.append hv) hj hD hm
  | _, .size hv hj hD ht hr => .size (PlacedInValue.append hv) hj hD ht hr

theorem PlacedInValue.append {new : List Entry} {v : Value} (h : PlacedInValue c es v) :
    PlacedInValue c (es ++ new) v :=
  match v, h with
  | _, .place hπ hv => .place (PlacedIn.append hπ) (ofEntries_append_some hv)
  | _, .ready hl ht hr => .ready (PlacedInValue.append hl) ht hr
  | _, .row hk hr => .row (PlacedInValue.append hk) hr

end

mutual

/-- A place of `PlacedIn` is a place of the request. -/
theorem PlacedIn.placed {π : Place} (h : PlacedIn c es π) : Placed c (Memo.ofEntries es) π :=
  match π, h with
  | _, .root hr => .root hr
  | _, .read hπ _ hr => .read (PlacedIn.placed hπ) hr
  | _, .list hπ hv ht he => .list (PlacedIn.placed hπ) hv ht he
  | _, .inst hv hj hD hm => .inst (PlacedInValue.placed hv) hj hD hm
  | _, .size hv hj hD ht hr => .size (PlacedInValue.placed hv) hj hD ht hr

theorem PlacedInValue.placed {v : Value} (h : PlacedInValue c es v) :
    PlacedValue c (Memo.ofEntries es) v :=
  match v, h with
  | _, .place hπ hv => .place (PlacedIn.placed hπ) hv
  | _, .ready hl ht hr => .ready (PlacedInValue.placed hl) ht hr
  | _, .row hk hr => .row (PlacedInValue.placed hk) hr

end

mutual

/-- In an answer that gives every place of `PlacedIn` an entry, every place of the request is of
`PlacedIn`. -/
theorem Placed.placedIn (hcov : ∀ π, PlacedIn c es π → HasEntry es π) {π : Place}
    (h : Placed c (Memo.ofEntries es) π) : PlacedIn c es π :=
  match π, h with
  | _, .root hr => .root hr
  | _, .read hπ hr =>
    have h1 := Placed.placedIn hcov hπ
    .read h1 (hcov _ h1) hr
  | _, .list hπ hv ht he => .list (Placed.placedIn hcov hπ) hv ht he
  | _, .inst hv hj hD hm => .inst (PlacedValue.placedIn hcov hv) hj hD hm
  | _, .size hv hj hD ht hr => .size (PlacedValue.placedIn hcov hv) hj hD ht hr

theorem PlacedValue.placedIn (hcov : ∀ π, PlacedIn c es π → HasEntry es π) {v : Value}
    (h : PlacedValue c (Memo.ofEntries es) v) : PlacedInValue c es v :=
  match v, h with
  | _, .place hπ hv => .place (Placed.placedIn hcov hπ) hv
  | _, .ready hl ht hr => .ready (PlacedValue.placedIn hcov hl) ht hr
  | _, .row hk hr => .row (PlacedValue.placedIn hcov hk) hr

end

/-- Every entry of an answer each of which is of `PlacedIn` or read later is a place of the request. -/
theorem placed_all (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, Placed c (Memo.ofEntries es) e.place := by
  have key : ∀ k i e, es.length - i ≤ k → es[i]? = some e →
      Placed c (Memo.ofEntries es) e.place := by
    intro k
    induction k with
    | zero =>
      intro i e hk he
      have := (List.getElem?_eq_some_iff.mp he).1
      omega
    | succ k ih =>
      intro i e hk he
      rcases hall i e he with hp | ⟨j, e1, e2, hij, h1, h2, hr⟩
      · exact hp.placed
      · have h1' : e1 = e := by rw [he] at h1; exact (Option.some.inj h1).symm
        subst h1'
        have hf2 := ih j e2 (by
          have := (List.getElem?_eq_some_iff.mp h2).1
          omega) h2
        exact .read hf2 (.read (step_full hA h2) hr)
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact key es.length i _ (by omega) (List.getElem?_eq_getElem hi)

/-- An answer within the bound, each entry of which is of `PlacedIn` or read later, and which gives
every place of `PlacedIn` an entry, meets the law of `total`. -/
theorem totalLaw_of_cover {n : Nat} (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (hcov : ∀ π, PlacedIn c es π → HasEntry es π) (hlen : es.length ≤ n) : TotalLaw c n es :=
  ⟨hA, fun π h => hcov π (h.placedIn hcov), hlen, placed_all hA hall⟩

/-- Every entry of an answer of `total` is of `PlacedIn`. -/
theorem TotalLaw.placedIn {n : Nat} (hL : TotalLaw c n es) :
    ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i := by
  have hcov : ∀ π, PlacedIn c es π → HasEntry es π := fun π h => hL.2.1 π h.placed
  intro i e he
  exact Or.inl ((hL.2.2.2 e (List.mem_of_getElem? he)).placedIn hcov)

/-- An answer of `total` gives every place of `PlacedIn` an entry. -/
theorem TotalLaw.cover {n : Nat} (hL : TotalLaw c n es) :
    ∀ π, PlacedIn c es π → HasEntry es π :=
  fun π h => hL.2.1 π h.placed

end Lemma.Ir
