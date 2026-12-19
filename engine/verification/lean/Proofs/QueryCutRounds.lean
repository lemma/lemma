module

public import Proofs.QueryCutMono
public import Proofs.QueryCutFull
public import Proofs.QueryRecordJoin
public import Proofs.Query.RustRecord

/-! **The rounds of `World::ensure`**: what the table of a round satisfies (`Settled`), from the empty
table (`Settled.start`) to the table of the next round (`Settled.next`) and to the end of the rounds,
when no late read takes anything new (`Settled.finish`). A round that finds something new at a place
makes the weight of the place larger (`wt_grows`), and the weight is bounded (`wt_le`), so the rounds
end. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Late

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.QueryTwo

/-! ## The tables -/

/-- **The table `O`, `E` of a round over the requests that a plan may accept**, with the places `C`
finished before the rounds: the world without a table gives what it holds, the round finds all of it
again, and of the places `C`, which are closed, it holds what the round finds. -/
structure Settled (c : Ctx) (n : Nat) (O : Place → Outcome → Prop) (E : Place → Thunk → Prop) (C : Place → Prop) :
    Prop where
  table : Table c n O E
  into : Into (round c n O E) c.ann (chOfA c c.ann)
  post : ∀ {ρ o}, O ρ o → MayOut (round c n O E) ρ o
  postElem : ∀ {ρ t}, E ρ t → ElemFrom (round c n O E) ρ t
  closed : Closed (round c n O E) c.ann C
  out : ∀ {ρ j}, C ρ → MayOut (round c n O E) ρ (.val (.inst j)) → O ρ (.val (.inst j))
  elem : ∀ {ρ t}, C ρ → ElemFrom (round c n O E) ρ t → E ρ t

variable {c : Ctx} {n : Nat} {O : Place → Outcome → Prop} {E : Place → Thunk → Prop} {C : Place → Prop}

/-- The rounds start with a table that holds nothing. -/
theorem Settled.start (c : Ctx) (n : Nat) :
    Settled c n (fun _ _ => False) (fun _ _ => False) (fun _ => False) where
  table := table_empty c n
  into := ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  post h := h.elim
  postElem h := h.elim
  closed := ⟨fun h => h.elim, fun h => h.elim, fun h => h.elim, fun h => h.elim, fun h => h.elim,
    fun h => h.elim, fun h => h.elim⟩
  out h := h.elim
  elem h := h.elim

theorem Settled.last (hS : Setup c c.ann) (T : Settled c n O E C) :
    Last (round c n O E) c.ann (chOfA c c.ann) C :=
  ⟨T.table.round hS, T.closed, T.out, T.elem⟩

/-- The next table holds what the table of the round does. -/
theorem Settled.within (T : Settled c n O E C) (made : Place → Prop) :
    (round c n O E).Within ((round c n O E).nextOut made) ((round c n O E).nextElem made) where
  out {π o} h := by
    by_cases hm : made π
    · exact Or.inl ⟨hm, T.post h⟩
    · exact Or.inr ⟨hm, h⟩
  elem {π t} h := by
    by_cases hm : made π
    · exact Or.inl ⟨hm, T.postElem h⟩
    · exact Or.inr ⟨hm, h⟩

/-- A round after another, over the places that were finished before the rounds. -/
theorem Settled.back (hS : Setup c c.ann) (T : Settled c n O E C) {made : Place → Prop}
    (hd : ∀ ρ, made ρ → ¬ C ρ) :
    Back (round c n O E) c.ann (chOfA c c.ann) C ((round c n O E).nextOut made)
      ((round c n O E).nextElem made) := by
  have R := T.table.round hS
  refine ⟨R, (T.table.next hS made).round hS, ⟨?_, ?_, ?_⟩, T.closed, ?_, ?_⟩
  · rintro π o hg (⟨-, h⟩ | ⟨-, h⟩)
    · exact MayOut.into R T.into hg h
    · exact T.into.out hg h
  · rintro π t hg (⟨-, h⟩ | ⟨-, h⟩)
    · exact ElemFrom.into R T.into hg h
    · exact T.into.elem hg h
  · rintro π t hg (⟨-, h⟩ | ⟨-, h⟩)
    · exact (elem_some R.req R.fam.changes h).imp fun _ h => MayOut.into R T.into hg h
    · exact T.into.some hg h
  · rintro ρ o hC (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd hC (hd ρ h)
    · exact h
  · rintro ρ t hC (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd hC (hd ρ h)
    · exact h

/-- **The table of the next round**, when the round made the records of the places `made`. -/
theorem Settled.next (hS : Setup c c.ann) (T : Settled c n O E C) {made : Place → Prop}
    (hd : ∀ ρ, made ρ → ¬ C ρ) :
    Settled c n ((round c n O E).nextOut made) ((round c n O E).nextElem made) C := by
  have B := T.back hS hd
  have S := T.within made
  refine ⟨T.table.next hS made, B.into, ?_, ?_, Closed.keep B, ?_, ?_⟩
  · rintro ρ o (⟨-, h⟩ | ⟨-, h⟩)
    · exact MayOut.mono S h
    · exact MayOut.mono S (T.post h)
  · rintro ρ t (⟨-, h⟩ | ⟨-, h⟩)
    · exact ElemFrom.mono S h
    · exact ElemFrom.mono S (T.postElem h)
  · intro ρ j hC h
    exact Or.inr ⟨fun hm => hd ρ hm hC, T.out hC (MayOut.back B hC h)⟩
  · intro ρ t hC h
    exact Or.inr ⟨fun hm => hd ρ hm hC, T.elem hC (ElemFrom.back B hC h)⟩

/-- The records of the places finished before the rounds are those of the next round. -/
theorem Settled.keep (hS : Setup c c.ann) (T : Settled c n O E C) {made : Place → Prop}
    (hd : ∀ ρ, made ρ → ¬ C ρ) {π : Place} (hC : C π) {a : ARec}
    (h : ARec.Rep (round c n O E) π a) :
    ARec.Rep (round c n ((round c n O E).nextOut made) ((round c n O E).nextElem made)) π a :=
  h.keep (T.back hS hd) (T.within made) hC

/-- **The end of the rounds**: the places `C'` are closed, and the table holds what the round finds of
them. -/
theorem Settled.finish (T : Settled c n O E C) {C' : Place → Prop}
    (hcl : Closed (round c n O E) c.ann C')
    (ho : ∀ {ρ j}, C' ρ → MayOut (round c n O E) ρ (.val (.inst j)) → O ρ (.val (.inst j)))
    (he : ∀ {ρ t}, C' ρ → ElemFrom (round c n O E) ρ t → E ρ t) : Settled c n O E C' :=
  ⟨T.table, T.into, T.post, T.postElem, hcl, ho, he⟩

/-! ## The weight of a place -/

/-- The weight of a set of outcomes with the elements `T`, as a record stands for them: first whether
there is a `present` source, which no list of outcomes outweighs when it is at most `U` long. -/
noncomputable def wt (U : Nat) (S : Outcome → Prop) (T : Thunk → Prop) : Nat :=
  (if ∃ o, S o ∧ o.HasPresent then 3 * U + 3
    else (if ∃ v : Value, v.Rigid ∧ S (.val v) then 1 else 0) +
      (if ∃ o, S o ∧ o.NoValue then 1 else 0) + {v : Value | v.IsListLike ∧ S (.val v)}.ncard) +
    {j : Instance | S (.val (.inst j))}.ncard +
    {v : Value | (¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) ∧ S (.val v)}.ncard +
    {t : Thunk | T t}.ncard

theorem ncard_list {α : Type} {P : α → Prop} {l : List α} (h : ∀ x, P x → x ∈ l) :
    {x | P x}.Finite ∧ {x | P x}.ncard ≤ l.length := by
  have hsub : {x | P x} ⊆ (l.toFinset : Set α) := fun x hx => by simpa using h x hx
  refine ⟨l.toFinset.finite_toSet.subset hsub, ?_⟩
  calc {x | P x}.ncard ≤ (l.toFinset : Set α).ncard := Set.ncard_le_ncard hsub l.toFinset.finite_toSet
    _ = l.toFinset.card := Set.ncard_coe_finset _
    _ ≤ l.length := l.toFinset_card_le

/-- A larger finite set has no fewer members, and as many only when it is the same. -/
theorem ncard_grows {α : Type} {P Q : α → Prop} {l : List α} (hQ : ∀ x, Q x → x ∈ l)
    (h : ∀ x, P x → Q x) : {x | P x}.ncard ≤ {x | Q x}.ncard ∧
      ({x | Q x}.ncard ≤ {x | P x}.ncard → ∀ x, P x ↔ Q x) := by
  have hf := (ncard_list hQ).1
  refine ⟨Set.ncard_le_ncard (fun x hx => h x hx) hf, fun hle x => ?_⟩
  have := Set.eq_of_subset_of_ncard_le (s := {x | P x}) (t := {x | Q x}) (fun x hx => h x hx) hle hf
  exact Set.ext_iff.mp this x

/-- A flag that stays set weighs no less, and as much only when it is the same. -/
theorem flag_grows {P Q : Prop} (h : P → Q) :
    (if P then 1 else 0 : Nat) ≤ (if Q then 1 else 0) ∧
      ((if Q then 1 else 0 : Nat) ≤ (if P then 1 else 0) → Q → P) := by
  by_cases hP : P
  · simp [hP, h hP]
  · by_cases hQ : Q <;> simp [hP, hQ]

section Weight

variable {S S' : Outcome → Prop} {T T' : Thunk → Prop} {a b : ARep} {l l' : List Thunk} {U : Nat}

open RecordJoin

theorem exact_insts (h : Exact S a) : ∀ j, S (.val (.inst j)) → j ∈ a.parts.insts :=
  fun j => (h.insts j).mp

theorem exact_other (h : Exact S a) : ∀ v, ((¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) ∧
    S (.val v)) → v ∈ a.parts.other :=
  fun v hv => (h.other v hv.1.1 hv.1.2.1 hv.1.2.2).mp hv.2

theorem exact_lists (h : Exact S a) (hn : ¬ ∃ o, S o ∧ o.HasPresent) :
    ∀ v, v.IsListLike ∧ S (.val v) → v ∈ a.parts.lists := by
  rintro v ⟨hv, hs⟩
  rcases a with p | r | ⟨f, p⟩
  · exact absurd (h.top.mp ⟨p, rfl⟩) hn
  · have := ((h.single r rfl).2 _).mp hs
    cases this
    exact absurd hv (rigid_not_listLike (h.single v rfl).1)
  · exact (h.lists f p rfl v hv).mp hs

/-- The weight is bounded. -/
theorem wt_le (h : Exact S a) (hT : ∀ t, T t → t ∈ l) (hU : a.size + l.length ≤ U) :
    wt U S T ≤ 4 * U + 5 := by
  have h1 := (ncard_list (exact_insts h)).2
  have h2 := (ncard_list (exact_other h)).2
  have h3 := (ncard_list hT).2
  unfold ARep.size AParts.size at hU
  unfold wt
  split_ifs with ht
  · omega
  all_goals
    have h4 := (ncard_list (exact_lists h ht)).2
    omega

/-- **A set of outcomes and elements that grows weighs no less**, and as much only when its record is
the same for a late read. -/
theorem wt_grows (hS : ∀ o, S o → S' o) (hT : ∀ t, T t → T' t) (h : Exact S a) (h' : Exact S' b)
    (hl' : ∀ t, T' t → t ∈ l') (hU : a.size ≤ U) :
    wt U S T ≤ wt U S' T' ∧ (wt U S' T' ≤ wt U S T → ARep.Same a b ∧ ∀ t, T t ↔ T' t) := by
  obtain ⟨i1, i2⟩ := ncard_grows (exact_insts h') fun j hj => hS _ hj
  obtain ⟨o1, o2⟩ := ncard_grows (exact_other h') (P := fun v => (¬ v.Rigid ∧ ¬ v.IsListLike ∧
    ∀ j, v ≠ .inst j) ∧ S (.val v)) fun v hv => ⟨hv.1, hS _ hv.2⟩
  obtain ⟨t1, t2⟩ := ncard_grows hl' hT
  have hni := (ncard_list (exact_insts h)).2
  have hno := (ncard_list (exact_other h)).2
  unfold ARep.size AParts.size at hU
  have insts : (∀ j, S (.val (.inst j)) ↔ S' (.val (.inst j))) →
      ∀ j, j ∈ a.parts.insts ↔ j ∈ b.parts.insts := fun he j => by
    rw [← h.insts j, ← h'.insts j]; exact he j
  have other : (∀ v, ((¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) ∧ S (.val v)) ↔
      ((¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) ∧ S' (.val v))) →
      ∀ v, v ∈ a.parts.other ↔ v ∈ b.parts.other := fun he v => by
    constructor
    · intro hv
      obtain ⟨k1, k2, k3⟩ := h.otherKind v hv
      exact (h'.other v k1 k2 k3).mp ((he v).mp ⟨⟨k1, k2, k3⟩, (h.other v k1 k2 k3).mpr hv⟩).2
    · intro hv
      obtain ⟨k1, k2, k3⟩ := h'.otherKind v hv
      exact (h.other v k1 k2 k3).mp ((he v).mpr ⟨⟨k1, k2, k3⟩, (h'.other v k1 k2 k3).mpr hv⟩).2
  by_cases ht : ∃ o, S o ∧ o.HasPresent
  · have ht' : ∃ o, S' o ∧ o.HasPresent := ht.imp fun _ h => ⟨hS _ h.1, h.2⟩
    unfold wt
    rw [ite_eq_left ht, ite_eq_left ht']
    refine ⟨by omega, fun hle => ?_⟩
    obtain ⟨p, rfl⟩ := h.top.mpr ht
    obtain ⟨q, rfl⟩ := h'.top.mpr ht'
    refine ⟨⟨fun v => ?_, insts (i2 (by omega)), other (o2 (by omega))⟩, t2 (by omega)⟩
    rw [h.topLists p rfl, h'.topLists q rfl]
  · have hnl := (ncard_list (exact_lists h ht)).2
    by_cases ht' : ∃ o, S' o ∧ o.HasPresent
    · have : wt U S T < wt U S' T' := by
        unfold wt
        rw [ite_eq_right ht, ite_eq_left ht']
        split_ifs <;> omega
      exact ⟨this.le, fun hle => absurd hle (not_le.mpr this)⟩
    · obtain ⟨l1, l2⟩ := ncard_grows (exact_lists h' ht') (P := fun v => v.IsListLike ∧ S (.val v))
        fun v hv => ⟨hv.1, hS _ hv.2⟩
      have hr : (∃ v : Value, v.Rigid ∧ S (.val v)) → ∃ v : Value, v.Rigid ∧ S' (.val v) :=
        fun ⟨v, h1, h2⟩ => ⟨v, h1, hS _ h2⟩
      have hv : (∃ o, S o ∧ o.NoValue) → ∃ o, S' o ∧ o.NoValue := fun ⟨o, h1, h2⟩ => ⟨o, hS _ h1, h2⟩
      unfold wt
      rw [ite_eq_right ht, ite_eq_right ht']
      obtain ⟨f1, f2⟩ := flag_grows hr
      obtain ⟨g1, g2⟩ := flag_grows hv
      refine ⟨by omega, fun hle => ?_⟩
      have er := f2 (by omega)
      have ev := g2 (by omega)
      have hle' : {v : Value | v.IsListLike ∧ S' (.val v)}.ncard ≤
          {v : Value | v.IsListLike ∧ S (.val v)}.ncard ∧
          {j : Instance | S' (.val (.inst j))}.ncard ≤ {j : Instance | S (.val (.inst j))}.ncard ∧
          {v : Value | (¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) ∧ S' (.val v)}.ncard ≤
            {v : Value | (¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) ∧ S (.val v)}.ncard ∧
          {t : Thunk | T' t}.ncard ≤ {t : Thunk | T t}.ncard := by
        omega
      refine ⟨?_, t2 hle'.2.2.2⟩
      have hi := insts (i2 hle'.2.1)
      have hov := other (o2 hle'.2.2.1)
      rcases a with p | r | ⟨f, p⟩
      · exact absurd (h.top.mp ⟨p, rfl⟩) ht
      · rcases b with q | s | ⟨g, q⟩
        · exact absurd (h'.top.mp ⟨q, rfl⟩) ht'
        · have h1 := hS _ (((h.single r rfl).2 _).mpr rfl)
          have h2 := ((h'.single s rfl).2 _).mp h1
          cases h2
          rfl
        · exact absurd (hS _ (((h.single r rfl).2 _).mpr rfl))
            ((h'.plain g q rfl).1 r (h.single r rfl).1)
      · rcases b with q | s | ⟨g, q⟩
        · exact absurd (h'.top.mp ⟨q, rfl⟩) ht'
        · obtain ⟨v, h1, h2⟩ := er ⟨s, (h'.single s rfl).1, ((h'.single s rfl).2 _).mpr rfl⟩
          exact absurd h2 ((h.plain f p rfl).1 v h1)
        · refine ⟨?_, fun v => ?_, hi, hov⟩
          · have e1 := (h.plain f p rfl).2
            have e2 := (h'.plain g q rfl).2
            have : f = true ↔ g = true := by rw [← e1, ← e2]; exact ⟨hv, ev⟩
            cases f <;> cases g <;> simp_all
          · have e := l2 hle'.1 v
            constructor
            · intro hm
              have hk := h.listsLike v hm
              exact (h'.lists g q rfl v hk).mp (e.mp ⟨hk, (h.lists f p rfl v hk).mpr hm⟩).2
            · intro hm
              have hk := h'.listsLike v hm
              exact (h.lists f p rfl v hk).mp (e.mpr ⟨hk, (h'.lists g q rfl v hk).mpr hm⟩).2

/-- The weight of no outcome and no element. -/
theorem wt_none (hS : ∀ o, ¬ S o) (hT : ∀ t, ¬ T t) : wt U S T = 0 := by
  simp [wt, hS, hT]

/-- The same record stands for the same instances. -/
theorem same_insts (hs : ARep.Same a b) (h : Exact S a) (h' : Exact S' b) (j : Instance) :
    S (.val (.inst j)) ↔ S' (.val (.inst j)) := by
  rw [h.insts j, h'.insts j]
  rcases a with p | r | ⟨f, p⟩ <;> rcases b with q | s | ⟨g, q⟩ <;>
    simp only [ARep.Same] at hs
  · exact hs.2.1 j
  · exact Iff.rfl
  · exact hs.2.2.1 j

end Weight

end Late

end Lemma.Ir
