import Proofs.ValidSame
import Proofs.MeaningTypes

/-! Helpers for part 2a of `TreesValid`: postfix lists, their indices, and what a rule asks of the
parts that a form composes. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidSites

open Specification Arranging ir.program Valid

variable {P : Meaning.Program} {S : Meaning.Signature} {K W : Nat} {site : TreeSite}

/-! ## Postfix lists -/

theorem trees_split {ts : List ir.tree.Term} : ∀ {A B : List Meaning.Term},
    TreeTerms site ts (A ++ B) → ∃ t1 t2, ts = t1 ++ t2 ∧ TreeTerms site t1 A ∧
      TreeTerms site t2 B := by
  induction ts using List.reverseRecOn with
  | nil =>
    intro A B h
    generalize hl : ([] : List ir.tree.Term) = l at h
    generalize hT : A ++ B = Ts at h
    cases h with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hT
      exact ⟨[], [], rfl, .nil, .nil⟩
    | term => simp at hl
  | append_singleton ts x ih =>
    intro A B h
    rcases List.eq_nil_or_concat B with rfl | ⟨B, T, rfl⟩
    · exact ⟨ts ++ [x], [], by simp, by simpa using h, .nil⟩
    · obtain ⟨others, parts, T', he, h1, hc⟩ := tree_terms_snoc h
      rw [List.concat_eq_append, ← List.append_assoc] at he
      obtain ⟨rfl, e⟩ := List.append_inj' he rfl
      cases e
      rw [List.append_assoc] at h1
      obtain ⟨t1, t2, rfl, h2, h3⟩ := ih h1
      refine ⟨t1, t2 ++ [x], by simp, h2, ?_⟩
      rw [List.concat_eq_append]
      exact .term h3 hc

theorem trees_splits : ∀ {Ts : List Meaning.Term} {ts : List ir.tree.Term},
    TreeTerms site ts Ts → ∃ tss : List (List ir.tree.Term), tss.flatten = ts ∧
      List.Forall₂ (fun t T => TreeTerms site t [T]) tss Ts
  | [], ts, h => by
    generalize hT : ([] : List Meaning.Term) = Ts at h
    cases h with
    | nil => exact ⟨[], rfl, .nil⟩
    | term => simp at hT
  | T :: Ts, ts, h => by
    obtain ⟨t1, t2, rfl, h1, h2⟩ := trees_split (A := [T]) (B := Ts) (by simpa using h)
    obtain ⟨tss, rfl, h3⟩ := trees_splits h2
    exact ⟨t1 :: tss, rfl, .cons h1 h3⟩

/-- A tree is the trees of its parts, and the term. -/
theorem tree_one {ts : List ir.tree.Term} {T : Meaning.Term} (h : TreeTerms site ts [T]) :
    ∃ us x parts, ts = us ++ [x] ∧ TreeTerms site us parts ∧ Composes site x.form parts T := by
  rcases List.eq_nil_or_concat ts with rfl | ⟨us, x, rfl⟩
  · generalize hT : [T] = Ts at h
    generalize hl : ([] : List ir.tree.Term) = l at h
    cases h with
    | nil => cases hT
    | term => simp at hl
  · rw [List.concat_eq_append] at h ⊢
    obtain ⟨others, parts, T', he, h1, hc⟩ := tree_terms_snoc h
    have hl := congrArg List.length he
    rw [List.length_append] at hl
    obtain rfl : others = [] := List.eq_nil_of_length_eq_zero (by simp at hl; simpa using hl)
    cases he
    exact ⟨us, x, parts, rfl, by simpa using h1, hc⟩

theorem tree_length {ts : List ir.tree.Term} {T : Meaning.Term} (h : TreeTerms site ts [T]) :
    1 ≤ ts.length := by
  obtain ⟨us, x, parts, rfl, -⟩ := tree_one h
  simp

/-! ## The same but for annotations -/

theorem same_form_refl (f : ir.tree.Form) : SameForm f f := .same

theorem same_count {f g : ir.tree.Form} (h : SameForm f g) : partCount g = partCount f := by
  cases h <;> rfl

theorem same_refers {ds : List ir.tree.Definition} {before n : Nat} {f g : ir.tree.Form}
    (h : SameForm f g) (hr : Refers ds before n f) : Refers ds before n g := by
  cases h
  · exact hr
  · trivial

theorem same_body {f g : ir.tree.Form} (h : SameForm f g) : bodyOf g = bodyOf f := by
  cases h <;> rfl

theorem same_snoc {ts us : List ir.tree.Term} {x : ir.tree.Term} (h : SameList (ts ++ [x]) us) :
    ∃ vs y, us = vs ++ [y] ∧ SameList ts vs ∧ SameForm x.form y.form := by
  obtain ⟨vs, ys, h1, h2, rfl⟩ := TreesAccepted.forall_append h
  cases h2 with
  | cons h2 h3 =>
    cases h3
    exact ⟨vs, _, rfl, h1, h2⟩

theorem same_trees {ds : List ir.tree.Definition} {before n k : Nat} {ts us : List ir.tree.Term}
    (h : Trees ds before n ts k) (hs : SameList ts us) : Trees ds before n us k := by
  induction h generalizing us with
  | nil =>
    cases hs
    exact .nil
  | term hr _ ih =>
    obtain ⟨vs, y, rfl, h1, h2⟩ := same_snoc hs
    refine .term (same_refers h2 hr) ?_
    rw [same_count h2]
    exact ih h1

theorem trees_append {ds : List ir.tree.Definition} {before n j k : Nat}
    {ts us : List ir.tree.Term} (h : Trees ds before n ts j) (h' : Trees ds before n us k) :
    Trees ds before n (ts ++ us) (j + k) := by
  induction h' with
  | nil => simpa using h
  | term hr _ ih =>
    rw [← List.append_assoc, ← Nat.add_assoc]
    exact .term hr (by rw [Nat.add_assoc]; exact ih)

/-! ## Lists in pairs -/

theorem forall_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ a ∈ xs, ∃ b ∈ ys, R a b := by
  induction h with
  | nil => simp
  | cons h1 _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, by simp, h1⟩
    · obtain ⟨b, hb, hr⟩ := ih a ha
      exact ⟨b, by simp [hb], hr⟩

theorem forall_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ b ∈ ys, ∃ a ∈ xs, R a b :=
  fun b hb => forall_left h.flip b hb

theorem forall_map {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} {xs : List α}
    {ys : List β} (h : List.Forall₂ R xs ys) (hf : ∀ a b, R a b → f a = g b) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, ih, hf _ _ h1]

/-! ## Indices -/

theorem stack_snoc (ts : List ir.tree.Term) (x : ir.tree.Term) : stackOf (ts ++ [x]) =
    (stackOf ts).take ((stackOf ts).length - partCount x.form) ++ [ts.length] := by
  simp [stackOf, List.zipIdx_append, List.foldl_append]

theorem stack_lt (ts : List ir.tree.Term) : ∀ j ∈ stackOf ts, j < ts.length := by
  induction ts using List.reverseRecOn with
  | nil => simp [stackOf]
  | append_singleton ts x ih =>
    intro j hj
    rw [stack_snoc, List.mem_append] at hj
    rcases hj with hj | hj
    · have := ih j (List.mem_of_mem_take hj)
      simp
      omega
    · simp at hj
      simp [hj]

theorem parts_left {ts : List ir.tree.Term} (us : List ir.tree.Term) {i : Nat}
    (h : i < ts.length) : partsOf (ts ++ us) i = partsOf ts i := by
  unfold partsOf
  rw [List.getElem?_append_left h, List.take_append_of_le_length h.le]

theorem parts_snoc (ts : List ir.tree.Term) (x : ir.tree.Term) : partsOf (ts ++ [x]) ts.length =
    (stackOf ts).drop ((stackOf ts).length - partCount x.form) := by
  simp [partsOf]

theorem parts_lt {ts : List ir.tree.Term} {i j : Nat} (h : j ∈ partsOf ts i) :
    j < i ∧ i < ts.length := by
  unfold partsOf at h
  cases hx : ts[i]? with
  | none => simp [hx] at h
  | some x =>
    have hi := (List.getElem?_eq_some_iff.mp hx).1
    simp only [hx] at h
    have := stack_lt _ j (List.mem_of_mem_drop h)
    rw [List.length_take] at this
    exact ⟨by omega, hi⟩

/-- The stack of one tree is its last term. -/
theorem stack_one {ds : List ir.tree.Definition} {before n : Nat} {ts : List ir.tree.Term}
    {x : ir.tree.Term} (h : Trees ds before n (ts ++ [x]) 1) :
    stackOf (ts ++ [x]) = [ts.length] := by
  have := (parts_length h).1
  rw [stack_snoc] at this ⊢
  rw [List.length_append, List.length_singleton] at this
  have h0 := List.eq_nil_of_length_eq_zero (Nat.add_right_cancel (m := 1) (k := 0) this)
  rw [h0]
  rfl

/-- What is known of a term, with its type. -/
def infoAt (ts : List ir.tree.Term) (infos : List Info) (j : Nat) : Option (Info × Ty) := do
  let x ← ts[j]?
  let info ← infos[j]?
  some (info, x.ty)

theorem part_infos (ts : List ir.tree.Term) (infos : List Info) (i : Nat) :
    partInfos ts infos i = (partsOf ts i).filterMap (infoAt ts infos) := rfl

/-- What is known of the last terms of trees. -/
def lastInfos (ts : List ir.tree.Term) (infos : List Info) : List (Info × Ty) :=
  (stackOf ts).filterMap (infoAt ts infos)

theorem info_left {ts us : List ir.tree.Term} {is js : List Info} (hl : is.length = ts.length)
    {j : Nat} (h : j < ts.length) : infoAt (ts ++ us) (is ++ js) j = infoAt ts is j := by
  unfold infoAt
  rw [List.getElem?_append_left h, List.getElem?_append_left (hl ▸ h)]

theorem info_right {ts us : List ir.tree.Term} {is js : List Info} (hl : is.length = ts.length)
    (j : Nat) : infoAt (ts ++ us) (is ++ js) (j + ts.length) = infoAt us js j := by
  unfold infoAt
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
  simp

theorem infos_left {ts us : List ir.tree.Term} {is js : List Info} (hl : is.length = ts.length)
    {i : Nat} (h : i < ts.length) : partInfos (ts ++ us) (is ++ js) i = partInfos ts is i := by
  rw [part_infos, part_infos, parts_left us h]
  refine List.filterMap_congr fun j hj => info_left hl ?_
  have := parts_lt hj
  omega

theorem infos_right {ds : List ir.tree.Definition} {before n j k : Nat} {ts us : List ir.tree.Term}
    (h : Trees ds before n ts j) (h' : Trees ds before n us k) {is js : List Info}
    (hl : is.length = ts.length) {i : Nat} (hi : i < us.length) :
    partInfos (ts ++ us) (is ++ js) (ts.length + i) = partInfos us js i := by
  rw [part_infos, part_infos, (parts_append h h').2.2 i hi, List.filterMap_map]
  exact List.filterMap_congr fun j _ => info_right hl j

theorem lasts_append {ds : List ir.tree.Definition} {before n j k : Nat}
    {ts us : List ir.tree.Term} (h : Trees ds before n ts j) (h' : Trees ds before n us k)
    {is js : List Info} (hl : is.length = ts.length) :
    lastInfos (ts ++ us) (is ++ js) = lastInfos ts is ++ lastInfos us js := by
  unfold lastInfos
  rw [(parts_append h h').1, List.filterMap_append, List.filterMap_map]
  congr 1
  · exact List.filterMap_congr fun j hj => info_left hl (stack_lt _ j hj)
  · exact List.filterMap_congr fun j _ => info_right hl j

theorem lasts_one {ds : List ir.tree.Definition} {before n : Nat} {ts : List ir.tree.Term}
    {infos : List Info} (h : Trees ds before n ts 1) {x : ir.tree.Term} {info : Info}
    (hx : ts.getLast? = some x) (hi : infos.getLast? = some info)
    (hl : infos.length = ts.length) : lastInfos ts infos = [(info, x.ty)] := by
  obtain ⟨us, rfl⟩ := List.getLast?_eq_some_iff.mp hx
  obtain ⟨is, rfl⟩ := List.getLast?_eq_some_iff.mp hi
  have hl' : is.length = us.length := by simpa using hl
  unfold lastInfos
  rw [stack_one h]
  have := info_right (us := [x]) (js := [info]) hl' 0
  rw [Nat.zero_add] at this
  simp only [List.filterMap_cons, this]
  simp [infoAt]

/-- The parts of a term after trees, which are all of them. -/
theorem infos_snoc {ds : List ir.tree.Definition} {before n : Nat} {ts : List ir.tree.Term}
    {x : ir.tree.Term} (h : Trees ds before n ts (partCount x.form)) {is js : List Info}
    (hl : is.length = ts.length) : partInfos (ts ++ [x]) (is ++ js) ts.length = lastInfos ts is := by
  rw [part_infos, parts_snoc, (parts_length h).1, Nat.sub_self, List.drop_zero]
  exact List.filterMap_congr fun j hj => info_left hl (stack_lt _ j hj)

/-! ## What a rule asks, and what a form composes -/

theorem items_terms (Γ : Meaning.Scope) : ∀ (es : List Meaning.Term) (Es : List Meaning.Base),
    es.length = Es.length → (items Γ es Es).map (·.term) = es
  | [], [], _ => rfl
  | e :: es, E :: Es, h => by
    have := items_terms Γ es Es (by simpa using h)
    simpa [items] using this

theorem owner_terms {Γ : Meaning.Scope} {ω : Option Meaning.Term} {o : Meaning.Origin}
    {hs : List Hyp} (h : Owner Γ ω o hs) : hs.map (·.term) = ω.toList := by
  cases h <;> rfl

theorem composes_keep {f : ir.tree.Form} {ps es : List Meaning.Term} {op : Meaning.Operator}
    {j : Nat} (hc : Composes site f ps (.keep op es j)) : ps = es := by
  generalize hT : Meaning.Term.keep op es j = T at hc
  cases hc with
  | keep =>
    simp only [Meaning.Term.keep.injEq] at hT
    exact hT.2.1.symm
  | _ => cases hT

/-- A rule asks for the parts that the form composes. -/
theorem rule_composes {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
    {literals : List LiteralUse} {τ : Meaning.Ty} (hr : Rule P S Γ T parts body literals τ)
    {f : ir.tree.Form} {ps : List Meaning.Term} (hc : Composes site f ps T) :
    parts.map (·.term) = ps := by
  cases hr with
  | plain _ h => cases hc; exact items_terms _ _ _ h
  | scaling _ h => cases hc; exact items_terms _ _ _ h
  | entry h => cases hc; simp [items_terms _ _ _ h]
  | lookup h => cases hc; simp [items_terms _ _ _ h]
  | quantity _ _ ho => cases hc <;> simpa using owner_terms ho
  | fresh _ h _ ho => cases hc <;> simp [owner_terms ho, items_terms _ _ _ h]
  | spanDuration _ ho => cases hc <;> simp [owner_terms ho]
  | spanCalendar _ ho => cases hc <;> simp [owner_terms ho]
  | total _ ho => cases hc <;> simp [owner_terms ho]
  | looseTotal => cases hc; rfl
  | looseSum => cases hc; rfl
  | keepSum => rw [composes_keep hc]; rfl
  | keepLeft => rw [composes_keep hc]; rfl
  | keepRight => rw [composes_keep hc]; rfl
  | keepAbsolute => rw [composes_keep hc]; rfl
  | keepRound => rw [composes_keep hc]; rfl
  | keepStep => rw [composes_keep hc]; rfl
  | looseLeft => cases hc; rfl
  | looseRight => cases hc; rfl
  | looseAbsolute => cases hc; rfl
  | looseRound => cases hc; rfl
  | looseStep => cases hc; rfl
  | junction => cases hc; simp [Function.comp_def]
  | list => cases hc; simp [Function.comp_def]
  | choose => cases hc; simp [List.map_flatMap]
  | apply => cases hc; simp [applyParts, Function.comp_def]
  | _ => cases hc; rfl

/-- The body of a list operator is asked for, and is a tree. -/
theorem rule_bodies {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
    {literals : List LiteralUse} {τ : Meaning.Ty} (hr : Rule P S Γ T parts body literals τ)
    {f : ir.tree.Form} {ps : List Meaning.Term} (hc : Composes site f ps T) {b : Nat}
    (hb : bodyOf f = some b) : ∃ h us e, body = some h ∧ site.bodies[b]? = some us ∧
      TreeTerms site us.terms.val [h.term] ∧ ps.head? = some e ∧ e ∈ T.parts ∧
      sizeOf e + sizeOf h.term < sizeOf T := by
  cases hc with
  | each h1 h2 h3 =>
    cases hb
    cases hr <;> exact ⟨_, _, _, rfl, h1, h3, rfl, by simp [Meaning.Term.parts], by simp +arith⟩
  | total _ h1 h3 =>
    cases hb
    cases hr <;> exact ⟨_, _, _, rfl, h1, h3, rfl, by simp [Meaning.Term.parts], by simp +arith⟩
  | totalOwned _ h1 h3 =>
    cases hb
    cases hr
    exact ⟨_, _, _, rfl, h1, h3, rfl, by simp [Meaning.Term.parts], by simp +arith⟩
  | _ => cases hb

/-! ## Scopes at a level -/

theorem at_at (Γ : Meaning.Scope) (L L' : Meaning.Level) : (Γ.at L).at L' = Γ.at L' := by
  unfold Meaning.Scope.at
  cases Γ.reader <;> rfl

theorem at_self {Γ : Meaning.Scope} {r : Meaning.Reader} (h : Γ.reader = some r) :
    Γ.at r.level = Γ := by
  unfold Meaning.Scope.at
  rw [h]
  cases Γ
  cases h
  rfl

theorem at_level {Γ : Meaning.Scope} {r : Meaning.Reader} (h : Γ.reader = some r)
    {L : Meaning.Level} (he : Γ = Γ.at L) : L = r.level := by
  have := congrArg Meaning.Scope.reader he
  rw [h] at this
  simp only [Meaning.Scope.at, h, Option.map_some, Option.some.injEq] at this
  exact (congrArg Meaning.Reader.level this).symm

theorem formed_at {Γ : Meaning.Scope} {L : Meaning.Level} {T : Meaning.Ty} :
    Meaning.WellFormed P (Γ.at L) T ↔ Meaning.WellFormed P Γ T := by
  have origin : ∀ (Γ Γ' : Meaning.Scope) F U o, Γ.definition = Γ'.definition →
      Γ.binders = Γ'.binders → Meaning.OriginIn P Γ F U o → Meaning.OriginIn P Γ' F U o := by
    intro Γ Γ' F U o h1 h2 h
    cases o with
    | none => exact h
    | several => exact h
    | one π ds =>
      refine ⟨?_, h.2⟩
      have hr := h.1
      unfold Meaning.RootIn at hr ⊢
      rw [← h1, ← h2]
      exact hr
  have base : ∀ (Γ Γ' : Meaning.Scope) E, Γ.definition = Γ'.definition →
      Γ.binders = Γ'.binders → Meaning.BaseIn P Γ E → Meaning.BaseIn P Γ' E := by
    intro Γ Γ' E h1 h2 h
    cases E with
    | measure m => exact ⟨h.some, h.units, origin _ _ _ _ _ h1 h2 h.origin⟩
    | range x =>
      cases x with
      | scalar => exact h
      | measure m => exact ⟨h.some, h.units, origin _ _ _ _ _ h1 h2 h.origin⟩
    | row d => exact h1.symm.trans h
    | boolean => trivial
    | scalar => trivial
    | inst => exact h
    | index => exact h
  exact ⟨base _ _ _ rfl rfl, base _ _ _ rfl rfl⟩

theorem fine_at {Γ : Meaning.Scope} {L : Meaning.Level} (h : ScopeFine P K W Γ) :
    ScopeFine P K W (Γ.at L) := ⟨h.definition, h.count, h.binders⟩

/-- A capped scope is fine. -/
theorem fine_cap {Γ : Meaning.Scope} (h : ScopeFine P K W Γ) : ScopeFine P K W (capScope Γ) := by
  refine ⟨h.definition, by simpa [capScope] using h.count, fun T hT => ?_⟩
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT
  rcases h.binders U hU with ⟨E, rfl⟩ | hd
  · exact .inl ⟨_, rfl⟩
  · refine .inr ?_
    have hs := cap_same (K := K) (w := 1) hd.fine (fun E n e => by
      rw [Nat.mul_one]
      exact hd.length E n e)
    suffices h : capVariable U = U by rwa [h]
    cases U with
    | item E => exact hs
    | list E n =>
      simp only [capTy, Meaning.Ty.list.injEq] at hs
      simp only [capVariable, hs.1]

/-! ## Numbers -/

/-- A set of numbers that can be written is written as an ascending list. -/
theorem ascending_of {ds : Finset Nat} {n : Nat} (hn : n ≤ Usize.max) (h : ∀ d ∈ ds, d < n) :
    ∃ v : alloc.vec.Vec Usize, Arranging.Ascending v.val ∧ numbersOf v.val = ds := by
  have hall : ∀ d ∈ ds.sort (· ≤ ·), d < n := fun d hd => h d (by simpa using hd)
  have hlen : ds.card ≤ n := by
    have := Finset.card_le_card (fun d hd => Finset.mem_range.mpr (h d hd) : ds ⊆ Finset.range n)
    simpa using this
  have write : ∀ l : List Nat, (∀ d ∈ l, d < n) → ∃ us : List Usize, us.map (·.val) = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons d l ih =>
      intro hl
      obtain ⟨us, hu⟩ := ih fun x hx => hl x (by simp [hx])
      have hd := hl d (by simp)
      exact ⟨Usize.ofNatCore d (by scalar_tac) :: us, by simp [hu]⟩
  obtain ⟨us, hu⟩ := write _ hall
  have hul : us.length ≤ Usize.max := by
    have := congrArg List.length hu
    simp at this
    omega
  obtain ⟨v, hv⟩ : ∃ v : alloc.vec.Vec Usize, v.val = us :=
    ⟨.from us hul, alloc.vec.Vec.from_val us hul⟩
  refine ⟨v, ?_, ?_⟩
  · have hs : (ds.sort (· ≤ ·)).Pairwise (· < ·) := (ds.sortedLT_sort).pairwise
    rw [← hu, List.pairwise_map] at hs
    rw [Arranging.Ascending, hv]
    exact hs
  · simp [numbersOf, hv, hu]

end Lemma.Proofs.ValidSites
