import Proofs.Answers
import Proofs.Indices
import Proofs.Values

/-! The guarantees about list keys (`CORE.md` 12, theorem 10). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

/-- A part of a key matches its own point. -/
theorem part_contains {x : KeyItem} {part : KeyPart} (hx : PartIs x part) :
    PartMatches (partVal x) (point (partVal x)) := by
  have hr := reaches_own (.cons hx .nil)
  cases hr with
  | cons hr _ =>
    cases hx with
    | boolean => exact hr
    | text => exact hr
    | @end' e _ he => cases he <;> exact hr
    | @range r kind h1 h2 h3 =>
      exact ⟨.eq, compareVals_laws.refl _ h1.point, by simp, hr⟩

/-- A key matches some values. -/
theorem key_contains {key : List KeyItem} {K : List KeyPart} (h : IsKey key K) :
    ∃ vs, KeyMatches (keyVal key) vs := by
  refine ⟨points key, ?_⟩
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (part_contains hx) ih

section

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}

/-- An index that is the value of an entry is one of its type. -/
theorem AnswerOf.index (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {es : List (Usize × List Val)}
    (ho : out e.analysis.outcome = .value (.index es)) : ∃ x T, es = x.entries.val.map entryVal ∧
      IndexIs p answer.frames.val x T := by
  obtain ⟨node, frame, hn, -⟩ := h.isAnswer.ruled e he
  have hty := h.typed he node hn
  cases hv : e.analysis.outcome with
  | Veto r => simp [out, hv] at ho
  | Value v =>
    have hv' := hty v hv
    generalize node.ty = T at hv'
    cases hv' with
    | list => simp [out, hv, val] at ho
    | item _ hi =>
      simp only [out, hv, val, Out.value.injEq] at ho
      generalize T.base = B at hi
      cases hi with
      | index hx => exact ⟨_, _, by simpa [item] using ho.symm, hx⟩
      | measure => simp [item, measureVal] at ho
      | _ => simp [item] at ho

theorem AnswerOf.keys_contain (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {es : List (Usize × List Val)}
    (ho : out e.analysis.outcome = .value (.index es)) {k : Usize × List Val} (hk : k ∈ es) :
    ∃ vs, KeyMatches k.2 vs := by
  obtain ⟨x, T, rfl, hx⟩ := h.index he ho
  obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hk
  exact key_contains (hx.keys entry hm)

theorem AnswerOf.keys_distinct (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {es : List (Usize × List Val)}
    (ho : out e.analysis.outcome = .value (.index es)) {i j : Nat} {a b : Usize × List Val}
    {vs : List Val} (hi : es[i]? = some a) (hj : es[j]? = some b) (ha : KeyMatches a.2 vs)
    (hb : KeyMatches b.2 vs) : i = j := by
  obtain ⟨x, T, rfl, hx⟩ := h.index he ho
  have hd := List.pairwise_iff_getElem.mp hx.distinct
  obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_trichotomy i j with hlt | heq | hlt
  · exact absurd ⟨vs, ha, hb⟩ (hd i j hil hjl hlt)
  · exact heq
  · exact absurd ⟨vs, hb, ha⟩ (hd j i hjl hil hlt)

theorem ordered_lookup (o : Option Ordering) : ordered .Lookup o = none := by cases o <;> rfl

theorem AnswerOf.lookup_finds (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {operands : alloc.vec.Vec Usize} (ht : node.term = .Primitive .Lookup operands) {v : Val}
    (ho : out e.analysis.outcome = .value v) :
    ∃ a rest es vs key row k, operands.val = a :: rest ∧
      (analysisAt answer.entries.val ⟨e.place.frame, a⟩).outcome = .value (.index es) ∧
      List.Forall₂ (fun x w =>
        (analysisAt answer.entries.val ⟨e.place.frame, x⟩).outcome = .value w) rest vs ∧
      (vs.map Specification.base).mapM keyPart = some key ∧ v = .instance row ∧ (row, k) ∈ es ∧
      KeyMatches k key := by
  obtain ⟨node', frame, hn', -, -, reads, -, hrule⟩ := h.isAnswer.ruled e he
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  rw [ht] at hrule
  have hout : (Specification.primitive (analysisAt answer.entries.val) .Lookup
      (operands.val.map (⟨e.place.frame, ·⟩))).outcome = .value v := by
    rw [← hrule.1]
    exact ho
  obtain ⟨ws, hws, hf, -⟩ := strict_value hout
  have happ : applyIndex .Lookup (ws.map Specification.base) = some (.value v) := by
    unfold applyBases at hf
    simp only [reduceCtorEq, or_self, ite_false] at hf
    have hp : Specification.apply .Lookup (ws.map Specification.base) =
        applyIndex .Lookup (ws.map Specification.base) := by
      have h1 : approximates .Lookup (ws.map Specification.base) = none := by
        simp [approximates]
      have h2 : applyDates .Lookup (ws.map Specification.base) = none := by
        unfold applyDates
        split <;> first | rfl | exact ordered_lookup _ | simp_all
      have h3 : applyPlain .Lookup (ws.map Specification.base) = none := by
        unfold applyPlain
        split <;> first | rfl | simp_all
      simp [Specification.apply, h1, h2, h3]
    rw [hp] at hf
    cases hx : applyIndex .Lookup (ws.map Specification.base) with
    | none => rw [hx] at hf; simp at hf
    | some o => rw [hx] at hf; simpa using hf
  cases hos : operands.val with
  | nil =>
    rw [hos] at hws
    cases hws
    simp [applyIndex] at happ
  | cons a rest =>
    rw [hos, List.map_cons] at hws
    cases hws with
    | @cons _ w _ vs hw hvs =>
      cases w with
      | index es =>
        simp only [List.map_cons, Specification.base, applyIndex] at happ
        obtain ⟨key, hkey, hl⟩ := Option.map_eq_some_iff.mp happ
        unfold lookupOut at hl
        split_ifs at hl
        split at hl
        · next found hfound =>
          have hm := List.mem_of_find?_eq_some hfound
          have hmatch := List.find?_some hfound
          refine ⟨a, rest, es, vs, key, found.1, found.2, rfl, hw, ?_, hkey,
            (Out.value.inj hl).symm, hm, by simpa using hmatch⟩
          exact List.forall₂_map_left_iff.mp hvs
        · simp at hl
      | _ => simp [Specification.base, applyIndex] at happ

theorem AnswerOf.index_holds (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    {each : Each} (ht : node.term = .Each each) (hop : each.operator = .Index) {v : Val}
    (ho : out e.analysis.outcome = .value v) :
    ∃ elements ks vs,
      (analysisAt answer.entries.val ⟨e.place.frame, each.list⟩).outcome = .value (.list elements) ∧
      AreElements answer.frames.val ks e.place each.scope elements ∧
      List.Forall₂ (fun k w =>
        (analysisAt answer.entries.val ⟨k, each.body⟩).outcome = .value w) ks vs ∧
      v = .index (vs.flatMap entriesOf) := by
  obtain ⟨node', frame, hn', -, -, reads, -, hrule⟩ := h.isAnswer.ruled e he
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  rw [ht] at hrule
  have hrd : (reading e.analysis).outcome = .value v := ho
  obtain ⟨obj, hobj⟩ : ∃ obj, (analysisAt answer.entries.val
      ⟨e.place.frame, each.list⟩).outcome = obj := ⟨_, rfl⟩
  simp only [Rule, EachRule] at hrule
  split at hrule
  · next elements hel =>
    obtain ⟨ks, hks, ha, -⟩ := hrule
    rw [ha, Provenance.dependent_outcome] at hrd
    simp only [eachOf, hop] at hrd
    obtain ⟨vs, hvs, hf, -⟩ := strict_value hrd
    refine ⟨elements, ks, vs, hel, hks, List.forall₂_map_left_iff.mp hvs, ?_⟩
    unfold indexOut at hf
    simp only at hf
    split_ifs at hf
    exact (Out.value.inj hf).symm
  · next hne =>
    obtain ⟨ha, -⟩ := hrule
    rw [ha] at hrd
    -- the list has a value, so it is a list
    exfalso
    have hlist := (premises_term h.premises hn).2.2.2
    simp only [Typed, ht] at hlist
    obtain ⟨list, hl, hlne, -⟩ := hlist
    cases hfind : answer.entries.val.find? (fun x => x.place = ⟨e.place.frame, each.list⟩) with
    | none => simp [analysisAt, hfind, fixed] at hrd
    | some x =>
      have hx := List.mem_of_find?_eq_some hfind
      have hxp : x.place = ⟨e.place.frame, each.list⟩ := by simpa using List.find?_some hfind
      have hxr : analysisAt answer.entries.val ⟨e.place.frame, each.list⟩ = reading x.analysis := by
        rw [← hxp]
        exact Provenance.analysisAt_entry h.isAnswer.once hx
      rw [hxr] at hrd hne
      have hty := h.typed hx list (by rw [hxp]; exact hl)
      cases hv : x.analysis.outcome with
      | Veto r => simp [reading, out, hv] at hrd
      | Value w =>
        cases hty w hv with
        | item hnone _ => exact hlne hnone
        | @list es _ _ _ _ => exact hne (es.val.map element) (by simp [reading, out, hv, val])

end

end Lemma.Proofs
