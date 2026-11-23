import LemmaVerified.Strict
import LemmaVerified.Choice
import LemmaVerified.Planning

/-! Evaluation (`core/src/evaluation.rs`): the rule of a place, the machine, and `EvalLaw`. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning evaluation Rules

/-- The keys of a program. -/
noncomputable def allKeys (p : Program) : Universe :=
  open Classical in
  ((List.range p.parameters.val.length).toFinset.image
    (fun n => (⟨0#usize, if h : n < p.parameters.val.length then
      (exists_index p.parameters h).choose else 0#usize⟩ : Key)))

theorem allKeys_card (p : Program) : (allKeys p).card ≤ Usize.max := by
  unfold allKeys
  refine le_trans Finset.card_image_le ?_
  rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  exact p.parameters.property

theorem mem_allKeys {p : Program} {x : Usize} (h : x.val < p.parameters.val.length) :
    (⟨0#usize, x⟩ : Key) ∈ allKeys p := by
  unfold allKeys
  rw [Finset.mem_image]
  refine ⟨x.val, by simpa using h, ?_⟩
  rw [dite_eq_left h]
  have := (exists_index p.parameters h).choose_spec
  congr 1
  scalar_tac

/-- What is known of the program and the request. -/
structure Setting (p : Program) (request : Request) : Prop where
  size : Sized p
  typed : ∀ e : Usize, e.val < p.terms.val.length → Typed p e
  accepted : Accepted p request

/-- The state a rule is suspended in, and goes on from. -/
def StateOk (U : Universe) (es : List Entry) (term : Term) : State → Prop
  | .Start => True
  | .Strict o => ∃ op terms ops, term = .Primitive op terms ∧
      StrictAt U es (terms.val.map (⟨0#usize, ·⟩)) o ops
  | .Choice c => ∃ d bs, term = .Choose d bs ∧ c.«end» = none ∧
      ChoiceAt U es (branchPlaces bs.val) ⟨0#usize, d⟩ c

theorem StateOk.extend {U : Universe} {es : List Entry} {term : Term} {s : State} (e : Entry)
    (h : StateOk U es term s) : StateOk U (es ++ [e]) term s := by
  cases s with
  | Start => trivial
  | Strict o => obtain ⟨op, ts, ops, rfl, h⟩ := h; exact ⟨op, ts, ops, rfl, h.extend e⟩
  | Choice c => obtain ⟨d, bs, rfl, h1, h2⟩ := h; exact ⟨d, bs, rfl, h1, h2.extend e⟩

/-- What the rule of a place does next. -/
def StepOk (p : Program) (request : Request) (t : Table) (e : Usize) (term : Term) :
    Step → Prop
  | .Need pl s => pl.frame = 0#usize ∧ pl.term.val < e.val ∧
      t.slots.val[pl.term.val]? = some none ∧ StateOk (allKeys p) t.entries.val term s
  | .Done c => Wf (allKeys p) c.analysis ∧
      Ruled request t.entries.val 0#usize (reading c.analysis) c.reads.val term

theorem zip_take {α β : Type} (l : List α) (m : List β) {n : Nat} (h : m.length = n) :
    (l.take n).zip m = l.zip m := by
  subst h
  induction l generalizing m with
  | nil => simp
  | cons a l ih => cases m with
    | nil => simp
    | cons b m => simp [ih]

variable {p : Program} {request : Request} {t : Table} {e : Usize}

theorem primitive_spec (hs : Setting p request) (hok : TableIs p request (allKeys p) t)
    {op : Operator} {terms : alloc.vec.Vec Usize}
    (ht : p.terms.val[e.val]? = some (.Primitive op terms)) (o : Operands) {ops : List Reading}
    (h : StrictAt (allKeys p) t.entries.val (terms.val.map (⟨0#usize, ·⟩)) o ops) :
    evaluation.primitive t 0#usize op (alloc.vec.Vec.deref terms) o ⦃ r =>
      StepOk p request t e (.Primitive op terms) r ⦄ := by
  unfold evaluation.primitive
  have he : e.val < p.terms.val.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨T, hT⟩ := hs.typed e he
  obtain ⟨hscope, ts, hts, hrow⟩ := (hasType_primitive ht).mp hT
  have hro := read_operands_spec (allKeys_card p) hok (alloc.vec.Vec.deref terms) o
    (ps := terms.val.map (⟨0#usize, ·⟩)) (by simp) (by
      intro a ha
      rw [deref_val] at ha
      have := hscope a ha
      omega) h
  step with hro as ⟨w, hwalk⟩
  obtain ⟨ops', hw, hn⟩ := hwalk
  cases hneed : w.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨hm, hsl⟩ := hn
    rw [List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    simp only [spec_ok]
    exact ⟨rfl, hscope a ha, hsl, op, terms, ops', rfl, hw⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    have hread : strictRead ops' = ops' := by
      have := strictRead_prefix (rest := []) hw.first (.inl rfl)
      simpa using this
    have hlen : ops'.length = ts.length ∨ ∃ a ∈ ops', a.Definitive := by
      rcases hn with hn | hn
      · left; rw [hn, List.length_map, hts.length_eq]
      · exact .inr hn
    have hsa := strict_analysis_spec op hw.stricts (n := ts.length)
      (fun ts' T' hr => by cases hr; cases hrow; rfl) hlen hread
    step with hsa as ⟨a, haw, har⟩
    refine ⟨haw, _, hw.reads, fun α hα => ?_⟩
    have hag := hw.agree α hα
    have hsplit : (terms.val.map (⟨0#usize, ·⟩) : List Place).map α =
        ops' ++ ((terms.val.map (⟨0#usize, ·⟩) : List Place).drop ops'.length).map α := by
      conv_lhs => rw [← List.take_append_drop ops'.length
        (terms.val.map (⟨0#usize, ·⟩) : List Place)]
      rw [List.map_append, hag]
    have hall : strictRead ((terms.val.map (⟨0#usize, ·⟩) : List Place).map α) = ops' := by
      rw [hsplit]
      apply strictRead_prefix hw.first
      rcases hn with hn | hn
      · left; rw [hn, List.drop_length, List.map_nil]
      · exact .inr hn
    simp only [Rule]
    refine ⟨?_, ?_⟩
    · rw [har, Rules.primitive, strict, strict, hall, hread]
    · simp only [primitiveReads, hall]
      exact zip_take _ _ (strictDemand_length ops')

theorem choose_spec (hs : Setting p request) (hok : TableIs p request (allKeys p) t)
    {d : Usize} {bs : alloc.vec.Vec Branch}
    (ht : p.terms.val[e.val]? = some (.Choose d bs)) (c : Choosing)
    (h : ChoiceAt (allKeys p) t.entries.val (branchPlaces bs.val) ⟨0#usize, d⟩ c)
    (hopen : c.«end» = none) :
    evaluation.choose t 0#usize d (alloc.vec.Vec.deref bs) c ⦃ r =>
      StepOk p request t e (.Choose d bs) r ⦄ := by
  unfold evaluation.choose
  have he : e.val < p.terms.val.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨T, hT⟩ := hs.typed e he
  have hscope := ((hasType_choose ht).mp hT).1
  have hd : d.val < e.val := hscope d (by simp [parts])
  have hb : ∀ b ∈ bs.val, b.condition.val < e.val ∧ b.body.val < e.val := by
    intro b hb
    constructor
    · apply hscope
      simp only [parts, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl ⟨b, hb, .inl rfl⟩
    · apply hscope
      simp only [parts, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl ⟨b, hb, .inr (.inl rfl)⟩
  have hplaces : ∀ b ∈ branchPlaces bs.val, (b.1.frame = 0#usize ∧ b.1.term.val < e.val) ∧
      (b.2.frame = 0#usize ∧ b.2.term.val < e.val) := by
    intro b hbm
    simp only [branchPlaces, List.mem_reverse, List.mem_map] at hbm
    obtain ⟨b', hb', rfl⟩ := hbm
    exact ⟨⟨rfl, (hb b' hb').1⟩, rfl, (hb b' hb').2⟩
  have hat : AtBranches p request (allKeys p) t
      (branchPlaces (alloc.vec.Vec.deref bs).val) ⟨0#usize, d⟩ c := by
    rw [deref_val]
    refine ⟨hok, h, hopen, ?_, ?_, rfl, by simp only; omega⟩
    · rw [branchPlaces_length]
      exact hs.size.widths _ (List.mem_of_getElem? ht)
    · intro b hbm
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hplaces b hbm
      exact ⟨⟨h1, by omega⟩, h3, by omega⟩
  have hrb := read_branches_spec _ _ hat
  step with hrb as ⟨s, hscan⟩
  rw [deref_val] at hscan
  obtain ⟨hc, hn⟩ := hscan
  cases hneed : s.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    simp only [spec_ok]
    have hpl : pl.frame = 0#usize ∧ pl.term.val < e.val := by
      rcases h3 with rfl | ⟨b, hbm, rfl | rfl⟩
      · exact ⟨rfl, hd⟩
      · exact (hplaces b hbm).1
      · exact (hplaces b hbm).2
    exact ⟨hpl.1, hpl.2, h2, d, bs, rfl, h1, hc⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    cases hend : s.choosing.«end» with
    | none => exact absurd hend hn
    | some a =>
      simp only
      have hf := fold_branches_spec (allKeys_card p) hok (alloc.vec.Vec.deref s.choosing.unsettled)
        a (hc.wf a hend) (by rw [deref_val]; exact hc.scope)
      step with hf as ⟨r, hr, hre⟩
      obtain ⟨places, hrd, hpl⟩ := hc.reads
      refine ⟨hr, places, hrd, fun α hα => ?_⟩
      simp only [Rule]
      have hv := hc.value α hα
      have hp := hpl α hα
      rw [hend] at hv hp
      refine ⟨?_, ?_⟩
      · rw [hre, deref_val, ← hv]; rfl
      · rw [List.append_nil] at hp
        exact hp.symm

theorem parameter_spec (hs : Setting p request) {x : Usize}
    (hx : x.val < p.parameters.val.length) :
    evaluation.parameter request 0#usize x ⦃ a => Wf (allKeys p) a ∧
      reading a = Rules.parameter request ⟨0#usize, x⟩ ⦄ := by
  unfold evaluation.parameter
  have hl := hs.accepted.length
  step as ⟨o, ho⟩
  have ho' : request.values.val[x.val]? = some o := by
    rw [List.getElem?_eq_getElem (by omega), ho]
  cases o with
  | none =>
    have hu := unprovided_spec (allKeys p) ⟨0#usize, x⟩ (mem_allKeys hx)
    simp only
    step with hu as ⟨a, ha, haw⟩
    refine ⟨haw, ?_⟩
    rw [ha, Rules.parameter, ho']
  | some g =>
    obtain ⟨b⟩ := g
    simp only [evaluation.given]
    have hu := settled_spec (allKeys p) (.Boolean b)
    step with hu as ⟨a, ha, haw⟩
    refine ⟨haw, ?_⟩
    rw [ha, Rules.parameter, ho']
    rfl

theorem alone_spec {a : Analysis} {term : Term} (hw : Wf (allKeys p) a)
    (hr : ∀ α, Rule request α 0#usize (reading a) [] term) :
    evaluation.alone a ⦃ r => StepOk p request t e term r ⦄ := by
  unfold evaluation.alone
  simp only [spec_ok]
  refine ⟨hw, [], by simpa using Reads.nil _, fun α _ => hr α⟩

theorem step_spec (hs : Setting p request) (hok : TableIs p request (allKeys p) t)
    {term : Term} (ht : p.terms.val[e.val]? = some term) (s : State)
    (h : StateOk (allKeys p) t.entries.val term s) :
    evaluation.step request t term 0#usize s ⦃ r => StepOk p request t e term r ⦄ := by
  unfold evaluation.step
  have he : e.val < p.terms.val.length := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨T, hT⟩ := hs.typed e he
  cases term with
  | Boolean b =>
    simp only
    have hu := settled_spec (allKeys p) (.Boolean b)
    step with hu as ⟨a, ha, haw⟩
    exact alone_spec haw fun α => ⟨ha, rfl⟩
  | Parameter x =>
    simp only
    obtain ⟨d, hd, -⟩ := (hasType_parameter ht).mp hT
    have hu := parameter_spec hs (List.getElem?_eq_some_iff.mp hd).1
    step with hu as ⟨a, haw, ha⟩
    exact alone_spec haw fun α => ⟨ha, rfl⟩
  | Primitive op terms =>
    cases s with
    | Start =>
      simp only
      have hu := no_operands_spec (allKeys p) t.entries.val (terms.val.map (⟨0#usize, ·⟩))
      step with hu as ⟨o, ho⟩
      exact primitive_spec hs hok ht o ho
    | Strict o =>
      obtain ⟨op', terms', ops, heq, ho⟩ := h
      injection heq with h1 h2
      subst h1 h2
      exact primitive_spec hs hok ht o ho
    | Choice c => obtain ⟨_, _, heq, _⟩ := h; simp at heq
  | Choose d bs =>
    cases s with
    | Start =>
      simp only
      have hu := no_branches_spec (allKeys p) t.entries.val (branchPlaces bs.val) ⟨0#usize, d⟩
      step with hu as ⟨c, hc, hce⟩
      exact choose_spec hs hok ht c hc hce
    | Strict o => obtain ⟨_, _, _, heq, _⟩ := h; simp at heq
    | Choice c =>
      obtain ⟨d', bs', heq, hce, hc⟩ := h
      injection heq with h1 h2
      subst h1 h2
      exact choose_spec hs hok ht c hc hce
  | Veto k m =>
    cases k with
    | User =>
      simp only [evaluation.veto]
      have hu := fixed_spec (allKeys p) (.User m) (by intro ks hk; simp at hk)
      step with hu as ⟨a, ha, haw⟩
      exact alone_spec haw fun α => ⟨ha, rfl⟩
    | Computation =>
      simp only [evaluation.veto]
      have hu := fixed_spec (allKeys p) (.Computation (.Program m)) (by intro ks hk; simp at hk)
      step with hu as ⟨a, ha, haw⟩
      exact alone_spec haw fun α => ⟨ha, rfl⟩

/-! ## The machine -/

/-- A task that is begun and not ended. -/
structure TaskOk (p : Program) (t : Table) (k : Task) : Prop where
  frame : k.place.frame = 0#usize
  absent : t.slots.val[k.place.term.val]? = some none
  state : ∃ term, p.terms.val[k.place.term.val]? = some term ∧
    StateOk (allKeys p) t.entries.val term k.state

/-- The tasks of a running machine: each is of a term before the one it was begun by. -/
structure TasksOk (p : Program) (t : Table) (root : Place) (ks : List Task) : Prop where
  each : ∀ k ∈ ks, TaskOk p t k
  descending : ks.Pairwise (fun a b => b.place.term.val < a.place.term.val)
  root : ks.head?.map (·.place) = some root

/-- The places with entries and the places being evaluated are different terms. -/
theorem room {p : Program} {request : Request} {t : Table} {ks : List Task}
    (hok : TableIs p request (allKeys p) t) (heach : ∀ k ∈ ks, TaskOk p t k)
    (hdesc : ks.Pairwise (fun a b => b.place.term.val < a.place.term.val)) :
    t.entries.val.length + ks.length ≤ p.terms.val.length := by
  have hnd : (t.entries.val.map (·.place.term.val) ++ ks.map (·.place.term.val)).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_iff_injective_get]
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [List.length_map] at hi hj
      simp only [List.get_eq_getElem, List.getElem_map] at hij
      have hp : (t.entries.val[i]).place = (t.entries.val[j]).place := by
        have h1 := hok.frame _ (List.getElem_mem hi)
        have h2 := hok.frame _ (List.getElem_mem hj)
        revert h1 h2 hij
        generalize (t.entries.val[i]).place = a
        generalize (t.entries.val[j]).place = b
        obtain ⟨f, n⟩ := a
        obtain ⟨f', n'⟩ := b
        simp only
        rintro hn rfl rfl
        rw [show n = n' by scalar_tac]
      simpa using hok.unique (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hp
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact hdesc.imp (fun hab => by omega)
    · rintro a ha b hb rfl
      rw [List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨k, hk, hkx⟩ := hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨u, -, hu⟩ := hok.slot i _ (List.getElem?_eq_getElem hi)
      have := (heach k hk).absent
      rw [hkx, hu] at this
      simp at this
  have hsub : (t.entries.val.map (·.place.term.val) ++ ks.map (·.place.term.val)) ⊆
      List.range p.terms.val.length := by
    intro a ha
    rw [List.mem_range]
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact hok.scope x hx
    · rw [List.mem_map] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      obtain ⟨term, ht, -⟩ := (heach k hk).state
      exact (List.getElem?_eq_some_iff.mp ht).1
  have := (hnd.subperm hsub).length_le
  simpa using this

/-- The machine, with its tasks. -/
def tasks (m : Machine) : List Task := m.suspended.val.take m.depth.val ++ [m.current]

structure MachineOk (p : Program) (request : Request) (root : Place) (m : Machine) : Prop where
  table : TableIs p request (allKeys p) m.table
  depth : m.depth.val ≤ m.suspended.val.length
  running : m.running = true → TasksOk p m.table root (tasks m)
  done : m.running = false → (m.table.entries.val.getLast?).map (·.place) = some root

@[step]
theorem start_spec (pl : Place) : evaluation.start pl ⦃ k => k.place = pl ∧ k.state = .Start ⦄ := by
  unfold evaluation.start
  simp

theorem suspend_spec (sus : alloc.vec.Vec Task) (depth : Usize) (k : Task)
    (h : depth.val ≤ sus.val.length) (hroom : depth.val < Usize.max) :
    evaluation.suspend sus depth k ⦃ r => r.val.take (depth.val + 1) =
      sus.val.take depth.val ++ [k] ∧ depth.val + 1 ≤ r.val.length ⦄ := by
  unfold evaluation.suspend
  simp only
  split_ifs with hc
  · have hc' : depth.val < sus.val.length := by scalar_tac
    step as ⟨_, back, h1, h2⟩
    simp only [h2, alloc.vec.Vec.set_val_eq, List.length_set]
    refine ⟨?_, by omega⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hc')]
    simp [List.take_set_of_le]
  · have hc' : depth.val = sus.val.length := by scalar_tac
    have : sus.length < Usize.max := by scalar_tac
    step as ⟨r, hr⟩
    rw [hr, hc']
    simp

/-- An entry more. -/
theorem TableOk.push {U : Universe} {es : List Entry} {sl : List (Option Usize)}
    (hok : TableOk p request U es sl) {pl : Place} (hf : pl.frame = 0#usize)
    (ha : sl[pl.term.val]? = some none) {term : Term}
    (ht : p.terms.val[pl.term.val]? = some term) {c : Conclusion} (hw : Wf U c.analysis)
    (hr : Ruled request es 0#usize (reading c.analysis) c.reads.val term) {u : Usize}
    (hu : u.val = es.length) :
    TableOk p request U (es ++ [⟨pl, c.analysis, c.reads⟩]) (sl.set pl.term.val (some u)) where
  length := by rw [List.length_set]; exact hok.length
  frame e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.frame e he
    · rw [List.mem_singleton.mp he]; exact hf
  scope e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.scope e he
    · rw [List.mem_singleton.mp he]; exact (List.getElem?_eq_some_iff.mp ht).1
  slot i e hi := by
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [List.getElem?_append_left hl] at hi
      obtain ⟨v, hv, hs⟩ := hok.slot i e hi
      refine ⟨v, hv, ?_⟩
      rw [List.getElem?_set_ne, hs]
      intro heq
      rw [heq, hs] at ha
      simp at ha
    · rw [List.getElem?_append_right hl] at hi
      have h0 : i - es.length = 0 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        simp at hi
      rw [h0] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨u, by omega, ?_⟩
      rw [List.getElem?_set_self]
      exact (List.getElem?_eq_some_iff.mp ha).1
  entry n v hv := by
    by_cases hn : n = pl.term.val
    · subst hn
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ha).1] at hv
      simp only [Option.some.injEq] at hv
      subst hv
      exact ⟨_, by rw [hu, List.getElem?_concat_length], rfl⟩
    · rw [List.getElem?_set_ne (fun h => hn h.symm)] at hv
      obtain ⟨e, he, hp⟩ := hok.entry n v hv
      refine ⟨e, ?_, hp⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1, he]
  wf e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.wf e he
    · rw [List.mem_singleton.mp he]; exact hw
  before i e hi r hr' := by
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rw [List.getElem?_append_left hl] at hi
      exact hok.before i e hi r hr'
    · rw [List.getElem?_append_right hl] at hi
      have hm := List.mem_of_getElem? hi
      rw [List.mem_singleton] at hm
      subst hm
      obtain ⟨places, hrd, -⟩ := hr
      exact lt_of_lt_of_le (hrd.scope r hr') hl
  ruled e he := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨t', h1, h2⟩ := hok.ruled e he
      exact ⟨t', h1, h2.extend _⟩
    · rw [List.mem_singleton.mp he]
      refine ⟨term, ht, ?_⟩
      simp only [hf]
      exact hr.extend _

theorem end_spec (hs : Setting p request) (hok : TableIs p request (allKeys p) t) {pl : Place}
    (hf : pl.frame = 0#usize) (ha : t.slots.val[pl.term.val]? = some none) {term : Term}
    (ht : p.terms.val[pl.term.val]? = some term) {c : Conclusion}
    (hw : Wf (allKeys p) c.analysis)
    (hr : Ruled request t.entries.val 0#usize (reading c.analysis) c.reads.val term)
    (hlt : t.entries.val.length < p.terms.val.length) :
    evaluation.end t pl c ⦃ r => TableIs p request (allKeys p) r ∧
      r.entries.val = t.entries.val ++ [⟨pl, c.analysis, c.reads⟩] ∧
      ∀ n, n ≠ pl.term.val → r.slots.val[n]? = t.slots.val[n]? ⦄ := by
  unfold evaluation.end
  have hsz := hs.size.terms
  have hpt : pl.term.val < t.slots.val.length := (List.getElem?_eq_some_iff.mp ha).1
  step as ⟨_, back, h1, h2⟩
  have : t.entries.length < Usize.max := by scalar_tac
  step as ⟨v, hv⟩
  have hpush := hok.push hf ha ht hw hr (u := alloc.vec.Vec.len t.entries) (by simp)
  refine ⟨?_, hv, fun n hn => ?_⟩
  · unfold TableIs
    simp only [hv, h2, alloc.vec.Vec.set_val_eq]
    exact hpush
  · simp only [h2, alloc.vec.Vec.set_val_eq]
    rw [List.getElem?_set_ne (fun h => hn h.symm)]

theorem TaskOk.extend {t' : Table} {k : Task} {e : Entry} (h : TaskOk p t k)
    (he : t'.entries.val = t.entries.val ++ [e])
    (hsl : t'.slots.val[k.place.term.val]? = t.slots.val[k.place.term.val]?) : TaskOk p t' k where
  frame := h.frame
  absent := by rw [hsl]; exact h.absent
  state := by
    obtain ⟨term, ht, hst⟩ := h.state
    exact ⟨term, ht, by rw [he]; exact hst.extend e⟩

/-- How much the machine still has to do. -/
def work (p : Program) (m : Machine) : Nat :=
  2 * (p.terms.val.length - m.table.entries.val.length) - m.depth.val

variable {root : Place} {m : Machine}

theorem descend_spec (hs : Setting p request) (hm : MachineOk p request root m)
    (hrun : m.running = true) (bound : Usize) (hb : bound.val = p.terms.val.length)
    (k : Task) (pl : Place) (hk : k.place = m.current.place) (hpf : pl.frame = 0#usize)
    (hpl : pl.term.val < m.current.place.term.val)
    (hab : m.table.slots.val[pl.term.val]? = some none)
    (hst : ∃ term, p.terms.val[k.place.term.val]? = some term ∧
      StateOk (allKeys p) m.table.entries.val term k.state) (c' : Task) :
    evaluation.descend bound { m with current := c' } k pl ⦃ r => MachineOk p request root r ∧
      work p r < work p m ∧ m.table.entries.val <+: r.table.entries.val ⦄ := by
  have hsz := hs.size.terms
  have hts := hm.running hrun
  have hd := hm.depth
  have hlen : (tasks m).length = m.depth.val + 1 := by
    simp only [tasks, List.length_append, List.length_singleton, List.length_take]; omega
  have hcur : m.current ∈ tasks m := by simp [tasks]
  have hcok := hts.each _ hcur
  have hpt : pl.term.val < p.terms.val.length := by
    have := (List.getElem?_eq_some_iff.mp hab).1
    rw [hm.table.length] at this
    exact this
  -- the task that is suspended
  have hkok : TaskOk p m.table k :=
    ⟨by rw [hk]; exact hcok.frame, by rw [hk]; exact hcok.absent, hst⟩
  have hnew : ∀ k' : Task, k'.place = pl → k'.state = .Start → TaskOk p m.table k' := by
    intro k' h1 h2
    refine ⟨by rw [h1]; exact hpf, by rw [h1]; exact hab, p.terms.val[pl.term.val], ?_, ?_⟩
    · rw [h1]; exact List.getElem?_eq_getElem hpt
    · rw [h2]; trivial
  have hks : ∀ k' : Task, k'.place = pl → k'.state = .Start →
      TasksOk p m.table root (m.suspended.val.take m.depth.val ++ [k] ++ [k']) := by
    intro k' h1 h2
    have hdesc := hts.descending
    simp only [tasks] at hdesc
    rw [List.pairwise_append] at hdesc
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | rfl
      · exact hts.each x (by simp [tasks, hx])
      · exact hkok
      · exact hnew _ h1 h2
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hdesc.1, by simp, ?_⟩, by simp, ?_⟩
      · intro x hx y hy
        rw [List.mem_singleton] at hy
        subst hy
        rw [hk]
        exact hdesc.2.2 x hx _ (by simp)
      · intro x hx y hy
        rw [List.mem_singleton] at hy
        subst hy
        rw [h1]
        rcases List.mem_append.mp hx with hx | hx
        · have := hdesc.2.2 x hx m.current (by simp)
          omega
        · rw [List.mem_singleton.mp hx, hk]; exact hpl
    · have hr := hts.root
      simp only [tasks] at hr
      cases hl : m.suspended.val.take m.depth.val with
      | nil => rw [hl] at hr; simpa [hk] using hr
      | cons a l => rw [hl] at hr; simpa using hr
  have hks0 := hks (⟨pl, .Start⟩ : evaluation.Task) rfl rfl
  have hr2 := room (t := m.table) hm.table hks0.each hks0.descending
  have hl2 : (m.suspended.val.take m.depth.val ++ [k] ++ [(⟨pl, .Start⟩ : evaluation.Task)]).length =
      m.depth.val + 2 := by
    simp only [List.length_append, List.length_singleton, List.length_take]; omega
  rw [hl2] at hr2
  unfold evaluation.descend
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step
  have hsus := suspend_spec m.suspended m.depth k hd (by scalar_tac)
  step with hsus as ⟨v, hv, hvl⟩
  step as ⟨i3, hi3⟩
  step as ⟨k', hk1, hk2⟩
  refine ⟨⟨hm.table, by simp only [hi3]; exact hvl, fun _ => ?_, by simp⟩, ?_⟩
  · simp only [tasks, hi3, hv]
    exact hks k' hk1 hk2
  · refine ⟨?_, List.prefix_refl _⟩
    simp only [work, hi3]
    omega

theorem ascend_spec (hs : Setting p request) (hm : MachineOk p request root m)
    (hrun : m.running = true) {term : Term}
    (ht : p.terms.val[m.current.place.term.val]? = some term) {c : Conclusion}
    (hw : Wf (allKeys p) c.analysis)
    (hr : Ruled request m.table.entries.val 0#usize (reading c.analysis) c.reads.val term)
    (c' : Task) :
    evaluation.ascend { m with current := c' } m.current.place c ⦃ r =>
      MachineOk p request root r ∧ work p r < work p m ∧
        m.table.entries.val <+: r.table.entries.val ⦄ := by
  have hsz := hs.size.terms
  have hts := hm.running hrun
  have hd := hm.depth
  have hlen : (tasks m).length = m.depth.val + 1 := by
    simp only [tasks, List.length_append, List.length_singleton, List.length_take]; omega
  have hcur : m.current ∈ tasks m := by simp [tasks]
  have hcok := hts.each _ hcur
  have hroom := room hm.table hts.each hts.descending
  rw [hlen] at hroom
  have hdesc := hts.descending
  simp only [tasks] at hdesc
  rw [List.pairwise_append] at hdesc
  unfold evaluation.ascend
  have hend := end_spec hs hm.table hcok.frame hcok.absent ht hw hr (by omega)
  step with hend as ⟨t', ht', hes, hsl⟩
  have hentries : t'.entries.val.length = m.table.entries.val.length + 1 := by rw [hes]; simp
  split_ifs with hd0
  · simp only [spec_ok]
    have hd0' : m.depth.val = 0 := by scalar_tac
    refine ⟨⟨ht', hd, by simp, fun _ => ?_⟩, ?_⟩
    · have hroot := hts.root
      simp only [tasks, hd0', List.take_zero, List.nil_append] at hroot
      simp only [hes, List.getLast?_concat]
      simpa using hroot
    · refine ⟨?_, by simp only [hes]; exact List.prefix_append _ _⟩
      simp only [work, hentries]
      omega
  · have hd1 : 0 < m.depth.val := by scalar_tac
    step as ⟨i, hi⟩
    have hi' : i.val < m.suspended.val.length := by omega
    step as ⟨k, back, h1, h2⟩
    step as ⟨k2, hk2⟩
    have hsplit : m.suspended.val.take m.depth.val =
        m.suspended.val.take i.val ++ [m.suspended.val[i.val]] := by
      rw [show m.depth.val = i.val + 1 by omega, List.take_succ_eq_append_getElem hi']
    refine ⟨⟨ht', ?_, fun _ => ?_, ?_⟩, ?_⟩
    · simp only [h2, alloc.vec.Vec.set_val_eq, List.length_set]; omega
    · have hks : tasks ⟨t', back k2, i, k, m.running⟩ = m.suspended.val.take m.depth.val := by
        simp only [tasks, h2, alloc.vec.Vec.set_val_eq, hsplit, h1]
        rw [List.take_set_of_le (le_refl _)]
      rw [hks]
      refine ⟨fun x hx => ?_, hdesc.1, ?_⟩
      · refine (hts.each x (by simp [tasks, hx])).extend hes ?_
        apply hsl
        have := hdesc.2.2 x hx m.current (by simp)
        omega
      · have hroot := hts.root
        simp only [tasks] at hroot
        rw [hsplit] at hroot ⊢
        cases hl : m.suspended.val.take i.val with
        | nil => rw [hl] at hroot; simpa using hroot
        | cons a l => rw [hl] at hroot; simpa using hroot
    · simp [hrun]
    · refine ⟨?_, by simp only [hes]; exact List.prefix_append _ _⟩
      simp only [work, hentries]
      omega

/-- The plan is of an accepted program and the request. -/
structure Planned (plan : Plan) (request : Request) : Prop where
  setting : Setting plan.program request
  bound : plan.bound.val = plan.program.terms.val.length

variable {plan : Plan}

theorem advance_spec (hp : Planned plan request) (hm : MachineOk plan.program request root m)
    (hrun : m.running = true) :
    evaluation.advance plan request m ⦃ r => MachineOk plan.program request root r ∧
      work plan.program r < work plan.program m ∧
        m.table.entries.val <+: r.table.entries.val ⦄ := by
  have hts := hm.running hrun
  have hcur : m.current ∈ tasks m := by simp [tasks]
  have hcok := hts.each _ hcur
  obtain ⟨term, ht, hst⟩ := hcok.state
  have hlt := (List.getElem?_eq_some_iff.mp ht).1
  unfold evaluation.advance
  step as ⟨term', hterm⟩
  have hte : term' = term := by
    rw [List.getElem?_eq_getElem hlt] at ht
    rw [hterm]; exact Option.some.inj ht
  subst hte
  step as ⟨idle, hidle⟩
  rw [hcok.frame]
  have hst' := step_spec hp.setting hm.table ht m.current.state hst
  step with hst' as ⟨next, hnext⟩
  cases next with
  | Need pl s =>
    obtain ⟨h1, h2, h3, h4⟩ := hnext
    exact descend_spec hp.setting hm hrun plan.bound hp.bound ⟨m.current.place, s⟩ pl rfl h1 h2
      h3 ⟨term', ht, h4⟩ idle
  | Done c =>
    obtain ⟨h1, h2⟩ := hnext
    exact ascend_spec hp.setting hm hrun ht h1 h2 idle

/-- Evaluating a place that has no entry gives it the last one. -/
theorem run_spec (hp : Planned plan request)
    (hok : TableIs plan.program request (allKeys plan.program) t) (pl : Place)
    (hf : pl.frame = 0#usize) (hab : t.slots.val[pl.term.val]? = some none) :
    evaluation.run plan request t pl ⦃ r =>
      TableIs plan.program request (allKeys plan.program) r ∧
        (r.entries.val.getLast?).map (·.place) = some pl ∧
        t.entries.val <+: r.entries.val ⦄ := by
  unfold evaluation.run
  step as ⟨k, hk1, hk2⟩
  unfold evaluation.run_loop
  apply loop.spec_decr_nat (measure := fun (m : Machine) => work plan.program m)
    (inv := fun m => MachineOk plan.program request pl m ∧
      t.entries.val <+: m.table.entries.val)
  · rintro m ⟨hm, hpre⟩
    unfold evaluation.run_loop.body
    split_ifs with hrun
    · have ha := advance_spec hp hm hrun
      step with ha as ⟨m', hm', hw, hpre'⟩
      exact ⟨hm', hpre.trans hpre', hw⟩
    · simp only [spec_ok]
      exact ⟨hm.table, hm.done (by simpa using hrun), hpre⟩
  · have hpt : pl.term.val < plan.program.terms.val.length := by
      have := (List.getElem?_eq_some_iff.mp hab).1
      rw [hok.length] at this
      exact this
    refine ⟨⟨hok, by simp, fun _ => ⟨?_, by simp [tasks], by simp [tasks, hk1]⟩, by simp⟩,
      List.prefix_refl _⟩
    intro x hx
    simp only [tasks, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · simp at hx
    · exact ⟨by rw [hk1]; exact hf, by rw [hk1]; exact hab, _,
        by rw [hk1]; exact List.getElem?_eq_getElem hpt, by rw [hk2]; trivial⟩

theorem evaluate_spec (hp : Planned plan request)
    (hok : TableIs plan.program request (allKeys plan.program) t) (pl : Place)
    (hf : pl.frame = 0#usize) (hlt : pl.term.val < plan.program.terms.val.length) :
    evaluation.evaluate plan request t pl ⦃ r =>
      TableIs plan.program request (allKeys plan.program) r.table ∧
        (∃ e, r.table.entries.val[r.entry.val]? = some e ∧ e.place = pl) ∧
        t.entries.val <+: r.table.entries.val ⦄ := by
  unfold evaluation.evaluate
  have hfind := find_spec hok pl hf hlt
  step with hfind as ⟨o, ho⟩
  cases o with
  | some u =>
    simp only [spec_ok]
    exact ⟨hok, ho, List.prefix_refl _⟩
  | none =>
    simp only
    have hr := run_spec hp hok pl hf ho
    step with hr as ⟨t', ht', hl, hpre⟩
    have hne : t'.entries.val ≠ [] := by
      intro h; rw [h] at hl; simp at hl
    have hlen : 0 < t'.entries.val.length := List.length_pos_iff.mpr hne
    step as ⟨i, hi⟩
    refine ⟨ht', ?_, hpre⟩
    rw [List.getLast?_eq_getElem?] at hl
    rw [show i.val = t'.entries.val.length - 1 by scalar_tac]
    obtain ⟨e, he, hep⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨e, he, hep⟩

@[step]
theorem with_outlet_spec (os : alloc.vec.Vec Usize) (u : Usize) (h : os.length < Usize.max) :
    evaluation.with_outlet os u ⦃ r => r.val = os.val ++ [u] ⦄ := by
  unfold evaluation.with_outlet
  step*

/-- The answer after some of the results. -/
structure AnsweringOk (p : Program) (request : Request) (n : Nat) (a : Answering) : Prop where
  table : TableIs p request (allKeys p) a.table
  length : a.outlets.val.length = n
  outlets : ∀ (i : Nat) (o : Outlet), i < n → p.outlets.val[i]? = some o →
    ∃ u : Usize, a.outlets.val[i]? = some u ∧
      (a.table.entries.val[u.val]?).map (·.place) = some (⟨0#usize, o.body⟩ : Place)

theorem answer_outlet_spec (hp : Planned plan request)
    (hbody : ∀ o ∈ plan.program.outlets.val, o.body.val < plan.program.terms.val.length)
    (i : Usize) (hi : i.val < plan.program.outlets.val.length) (a : Answering)
    (ha : AnsweringOk plan.program request i.val a) :
    evaluation.answer_outlet plan request i a ⦃ r =>
      AnsweringOk plan.program request (i.val + 1) r ⦄ := by
  unfold evaluation.answer_outlet
  step as ⟨o, ho⟩
  have hmem : o ∈ plan.program.outlets.val := ho ▸ List.getElem_mem hi
  have he := evaluate_spec hp ha.table ⟨0#usize, o.body⟩ rfl (hbody o hmem)
  step with he as ⟨r, hr, e, hee, hep, hpre⟩
  have hcap := plan.program.outlets.property
  have hlen := ha.length
  have : a.outlets.length < Usize.max := by scalar_tac
  step as ⟨v, hv⟩
  refine ⟨hr, by simp [hv, hlen], fun j o' hj ho' => ?_⟩
  simp only [hv]
  rcases Nat.lt_or_ge j i.val with hl | hl
  · obtain ⟨u, hu, hu'⟩ := ha.outlets j o' hl ho'
    refine ⟨u, by rw [List.getElem?_append_left (by omega), hu], ?_⟩
    obtain ⟨e', hee', hep'⟩ := Option.map_eq_some_iff.mp hu'
    obtain ⟨more, hmore⟩ := hpre
    rw [← hmore, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hee').1, hee']
    simpa using hep'
  · have hji : j = i.val := by omega
    subst hji
    refine ⟨r.entry, by rw [List.getElem?_append_right (by omega), hlen]; simp, ?_⟩
    rw [List.getElem?_eq_getElem hi, ← ho] at ho'
    rw [hee, ← Option.some.inj ho']
    simpa using hep

theorem empty_slots_spec (n : Usize) :
    evaluation.empty_slots n ⦃ r => r.val = List.replicate n.val none ⦄ := by
  unfold evaluation.empty_slots evaluation.empty_slots_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val = List.replicate q.2.val none)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold evaluation.empty_slots_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hlen : v.val.length = i.val := by rw [hv]; simp
      have : v.length < Usize.max := by scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi', List.replicate_succ']
    · have : i.val = n.val := by scalar_tac
      simpa [this] using hv
  · simp

theorem eval_spec (hp : Planned plan request)
    (hbody : ∀ o ∈ plan.program.outlets.val, o.body.val < plan.program.terms.val.length) :
    evaluation.eval plan request ⦃ answer => IsAnswer plan.program request answer ∧
      answer.entries.val.length ≤ plan.bound.val ⦄ := by
  unfold evaluation.eval
  have hs := empty_slots_spec (alloc.vec.Vec.len plan.program.terms)
  step with hs as ⟨v, hv⟩
  have hloop : evaluation.eval_loop plan.program.parameters plan.program.outlets
      plan.program.terms plan.program.messages plan.limits plan.bound request
      ⟨⟨alloc.vec.Vec.new Entry, v⟩, alloc.vec.Vec.new Usize⟩ 0#usize ⦃ r =>
        AnsweringOk plan.program request plan.program.outlets.val.length r ⦄ := by
    unfold evaluation.eval_loop
    apply loop.spec_decr_nat
      (measure := fun (q : Answering × Usize) => plan.program.outlets.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ plan.program.outlets.val.length ∧
        AnsweringOk plan.program request q.2.val q.1)
    · rintro ⟨a, i⟩ ⟨hi, ha⟩
      unfold evaluation.eval_loop.body
      simp only at hi ha ⊢
      split_ifs with hc
      · have hi' : i.val < plan.program.outlets.val.length := by scalar_tac
        have h := answer_outlet_spec hp hbody i hi' a ha
        step with h as ⟨a', ha'⟩
        step as ⟨i', hi''⟩
        rw [hi'']
        exact ⟨by scalar_tac, ha', by scalar_tac⟩
      · have : i.val = plan.program.outlets.val.length := by scalar_tac
        simpa [this] using ha
    · refine ⟨by simp, ⟨?_, by simp, by simp⟩⟩
      unfold TableIs
      simp only [hv]
      refine ⟨by simp, by simp, by simp, by simp, ?_, by simp, by simp, by simp⟩
      intro n u h
      have := List.mem_of_getElem? h
      rw [List.mem_replicate] at this
      simp at this
  step with hloop as ⟨a, ha⟩
  have hok := ha.table
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.nodup_iff_injective_get]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.length_map] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    simpa using hok.unique (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  · exact fun i h r hr => hok.before i _ (List.getElem?_eq_getElem h) r hr
  · intro e he
    obtain ⟨term, ht, places, hrd, hα⟩ := hok.ruled e he
    exact ⟨term, ht, places, hrd, hα _ hok.agree⟩
  · refine ⟨ha.length, fun i o ho => ?_⟩
    exact ha.outlets i o (List.getElem?_eq_some_iff.mp ho).1 ho
  · have := room (ks := []) hok (by simp) (by simp)
    rw [hp.bound]
    simpa using this

/-- `EvalLaw` holds. -/
theorem eval_law : EvalLaw := by
  intro p limits plan request hplan hintake
  rcases plan_law p limits with ⟨ha, plan', hp', hpp, hpl, hpb⟩ | ⟨-, rs, hp', -⟩
  · rw [hplan] at hp'
    simp only [ok.injEq, Planned.Accepted.injEq] at hp'
    subst hp' hpp
    rcases intake_law plan request with ⟨hreq, -⟩ | ⟨-, fs, hf, -⟩
    · have hbody : ∀ o ∈ plan.program.outlets.val, o.body.val < plan.program.terms.val.length :=
        fun o ho => hasType_scope (ha.outlets o ho)
      have hpl : Planned plan request := ⟨⟨ha.size, ha.terms, hreq⟩, hpb⟩
      obtain ⟨answer, h1, h2, h3⟩ := spec_imp_exists (eval_spec hpl hbody)
      exact ⟨answer, h1, h2, h3⟩
    · rw [hintake] at hf
      simp at hf
  · rw [hplan] at hp'
    simp at hp'

end Lemma.Proofs
