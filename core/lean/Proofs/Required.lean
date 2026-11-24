import Proofs.Answers

/-! Theorem 4 of `CORE.md` 12: the keys of a veto for missing data are of required parameters that
the request does not provide. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs planning Specification

/-- The place is not that of a request value. -/
def NotGiven (p : Program) (q : Place) : Prop :=
  ∀ node x, p.terms.val[q.term.val]? = some node → node.term ≠ .Given x

theorem scope_noGiven {p : Program} {e scope : Usize} (h : HasScope p e scope) (k : Usize) :
    NotGiven p ⟨k, e⟩ := by
  obtain ⟨node, hn, -, hg⟩ := h
  intro node' x hn'
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  exact hg x

/-! ## What walks read -/

section

variable {p : Program} {α : Analyses}

/-- All that is read is of no request value. -/
def ReadsNoGiven (p : Program) (reads : List (Place × Bool)) : Prop :=
  ∀ r ∈ reads, NotGiven p r.1

theorem ReadsNoGiven.nil : ReadsNoGiven p [] := nofun

theorem ReadsNoGiven.cons {q : Place} {b : Bool} {reads : List (Place × Bool)}
    (h : NotGiven p q) (hr : ReadsNoGiven p reads) : ReadsNoGiven p ((q, b) :: reads) := by
  intro r hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h
  · exact hr r hm

theorem ReadsNoGiven.append {reads more : List (Place × Bool)} (h : ReadsNoGiven p reads)
    (hm : ReadsNoGiven p more) : ReadsNoGiven p (reads ++ more) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h r hr
  · exact hm r hr

theorem zip_noGiven {ps : List Place} (bs : List Bool) (h : ∀ q ∈ ps, NotGiven p q) :
    ReadsNoGiven p (ps.zip bs) := fun _ hr => h _ (List.of_mem_zip hr).1

theorem primitive_noGiven {ps : List Place} (h : ∀ q ∈ ps, NotGiven p q) :
    ReadsNoGiven p (primitiveReads α ps) := zip_noGiven _ h

theorem junction_noGiven {β : Bool} {ps : List Place} (h : ∀ q ∈ ps, NotGiven p q) :
    ReadsNoGiven p (junctionReads α β ps) := zip_noGiven _ h

theorem choose_noGiven {cs : List (Place × Place)} {d : Option Place} (w : Bool)
    (hc : ∀ c ∈ cs, NotGiven p c.1 ∧ NotGiven p c.2) (hd : ∀ q, d = some q → NotGiven p q) :
    ReadsNoGiven p (chooseReads α cs d w) := by
  induction cs generalizing w with
  | nil =>
    cases d with
    | none => exact .nil
    | some q => exact .cons (hd q rfl) .nil
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := hc c List.mem_cons_self
    have ih := fun w => ih w fun x hx => hc x (List.mem_cons_of_mem _ hx)
    unfold chooseReads
    refine .cons h1 ?_
    split_ifs
    · exact .cons h2 .nil
    · exact ih w
    · exact .nil
    · exact .cons h2 (ih _)

theorem headed_noGiven {head : Place} {rest : Reading × List (Place × Bool)} {a : Reading}
    {reads : List (Place × Bool)} (he : (a, reads) = headed α head rest) (h : NotGiven p head)
    (hr : ReadsNoGiven p rest.2) : ReadsNoGiven p reads := by
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  exact .cons h hr

theorem scaled_noGiven (hp : ∀ site, failing p site = none) {d family w : Usize}
    {units : List Usize} {f : (Usize → ℚ) → Out} :
    ReadsNoGiven p (scaled p α d family units w f).2 := by
  refine primitive_noGiven fun q hq => ?_
  obtain ⟨-, u, -, unit, ds, x, h1, h2, h3, -, h5⟩ := scalePlaces_mem hq
  obtain ⟨⟨definition, -, hs⟩, -, -⟩ := scale_declared hp h1 h2 h3
  have := scope_noGiven hs q.frame
  rwa [h5] at this

end

/-! ## What frames and lists hold -/

/-- No place that frames bind, and no element of a list, is of a request value. -/
structure HoldsNoGiven (p : Program) (frames : List Frame) (α : Analyses) : Prop where
  bindings : ∀ (i : Nat) f (g : Nat) pl, frames[i]? = some f →
    f.implicits.val[g]? = some (.Place pl) → NotGiven p pl
  bounds : ∀ (i : Nat) f (k : Nat) pl, frames[i]? = some f →
    f.variables.val[k]? = some (.Place pl) → NotGiven p pl
  elements : ∀ pl es q, (α pl).outcome = .value (.list es) → .place q ∈ es → NotGiven p q

section

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}

theorem rootBindings_noGiven {g : Nat} {pl : Place}
    (h : (rootBindings p)[g]? = some (.Place pl)) : NotGiven p pl := by
  unfold rootBindings at h
  rw [List.getElem?_map] at h
  cases hg : p.implicits.val[g]? with
  | none => rw [hg] at h; simp at h
  | some i => rw [hg] at h; simp at h

theorem bind_noGiven {providers : List Provider} {scope k : Usize} {outer : List Binding}
    (hs : ProvidersScoped p scope providers)
    (ho : ∀ (g : Nat) pl, outer[g]? = some (.Place pl) → NotGiven p pl) (g : Nat) (pl : Place)
    (h : (Specification.bind providers k outer)[g]? = some (.Place pl)) : NotGiven p pl := by
  unfold Specification.bind at h
  rw [List.getElem?_mapIdx] at h
  cases hb : outer[g]? with
  | none => rw [hb] at h; simp at h
  | some b =>
    rw [hb] at h
    simp only [Option.map_some, Option.some.injEq] at h
    cases hp : providerOf providers g with
    | none =>
      rw [hp] at h
      simp only at h
      exact ho g pl (by rw [hb, h])
    | some t =>
      rw [hp] at h
      simp only [Binding.Place.injEq] at h
      obtain ⟨b', hb', -, rfl⟩ := providerOf_mem hp
      exact h ▸ scope_noGiven (hs.1 b' hb').1 k

/-- The places that bind implicit parameters are of providers. -/
theorem Good.bindings_noGiven (h : Good p request answer)
    (hp : ∀ site, failing p site = none) {i : Nat} {f : Frame} {g : Nat} {pl : Place}
    (hi : answer.frames.val[i]? = some f) (hg : f.implicits.val[g]? = some (.Place pl)) :
    NotGiven p pl := by
  induction i using Nat.strong_induction_on generalizing f g pl with
  | _ i ih =>
    obtain ⟨scope, hs⟩ := h.tree.hasScope hi
    have instances : ∀ d, scopeAt p f = some (.Definition d) ∨ scopeAt p f = some (.Provider d) →
        NotGiven p pl := by
      intro d hs
      obtain ⟨w, outer, hw, hor, hat⟩ := Good.instance_held h hp hi hs
      have houter : ∀ (g : Nat) pl, outer[g]? = some (.Place pl) → NotGiven p pl := by
        generalize ho : f.origin = origin at hor
        generalize f.part = part at hor
        cases hor with
        | root => exact fun g pl hg => rootBindings_noGiven hg
        | @application q node application caller hn ha hc =>
          have hlt := origin_before h.tree hi (pl := q) (by rw [ho]; rfl)
          obtain ⟨⟨_, -, -, hm⟩, -⟩ := premises_term hp hn
          rw [ha] at hm
          exact bind_noGiven hm.2.1 fun g pl hg => ih _ hlt hc hg
        | @row q j d x n m node caller hn ha hc =>
          have hlt := origin_before h.tree hi (pl := q) (by rw [ho]; rfl)
          exact fun g pl hg => ih _ hlt hc hg
      obtain ⟨D, k, a, b, hD, hk, ha, hb, -, -, -, -, -, -, -, -, ia, ib, -⟩ := hw
      rcases hat with hat | hat
      · rw [hat] at hb
        obtain rfl := Option.some.inj (hb.symm.trans hi)
        obtain ⟨⟨-, -, -, -, -, -, -, hps, -⟩, -⟩ := premises_definition hp hD
        rw [ib] at hg
        exact bind_noGiven hps houter g pl hg
      · rw [show k.val = i by omega] at ha
        obtain rfl := Option.some.inj (ha.symm.trans hi)
        rw [ia] at hg
        exact houter g pl hg
    cases scope with
    | Root =>
      obtain rfl := Good.root_held h hp hi hs
      obtain ⟨f', hf', -, him, -⟩ := h.isAnswer.root.root
      obtain rfl := Option.some.inj (hf'.symm.trans hi)
      rw [him] at hg
      exact rootBindings_noGiven hg
    | Definition d => exact instances d (.inl hs)
    | Provider d => exact instances d (.inr hs)
    | Predicate d x =>
      obtain ⟨place, _, _, _, ho, _, hlt, _⟩ := h.tree.atPredicate hi hs
      obtain ⟨caller, hc, -, him, -⟩ := Good.predicate_held h hp hi ho
      exact ih _ hlt hc (him ▸ hg)
    | Body e d =>
      obtain ⟨place, j, _, _, _, _, ho, _, _, hlt, _⟩ := h.tree.atBody hi hs
      obtain ⟨caller, hc, -, him, -⟩ := Good.element_held h hp hi ho
      exact ih _ hlt hc (him ▸ hg)

theorem AnswerOf.variables_noGiven (h : AnswerOf p limits request answer) {i : Nat} {f : Frame}
    {k : Nat} {pl : Place} (hi : answer.frames.val[i]? = some f)
    (hk : f.variables.val[k]? = some (.Place pl)) : NotGiven p pl := by
  obtain ⟨scope, hf⟩ := h.frames_typed hi
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  rw [hf.bounds.count] at hlt
  cases hf.bounds.bound k _ _ hk (List.getElem?_eq_getElem hlt) with
  | place _ hp => exact hp.read

theorem AnswerOf.elements_noGiven (h : AnswerOf p limits request answer) {pl q : Place}
    {es : List Thunk} (ho : (analysisAt answer.entries.val pl).outcome = .value (.list es))
    (hq : .place q ∈ es) : NotGiven p q := by
  unfold analysisAt at ho
  split at ho
  · rename_i e he
    have hm := List.mem_of_find?_eq_some he
    have ht := h.typed hm
    obtain ⟨node, frame, hn, -⟩ := h.isAnswer.ruled e hm
    simp only [reading] at ho
    cases hx : e.analysis.outcome with
    | Veto r => simp [hx, out] at ho
    | Value v =>
      cases v with
      | Item i => cases i <;> simp [hx, out, val, item, measureVal] at ho
      | List l =>
        simp only [hx, out, val, Out.value.injEq, Val.list.injEq] at ho
        rw [← ho, List.mem_map] at hq
        obtain ⟨x, hxl, hxq⟩ := hq
        cases x with
        | Ready i => simp [element] at hxq
        | Place q' =>
          obtain rfl : q' = q := by simpa [element] using hxq
          cases ht node hn _ hx with
          | list _ _ hes =>
            cases hes _ hxl with
            | place hp => exact hp.read
  · simp [fixed] at ho

theorem AnswerOf.holds (h : AnswerOf p limits request answer) :
    HoldsNoGiven p answer.frames.val (analysisAt answer.entries.val) where
  bindings _ _ _ _ hi hg := h.good.bindings_noGiven h.premises hi hg
  bounds _ _ _ _ hi hk := h.variables_noGiven hi hk
  elements _ _ _ ho hq := h.elements_noGiven ho hq

end

/-! ## What the rules read -/

section

variable {p : Program} {request : Request} {frames : List Frame} {α : Analyses} {place : Place}
  {a : Reading} {reads : List (Place × Bool)}

theorem field_noGiven (hp : ∀ site, failing p site = none) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) {f : Usize × Ty × Usize}
    (hf : f ∈ fields definition) (k : Usize) : NotGiven p ⟨k, f.2.2⟩ := by
  obtain ⟨⟨-, -, -, -, -, hps, hos, -⟩, -⟩ := premises_definition hp hd
  unfold fields at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hlt := definition.parameters.property
    obtain ⟨u, rfl⟩ : ∃ u : Usize, u.val = i := ⟨Usize.ofNatCore i (by scalar_tac), by simp⟩
    obtain ⟨⟨node, hn, -, ht⟩, -⟩ := hps u _ (List.getElem?_eq_getElem hi)
    intro node' y hn'
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    rw [ht]
    simp
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hf
    exact scope_noGiven (hos o ho) k

theorem definitionAt_mem {φ : Usize} {definition : Definition}
    (h : definitionAt p frames φ = some definition) :
    ∃ d : Usize, p.definitions.val[d.val]? = some definition := by
  unfold definitionAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, d, -, hd⟩ := h
  exact ⟨d, hd⟩

theorem argument_noGiven (hp : ∀ site, failing p site = none) {frame : Frame} {own x : Usize}
    {q : Place} (h : argumentPlace p frame own x = some q) : NotGiven p q := by
  unfold argumentPlace at h
  split at h
  · split at h
    · rename_i node hn
      split at h
      · rename_i application ha
        rw [Option.map_eq_some_iff] at h
        obtain ⟨b, hb, rfl⟩ := h
        obtain ⟨⟨_, -, -, hm⟩, -⟩ := premises_term hp hn
        rw [ha] at hm
        obtain ⟨-, -, callee, -, has⟩ := hm
        exact scope_noGiven (has.1 b (List.mem_of_find?_eq_some hb)).1 _
      · simp at h
    · simp at h
  · simp at h

theorem quantity_noGiven (hp : ∀ site, failing p site = none) {q : Quantity}
    (hs : ∀ e, q.owner = some e → NotGiven p ⟨place.frame, e⟩)
    (h : QuantityRule p frames α place q a reads) : ReadsNoGiven p reads := by
  unfold QuantityRule at h
  split at h
  · rw [h.2]; exact .nil
  · rename_i e he
    dsimp only at h
    split at h
    · rw [h.2]; exact .cons (hs e he) .nil
    · obtain ⟨d, -, h⟩ := h
      exact headed_noGiven h (hs e he) (scaled_noGiven hp)

theorem magnitude_noGiven (hp : ∀ site, failing p site = none) {m : Magnitude}
    (hs : NotGiven p ⟨place.frame, m.measure⟩)
    (h : MagnitudeRule p frames α place m a reads) : ReadsNoGiven p reads := by
  unfold MagnitudeRule at h
  dsimp only at h
  split at h
  · obtain ⟨d, -, h⟩ := h
    exact headed_noGiven h hs (scaled_noGiven hp)
  · exact headed_noGiven h hs .nil
  · rw [h.2]; exact .cons hs .nil

theorem sized_noGiven {op : Operator} {es : List Usize} {sizing : Sizing}
    (hs : ∀ e ∈ es, NotGiven p ⟨place.frame, e⟩)
    (ho : ∀ family e, sizing = .Fresh family (some e) → NotGiven p ⟨place.frame, e⟩)
    (h : SizedRule α place op es sizing a reads) : ReadsNoGiven p reads := by
  have hes : ReadsNoGiven p (primitiveReads α (es.map (⟨place.frame, ·⟩))) := by
    refine primitive_noGiven fun q hq => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact hs e he
  unfold SizedRule at h
  dsimp only at h
  split at h
  · rename_i family e
    split at h
    · rw [h.2]; exact .cons (ho family e rfl) .nil
    · exact headed_noGiven h (ho family e rfl) hes
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact hes

theorem sum_noGiven {frame : Usize} {total : Total} {ps : List Place}
    (hs : ∀ q ∈ ps, NotGiven p q)
    (ho : ∀ family e, total = .Owned family e → NotGiven p ⟨frame, e⟩) :
    ReadsNoGiven p (sumRule α frame total ps).2 := by
  unfold sumRule
  dsimp only
  split
  · rename_i family e
    split
    · exact .cons (ho family e rfl) .nil
    · exact .cons (ho family e rfl) (primitive_noGiven hs)
  · exact primitive_noGiven hs

theorem each_noGiven {e outer : Usize} {scope : Scope} {each : Each}
    (hs : EachScoped p e outer scope each) (hl : NotGiven p ⟨place.frame, each.list⟩)
    (h : EachRule frames α place each a reads) : ReadsNoGiven p reads := by
  obtain ⟨-, -, hb, -, hop⟩ := hs
  unfold EachRule at h
  dsimp only at h
  split at h
  · rename_i es _
    obtain ⟨ks, -, -, rfl⟩ := h
    refine .cons hl ?_
    have hps : ∀ q ∈ ks.map (fun k => (⟨k, each.body⟩ : Place)), NotGiven p q := by
      intro q hq
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
      exact scope_noGiven hb k
    unfold eachOf
    split
    · exact .nil
    · exact primitive_noGiven hps
    · exact primitive_noGiven hps
    · rename_i y he
      rw [he] at hop
      refine choose_noGiven _ (fun c hc => ?_) (by simp)
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨scope_noGiven hb k, scope_noGiven hop.1 k⟩
    · exact junction_noGiven hps
    · rename_i total he
      refine sum_noGiven hps fun family o ht => ?_
      rw [he, ht] at hop
      exact scope_noGiven hop.2 _
    · exact primitive_noGiven hps
  · rw [h.2]
    exact .cons hl .nil

theorem force_noGiven {t : Thunk} (h : ∀ q, t = .place q → NotGiven p q) :
    ReadsNoGiven p (force α t).2 := by
  cases t with
  | ready v => exact .nil
  | place q => exact .cons (h q rfl) .nil

theorem end_noGiven (hh : HoldsNoGiven p frames α) {list : Place} {last : Bool}
    (hl : NotGiven p list) (h : EndRule α list last a reads) : ReadsNoGiven p reads := by
  unfold EndRule at h
  split at h
  · rename_i es hes
    dsimp only at h
    rw [h.2]
    refine .cons hl ?_
    split
    · rename_i e he
      refine force_noGiven fun q hq => hh.elements list es q hes ?_
      subst hq
      split at he
      · exact List.mem_of_getLast? he
      · exact List.mem_of_head? he
    · exact .nil
  · rw [h.2]
    exact .cons hl .nil

theorem given_noGiven (hp : ∀ site, failing p site = none) {x : Usize}
    (h : GivenRule p request frames α place x a reads) : ReadsNoGiven p reads := by
  obtain ⟨frame, definition, parameter, -, hd, hx, h⟩ := h
  obtain ⟨d, hd⟩ := definitionAt_mem hd
  obtain ⟨-, -, hps, -⟩ := premises_definition hp hd
  obtain ⟨-, -, howner, -⟩ := hps parameter (List.mem_of_getElem? hx)
  split at h
  · rw [h.1]; exact .nil
  · split at h
    · rename_i m hm
      unfold GivenMeasure at h
      split at h
      · rw [h.2]; exact .nil
      · rename_i e he
        have hg : NotGiven p ⟨place.frame, e⟩ := by
          obtain ⟨hby, hnot⟩ := howner m hm
          by_cases hb : IsBy m.owned
          · obtain ⟨path, hb⟩ := hb
            obtain ⟨o, ho, hs, -⟩ := hby path hb
            obtain rfl := Option.some.inj (ho.symm.trans he)
            exact scope_noGiven hs _
          · rw [hnot hb] at he; simp at he
        dsimp only at h
        split at h
        · rw [h.2]; exact .cons hg .nil
        · obtain ⟨_, -, h⟩ := h
          exact headed_noGiven h hg (scaled_noGiven hp)
    · rw [h.2]; exact .nil
  · rw [h.1]; exact .nil

/-- The rule of a term that is no parameter reads no request value. -/
theorem rule_noGiven (hp : ∀ site, failing p site = none) (hh : HoldsNoGiven p frames α)
    {node : Node} (hn : p.terms.val[place.term.val]? = some node)
    (hr : Rule p request frames α place a reads node.term)
    (hx : ∀ x, node.term ≠ .Parameter x) :
    ReadsNoGiven p reads := by
  obtain ⟨⟨scope, -, hparts, hs⟩, -⟩ := premises_term hp hn
  have hpart : ∀ e ∈ parts node.term, NotGiven p ⟨place.frame, e⟩ :=
    fun e he => scope_noGiven (hparts e he) _
  clear hparts
  have hmap : ∀ (es : alloc.vec.Vec Usize), (∀ e ∈ es.val, NotGiven p ⟨place.frame, e⟩) →
      ∀ q ∈ es.val.map (fun e => (⟨place.frame, e⟩ : Place)), NotGiven p q := by
    intro es hes q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact hes e he
  cases ht : node.term with
  | Parameter x => exact absurd ht (hx x)
  | Given x =>
    rw [ht] at hr
    exact given_noGiven hp hr
  | Read l =>
    rw [ht] at hr
    obtain ⟨frame, definition, f, -, hd, hf, -, rfl⟩ := hr
    obtain ⟨d, hd⟩ := definitionAt_mem hd
    exact .cons (field_noGiven hp hd (List.mem_of_getElem? hf) _) .nil
  | Binder k =>
    rw [ht] at hr
    obtain ⟨frame, b, hf, hb, hr⟩ := hr
    obtain ⟨-, rfl⟩ := Prod.mk.inj hr
    refine force_noGiven fun q hq => ?_
    cases b with
    | Ready v => simp [Specification.bound] at hq
    | Place pl =>
      obtain rfl : pl = q := by simpa [Specification.bound] using hq
      exact hh.bounds _ _ _ _ hf hb
  | Implicit g =>
    rw [ht] at hr
    obtain ⟨frame, b, hf, hb, hr⟩ := hr
    cases b with
    | Place pl =>
      obtain ⟨-, rfl⟩ := hr
      exact .cons (hh.bindings _ _ _ _ hf hb) .nil
    | Root =>
      obtain ⟨i, hi, -, rfl⟩ := hr
      exact .cons (scope_noGiven (premises_implicit hp hi).1.1 _) .nil
  | Project e label ds =>
    rw [ht] at hr hpart
    have he : NotGiven p ⟨place.frame, e⟩ := hpart e (by simp [parts])
    simp only [Rule] at hr
    unfold ProjectRule at hr
    split at hr
    · rw [hr.2]; exact .cons he .nil
    · obtain ⟨definition, f, hd, hf, -, rfl⟩ := hr
      obtain ⟨d, hd⟩ := definitionAt_mem hd
      exact .cons he (.cons (field_noGiven hp hd (List.mem_of_find?_eq_some hf) _) .nil)
  | Apply application =>
    rw [ht] at hr
    obtain ⟨_, _, -, -, rfl, -⟩ := hr
    exact .nil
  | Primitive op es =>
    rw [ht] at hr hpart
    obtain ⟨-, rfl⟩ := hr
    exact primitive_noGiven (hmap es hpart)
  | Junction β es =>
    rw [ht] at hr hpart
    obtain ⟨-, rfl⟩ := hr
    exact junction_noGiven (hmap es hpart)
  | Choose d bs =>
    rw [ht] at hr hpart
    obtain ⟨-, rfl⟩ := hr
    refine choose_noGiven _ (fun c hc => ?_) (fun q hq => ?_)
    · rw [List.mem_reverse, List.mem_map] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      exact ⟨hpart _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hb, by simp⟩)),
        hpart _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hb, by simp⟩))⟩
    · rw [← Option.some.inj hq]
      exact hpart d (by simp [parts])
  | Probe e =>
    rw [ht] at hr hpart
    obtain ⟨-, rfl⟩ := hr
    exact .cons (hpart e (by simp [parts])) .nil
  | Each each =>
    rw [ht] at hr hpart hs
    exact each_noGiven hs (hpart _ (by simp [parts])) hr
  | End last list =>
    rw [ht] at hr hpart
    exact end_noGiven hh (hpart _ (by simp [parts])) hr
  | Own =>
    rw [ht] at hr
    obtain ⟨_, -, -, rfl⟩ := hr
    exact .nil
  | Quantity q =>
    rw [ht] at hr hpart
    exact quantity_noGiven hp (fun e he => hpart e (by simp [parts, he])) hr
  | Magnitude m =>
    rw [ht] at hr hpart
    exact magnitude_noGiven hp (hpart _ (by simp [parts])) hr
  | Sized op es sizing =>
    rw [ht] at hr hpart
    exact sized_noGiven (fun e he => hpart e (by simp [parts, he]))
      (fun family e he => hpart e (by simp [parts, he])) hr
  | _ =>
    rw [ht] at hr
    obtain ⟨-, rfl⟩ := hr
    exact .nil

/-- The place of a parameter reads a request value only when it is that of the parameter, which has
no argument, and which the request provides or which has no default. -/
theorem parameter_reads (hp : ∀ site, failing p site = none) {x : Usize}
    (hr : ParameterRule p request frames α place x a reads) {r : Place × Bool} (hm : r ∈ reads)
    (hg : ¬ NotGiven p r.1) : ∃ frame definition parameter,
      frames[place.frame.val]? = some frame ∧ definitionAt p frames place.frame = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧
      argumentPlace p frame place.frame x = none ∧
      (provided request frame x = none → parameter.default = none) ∧
      r.1 = ⟨place.frame, parameter.given⟩ := by
  obtain ⟨frame, definition, parameter, hf, hd, hpx, hr⟩ := hr
  obtain ⟨d, hdef⟩ := definitionAt_mem hd
  obtain ⟨-, -, hdefault, -, -, hcs⟩ := parameter_scoped hp hdef hpx
  have hraw : r ∈ (Specification.raw p request α frame parameter place x).reads := by
    rcases hr with ⟨-, -, rfl⟩ | ⟨v, k, -, -, -, -, rfl⟩
    · exact hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hm
      · refine absurd (zip_noGiven (p := p) _ (fun q hq => ?_) r hm) hg
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
        exact scope_noGiven (hcs c hc).1 k
  refine ⟨frame, definition, parameter, hf, hd, hpx, ?_⟩
  unfold Specification.raw at hraw
  dsimp only at hraw
  split at hraw
  · rename_i q hq
    obtain rfl := List.mem_singleton.mp hraw
    exact absurd (argument_noGiven hp hq) hg
  · rename_i ha
    refine ⟨ha, ?_⟩
    split at hraw
    · rename_i g hv
      obtain rfl := List.mem_singleton.mp hraw
      exact ⟨fun h => by simp [hv] at h, rfl⟩
    · split at hraw
      · rename_i t ht
        obtain rfl := List.mem_singleton.mp hraw
        exact absurd (scope_noGiven (hdefault t ht) _) hg
      · rename_i ht
        obtain rfl := List.mem_singleton.mp hraw
        exact ⟨fun _ => ht, rfl⟩

end

/-! ## The keys -/

/-- The key is of a required parameter that nothing binds and the request does not provide. -/
def RequiredKey (p : Program) (request : Request) (answer : Answer) (k : Place) : Prop :=
  ∃ frame definition, ∃ x : Usize, ∃ parameter,
    answer.frames.val[k.frame.val]? = some frame ∧
    definitionAt p answer.frames.val k.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧ k.term = parameter.term ∧
    provided request frame x = none ∧ argumentPlace p frame k.frame x = none ∧
    parameter.default = none ∧ parameter.declared.list = none

section

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}

/-- An entry that is demanded is the first, or is read by one that is demanded. -/
theorem demands_last {i j : Nat} (h : Provenance.Demands answer i j) :
    i = j ∨ ∃ m e r, Provenance.Demands answer i m ∧ answer.entries.val[m]? = some e ∧
      r ∈ e.reads.val ∧ r.entry.val = j := by
  induction h with
  | refl => exact .inl rfl
  | @step i j k e r he hr hd hj _ ih =>
    refine .inr ?_
    rcases ih with rfl | ⟨m, e', r', hm, he', hr', hk⟩
    · exact ⟨i, e, r, .refl, he, hr, hj⟩
    · exact ⟨m, e', r', .step he hr hd hj hm, he', hr', hk⟩

/-- The key of a missing site, for the place that has it. -/
def SiteKey (p : Program) (request : Request) (answer : Answer) (q k : Place) : Prop :=
  ∃ e ∈ answer.entries.val, ∃ node, e.place = q ∧ p.terms.val[q.term.val]? = some node ∧
    Provenance.MissingSite p request answer.frames.val q (reading e.analysis) k node.term

/-- A place that is not of a request value has no missing key of its own. -/
theorem NotGiven.no_site {q k : Place} (hg : NotGiven p q) : ¬ SiteKey p request answer q k := by
  rintro ⟨e, -, node, -, hn, x, frame, definition, parameter, ht, -⟩
  exact hg node x hn ht

/-- The key of a missing site that an entry reads is of a required parameter, whose place the entry
has. -/
theorem site_required (hp : ∀ site, failing p site = none)
    (hh : HoldsNoGiven p answer.frames.val (analysisAt answer.entries.val)) {e : Entry}
    {node : Node} {f : Frame} {reads : List (Place × Bool)}
    (hn : p.terms.val[e.place.term.val]? = some node)
    (hfm : answer.frames.val[e.place.frame.val]? = some f) (hscope : f.scope = node.scope)
    (hrule : Rule p request answer.frames.val (analysisAt answer.entries.val) e.place
      (reading e.analysis) reads node.term) {r : Place × Bool} (hr : r ∈ reads) {k : Place}
    (hs : SiteKey p request answer r.1 k) :
    RequiredKey p request answer k ∧ e.place = k := by
  have hg : ¬ NotGiven p r.1 := fun hg => hg.no_site hs
  obtain ⟨-, -, node', -, hn', x, frame, definition, parameter, ht', hf, hdef, hx, hv, hl, rfl,
    -⟩ := hs
  by_cases hpar : ∃ y, node.term = .Parameter y
  · obtain ⟨y, hy⟩ := hpar
    have hrule' := hrule
    rw [hy] at hrule'
    obtain ⟨f₀, D, P, hf₀, hD, hP, harg, hdefault, hplace⟩ := parameter_reads hp hrule' hr hg
    have hframe : r.1.frame = e.place.frame := by rw [hplace]
    have hterm : r.1.term = P.given := by rw [hplace]
    obtain ⟨d, hat, hdd⟩ := Lemma.Stability.parameter_site hp hn hfm hscope (.inl hy) hD
    obtain ⟨-, ⟨given, hgiven, -, hgt⟩, -⟩ := parameter_scoped hp hdd hP
    rw [← hterm, hn'] at hgiven
    obtain rfl := Option.some.inj hgiven
    rw [ht'] at hgt
    obtain rfl := Term.Given.inj hgt
    rw [hframe] at hf hdef
    obtain rfl := Option.some.inj (hdef.symm.trans hD)
    obtain rfl := Option.some.inj (hx.symm.trans hP)
    obtain rfl := Option.some.inj (hf.symm.trans hf₀)
    obtain ⟨⟨scope, hsc, -, hown⟩, -⟩ := premises_term hp hn
    rw [hy] at hown
    obtain ⟨P', hP', hown⟩ := hown
    have hds : scope = .Definition d := by
      rw [scopeAt, hscope, hsc] at hat
      exact Option.some.inj hat
    subst hds
    have : P' = parameter := by
      simp only [scopeParameter, Option.bind_eq_bind, Option.bind_eq_some_iff] at hP'
      obtain ⟨D', hD', hP'⟩ := hP'
      obtain rfl := Option.some.inj (hD'.symm.trans hdd)
      exact Option.some.inj (hP'.symm.trans hx)
    subst this
    rw [hframe]
    exact ⟨⟨frame, definition, x, P', hf, hdef, hx, rfl, hv, harg, hdefault hv, hl⟩,
      congrArg (Place.mk e.place.frame) hown.symm⟩
  · exact absurd (rule_noGiven hp hh hn hrule (fun y hy => hpar ⟨y, hy⟩) _ hr) hg

/-- A missing site that another entry demands is read by the place of its parameter, which is
demanded: its key. -/
theorem AnswerOf.missing_site (h : AnswerOf p limits request answer) {i j : Nat}
    (hd : Provenance.Demands answer i j) {k : Place}
    (hs : Provenance.IsMissingSite p request answer j k) {e : Entry}
    (he : answer.entries.val[i]? = some e) (hg : NotGiven p e.place) :
    RequiredKey p request answer k ∧ ∃ m, Provenance.Demands answer i m ∧
      (answer.entries.val[m]?).map (·.place) = some k := by
  obtain ⟨e', node', he', hn', hsite⟩ := hs
  have hkey : SiteKey p request answer e'.place k :=
    ⟨e', List.mem_of_getElem? he', node', rfl, hn', hsite⟩
  rcases demands_last hd with rfl | ⟨m, em, r, hm, hem, hr, hrj⟩
  · obtain rfl := Option.some.inj (he.symm.trans he')
    exact absurd hkey hg.no_site
  obtain ⟨node, f, hn, hfm, hscope, reads, hreads, hrule⟩ :=
    h.isAnswer.ruled em (List.mem_of_getElem? hem)
  have hmem : ((answer.entries.val[r.entry.val]?).map (·.place), r.demanded) ∈
      readPlaces answer.entries.val em.reads.val := List.mem_map_of_mem hr
  rw [hreads, List.mem_map] at hmem
  obtain ⟨q, hq, hqe⟩ := hmem
  rw [hrj, he'] at hqe
  simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at hqe
  obtain ⟨hreq, hplace⟩ := site_required h.premises h.holds hn hfm hscope hrule hq
    (hqe.1 ▸ hkey)
  exact ⟨hreq, m, hm, by rw [hem, Option.map_some, hplace]⟩

/-- 12, theorem 4: every key of a veto for missing data is of a required parameter that nothing
binds and the request does not provide, and whose place is demanded. -/
theorem AnswerOf.required (h : AnswerOf p limits request answer) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) (hg : NotGiven p e.place) {K : Set Place}
    (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    ∀ k ∈ K, RequiredKey p request answer k ∧ ∃ j, Provenance.Demands answer i j ∧
      (answer.entries.val[j]?).map (·.place) = some k := by
  obtain ⟨-, S, -, hS, rfl⟩ := h.missing he hK
  rintro k ⟨j, hj, hs⟩
  exact h.missing_site (hS j hj).1 hs he hg

/-- The place of a result of the root is not of a request value. -/
theorem outlet_noGiven (h : IsAnswer p request answer) (hp : ∀ site, failing p site = none)
    {n : Usize} (hn : n ∈ answer.outlets.val) {e : Entry}
    (he : answer.entries.val[n.val]? = some e) : NotGiven p e.place := by
  obtain ⟨D, hD, -⟩ := (premises_root hp).2
  obtain ⟨hlen, houts⟩ := h.outlets D hD
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hn
  rw [hlen] at hl
  obtain ⟨n', hn', hplace⟩ := houts l _ (List.getElem?_eq_getElem hl)
  rw [← (List.getElem?_eq_some_iff.mp hn').2, he, Option.map_some, Option.some.injEq] at hplace
  rw [hplace]
  obtain ⟨⟨-, -, -, -, -, -, hos, -⟩, -⟩ := premises_definition hp hD
  exact scope_noGiven (hos _ (List.getElem_mem hl)) _

/-- The same, for the results of the root. -/
theorem AnswerOf.results_required (h : AnswerOf p limits request answer) {n : Usize}
    (hn : n ∈ answer.outlets.val) {e : Entry} (he : answer.entries.val[n.val]? = some e)
    {K : Set Place} (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    ∀ k ∈ K, RequiredKey p request answer k ∧ ∃ j, Provenance.Demands answer n.val j ∧
      (answer.entries.val[j]?).map (·.place) = some k :=
  h.required he (outlet_noGiven h.isAnswer h.premises hn he) hK

end

end Lemma.Proofs
