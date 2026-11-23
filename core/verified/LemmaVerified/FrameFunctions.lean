import LemmaVerified.Frames
import LemmaVerified.Loops

/-! The functions that make frames (`core/src/frames.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables Rules

/-! ## The functions -/

theorem more_slots_spec (slots : alloc.vec.Vec (Option Usize)) (n : Usize)
    (h : slots.val.length + n.val ≤ Usize.max) :
    frames.more_slots slots n ⦃ r => r.val = slots.val ++ List.replicate n.val none ⦄ := by
  unfold frames.more_slots frames.more_slots_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val = slots.val ++ List.replicate q.2.val none)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold frames.more_slots_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hlen : v.val.length = slots.val.length + i.val := by rw [hv]; simp
      have : v.length < Usize.max := by scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi', List.replicate_succ', List.append_assoc]
    · have : i.val = n.val := by scalar_tac
      simpa [this] using hv
  · simp

theorem add_frame_spec {plan : Plan} (hl : IsLayout plan.program plan.layout) (t : tables.Table)
    (frame : Frame) (hsc : frame.scope.val < plan.program.scopes.val.length)
    (hf : t.frames.val.length < Usize.max)
    (hs : t.slots.val.length + sizeOf plan.program frame.scope.val ≤ Usize.max) :
    frames.add_frame plan t frame ⦃ r => r.entries = t.entries ∧
      r.frames.val = t.frames.val ++ [{ frame with base := alloc.vec.Vec.len t.slots }] ∧
      r.slots.val = t.slots.val ++
        List.replicate (sizeOf plan.program frame.scope.val) none ⦄ := by
  unfold frames.add_frame
  have hlen : plan.layout.sizes.val.length = plan.program.scopes.val.length := by
    have := congrArg List.length hl.sizes
    simpa using this
  step as ⟨n, hn⟩
  have hnv : n.val = sizeOf plan.program frame.scope.val := by
    have h1 := congrArg (fun l => l[frame.scope.val]?) hl.sizes
    simp only [List.getElem?_map] at h1
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simpa using hsc)] at h1
    simp only [Option.map_some, Option.some.injEq, List.getElem_range] at h1
    rw [hn, h1]
  have hms := more_slots_spec t.slots n (by rw [hnv]; exact hs)
  step with hms as ⟨v, hv⟩
  have : t.frames.length < Usize.max := by scalar_tac
  step as ⟨v1, hv1⟩
  rw [← hnv]
  exact ⟨hv1, hv⟩

theorem findSome_congr {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ a ∈ l, f a = g a) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.findSome?_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The first position of a list of providers with an implicit parameter. -/
theorem find_provider_spec (bs : Slice Provider) (g : Usize) :
    frames.find_provider bs g ⦃ r => r = providerOf bs.val g.val ⦄ := by
  unfold frames.find_provider frames.find_provider_loop
  refine spec_mono (find_loop_spec (Slice.len bs) (frames.provider_at bs g)
    (g := fun i => (bs.val[i]?).bind fun b => if b.implicit.val = g.val then some b.term else none)
    ?_ (frames.find_provider_loop.body bs g) fun _ _ => rfl) fun r hr => ?_
  · intro i hi
    have hi' : i.val < bs.val.length := by scalar_tac
    unfold frames.provider_at
    step as ⟨b, hb⟩
    rw [List.getElem?_eq_getElem hi', ← hb]
    by_cases h : b.implicit = g
    · simp [h]
    · have : ¬ b.implicit.val = g.val := fun hx => h (by scalar_tac)
      simp [h, this]
  · rw [hr]
    have key : ∀ l : List Provider, (List.range l.length).findSome? (fun i =>
        (l[i]?).bind fun b => if b.implicit.val = g.val then some b.term else none) =
        providerOf l g.val := by
      intro l
      induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton l b ih =>
        rw [List.length_append, List.length_singleton, List.range_succ, List.findSome?_append]
        have h1 : (List.range l.length).findSome? (fun i => ((l ++ [b])[i]?).bind fun b =>
            if b.implicit.val = g.val then some b.term else none) =
            (List.range l.length).findSome? (fun i => (l[i]?).bind fun b =>
              if b.implicit.val = g.val then some b.term else none) := by
          apply findSome_congr
          intro i hi
          rw [List.mem_range] at hi
          rw [List.getElem?_append_left hi]
        rw [h1, ih]
        unfold providerOf
        rw [List.find?_append]
        cases hf : l.find? (fun b => decide (b.implicit.val = g.val)) with
        | some x => simp
        | none =>
          by_cases hb : b.implicit.val = g.val <;> simp [hb]
    have := key bs.val
    simpa using this

@[step]
theorem nearest_spec (bs : Slice Provider) (frame : Usize) (outer : Binding) (g : Usize) :
    frames.nearest bs frame outer g ⦃ r => r =
      match providerOf bs.val g.val with
      | some term => .Place ⟨frame, term⟩
      | none => outer ⦄ := by
  unfold frames.nearest
  have h := find_provider_spec bs g
  step with h as ⟨o, ho⟩
  subst ho
  cases providerOf bs.val g.val <;> simp

theorem bind_spec (bs : Slice Provider) (frame : Usize) (outer : Slice Binding) :
    frames.bind bs frame outer ⦃ r => r.val = Rules.bind bs.val frame outer.val ⦄ := by
  unfold frames.bind frames.bind_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Binding × Usize) => outer.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ outer.val.length ∧
      q.1.val = Rules.bind bs.val frame (outer.val.take q.2.val))
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold frames.bind_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hi' : i.val < outer.val.length := by scalar_tac
      have hlen : v.val.length = i.val := by
        rw [hv, Rules.bind, List.length_mapIdx, List.length_take]; omega
      have hcap := outer.property
      have : v.length < Usize.max := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨n, hn⟩
      step as ⟨v', hv'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi'', List.take_succ_eq_append_getElem hi']
      unfold Rules.bind
      rw [List.mapIdx_append]
      simp only [List.mapIdx_cons, List.mapIdx_nil, List.length_take]
      rw [Nat.min_eq_left hi, Nat.zero_add, hn, hb]
      rfl
    · have : i.val = outer.val.length := by scalar_tac
      simpa [this] using hv
  · simp [Rules.bind]

theorem root_bindings_spec (p : Program) :
    frames.root_bindings p ⦃ r => r.val = rootBindings p ⦄ := by
  unfold frames.root_bindings frames.root_bindings_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Binding × Usize) => p.implicits.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.implicits.val.length ∧
      q.1.val = List.replicate q.2.val .Root)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold frames.root_bindings_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hlen : v.val.length = i.val := by rw [hv]; simp
      have hcap := p.implicits.property
      have : v.length < Usize.max := by scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi', List.replicate_succ']
    · have : i.val = p.implicits.val.length := by scalar_tac
      simp only [spec_ok]
      rw [hv, this, rootBindings, List.map_const']
  · simp

/-- What the two frames of an instance make of a table. -/
structure Paired (plan : Plan) (t t' : tables.Table) (definition : Definition) (origin : Origin)
    (outer : List Binding) (part : Option Usize) : Prop where
  entries : t'.entries = t.entries
  frames : ∃ f g k i, k.val = t.frames.val.length ∧ Pair definition origin outer part f g k i ∧
    t'.frames.val = t.frames.val ++ [f, g] ∧
    f.base.val = t.slots.val.length ∧
    g.base.val = t.slots.val.length + sizeOf plan.program f.scope.val
  slots : t'.slots.val = t.slots.val ++ List.replicate
    (sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val) none

theorem add_instance_spec {plan : Plan} (hp : ∀ site, failing plan.program site = none)
    (hl : IsLayout plan.program plan.layout) (t : tables.Table) {d : Usize}
    {definition : Definition} (hd : plan.program.definitions.val[d.val]? = some definition)
    (origin : Origin) (implicits : alloc.vec.Vec Binding) (part : Option Usize)
    (hf : t.frames.val.length + 2 ≤ Usize.max)
    (hs : t.slots.val.length + sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val ≤ Usize.max) :
    frames.add_instance plan t d origin implicits part ⦃ r =>
      Paired plan t r definition origin implicits.val part ⦄ := by
  unfold frames.add_instance
  obtain ⟨⟨hs1, hs2, -⟩, -, -⟩ := premises_definition hp hd
  obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hd
  step as ⟨def', hdef⟩
  rw [hde] at hdef
  subst hdef
  have hb := bind_spec (alloc.vec.Vec.deref def'.providers) (alloc.vec.Vec.len t.frames)
    (alloc.vec.Vec.deref implicits)
  step with hb as ⟨inner, hinner⟩
  rw [deref_val, deref_val] at hinner
  step as ⟨i, hi⟩
  have h1 := add_frame_spec hl t ⟨def'.provider_scope, i, origin, implicits, none, part, 0#usize⟩
    (List.getElem?_eq_some_iff.mp hs2).1 (by omega) (by simp only; omega)
  step with h1 as ⟨t1, he1, hf1, hs1'⟩
  have hl1 : t1.frames.val.length = t.frames.val.length + 1 := by rw [hf1]; simp
  have hl2 : t1.slots.val.length = t.slots.val.length +
      sizeOf plan.program def'.provider_scope.val := by rw [hs1']; simp
  have h2 := add_frame_spec hl t1 ⟨def'.scope, i, origin, inner, none, part, 0#usize⟩
    (List.getElem?_eq_some_iff.mp hs1).1 (by omega) (by simp only; omega)
  step with h2 as ⟨t2, he2, hf2, hs2'⟩
  refine ⟨he2.trans he1, ?_, ?_⟩
  · refine ⟨_, _, alloc.vec.Vec.len t.frames, i, by simp, ?_, by rw [hf2, hf1, List.append_assoc]; rfl,
      by simp, by simp [hl2]⟩
    exact ⟨by simpa using hi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hinner⟩
  · rw [hs2', hs1', List.append_assoc, List.replicate_append_replicate]

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table}

/-- The bases of frames that are added where the slots end. -/
theorem bases_two {p : Program} {fs : List Frame} {f g : Frame} {n : Nat}
    (h : BasesOk p fs) (hn : n = (fs.map fun frame => sizeOf p frame.scope.val).sum)
    (hf : f.base.val = n) (hg : g.base.val = n + sizeOf p f.scope.val) :
    BasesOk p (fs ++ [f, g]) where
  base i frame hi := by
    rcases get_two hi with hi' | ⟨hi', rfl⟩ | ⟨hi', rfl⟩
    · rw [h.base i frame hi', List.take_append_of_le_length
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi').1)]
    · rw [hf, hn, hi', List.take_append_of_le_length (le_refl _), List.take_length]
    · rw [hg, hn, hi', List.take_append, List.take_of_length_le (by omega)]
      simp

theorem bases_one {p : Program} {fs : List Frame} {f : Frame} {n : Nat}
    (h : BasesOk p fs) (hn : n = (fs.map fun frame => sizeOf p frame.scope.val).sum)
    (hf : f.base.val = n) : BasesOk p (fs ++ [f]) where
  base i frame hi := by
    rcases get_one hi with hi' | ⟨hi', rfl⟩
    · rw [h.base i frame hi', List.take_append_of_le_length
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi').1)]
    · rw [hf, hn, hi', List.take_append_of_le_length (le_refl _), List.take_length]

/-- A table after the frames of an instance are made. -/
theorem paired_table (hs : Setting plan request owners)
    (hok : TableIs plan request owners pending t) {d : Usize} {definition : Definition}
    {origin : Origin} {outer : List Binding} {part : Option Usize}
    (hm : Making plan.program request owners t.frames.val d definition origin outer part)
    (pending' : List Place) (hsub : ∀ x ∈ pending, x ∈ pending')
    (horigin : ∀ place, origin = .Application place → place ∈ pending')
    (hcount : t.frames.val.length + 2 ≤ 3 + 2 * (t.entries.val.length + pending'.length))
    {r : tables.Table} (hr : Paired plan t r definition origin outer part) :
    TableIs plan request owners pending' r ∧ r.entries = t.entries ∧
      t.frames.val <+: r.frames.val ∧
      (∀ (n : Nat) (o : Option Usize), t.slots.val[n]? = some o → r.slots.val[n]? = some o) ∧
      ∃ i : Usize, i.val + 1 = r.frames.val.length ∧
        IsInstance plan.program r.frames.val i d origin outer part := by
  obtain ⟨f, g, k, i, hk, hpair, hfr, hfb, hgb⟩ := hr.frames
  have hnoP : ∀ place, origin ≠ .Predicate place := by
    intro place ho
    rcases hm.made with ⟨h, -⟩ | ⟨pl, _, _, _, h, -⟩ <;> rw [h] at ho <;> cases ho
  have hfok := hm.ok hs.premises hok.made.each hok.made.tree hk hpair (root_extend _ hok.made.root)
  have hb := bases_two hok.bases hok.length hfb hgb
  have hgrow := hok.grow [f, g] pending' hfok hb
    (count := sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (by simp [hpair.fScope, hpair.gScope])
    (by
      intro frame hmem place ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rw [hpair.fOrigin] at ho; exact horigin place ho
      · rw [hpair.gOrigin] at ho; exact horigin place ho)
    hsub
    (by
      intro frame hmem place ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rw [hpair.fOrigin] at ho; exact absurd ho (hnoP place)
      · rw [hpair.gOrigin] at ho; exact absurd ho (hnoP place))
  refine ⟨?_, hr.entries, ?_, ?_, i, ?_, ?_⟩
  · unfold TableIs
    rw [hfr, hr.entries, hr.slots]
    exact hgrow
  · rw [hfr]; exact List.prefix_append _ _
  · intro n o hn
    rw [hr.slots]
    exact get_extend _ hn
  · rw [hfr]; simp [hpair.next, hk]
  · rw [hfr]; exact hpair.isInstance hm.definition hk

/-- The slots that the frames of an instance need. -/
theorem pair_room (hs : Setting plan request owners) (hok : TableIs plan request owners pending t)
    {d : Usize} {definition : Definition} {origin : Origin} {outer : List Binding}
    {part : Option Usize}
    (hm : Making plan.program request owners t.frames.val d definition origin outer part) :
    t.slots.val.length + sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val ≤ plan.bound.val := by
  have v : alloc.vec.Vec Binding := alloc.vec.Vec.new Binding
  have ht := hm.tree hs.premises hok.made.tree
    (f := ⟨definition.provider_scope, 0#usize, origin, v, none, part, 0#usize⟩)
    (g := ⟨definition.scope, 0#usize, origin, v, none, part, 0#usize⟩) rfl rfl rfl rfl
  have := places_bound hs.premises ht hs.bound
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil] at this
  rw [← hok.length] at this
  omega

theorem child_part_spec (hs : Setting plan request owners) {frame : Frame} {scope : Scope}
    {i : Nat} (hf : FrameOk plan.program request owners t.frames.val i frame scope) {e : Usize}
    {application : Application} (ha : ApplicationScoped plan.program e scope application)
    (hd : appliedBy plan.program e = some application.definition) :
    frames.child_part request frame.part application.name ⦃ r =>
      r = (do
        let n ← frame.part
        let part ← request.parts.val[n.val]?
        let child ← part.children.val[application.name.val]?
        child) ∧
      ∀ n, r = some n → ∃ q owner, request.parts.val[n.val]? = some q ∧
        owners[n.val]? = some owner ∧ owner.definition = some application.definition ∧
        owner.application = some e ⦄ := by
  unfold frames.child_part
  cases hp : frame.part with
  | none => simp
  | some n =>
    obtain ⟨q, owner, hq, ho, hod, -⟩ := hf.part n hp
    obtain ⟨hql, hqe⟩ := List.getElem?_eq_some_iff.mp hq
    have hfit := hs.owners.fits n.val q owner hq ho
    have hname : (ownApplications plan.program owner)[application.name.val]? = some e := by
      unfold ownApplications
      rw [hod]
      unfold ApplicationScoped at ha
      cases hdo : definitionOf scope with
      | none => rw [hdo] at ha; exact ha.2
      | some d =>
        rw [hdo] at ha
        obtain ⟨-, definition, h1, h2⟩ := ha
        simp only [h1]
        exact h2
    have hnl : application.name.val < q.children.val.length := by
      rw [hfit.1]
      exact (List.getElem?_eq_some_iff.mp hname).1
    simp only
    step as ⟨q', hq'⟩
    rw [hqe] at hq'
    subst hq'
    step as ⟨c, hc⟩
    have hc' : q'.children.val[application.name.val]? = some c := by
      rw [List.getElem?_eq_getElem hnl, hc]
    refine ⟨?_, ?_⟩
    · simp [hq, hc']
    · intro m hm
      subst hm
      have hchild : childOf request n.val application.name.val = some m := by
        unfold childOf
        simp [hq, hc']
      obtain ⟨e', d', h1, h2, h3⟩ := hs.owners.child n.val application.name.val m owner hchild ho
      rw [hname] at h1
      have he := Option.some.inj h1
      subst he
      rw [hd] at h2
      have hde := Option.some.inj h2
      subst hde
      have hml := (List.getElem?_eq_some_iff.mp h3).1
      rw [hs.owners.length] at hml
      exact ⟨_, _, List.getElem?_eq_getElem hml, h3, rfl, rfl⟩

/-- The table with the frames of an application's instance. -/
theorem add_application_spec (hs : Setting plan request owners)
    (hok : TableIs plan request owners pending t) {place : Place} {node : Node}
    {application : Application} (hn : plan.program.terms.val[place.term.val]? = some node)
    (ht : node.term = .Apply application) (hv : Valid plan.program t.frames.val place)
    (habs : ∀ e ∈ t.entries.val, e.place ≠ place) (hpend : place ∉ pending)
    (hroom : t.entries.val.length + pending.length + 1 ≤ plan.bound.val) :
    frames.add_application plan request t place application ⦃ r =>
      TableIs plan request owners (place :: pending) r ∧ r.entries = t.entries ∧
      t.frames.val <+: r.frames.val ∧
      (∀ (n : Nat) (o : Option Usize), t.slots.val[n]? = some o → r.slots.val[n]? = some o) ∧
      ∃ i : Usize, ∃ frame, i.val + 1 = r.frames.val.length ∧
        t.frames.val[place.frame.val]? = some frame ∧
        IsInstance plan.program r.frames.val i application.definition (.Application place)
          (Rules.bind application.providers.val place.frame frame.implicits.val)
          (do
            let n ← frame.part
            let part ← request.parts.val[n.val]?
            let child ← part.children.val[application.name.val]?
            child) ⦄ := by
  obtain ⟨frame, node', hf, hn', hsc⟩ := hv
  rw [hn] at hn'
  have hnn := Option.some.inj hn'
  subst hnn
  obtain ⟨scope, hfo⟩ := hok.made.each _ _ hf
  obtain ⟨⟨scope', hscope', -, hsc1⟩, ⟨-, hra⟩, hty⟩ := premises_term hs.premises hn
  rw [ht] at hsc1 hra
  simp only [Typed, ht] at hty
  obtain ⟨has, hps, callee, hcallee, hargs⟩ := hsc1
  obtain ⟨hpr, -⟩ := hra
  obtain ⟨-, hpt, -⟩ := hty
  have hss : scope' = scope := by
    have h1 := hfo.atScope
    unfold scopeAt at h1
    rw [hsc, hscope'] at h1
    exact Option.some.inj h1
  subst hss
  have happ : appliedBy plan.program place.term = some application.definition := by
    unfold appliedBy
    simp [hn, ht]
  unfold frames.add_application
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  step as ⟨caller, hcaller⟩
  rw [hfe] at hcaller
  subst hcaller
  have hb := bind_spec (alloc.vec.Vec.deref application.providers) place.frame
    (alloc.vec.Vec.deref caller.implicits)
  step with hb as ⟨implicits, himp⟩
  rw [deref_val, deref_val] at himp
  have hcp := child_part_spec hs hfo has happ
  step with hcp as ⟨part, hpart, hpartOk⟩
  have hm : Making plan.program request owners t.frames.val application.definition callee
      (.Application place) implicits.val part := by
    refine ⟨hcallee, ?_, ?_, .inr ⟨place, node, application, caller, rfl, hn, ht, rfl, hf, hsc⟩, ?_⟩
    · rw [himp]
      exact hfo.bindings.bind hf hsc hps hpr hpt
    · intro n hpn
      obtain ⟨q, owner, h1, h2, h3, h4⟩ := hpartOk n hpn
      exact ⟨q, owner, h1, h2, h3, h4⟩
    · intro pl hpl j fr hj ho
      injection hpl with hpl
      subst hpl
      rcases hok.instances j fr place hj ho with ⟨e, he, hep⟩ | hp
      · exact habs e he hep
      · exact hpend hp
  have hcnt := hok.count
  have hsmall := hs.small
  have hroom2 := pair_room hs hok hm
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hai := add_instance_spec hs.premises hs.layout t hcallee (.Application place) implicits part
    (by omega) (by omega)
  refine spec_mono hai fun r hr => ?_
  obtain ⟨h1, h2, h3, h4, i, h5, h6⟩ := paired_table hs hok hm (place :: pending)
    (fun x hx => List.mem_cons_of_mem _ hx)
    (fun pl hpl => by injection hpl with hpl; subst hpl; exact List.mem_cons_self)
    (by simp only [List.length_cons]; omega) hr
  refine ⟨h1, h2, h3, h4, i, caller, h5, hf, ?_⟩
  rw [← hpart, ← himp]
  exact h6

/-- The table of the root (7.2). -/
theorem root_table_spec (hs : Setting plan request owners) :
    frames.root_table plan ⦃ r => TableIs plan request owners [] r ∧ r.entries.val = [] ⦄ := by
  unfold frames.root_table
  obtain ⟨⟨hscope0, hroot, -⟩, -⟩ := premises_root hs.premises
  have hrb := root_bindings_spec plan.program
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hsmall := hs.small
  obtain ⟨definition, hdef⟩ : ∃ definition,
      plan.program.definitions.val[plan.program.root.val]? = some definition :=
    ⟨_, List.getElem?_eq_getElem hroot⟩
  have hparts0 : 0 < request.parts.val.length := by
    have := (List.getElem?_eq_some_iff.mp hs.owners.root).1
    rw [hs.owners.length] at this
    exact this
  have hparts1 : 1 < request.parts.val.length := by
    have := (List.getElem?_eq_some_iff.mp hs.owners.instance').1
    rw [hs.owners.length] at this
    exact this
  -- what holds of the frame of the root binding terms
  have hfirst : ∀ r : Frame, r.scope = 0#usize → r.origin = .Root →
      r.implicits.val = rootBindings plan.program → r.part = some 0#usize →
      (∀ (i : Nat) frame, [r][i]? = some frame →
        ∃ scope, FrameOk plan.program request owners [r] i frame scope) ∧
      FrameTree plan.program [r] ∧
      Making plan.program request owners [r] plan.program.root definition .Root
        (rootBindings plan.program) (some 1#usize) := by
    intro r h1 h2 h3 h4
    have hat : scopeAt plan.program r = some .Root := by
      rw [scopeAt, h1]; exact hscope0
    have hone : ∀ (i : Nat) frame, [r][i]? = some frame → frame = r ∧ i = 0 := by
      intro i frame hi
      have hl := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_singleton] at hl
      have : i = 0 := by omega
      subst this
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      exact ⟨hi.symm, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i frame hi
      obtain ⟨rfl, rfl⟩ := hone i frame hi
      refine ⟨.Root, hat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro d hd; simp [definitionOf] at hd
      · intro d hd; simp at hd
      · rw [h3]; exact (rootBindings_ok _ [frame]).count
      · rw [h3]; exact (rootBindings_ok _ _).bound
      · intro n hn
        rw [h4] at hn
        injection hn with hn
        subst hn
        refine ⟨_, _, List.getElem?_eq_getElem hparts0, hs.owners.root, rfl, ?_⟩
        intro d hd; simp at hd
      · intro place ho; rw [h2] at ho; simp at ho
      · intro d x hd; simp at hd
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro frame hf
        rw [List.mem_singleton.mp hf, hat]; simp
      · intro i frame hi _; exact (hone i frame hi).2
      · intro i frame d hi hsc
        rw [(hone i frame hi).1, hat] at hsc; simp at hsc
      · intro i j frame frame' d d' place hi _ hsc
        rw [(hone i frame hi).1, hat] at hsc; simp at hsc
      · intro i frame d hi hsc
        rw [(hone i frame hi).1, hat] at hsc; simp at hsc
      · intro i frame d x hi hsc
        rw [(hone i frame hi).1, hat] at hsc; simp at hsc
      · intro i j frame frame' place hi _ ho
        rw [(hone i frame hi).1, h2] at ho; simp at ho
    · refine ⟨hdef, rootBindings_ok _ _, ?_, .inl ⟨rfl, rfl, rfl⟩, ?_⟩
      · intro n hn
        injection hn with hn
        subst hn
        exact ⟨_, _, List.getElem?_eq_getElem hparts1, hs.owners.instance', rfl, rfl⟩
      · intro place ho; simp at ho
  step with hrb as ⟨v, hv⟩
  -- the slots
  have hroomAll : sizeOf plan.program 0 + sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val ≤ plan.bound.val := by
    obtain ⟨-, htree, hm⟩ := hfirst ⟨0#usize, 2#usize, .Root, v, none, some 0#usize, 0#usize⟩
      rfl rfl hv rfl
    have ht := hm.tree hs.premises htree
      (f := ⟨definition.provider_scope, 0#usize, .Root, v, none, none, 0#usize⟩)
      (g := ⟨definition.scope, 0#usize, .Root, v, none, none, 0#usize⟩) rfl rfl rfl rfl
    have := places_bound hs.premises ht hs.bound
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at this
    have h0 : (0#usize).val = 0 := by simp
    rw [h0] at this
    omega
  have h1 := add_frame_spec hs.layout
    ⟨alloc.vec.Vec.new Frame, alloc.vec.Vec.new Entry, alloc.vec.Vec.new (Option Usize)⟩
    ⟨0#usize, 2#usize, .Root, v, none, some 0#usize, 0#usize⟩
    (List.getElem?_eq_some_iff.mp hscope0).1 (by simp; omega) (by simp; omega)
  step with h1 as ⟨t1, he1, hf1, hs1⟩
  have hnf : (alloc.vec.Vec.new Frame).val = [] := by simp
  have hns : (alloc.vec.Vec.new (Option Usize)).val = [] := by simp
  simp only [hnf, hns, List.nil_append] at hf1 hs1
  have hrb2 := root_bindings_spec plan.program
  step with hrb2 as ⟨v1, hv1⟩
  have hl1 : t1.frames.val.length = 1 := by rw [hf1]; rfl
  have hl2 : t1.slots.val.length = sizeOf plan.program 0 := by rw [hs1]; simp
  have hai := add_instance_spec hs.premises hs.layout t1 hdef .Root v1 (some 1#usize)
    (by omega) (by omega)
  refine spec_mono hai fun r hr => ?_
  obtain ⟨f, g, k, i, hk, hpair, hfr, hfb, hgb⟩ := hr.frames
  rw [hv1] at hpair
  obtain ⟨r0, hr0⟩ : ∃ r0 : Frame, t1.frames.val = [r0] ∧ r0.scope = 0#usize ∧ r0.origin = .Root ∧
      r0.implicits.val = rootBindings plan.program ∧ r0.part = some 0#usize ∧ r0.base.val = 0 :=
    ⟨_, hf1, rfl, rfl, hv, rfl, by simp⟩
  obtain ⟨hr0f, hr1, hr2, hr3, hr4, hr5⟩ := hr0
  obtain ⟨heach, htree, hm⟩ := hfirst r0 hr1 hr2 hr3 hr4
  rw [hr0f] at hfr hk
  have hisr : IsRoot plan.program ([r0] ++ [f, g]) := by
    refine ⟨⟨r0, rfl, hr1, hr3, hr4⟩, ?_⟩
    have hi : i = 2#usize := by
      have := hpair.next
      rw [hk] at this
      scalar_tac
    have := hpair.isInstance hdef hk
    rwa [hi] at this
  have hfok := hm.ok hs.premises heach htree hk hpair hisr
  have hbase : BasesOk plan.program [r0] := ⟨by
    intro j frame hj
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_singleton] at hl
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simpa using hr5⟩
  have hb := bases_two hbase (n := t1.slots.val.length)
    (by rw [hl2]; simp [hr1]) hfb hgb
  have hent : r.entries.val = [] := by rw [hr.entries, he1]; simp
  have hslots : r.slots.val = List.replicate (sizeOf plan.program 0 +
      (sizeOf plan.program definition.provider_scope.val +
        sizeOf plan.program definition.scope.val)) none := by
    rw [hr.slots, hs1, List.replicate_append_replicate]
  refine ⟨?_, hent⟩
  unfold TableIs
  rw [hfr, hent, hslots]
  refine ⟨hfok, hb, by simp, ?_, by simp, by simp, ?_, by simp, by simp, by simp, by simp, ?_, ?_⟩
  · simp [hr1, hpair.fScope, hpair.gScope]
  · intro n u hu
    have := List.mem_of_getElem? hu
    rw [List.mem_replicate] at this
    simp at this
  · intro j frame place hj ho
    exfalso
    have hmem := List.mem_of_getElem? hj
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [hr2] at ho; simp at ho
    · rw [hpair.fOrigin] at ho; simp at ho
    · rw [hpair.gOrigin] at ho; simp at ho
  · intro j frame place hj ho
    exfalso
    have hmem := List.mem_of_getElem? hj
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [hr2] at ho; simp at ho
    · rw [hpair.fOrigin] at ho; simp at ho
    · rw [hpair.gOrigin] at ho; simp at ho

/-- The table with the frame for the predicates of a parameter. -/
theorem add_predicates_spec (hs : Setting plan request owners)
    (hok : TableIs plan request owners pending t) {place : Place} {frame : Frame}
    {d x : Usize} {definition : Definition} {parameter : Parameter}
    (hf : t.frames.val[place.frame.val]? = some frame)
    (hsc : scopeAt plan.program frame = some (.Definition d))
    (hd : plan.program.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter)
    (hterm : place.term = parameter.term) (v : Value)
    (hv : ValueIs plan.program t.frames.val v parameter.declared)
    (habs : ∀ e ∈ t.entries.val, e.place ≠ place) (hpend : place ∉ pending)
    (hroom : t.entries.val.length + pending.length + 1 ≤ plan.bound.val) :
    frames.add_predicates plan t place parameter.scope v ⦃ r =>
      TableIs plan request owners (place :: pending) r ∧ r.entries = t.entries ∧
      t.frames.val <+: r.frames.val ∧
      (∀ (n : Nat) (o : Option Usize), t.slots.val[n]? = some o → r.slots.val[n]? = some o) ∧
      ∃ k : Usize, k.val + 1 = r.frames.val.length ∧
        IsPredicate r.frames.val k place parameter.scope (val v) ⦄ := by
  unfold frames.add_predicates
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨scope, hfo⟩ := hok.made.each _ _ hf
  have hscope : scope = .Definition d := by
    have := hfo.atScope
    rw [hsc] at this
    exact (Option.some.inj this).symm
  subst hscope
  obtain ⟨⟨hs1, hs2, -, hparams, -⟩, -, -⟩ := premises_definition hs.premises hd
  obtain ⟨⟨own, hown, -, -⟩, -, hps, -⟩ := hparams x parameter hx
  step as ⟨inst, hinst⟩
  rw [hfe] at hinst
  subst hinst
  have hbc : alloc.vec.CloneVec.clone Binding.Insts.CoreCloneClone inst.implicits
      ⦃ r => r = inst.implicits ⦄ := by
    rw [vec_clone (fun _ => rfl)]; simp
  step with hbc as ⟨b, hb⟩
  subst hb
  have hself : inst.instance = place.frame := by
    have := hfo.own d rfl
    scalar_tac
  -- the new frame
  have key : ∀ pf : Frame, pf.scope = parameter.scope → pf.instance = place.frame →
      pf.origin = .Predicate place → pf.implicits = inst.implicits → pf.binder = some v →
      pf.part = inst.part → FramesOk plan.program request owners (t.frames.val ++ [pf]) := by
    intro pf h1 h2 h3 h4 h5 h6
    have hat : scopeAt plan.program pf = some (.Predicate d x) := by rw [scopeAt, h1]; exact hps
    refine ⟨root_extend _ hok.made.root, ?_, ?_⟩
    · intro j frame hj
      rcases get_one hj with hj | ⟨hj', rfl⟩
      · obtain ⟨scope, h⟩ := hok.made.each j frame hj
        exact ⟨scope, h.extend _⟩
      · refine ⟨.Predicate d x, hat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro d' hd'
          simp only [definitionOf, Option.some.injEq] at hd'
          subst hd'
          refine ⟨inst, definition, by rw [h2]; exact get_extend _ hf, by rw [h2, hself], hd, ?_,
            h6.symm⟩
          obtain ⟨inst', def', e1, e2, e3, e4, e5⟩ := hfo.instance' d rfl
          rw [hd] at e3
          have hdd := Option.some.inj e3
          subst hdd
          rw [hself, hf] at e1
          have hii := Option.some.inj e1
          subst hii
          exact e4
        · intro d' hd'; simp at hd'
        · rw [h4]; exact hfo.count
        · rw [h4]; exact (hfo.bindings.extend _).bound
        · intro n hn
          rw [h6] at hn
          obtain ⟨q, owner, e1, e2, e3, e4⟩ := hfo.part n hn
          exact ⟨q, owner, e1, e2, e3, fun d' hd' => by simp at hd'⟩
        · intro pl ho; rw [h3] at ho; simp at ho
        · intro d' x' hd'
          simp only [Scope.Predicate.injEq] at hd'
          obtain ⟨rfl, rfl⟩ := hd'
          exact ⟨v, definition, parameter, h5, hd, hx, hv.extend _⟩
    · have ht := hok.made.tree
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro frame hfr
        simp only [List.mem_append, List.mem_singleton] at hfr
        rcases hfr with hfr | rfl
        · exact ht.scope frame hfr
        · rw [hat]; simp
      · intro j frame hj hs'
        rcases get_one hj with hj | ⟨-, rfl⟩
        · exact ht.root j frame hj hs'
        · rw [hat] at hs'; simp at hs'
      · intro j frame d' hj hs'
        rcases get_one hj with hj | ⟨-, rfl⟩
        · rcases ht.instance' j frame d' hj hs' with h | ⟨pl, node, app, c, e1, e2, e3, e4, e5, e6⟩
          · exact .inl h
          · exact .inr ⟨pl, node, app, c, e1, e2, e3, e4, get_extend _ e5, e6⟩
        · rw [hat] at hs'; simp at hs'
      · intro i' j' frame frame' d1 d2 pl hi hj e1 e2 e3 e4
        rcases get_one hi with hi | ⟨-, rfl⟩
        · rcases get_one hj with hj | ⟨-, rfl⟩
          · exact ht.once i' j' frame frame' d1 d2 pl hi hj e1 e2 e3 e4
          · rw [hat] at e2; simp at e2
        · rw [hat] at e1; simp at e1
      · intro j frame d' hj hs'
        rcases get_one hj with hj | ⟨-, rfl⟩
        · obtain ⟨frame', e1, e2⟩ := ht.provider j frame d' hj hs'
          exact ⟨frame', get_extend _ e1, e2⟩
        · rw [hat] at hs'; simp at hs'
      · intro j frame d' x' hj hs'
        rcases get_one hj with hj | ⟨-, rfl⟩
        · obtain ⟨pl, fr, df, pm, e1, e2, e3⟩ := ht.predicate j frame d' x' hj hs'
          exact ⟨pl, fr, df, pm, e1, get_extend _ e2, e3⟩
        · rw [hat] at hs'
          simp only [Option.some.injEq, Scope.Predicate.injEq] at hs'
          obtain ⟨rfl, rfl⟩ := hs'
          exact ⟨place, inst, definition, parameter, h3, get_extend _ hf, hsc, hd, hx, hterm⟩
      · have hno : ∀ (j : Nat) frame', t.frames.val[j]? = some frame' →
            frame'.origin ≠ .Predicate place := by
          intro j frame' hj ho
          rcases hok.predicates j frame' place hj ho with ⟨e, he, hep⟩ | hp
          · exact habs e he hep
          · exact hpend hp
        intro i' j' frame frame' pl hi hj e1 e2
        rcases get_one hi with hi | ⟨hi', hfi⟩ <;> rcases get_one hj with hj | ⟨hj', hfj⟩
        · exact ht.predicateOnce i' j' frame frame' pl hi hj e1 e2
        · rw [hfj, h3] at e2
          injection e2 with e2
          subst e2
          exact absurd e1 (hno i' frame hi)
        · rw [hfi, h3] at e1
          injection e1 with e1
          subst e1
          exact absurd e2 (hno j' frame' hj)
        · omega
  have hcnt := hok.count
  have hsmall := hs.small
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hroom2 : t.slots.val.length + sizeOf plan.program parameter.scope.val ≤ plan.bound.val := by
    have := key ⟨parameter.scope, place.frame, .Predicate place, inst.implicits, some v, inst.part,
      0#usize⟩ rfl rfl rfl rfl rfl rfl
    have := places_bound hs.premises this.tree hs.bound
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil] at this
    rw [← hok.length] at this
    omega
  have haf := add_frame_spec hs.layout t
    ⟨parameter.scope, place.frame, .Predicate place, inst.implicits, some v, inst.part, 0#usize⟩
    (List.getElem?_eq_some_iff.mp hps).1 (by omega) (by simp only; omega)
  refine spec_mono haf fun r hr => ?_
  obtain ⟨h1, h2, h3⟩ := hr
  simp only at h3
  have hfok := key ⟨parameter.scope, place.frame, .Predicate place, inst.implicits, some v,
    inst.part, alloc.vec.Vec.len t.slots⟩ rfl rfl rfl rfl rfl rfl
  have hb := bases_one hok.bases hok.length (f := ⟨parameter.scope, place.frame, .Predicate place,
    inst.implicits, some v, inst.part, alloc.vec.Vec.len t.slots⟩) (by simp)
  have hgrow := hok.grow _ (place :: pending) hfok hb (count := sizeOf plan.program parameter.scope.val)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (by simp)
    (by intro frame hmem pl ho; rw [List.mem_singleton.mp hmem] at ho; simp at ho)
    (fun x hx => List.mem_cons_of_mem _ hx)
    (by
      intro frame hmem pl ho
      rw [List.mem_singleton.mp hmem] at ho
      injection ho with ho
      subst ho
      exact List.mem_cons_self)
  refine ⟨?_, h1, ?_, ?_, alloc.vec.Vec.len t.frames, ?_, ?_⟩
  · unfold TableIs
    rw [h2, h1, h3]
    exact hgrow
  · rw [h2]; exact List.prefix_append _ _
  · intro n o hn
    rw [h3]; exact get_extend _ hn
  · rw [h2]; simp
  · refine ⟨⟨parameter.scope, place.frame, .Predicate place, inst.implicits, some v, inst.part,
      alloc.vec.Vec.len t.slots⟩, inst, ?_, ?_, rfl, rfl, rfl, rfl, rfl, v, rfl, rfl⟩
    · rw [h2]; simp
    · rw [h2]; exact get_extend _ hf

end Lemma.Proofs
