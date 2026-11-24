import Proofs.Lists
import Proofs.Loops
import Proofs.Room

/-! The functions that make frames (`core/src/frames.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables Specification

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
    frames.bind bs frame outer ⦃ r => r.val = Specification.bind bs.val frame outer.val ⦄ := by
  unfold frames.bind frames.bind_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Binding × Usize) => outer.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ outer.val.length ∧
      q.1.val = Specification.bind bs.val frame (outer.val.take q.2.val))
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold frames.bind_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hi' : i.val < outer.val.length := by scalar_tac
      have hlen : v.val.length = i.val := by
        rw [hv, Specification.bind, List.length_mapIdx, List.length_take]; omega
      have hcap := outer.property
      have : v.length < Usize.max := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨n, hn⟩
      step as ⟨v', hv'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi'', List.take_succ_eq_append_getElem hi']
      unfold Specification.bind
      rw [List.mapIdx_append]
      simp only [List.mapIdx_cons, List.mapIdx_nil, List.length_take]
      rw [Nat.min_eq_left hi, Nat.zero_add, hn, hb]
      rfl
    · have : i.val = outer.val.length := by scalar_tac
      simpa [this] using hv
  · simp [Specification.bind]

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
    (outer : List Binding) (part : Option Usize) (depth : Nat) : Prop where
  entries : t'.entries = t.entries
  frames : ∃ f g k i, k.val = t.frames.val.length ∧
    Pair definition origin outer part depth f g k i ∧
    t'.frames.val = t.frames.val ++ [f, g] ∧
    f.base.val = t.slots.val.length ∧
    g.base.val = t.slots.val.length + sizeOf plan.program f.scope.val
  slots : t'.slots.val = t.slots.val ++ List.replicate
    (sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val) none

theorem add_instance_spec {plan : Plan} (hp : ∀ site, failing plan.program site = none)
    (hl : IsLayout plan.program plan.layout) (t : tables.Table) {d : Usize}
    {definition : Definition} (hd : plan.program.definitions.val[d.val]? = some definition)
    (making : frames.Making) (implicits : alloc.vec.Vec Binding) (part : Option Usize)
    (hf : 2 * t.frames.val.length + 2 ≤ Usize.max)
    (hs : t.slots.val.length + sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val ≤ Usize.max) :
    frames.add_instance plan t d making implicits part ⦃ r =>
      Paired plan t r definition making.origin implicits.val part making.depth.val ⦄ := by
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
  step as ⟨dep, hdep⟩
  have h1 := add_frame_spec hl t ⟨def'.provider_scope, i, making.origin, implicits,
    alloc.vec.Vec.new Bound, part, dep, 0#usize⟩
    (List.getElem?_eq_some_iff.mp hs2).1 (by omega) (by simp only; omega)
  step with h1 as ⟨t1, he1, hf1, hs1'⟩
  have hl1 : t1.frames.val.length = t.frames.val.length + 1 := by rw [hf1]; simp
  have hl2 : t1.slots.val.length = t.slots.val.length +
      sizeOf plan.program def'.provider_scope.val := by rw [hs1']; simp
  have h2 := add_frame_spec hl t1 ⟨def'.scope, i, making.origin, inner, alloc.vec.Vec.new Bound,
    part, making.depth, 0#usize⟩
    (List.getElem?_eq_some_iff.mp hs1).1 (by omega) (by simp only; omega)
  step with h2 as ⟨t2, he2, hf2, hs2'⟩
  refine ⟨he2.trans he1, ?_, ?_⟩
  · refine ⟨_, _, alloc.vec.Vec.len t.frames, i, by simp, ?_, by rw [hf2, hf1, List.append_assoc]; rfl,
      by simp, by simp [hl2]⟩
    exact ⟨by simpa using hi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hinner, by simp, by simp,
      by simpa using hdep, rfl⟩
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

theorem get_one {α : Type} {l : List α} {a x : α} {i : Nat} (h : (l ++ [a])[i]? = some x) :
    l[i]? = some x ∨ (i = l.length ∧ x = a) := by
  rcases get_append h with h | ⟨j, rfl, hj⟩
  · exact .inl h
  · match j, hj with
    | 0, hj => exact .inr ⟨rfl, by simpa using hj.symm⟩
    | j + 1, hj => simp at hj

theorem bases_one {p : Program} {fs : List Frame} {f : Frame} {n : Nat}
    (h : BasesOk p fs) (hn : n = (fs.map fun frame => sizeOf p frame.scope.val).sum)
    (hf : f.base.val = n) : BasesOk p (fs ++ [f]) where
  base i frame hi := by
    rcases get_one hi with hi' | ⟨hi', rfl⟩
    · rw [h.base i frame hi', List.take_append_of_le_length
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi').1)]
    · rw [hf, hn, hi', List.take_append_of_le_length (le_refl _), List.take_length]

/-- A table with more frames, of the same entries. -/
structure Grown (t r : tables.Table) : Prop where
  entries : r.entries = t.entries
  frames : t.frames.val <+: r.frames.val
  slots : ∀ (n : Nat) (o : Option Usize), t.slots.val[n]? = some o → r.slots.val[n]? = some o

theorem Grown.refl (t : tables.Table) : Grown t t :=
  ⟨rfl, List.prefix_refl _, fun _ _ h => h⟩

theorem Grown.trans {t r s : tables.Table} (h : Grown t r) (h' : Grown r s) : Grown t s :=
  ⟨h'.entries.trans h.entries, h.frames.trans h'.frames, fun n o ho => h'.slots n o (h.slots n o ho)⟩

/-- No frame is made for a place that has no entry and is not pending. -/
theorem no_origin (hok : TableIs plan request pending t) {place : Place}
    (habs : ∀ e ∈ t.entries.val, e.place ≠ place) (hpend : place ∉ pending) :
    ∀ frame ∈ t.frames.val, originPlace frame.origin ≠ some place := by
  intro frame hf ho
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hf
  rcases hok.origins i frame place hi ho with ⟨e, he, hep⟩ | hp
  · exact habs e he hep
  · exact hpend hp

/-- A table after the frames of an instance are made. -/
theorem paired_table (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    {d : Usize} {definition : Definition} {origin : Origin} {outer : List Binding}
    {part : Option Usize} {depth : Nat}
    (hm : Making plan.program request t.frames.val d definition origin outer part depth)
    (horigin : ∀ place, originPlace origin = some place → place ∈ pending)
    {r : tables.Table} (hr : Paired plan t r definition origin outer part depth) :
    TableIs plan request pending r ∧ Grown t r ∧
      ∃ i : Usize, i.val = t.frames.val.length + 1 ∧ r.frames.val.length = i.val + 1 ∧
        IsInstance plan.program r.frames.val i d origin outer part := by
  obtain ⟨f, g, k, i, hk, hpair, hfr, hfb, hgb⟩ := hr.frames
  have hfok := hm.ok hs.premises hok.made.each hok.made.tree hok.made.formed hk hpair (root_extend _ hok.made.root)
  have hb := bases_two hok.bases hok.length hfb hgb
  have hgrow := hok.grow [f, g] hfok hb
    (count := sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val)
    (by simp [hpair.fScope, hpair.gScope])
    (by
      intro frame hmem place ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rw [hpair.fOrigin] at ho; exact horigin place ho
      · rw [hpair.gOrigin] at ho; exact horigin place ho)
    (by
      intro k frame hk' hl
      rw [List.getElem?_append_right hl] at hk'
      have hfr := List.mem_of_getElem? hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfr
      have ho : frame.origin = origin := by
        rcases hfr with rfl | rfl
        · exact hpair.fOrigin
        · exact hpair.gOrigin
      have hmade := hm.made
      refine .other (fun pl j h => ?_) fun pl h => ?_
      · rw [ho] at h
        rw [h] at hmade
        exact hmade
      · rw [ho] at h
        rw [h] at hmade
        exact hmade)
  refine ⟨?_, ⟨hr.entries, ?_, ?_⟩, i, by rw [hpair.next, hk], ?_, ?_⟩
  · unfold TableIs
    rw [hfr, hr.entries, hr.slots]
    exact hgrow
  · rw [hfr]; exact List.prefix_append _ _
  · intro n o hn
    rw [hr.slots]
    exact get_extend _ hn
  · rw [hfr]; simp [hpair.next, hk]
  · rw [hfr]; exact hpair.isInstance hm.definitionIs hk

/-- The frames and the slots that an instance needs. -/
theorem pair_room (hs : Setting plan request owners) {fs old : List Frame} {es : List Entry}
    (hfill : Filled plan.program request old es)
    (hext : Extended plan.program request old es fs) {d : Usize} {definition : Definition}
    {origin : Origin} {outer : List Binding} {part : Option Usize} {depth : Nat}
    (hm : Making plan.program request fs d definition origin outer part depth) :
    fs.length + 2 + ((fs.map fun frame => sizeOf plan.program frame.scope.val).sum +
      (sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val)) ≤ plan.bound.val := by
  have ht := hm.tree hs.premises hext.tree
    (f := ⟨definition.provider_scope, 0#usize, origin, alloc.vec.Vec.new Binding,
      alloc.vec.Vec.new Bound, part, 0#usize, 0#usize⟩)
    (g := ⟨definition.scope, 0#usize, origin, alloc.vec.Vec.new Binding,
      alloc.vec.Vec.new Bound, part, 0#usize, 0#usize⟩) rfl rfl rfl rfl rfl rfl
  have hmade := hm.made
  have := tree_room hs hfill (hext.add ht fun f hf pl j ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    have : origin = .Element pl j := by rcases hf with rfl | rfl <;> exact ho
    rw [this] at hmade
    exact hmade)
  simpa using this

theorem child_part_spec (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    {frame : Frame} {scope : Scope} {i : Nat} (hf : t.frames.val[i]? = some frame)
    (hsc : scopeAt plan.program frame = some scope) {e : Usize}
    {application : Application} (ha : ApplicationScoped plan.program e scope application) :
    frames.child_part request frame.part application.name ⦃ r =>
      r = (do
        let n ← frame.part
        let part ← request.parts.val[n.val]?
        let child ← part.children.val[application.name.val]?
        child) ∧
      ∀ m, r = some m → ∃ n, frame.part = some n ∧
        childOf request n.val application.name.val = some m ⦄ := by
  unfold frames.child_part
  cases hp : frame.part with
  | none => simp
  | some n =>
    obtain ⟨q, owner, hq, ho, hod⟩ := frame_owner hs hok hf hsc hp
    obtain ⟨hql, hqe⟩ := List.getElem?_eq_some_iff.mp hq
    have hfit := hs.owners.fits n.val q owner hq ho
    have hname : (ownApplications plan.program owner)[application.name.val]? = some e := by
      unfold ownApplications
      rw [hod]
      have ha := ha.2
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
      refine ⟨n, rfl, ?_⟩
      unfold childOf
      simp [hq, hc']

/-- The table with the frames of an application's instance. -/
theorem add_application_spec (hs : Setting plan request owners)
    (hok : TableIs plan request pending t) {place : Place} {node : Node}
    {application : Application} (hn : plan.program.terms.val[place.term.val]? = some node)
    (ht : node.term = .Apply application) (hv : Valid plan.program t.frames.val place)
    (habs : ∀ e ∈ t.entries.val, e.place ≠ place) (hpend : place ∉ pending) :
    frames.add_application plan request t place application ⦃ r =>
      TableIs plan request (place :: pending) r ∧ Grown t r ∧
      ∃ i : Usize, ∃ frame, i.val + 1 = r.frames.val.length ∧
        t.frames.val[place.frame.val]? = some frame ∧
        IsInstance plan.program r.frames.val i application.definition (.Application place)
          (Specification.bind application.providers.val place.frame frame.implicits.val)
          (do
            let n ← frame.part
            let part ← request.parts.val[n.val]?
            let child ← part.children.val[application.name.val]?
            child) ⦄ := by
  obtain ⟨frame, node', hf, hn', hsc⟩ := hv
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨scope, hfo⟩ := hok.made.each _ _ hf
  obtain ⟨⟨scope', hscope', -, hsc1⟩, ⟨-, hra⟩, -, hty⟩ := premises_term hs.premises hn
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
  unfold frames.add_application
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  step as ⟨caller, hcaller⟩
  rw [hfe] at hcaller
  subst hcaller
  have hb := bind_spec (alloc.vec.Vec.deref application.providers) place.frame
    (alloc.vec.Vec.deref caller.implicits)
  step with hb as ⟨implicits, himp⟩
  rw [deref_val, deref_val] at himp
  have hcp := child_part_spec hs hok hf hfo.atScope has
  step with hcp as ⟨part, hpart, hpartOk⟩
  have hnew := no_origin hok habs hpend
  have hok' : TableIs plan request (place :: pending) t :=
    hok.pend fun x hx => List.mem_cons_of_mem _ hx
  have hm : Making plan.program request t.frames.val application.definition callee
      (.Application place) implicits.val part (2 * place.frame.val + 1) := by
    refine ⟨hcallee, ?_, ⟨node, application, caller, hn, ht, rfl, hf,
      (List.getElem?_eq_some_iff.mp hf).1, hsc, hpartOk⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [himp]
      exact hfo.bindings.bind hf hsc hps hpr hpt
    · intro fr hfr _ ho
      exact hnew fr hfr (by rw [ho]; rfl)
    · omega
    · intro pl h
      injection h with h
      rw [h]
    · intro pl j h; simp at h
    · intro h; simp at h
  have hroom := pair_room hs (TableOk.isFilled hok) (TableOk.extended hok) hm
  rw [← hok.length] at hroom
  have hsmall := hs.small
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hai := add_instance_spec hs.premises hs.layout t hcallee ⟨.Application place, i2⟩ implicits
    part (by omega) (by omega)
  refine spec_mono hai fun r hr => ?_
  simp only [show i2.val = 2 * place.frame.val + 1 by rw [hi2, hi1]] at hr
  obtain ⟨h1, h2, i, h3, h4, h5⟩ := paired_table hs hok' hm
    (fun pl hpl => by
      injection hpl with hpl
      subst hpl
      exact List.mem_cons_self) hr
  refine ⟨h1, h2, i, caller, h4.symm, hf, ?_⟩
  rw [← hpart, ← himp]
  exact h5

/-! ## Rows -/

theorem bindings_clone (v : alloc.vec.Vec Binding) :
    alloc.vec.CloneVec.clone Binding.Insts.CoreCloneClone v ⦃ r => r = v ⦄ := by
  rw [vec_clone (fun _ => rfl)]; simp

/-- What is known of the place of a request value that is of rows. -/
structure RowsAt (plan : Plan) (request : Request) (t : tables.Table) (place : Place)
    (caller : Frame) (d : Usize) (rows : List Usize) : Prop where
  callerAt : t.frames.val[place.frame.val]? = some caller
  rowsAt : ∃ d' definition x parameter n, scopeAt plan.program caller = some (.Definition d') ∧
    plan.program.definitions.val[d'.val]? = some definition ∧
    definition.parameters.val[x]? = some parameter ∧ place.term = parameter.given ∧
    rowDefinition parameter.declared = some d ∧ caller.part = some n ∧
    rowsIn request n.val x = rows

theorem RowsAt.grow {t r : tables.Table} {place : Place} {caller : Frame} {d : Usize}
    {rows : List Usize} (h : RowsAt plan request t place caller d rows) (hg : Grown t r) :
    RowsAt plan request r place caller d rows := by
  obtain ⟨more, hmore⟩ := hg.frames
  exact ⟨by rw [← hmore]; exact get_extend more h.callerAt, h.rowsAt⟩

theorem add_row_spec (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    {place : Place} {caller : Frame} {d : Usize} {rows : Slice Usize}
    (hr : RowsAt plan request t place caller d rows.val) (hpend : place ∈ pending)
    {definition : Definition} (hd : plan.program.definitions.val[d.val]? = some definition)
    (j : Usize) (hj : j.val < rows.val.length)
    (hfresh : ∀ frame ∈ t.frames.val, frame.origin ≠ .Row place j) :
    frames.add_row plan t place d rows j ⦃ r => TableIs plan request pending r ∧ Grown t r ∧
      (∃ f g : Frame, r.frames.val = t.frames.val ++ [f, g] ∧ f.origin = .Row place j ∧
        g.origin = .Row place j) ∧
      ∃ i : Usize, i.val = t.frames.val.length + 1 ∧
        IsInstance plan.program r.frames.val i d (.Row place j) caller.implicits.val
          (some rows.val[j.val]) ⦄ := by
  unfold frames.add_row
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hr.callerAt
  obtain ⟨scope, hfo⟩ := hok.made.each _ _ hr.callerAt
  step as ⟨f, hf⟩
  rw [hfe] at hf
  subst hf
  have hbc := bindings_clone f.implicits
  step with hbc as ⟨v, hv⟩
  subst hv
  step as ⟨m, hm⟩
  obtain ⟨d', def', x, parameter, n, e1, e2, e3, e4, e5, e6, e7⟩ := hr.rowsAt
  have hmk : Making plan.program request t.frames.val d definition (.Row place j) f.implicits.val
      (some m) f.depth.val := by
    refine ⟨hd, hfo.bindings, ⟨f, d', def', x, parameter, n, m, hr.callerAt, hfl, e1, e2, e3, e4, e5,
      e6, rfl, ?_⟩, fun fr hfr _ => hfresh fr hfr, ?_, fun pl h => by simp at h,
      fun pl j h => ?_, fun h => by simp at h⟩
    · rw [e7, List.getElem?_eq_getElem hj, hm]
    · have := hfo.deep.within
      have := hr.callerAt
      omega
    · injection h with h
      subst h
      exact ⟨f, hr.callerAt, rfl⟩
  have hroom := pair_room hs (TableOk.isFilled hok) (TableOk.extended hok) hmk
  rw [← hok.length] at hroom
  have hsmall := hs.small
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hai := add_instance_spec hs.premises hs.layout t hd ⟨.Row place j, f.depth⟩ f.implicits
    (some m) (by omega) (by omega)
  refine spec_mono hai fun r hr' => ?_
  obtain ⟨h1, h2, i, h3, h4, h5⟩ := paired_table hs hok hmk
    (fun pl hpl => by
      injection hpl with hpl
      subst hpl
      exact hpend) hr'
  obtain ⟨f', g', k, i', -, hpair, hfr, -⟩ := hr'.frames
  exact ⟨h1, h2, ⟨f', g', hfr, hpair.fOrigin, hpair.gOrigin⟩, i, h3, hm ▸ h5⟩

/-- The table with the frames of the rows of a request value. -/
theorem add_rows_spec (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    {place : Place} {caller : Frame} {d : Usize} {rows : Slice Usize}
    (hr : RowsAt plan request t place caller d rows.val) (hpend : place ∉ pending)
    (habs : ∀ e ∈ t.entries.val, e.place ≠ place)
    {definition : Definition} (hd : plan.program.definitions.val[d.val]? = some definition) :
    frames.add_rows plan t place d rows ⦃ r =>
      TableIs plan request (place :: pending) r ∧ Grown t r ∧
      r.frames.val.length = t.frames.val.length + 2 * rows.val.length ∧
      ∀ is : List Usize, is.length = rows.val.length →
        (∀ (j : Nat) (i : Usize), is[j]? = some i → i.val = t.frames.val.length + 2 * j + 1) →
        AreRows plan.program r.frames.val is d place caller.implicits.val rows.val ⦄ := by
  unfold frames.add_rows frames.add_rows_loop
  have hnew := no_origin hok habs hpend
  apply loop.spec_decr_nat
    (measure := fun (q : tables.Table × Usize) => rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.val.length ∧
      TableIs plan request (place :: pending) q.1 ∧ Grown t q.1 ∧
      q.1.frames.val.length = t.frames.val.length + 2 * q.2.val ∧
      (∀ frame ∈ q.1.frames.val, ∀ j : Usize, frame.origin = .Row place j → j.val < q.2.val) ∧
      ∀ (j : Usize) (h : j.val < rows.val.length), j.val < q.2.val → ∃ i : Usize,
        i.val = t.frames.val.length + 2 * j.val + 1 ∧
        IsInstance plan.program q.1.frames.val i d (.Row place j) caller.implicits.val
          (some rows.val[j.val]))
  · rintro ⟨u, j⟩ ⟨hj, h1, h2, h3, h4, h5⟩
    unfold frames.add_rows_loop.body
    simp only at hj h1 h2 h3 h4 h5 ⊢
    split_ifs with hc
    · have hj' : j.val < rows.val.length := by scalar_tac
      have har := add_row_spec hs h1 (hr.grow h2) List.mem_cons_self hd j hj'
        (fun frame hf ho => lt_irrefl _ (h4 frame hf j ho))
      step with har as ⟨u', k1, k2, f, g, k6, k7, k8, i, k4, k5⟩
      step as ⟨j', hj''⟩
      refine ⟨by scalar_tac, k1, h2.trans k2, ?_, ?_, ?_, by scalar_tac⟩
      · rw [k6, List.length_append, h3, hj'']; simp; omega
      · intro frame hf q ho
        rw [k6] at hf
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with hf | rfl | rfl
        · have := h4 frame hf q ho; omega
        · rw [k7] at ho
          injection ho with _ ho
          subst ho
          omega
        · rw [k8] at ho
          injection ho with _ ho
          subst ho
          omega
      · intro q hq hql
        rcases Nat.lt_or_ge q.val j.val with hl | hl
        · obtain ⟨i', e1, e2⟩ := h5 q hq hl
          obtain ⟨more, hmore⟩ := k2.frames
          exact ⟨i', e1, hmore ▸ instance_extend more e2⟩
        · obtain rfl : q = j := by scalar_tac
          exact ⟨i, by rw [k4, h3], k5⟩
    · have hjl : j.val = rows.val.length := by scalar_tac
      simp only [spec_ok]
      refine ⟨h1, h2, by rw [h3, hjl], fun is hl his => ⟨hl, fun q i n hi hn => ?_⟩⟩
      have hq := (List.getElem?_eq_some_iff.mp hn).1
      obtain ⟨i', e1, e2⟩ := h5 q hq (by omega)
      have : i' = i := by
        have := his q.val i hi
        scalar_tac
      subst this
      rw [List.getElem?_eq_getElem hq] at hn
      obtain rfl := Option.some.inj hn
      exact e2
  · refine ⟨by simp, hok.pend fun x hx => List.mem_cons_of_mem _ hx, Grown.refl t, by simp, ?_, ?_⟩
    · intro frame hf j ho
      exact absurd (by rw [ho]; rfl) (hnew frame hf)
    · intro j _ hj; simp at hj

/-! ## One frame -/

/-- A table with a frame more, of the same instance as another. -/
theorem add_one (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    {f : Frame} {place : Place} (horigin : originPlace f.origin = some place)
    (hpend : place ∈ pending) (hfresh : ∀ frame ∈ t.frames.val, frame.origin ≠ f.origin)
    {scope : Scope} (hnd : ∀ d, scope ≠ .Definition d)
    (hmade : Made plan.program request t.frames.val t.frames.val.length f)
    (hfo : FrameOk plan.program t.frames.val t.frames.val.length f scope)
    (hformed : ∀ (k base : Usize), k.val = t.frames.val.length →
      Formed plan.program (t.frames.val ++ [{ f with base := base }]) k)
    (hborn : ∀ (k base : Usize), k.val = t.frames.val.length → FrameBorn plan.program request
      (t.frames.val ++ [{ f with base := base }]) t.entries.val k { f with base := base }) :
    frames.add_frame plan t f ⦃ r => TableIs plan request pending r ∧ Grown t r ∧
      ∃ base, r.frames.val = t.frames.val ++ [{ f with base := base }] ⦄ := by
  have tree : ∀ base, FrameTree plan.program request (t.frames.val ++ [{ f with base := base }]) := by
    intro base
    refine hok.made.tree.add ?_ ?_ ?_ ?_
    · intro j x hj
      match j, hj with
      | 0, hj =>
        obtain rfl : { f with base := base } = x := by simpa using hj
        exact Made.extend _ hmade
      | j + 1, hj => simp at hj
    · intro x hx y hy _
      rw [List.mem_singleton.mp hx]
      exact hfresh y hy
    · intro i j x y hi hj _ _
      match i, j, hi, hj with
      | 0, 0, _, _ => rfl
      | i + 1, _, hi, _ => simp at hi
      | 0, j + 1, _, hj => simp at hj
    · intro x hx d hd
      rw [List.mem_singleton.mp hx] at hd
      rw [show scopeAt plan.program { f with base := base } = scopeAt plan.program f from rfl,
        hfo.atScope] at hd
      exact absurd (Option.some.inj hd) (hnd d)
  have hborn0 : ∀ ψ o j node each, f.origin = .Element ⟨ψ, o⟩ j →
      plan.program.terms.val[o.val]? = some node → node.term = .Each each →
      ∃ es, (analysisAt t.entries.val ⟨ψ, each.list⟩).outcome = .value (.list es) ∧
        j.val < es.length := by
    intro ψ o j node each ho hn ht
    obtain ⟨k, hk⟩ : ∃ k : Usize, k.val = t.frames.val.length :=
      ⟨alloc.vec.Vec.len t.frames, by simp⟩
    obtain ⟨node', each', n, es, x, hn', ht', hfe, hx, -⟩ := (hborn k 0#usize hk).element _ _ ho
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    obtain rfl := Term.Each.inj (ht.symm.trans ht')
    exact ⟨es, (TableOk.isFilled hok).fed hfe, (List.getElem?_eq_some_iff.mp hx).1⟩
  have hroom := tree_room hs (TableOk.isFilled hok) (more := t.frames.val ++
    [{ f with base := 0#usize }]) ⟨List.prefix_append _ _, tree 0#usize,
      fun k fr ψ o j node each hk ho hn ht => by
        rcases get_append hk with hk | ⟨i, -, hi⟩
        · exact (TableOk.extended hok).listed k fr ψ o j node each hk ho hn ht
        · have hfr := List.mem_singleton.mp (List.mem_of_getElem? hi)
          rw [hfr] at ho
          exact hborn0 ψ o j node each ho hn ht⟩
  simp only [List.length_append, List.length_cons, List.length_nil, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at hroom
  rw [← hok.length] at hroom
  have hsmall := hs.small
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hsc : f.scope.val < plan.program.scopes.val.length := by
    have := hfo.atScope
    unfold scopeAt at this
    exact (List.getElem?_eq_some_iff.mp this).1
  have haf := add_frame_spec hs.layout t f hsc (by omega) (by omega)
  refine spec_mono haf fun r hr => ?_
  obtain ⟨h1, h2, h3⟩ := hr
  have hfok : FramesOk plan.program request
      (t.frames.val ++ [{ f with base := alloc.vec.Vec.len t.slots }]) := by
    refine hok.made.add ?_ (tree _) fun k h1 h2 => hformed k _ ?_
    swap
    · simp only [List.length_append, List.length_cons, List.length_nil] at h2
      omega
    intro j x hj
    match j, hj with
    | 0, hj =>
      obtain rfl : { f with base := alloc.vec.Vec.len t.slots } = x := by simpa using hj
      have := hfo.extend [{ f with base := alloc.vec.Vec.len t.slots }]
      exact ⟨scope, this.atScope, this.instance', this.own, this.bindings, this.bounds,
        ⟨this.deep.provider, this.deep.application, this.deep.row, this.deep.predicate,
          this.deep.element, this.deep.bindings,
          this.deep.within, this.deep.first, this.deep.root⟩⟩
    | j + 1, hj => simp at hj
  have hb := bases_one hok.bases hok.length (f := { f with base := alloc.vec.Vec.len t.slots })
    (by simp)
  have hgrow := hok.grow _ hfok hb (count := sizeOf plan.program f.scope.val) (by simp)
    (by
      intro frame hmem pl ho
      rw [List.mem_singleton.mp hmem] at ho
      rw [horigin] at ho
      exact Option.some.inj ho ▸ hpend)
    (by
      intro k frame hk hl
      have hkl := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_append, List.length_cons, List.length_nil] at hkl
      have hke : k.val = t.frames.val.length := by omega
      rw [List.getElem?_append_right hl, hke, Nat.sub_self] at hk
      obtain rfl : { f with base := alloc.vec.Vec.len t.slots } = frame := by simpa using hk
      exact hborn k _ hke)
  refine ⟨?_, ⟨h1, ?_, ?_⟩, _, h2⟩
  · unfold TableIs
    rw [h2, h1, h3]
    exact hgrow
  · rw [h2]; exact List.prefix_append _ _
  · intro n o hn
    rw [h3]; exact get_extend _ hn

theorem variablesOf_length (p : Program) (s : Usize) : (variablesOf p s).length ≤ Usize.max := by
  unfold variablesOf
  split
  · rename_i vs _
    exact vs.property
  · simp

theorem with_variable_spec (vs : alloc.vec.Vec Bound) (b : Bound) (h : vs.length < Usize.max) :
    frames.with_variable vs b ⦃ r => r.val = vs.val ++ [b] ⦄ := by
  unfold frames.with_variable
  step*

/-- The table with the frame for the predicates of a parameter. -/
theorem add_predicates_spec (hs : Setting plan request owners)
    (hok : TableIs plan request pending t) {place : Place} {frame : Frame}
    {d x : Usize} {definition : Definition} {parameter : Parameter}
    (hf : t.frames.val[place.frame.val]? = some frame)
    (hsc : scopeAt plan.program frame = some (.Definition d))
    (hd : plan.program.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter)
    (hterm : place.term = parameter.term) (v : Value)
    (hv : ValueIs plan.program t.frames.val ⟨parameter.rank.val, frame.depth.val, 0, place.frame.val⟩ v
      parameter.declared)
    (habs : ∀ e ∈ t.entries.val, e.place ≠ place) (hpend : place ∉ pending)
    (hraw : (Specification.raw plan.program request (analysisAt t.entries.val) frame parameter place
      x).reading.outcome = .value (val v)) :
    frames.add_predicates plan t place parameter.scope v ⦃ r =>
      TableIs plan request (place :: pending) r ∧ Grown t r ∧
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
  obtain ⟨⟨hs1, hs2, -, -, -, hparams, -⟩, ⟨hranks, -⟩, hpt⟩ := premises_definition hs.premises hd
  obtain ⟨⟨own, hown, -, -⟩, -, -, hps, -, -⟩ := hparams x parameter hx
  have hmem := List.mem_of_getElem? hx
  obtain ⟨w, hw, hwr⟩ := hranks parameter hmem
  obtain ⟨-, -, -, -, ⟨w', hw', hwt⟩, -⟩ := hpt.1 parameter hmem
  obtain rfl : w = w' := by rw [hw] at hw'; simpa using hw'
  step as ⟨inst, hinst⟩
  rw [hfe] at hinst
  subst hinst
  have hbc := bindings_clone inst.implicits
  step with hbc as ⟨b, hb⟩
  subst hb
  have hself : inst.instance = place.frame := by
    have := hfo.own d rfl
    scalar_tac
  have hne : (alloc.vec.Vec.new Bound).length < Usize.max := by
    rw [show (alloc.vec.Vec.new Bound).length = 0 by simp]; scalar_tac
  have hwv := with_variable_spec (alloc.vec.Vec.new Bound) (.Ready v) hne
  step with hwv as ⟨vs, hvs⟩
  have hvs' : vs.val = [.Ready v] := by rw [hvs]; simp
  have hnew := no_origin hok habs hpend
  have hok' : TableIs plan request (place :: pending) t :=
    hok.pend fun x hx => List.mem_cons_of_mem _ hx
  have hat : scopeAt plan.program ⟨parameter.scope, place.frame, .Predicate place, inst.implicits,
      vs, inst.part, inst.depth, 0#usize⟩ = some (.Predicate d x) := hps
  have hone := add_one hs hok' (f := ⟨parameter.scope, place.frame, .Predicate place,
    inst.implicits, vs, inst.part, inst.depth, 0#usize⟩) (place := place) rfl List.mem_cons_self
    (fun fr hfr ho => hnew fr hfr (by rw [ho]; rfl)) (scope := .Predicate d x)
    (fun d' h => by simp at h)
    (by
      unfold Made
      rw [hat]
      exact ⟨place, inst, definition, parameter, rfl, hf, hfl, hsc, hd, hx, hterm, rfl⟩)
    { atScope := hat
      instance' := by
        intro d' hd'
        simp only [definitionOf, Option.some.injEq] at hd'
        subst hd'
        obtain ⟨inst', def', e1, e2, e3, e4, e5⟩ := hfo.instance' d rfl
        rw [hself] at e1 e2
        exact ⟨inst', def', e1, e2, e3, e4, e5⟩
      deep := ⟨fun d' h => by simp at h, fun d' pl h => by simp at h, fun d' pl j h => by simp at h,
        fun pl ho => by
          injection ho with ho
          subst ho
          exact ⟨inst, hf, rfl⟩,
        fun pl j ho => by simp at ho,
        fun g pl hg => lt_trans (hfo.deep.bindings g pl hg) hfl,
        le_trans hfo.deep.within (by omega), fun h => by simp at h, fun d' h => by simp at h⟩
      own := fun d' h => by simp at h
      bindings := hfo.bindings
      bounds := by
        rw [hw, hvs']
        refine ⟨rfl, ?_⟩
        intro k b v' hb hv'
        match k, hb, hv' with
        | 0, hb, hv' =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hv'
          subst hb hv'
          refine .ready (hv.lift (fun y hy => hy.atMost ?_) hwt (.inr rfl))
          have := congrArg UScalar.val hself
          unfold Key.AtMost
          simp only
          exact ⟨trivial, by omega⟩
        | k + 1, hb, _ => simp at hb }
    (fun k base hk => .predicate (place := place) (scope := parameter.scope) (v := val v)
      ⟨⟨parameter.scope, place.frame, .Predicate place, inst.implicits, vs, inst.part, inst.depth,
        base⟩, inst, by rw [hk]; simp, get_extend _ hf, rfl, rfl, rfl, rfl, rfl, v, hvs', rfl⟩)
    (fun k base hk => by
      obtain ⟨s, hs'⟩ := raw_place plan.program request inst parameter place x
      rw [(hs' _).1] at hraw
      obtain ⟨e, he, hep, hev⟩ := analysisAt_value hraw
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp he
      refine ⟨fun pl j ho => by simp at ho, fun pl ho => ?_⟩
      injection ho with ho
      subst ho
      exact ⟨inst, d, definition, x, parameter, s, n, val v, get_extend _ hf, hsc, hd, hx, hterm,
        fun α => (hs' α).2, ⟨⟨e, hn, hep, hev⟩, precedes_new hok.frame_lt (by omega)⟩,
        ⟨parameter.scope, place.frame, .Predicate place, inst.implicits, vs, inst.part, inst.depth,
          base⟩, inst, by rw [hk]; simp, get_extend _ hf, rfl, rfl, rfl, rfl, rfl, v, hvs', rfl⟩)
  refine spec_mono hone fun r hr => ?_
  obtain ⟨h1, h2, base, h3⟩ := hr
  refine ⟨h1, h2, alloc.vec.Vec.len t.frames, by rw [h3]; simp, ?_⟩
  refine ⟨⟨parameter.scope, place.frame, .Predicate place, inst.implicits, vs, inst.part, inst.depth,
    base⟩,
    inst, by rw [h3]; simp, by rw [h3]; exact get_extend _ hf, rfl, rfl, rfl, rfl, rfl, v, hvs', rfl⟩

/-! ## Elements -/

theorem bound_element_spec (e : Element) :
    frames.bound_element e ⦃ b => bound b = element e ∧
      ∀ (p : Program) (fs : List Frame) (key : Key) (T : Ty), T.list = none →
        ElementIs p fs key e T.base → BoundIs p fs key b T ⦄ := by
  unfold frames.bound_element
  cases e with
  | Ready i =>
    step as ⟨i', hi'⟩
    subst hi'
    refine ⟨rfl, ?_⟩
    intro p fs key T hT h
    cases h with
    | ready h => exact .ready (.item hT h)
  | Place pl =>
    simp only [spec_ok]
    refine ⟨rfl, ?_⟩
    intro p fs key T hT h
    cases h with
    | place h => exact .place hT h

theorem bounds_clone (v : alloc.vec.Vec Bound) :
    alloc.vec.CloneVec.clone Bound.Insts.CoreCloneClone v ⦃ r => r = v ⦄ := by
  rw [vec_clone (fun b => ?_)]
  · simp
  · cases b <;> simp [Bound.Insts.CoreCloneClone.clone, value_clone,
      Place.Insts.CoreCloneClone.clone]

/-- What is known of the place of a list operator and of the elements of its list. -/
structure ElementsAt (plan : Plan) (t : tables.Table) (place : Place) (caller : Frame) (node : Node)
    (each : Each) (list : Node) (es : List Element) : Prop where
  callerAt : t.frames.val[place.frame.val]? = some caller
  nodeAt : plan.program.terms.val[place.term.val]? = some node
  term : node.term = .Each each
  valid : caller.scope = node.scope
  listAt : plan.program.terms.val[each.list.val]? = some list
  length : es.length ≤ lengthOf list.ty
  each : ∀ e ∈ es, ElementIs plan.program t.frames.val (keyOf list caller) e list.ty.base

theorem ElementsAt.grow {t r : tables.Table} {place : Place} {caller : Frame} {node : Node}
    {each : Each} {list : Node} {es : List Element}
    (h : ElementsAt plan t place caller node each list es) (hg : Grown t r) :
    ElementsAt plan r place caller node each list es := by
  obtain ⟨more, hmore⟩ := hg.frames
  refine ⟨by rw [← hmore]; exact get_extend more h.callerAt, h.nodeAt, h.term, h.valid, h.listAt,
    h.length, fun e he => ?_⟩
  rw [← hmore]
  exact (h.each e he).extend more

theorem add_element_spec (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    {place : Place} {caller : Frame} {node list : Node} {each : Each} {es : Slice Element}
    (he : ElementsAt plan t place caller node each list es.val) (hpend : place ∈ pending)
    (j : Usize) (hj : j.val < es.val.length)
    (hfresh : ∀ frame ∈ t.frames.val, frame.origin ≠ .Element place j)
    (hval : (analysisAt t.entries.val ⟨place.frame, each.list⟩).outcome =
      .value (.list (es.val.map element))) :
    frames.add_element plan t place each.scope es j ⦃ r => TableIs plan request pending r ∧
      Grown t r ∧ r.frames.val.length = t.frames.val.length + 1 ∧
      (∀ frame ∈ r.frames.val, frame ∈ t.frames.val ∨ frame.origin = .Element place j) ∧
      ∃ k : Usize, k.val = t.frames.val.length ∧
        IsElement r.frames.val k place j each.scope (element es.val[j.val]) ⦄ := by
  unfold frames.add_element
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp he.callerAt
  obtain ⟨scope, hfo⟩ := hok.made.each _ _ he.callerAt
  obtain ⟨⟨scope', hscope', -, hsc1⟩, ⟨-, hra⟩, -, hty⟩ := premises_term hs.premises he.nodeAt
  rw [he.term] at hsc1 hra
  simp only [Typed, he.term] at hty
  obtain ⟨⟨d, hd1, hd2⟩, hlt, -, hlen, -⟩ := hsc1
  obtain ⟨-, hr1, ⟨list', w, hl', hw, hr2⟩, -⟩ := hra
  obtain ⟨list'', hl'', hlist, ht1, ⟨w', hw', ht2⟩, -⟩ := hty
  rw [he.listAt] at hl' hl''
  obtain rfl := Option.some.inj hl'
  obtain rfl := Option.some.inj hl''
  rw [hw] at hw'
  obtain rfl := Option.some.inj hw'
  have hss : scope' = scope := by
    have h1 := hfo.atScope
    unfold scopeAt at h1
    rw [he.valid, hscope'] at h1
    exact Option.some.inj h1
  subst hss
  step as ⟨f, hf⟩
  rw [hfe] at hf
  subst hf
  have hbc := bindings_clone f.implicits
  step with hbc as ⟨b, hb⟩
  subst hb
  have hvc := bounds_clone f.variables
  step with hvc as ⟨vs, hvs⟩
  subst hvs
  step as ⟨e, hee⟩
  have hbe := bound_element_spec e
  step with hbe as ⟨bd, hbd, hbt⟩
  have hcount := hfo.bounds.count
  rw [he.valid] at hcount
  have hvl : f.variables.length < Usize.max := by
    have := variablesOf_length plan.program each.scope
    rw [hlen] at this
    have : f.variables.val.length < Usize.max := by omega
    exact this
  have hwv := with_variable_spec f.variables bd hvl
  step with hwv as ⟨vs, hvs⟩
  have hat : scopeAt plan.program ⟨each.scope, f.instance, .Element place j, f.implicits,
      vs, f.part, f.depth, 0#usize⟩ = some (.Body place.term d) := hd2
  have hone := add_one hs hok (f := ⟨each.scope, f.instance, .Element place j,
    f.implicits, vs, f.part, f.depth, 0#usize⟩) (place := place) rfl hpend
    hfresh (scope := .Body place.term d)
    (fun d' h => by simp at h)
    (by
      unfold Made
      rw [hat]
      exact ⟨place, j, f, node, each, list, rfl, rfl, he.callerAt, hfl, he.nodeAt, he.term,
        he.valid, he.listAt, lt_of_lt_of_le hj he.length⟩)
    { atScope := hat
      instance' := fun d' hd' => by
        simp only [definitionOf, Option.some.injEq] at hd'
        subst hd'
        exact hfo.instance' d hd1
      deep := ⟨fun d' h => by simp at h, fun d' pl h => by simp at h, fun d' pl j h => by simp at h,
        fun pl ho => by simp at ho,
        fun pl j ho => by
          injection ho with ho
          subst ho
          exact ⟨f, he.callerAt, rfl⟩,
        fun g pl hg => lt_trans (hfo.deep.bindings g pl hg) hfl,
        le_trans hfo.deep.within (by omega), fun h => by simp at h, fun d' h => by simp at h⟩
      own := fun d' h => by simp at h
      bindings := hfo.bindings
      bounds := by
        rw [hvs]
        refine ⟨by rw [List.length_append, hcount, hlen]; rfl, ?_⟩
        intro k b v hb hv
        rcases get_one hb with hb | ⟨hk, rfl⟩
        · have hkl := (List.getElem?_eq_some_iff.mp hb).1
          rw [hcount] at hkl
          have hov : (variablesOf plan.program node.scope)[k]? =
              some (variablesOf plan.program node.scope)[k] := List.getElem?_eq_getElem hkl
          have hbv := hfo.bounds.bound k b _ hb (by rw [he.valid]; exact hov)
          have hkr := hr1 k _ v hov hv
          refine hbv.lift (fun y hy => hy.atMost ⟨rfl, ?_⟩) (ht1 k _ v hov hv) (.inr rfl)
          unfold Level.AtMost variableLevel at hkr
          exact ⟨le_refl _, hkr⟩
        · rw [hk, hcount] at hv
          rw [hw] at hv
          obtain rfl := Option.some.inj hv
          have hm : e ∈ es.val := hee ▸ List.getElem_mem hj
          refine hbt _ _ _ _ ht2.2.1 ((he.each e hm).lift (fun y hy => hy.atMost ⟨rfl, ?_⟩)
            ht2.2.2 (.inr rfl))
          unfold Level.AtMost variableLevel levelOf at hr2
          exact ⟨le_refl _, hr2⟩ }
    (fun k base hk => .element (place := place) (j := j) (scope := each.scope) (e := bound bd)
      ⟨⟨each.scope, f.instance, .Element place j, f.implicits, vs, f.part, f.depth, base⟩, f,
        by rw [hk]; simp, get_extend _ he.callerAt, rfl, rfl, rfl, rfl, rfl, bd, hvs, rfl⟩)
    (fun k base hk => by
      obtain ⟨en, hen, hep, hev⟩ := analysisAt_value hval
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hen
      refine ⟨fun pl i ho => ?_, fun pl ho => by simp at ho⟩
      injection ho with ho1 ho2
      subst ho1
      subst ho2
      exact ⟨node, each, n, _, element es.val[j.val], he.nodeAt, he.term,
        ⟨⟨en, hn, hep, hev⟩, precedes_new hok.frame_lt (by omega)⟩,
        by rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl,
        ⟨each.scope, f.instance, .Element place j, f.implicits, vs, f.part, f.depth, base⟩, f,
        by rw [hk]; simp, get_extend _ he.callerAt, rfl, rfl, rfl, rfl, rfl, bd, hvs,
        by rw [hbd, hee]⟩)
  refine spec_mono hone fun r hr => ?_
  obtain ⟨h1, h2, base, h3⟩ := hr
  refine ⟨h1, h2, by rw [h3]; simp, ?_, alloc.vec.Vec.len t.frames, by simp, ?_⟩
  · intro frame hfr
    rw [h3] at hfr
    rcases List.mem_append.mp hfr with hfr | hfr
    · exact .inl hfr
    · rw [List.mem_singleton.mp hfr]; exact .inr rfl
  · exact ⟨⟨each.scope, f.instance, .Element place j, f.implicits, vs, f.part, f.depth, base⟩, f,
      by rw [h3]; simp, by rw [h3]; exact get_extend _ he.callerAt, rfl, rfl, rfl, rfl,
      rfl, bd, hvs, by rw [hbd, hee]⟩

/-- The table with the frames for the elements of a list operator. -/
theorem add_elements_spec (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    {place : Place} {caller : Frame} {node list : Node} {each : Each} {es : Slice Element}
    (he : ElementsAt plan t place caller node each list es.val) (hpend : place ∉ pending)
    (habs : ∀ e ∈ t.entries.val, e.place ≠ place)
    (hlist : (analysisAt t.entries.val ⟨place.frame, each.list⟩).outcome =
      .value (.list (es.val.map element))) :
    frames.add_elements plan t place each.scope es ⦃ r =>
      TableIs plan request (place :: pending) r ∧ Grown t r ∧
      r.frames.val.length = t.frames.val.length + es.val.length ∧
      ∀ ks : List Usize, ks.length = es.val.length →
        (∀ (j : Nat) (k : Usize), ks[j]? = some k → k.val = t.frames.val.length + j) →
        AreElements r.frames.val ks place each.scope (es.val.map element) ⦄ := by
  unfold frames.add_elements frames.add_elements_loop
  have hnew := no_origin hok habs hpend
  apply loop.spec_decr_nat
    (measure := fun (q : tables.Table × Usize) => es.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.val.length ∧
      TableIs plan request (place :: pending) q.1 ∧ Grown t q.1 ∧
      q.1.frames.val.length = t.frames.val.length + q.2.val ∧
      (∀ frame ∈ q.1.frames.val, ∀ j : Usize, frame.origin = .Element place j → j.val < q.2.val) ∧
      ∀ (j : Usize) (h : j.val < es.val.length), j.val < q.2.val → ∃ k : Usize,
        k.val = t.frames.val.length + j.val ∧
        IsElement q.1.frames.val k place j each.scope (element es.val[j.val]))
  · rintro ⟨u, j⟩ ⟨hj, h1, h2, h3, h4, h5⟩
    unfold frames.add_elements_loop.body
    simp only at hj h1 h2 h3 h4 h5 ⊢
    split_ifs with hc
    · have hj' : j.val < es.val.length := by scalar_tac
      have har := add_element_spec hs h1 (he.grow h2) List.mem_cons_self j hj'
        (fun frame hf ho => lt_irrefl _ (h4 frame hf j ho)) (by rw [h2.entries]; exact hlist)
      step with har as ⟨u', k1, k2, k3, k4, k, k5, k6⟩
      step as ⟨j', hj''⟩
      refine ⟨by scalar_tac, k1, h2.trans k2, ?_, ?_, ?_, by scalar_tac⟩
      · rw [k3, h3, hj'']; omega
      · intro frame hf q ho
        rcases k4 frame hf with hf | hf
        · have := h4 frame hf q ho; omega
        · rw [hf] at ho
          injection ho with _ ho
          subst ho
          omega
      · intro q hq hql
        rcases Nat.lt_or_ge q.val j.val with hl | hl
        · obtain ⟨i', e1, e2⟩ := h5 q hq hl
          obtain ⟨more, hmore⟩ := k2.frames
          exact ⟨i', e1, hmore ▸ element_extend more e2⟩
        · obtain rfl : q = j := by scalar_tac
          exact ⟨k, by rw [k5, h3], k6⟩
    · have hjl : j.val = es.val.length := by scalar_tac
      simp only [spec_ok]
      refine ⟨h1, h2, by rw [h3, hjl], fun ks hl hks => ⟨by simpa using hl, fun q k e hk hq => ?_⟩⟩
      rw [List.getElem?_map, Option.map_eq_some_iff] at hq
      obtain ⟨e', hq, rfl⟩ := hq
      have hql := (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨k', e1, e2⟩ := h5 q hql (by omega)
      have : k' = k := by
        have := hks q.val k hk
        scalar_tac
      subst this
      rw [List.getElem?_eq_getElem hql] at hq
      obtain rfl := Option.some.inj hq
      exact e2
  · refine ⟨by simp, hok.pend fun x hx => List.mem_cons_of_mem _ hx, Grown.refl t, by simp, ?_, ?_⟩
    · intro frame hf j ho
      exact absurd (by rw [ho]; rfl) (hnew frame hf)
    · intro j _ hj; simp at hj

/-! ## The root -/

/-- The table of the root (7.2). -/
theorem root_table_spec (hs : Setting plan request owners) :
    frames.root_table plan ⦃ r => TableIs plan request [] r ∧ r.entries.val = [] ⦄ := by
  unfold frames.root_table
  obtain ⟨⟨hscope0, -, hvars0, hroot, -⟩, -⟩ := premises_root hs.premises
  have hrb := root_bindings_spec plan.program
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hsmall := hs.small
  obtain ⟨definition, hdef⟩ : ∃ definition,
      plan.program.definitions.val[plan.program.root.val]? = some definition :=
    ⟨_, List.getElem?_eq_getElem hroot⟩
  -- what holds of the frame of the root binding terms
  have hfirst : ∀ r : Frame, r.scope = 0#usize → r.origin = .Root →
      r.implicits.val = rootBindings plan.program → r.part = some 0#usize → r.variables.val = [] →
      r.depth.val = 0 → r.instance.val = 2 →
      (∀ (i : Nat) frame, [r][i]? = some frame →
        ∃ scope, FrameOk plan.program [r] i frame scope) ∧
      FrameTree plan.program request [r] ∧
      Making plan.program request [r] plan.program.root definition .Root
        (rootBindings plan.program) (some 1#usize) 0 := by
    intro r h1 h2 h3 h4 h5 h6 h7
    have hat : scopeAt plan.program r = some .Root := by
      rw [scopeAt, h1]; exact hscope0
    have hone : ∀ (i : Nat) frame, [r][i]? = some frame → frame = r ∧ i = 0 := by
      intro i frame hi
      match i, hi with
      | 0, hi => exact ⟨by simpa using hi.symm, rfl⟩
      | i + 1, hi => simp at hi
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i frame hi
      obtain ⟨rfl, rfl⟩ := hone i frame hi
      refine ⟨.Root, hat, fun d hd => by simp [definitionOf] at hd, fun d hd => by simp at hd, ?_,
        ?_, ?_⟩
      · rw [h3]; exact rootBindings_ok _ _
      · rw [h1, hvars0, h5]; exact .none
      · refine ⟨fun d hd => by simp at hd, fun d pl hd => by simp at hd,
          fun d pl j hd => by simp at hd, fun pl ho => by rw [h2] at ho; simp at ho,
          fun pl j ho => by rw [h2] at ho; simp at ho, fun g pl hg => ?_, by omega,
          fun _ => h7, fun d hd => by simp at hd⟩
        rw [h3] at hg
        unfold rootBindings at hg
        rw [List.getElem?_map, Option.map_eq_some_iff] at hg
        obtain ⟨_, _, hg⟩ := hg
        simp at hg
    · intro i frame hi
      obtain ⟨rfl, rfl⟩ := hone i frame hi
      unfold Made
      rw [hat]
      exact ⟨h2, h4⟩
    · intro i j frame frame' hi hj _ _
      rw [(hone i frame hi).2, (hone j frame' hj).2]
    · intro i frame d hi hd
      rw [(hone i frame hi).1, hat] at hd; simp at hd
    · refine ⟨hdef, rootBindings_ok _ _, ⟨rfl, rfl⟩, ?_, by omega, fun pl h => by simp at h,
        fun pl j h => by simp at h, fun _ => rfl⟩
      obtain ⟨⟨hd1, hd2, -⟩, -, -⟩ := premises_definition hs.premises hdef
      intro frame hf hsc
      rw [List.mem_singleton.mp hf] at hsc
      unfold HasScopeKind at hd1 hd2
      unfold scopeAt at hat
      rcases hsc with hsc | hsc
      · rw [← hsc, hat] at hd2; simp at hd2
      · rw [← hsc, hat] at hd1; simp at hd1
  step with hrb as ⟨v, hv⟩
  have hnb : (alloc.vec.Vec.new Bound).val = [] := by simp
  -- the slots
  have hroomAll : sizeOf plan.program 0 + (sizeOf plan.program definition.provider_scope.val +
      sizeOf plan.program definition.scope.val) ≤ plan.bound.val := by
    obtain ⟨-, htree, hm⟩ := hfirst ⟨0#usize, 2#usize, .Root, v, alloc.vec.Vec.new Bound,
      some 0#usize, 0#usize, 0#usize⟩ rfl rfl hv rfl hnb (by simp) (by simp)
    have hfill : Filled plan.program request [] [] := by
      refine ⟨⟨by simp, by simp, by simp⟩, by simp, by simp, fun h => absurd rfl h, by simp, ?_, ?_,
        fun k f hk => by simp at hk, by intro e he; cases he⟩
      · intro pl v hv
        obtain ⟨e, he, -⟩ := analysisAt_value hv
        cases he
      · intro pl v node hv
        obtain ⟨e, he, -⟩ := analysisAt_value hv
        cases he
    have hext : Extended plan.program request [] [] [⟨0#usize, 2#usize, .Root, v,
        alloc.vec.Vec.new Bound, some 0#usize, 0#usize, 0#usize⟩] :=
      ⟨List.nil_prefix, htree, fun k f ψ o j node each hk ho => by
        have hf := List.mem_singleton.mp (List.mem_of_getElem? hk)
        rw [hf] at ho
        cases ho⟩
    have := pair_room hs hfill hext hm
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    have h0 : (0#usize).val = 0 := by simp
    rw [h0] at this
    omega
  have h1 := add_frame_spec hs.layout
    ⟨alloc.vec.Vec.new Frame, alloc.vec.Vec.new Entry, alloc.vec.Vec.new (Option Usize)⟩
    ⟨0#usize, 2#usize, .Root, v, alloc.vec.Vec.new Bound, some 0#usize, 0#usize, 0#usize⟩
    (List.getElem?_eq_some_iff.mp hscope0).1 (by simp; omega) (by simp; omega)
  step with h1 as ⟨t1, he1, hf1, hs1⟩
  have hnf : (alloc.vec.Vec.new Frame).val = [] := by simp
  have hns : (alloc.vec.Vec.new (Option Usize)).val = [] := by simp
  simp only [hnf, hns, List.nil_append] at hf1 hs1
  have hrb2 := root_bindings_spec plan.program
  step with hrb2 as ⟨v1, hv1⟩
  have hl1 : t1.frames.val.length = 1 := by rw [hf1]; rfl
  have hl2 : t1.slots.val.length = sizeOf plan.program 0 := by rw [hs1]; simp
  have hai := add_instance_spec hs.premises hs.layout t1 hdef ⟨.Root, 0#usize⟩ v1 (some 1#usize)
    (by omega) (by omega)
  refine spec_mono hai fun r hr => ?_
  obtain ⟨f, g, k, i, hk, hpair, hfr, hfb, hgb⟩ := hr.frames
  rw [hv1] at hpair
  obtain ⟨r0, hr0⟩ : ∃ r0 : Frame, t1.frames.val = [r0] ∧ r0.scope = 0#usize ∧ r0.origin = .Root ∧
      r0.implicits.val = rootBindings plan.program ∧ r0.part = some 0#usize ∧
      r0.variables.val = [] ∧ r0.base.val = 0 ∧ r0.depth.val = 0 ∧ r0.instance.val = 2 :=
    ⟨_, hf1, rfl, rfl, hv, rfl, hnb, by simp, by simp, by simp⟩
  obtain ⟨hr0f, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8⟩ := hr0
  obtain ⟨heach, htree, hm⟩ := hfirst r0 hr1 hr2 hr3 hr4 hr5 hr7 hr8
  rw [hr0f] at hfr hk
  have hisr : IsRoot plan.program ([r0] ++ [f, g]) := by
    refine ⟨⟨r0, rfl, hr1, hr3, hr4, hr5⟩, ?_⟩
    have hi : i = 2#usize := by
      have := hpair.next
      rw [hk] at this
      scalar_tac
    have := hpair.isInstance hdef hk
    rwa [hi] at this
  have hfok := hm.ok hs.premises heach htree (fun k hk => by
    obtain rfl : k = 0#usize := by
      simp only [List.length_cons, List.length_nil] at hk
      scalar_tac
    exact .root) hk hpair hisr
  have hbase : BasesOk plan.program [r0] := ⟨by
    intro j frame hj
    match j, hj with
    | 0, hj =>
      obtain rfl : r0 = frame := by simpa using hj
      simpa using hr6
    | j + 1, hj => simp at hj⟩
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
  refine ⟨hfok, hb, ?_, by simp, by simp, ?_, by simp, by simp, by simp, by simp, ?_, ?_⟩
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
    · rw [hr2] at ho; simp [originPlace] at ho
    · rw [hpair.fOrigin] at ho; simp [originPlace] at ho
    · rw [hpair.gOrigin] at ho; simp [originPlace] at ho
  · intro j frame hj
    have hmem := List.mem_of_getElem? hj
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have ho : frame.origin = .Root := by
      rcases hmem with rfl | rfl | rfl
      · exact hr2
      · exact hpair.fOrigin
      · exact hpair.gOrigin
    exact .other (fun pl i h => by rw [ho] at h; simp at h) fun pl h => by rw [ho] at h; simp at h

end Lemma.Proofs
