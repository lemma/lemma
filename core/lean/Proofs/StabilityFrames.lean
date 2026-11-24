import Proofs.Counting
import Specification.Stability

/-! The frames of two answers, for a request and for one with more data (`CORE.md` 12,
theorem 7). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs planning Specification

/-! ## The other way around -/

section

variable {F F' : List Frame}

mutual

theorem _root_.Lemma.Specification.Same.symm {i i' : Nat} (h : Same F F' i i') : Same F' F i' i :=
  match h with
  | .mk h1 h2 h3 h4 h5 => .mk h2 h1 h3.symm h4.symm h5.symm

theorem _root_.Lemma.Specification.SameOrigin.symm {o o' : Origin} (h : SameOrigin F F' o o') : SameOrigin F' F o' o :=
  match h with
  | .root => .root
  | .application h1 h2 => .application h1.symm h2.symm
  | .predicate h1 h2 => .predicate h1.symm h2.symm
  | .row h1 h2 => .row h1.symm h2.symm
  | .element h1 h2 => .element h1.symm h2.symm

theorem _root_.Lemma.Specification.SameVal.symm {v v' : Val} (h : SameVal F F' v v') : SameVal F' F v' v :=
  match h with
  | .boolean => .boolean
  | .number => .number
  | .ratio => .ratio
  | .text => .text
  | .date => .date
  | .time => .time
  | .instance' h => .instance' h.symm
  | .unowned => .unowned
  | .owned h => .owned h.symm
  | .range h1 h2 => .range h1.symm h2.symm
  | .list h => .list h.symm
  | .index h => .index h.symm

theorem _root_.Lemma.Specification.SameEntries.symm {es es' : List (Usize × List Val)}
    (h : SameEntries F F' es es') : SameEntries F' F es' es :=
  match h with
  | .nil => .nil
  | .cons h1 h2 => .cons h1.symm h2.symm

theorem _root_.Lemma.Specification.SameThunk.symm {t t' : Thunk} (h : SameThunk F F' t t') : SameThunk F' F t' t :=
  match h with
  | .ready h => .ready h.symm
  | .place h1 h2 => .place h1.symm h2.symm

theorem _root_.Lemma.Specification.SameThunks.symm {ts ts' : List Thunk} (h : SameThunks F F' ts ts') :
    SameThunks F' F ts' ts :=
  match h with
  | .nil => .nil
  | .cons h1 h2 => .cons h1.symm h2.symm

end

theorem _root_.Lemma.Specification.SamePlace.symm {pl pl' : Place} (h : SamePlace F F' pl pl') : SamePlace F' F pl' pl :=
  ⟨h.1.symm, h.2.symm⟩

theorem _root_.Lemma.Specification.SameKeys.symm {K K' : Set Place} (h : SameKeys F F' K K') : SameKeys F' F K' K := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨k', hk', hs⟩ := h.2 k hk
    exact ⟨k', hk', hs.symm⟩
  · obtain ⟨k', hk', hs⟩ := h.1 k hk
    exact ⟨k', hk', hs.symm⟩

theorem _root_.Lemma.Specification.SameWhy.symm {r r' : Why} (h : SameWhy F F' r r') : SameWhy F' F r' r := by
  cases h with
  | missing h => exact .missing h.symm
  | computation => exact .computation
  | invalidData h => exact .invalidData h.symm
  | user => exact .user

theorem _root_.Lemma.Specification.SameOut.symm {o o' : Out} (h : SameOut F F' o o') : SameOut F' F o' o := by
  cases h with
  | value h => exact .value h.symm
  | veto h => exact .veto h.symm

/-! ## Thunks -/

theorem _root_.Lemma.Specification.SameThunks.length {ts ts' : List Thunk} (h : SameThunks F F' ts ts') :
    ts.length = ts'.length :=
  match h with
  | .nil => rfl
  | .cons _ h => congrArg (· + 1) h.length

theorem _root_.Lemma.Specification.SameThunks.get {ts ts' : List Thunk} (h : SameThunks F F' ts ts') {j : Nat} {t t' : Thunk}
    (hj : ts[j]? = some t) (hj' : ts'[j]? = some t') : SameThunk F F' t t' :=
  match h, j with
  | .nil, _ => by simp at hj
  | .cons h _, 0 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hj'
    subst hj hj'
    exact h
  | .cons _ h, j + 1 => by
    simp only [List.getElem?_cons_succ] at hj hj'
    exact h.get hj hj'

theorem _root_.Lemma.Specification.SameThunks.of_get {ts ts' : List Thunk} (hl : ts.length = ts'.length)
    (h : ∀ (j : Nat) t t', ts[j]? = some t → ts'[j]? = some t' → SameThunk F F' t t') :
    SameThunks F F' ts ts' := by
  induction ts generalizing ts' with
  | nil =>
    obtain rfl : ts' = [] := List.eq_nil_of_length_eq_zero hl.symm
    exact .nil
  | cons t ts ih =>
    cases ts' with
    | nil => simp at hl
    | cons t' ts' =>
      exact .cons (h 0 t t' rfl rfl) (ih (by simpa using hl) fun j a a' hj hj' =>
        h (j + 1) a a' (by simpa using hj) (by simpa using hj'))

theorem _root_.Lemma.Specification.SameThunks.append {ts ts' us us' : List Thunk} (h : SameThunks F F' ts ts')
    (hu : SameThunks F F' us us') : SameThunks F F' (ts ++ us) (ts' ++ us') :=
  match h with
  | .nil => hu
  | .cons h1 h2 => .cons h1 (h2.append hu)

/-- What two frames that are the same have. -/
theorem _root_.Lemma.Specification.Same.elim {i i' : Nat} (h : Same F F' i i') {f f' : Frame} (hi : F[i]? = some f)
    (hi' : F'[i']? = some f') : f.scope = f'.scope ∧ SameOrigin F F' f.origin f'.origin ∧
      SameThunks F F' (f.variables.val.map bound) (f'.variables.val.map bound) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain rfl := Option.some.inj (h1.symm.trans hi)
  obtain rfl := Option.some.inj (h2.symm.trans hi')
  exact ⟨h3, h4, h5⟩

theorem _root_.Lemma.Specification.Same.frames {i i' : Nat} (h : Same F F' i i') : ∃ f f', F[i]? = some f ∧
    F'[i']? = some f' := by
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨_, _, h1, h2⟩

end

/-! ## One frame is the same as one other -/

section

variable {p : Program} {request request' : Request} {F F' : List Frame}

/-- A frame is made in a frame before it. -/
theorem origin_before (h : FrameTree p request F) {i : Nat} {f : Frame} {pl : Place}
    (hi : F[i]? = some f) (hm : originPlace f.origin = some pl) : pl.frame.val < i := by
  obtain ⟨scope, hs⟩ := h.hasScope hi
  have made : ∀ d, IsMade p request F i d f.origin f.part → pl.frame.val < i := by
    intro d h
    cases ho : f.origin with
    | Root => rw [ho] at hm; simp [originPlace] at hm
    | Application place =>
      rw [ho] at hm h
      obtain rfl : place = pl := by simpa [originPlace] using hm
      obtain ⟨_, _, _, _, _, _, _, hlt, _⟩ := h
      exact hlt
    | Row place j =>
      rw [ho] at hm h
      obtain rfl : place = pl := by simpa [originPlace] using hm
      obtain ⟨_, _, _, _, _, _, _, _, hlt, _⟩ := h
      exact hlt
    | Predicate place => rw [ho] at h; exact h.elim
    | Element place j => rw [ho] at h; exact h.elim
  cases scope with
  | Root => rw [(h.atRoot hi hs).1] at hm; simp [originPlace] at hm
  | Definition d => exact made d (h.atDefinition hi hs)
  | Provider d => exact made d (h.atProvider hi hs).1
  | Predicate d x =>
    obtain ⟨place, _, _, _, ho, _, hlt, _⟩ := h.atPredicate hi hs
    rw [ho] at hm
    obtain rfl : place = pl := by simpa [originPlace] using hm
    exact hlt
  | Body e d =>
    obtain ⟨place, j, _, _, _, _, ho, _, _, hlt, _⟩ := h.atBody hi hs
    rw [ho] at hm
    obtain rfl : place = pl := by simpa [originPlace] using hm
    exact hlt

/-- A frame is the same as one frame of the second answer. -/
theorem _root_.Lemma.Specification.Same.right (h : FrameTree p request F) (h' : FrameTree p request' F') {i i' j' : Nat}
    (hi : Same F F' i i') (hj : Same F F' i j') : i' = j' := by
  induction i using Nat.strong_induction_on generalizing i' j' with
  | _ i ih =>
    obtain ⟨f, f', hf, hf'⟩ := hi.frames
    obtain ⟨-, g', -, hg'⟩ := hj.frames
    obtain ⟨hs, ho, -⟩ := hi.elim hf hf'
    obtain ⟨hs2, ho2, -⟩ := hj.elim hf hg'
    refine h'.once i' j' f' g' hf' hg' (hs.symm.trans hs2) ?_
    have hlt : ∀ pl, originPlace f.origin = some pl → pl.frame.val < i := fun _ => origin_before h hf
    have hp : ∀ {pl q q' : Place}, originPlace f.origin = some pl → pl.term = q.term →
        pl.term = q'.term → Same F F' pl.frame.val q.frame.val →
        Same F F' pl.frame.val q'.frame.val → q = q' := by
      intro pl q q' hm ht ht' hq hq'
      have := ih _ (hlt pl hm) hq hq'
      cases q
      cases q'
      simp only [Place.mk.injEq] at *
      exact ⟨UScalar.eq_of_val_eq this, ht.symm.trans ht'⟩
    clear hlt hi hj hs hs2
    generalize f.origin = o at ho ho2 hp
    generalize f'.origin = o' at ho ⊢
    generalize g'.origin = o'' at ho2 ⊢
    cases ho with
    | root => cases ho2; rfl
    | application ht hq =>
      cases ho2 with
      | application ht' hq' => rw [hp (rfl) ht ht' hq hq']
    | predicate ht hq =>
      cases ho2 with
      | predicate ht' hq' => rw [hp (rfl) ht ht' hq hq']
    | row ht hq =>
      cases ho2 with
      | row ht' hq' => rw [hp (rfl) ht ht' hq hq']
    | element ht hq =>
      cases ho2 with
      | element ht' hq' => rw [hp (rfl) ht ht' hq hq']

/-- A frame of the second answer is the same as one frame. -/
theorem _root_.Lemma.Specification.Same.left (h : FrameTree p request F) (h' : FrameTree p request' F') {i j i' : Nat}
    (hi : Same F F' i i') (hj : Same F F' j i') : i = j :=
  Same.right h' h hi.symm hj.symm

theorem _root_.Lemma.Specification.SamePlace.right (h : FrameTree p request F) (h' : FrameTree p request' F')
    {pl q q' : Place} (hq : SamePlace F F' pl q) (hq' : SamePlace F F' pl q') : q = q' := by
  have := Same.right h h' hq.2 hq'.2
  cases q
  cases q'
  simp only [Place.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq this, hq.1.symm.trans hq'.1⟩

theorem _root_.Lemma.Specification.SamePlace.left (h : FrameTree p request F) (h' : FrameTree p request' F')
    {pl pl' q : Place} (hq : SamePlace F F' pl q) (hq' : SamePlace F F' pl' q) : pl = pl' :=
  SamePlace.right h' h hq.symm hq'.symm

/-! ## The frames that the rules make -/

/-- The frames of an instance that is made in the same way. -/
theorem same_instance {d i i' : Usize} {origin origin' : Origin} {outer outer' : List Binding}
    {part part' : Option Usize} (h : IsInstance p F i d origin outer part)
    (h' : IsInstance p F' i' d origin' outer' part') (ho : SameOrigin F F' origin origin') :
    Same F F' i.val i'.val ∧ ∀ k k' : Usize, i.val = k.val + 1 → i'.val = k'.val + 1 →
      Same F F' k.val k'.val := by
  obtain ⟨D, k, f, g, hD, hk, hf, hg, sf, sg, -, -, of, og, -, -, -, -, vf, vg⟩ := h
  obtain ⟨D', k', f', g', hD', hk', hf', hg', sf', sg', -, -, of', og', -, -, -, -, vf', vg'⟩ := h'
  obtain rfl := Option.some.inj (hD.symm.trans hD')
  refine ⟨.mk hg hg' (sg.trans sg'.symm) (by rw [og, og']; exact ho)
    (by rw [vg, vg']; exact .nil), fun q q' hq hq' => ?_⟩
  obtain rfl : q = k := UScalar.eq_of_val_eq (by omega)
  obtain rfl : q' = k' := UScalar.eq_of_val_eq (by omega)
  exact .mk hf hf' (sf.trans sf'.symm) (by rw [of, of']; exact ho) (by rw [vf, vf']; exact .nil)

/-- The instances of one application at the same place. -/
theorem same_application {d i i' : Usize} {pl pl' : Place} {outer outer' : List Binding}
    {part part' : Option Usize} (h : IsInstance p F i d (.Application pl) outer part)
    (h' : IsInstance p F' i' d (.Application pl') outer' part') (hp : SamePlace F F' pl pl') :
    SameVal F F' (.instance i) (.instance i') :=
  .instance' (same_instance h h' (.application hp.1 hp.2)).1

/-- The rows of one parameter at the same place, when there are as many. -/
theorem same_rows {d : Usize} {pl pl' : Place} {is is' : List Usize} {outer outer' : List Binding}
    {rows rows' : List Usize} (h : AreRows p F is d pl outer rows)
    (h' : AreRows p F' is' d pl' outer' rows') (hp : SamePlace F F' pl pl')
    (hl : rows.length = rows'.length) (hm : rows.length ≤ Usize.max) :
    SameThunks F F' (is.map fun i => .ready (.instance i))
      (is'.map fun i => .ready (.instance i)) := by
  refine SameThunks.of_get (by simp only [List.length_map]; rw [h.1, h'.1, hl]) ?_
  intro j t t' hj hj'
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hj hj'
  obtain ⟨i, hi, rfl⟩ := hj
  obtain ⟨i', hi', rfl⟩ := hj'
  have hlt : j < rows.length := h.1 ▸ (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨n, hn⟩ : ∃ n, rows[j]? = some n := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨n', hn'⟩ : ∃ n, rows'[j]? = some n := ⟨_, List.getElem?_eq_getElem (hl ▸ hlt)⟩
  obtain ⟨u, rfl⟩ : ∃ u : Usize, u.val = j := ⟨Usize.ofNatCore j (by scalar_tac), by simp⟩
  exact .ready (.instance' (same_instance (h.2 u i n hi hn) (h'.2 u i' n' hi' hn')
    (.row hp.1 hp.2)).1)

/-- The frames for the predicates of one parameter at the same place, for the same value. -/
theorem same_predicate {k k' scope : Usize} {pl pl' : Place} {v v' : Val}
    (h : IsPredicate F k pl scope v) (h' : IsPredicate F' k' pl' scope v')
    (hp : SamePlace F F' pl pl') (hv : SameVal F F' v v') : Same F F' k.val k'.val := by
  obtain ⟨f, -, hf, -, sf, -, of, -, -, w, vf, rfl⟩ := h
  obtain ⟨f', -, hf', -, sf', -, of', -, -, w', vf', rfl⟩ := h'
  refine .mk hf hf' (sf.trans sf'.symm) (by rw [of, of']; exact .predicate hp.1 hp.2) ?_
  rw [vf, vf']
  exact .cons (.ready hv) .nil

/-- The frames for the same element of a list operator at the same place. -/
theorem same_element {k k' j scope : Usize} {pl pl' : Place} {e e' : Thunk}
    (h : IsElement F k pl j scope e) (h' : IsElement F' k' pl' j scope e')
    (hp : SamePlace F F' pl pl') (he : SameThunk F F' e e') : Same F F' k.val k'.val := by
  obtain ⟨f, c, hf, hc, sf, -, of, -, -, b, vf, rfl⟩ := h
  obtain ⟨f', c', hf', hc', sf', -, of', -, -, b', vf', rfl⟩ := h'
  refine .mk hf hf' (sf.trans sf'.symm) (by rw [of, of']; exact .element hp.1 hp.2) ?_
  rw [vf, vf', List.map_append, List.map_append]
  exact (hp.2.elim hc hc').2.2.append (.cons he .nil)

/-- The frames for the elements of the same list at the same place. -/
theorem same_elements {ks ks' : List Usize} {scope : Usize} {pl pl' : Place} {es es' : List Thunk}
    (h : AreElements F ks pl scope es) (h' : AreElements F' ks' pl' scope es')
    (hp : SamePlace F F' pl pl') (he : SameThunks F F' es es') (hm : es.length ≤ Usize.max) :
    List.Forall₂ (fun k k' : Usize => Same F F' k.val k'.val) ks ks' := by
  rw [List.forall₂_iff_get]
  have hl : ks.length = ks'.length := by rw [h.1, h'.1, he.length]
  refine ⟨hl, fun j hj hj' => ?_⟩
  have hlt : j < es.length := h.1 ▸ hj
  have hlt' : j < es'.length := h'.1 ▸ hj'
  obtain ⟨u, hu⟩ : ∃ u : Usize, u.val = j := ⟨Usize.ofNatCore j (by scalar_tac), by simp⟩
  have hk := List.getElem?_eq_getElem hj
  have hk' := List.getElem?_eq_getElem hj'
  have hx := List.getElem?_eq_getElem hlt
  have hx' := List.getElem?_eq_getElem hlt'
  exact same_element (h.2 u _ _ (by rw [hu]; exact hk) (by rw [hu]; exact hx))
    (h'.2 u _ _ (by rw [hu]; exact hk') (by rw [hu]; exact hx')) hp (he.get hx hx')

/-- The frames of the roots. -/
theorem same_root (h : IsRoot p F) (h' : IsRoot p F') (t : FrameTree p request F)
    (t' : FrameTree p request' F') (hp : ∀ site, failing p site = none) :
    Same F F' 0 0 ∧ Same F F' 1 1 ∧ Same F F' 2 2 := by
  obtain ⟨f, hf, sf, -, -, vf⟩ := h.root
  obtain ⟨f', hf', sf', -, -, vf'⟩ := h'.root
  obtain ⟨hr, -⟩ := root_scoped hp
  have of := (t.atRoot hf (by rw [scopeAt, sf]; exact hr)).1
  have of' := (t'.atRoot hf' (by rw [scopeAt, sf']; exact hr)).1
  obtain ⟨h2, h1⟩ := same_instance h.instance' h'.instance' .root
  exact ⟨.mk hf hf' (sf.trans sf'.symm) (by rw [of, of']; exact .root)
    (by rw [vf, vf']; exact .nil), h1 1#usize 1#usize (by simp) (by simp), h2⟩

end

/-! ## What a frame holds -/

/-- What an instance is given by the way that it is made: its definition, the bindings it receives,
and its part. -/
inductive Originates (p : Program) (request : Request) (frames : List Frame) :
    Usize → Origin → List Binding → Option Usize → Prop
  | root : Originates p request frames p.root .Root (rootBindings p) (some 1#usize)
  | application {pl : Place} {node : Node} {application : Application} {caller : Frame} :
      p.terms.val[pl.term.val]? = some node → node.term = .Apply application →
      frames[pl.frame.val]? = some caller →
      Originates p request frames application.definition (.Application pl)
        (bind application.providers.val pl.frame caller.implicits.val)
        (caller.part.bind fun n => childOf request n.val application.name.val)
  | row {pl : Place} {j d x n m : Usize} {node : Node} {caller : Frame} :
      p.terms.val[pl.term.val]? = some node → node.term = .Given x →
      frames[pl.frame.val]? = some caller → caller.part = some n →
      (rowsIn request n.val x.val)[j.val]? = some m →
      Originates p request frames d (.Row pl j) caller.implicits.val (some m)

section

variable {p : Program} {request : Request} {A : Answer}

theorem scopes_of (hp : ∀ site, failing p site = none) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) :
    p.scopes.val[definition.scope.val]? = some (.Definition d) ∧
      p.scopes.val[definition.provider_scope.val]? = some (.Provider d) := by
  have hs := hp (.Definition d)
  simp only [failing, hd] at hs
  exact ⟨(firstOf_none hs).1, (firstOf_none hs).2.1⟩

theorem parameter_scoped (hp : ∀ site, failing p site = none) {d x : Usize}
    {definition : Definition} {parameter : Parameter}
    (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter) :
    ParameterScoped p definition d x parameter := by
  have hs := hp (.Definition d)
  simp only [failing, hd] at hs
  exact (firstOf_none hs).2.2.2.2.2.1 x parameter hx

/-- The place that a frame is made for has an entry, which its rule gives. -/
theorem _root_.Lemma.Specification.Good.entry (h : Good p request A) {i : Nat} {f : Frame} {pl : Place}
    (hi : A.frames.val[i]? = some f) (hm : originPlace f.origin = some pl) :
    ∃ e ∈ A.entries.val, e.place = pl ∧ ∃ node caller reads,
      p.terms.val[pl.term.val]? = some node ∧ A.frames.val[pl.frame.val]? = some caller ∧
      caller.scope = node.scope ∧ readPlaces A.entries.val e.reads.val =
        reads.map (fun r => (some r.1, r.2)) ∧
      Rule p request A.frames.val (analysisAt A.entries.val) pl (reading e.analysis) reads
        node.term := by
  obtain ⟨e, he, rfl⟩ := h.made i f pl hi hm
  obtain ⟨node, caller, hn, hc, hs, reads, hr, hrule⟩ := h.isAnswer.ruled e he
  exact ⟨e, he, rfl, node, caller, reads, hn, hc, hs, hr, hrule⟩

/-- The frames of an instance, by the rule of the place that it is made for. -/
theorem _root_.Lemma.Specification.Good.instance_ruled (h : Good p request A) (hp : ∀ site, failing p site = none) {i : Nat}
    {f : Frame} {d : Usize} (hi : A.frames.val[i]? = some f)
    (hm : IsMade p request A.frames.val i d f.origin f.part) :
    ∃ w outer part, IsInstance p A.frames.val w d f.origin outer part ∧
      Originates p request A.frames.val d f.origin outer part := by
  cases ho : f.origin with
  | Root =>
    rw [ho] at hm
    obtain ⟨rfl, -⟩ := hm
    exact ⟨_, _, _, h.isAnswer.root.instance', .root⟩
  | Application pl =>
    rw [ho] at hm
    obtain ⟨node, application, caller, hn, ha, rfl, hc, -, -, -⟩ := hm
    obtain ⟨e, -, -, node', caller', reads, hn', hc', -, -, hrule⟩ := h.entry hi (by rw [ho]; rfl)
    obtain rfl := Option.some.inj (hn'.symm.trans hn)
    obtain rfl := Option.some.inj (hc'.symm.trans hc)
    rw [ha] at hrule
    obtain ⟨frame, w, hf, -, -, hw⟩ := hrule
    obtain rfl := Option.some.inj (hf.symm.trans hc)
    exact ⟨w, _, _, hw, .application hn ha hc⟩
  | Row pl j =>
    rw [ho] at hm
    obtain ⟨caller, d', definition, x, parameter, n, m, hc, -, hat, hdef, hx, ht, hr, hcn, hpart,
      hrow⟩ := hm
    obtain ⟨e, -, -, node, caller', reads, hn, hc', -, -, hrule⟩ := h.entry hi (by rw [ho]; rfl)
    obtain rfl := Option.some.inj (hc'.symm.trans hc)
    obtain ⟨u, rfl⟩ : ∃ u : Usize, u.val = x := by
      have hlt := (List.getElem?_eq_some_iff.mp hx).1
      have := definition.parameters.property
      exact ⟨Usize.ofNatCore x (by scalar_tac), by simp⟩
    obtain ⟨-, ⟨node', hn', -, hg⟩, -⟩ := parameter_scoped hp hdef hx
    rw [← ht, hn] at hn'
    obtain rfl := Option.some.inj hn'
    rw [hg] at hrule
    obtain ⟨frame, definition', parameter', hf, hd', hx', hrule⟩ := hrule
    obtain rfl := Option.some.inj (hc.symm.trans hf)
    have hd'' : definitionAt p A.frames.val pl.frame = some definition := by
      unfold scopeAt at hat
      simp [definitionAt, hc, hat, definitionOf, hdef]
    obtain rfl := Option.some.inj (hd'.symm.trans hd'')
    obtain rfl := Option.some.inj (hx'.symm.trans hx)
    have hgiven : ∃ rows, provided request caller' u = some (.Rows rows) ∧
        rows.val[j.val]? = some m := by
      unfold rowsIn at hrow
      unfold provided
      simp only [hcn, Bind.bind, Option.bind]
      split at hrow
      · rename_i part hpart'
        simp only [hpart']
        split at hrow
        · rename_i rows hrows
          simp only [hrows]
          exact ⟨rows, rfl, hrow⟩
        · simp at hrow
      · simp at hrow
    obtain ⟨rows, hgiven, hrows⟩ := hgiven
    rw [hgiven] at hrule
    obtain ⟨-, d₂, is, hd₂, hare, -⟩ := hrule
    obtain rfl := Option.some.inj (hd₂.symm.trans hr)
    obtain ⟨w, hw⟩ : ∃ w, is[j.val]? = some w :=
      ⟨_, List.getElem?_eq_getElem (hare.1 ▸ (List.getElem?_eq_some_iff.mp hrows).1)⟩
    exact ⟨w, _, _, hare.2 j w m hw hrows, .row hn hg hc hcn hrow⟩
  | Predicate pl => rw [ho] at hm; exact hm.elim
  | Element pl j => rw [ho] at hm; exact hm.elim

/-- An index of a frame, as one of the machine. -/
theorem frame_index {i : Nat} {f : Frame} (hi : A.frames.val[i]? = some f) :
    ∃ u : Usize, u.val = i := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have := A.frames.property
  exact ⟨Usize.ofNatCore i (by scalar_tac), by simp⟩

/-- A frame is formed in its place. -/
theorem _root_.Lemma.Specification.Good.formedAt (h : Good p request A) {i : Usize} {f : Frame}
    (hi : A.frames.val[i.val]? = some f) : Formed p A.frames.val i :=
  h.formed i (List.getElem?_eq_some_iff.mp hi).1

/-- The two frames of an instance. -/
theorem instance_frames (hp : ∀ site, failing p site = none) {frames : List Frame} {i d : Usize}
    {origin : Origin} {outer : List Binding} {part : Option Usize}
    (h : IsInstance p frames i d origin outer part) {u : Nat} {f : Frame}
    (hf : frames[u]? = some f) (hu : i.val = u ∨ i.val = u + 1) :
    (scopeAt p f = some (.Definition d) ∨ scopeAt p f = some (.Provider d)) ∧
      f.origin = origin ∧ f.part = part := by
  obtain ⟨D, k, a, b, hD, hk, ha, hb, sa, sb, -, -, oa, ob, pa, pb, -⟩ := h
  obtain ⟨hD1, hD2⟩ := scopes_of hp hD
  rcases hu with hu | hu
  · rw [hu] at hb
    obtain rfl := Option.some.inj (hb.symm.trans hf)
    exact ⟨.inl (by rw [scopeAt, sb, hD1]), ob, pb⟩
  · have : k.val = u := by omega
    rw [this] at ha
    obtain rfl := Option.some.inj (ha.symm.trans hf)
    exact ⟨.inr (by rw [scopeAt, sa, hD2]), oa, pa⟩

theorem _root_.Lemma.Specification.FrameTree.instance_made {frames : List Frame} (h : FrameTree p request frames) {i : Nat}
    {f : Frame} {d : Usize} (hi : frames[i]? = some f)
    (hs : scopeAt p f = some (.Definition d) ∨ scopeAt p f = some (.Provider d)) :
    IsMade p request frames i d f.origin f.part := by
  rcases hs with hs | hs
  · exact h.atDefinition hi hs
  · exact (h.atProvider hi hs).1

theorem _root_.Lemma.Specification.Good.scope_zero (h : Good p request A) (hp : ∀ site, failing p site = none) {f : Frame}
    (hi : A.frames.val[0]? = some f) : scopeAt p f = some .Root := by
  obtain ⟨g, hg, hs, -⟩ := h.isAnswer.root.root
  obtain rfl := Option.some.inj (hg.symm.trans hi)
  rw [scopeAt, hs]
  exact (root_scoped hp).1

/-- The frames of the instance of a frame of a definition or of providers. -/
theorem _root_.Lemma.Specification.Good.instance_held (h : Good p request A) (hp : ∀ site, failing p site = none) {i : Nat}
    {f : Frame} {d : Usize} (hi : A.frames.val[i]? = some f)
    (hs : scopeAt p f = some (.Definition d) ∨ scopeAt p f = some (.Provider d)) :
    ∃ w outer, IsInstance p A.frames.val w d f.origin outer f.part ∧
      Originates p request A.frames.val d f.origin outer f.part ∧
      (w.val = i ∨ w.val = i + 1) := by
  have hm := h.tree.instance_made hi hs
  obtain ⟨w, outer, part, hw, hor⟩ := h.instance_ruled hp hi hm
  obtain ⟨u, rfl⟩ := frame_index hi
  have key : ∀ {i₀ d₀ : Usize} {origin₀ outer₀ part₀},
      IsInstance p A.frames.val i₀ d₀ origin₀ outer₀ part₀ →
      (i₀.val = u.val ∨ i₀.val = u.val + 1) → w.val = u.val ∨ w.val = u.val + 1 := by
    intro i₀ d₀ origin₀ outer₀ part₀ hin hi₀
    obtain ⟨hs₀, ho₀, -⟩ := instance_frames hp hin hi hi₀
    have hd : d₀ = d := by
      rcases hs with hs | hs <;> rcases hs₀ with hs₀ | hs₀ <;> rw [hs] at hs₀ <;> simp at hs₀
      · exact hs₀.symm
      · exact hs₀.symm
    subst hd
    obtain ⟨D, -, -, b, hD, -, -, hb, -, sb, -, -, -, ob, -⟩ := hw
    obtain ⟨D₀, -, -, b₀, hD₀, -, -, hb₀, -, sb₀, -, -, -, ob₀, -⟩ := hin
    obtain rfl := Option.some.inj (hD₀.symm.trans hD)
    have := h.tree.once _ _ _ _ hb hb₀ (sb.trans sb₀.symm) (by rw [ob, ob₀, ho₀])
    omega
  have hat : w.val = u.val ∨ w.val = u.val + 1 := by
    cases h.formedAt hi with
    | root =>
      have h0 := h.scope_zero hp (by simpa using hi)
      rw [h0] at hs
      simp at hs
    | providers hin hk => exact key hin (.inr hk)
    | instance' hin => exact key hin (.inl rfl)
    | predicate hin =>
      obtain ⟨f₀, -, hf₀, -, -, -, ho, -⟩ := hin
      obtain rfl := Option.some.inj (hf₀.symm.trans hi)
      rw [ho] at hm
      exact hm.elim
    | element hin =>
      obtain ⟨f₀, -, hf₀, -, -, -, ho, -⟩ := hin
      obtain rfl := Option.some.inj (hf₀.symm.trans hi)
      rw [ho] at hm
      exact hm.elim
  obtain ⟨-, -, hpart⟩ := instance_frames hp hw hi hat
  subst hpart
  exact ⟨w, outer, hw, hor, hat⟩

/-- The frame of the root binding terms. -/
theorem _root_.Lemma.Specification.Good.root_held (h : Good p request A) (hp : ∀ site, failing p site = none) {i : Nat}
    {f : Frame} (hi : A.frames.val[i]? = some f) (hs : scopeAt p f = some .Root) : i = 0 := by
  obtain ⟨ho, -⟩ := h.tree.atRoot hi hs
  obtain ⟨u, rfl⟩ := frame_index hi
  cases h.formedAt hi with
  | root => simp
  | providers hin hk =>
    have := (instance_frames hp hin hi (.inr hk)).1
    rw [hs] at this
    simp at this
  | instance' hin =>
    have := (instance_frames hp hin hi (.inl rfl)).1
    rw [hs] at this
    simp at this
  | predicate hin =>
    obtain ⟨f₀, -, hf₀, -, -, -, ho', -⟩ := hin
    obtain rfl := Option.some.inj (hf₀.symm.trans hi)
    rw [ho] at ho'
    cases ho'
  | element hin =>
    obtain ⟨f₀, -, hf₀, -, -, -, ho', -⟩ := hin
    obtain rfl := Option.some.inj (hf₀.symm.trans hi)
    rw [ho] at ho'
    cases ho'

/-- A frame that is made for predicates or an element is not of an instance or of the root. -/
theorem _root_.Lemma.Specification.Good.inner (h : Good p request A) (hp : ∀ site, failing p site = none) {u : Usize}
    {f : Frame} (hi : A.frames.val[u.val]? = some f)
    (hm : ∀ d, ¬ IsMade p request A.frames.val u.val d f.origin f.part) (hr : f.origin ≠ .Root) :
    (∃ place scope v, IsPredicate A.frames.val u place scope v) ∨
      ∃ place j scope e, IsElement A.frames.val u place j scope e := by
  cases h.formedAt hi with
  | root => exact (hr (h.tree.atRoot hi (h.scope_zero hp (by simpa using hi))).1).elim
  | providers hin hk =>
    exact (hm _ (h.tree.instance_made hi (instance_frames hp hin hi (.inr hk)).1)).elim
  | instance' hin =>
    exact (hm _ (h.tree.instance_made hi (instance_frames hp hin hi (.inl rfl)).1)).elim
  | predicate hin => exact .inl ⟨_, _, _, hin⟩
  | element hin => exact .inr ⟨_, _, _, _, hin⟩

/-- The frame of the predicates of a parameter. -/
theorem _root_.Lemma.Specification.Good.predicate_held (h : Good p request A) (hp : ∀ site, failing p site = none) {i : Nat}
    {f : Frame} {pl : Place} (hi : A.frames.val[i]? = some f) (ho : f.origin = .Predicate pl) :
    ∃ caller, A.frames.val[pl.frame.val]? = some caller ∧ f.instance = pl.frame ∧
      f.implicits.val = caller.implicits.val ∧ f.part = caller.part := by
  obtain ⟨u, rfl⟩ := frame_index hi
  rcases h.inner hp hi (by rw [ho]; exact fun _ h => h) (by rw [ho]; simp) with
    ⟨_, _, _, f₀, c, hf₀, hc, -, hin, ho', him, hpa, -⟩ |
    ⟨_, _, _, _, f₀, c, hf₀, hc, -, hin, ho', him, hpa, -⟩
  all_goals
    obtain rfl := Option.some.inj (hf₀.symm.trans hi)
    rw [ho] at ho'
    cases ho'
  exact ⟨c, hc, hin, him, hpa⟩

/-- The frame of an element of a list operator. -/
theorem _root_.Lemma.Specification.Good.element_held (h : Good p request A) (hp : ∀ site, failing p site = none) {i : Nat}
    {f : Frame} {pl : Place} {j : Usize} (hi : A.frames.val[i]? = some f)
    (ho : f.origin = .Element pl j) :
    ∃ caller, A.frames.val[pl.frame.val]? = some caller ∧ f.instance = caller.instance ∧
      f.implicits.val = caller.implicits.val ∧ f.part = caller.part := by
  obtain ⟨u, rfl⟩ := frame_index hi
  rcases h.inner hp hi (by rw [ho]; exact fun _ h => h) (by rw [ho]; simp) with
    ⟨_, _, _, f₀, c, hf₀, hc, -, hin, ho', him, hpa, -⟩ |
    ⟨_, _, _, _, f₀, c, hf₀, hc, -, hin, ho', him, hpa, -⟩
  all_goals
    obtain rfl := Option.some.inj (hf₀.symm.trans hi)
    rw [ho] at ho'
    cases ho'
  exact ⟨c, hc, hin, him, hpa⟩

end

/-! ## What frames that are the same hold -/

/-- The same binding of an implicit parameter in two answers. -/
inductive SameBinding (F F' : List Frame) : Binding → Binding → Prop
  | root : SameBinding F F' .Root .Root
  | place {pl pl'} : SamePlace F F' pl pl' → SameBinding F F' (.Place pl) (.Place pl')

/-- The parts of a frame in two answers: the same one, or one that the first request does not
have. -/
def SamePart (φ : Nat → Nat) (request : Request) (part part' : Option Usize) : Prop :=
  match part with
  | some n => ∃ m, part' = some m ∧ m.val = φ n.val
  | none => ∀ m, part' = some m → ∀ n, n < request.parts.val.length → φ n ≠ m.val

/-- What two frames that are the same have the same. -/
structure SameHeld (p : Program) (request : Request) (φ : Nat → Nat) (F F' : List Frame)
    (f f' : Frame) : Prop where
  implicits : List.Forall₂ (SameBinding F F') f.implicits.val f'.implicits.val
  part : SamePart φ request f.part f'.part
  /-- But the frame of the root binding terms has no instance. -/
  instance' : ∀ scope d, scopeAt p f = some scope → definitionOf scope = some d →
    Same F F' f.instance.val f'.instance.val

theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {g : Nat} {a : α} {b : β} (ha : l[g]? = some a)
    (hb : l'[g]? = some b) : R a b := by
  obtain ⟨-, h⟩ := List.forall₂_iff_get.mp h
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hl', rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact h g hl hl'

theorem same_root_bindings {F F' : List Frame} (p : Program) :
    List.Forall₂ (SameBinding F F') (rootBindings p) (rootBindings p) := by
  rw [List.forall₂_iff_get]
  refine ⟨rfl, fun g h h' => ?_⟩
  simp only [rootBindings, List.get_eq_getElem, List.getElem_map]
  exact .root

theorem same_bind {F F' : List Frame} {providers : List Provider} {k k' : Usize}
    {outer outer' : List Binding} (hk : Same F F' k.val k'.val)
    (h : List.Forall₂ (SameBinding F F') outer outer') :
    List.Forall₂ (SameBinding F F') (Specification.bind providers k outer)
      (Specification.bind providers k' outer') := by
  obtain ⟨hl, h⟩ := List.forall₂_iff_get.mp h
  rw [List.forall₂_iff_get]
  refine ⟨by simp [Specification.bind, hl], fun g hg hg' => ?_⟩
  simp only [Specification.bind, List.get_eq_getElem, List.getElem_mapIdx]
  cases hp : providerOf providers g with
  | none =>
    simp only [Specification.bind, List.length_mapIdx] at hg hg'
    exact h g hg hg'
  | some term => exact .place ⟨rfl, hk⟩

section

variable {p : Program} {rows rows' : Nat} {request request' : Request}
  {owners owners' : List intake.Owner} {φ : Nat → Nat}

theorem rowsIn_valueOf (request : Request) (n x : Nat) : rowsIn request n x =
    match valueOf request n x with
    | some (.Rows rows) => rows.val
    | _ => [] := by
  unfold rowsIn valueOf
  cases request.parts.val[n]? with
  | none => rfl
  | some part =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rcases part.values.val[x]? with _ | (_ | g)
    · rfl
    · rfl
    · cases g <;> rfl

/-- The rows of a request value are rows of the same parameter in a request with more data. -/
theorem _root_.Lemma.Specification.Extends.row (hx : Extends p owners' φ request request') {n x j : Nat} {c : Usize}
    (h : refOf request (.row n x j) = some c) :
    ∃ c', refOf request' (.row (φ n) x j) = some c' ∧ c'.val = φ c.val := by
  simp only [refOf] at h ⊢
  rw [rowsIn_valueOf] at h ⊢
  cases hv : valueOf request n x with
  | none => rw [hv] at h; simp at h
  | some g =>
    rw [hv] at h
    obtain ⟨g', hg', hs⟩ := hx.value n x g hv
    rw [hg']
    cases hs with
    | item => simp at h
    | list => simp at h
    | rows hl hr =>
      simp only at h ⊢
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h
      have hc := List.getElem?_eq_getElem (hl ▸ hlt)
      exact ⟨_, hc, hr _ _ _ h hc⟩

/-- A child of a part that the first request does not give one is not a part of the first
request. -/
theorem fresh_child (ho' : OwnersOk p rows request' owners')
    (hx : Extends p owners' φ request request') {m k : Nat} {c : Usize}
    (hc : childOf request' m k = some c)
    (hn : ∀ n, n < request.parts.val.length → φ n = m → childOf request n k = none) :
    ∀ n, n < request.parts.val.length → φ n ≠ c.val := by
  intro n hlt hnc
  have hmlt : m < request'.parts.val.length := by
    unfold childOf at hc
    cases h : request'.parts.val[m]? with
    | none => rw [h] at hc; simp at hc
    | some part => exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨owner, hown⟩ : ∃ owner, owners'[m]? = some owner :=
    ⟨_, List.getElem?_eq_getElem (ho'.length ▸ hmlt)⟩
  have h2 := (ho'.ref (.child m k) c owner hc hown).2.1
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · have := hx.root; omega
      · have := hx.instance'; omega
    · exact h
  obtain ⟨u, rfl⟩ : ∃ u : Usize, u.val = n := by
    have := request.parts.property
    exact ⟨Usize.ofNatCore n (by scalar_tac), by simp⟩
  obtain ⟨r, hr⟩ := hx.referred u hn2 hlt
  cases r with
  | child n₀ k₀ =>
    obtain ⟨c', hc', hcv⟩ := hx.child n₀ k₀ u hr
    obtain rfl : c' = c := UScalar.eq_of_val_eq (by omega)
    obtain ⟨h1, rfl⟩ := Ref.child.inj (ho'.once (.child (φ n₀) k₀) (.child m k) c' hc' hc)
    have hlt₀ : n₀ < request.parts.val.length := by
      simp only [refOf, childOf] at hr
      cases h : request.parts.val[n₀]? with
      | none => rw [h] at hr; simp at hr
      | some part => exact (List.getElem?_eq_some_iff.mp h).1
    have := hn n₀ hlt₀ h1
    simp only [refOf] at hr
    rw [this] at hr
    simp at hr
  | row n₀ x j =>
    obtain ⟨c', hc', hcv⟩ := hx.row hr
    obtain rfl : c' = c := UScalar.eq_of_val_eq (by omega)
    cases ho'.once (.row (φ n₀) x j) (.child m k) c' hc' hc

/-- The parts of an application in frames that have the same parts. -/
theorem SamePart.child (ho' : OwnersOk p rows request' owners')
    (hx : Extends p owners' φ request request') {part part' : Option Usize} {k : Nat}
    (h : SamePart φ request part part') :
    SamePart φ request (part.bind fun n => childOf request n.val k)
      (part'.bind fun n => childOf request' n.val k) := by
  cases part with
  | some n =>
    obtain ⟨m, rfl, hm⟩ := h
    simp only [Option.bind_some]
    cases hc : childOf request n.val k with
    | some c =>
      obtain ⟨c', hc', hcv⟩ := hx.child _ _ _ hc
      exact ⟨c', by rw [hm]; exact hc', hcv⟩
    | none =>
      intro c hc'
      refine fresh_child ho' hx hc' fun n' _ hn' => ?_
      rw [hm] at hn'
      rw [hx.injective _ _ hn']
      exact hc
  | none =>
    intro c hc'
    cases part' with
    | none => simp at hc'
    | some m => exact fresh_child ho' hx hc' fun n hn hm => (h m rfl n hn hm).elim

/-- What the instances of frames that are the same receive. -/
theorem same_originates (hx : Extends p owners' φ request request')
    (ho' : OwnersOk p rows request' owners') {F F' : List Frame} {d d' : Usize}
    {origin origin' : Origin} {outer outer' : List Binding} {part part' : Option Usize}
    (h : Originates p request F d origin outer part)
    (h' : Originates p request' F' d' origin' outer' part') (ho : SameOrigin F F' origin origin')
    (callers : ∀ pl pl' c c', originPlace origin = some pl → originPlace origin' = some pl' →
      F[pl.frame.val]? = some c → F'[pl'.frame.val]? = some c' → SameHeld p request φ F F' c c') :
    List.Forall₂ (SameBinding F F') outer outer' ∧ SamePart φ request part part' := by
  cases h with
  | root =>
    cases ho
    cases h'
    refine ⟨same_root_bindings p, _, rfl, ?_⟩
    have := hx.instance'
    simpa using this.symm
  | application hn ha hc =>
    cases ho with
    | application ht hs =>
      cases h' with
      | application hn' ha' hc' =>
        rw [ht, hn'] at hn
        obtain rfl := Option.some.inj hn
        rw [ha] at ha'
        obtain rfl := Term.Apply.inj ha'
        have hcc := callers _ _ _ _ rfl rfl hc hc'
        exact ⟨same_bind hs hcc.implicits, hcc.part.child ho' hx⟩
  | row hn ha hc hcn hr =>
    cases ho with
    | row ht hs =>
      cases h' with
      | row hn' ha' hc' hcn' hr' =>
        rw [ht, hn'] at hn
        obtain rfl := Option.some.inj hn
        rw [ha] at ha'
        obtain rfl := Term.Given.inj ha'
        have hcc := callers _ _ _ _ rfl rfl hc hc'
        have hpart := hcc.part
        rw [hcn] at hpart
        obtain ⟨m, hm, hmv⟩ := hpart
        rw [hcn'] at hm
        obtain rfl := Option.some.inj hm
        obtain ⟨c', hc₂, hcv⟩ := hx.row (n := _) (x := _) (j := _) hr
        rw [← hmv] at hc₂
        simp only [refOf] at hc₂
        rw [hr'] at hc₂
        obtain rfl := Option.some.inj hc₂
        exact ⟨hcc.implicits, _, rfl, hcv⟩

variable {A A' : Answer}

/-- Frames that are the same hold the same: their instance, their implicit parameters, and their
part. -/
theorem _root_.Lemma.Specification.Same.holds (hp : ∀ site, failing p site = none) (ho' : OwnersOk p rows request' owners')
    (hx : Extends p owners' φ request request') (h : Good p request A) (h' : Good p request' A')
    {i i' : Nat} (hi : Same A.frames.val A'.frames.val i i') {f f' : Frame}
    (hf : A.frames.val[i]? = some f) (hf' : A'.frames.val[i']? = some f') :
    SameHeld p request φ A.frames.val A'.frames.val f f' := by
  induction i using Nat.strong_induction_on generalizing i' f f' with
  | _ i ih =>
    obtain ⟨hs, ho, -⟩ := hi.elim hf hf'
    obtain ⟨scope, hat⟩ := h.tree.hasScope hf
    have hat' : scopeAt p f' = some scope := by rw [scopeAt, ← hs]; exact hat
    have callers : ∀ pl pl' c c', originPlace f.origin = some pl → originPlace f'.origin = some pl' →
        A.frames.val[pl.frame.val]? = some c → A'.frames.val[pl'.frame.val]? = some c' →
        SameHeld p request φ A.frames.val A'.frames.val c c' := by
      intro pl pl' c c' hm hm' hc hc'
      refine ih _ (origin_before h.tree hf hm) (i' := pl'.frame.val) ?_ hc hc'
      generalize f.origin = o at ho hm
      generalize f'.origin = o' at ho hm'
      cases ho <;> simp only [originPlace, Option.some.injEq, reduceCtorEq] at hm hm' <;>
        (subst hm hm'; assumption)
    have instance' : ∀ d, (scopeAt p f = some (.Definition d) ∨
        scopeAt p f = some (.Provider d)) →
        SameHeld p request φ A.frames.val A'.frames.val f f' := by
      intro d hd
      have hd' : scopeAt p f' = some (.Definition d) ∨ scopeAt p f' = some (.Provider d) := by
        rw [hat'] at *
        rw [hat] at hd
        exact hd
      obtain ⟨w, outer, hw, hor, hwi⟩ := h.instance_held hp hf hd
      obtain ⟨w', outer', hw', hor', hwi'⟩ := h'.instance_held hp hf' hd'
      obtain ⟨hout, hpart⟩ := same_originates hx ho' hor hor' ho callers
      obtain ⟨hsw, hsk⟩ := same_instance hw hw' ho
      obtain ⟨D, k, a, b, hD, hk, ha, hb, sa, sb, ia, ib, -, -, -, -, ma, mb, -⟩ := hw
      obtain ⟨D', k', a', b', hD', hk', ha', hb', sa', sb', ia', ib', -, -, -, -, ma', mb', -⟩ :=
        hw'
      obtain rfl := Option.some.inj (hD'.symm.trans hD)
      obtain ⟨hE1, hE2⟩ := scopes_of hp hD
      have hsk := hsk k k' hk hk'
      have hne : D'.scope ≠ D'.provider_scope := by
        intro he
        rw [he, hE2] at hE1
        simp at hE1
      rcases hwi with hwi | hwi
      · rw [hwi] at hb
        obtain rfl := Option.some.inj (hb.symm.trans hf)
        have hwi' : w'.val = i' := by
          rcases hwi' with hwi' | hwi'
          · exact hwi'
          · have : k'.val = i' := by omega
            rw [this] at ha'
            obtain rfl := Option.some.inj (ha'.symm.trans hf')
            exact (hne (sb.symm.trans (hs.trans sa'))).elim
        rw [hwi'] at hb'
        obtain rfl := Option.some.inj (hb'.symm.trans hf')
        exact ⟨by rw [mb, mb']; exact same_bind hsk hout, hpart,
          fun _ _ _ _ => by rw [ib, ib']; exact hsw⟩
      · have hki : k.val = i := by omega
        rw [hki] at ha
        obtain rfl := Option.some.inj (ha.symm.trans hf)
        have hwi' : k'.val = i' := by
          rcases hwi' with hwi' | hwi'
          · rw [hwi'] at hb'
            obtain rfl := Option.some.inj (hb'.symm.trans hf')
            exact (hne (sb'.symm.trans (hs.symm.trans sa))).elim
          · omega
        rw [hwi'] at ha'
        obtain rfl := Option.some.inj (ha'.symm.trans hf')
        exact ⟨by rw [ma, ma']; exact hout, hpart, fun _ _ _ _ => by rw [ia, ia']; exact hsw⟩
    cases scope with
    | Root =>
      obtain rfl := h.root_held hp hf hat
      obtain rfl := h'.root_held hp hf' hat'
      obtain ⟨g, hg, -, mg, pg, -⟩ := h.isAnswer.root.root
      obtain ⟨g', hg', -, mg', pg', -⟩ := h'.isAnswer.root.root
      obtain rfl := Option.some.inj (hg.symm.trans hf)
      obtain rfl := Option.some.inj (hg'.symm.trans hf')
      refine ⟨by rw [mg, mg']; exact same_root_bindings p, ?_, fun scope d hsc hd => ?_⟩
      · rw [pg, pg']
        have := hx.root
        exact ⟨_, rfl, by simpa using this.symm⟩
      · rw [hat] at hsc
        obtain rfl := Option.some.inj hsc
        simp [definitionOf] at hd
    | Definition d => exact instance' d (.inl hat)
    | Provider d => exact instance' d (.inr hat)
    | Predicate d x =>
      obtain ⟨pl, c, -, -, hor, hc, -⟩ := h.tree.atPredicate hf hat
      obtain ⟨pl', c', -, -, hor', hc', -⟩ := h'.tree.atPredicate hf' hat'
      obtain ⟨c₂, hc₂, hin, him, hpa⟩ := h.predicate_held hp hf hor
      obtain ⟨c₂', hc₂', hin', him', hpa'⟩ := h'.predicate_held hp hf' hor'
      have hcc := callers pl pl' c₂ c₂' (by rw [hor]; rfl) (by rw [hor']; rfl) hc₂ hc₂'
      rw [hor, hor'] at ho
      refine ⟨by rw [him, him']; exact hcc.implicits, by rw [hpa, hpa']; exact hcc.part,
        fun _ _ _ _ => ?_⟩
      rw [hin, hin']
      cases ho with
      | predicate _ hs => exact hs
    | Body e d =>
      obtain ⟨pl, j, c, node, each, -, hor, hple, hc, -, hn, hnt, hcs, -⟩ := h.tree.atBody hf hat
      obtain ⟨pl', j', c', -, -, -, hor', -⟩ := h'.tree.atBody hf' hat'
      obtain ⟨c₂, hc₂, hin, him, hpa⟩ := h.element_held hp hf hor
      obtain ⟨c₂', hc₂', hin', him', hpa'⟩ := h'.element_held hp hf' hor'
      obtain rfl := Option.some.inj (hc₂.symm.trans hc)
      have hcc := callers pl pl' c₂ c₂' (by rw [hor]; rfl) (by rw [hor']; rfl) hc₂ hc₂'
      refine ⟨by rw [him, him']; exact hcc.implicits, by rw [hpa, hpa']; exact hcc.part,
        fun _ _ _ _ => ?_⟩
      rw [hin, hin']
      obtain ⟨outer, hos, -, hm⟩ := term_scoped hp hn
      rw [hnt] at hm
      obtain ⟨⟨d', hd', -⟩, -⟩ := hm
      exact hcc.instance' outer d' (by rw [scopeAt, hcs]; exact hos) hd'

/-! ## What the requests give -/

theorem provided_eq (request : Request) (f : Frame) (x : Usize) :
    provided request f x = f.part.bind fun n => valueOf request n.val x.val := rfl

/-- What the request gives a parameter of an instance, the request with more data gives it. -/
theorem same_provided (hx : Extends p owners' φ request request') {f f' : Frame}
    (hpart : SamePart φ request f.part f'.part) {x : Usize} {g : Given}
    (hg : provided request f x = some g) :
    ∃ g', provided request' f' x = some g' ∧ SameGiven φ g g' := by
  rw [provided_eq] at hg ⊢
  cases hn : f.part with
  | none => rw [hn] at hg; simp at hg
  | some n =>
    rw [hn] at hg hpart
    obtain ⟨m, hm, hmv⟩ := hpart
    obtain ⟨g', hg', hs⟩ := hx.value _ _ _ hg
    exact ⟨g', by rw [hm]; simpa [hmv] using hg', hs⟩

/-- What only the request with more data gives is of a required parameter. -/
theorem more_provided (hp : ∀ site, failing p site = none)
    (ho' : OwnersOk p rows request' owners') (hx : Extends p owners' φ request request')
    (h' : Good p request' A') {i' : Nat} {f f' : Frame} (hf' : A'.frames.val[i']? = some f')
    (hpart : SamePart φ request f.part f'.part) {d x : Usize} {definition : Definition}
    {parameter : Parameter} (hs : scopeAt p f' = some (.Definition d))
    (hd : p.definitions.val[d.val]? = some definition)
    (hpx : definition.parameters.val[x.val]? = some parameter) {g : Given}
    (hn : provided request f x = none) (hg : provided request' f' x = some g) :
    parameter.default = none ∧ parameter.declared.list = none := by
  rw [provided_eq] at hn hg
  cases hm : f'.part with
  | none => rw [hm] at hg; simp at hg
  | some m =>
    rw [hm] at hg hpart
    simp only [Option.bind_some] at hg
    rcases hx.more _ _ _ hg with ⟨n, g₀, hnm, hg₀⟩ | ⟨owner, d', D, P, hown, hod, hD, hP, h1, h2⟩
    · cases hfn : f.part with
      | none =>
        rw [hfn] at hpart
        have hlt : n < request.parts.val.length := by
          unfold valueOf at hg₀
          cases h : request.parts.val[n]? with
          | none => rw [h] at hg₀; simp at hg₀
          | some part => exact (List.getElem?_eq_some_iff.mp h).1
        exact (hpart m rfl n hlt hnm).elim
      | some n' =>
        rw [hfn] at hpart hn
        obtain ⟨m', hm', hmv⟩ := hpart
        obtain rfl := Option.some.inj hm'
        have := hx.injective _ _ (hnm.trans hmv)
        subst this
        simp only [Option.bind_some] at hn
        rw [hn] at hg₀
        simp at hg₀
    · obtain ⟨owner', hown', hod'⟩ := part_owner hp ho' h'.tree hf' hm hs (by intro e d; simp)
      obtain rfl := Option.some.inj (hown'.symm.trans hown)
      rw [hod] at hod'
      obtain rfl : d' = d := by simpa [definitionOf] using hod'
      obtain rfl := Option.some.inj (hD.symm.trans hd)
      obtain rfl := Option.some.inj (hP.symm.trans hpx)
      exact ⟨h1, h2⟩

end

end Lemma.Proofs
