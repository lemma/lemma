import Proofs.StabilityCombinators

/-! Determinism of outcomes (`CORE.md` 12, theorem 3): every combinator gives the same outcome, and reads
the same, when what it reads is the same. -/

open Aeneas Aeneas.Std

namespace Lemma.Determinism

open evaluation.values evaluation.answer ir.program evaluation.request planning.operators planning planning.rejections planning.layout Specification Proofs Stability

variable {F F' : List Frame}

/-! ## The same outcomes -/

/-- The same places in two answers, in order. -/
def SameReads (F F' : List Frame) : List Place → List Place → Prop :=
  List.Forall₂ (SamePlace F F')

/-- The same outcome, and the same reads. -/
def SameRule (F F' : List Frame) (r r' : Out × List Place) : Prop :=
  SameOut F F' r.1 r'.1 ∧ SameReads F F' r.2 r'.2

theorem probe_agree {a a' : Out} (h : SameOut F F' a a') : SameOut F F' (probe a) (probe a') := by
  cases h with
  | value h => exact .value .boolean
  | veto => exact .value .boolean
  | waits h => exact .waits h

theorem check_agree {r r' : Out} {a a' : Out} (hr : SameOut F F' r r') (h : SameOut F F' a a') :
    SameOut F F' (Specification.check r a) (Specification.check r' a') := by
  unfold Specification.check
  by_cases hf : a = .value (.boolean false)
  · rw [ite_eq_left hf, ite_eq_left ((SameOut.boolean_iff h false).mp hf)]
    exact hr
  · rw [ite_eq_right hf, ite_eq_right fun c => hf ((SameOut.boolean_iff h false).mpr c)]
    exact h

theorem refusal_agree {place place' : Place} (hp : SamePlace F F' place place') (b : Bool)
    (m : Usize) : SameOut F F' (refusal place b m) (refusal place' b m) := by
  cases b
  · exact .veto
  · exact .waits (sameNeeds_singleton _ hp)

/-! ## Walks -/

theorem absorbs_agree {β : Bool} {a a' : Out} (h : SameOut F F' a a') :
    a.Absorbs β ↔ a'.Absorbs β := SameOut.boolean_iff h β

/-- What walks read, of items whose outcomes are the same where both read them. -/
theorem walk_items {ι ι' : Type} {R : ι → ι' → Prop} {op : ι → Out} {op' : ι' → Out}
    {stops : Out → Prop} {items : List ι} {items' : List ι'}
    (hstops : ∀ a a', SameOut F F' a a' → (stops a ↔ stops a'))
    (hR : List.Forall₂ R items items')
    (h : ∀ x x', R x x' → x ∈ readUntil (fun x => stops (op x)) items →
      x' ∈ readUntil (fun x => stops (op' x)) items' → SameOut F F' (op x) (op' x')) :
    List.Forall₂ (fun x x' => R x x' ∧ SameOut F F' (op x) (op' x'))
      (readUntil (fun x => stops (op x)) items) (readUntil (fun x => stops (op' x)) items') := by
  induction hR with
  | nil => exact .nil
  | @cons x x' l l' hx hl ih =>
    simp only [readUntil] at h ⊢
    have hs : SameOut F F' (op x) (op' x') :=
      h x x' hx (by split_ifs <;> simp) (by split_ifs <;> simp)
    have hi := hstops _ _ hs
    by_cases hst : stops (op x)
    · rw [ite_eq_left hst, ite_eq_left (hi.mp hst)]
      exact .cons ⟨hx, hs⟩ .nil
    · have hst' : ¬ stops (op' x') := fun c => hst (hi.mpr c)
      rw [ite_eq_right hst, ite_eq_right hst'] at h ⊢
      exact .cons ⟨hx, hs⟩ (ih fun y y' hy hm hm' =>
        h y y' hy (List.mem_cons_of_mem _ hm) (List.mem_cons_of_mem _ hm'))

/-- The first veto among the same outcomes. -/
theorem vetoes_same {os os' : List Out} (h : List.Forall₂ (SameOut F F') os os') :
    (os.filterMap Out.veto?).head? = (os'.filterMap Out.veto?).head? := by
  induction h with
  | nil => rfl
  | cons h _ ih => cases h with
    | value => exact ih
    | veto => rfl
    | waits => exact ih

theorem exists_same {P : Out → Prop} {os os' : List Out}
    (hP : ∀ a a', SameOut F F' a a' → (P a ↔ P a'))
    (h : List.Forall₂ (SameOut F F') os os') : (∃ o ∈ os, P o) ↔ ∃ o ∈ os', P o := by
  induction h with
  | nil => simp
  | cons h _ ih => simp only [List.mem_cons, exists_eq_or_imp, ih, hP _ _ h]

/-- A strict operator, of the outcomes that are read. -/
theorem strict_agree {ops ops' : List Out} {f f' : List Val → Out}
    (h : List.Forall₂ (SameOut F F') (readUntil Out.IsVeto ops) (readUntil Out.IsVeto ops'))
    (hf : ∀ vs vs', List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    SameOut F F' (strict ops f) (strict ops' f') := by
  rw [← strict_readUntil ops, ← strict_readUntil ops']
  unfold strict
  rw [← vetoes_same h]
  cases ((readUntil Out.IsVeto ops).filterMap Out.veto?).head? with
  | some m => exact .veto
  | none =>
    have hw := exists_same (P := Out.IsWaiting) (fun _ _ => SameOut.waiting_iff) h
    by_cases hx : ∃ o ∈ readUntil Out.IsVeto ops, o.IsWaiting
    · simp only [ite_eq_left hx, ite_eq_left (hw.mp hx)]
      exact .waits (sameNeeds_waited h)
    · simp only [ite_eq_right hx, ite_eq_right fun c => hx (hw.mpr c)]
      refine hf _ _ (filterMap_same h fun _ _ hs => ?_)
      cases hs with
      | value hv => exact .some hv
      | veto => exact .none
      | waits => exact .none

/-- A junction, of the outcomes that are read. -/
theorem junction_agree {β : Bool} {ops ops' : List Out}
    (h : List.Forall₂ (SameOut F F') (readUntil (Out.Absorbs β) ops)
      (readUntil (Out.Absorbs β) ops')) :
    SameOut F F' (junction β ops) (junction β ops') := by
  rw [← junction_readUntil β ops, ← junction_readUntil β ops']
  unfold junction
  rw [← vetoes_same h]
  have ha := exists_same (P := Out.Absorbs β) (fun _ _ => absorbs_agree) h
  have hw := exists_same (P := Out.IsWaiting) (fun _ _ => SameOut.waiting_iff) h
  by_cases hx : ∃ o ∈ readUntil (Out.Absorbs β) ops, o.Absorbs β
  · rw [ite_eq_left hx, ite_eq_left (ha.mp hx)]
    exact .value .boolean
  · rw [ite_eq_right hx, ite_eq_right fun c => hx (ha.mpr c)]
    by_cases hy : ∃ o ∈ readUntil (Out.Absorbs β) ops, o.IsWaiting
    · rw [ite_eq_left hy, ite_eq_left (hw.mp hy)]
      exact .waits (sameNeeds_waited h)
    · rw [ite_eq_right hy, ite_eq_right fun c => hy (hw.mpr c)]
      cases ((readUntil (Out.Absorbs β) ops).filterMap Out.veto?).head? with
      | some m => exact .veto
      | none => exact .value .boolean

/-! ## Places -/

/-- The places that both answers read have the same outcomes. -/
def Shared (F F' : List Frame) (α α' : Analyses) (reads reads' : List Place) : Prop :=
  ∀ x ∈ reads, ∀ x' ∈ reads', SamePlace F F' x x' → SameOut F F' (α x) (α' x')

variable {α α' : Analyses}

theorem Shared.mono {reads reads' more more' : List Place}
    (h : Shared F F' α α' more more') (h1 : reads ⊆ more) (h2 : reads' ⊆ more') :
    Shared F F' α α' reads reads' := fun x hx x' hx' => h x (h1 hx) x' (h2 hx')

theorem Shared.tail {x x' : Place} {reads reads' : List Place}
    (h : Shared F F' α α' (x :: reads) (x' :: reads')) : Shared F F' α α' reads reads' :=
  h.mono (List.subset_cons_self _ _) (List.subset_cons_self _ _)

theorem Shared.head {x x' : Place} {reads reads' : List Place}
    (h : Shared F F' α α' (x :: reads) (x' :: reads')) (hp : SamePlace F F' x x') :
    SameOut F F' (α x) (α' x') := h x (by simp) x' (by simp) hp

theorem walkReads_agree {stops : Out → Prop} {ps ps' : List Place}
    (hstops : ∀ a a', SameOut F F' a a' → (stops a ↔ stops a'))
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (walkReads α stops ps) (walkReads α' stops ps')) :
    List.Forall₂ (fun x x' => SamePlace F F' x x' ∧ SameOut F F' (α x) (α' x'))
      (walkReads α stops ps) (walkReads α' stops ps') :=
  walk_items hstops hs fun x x' hR hx hx' => h x hx x' hx' hR

theorem strict_places_agree {ps ps' : List Place} {f f' : List Val → Out}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (strictReads α ps) (strictReads α' ps'))
    (hf : ∀ vs vs', List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    SameRule F F' (strict (ps.map α) f, strictReads α ps)
      (strict (ps'.map α') f', strictReads α' ps') := by
  have hw := walkReads_agree (fun _ _ => SameOut.veto_iff) hs h
  refine ⟨strict_agree ?_ hf, hw.imp fun _ _ h => h.1⟩
  rw [readUntil_map, readUntil_map]
  exact forall₂_map hw fun _ _ h => h.2

theorem primitive_agree (op : Operator) {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (strictReads α ps) (strictReads α' ps')) :
    SameRule F F' (primitive α op ps, strictReads α ps)
      (primitive α' op ps', strictReads α' ps') :=
  strict_places_agree hs h fun _ _ => applyBases_same op

theorem junctionOf_agree (β : Bool) {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (junctionReads α β ps) (junctionReads α' β ps')) :
    SameRule F F' (junctionOf α β ps, junctionReads α β ps)
      (junctionOf α' β ps', junctionReads α' β ps') := by
  have hw := walkReads_agree (fun _ _ => absorbs_agree) hs h
  refine ⟨junction_agree ?_, hw.imp fun _ _ h => h.1⟩
  rw [readUntil_map, readUntil_map]
  exact forall₂_map hw fun _ _ h => h.2

theorem choose_agree {cs cs' : List (Place × Place)} {d d' : Option Place}
    (hs : List.Forall₂ (SameBranch F F') cs cs') (hd : Option.Rel (SamePlace F F') d d')
    (h : Shared F F' α α' (chooseReads α cs d) (chooseReads α' cs' d')) :
    SameRule F F' (choose α cs d, chooseReads α cs d) (choose α' cs' d', chooseReads α' cs' d') := by
  induction hs with
  | nil =>
    cases hd with
    | none => exact ⟨.veto, .nil⟩
    | some hd => exact ⟨h.head hd, .cons hd .nil⟩
  | @cons x x' cs cs' hx _ ih =>
    obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := x'
    obtain ⟨hc, hb⟩ := hx
    simp only [choose, chooseReads] at h ⊢
    have ho := h.head hc
    replace h := h.tail
    generalize α c = o at ho h ⊢
    generalize α' c' = o' at ho h ⊢
    cases ho with
    | @value v v' hv =>
      by_cases ht : v = .boolean true
      · obtain rfl := (SameVal.boolean_iff hv true).mp ht
        subst ht
        exact ⟨h.head hb, .cons hc (.cons hb .nil)⟩
      · have ht' : v' ≠ .boolean true := fun e => ht ((SameVal.boolean_iff hv true).mpr e)
        rw [branch_false ht, branch_false ht']
        simp only at h ⊢
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨h1, .cons hc h2⟩
    | veto => exact ⟨.veto, .cons hc .nil⟩
    | waits hn => exact ⟨.waits hn, .cons hc .nil⟩

/-! ## Heads -/

/-- A head, and what is read and computed with what `get` finds in it, when it finds something. -/
def HeadRule {H : Type} (get : Out → Option H) (α : Analyses) (head : Place)
    (D : H → Out × List Place → Prop) (a : Out) (reads : List Place) :
    Prop :=
  match get (α head) with
  | none => a = α head ∧ reads = [head]
  | some w => ∃ rest, D w rest ∧ a = rest.1 ∧ reads = head :: rest.2

theorem HeadRule.reads {H : Type} {get : Out → Option H} {head : Place}
    {D : H → Out × List Place → Prop} {a : Out} {reads : List Place}
    (h : HeadRule get α head D a reads) : head ∈ reads := by
  unfold HeadRule at h
  split at h
  · simp [h.2]
  · obtain ⟨_, -, -, rfl⟩ := h
    simp

theorem head_agree {H : Type} {I : H → H → Prop} {get : Out → Option H} {head head' : Place}
    {D D' : H → Out × List Place → Prop} {a a' : Out}
    {reads reads' : List Place} (hp : SamePlace F F' head head')
    (hget : ∀ {x x' : Out}, SameOut F F' x x' →
      Option.Rel I (get x) (get x'))
    (hr : HeadRule get α head D a reads) (hr' : HeadRule get α' head' D' a' reads')
    (h : Shared F F' α α' reads reads')
    (hrest : ∀ w w' rest rest', get (α head) = some w → I w w' → D w rest → D' w' rest' →
      Shared F F' α α' rest.2 rest'.2 → SameRule F F' rest rest') :
    SameRule F F' (a, reads) (a', reads') := by
  have ha : SameOut F F' (α head) (α' head') := h _ hr.reads _ hr'.reads hp
  have hrel := hget ha
  unfold HeadRule at hr hr'
  cases hg : get (α head) with
  | none =>
    cases hg' : get (α' head') with
    | none =>
      rw [hg] at hr
      rw [hg'] at hr'
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨rfl, rfl⟩ := hr'
      exact ⟨ha, .cons hp .nil⟩
    | some w' => rw [hg, hg'] at hrel; cases hrel
  | some w =>
    cases hg' : get (α' head') with
    | none => rw [hg, hg'] at hrel; cases hrel
    | some w' =>
      rw [hg] at hr
      rw [hg'] at hr'
      rw [hg, hg'] at hrel
      obtain ⟨rest, hD, rfl, rfl⟩ := hr
      obtain ⟨rest', hD', rfl, rfl⟩ := hr'
      cases hrel with
      | some hI =>
        obtain ⟨h1, h2⟩ := hrest w w' rest rest' hg hI hD hD' h.tail
        exact ⟨h1, .cons hp h2⟩

theorem force_agree {t t' : Thunk} (ht : SameThunk F F' t t')
    (h : Shared F F' α α' (force α t).2 (force α' t').2) :
    SameRule F F' (force α t) (force α' t') := by
  cases ht with
  | ready hv => exact ⟨.value hv, .nil⟩
  | @place pl pl' h1 h2 => exact ⟨h.head ⟨h1, h2⟩, .cons ⟨h1, h2⟩ .nil⟩

theorem follows_agree {pl pl' : Place} {a a' : Out} {reads reads' : List Place}
    (hp : SamePlace F F' pl pl') (hf : Follows α pl a reads) (hf' : Follows α' pl' a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hf'
  exact ⟨h.head hp, .cons hp .nil⟩

theorem scaled_agree {p : Program} {d family : Usize} {units : List Usize} {w w' : Usize}
    {f f' : (Usize → ℚ) → Out} (hw : Same F F' w.val w'.val)
    (h : Shared F F' α α' (scaled p α d family units w f).2 (scaled p α' d family units w' f').2)
    (hf : ∀ scale, SameOut F F' (f scale) (f' scale)) :
    SameRule F F' (scaled p α d family units w f) (scaled p α' d family units w' f') := by
  unfold scaled at h ⊢
  dsimp only at h ⊢
  refine strict_places_agree (scalePlaces_same p d family _ hw) h fun vs vs' hvs => ?_
  rw [scaleOf_same p family _ hvs]
  exact hf _

/-! ## Specification -/

theorem headRule_headed {H : Type} {get : Out → Option H} {head : Place}
    {D : H → Out × List Place → Prop} {a : Out} {reads : List Place}
    {w : H} {rest : Out × List Place} (hg : get (α head) = some w) (hD : D w rest)
    (h : (a, reads) = headed head rest) : HeadRule get α head D a reads := by
  obtain ⟨e1, e2⟩ := headed_fst h
  unfold HeadRule
  rw [hg]
  exact ⟨rest, hD, e1, e2⟩

theorem headRule_alone {H : Type} {get : Out → Option H} {head : Place}
    {D : H → Out × List Place → Prop} {a : Out} {reads : List Place}
    (hg : get (α head) = none) (h : a = α head ∧ reads = [head]) :
    HeadRule get α head D a reads := by
  unfold HeadRule
  rw [hg]
  exact h

theorem quantity_headRule {p : Program} {place : Place} {q : Quantity} {a : Out}
    {reads : List Place} {e : Usize} (ho : q.owner = some e)
    (hr : QuantityRule p F α place q a reads) :
    HeadRule instanceOf α ⟨place.frame, e⟩ (fun w rest => ∃ d, OwnedBy p F w d ∧
      rest = scaled p α d q.family [q.unit] w fun scale =>
        inUnit q.family (some w) (rational q.number) (scale q.unit)) a reads := by
  unfold QuantityRule at hr
  rw [ho] at hr
  simp only at hr
  split at hr
  · rename_i hi
    exact headRule_alone hi hr
  · rename_i w hi
    obtain ⟨d, hd, he⟩ := hr
    exact headRule_headed hi ⟨d, hd, rfl⟩ he

theorem quantity_agree {p : Program} {place place' : Place} {q : Quantity} {a a' : Out}
    {reads reads' : List Place} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : QuantityRule p F α place q a reads) (hr' : QuantityRule p F' α' place' q a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  cases ho : q.owner with
  | none =>
    unfold QuantityRule at hr hr'
    rw [ho] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨(inUnit_same _ _ _ .none), .nil⟩
  | some e =>
    refine head_agree (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
        ⟨rfl, hp⟩ instanceOf_same (quantity_headRule ho hr) (quantity_headRule ho hr') h ?_
    rintro w w' rest rest' - hw ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩ hk
    obtain rfl := ownedBy_same hw hd hd'
    exact scaled_agree hw hk fun _ => inUnit_same _ _ _ (.some hw)

theorem givenMeasure_headRule {p : Program} {place : Place} {offset : I64} {family e : Usize}
    {g : Given} {a : Out} {reads : List Place}
    (hr : GivenMeasure p F α place offset family (some e) g a reads) :
    HeadRule instanceOf α ⟨place.frame, e⟩ (fun w rest => ∃ d, OwnedBy p F w d ∧
      rest = scaled p α d family (givenUnits g) w fun scale =>
        givenOut ⟨family, some w, scale, offset⟩ g) a reads := by
  unfold GivenMeasure at hr
  simp only at hr
  split at hr
  · rename_i hi
    exact headRule_alone hi hr
  · rename_i w hi
    obtain ⟨d, hd, he⟩ := hr
    exact headRule_headed hi ⟨d, hd, rfl⟩ he

theorem givenMeasure_agree {p : Program} {place place' : Place} {offset : I64} {family : Usize}
    {owner : Option Usize} {g : Given} {a a' : Out} {reads reads' : List Place}
    (hp : Same F F' place.frame.val place'.frame.val)
    (hr : GivenMeasure p F α place offset family owner g a reads)
    (hr' : GivenMeasure p F' α' place' offset family owner g a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  cases owner with
  | none =>
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨(givenOut_same (reader_same .none) _), .nil⟩
  | some e =>
    refine head_agree (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
        ⟨rfl, hp⟩ instanceOf_same (givenMeasure_headRule hr) (givenMeasure_headRule hr') h ?_
    rintro w w' rest rest' - hw ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩ hk
    obtain rfl := ownedBy_same hw hd hd'
    exact scaled_agree hw hk fun _ => givenOut_same (reader_same (.some hw)) _

theorem sized_headRule {place : Place} {op : Operator} {es : List Usize} {family e : Usize}
    {a : Out} {reads : List Place}
    (hr : SizedRule α place op es (.Fresh family (some e)) a reads) :
    HeadRule instanceOf α ⟨place.frame, e⟩ (fun w rest =>
      rest = (strict ((es.map (⟨place.frame, ·⟩ : Usize → Place)).map α)
          (applySized op (.Fresh family (some e)) (some w)),
        strictReads α (es.map (⟨place.frame, ·⟩ : Usize → Place)))) a reads := by
  unfold SizedRule at hr
  simp only at hr
  split at hr
  · rename_i hi
    exact headRule_alone hi hr
  · rename_i w hi
    exact headRule_headed hi rfl hr

theorem sized_agree {place place' : Place} {op : Operator} {es : List Usize} {sizing : Sizing}
    {a a' : Out} {reads reads' : List Place}
    (hp : Same F F' place.frame.val place'.frame.val)
    (hr : SizedRule α place op es sizing a reads)
    (hr' : SizedRule α' place' op es sizing a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  have plain : (a, reads) = (strict ((es.map (⟨place.frame, ·⟩ : Usize → Place)).map α)
        (applySized op sizing none),
        strictReads α (es.map (⟨place.frame, ·⟩ : Usize → Place))) →
      (a', reads') = (strict ((es.map (⟨place'.frame, ·⟩ : Usize → Place)).map α')
        (applySized op sizing none),
        strictReads α' (es.map (⟨place'.frame, ·⟩ : Usize → Place))) →
      SameRule F F' (a, reads) (a', reads') := by
    intro e e'
    rw [e, e']
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact strict_places_agree (samePlaces hp es) h fun _ _ => applySized_same op sizing .none
  cases sizing with
  | Keep j => exact plain hr hr'
  | Fresh family o =>
    cases o with
    | none => exact plain hr hr'
    | some e =>
      refine head_agree (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
        ⟨rfl, hp⟩ instanceOf_same (sized_headRule hr) (sized_headRule hr') h ?_
      rintro w w' rest rest' - hw rfl rfl hk
      exact strict_places_agree (samePlaces hp es) hk fun _ _ => applySized_same op _ (.some hw)

theorem sum_headRule {frame family e : Usize} {ps : List Place} :
    HeadRule instanceOf α ⟨frame, e⟩ (fun w rest =>
      rest = (strict (ps.map α) (sumOut (.Owned family e) (some w)), strictReads α ps))
      (sumRule α frame (.Owned family e) ps).1 (sumRule α frame (.Owned family e) ps).2 := by
  simp only [sumRule, HeadRule]
  cases instanceOf (α ⟨frame, e⟩) with
  | none => exact ⟨rfl, rfl⟩
  | some w => exact ⟨_, rfl, rfl, rfl⟩

theorem sumRule_agree {frame frame' : Usize} {total : Total} {ps ps' : List Place}
    (hp : Same F F' frame.val frame'.val) (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Shared F F' α α' (sumRule α frame total ps).2 (sumRule α' frame' total ps').2) :
    SameRule F F' (sumRule α frame total ps) (sumRule α' frame' total ps') := by
  cases total with
  | Amount kind => exact strict_places_agree hs h fun _ _ => sumOut_same _ .none
  | Loose family => exact strict_places_agree hs h fun _ _ => sumOut_same _ .none
  | Owned family e =>
    refine head_agree (I := fun w w' : Usize => Same F F' w.val w'.val)
      (head := ⟨frame, e⟩) (head' := ⟨frame', e⟩) ⟨rfl, hp⟩ instanceOf_same
      sum_headRule sum_headRule h ?_
    rintro w w' rest rest' - hw rfl rfl hk
    exact strict_places_agree hs hk fun _ _ => sumOut_same _ (.some hw)

theorem eachOf_agree {frame frame' : Usize} {op : ListOperator} {es es' : List Thunk}
    {ks ks' : List Usize} {body : Usize} (hp : Same F F' frame.val frame'.val)
    (he : SameThunks F F' es es') (hk : SameFrames F F' ks ks')
    (h : Shared F F' α α' (eachOf α frame op es ks body).2 (eachOf α' frame' op es' ks' body).2) :
    SameRule F F' (eachOf α frame op es ks body) (eachOf α' frame' op es' ks' body) := by
  have hs : List.Forall₂ (SamePlace F F') (ks.map (⟨·, body⟩ : Usize → Place))
      (ks'.map (⟨·, body⟩ : Usize → Place)) := forall₂_map hk fun _ _ h => ⟨rfl, h⟩
  cases op with
  | Map => exact ⟨.value (.list (sameThunks_iff.mpr
      (forall₂_map hs fun _ _ h => .place h.1 h.2))), .nil⟩
  | Filter => exact strict_places_agree hs h fun _ _ h => .value (.list (keepElements_same he h))
  | «Sort» descending => exact strict_places_agree hs h fun _ _ h => sortOut_same descending he h
  | Find y => exact choose_agree (forall₂_map hk fun _ _ h => ⟨⟨rfl, h⟩, ⟨rfl, h⟩⟩) .none h
  | Junction β => exact junctionOf_agree β hs h
  | Sum total => exact sumRule_agree hp hs h
  | Product kind => exact strict_places_agree hs h fun _ _ => productOut_same kind
  | Unique => exact strict_places_agree hs h fun _ _ => uniqueOut_same
  | Index => exact strict_places_agree hs h fun _ _ => indexOut_same

theorem listOf_some {x : Out} {es : List Thunk} (hx : listOf x = some es) :
    x = .value (.list es) := by
  unfold listOf at hx
  split at hx
  · cases hx; rfl
  · cases hx

/-- A rule over the elements of a list is one with a head. -/
theorem list_headRule {head : Place} {a : Out} {reads : List Place}
    {D : List Thunk → Out × List Place → Prop}
    (hr : match α head with
      | .value (.list es) => ∃ r, D es r ∧ a = r.1 ∧
          reads = head :: r.2
      | _ => a = α head ∧ reads = [head]) : HeadRule listOf α head D a reads := by
  split at hr
  · rename_i es e
    unfold HeadRule
    rw [show listOf (α head) = some es by simp [listOf, e]]
    exact hr
  · rename_i hne
    refine headRule_alone ?_ hr
    unfold listOf
    split
    · rename_i es e
      exact absurd e (hne es)
    · rfl

theorem each_headRule {place : Place} {each : Each} {a : Out} {reads : List Place}
    (hr : EachRule F α place each a reads) :
    HeadRule listOf α ⟨place.frame, each.list⟩ (fun es r => ∃ ks,
      AreElements F ks place each.scope es ∧
      r = eachOf α place.frame each.operator es ks each.body) a reads := by
  refine list_headRule ?_
  unfold EachRule at hr
  simp only at hr
  split at hr
  · rename_i es e
    rw [e]
    obtain ⟨ks, h1, h2, h3⟩ := hr
    exact ⟨_, ⟨ks, h1, rfl⟩, h2, h3⟩
  · rename_i hne
    split
    · rename_i es e
      exact absurd e (hne es)
    · exact hr

/-- A list operator. The frames of the elements are the same when the lists are. -/
theorem each_agree {place place' : Place} {each : Each} {a a' : Out}
    {reads reads' : List Place} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : EachRule F α place each a reads) (hr' : EachRule F' α' place' each a' reads')
    (hk : ∀ es es' ks ks', α ⟨place.frame, each.list⟩ = .value (.list es) →
      SameThunks F F' es es' → AreElements F ks place each.scope es →
      AreElements F' ks' place' each.scope es' → SameFrames F F' ks ks')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  refine head_agree (head := ⟨place.frame, each.list⟩) (head' := ⟨place'.frame, each.list⟩)
        ⟨rfl, hp⟩ listOf_same (each_headRule hr) (each_headRule hr') h ?_
  rintro es es' r r' hlist hes ⟨ks, h1, rfl⟩ ⟨ks', h1', rfl⟩ hk'
  exact eachOf_agree hp hes (hk es es' ks ks' (listOf_some hlist) hes h1 h1') hk'

theorem end_headRule {list : Place} {last : Bool} {a : Out} {reads : List Place}
    (hr : EndRule α list last a reads) :
    HeadRule listOf α list (fun es r => r = endOf α last es) a reads := by
  refine list_headRule ?_
  unfold EndRule at hr
  split at hr
  · rename_i es e
    rw [e]
    exact ⟨_, rfl, hr⟩
  · rename_i hne
    split
    · rename_i es e
      exact absurd e (hne es)
    · exact hr

theorem end_agree {list list' : Place} {last : Bool} {a a' : Out}
    {reads reads' : List Place} (hp : SamePlace F F' list list')
    (hr : EndRule α list last a reads) (hr' : EndRule α' list' last a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  refine head_agree hp listOf_same (end_headRule hr) (end_headRule hr') h ?_
  rintro es es' r r' - hes rfl rfl hk
  have he := end_same last hes
  unfold endOf at hk ⊢
  generalize (if last then es.getLast? else es.head?) = x at he hk ⊢
  generalize (if last then es'.getLast? else es'.head?) = x' at he hk ⊢
  cases he with
  | none => exact ⟨.veto, .nil⟩
  | some he => exact force_agree he hk

theorem magnitude_headRule {p : Program} {place : Place} {m : Magnitude} {a : Out}
    {reads : List Place} (hr : MagnitudeRule p F α place m a reads) :
    HeadRule magnitudeOf α ⟨place.frame, m.measure⟩ (fun x rest => match x.2 with
      | some w => ∃ d, OwnedBy p F w d ∧ rest = scaled p α d m.family [m.unit] w fun scale =>
          magnitudeIn x.1 (scale m.unit)
      | none => rest = (magnitudeIn x.1 (scaleOf p m.family [] [] m.unit), []))
      a reads := by
  unfold MagnitudeRule at hr
  simp only at hr
  split at hr
  · rename_i q f w e
    obtain ⟨d, hd, he⟩ := hr
    exact headRule_headed (w := (q, some w)) (by simp [magnitudeOf, e]) ⟨d, hd, rfl⟩ he
  · rename_i q f e
    exact headRule_headed (w := (q, none)) (by simp [magnitudeOf, e]) rfl hr
  · rename_i h1 h2
    refine headRule_alone ?_ hr
    unfold magnitudeOf
    split
    · rename_i q f o e'
      cases o with
      | none => exact absurd e' (h2 q f)
      | some w => exact absurd e' (h1 q f w)
    · rfl

theorem magnitude_agree {p : Program} {place place' : Place} {m : Magnitude} {a a' : Out}
    {reads reads' : List Place} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : MagnitudeRule p F α place m a reads) (hr' : MagnitudeRule p F' α' place' m a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  refine head_agree (head := ⟨place.frame, m.measure⟩) (head' := ⟨place'.frame, m.measure⟩)
        ⟨rfl, hp⟩ magnitudeOf_same (magnitude_headRule hr) (magnitude_headRule hr') h ?_
  rintro ⟨q, o⟩ ⟨q', o'⟩ rest rest' - ⟨hq, ho⟩ hb hb' hk
  obtain rfl : q = q' := hq
  simp only at ho
  cases ho with
  | none =>
    obtain rfl := hb
    obtain rfl := hb'
    exact ⟨(magnitudeIn_same _ _), .nil⟩
  | some hw =>
    obtain ⟨d, hd, rfl⟩ := hb
    obtain ⟨d', hd', rfl⟩ := hb'
    obtain rfl := ownedBy_same hw hd hd'
    exact scaled_agree hw hk fun _ => magnitudeIn_same _ _

theorem project_headRule {p : Program} {operand : Place} {label : Usize} {a : Out}
    {reads : List Place} (hr : ProjectRule p F α operand label a reads) :
    HeadRule instanceOf α operand (fun w rest => ∃ definition f,
      definitionAt p F w = some definition ∧ fieldOf definition label = some f ∧
      rest = (α ⟨w, f.2.2⟩, [⟨w, f.2.2⟩])) a reads := by
  unfold ProjectRule at hr
  split at hr
  · rename_i hi
    exact headRule_alone hi hr
  · rename_i w hi
    obtain ⟨definition, f, h1, h2, rfl, rfl⟩ := hr
    exact headRule_headed hi ⟨definition, f, h1, h2, rfl⟩ rfl

theorem project_agree {p : Program} {operand operand' : Place} {label : Usize} {a a' : Out}
    {reads reads' : List Place} (hp : SamePlace F F' operand operand')
    (hr : ProjectRule p F α operand label a reads)
    (hr' : ProjectRule p F' α' operand' label a' reads')
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  refine head_agree (I := fun w w' : Usize => Same F F' w.val w'.val) hp instanceOf_same
    (project_headRule hr) (project_headRule hr') h ?_
  rintro w w' rest rest' - hw ⟨definition, f, h1, h2, rfl⟩ ⟨definition', f', h1', h2', rfl⟩ hk
  rw [← definitionAt_same hw, h1] at h1'
  cases h1'
  rw [h2] at h2'
  cases h2'
  exact ⟨hk.head ⟨rfl, hw⟩, .cons ⟨rfl, hw⟩ .nil⟩

/-- The refinement of a parameter. What a parameter is before its predicates is the same, and the frames
of its predicates are the same when its values are. -/
theorem refine_agree {place place' : Place} {parameter : Parameter} {r r' : Raw}
    {a a' : Out} {reads reads' : List Place} (hp : SamePlace F F' place place')
    (hprov : r.provided = r'.provided) (hr : Refines F α place parameter r a reads)
    (hr' : Refines F' α' place' parameter r' a' reads')
    (hraw : SameRule F F' (r.outcome, r.reads) (r'.outcome, r'.reads))
    (hk : ∀ k k' v v', SameVal F F' v v' → IsPredicate F k place parameter.scope v →
      IsPredicate F' k' place' parameter.scope v' → Same F F' k.val k'.val)
    (h : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  rcases hr with ⟨hn, rfl, rfl⟩ | ⟨v, k, hv, hne, hP, rfl, rfl⟩ <;>
    rcases hr' with ⟨hn', rfl, rfl⟩ | ⟨v', k', hv', hne', hP', rfl, rfl⟩
  · exact hraw
  · have hs : SameOut F F' r.outcome r'.outcome := hraw.1
    have hn := hn.resolve_right hne'
    rw [hv'] at hs
    generalize r.outcome = o at hs hn
    cases hs
    exact absurd rfl (hn _)
  · obtain ⟨w, hw, -⟩ := SameOut.hasValue hraw.1 hv
    exact absurd hw ((hn'.resolve_right hne) w)
  · obtain ⟨w, hw, hvw⟩ := SameOut.hasValue hraw.1 hv
    obtain rfl := Out.value.inj (hw.symm.trans hv')
    have hkk := hk k k' _ _ hvw hP hP'
    have hw := walk_items (R := Eq) (fun _ _ => SameOut.veto_iff)
      (forall₂_self (l := parameter.predicates.val) fun _ _ => rfl) (op := fun c =>
        Specification.check (refusal place r.provided c.message) (α ⟨k, c.condition⟩))
      (op' := fun c =>
        Specification.check (refusal place' r'.provided c.message) (α' ⟨k', c.condition⟩)) <| by
        rintro c _ rfl hc hc'
        rw [← hprov]
        exact check_agree (refusal_agree hp _ _) (h _
          (List.mem_append_right _ (List.mem_map_of_mem hc)) _
          (List.mem_append_right _ (List.mem_map_of_mem (hprov ▸ hc'))) ⟨rfl, hkk⟩)
    refine ⟨strict_agree ?_ fun _ _ _ => .value hvw, forall₂_append hraw.2
      (forall₂_map hw fun _ _ h => ⟨congrArg Predicate.condition h.1, hkk⟩)⟩
    rw [readUntil_map, readUntil_map]
    exact forall₂_map hw fun _ _ h => h.2

end Lemma.Determinism
