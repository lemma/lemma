import Proofs.StabilityValues

/-! Stability of outcomes (`CORE.md` 12, theorem 7): every combinator keeps it. -/

open Aeneas Aeneas.Std

namespace Lemma.Stability

open evaluation.values evaluation.answer ir.program evaluation.request planning.operators planning planning.rejections planning.layout Specification Proofs

variable {F F' : List Frame}

/-! ## Outcomes that stay -/

theorem SameOut.stays {o o' : Out} (h : SameOut F F' o o') : Stays F F' o o' :=
  ⟨fun _ _ => h, SameOut.vetoes h⟩

theorem value_stays {v v' : Val} (h : SameVal F F' v v') : Stays F F' (.value v) (.value v') :=
  SameOut.stays (.value h)

theorem veto_stays (m : Message) : Stays F F' (.veto m) (.veto m) := SameOut.stays .veto

/-- What waits may become anything. -/
theorem waits_stays (N : Needs) (o' : Out) : Stays F F' (.waits N) o' :=
  ⟨fun _ h => by simp at h, fun ⟨_, h⟩ => by simp at h⟩

theorem stays_value {o o' : Out} (h : Stays F F' o o') {v : Val} (hv : o = .value v) :
    ∃ v', o' = .value v' ∧ SameVal F F' v v' := SameOut.hasValue (h.1 v hv) hv

theorem probe_stays {a a' : Out} (h : Stays F F' a a') : Stays F F' (probe a) (probe a') := by
  cases a with
  | value v =>
    obtain ⟨v', rfl, -⟩ := stays_value h rfl
    exact value_stays .boolean
  | veto m =>
    obtain ⟨m', rfl⟩ := h.2 ⟨m, rfl⟩
    exact value_stays .boolean
  | waits N => exact waits_stays _ _

/-! ## Heads -/

/-- A head, and what is made of what `get` finds in it, when it finds something. -/
def Headed {H : Type} (get : Out → Option H) (D : H → Out → Prop) (a c : Out) : Prop :=
  match get a with
  | none => c = a
  | some w => D w c

theorem headed_stays {H : Type} {I : H → H → Prop} {get : Out → Option H}
    {D D' : H → Out → Prop} {a a' c c' : Out} (ha : Stays F F' a a')
    (hnone : ∀ x : Out, x.NoValue → get x = none)
    (hget : SameOut F F' a a' → Option.Rel I (get a) (get a'))
    (hc : Headed get D a c) (hc' : Headed get D' a' c')
    (hrest : ∀ w w' b b', get a = some w → get a' = some w' → I w w' →
      D w b → D' w' b' → Stays F F' b b') : Stays F F' c c' := by
  unfold Headed at hc hc'
  cases a with
  | value v =>
    have hg := hget (ha.1 v rfl)
    generalize e : get (.value v) = x at hc hg hrest
    generalize e' : get a' = x' at hc' hg hrest
    cases hg with
    | none =>
      simp only at hc hc'
      subst hc hc'
      exact ha
    | some hI => exact hrest _ _ _ _ rfl rfl hI hc hc'
  | veto m =>
    obtain ⟨m', rfl⟩ := ha.2 ⟨m, rfl⟩
    rw [hnone _ (fun _ h => by cases h)] at hc hc'
    simp only at hc hc'
    subst hc hc'
    exact ha
  | waits N =>
    rw [hnone _ (fun _ h => by cases h)] at hc
    simp only at hc
    subst hc
    exact waits_stays _ _

/-! ## Walks over operands -/

/-- Two lists of outcomes, the second with more data: those that both walks read stay. -/
def Walked (F F' : List Frame) (stops : Out → Prop) : List Out → List Out → Prop
  | [], [] => True
  | a :: ops, a' :: ops' => Stays F F' a a' ∧ (¬ stops a → ¬ stops a' → Walked F F' stops ops ops')
  | _, _ => False

theorem walked {stops : Out → Prop} {ops ops' : List Out}
    (hn : ops.length = ops'.length)
    (h : ∀ (i : Nat) a a', i < (readUntil stops ops).length → i < (readUntil stops ops').length →
      ops[i]? = some a → ops'[i]? = some a' → Stays F F' a a') : Walked F F' stops ops ops' := by
  induction ops generalizing ops' with
  | nil => cases ops' with
    | nil => trivial
    | cons => simp at hn
  | cons a ops ih => cases ops' with
    | nil => simp at hn
    | cons a' ops' =>
      have pos : ∀ (x : Out) (l : List Out), 0 < (readUntil stops (x :: l)).length := by
        intro x l
        unfold readUntil
        split <;> simp
      refine ⟨h 0 a a' (pos _ _) (pos _ _) rfl rfl, fun ha ha' => ih (by simpa using hn) ?_⟩
      intro i b b' hi hi' hb hb'
      refine h (i + 1) b b' ?_ ?_ (by simpa using hb) (by simpa using hb')
      · rw [readUntil, ite_eq_right ha]; simpa using hi
      · rw [readUntil, ite_eq_right ha']; simpa using hi'

theorem value_noVeto {v : Val} : ¬ (Out.value v).IsVeto := by
  rintro ⟨_, h⟩
  cases h

theorem Walked.hasVeto {ops ops' : List Out} (h : Walked F F' Out.IsVeto ops ops')
    (hm : ∃ o ∈ ops, o.IsVeto) : ∃ o ∈ ops', o.IsVeto := by
  induction ops generalizing ops' with
  | nil => simp at hm
  | cons a ops ih => cases ops' with
    | nil => exact h.elim
    | cons a' ops' =>
      obtain ⟨ha, hrest⟩ := h
      by_cases hv' : a'.IsVeto
      · exact ⟨a', List.mem_cons_self, hv'⟩
      · have hv : ¬ a.IsVeto := fun hv => hv' (ha.2 hv)
        obtain ⟨o, ho, hmo⟩ := hm
        rcases List.mem_cons.mp ho with rfl | ho
        · exact absurd hmo hv
        · obtain ⟨o', ho', hmo'⟩ := ih (hrest hv hv') ⟨o, ho, hmo⟩
          exact ⟨o', List.mem_cons_of_mem _ ho', hmo'⟩

/-- Where all outcomes are values that do not stop the walk, they are the same values. -/
theorem Walked.values {ops' : List Out} {vs : List Val}
    (h : Walked F F' Out.IsVeto (vs.map .value) ops') :
    ∃ vs', ops' = vs'.map .value ∧ List.Forall₂ (SameVal F F') vs vs' := by
  induction vs generalizing ops' with
  | nil => cases ops' with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons => exact h.elim
  | cons v vs ih => cases ops' with
    | nil => exact h.elim
    | cons a' ops' =>
      obtain ⟨ha, hrest⟩ := h
      obtain ⟨v', rfl, hv⟩ := stays_value ha rfl
      obtain ⟨vs', rfl, hvs⟩ := ih (hrest value_noVeto value_noVeto)
      exact ⟨v' :: vs', rfl, .cons hv hvs⟩

theorem strict_veto {ops : List Out} (f : List Val → Out) (h : ∃ o ∈ ops, o.IsVeto) :
    (strict ops f).IsVeto := by
  rcases strict_cases ops f with ⟨_, m, _, _, _, e⟩ | ⟨hv, _⟩ | ⟨vs, rfl, _⟩
  · exact ⟨m, e⟩
  · obtain ⟨o, ho, hm⟩ := h
    exact absurd hm (hv o ho)
  · obtain ⟨o, ho, hm⟩ := h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ho
    exact absurd hm value_noVeto

theorem strict_values (vs : List Val) (f : List Val → Out) : strict (vs.map .value) f = f vs := by
  have inj : ∀ {vs ws : List Val}, vs.map Out.value = ws.map Out.value → vs = ws := fun h =>
    (List.map_inj_right fun _ _ e => Out.value.inj e).mp h
  rcases strict_cases (vs.map .value) f with ⟨pre, m, post, e, _⟩ | ⟨_, ⟨o, ho, N, hN⟩, _⟩ |
    ⟨ws, e, h⟩
  · have hm : Out.veto m ∈ vs.map Out.value := by rw [e]; simp
    simp at hm
  · subst hN
    simp at ho
  · rw [h, inj e]

/-- A strict operator. Where an operand waits, it waits, or vetoes and stays a veto. -/
theorem strict_stays_walked {ops ops' : List Out} {f f' : List Val → Out}
    (h : Walked F F' Out.IsVeto ops ops')
    (hf : ∀ vs vs', ops = vs.map .value → ops' = vs'.map .value →
      List.Forall₂ (SameVal F F') vs vs' → Stays F F' (f vs) (f' vs')) :
    Stays F F' (strict ops f) (strict ops' f') := by
  rcases strict_cases ops f with ⟨pre, m, post, e, -, hs⟩ | ⟨-, -, hs⟩ | ⟨vs, rfl, -⟩
  · rw [hs]
    obtain ⟨m', hm'⟩ := strict_veto f' (h.hasVeto ⟨.veto m, by rw [e]; simp, m, rfl⟩)
    rw [hm']
    exact ⟨fun _ h => (by cases h), fun _ => ⟨m', rfl⟩⟩
  · rw [hs]
    exact waits_stays _ _
  · obtain ⟨vs', rfl, hvs⟩ := h.values
    rw [strict_values, strict_values]
    exact hf vs vs' rfl rfl hvs

theorem Walked.absorbs {β : Bool} {ops ops' : List Out}
    (h : Walked F F' (Out.Absorbs β) ops ops') (hm : ∃ o ∈ ops, o.Absorbs β) :
    ∃ o ∈ ops', o.Absorbs β := by
  induction ops generalizing ops' with
  | nil => simp at hm
  | cons a ops ih => cases ops' with
    | nil => exact h.elim
    | cons a' ops' =>
      obtain ⟨ha, hrest⟩ := h
      by_cases hv' : a'.Absorbs β
      · exact ⟨a', List.mem_cons_self, hv'⟩
      · have hv : ¬ a.Absorbs β := fun hv => hv' ((SameOut.boolean_iff (ha.1 _ hv) β).mp hv)
        obtain ⟨o, ho, hmo⟩ := hm
        rcases List.mem_cons.mp ho with rfl | ho
        · exact absurd hmo hv
        · obtain ⟨o', ho', hmo'⟩ := ih (hrest hv hv') ⟨o, ho, hmo⟩
          exact ⟨o', List.mem_cons_of_mem _ ho', hmo'⟩

/-- Where nothing absorbs or waits, nothing does with more data, and a veto stays one. -/
theorem Walked.determined {β : Bool} {ops ops' : List Out}
    (h : Walked F F' (Out.Absorbs β) ops ops') (hb : ∀ o ∈ ops, ¬ o.Absorbs β)
    (hw : ∀ o ∈ ops, ¬ o.IsWaiting) :
    (∀ o ∈ ops', ¬ o.Absorbs β) ∧ (∀ o ∈ ops', ¬ o.IsWaiting) ∧
      ((∃ o ∈ ops, o.IsVeto) → ∃ o ∈ ops', o.IsVeto) ∧
      ((∀ o ∈ ops, ¬ o.IsVeto) → ∀ o ∈ ops', ¬ o.IsVeto) := by
  induction ops generalizing ops' with
  | nil => cases ops' with
    | nil => simp
    | cons => exact h.elim
  | cons a ops ih => cases ops' with
    | nil => exact h.elim
    | cons a' ops' =>
      obtain ⟨ha, hrest⟩ := h
      have hab := hb a List.mem_cons_self
      have key : ¬ a'.Absorbs β ∧ ¬ a'.IsWaiting ∧ (a.IsVeto ↔ a'.IsVeto) := by
        cases a with
        | value v =>
          have hs := ha.1 v rfl
          exact ⟨fun h => hab ((SameOut.boolean_iff hs β).mpr h),
            fun h => hw _ List.mem_cons_self ((SameOut.waiting_iff hs).mpr h), SameOut.veto_iff hs⟩
        | veto m =>
          obtain ⟨m', rfl⟩ := ha.2 ⟨m, rfl⟩
          exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h),
            ⟨fun _ => ⟨m', rfl⟩, fun _ => ⟨m, rfl⟩⟩⟩
        | waits N => exact absurd ⟨N, rfl⟩ (hw _ List.mem_cons_self)
      obtain ⟨h1, h2, h3, h4⟩ := ih (hrest hab key.1) (fun o ho => hb o (List.mem_cons_of_mem _ ho))
        fun o ho => hw o (List.mem_cons_of_mem _ ho)
      refine ⟨List.forall_mem_cons.mpr ⟨key.1, h1⟩, List.forall_mem_cons.mpr ⟨key.2.1, h2⟩, ?_, ?_⟩
      · rintro ⟨o, ho, hm⟩
        rcases List.mem_cons.mp ho with rfl | ho
        · exact ⟨a', List.mem_cons_self, key.2.2.mp hm⟩
        · obtain ⟨o', ho', hm'⟩ := h3 ⟨o, ho, hm⟩
          exact ⟨o', List.mem_cons_of_mem _ ho', hm'⟩
      · intro hn
        exact List.forall_mem_cons.mpr ⟨fun h => hn a List.mem_cons_self (key.2.2.mpr h),
          h4 fun o ho => hn o (List.mem_cons_of_mem _ ho)⟩

theorem junction_stays_walked {β : Bool} {ops ops' : List Out}
    (h : Walked F F' (Out.Absorbs β) ops ops') :
    Stays F F' (junction β ops) (junction β ops') := by
  rcases junction_cases β ops with ⟨pre, post, e, -, hj⟩ | ⟨-, -, hj⟩ |
    ⟨hb, hw, pre, m, post, e, -, hj⟩ | ⟨hb, ⟨vs, e⟩, hj⟩
  · have ha := h.absorbs ⟨.value (.boolean β), by rw [e]; simp, rfl⟩
    have hj' : junction β ops' = .value (.boolean β) := by
      unfold junction
      exact ite_eq_left ha
    rw [hj, hj']
    exact value_stays .boolean
  · rw [hj]
    exact waits_stays _ _
  · obtain ⟨h1, h2, h3, -⟩ := h.determined hb hw
    obtain ⟨o, ho, hm⟩ := h3 ⟨.veto m, by rw [e]; simp, m, rfl⟩
    rw [hj]
    refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
    rcases junction_cases β ops' with ⟨pre', post', e', -⟩ | ⟨-, ⟨x, hx, hxw⟩, -⟩ |
      ⟨-, -, _, m', _, -, -, hj'⟩ | ⟨-, ⟨vs, e'⟩, -⟩
    · exact absurd rfl (h1 (.value (.boolean β)) (by rw [e']; simp))
    · exact absurd hxw (h2 x hx)
    · exact ⟨m', hj'⟩
    · rw [e'] at ho
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ho
      exact absurd hm value_noVeto
  · have hv : ∀ o ∈ ops, ¬ o.IsVeto ∧ ¬ o.IsWaiting := by
      intro o ho
      rw [e] at ho
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ho
      exact ⟨value_noVeto, fun ⟨_, h⟩ => by cases h⟩
    obtain ⟨h1, h2, -, h4⟩ := h.determined hb fun o ho => (hv o ho).2
    have hn := h4 fun o ho => (hv o ho).1
    rcases junction_cases β ops' with ⟨pre', post', e', -⟩ | ⟨-, ⟨x, hx, hxw⟩, -⟩ |
      ⟨-, -, _, m', _, e', -, -⟩ | ⟨-, -, hj'⟩
    · exact absurd rfl (h1 (.value (.boolean β)) (by rw [e']; simp))
    · exact absurd hxw (h2 x hx)
    · exact absurd ⟨m', rfl⟩ (hn (.veto m') (by rw [e']; simp))
    · rw [hj, hj']
      exact value_stays .boolean

theorem branch_stays {c c' b b' d d' : Out} (hc : Stays F F' c c')
    (hb : c = .value (.boolean true) → c' = .value (.boolean true) → Stays F F' b b')
    (hd : ∀ v v', c = .value v → c' = .value v' → v ≠ .boolean true → v' ≠ .boolean true →
      Stays F F' d d') :
    Stays F F' (branch c b d) (branch c' b' d') := by
  cases c with
  | value v =>
    obtain ⟨v', rfl, hv⟩ := stays_value hc rfl
    by_cases ht : v = .boolean true
    · have ht' := (SameVal.boolean_iff hv true).mp ht
      subst ht ht'
      exact hb rfl rfl
    · have ht' : v' ≠ .boolean true := fun h => ht ((SameVal.boolean_iff hv true).mpr h)
      rw [branch_false ht, branch_false ht']
      exact hd v v' rfl rfl ht ht'
  | veto m =>
    obtain ⟨m', rfl⟩ := hc.2 ⟨m, rfl⟩
    exact hc
  | waits N => exact waits_stays _ _

/-- The check of a predicate. A refusal that is no veto may become anything, and one that is a veto is
one in both. -/
theorem check_stays {r r' a a' : Out} (hr : Stays F F' r r') (h : Stays F F' a a') :
    Stays F F' (Specification.check r a) (Specification.check r' a') := by
  unfold Specification.check
  cases a with
  | value v =>
    have hb := SameOut.boolean_iff (h.1 v rfl) false
    by_cases hf : Out.value v = .value (.boolean false)
    · rw [ite_eq_left hf, ite_eq_left (hb.mp hf)]
      exact hr
    · rw [ite_eq_right hf, ite_eq_right fun h => hf (hb.mpr h)]
      exact h
  | veto m =>
    obtain ⟨m', rfl⟩ := h.2 ⟨m, rfl⟩
    rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    exact h
  | waits N =>
    rw [ite_eq_right (by simp)]
    exact waits_stays _ _

theorem refusal_stays (place place' : Place) (provided : Bool) (m : Usize) :
    Stays F F' (refusal place provided m) (refusal place' provided m) := by
  cases provided
  · exact veto_stays _
  · exact waits_stays _ _

/-! ## Places

`Known` says of two lists of reads that the places that are in both stay. -/

/-- The places that both answers read stay. -/
def Known (F F' : List Frame) (α α' : Analyses) (reads reads' : List Place) : Prop :=
  ∀ x ∈ reads, ∀ x' ∈ reads', SamePlace F F' x x' → Stays F F' (α x) (α' x')

variable {α α' : Analyses}

theorem Known.mono {reads reads' more more' : List Place}
    (h : Known F F' α α' more more') (h1 : reads ⊆ more) (h2 : reads' ⊆ more') :
    Known F F' α α' reads reads' := fun x hx x' hx' => h x (h1 hx) x' (h2 hx')

theorem Known.tail {x x' : Place} {reads reads' : List Place}
    (h : Known F F' α α' (x :: reads) (x' :: reads')) : Known F F' α α' reads reads' :=
  h.mono (List.subset_cons_self _ _) (List.subset_cons_self _ _)

theorem Known.head {x x' : Place} {reads reads' : List Place}
    (h : Known F F' α α' (x :: reads) (x' :: reads')) (hp : SamePlace F F' x x') :
    Stays F F' (α x) (α' x') := h x (by simp) x' (by simp) hp

/-- An item before the end of a walk is read. -/
theorem readUntil_get {A : Type} {P : A → Prop} {l : List A} {i : Nat} {x : A}
    (hi : i < (readUntil P l).length) (hx : l[i]? = some x) : x ∈ readUntil P l := by
  induction l generalizing i with
  | nil => simp at hx
  | cons b l ih =>
    by_cases hb : P b
    · rw [readUntil, ite_eq_left hb] at hi ⊢
      cases i with
      | zero => simpa using hx.symm
      | succ i => simp at hi
    · rw [readUntil, ite_eq_right hb] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        simp [hx]
      | succ i => exact List.mem_cons_of_mem _ (ih (by simpa using hi) (by simpa using hx))

/-- A walk of which the operands that are read in both answers stay. -/
theorem walked_items {ι ι' : Type} {R : ι → ι' → Prop} {op : ι → Out} {op' : ι' → Out}
    {stops : Out → Prop} {items : List ι} {items' : List ι'} (hR : List.Forall₂ R items items')
    (h : ∀ x x', R x x' → x ∈ readUntil (fun x => stops (op x)) items →
      x' ∈ readUntil (fun x => stops (op' x)) items' → Stays F F' (op x) (op' x')) :
    Walked F F' stops (items.map op) (items'.map op') := by
  refine walked (by simpa using hR.length_eq) fun i a a' hi hi' ha ha' => ?_
  rw [List.getElem?_map, Option.map_eq_some_iff] at ha ha'
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨x', hx', rfl⟩ := ha'
  have hr := forall₂_getElem? hR i
  rw [hx, hx'] at hr
  rw [readUntil_map, List.length_map] at hi hi'
  cases hr with
  | some hr => exact h x x' hr (readUntil_get hi hx) (readUntil_get hi' hx')

theorem walked_places {stops : Out → Prop} {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (walkReads α stops ps) (walkReads α' stops ps')) :
    Walked F F' stops (ps.map α) (ps'.map α') :=
  walked_items hs fun x x' hR hx hx' => h x hx x' hx' hR

/-- Places of terms in two frames that are the same. -/
theorem samePlaces {φ φ' : Usize} (h : Same F F' φ.val φ'.val) (es : List Usize) :
    List.Forall₂ (SamePlace F F') (es.map (⟨φ, ·⟩ : Usize → Place))
      (es.map (⟨φ', ·⟩ : Usize → Place)) :=
  forall₂_map (R := Eq) (forall₂_self fun _ _ => rfl) fun _ _ e => ⟨e, h⟩

theorem strict_places {ps ps' : List Place} {f f' : List Val → Out}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (strictReads α ps) (strictReads α' ps'))
    (hf : ∀ vs vs', List.Forall₂ (SameVal F F') vs vs' → SameOut F F' (f vs) (f' vs')) :
    Stays F F' (strict (ps.map α) f) (strict (ps'.map α') f') :=
  strict_stays_walked (walked_places hs h) fun _ _ _ _ hvs => SameOut.stays (hf _ _ hvs)

theorem primitive_stays (op : Operator) {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (strictReads α ps) (strictReads α' ps')) :
    Stays F F' (primitive α op ps) (primitive α' op ps') :=
  strict_places hs h fun _ _ => applyBases_same op

theorem junctionOf_stays (β : Bool) {ps ps' : List Place}
    (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (junctionReads α β ps) (junctionReads α' β ps')) :
    Stays F F' (junctionOf α β ps) (junctionOf α' β ps') :=
  junction_stays_walked (walked_places hs h)

/-- The same branch in two answers. -/
def SameBranch (F F' : List Frame) (x x' : Place × Place) : Prop :=
  SamePlace F F' x.1 x'.1 ∧ SamePlace F F' x.2 x'.2

theorem choose_stays {cs cs' : List (Place × Place)} {d d' : Option Place}
    (hs : List.Forall₂ (SameBranch F F') cs cs') (hd : Option.Rel (SamePlace F F') d d')
    (h : Known F F' α α' (chooseReads α cs d) (chooseReads α' cs' d')) :
    Stays F F' (choose α cs d) (choose α' cs' d') := by
  induction hs with
  | nil =>
    cases hd with
    | none => exact veto_stays _
    | some hd => exact Known.head (reads := []) (reads' := []) h hd
  | @cons x x' cs cs' hx hcs ih =>
    obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := x'
    rw [choose, choose]
    have hc : Stays F F' (α c) (α' c') := by
      rw [chooseReads, chooseReads] at h
      exact h.head hx.1
    refine branch_stays hc (fun e e' => ?_) fun v v' e e' hv hv' => ?_
    · rw [chooseReads, chooseReads, e, e'] at h
      exact h.tail.head hx.2
    · have hsel : ∀ {α : Analyses} {c b : Place} {cs : List (Place × Place)} {d : Option Place}
          {v : Val}, α c = .value v → v ≠ .boolean true →
          chooseReads α ((c, b) :: cs) d = c :: chooseReads α cs d := by
        intro α c b cs d v e hv
        rw [chooseReads, e]
        congr 1
        split
        · rename_i h
          exact absurd (Out.value.inj h) hv
        · rfl
        · rename_i h
          exact absurd rfl (h v)
      rw [hsel e hv, hsel e' hv'] at h
      exact ih h.tail

/-! ### Heads -/

theorem Known.headed {H : Type} {I : H → H → Prop} {get : Out → Option H}
    {D D' : H → Out → Prop} {head head' : Place} {c c' : Out}
    {reads reads' : List Place} (h : Known F F' α α' reads reads')
    (hp : SamePlace F F' head head') (hr : head ∈ reads) (hr' : head' ∈ reads')
    (hnone : ∀ x : Out, x.NoValue → get x = none)
    (hget : SameOut F F' (α head) (α' head') →
      Option.Rel I (get (α head)) (get (α' head')))
    (hc : Headed get D (α head) c) (hc' : Headed get D' (α' head') c')
    (hrest : ∀ w w' b b', get (α head) = some w →
      get (α' head') = some w' → I w w' → D w b → D' w' b' → Stays F F' b b') :
    Stays F F' c c' :=
  headed_stays (h _ hr _ hr' hp) hnone hget hc hc' hrest

theorem force_stays {t t' : Thunk} (ht : SameThunk F F' t t')
    (h : Known F F' α α' (force α t).2 (force α' t').2) :
    Stays F F' (force α t).1 (force α' t').1 := by
  cases ht with
  | ready hv => exact value_stays hv
  | @place pl pl' h1 h2 =>
    exact h pl (by simp [force]) pl' (by simp [force]) ⟨h1, h2⟩

theorem follows_stays {pl pl' : Place} {a a' : Out} {reads reads' : List Place}
    (hp : SamePlace F F' pl pl') (hf : Follows α pl a reads) (hf' : Follows α' pl' a' reads')
    (h : Known F F' α α' reads reads') : Stays F F' a a' := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hf'
  exact h.head hp

/-! ### Scales -/

theorem Same.scope {i i' : Nat} (h : Same F F' i i') : ∃ f f' : Frame, F[i]? = some f ∧
    F'[i']? = some f' ∧ f.scope = f'.scope := by
  cases h with
  | mk h1 h2 h3 => exact ⟨_, _, h1, h2, h3⟩

theorem ownedBy_same {p : Program} {w w' d d' : Usize} (h : Same F F' w.val w'.val)
    (hd : OwnedBy p F w d) (hd' : OwnedBy p F' w' d') : d = d' := by
  obtain ⟨f, f', h1, h2, h3⟩ := Same.scope h
  obtain ⟨g, s, e1, e2, e3⟩ := hd
  obtain ⟨g', s', e1', e2', e3'⟩ := hd'
  rw [h1] at e1
  rw [h2] at e1'
  cases e1
  cases e1'
  rw [h3, e2'] at e2
  cases e2
  rw [e3] at e3'
  exact Option.some.inj e3'

theorem definitionAt_same {p : Program} {i i' : Usize} (h : Same F F' i.val i'.val) :
    definitionAt p F i = definitionAt p F' i' := by
  obtain ⟨f, f', h1, h2, h3⟩ := Same.scope h
  simp [definitionAt, h1, h2, h3]

theorem scalePlaces_same (p : Program) (d family : Usize) (units : List Usize) {w w' : Usize}
    (h : Same F F' w.val w'.val) : List.Forall₂ (SamePlace F F') (scalePlaces p d family units w)
      (scalePlaces p d family units w') := by
  have e : ∀ w : Usize, scalePlaces p d family units w =
      (units.filterMap fun u => do
        let unit ← unitOf p family u
        match unit.scale with
        | Scale.Dynamic declarers => declarerOf declarers.val d
        | Scale.Literal _ => none).map (⟨w, ·⟩ : Usize → Place) := by
    intro w
    unfold scalePlaces
    rw [List.map_filterMap]
    congr 1
    funext u
    cases unitOf p family u with
    | none => rfl
    | some unit =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases unit.scale <;> rfl
  rw [e w, e w']
  exact samePlaces h _

theorem scaled_stays {p : Program} {d family : Usize} {units : List Usize} {w w' : Usize}
    {f f' : (Usize → ℚ) → Out} (hw : Same F F' w.val w'.val)
    (h : Known F F' α α' (scaled p α d family units w f).2 (scaled p α' d family units w' f').2)
    (hf : ∀ scale, SameOut F F' (f scale) (f' scale)) :
    Stays F F' (scaled p α d family units w f).1 (scaled p α' d family units w' f').1 := by
  unfold scaled at h ⊢
  dsimp only at h ⊢
  refine strict_places (scalePlaces_same p d family _ hw) h fun vs vs' hvs => ?_
  rw [scaleOf_same p family _ hvs]
  exact hf _

/-! ## Specification -/

theorem headed_fst {a : Out} {reads : List Place} {head : Place}
    {rest : Out × List Place} (h : (a, reads) = headed head rest) :
    a = rest.1 ∧ reads = head :: rest.2 := by
  unfold headed at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- A rule with an owner path: a head that is an instance, and what is computed with it. -/
theorem owner_stays {head head' : Place} {a a' : Out} {reads reads' : List Place}
    {D D' : Usize → Out × List Place → Prop} (hp : SamePlace F F' head head')
    (hr : match instanceOf (α head) with
      | none => a = α head ∧ reads = [head]
      | some w => ∃ rest, D w rest ∧ (a, reads) = headed head rest)
    (hr' : match instanceOf (α' head') with
      | none => a' = α' head' ∧ reads' = [head']
      | some w => ∃ rest, D' w rest ∧ (a', reads') = headed head' rest)
    (h : Known F F' α α' reads reads')
    (hrest : ∀ w w' rest rest', Same F F' w.val w'.val → D w rest → D' w' rest' →
      Known F F' α α' rest.2 rest'.2 → Stays F F' rest.1 rest'.1) : Stays F F' a a' := by
  have hc : Headed instanceOf (fun w b => ∃ rest, D w rest ∧ b = rest.1 ∧
      reads = head :: rest.2) (α head) a ∧ head ∈ reads := by
    unfold Headed
    cases hi : instanceOf (α head) with
    | none => rw [hi] at hr; exact ⟨hr.1, by simp [hr.2]⟩
    | some w =>
      rw [hi] at hr
      obtain ⟨rest, hD, he⟩ := hr
      obtain ⟨e1, e2⟩ := headed_fst he
      exact ⟨⟨rest, hD, e1, e2⟩, by simp [e2]⟩
  have hc' : Headed instanceOf (fun w b => ∃ rest, D' w rest ∧ b = rest.1 ∧
      reads' = head' :: rest.2) (α' head') a' ∧ head' ∈ reads' := by
    unfold Headed
    cases hi : instanceOf (α' head') with
    | none => rw [hi] at hr'; exact ⟨hr'.1, by simp [hr'.2]⟩
    | some w =>
      rw [hi] at hr'
      obtain ⟨rest, hD, he⟩ := hr'
      obtain ⟨e1, e2⟩ := headed_fst he
      exact ⟨⟨rest, hD, e1, e2⟩, by simp [e2]⟩
  refine h.headed hp hc.2 hc'.2 instanceOf_none instanceOf_same hc.1 hc'.1 ?_
  rintro w w' b b' - - hw ⟨rest, hD, rfl, e⟩ ⟨rest', hD', rfl, e'⟩
  subst e e'
  exact hrest w w' rest rest' hw hD hD' h.tail

theorem quantity_stays {p : Program} {place place' : Place} {q : Quantity} {a a' : Out}
    {reads reads' : List Place} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : QuantityRule p F α place q a reads) (hr' : QuantityRule p F' α' place' q a' reads')
    (h : Known F F' α α' reads reads') : Stays F F' a a' := by
  unfold QuantityRule at hr hr'
  cases ho : q.owner with
  | none =>
    rw [ho] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact SameOut.stays (inUnit_same _ _ _ .none)
  | some e =>
    rw [ho] at hr hr'
    refine owner_stays (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
      (D := fun w rest => ∃ d, OwnedBy p F w d ∧ rest = scaled p α d q.family [q.unit] w
        fun scale => inUnit q.family (some w) (rational q.number) (scale q.unit))
      (D' := fun w rest => ∃ d, OwnedBy p F' w d ∧ rest = scaled p α' d q.family [q.unit] w
        fun scale => inUnit q.family (some w) (rational q.number) (scale q.unit))
      ⟨rfl, hp⟩ ?_ ?_ h ?_
    · simp only at hr
      split at hr
      · rename_i e
        rw [e]
        exact hr
      · rename_i e
        rw [e]
        obtain ⟨d, hd, he⟩ := hr
        exact ⟨_, ⟨d, hd, rfl⟩, he⟩
    · simp only at hr'
      split at hr'
      · rename_i e
        rw [e]
        exact hr'
      · rename_i e
        rw [e]
        obtain ⟨d, hd, he⟩ := hr'
        exact ⟨_, ⟨d, hd, rfl⟩, he⟩
    · rintro w w' rest rest' hw ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩ hk
      obtain rfl := ownedBy_same hw hd hd'
      exact scaled_stays hw hk fun _ => inUnit_same _ _ _ (.some hw)

theorem givenMeasure_stays {p : Program} {place place' : Place} {offset : I64} {family : Usize}
    {owner : Option Usize} {g : Given} {a a' : Out} {reads reads' : List Place}
    (hp : Same F F' place.frame.val place'.frame.val)
    (hr : GivenMeasure p F α place offset family owner g a reads)
    (hr' : GivenMeasure p F' α' place' offset family owner g a' reads')
    (h : Known F F' α α' reads reads') : Stays F F' a a' := by
  unfold GivenMeasure at hr hr'
  cases owner with
  | none =>
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact SameOut.stays (givenOut_same (reader_same .none) _)
  | some e =>
    refine owner_stays (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
      (D := fun w rest => ∃ d, OwnedBy p F w d ∧ rest = scaled p α d family (givenUnits g) w
        fun scale => givenOut ⟨family, some w, scale, offset⟩ g)
      (D' := fun w rest => ∃ d, OwnedBy p F' w d ∧ rest = scaled p α' d family (givenUnits g) w
        fun scale => givenOut ⟨family, some w, scale, offset⟩ g)
      ⟨rfl, hp⟩ ?_ ?_ h ?_
    · simp only at hr
      split at hr
      · rename_i e
        rw [e]
        exact hr
      · rename_i e
        rw [e]
        obtain ⟨d, hd, he⟩ := hr
        exact ⟨_, ⟨d, hd, rfl⟩, he⟩
    · simp only at hr'
      split at hr'
      · rename_i e
        rw [e]
        exact hr'
      · rename_i e
        rw [e]
        obtain ⟨d, hd, he⟩ := hr'
        exact ⟨_, ⟨d, hd, rfl⟩, he⟩
    · rintro w w' rest rest' hw ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩ hk
      obtain rfl := ownedBy_same hw hd hd'
      exact scaled_stays hw hk fun _ => givenOut_same (reader_same (.some hw)) _

theorem sized_stays {place place' : Place} {op : Operator} {es : List Usize} {sizing : Sizing}
    {a a' : Out} {reads reads' : List Place}
    (hp : Same F F' place.frame.val place'.frame.val)
    (hr : SizedRule α place op es sizing a reads)
    (hr' : SizedRule α' place' op es sizing a' reads')
    (h : Known F F' α α' reads reads') : Stays F F' a a' := by
  have hrest : ∀ (owner owner' : Option Usize), SameOwner F F' owner owner' →
      Known F F' α α' (strictReads α (es.map (⟨place.frame, ·⟩ : Usize → Place)))
        (strictReads α' (es.map (⟨place'.frame, ·⟩ : Usize → Place))) →
      Stays F F' (strict ((es.map (⟨place.frame, ·⟩ : Usize → Place)).map α)
        (applySized op sizing owner)) (strict ((es.map (⟨place'.frame, ·⟩ : Usize → Place)).map α')
        (applySized op sizing owner')) := fun owner owner' ho hk =>
    strict_places (samePlaces hp es) hk fun _ _ => applySized_same op sizing ho
  unfold SizedRule at hr hr'
  simp only at hr hr'
  cases sizing with
  | Keep j =>
    simp only [Prod.mk.injEq] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact hrest _ _ .none h
  | Fresh family o =>
    cases o with
    | none =>
      simp only [Prod.mk.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨rfl, rfl⟩ := hr'
      exact hrest _ _ .none h
    | some e =>
      simp only at hr hr'
      refine owner_stays (head := ⟨place.frame, e⟩) (head' := ⟨place'.frame, e⟩)
        (D := fun w rest => rest = (strict ((es.map (⟨place.frame, ·⟩ : Usize → Place)).map α)
          (applySized op (.Fresh family (some e)) (some w)),
          strictReads α (es.map (⟨place.frame, ·⟩ : Usize → Place))))
        (D' := fun w rest => rest = (strict ((es.map (⟨place'.frame, ·⟩ : Usize → Place)).map α')
          (applySized op (.Fresh family (some e)) (some w)),
          strictReads α' (es.map (⟨place'.frame, ·⟩ : Usize → Place))))
        ⟨rfl, hp⟩ ?_ ?_ h ?_
      · split at hr
        · rename_i e
          rw [e]
          exact hr
        · rename_i e
          rw [e]
          exact ⟨_, rfl, hr⟩
      · split at hr'
        · rename_i e
          rw [e]
          exact hr'
        · rename_i e
          rw [e]
          exact ⟨_, rfl, hr'⟩
      · rintro w w' rest rest' hw rfl rfl hk
        exact hrest _ _ (.some hw) hk

theorem sumRule_stays {frame frame' : Usize} {total : Total} {ps ps' : List Place}
    (hp : Same F F' frame.val frame'.val) (hs : List.Forall₂ (SamePlace F F') ps ps')
    (h : Known F F' α α' (sumRule α frame total ps).2 (sumRule α' frame' total ps').2) :
    Stays F F' (sumRule α frame total ps).1 (sumRule α' frame' total ps').1 := by
  have hrest : ∀ (owner owner' : Option Usize), SameOwner F F' owner owner' →
      Known F F' α α' (strictReads α ps) (strictReads α' ps') →
      Stays F F' (strict (ps.map α) (sumOut total owner))
        (strict (ps'.map α') (sumOut total owner')) := fun owner owner' ho hk =>
    strict_places hs hk fun _ _ => sumOut_same total ho
  cases total with
  | Amount kind => exact hrest _ _ .none h
  | Loose family => exact hrest _ _ .none h
  | Owned family e =>
    refine owner_stays (head := ⟨frame, e⟩) (head' := ⟨frame', e⟩)
      (D := fun w rest => rest = (strict (ps.map α) (sumOut (.Owned family e) (some w)),
        strictReads α ps))
      (D' := fun w rest => rest = (strict (ps'.map α') (sumOut (.Owned family e) (some w)),
        strictReads α' ps')) ⟨rfl, hp⟩ ?_ ?_ h ?_
    · simp only [sumRule]
      cases instanceOf (α ⟨frame, e⟩) with
      | none => exact ⟨rfl, rfl⟩
      | some w => exact ⟨_, rfl, rfl⟩
    · simp only [sumRule]
      cases instanceOf (α' ⟨frame', e⟩) with
      | none => exact ⟨rfl, rfl⟩
      | some w => exact ⟨_, rfl, rfl⟩
    · rintro w w' rest rest' hw rfl rfl hk
      exact hrest _ _ (.some hw) hk

/-- The same frames in two answers. -/
def SameFrames (F F' : List Frame) : List Usize → List Usize → Prop :=
  List.Forall₂ fun k k' => Same F F' k.val k'.val

theorem eachOf_stays {frame frame' : Usize} {op : ListOperator} {es es' : List Thunk}
    {ks ks' : List Usize} {body : Usize} (hp : Same F F' frame.val frame'.val)
    (he : SameThunks F F' es es') (hk : SameFrames F F' ks ks')
    (h : Known F F' α α' (eachOf α frame op es ks body).2 (eachOf α' frame' op es' ks' body).2) :
    Stays F F' (eachOf α frame op es ks body).1 (eachOf α' frame' op es' ks' body).1 := by
  have hs : List.Forall₂ (SamePlace F F') (ks.map (⟨·, body⟩ : Usize → Place))
      (ks'.map (⟨·, body⟩ : Usize → Place)) := forall₂_map hk fun _ _ h => ⟨rfl, h⟩
  cases op with
  | Map => exact value_stays (.list (sameThunks_iff.mpr
      (forall₂_map hs fun _ _ h => .place h.1 h.2)))
  | Filter => exact strict_places hs h fun _ _ hvs => .value (.list (keepElements_same he hvs))
  | «Sort» descending => exact strict_places hs h fun _ _ hvs => sortOut_same descending he hvs
  | Find y => exact choose_stays (forall₂_map hk fun _ _ h => ⟨⟨rfl, h⟩, ⟨rfl, h⟩⟩) .none h
  | Junction β => exact junctionOf_stays β hs h
  | Sum total => exact sumRule_stays hp hs h
  | Product kind => exact strict_places hs h fun _ _ => productOut_same kind
  | Unique => exact strict_places hs h fun _ _ => uniqueOut_same
  | Index => exact strict_places hs h fun _ _ => indexOut_same

/-- A rule over the elements of a list. -/
theorem list_stays {head head' : Place} {a a' : Out} {reads reads' : List Place}
    {D D' : List Thunk → Out × List Place → Prop} (hp : SamePlace F F' head head')
    (hr : match α head with
      | .value (.list es) => ∃ r, D es r ∧ a = r.1 ∧
          reads = head :: r.2
      | _ => a = α head ∧ reads = [head])
    (hr' : match α' head' with
      | .value (.list es) => ∃ r, D' es r ∧ a' = r.1 ∧
          reads' = head' :: r.2
      | _ => a' = α' head' ∧ reads' = [head'])
    (h : Known F F' α α' reads reads')
    (hrest : ∀ es es' r r', α head = .value (.list es) → α' head' = .value (.list es') →
      SameThunks F F' es es' → D es r → D' es' r' →
      Known F F' α α' r.2 r'.2 → Stays F F' r.1 r'.1) : Stays F F' a a' := by
  have outcomeOf : ∀ {x : Out} {es : List Thunk}, listOf x = some es →
      x = .value (.list es) := by
    intro x es hx
    unfold listOf at hx
    split at hx
    · cases hx; rfl
    · cases hx
  have hc : ∀ {α : Analyses} {head : Place} {a : Out} {reads : List Place}
      {D : List Thunk → Out × List Place → Prop},
      (match α head with
      | .value (.list es) => ∃ r, D es r ∧ a = r.1 ∧
          reads = head :: r.2
      | _ => a = α head ∧ reads = [head]) →
      Headed listOf (fun es b => ∃ r, D es r ∧ b = r.1 ∧ reads = head :: r.2) (α head) a ∧
        head ∈ reads := by
    intro α head a reads D hr
    unfold Headed listOf
    generalize α head = x at hr ⊢
    split at hr
    · obtain ⟨r, hD, e1, e2⟩ := hr
      exact ⟨⟨r, hD, e1, e2⟩, by simp [e2]⟩
    · rename_i hne
      refine ⟨?_, by simp [hr.2]⟩
      split
      · exact hr.1
      · rename_i es he
        split at he
        · rename_i es'
          exact absurd rfl (hne es')
        · cases he
  refine h.headed hp (hc hr).2 (hc hr').2 listOf_none listOf_same (hc hr).1 (hc hr').1 ?_
  rintro es es' b b' hes hes' hI ⟨r, hD, rfl, e⟩ ⟨r', hD', rfl, e'⟩
  subst e e'
  exact hrest es es' r r' (outcomeOf hes) (outcomeOf hes') hI hD hD' h.tail

/-- A list operator. The frames of the elements are the same when the lists are. -/
theorem each_stays {place place' : Place} {each : Each} {a a' : Out}
    {reads reads' : List Place} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : EachRule F α place each a reads) (hr' : EachRule F' α' place' each a' reads')
    (hk : ∀ es es' ks ks', α ⟨place.frame, each.list⟩ = .value (.list es) →
      SameThunks F F' es es' → AreElements F ks place each.scope es →
      AreElements F' ks' place' each.scope es' → SameFrames F F' ks ks')
    (h : Known F F' α α' reads reads') : Stays F F' a a' := by
  refine list_stays (head := ⟨place.frame, each.list⟩) (head' := ⟨place'.frame, each.list⟩)
    (D := fun es r => ∃ ks, AreElements F ks place each.scope es ∧
      r = eachOf α place.frame each.operator es ks each.body)
    (D' := fun es r => ∃ ks, AreElements F' ks place' each.scope es ∧
      r = eachOf α' place'.frame each.operator es ks each.body) ⟨rfl, hp⟩ ?_ ?_ h ?_
  · unfold EachRule at hr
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
  · unfold EachRule at hr'
    simp only at hr'
    split at hr'
    · rename_i es e
      rw [e]
      obtain ⟨ks, h1, h2, h3⟩ := hr'
      exact ⟨_, ⟨ks, h1, rfl⟩, h2, h3⟩
    · rename_i hne
      split
      · rename_i es e
        exact absurd e (hne es)
      · exact hr'
  · rintro es es' r r' hlist - hes ⟨ks, h1, rfl⟩ ⟨ks', h1', rfl⟩ hk'
    exact eachOf_stays hp hes (hk es es' ks ks' hlist hes h1 h1') hk'

/-- What the end of a list is. -/
def endOf (α : Analyses) (last : Bool) (es : List Thunk) : Out × List Place :=
  match (if last then es.getLast? else es.head?) with
  | some e => force α e
  | none => (.veto .ListEmpty, [])

theorem end_same {es es' : List Thunk} (last : Bool) (h : SameThunks F F' es es') :
    Option.Rel (SameThunk F F') (if last then es.getLast? else es.head?)
      (if last then es'.getLast? else es'.head?) := by
  rw [sameThunks_iff] at h
  have first : ∀ {l l' : List Thunk}, List.Forall₂ (SameThunk F F') l l' →
      Option.Rel (SameThunk F F') l.head? l'.head? := by
    intro l l' hl
    cases hl with
    | nil => exact .none
    | cons h _ => exact .some h
  cases last with
  | false => exact first h
  | true =>
    simp only [ite_true]
    rw [← List.head?_reverse, ← List.head?_reverse]
    exact first (forall₂_reverse h)

theorem end_stays {list list' : Place} {last : Bool} {a a' : Out}
    {reads reads' : List Place} (hp : SamePlace F F' list list')
    (hr : EndRule α list last a reads) (hr' : EndRule α' list' last a' reads')
    (h : Known F F' α α' reads reads') : Stays F F' a a' := by
  refine list_stays (head := list) (head' := list')
    (D := fun es r => r = endOf α last es) (D' := fun es r => r = endOf α' last es)
    hp ?_ ?_ h ?_
  · unfold EndRule at hr
    split at hr
    · rename_i es e
      rw [e]
      exact ⟨_, rfl, hr⟩
    · rename_i hne
      split
      · rename_i es e
        exact absurd e (hne es)
      · exact hr
  · unfold EndRule at hr'
    split at hr'
    · rename_i es e
      rw [e]
      exact ⟨_, rfl, hr'⟩
    · rename_i hne
      split
      · rename_i es e
        exact absurd e (hne es)
      · exact hr'
  · rintro es es' r r' - - hes rfl rfl hk
    have he := end_same last hes
    unfold endOf at hk ⊢
    generalize (if last then es.getLast? else es.head?) = x at he hk ⊢
    generalize (if last then es'.getLast? else es'.head?) = x' at he hk ⊢
    cases he with
    | none => exact veto_stays _
    | some he => exact force_stays he hk

theorem magnitude_stays {p : Program} {place place' : Place} {m : Magnitude} {a a' : Out}
    {reads reads' : List Place} (hp : Same F F' place.frame.val place'.frame.val)
    (hr : MagnitudeRule p F α place m a reads) (hr' : MagnitudeRule p F' α' place' m a' reads')
    (h : Known F F' α α' reads reads') : Stays F F' a a' := by
  have hc : ∀ {F : List Frame} {α : Analyses} {place : Place} {a : Out}
      {reads : List Place}, MagnitudeRule p F α place m a reads →
      Headed magnitudeOf (fun x b => ∃ rest : Out × List Place, b = rest.1 ∧
        reads = ⟨place.frame, m.measure⟩ :: rest.2 ∧
        match x.2 with
        | some w => ∃ d, OwnedBy p F w d ∧ rest = scaled p α d m.family [m.unit] w fun scale =>
            magnitudeIn x.1 (scale m.unit)
        | none => rest = (magnitudeIn x.1 (scaleOf p m.family [] [] m.unit), []))
        (α ⟨place.frame, m.measure⟩) a ∧ ⟨place.frame, m.measure⟩ ∈ reads := by
    intro F α place a reads hr
    unfold MagnitudeRule at hr
    simp only at hr
    unfold Headed magnitudeOf
    split at hr
    · rename_i q f w e
      obtain ⟨d, hd, he⟩ := hr
      obtain ⟨e1, e2⟩ := headed_fst he
      rw [e]
      exact ⟨⟨_, e1, e2, d, hd, rfl⟩, by simp [e2]⟩
    · rename_i q f e
      obtain ⟨e1, e2⟩ := headed_fst hr
      rw [e]
      exact ⟨⟨_, e1, e2, rfl⟩, by simp [e2]⟩
    · rename_i h1 h2
      split
      · exact ⟨hr.1, by simp [hr.2]⟩
      · rename_i x e
        split at e
        · rename_i q f o e'
          cases o with
          | none => exact absurd e' (h2 q f)
          | some w => exact absurd e' (h1 q f w)
        · cases e
  refine h.headed (head := ⟨place.frame, m.measure⟩) (head' := ⟨place'.frame, m.measure⟩)
    ⟨rfl, hp⟩ (hc hr).2 (hc hr').2 magnitudeOf_none magnitudeOf_same (hc hr).1
    (hc hr').1 ?_
  rintro ⟨q, o⟩ ⟨q', o'⟩ b b' - - ⟨hq, ho⟩ ⟨rest, rfl, e, hb⟩ ⟨rest', rfl, e', hb'⟩
  obtain rfl : q = q' := hq
  subst e e'
  simp only at ho
  cases ho with
  | none =>
    obtain rfl := hb
    obtain rfl := hb'
    exact SameOut.stays (magnitudeIn_same _ _)
  | some hw =>
    obtain ⟨d, hd, rfl⟩ := hb
    obtain ⟨d', hd', rfl⟩ := hb'
    obtain rfl := ownedBy_same hw hd hd'
    exact scaled_stays hw h.tail fun _ => magnitudeIn_same _ _

theorem project_stays {p : Program} {operand operand' : Place} {label : Usize} {a a' : Out}
    {reads reads' : List Place} (hp : SamePlace F F' operand operand')
    (hr : ProjectRule p F α operand label a reads)
    (hr' : ProjectRule p F' α' operand' label a' reads')
    (h : Known F F' α α' reads reads') : Stays F F' a a' := by
  refine owner_stays (head := operand) (head' := operand')
    (D := fun w rest => ∃ definition f, definitionAt p F w = some definition ∧
      fieldOf definition label = some f ∧ rest = (α ⟨w, f.2.2⟩, [⟨w, f.2.2⟩]))
    (D' := fun w rest => ∃ definition f, definitionAt p F' w = some definition ∧
      fieldOf definition label = some f ∧ rest = (α' ⟨w, f.2.2⟩, [⟨w, f.2.2⟩]))
    hp ?_ ?_ h ?_
  · unfold ProjectRule at hr
    split at hr
    · rename_i e
      rw [e]
      exact hr
    · rename_i e
      rw [e]
      obtain ⟨definition, f, h1, h2, rfl, rfl⟩ := hr
      exact ⟨_, ⟨definition, f, h1, h2, rfl⟩, rfl⟩
  · unfold ProjectRule at hr'
    split at hr'
    · rename_i e
      rw [e]
      exact hr'
    · rename_i e
      rw [e]
      obtain ⟨definition, f, h1, h2, rfl, rfl⟩ := hr'
      exact ⟨_, ⟨definition, f, h1, h2, rfl⟩, rfl⟩
  · rintro w w' rest rest' hw ⟨definition, f, h1, h2, rfl⟩ ⟨definition', f', h1', h2', rfl⟩ hk
    rw [← definitionAt_same hw, h1] at h1'
    cases h1'
    rw [h2] at h2'
    cases h2'
    exact hk.head ⟨rfl, hw⟩

/-- What a parameter is of what it is before its predicates. -/
def Refines (F : List Frame) (α : Analyses) (place : Place) (parameter : Parameter) (r : Raw)
    (a : Out) (reads : List Place) : Prop :=
  ((r.outcome.NoValue ∨ parameter.predicates.val = []) ∧ a = r.outcome ∧ reads = r.reads) ∨
    (∃ v k, r.outcome = .value v ∧ parameter.predicates.val ≠ [] ∧
      IsPredicate F k place parameter.scope v ∧
      let checked (c : Predicate) : Out :=
        Specification.check (refusal place r.provided c.message) (α ⟨k, c.condition⟩)
      a = strict (parameter.predicates.val.map checked) (fun _ => .value v) ∧
      reads = r.reads ++ (readUntil (fun c => (checked c).IsVeto) parameter.predicates.val).map
        fun c => ⟨k, c.condition⟩)

/-- The refinement of a parameter: what it is before its predicates stays, and the frames of its
predicates are the same when its values are. -/
theorem refine_stays {place place' : Place} {parameter : Parameter} {r r' : Raw}
    {a a' : Out} {reads reads' : List Place} (hprov : r.provided = r'.provided)
    (hr : Refines F α place parameter r a reads) (hr' : Refines F' α' place' parameter r' a' reads')
    (hraw : Stays F F' r.outcome r'.outcome)
    (hk : ∀ k k' v v', SameVal F F' v v' → IsPredicate F k place parameter.scope v →
      IsPredicate F' k' place' parameter.scope v' → Same F F' k.val k'.val)
    (h : Known F F' α α' reads reads') : Stays F F' a a' := by
  rcases hr with ⟨hn, rfl, rfl⟩ | ⟨v, k, hv, hne, hpk, rfl, rfl⟩
  · rcases hr' with ⟨-, rfl, -⟩ | ⟨v', k', hv', hne', -, rfl, -⟩
    · exact hraw
    · rcases hn with hn | hn
      · generalize r.outcome = o at hn hraw
        cases o with
        | value v => exact absurd rfl (hn v)
        | veto m =>
          obtain ⟨m', hm'⟩ := hraw.2 ⟨m, rfl⟩
          rw [hv'] at hm'
          cases hm'
        | waits N => exact waits_stays _ _
      · exact absurd hn hne'
  · obtain ⟨w, hw, hvw⟩ := stays_value hraw hv
    rcases hr' with ⟨hn', -, -⟩ | ⟨v', k', hv', -, hpk', rfl, rfl⟩
    · rcases hn' with hn' | hn'
      · exact absurd hw (hn' w)
      · exact absurd hn' hne
    · rw [hw] at hv'
      cases hv'
      have hks := hk k k' v w hvw hpk hpk'
      refine strict_stays_walked (walked_items (R := Eq) (forall₂_self fun _ _ => rfl) ?_)
        fun _ _ _ _ _ => value_stays hvw
      rintro c _ rfl hc hc'
      refine check_stays (hprov ▸ refusal_stays _ _ _ _) ?_
      exact h _ (List.mem_append_right _ (List.mem_map_of_mem hc)) _
        (List.mem_append_right _ (List.mem_map_of_mem hc')) ⟨rfl, hks⟩

/-! ### Lists of places and of instances -/

theorem places_same {ps ps' : List Place} (h : List.Forall₂ (SamePlace F F') ps ps') :
    SameVal F F' (.list (ps.map .place)) (.list (ps'.map .place)) :=
  .list (sameThunks_iff.mpr (forall₂_map h fun _ _ h => .place h.1 h.2))

theorem rows_same {is is' : List Usize} (h : SameFrames F F' is is') :
    SameVal F F' (.list (is.map fun i => .ready (.instance i)))
      (.list (is'.map fun i => .ready (.instance i))) :=
  .list (sameThunks_iff.mpr (forall₂_map h fun _ _ h => .ready (.instance' h)))

end Lemma.Stability
