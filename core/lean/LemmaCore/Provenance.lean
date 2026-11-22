import LemmaCore.Termination

/-!
# Theorem 4: veto provenance

Every veto reason comes from its source, unchanged on the way (`CORE.md` 12.4):

- `missing K`: every key of `K` is a parameter the request does not provide (an open
  parameter without a default); strict operators merge missing reasons by the union of
  their keys;
- `invalidData k` and `badRequest k`: `k` is a key the request provides (a provided value
  that fails its refinement, or does not fit its parameter);
- `user m`: `m` is the message of a `veto` term of the program;
- `computation`: a primitive, an empty fold, `find` without a match, a version
  selection without a candidate in force, or a refinement of a computed value;
- `outOfFuel`, and `bug`, which type soundness excludes.

`Prov σ M r` states this for a reason `r`, with `M` the messages of the program's `veto`
terms. `ValP`, `LazyP`, `InstP` and `FrameP` carry it through values, thunks, instances
and frames: a thunk's term has its messages in `M`, and a ready veto has a justified
reason. `veto_provenance` proves that every evaluation of such a term in such a frame,
for every fuel, has a justified outcome; `evaluate_provenance` applies it to the root's
results with `M` the messages of the program (`progMsgs`).
-/

namespace LemmaCore

variable {S K : Type}

/-! ## Messages of terms -/

mutual
/-- The messages of the `veto` terms in a term. -/
def Term.msgs : Term S → List (Option String)
  | .lit _ => []
  | .veto m => [m]
  | .param _ _ => []
  | .result _ _ => []
  | .bound _ => []
  | .implicit _ => []
  | .project r _ => r.msgs
  | .apply _ _ args provides => Term.msgsN args ++ Term.msgsN provides
  | .select key cands => key.msgs ++ Term.msgsO cands
  | .rows _ _ => []
  | .op _ ts => Term.msgsL ts
  | .and ts => Term.msgsL ts
  | .or ts => Term.msgsL ts
  | .choose d bs => d.msgs ++ Term.msgsT bs
  | .isVeto t => t.msgs
  | .listLit ts => Term.msgsL ts
  | .emptyList => []
  | .map l _ body => l.msgs ++ body.msgs
  | .fold _ l _ body _ => l.msgs ++ body.msgs
  | .filter l _ body => l.msgs ++ body.msgs
  | .first l => l.msgs
  | .last l => l.msgs
  | .sort l _ body _ => l.msgs ++ body.msgs
  | .top l c => l.msgs ++ c.msgs
  | .find l _ body => l.msgs ++ body.msgs
  | .append l r => l.msgs ++ r.msgs
  | .measLit _ _ _ _ owner => Term.msgsP owner
  | .conv e _ _ _ => e.msgs
  | .mop _ ts _ owner => Term.msgsL ts ++ Term.msgsP owner
  | .mfold _ l _ body _ zero => l.msgs ++ body.msgs ++ Term.msgsP zero

def Term.msgsP : Option (Term S) → List (Option String)
  | none => []
  | some t => t.msgs

def Term.msgsL : List (Term S) → List (Option String)
  | [] => []
  | t :: ts => t.msgs ++ Term.msgsL ts

def Term.msgsN : List (Nat × Term S) → List (Option String)
  | [] => []
  | (_, t) :: ts => t.msgs ++ Term.msgsN ts

def Term.msgsO : List (Option S × Term S) → List (Option String)
  | [] => []
  | (_, t) :: ts => t.msgs ++ Term.msgsO ts

def Term.msgsT : List (Term S × Term S) → List (Option String)
  | [] => []
  | (c, b) :: ts => c.msgs ++ b.msgs ++ Term.msgsT ts
end

/-- A term whose `veto` messages are all in `M`. -/
def TermIn (M : List (Option String)) (t : Term S) : Prop := ∀ m ∈ t.msgs, m ∈ M

theorem TermIn.append_left {M : List (Option String)} {a b : List (Option String)}
    (h : ∀ m ∈ a ++ b, m ∈ M) : ∀ m ∈ a, m ∈ M := fun m hm => h m (List.mem_append_left _ hm)

theorem TermIn.append_right {M : List (Option String)} {a b : List (Option String)}
    (h : ∀ m ∈ a ++ b, m ∈ M) : ∀ m ∈ b, m ∈ M := fun m hm => h m (List.mem_append_right _ hm)

theorem msgsL_sub {t : Term S} {ts : List (Term S)} (h : t ∈ ts) :
    ∀ m ∈ t.msgs, m ∈ Term.msgsL ts := by
  induction ts with
  | nil => simp at h
  | cons u us ih =>
    intro m hm
    simp only [Term.msgsL, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hm
    · exact Or.inr (ih h m hm)

theorem msgsN_sub {p : Nat × Term S} {ps : List (Nat × Term S)} (h : p ∈ ps) :
    ∀ m ∈ p.2.msgs, m ∈ Term.msgsN ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    intro m hm
    obtain ⟨a, u⟩ := q
    simp only [Term.msgsN, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hm
    · exact Or.inr (ih h m hm)

theorem msgsO_sub {p : Option S × Term S} {ps : List (Option S × Term S)} (h : p ∈ ps) :
    ∀ m ∈ p.2.msgs, m ∈ Term.msgsO ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    intro m hm
    obtain ⟨a, u⟩ := q
    simp only [Term.msgsO, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hm
    · exact Or.inr (ih h m hm)

theorem msgsT_sub {p : Term S × Term S} {ps : List (Term S × Term S)} (h : p ∈ ps) :
    (∀ m ∈ p.1.msgs, m ∈ Term.msgsT ps) ∧ (∀ m ∈ p.2.msgs, m ∈ Term.msgsT ps) := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    obtain ⟨a, u⟩ := q
    simp only [Term.msgsT, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨fun m hm => Or.inl (Or.inl hm), fun m hm => Or.inl (Or.inr hm)⟩
    · exact ⟨fun m hm => Or.inr ((ih h).1 m hm), fun m hm => Or.inr ((ih h).2 m hm)⟩

/-! ## Justified reasons, values, thunks, instances and frames -/

section Prov

variable (σ : Request S) (M : List (Option String))

/-- A reason justified by its source. -/
def Prov : Reason → Prop
  | .missing ks => ∀ k ∈ ks, σ k = none
  | .invalidData k => σ k ≠ none
  | .badRequest k => σ k ≠ none
  | .user m => m ∈ M
  | .computation => True
  | .outOfFuel => True
  | .bug => True

mutual
  /-- A value whose thunks are justified. -/
  inductive ValP : Value S → Prop
    | bool {b} : ValP (.bool b)
    | scalar {s} : ValP (.scalar s)
    | list {es} : (∀ e ∈ es, LazyP e) → ValP (.list es)
    | inst {i} : InstP i → ValP (.inst i)
    | measNone {q F u} : ValP (.meas q F u none)
    | measSome {q F u i} : InstP i → ValP (.meas q F u (some i))
    | mrange {lo hi} : ValP lo → ValP hi → ValP (.mrange lo hi)

  /-- A justified thunk: a justified outcome, or a term with messages in `M`. -/
  inductive LazyP : Lazy S → Prop
    | val {v} : ValP v → LazyP (.ready (.val v))
    | veto {r} : Prov σ M r → LazyP (.ready (.veto r))
    | eval {fr t} : FrameP fr → TermIn M t → LazyP (.eval fr t)
    | global {t} : TermIn M t → LazyP (.global t)

  /-- An instance whose arguments and bindings are justified. -/
  inductive InstP : Inst S → Prop
    | mk {d path args outer} : (∀ j e, (j, e) ∈ args → LazyP e) →
        (∀ g e, (g, e) ∈ outer → LazyP e) → InstP (.mk d path args outer)

  /-- A frame whose instance, bindings and element binders are justified. -/
  inductive FrameP : Frame S → Prop
    | mk {i env bs path} : InstP i → (∀ g e, (g, e) ∈ env → LazyP e) →
        (∀ b e, (b, e) ∈ bs → LazyP e) → FrameP (.mk i env bs path)
end

/-- A justified outcome: a justified value, or a justified reason. -/
def OutP : Outcome S → Prop
  | .val v => ValP σ M v
  | .veto r => Prov σ M r

/-- The terms of a program have their messages in `M`. -/
structure ProgIn (P : Program S K) : Prop where
  defaults : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (t : Term S),
    P.defs[d]? = some dd → dd.params[i]? = some pd → pd.default = some t → TermIn M t
  bounds : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (t : Term S),
    P.defs[d]? = some dd → dd.params[i]? = some pd →
    t ∈ (pd.preds.map predBounds).flatten → TermIn M t
  results : ∀ (d : Nat) (dd : Def S K) (i : Nat) (r : ResultDecl S K),
    P.defs[d]? = some dd → dd.results[i]? = some r → TermIn M r.body
  providers : ∀ (d : Nat) (dd : Def S K) (g : Nat) (t : Term S),
    P.defs[d]? = some dd → (g, t) ∈ dd.providers → TermIn M t
  globals : ∀ (g : Nat) (t : Term S) (ty : Ty K),
    P.implicits[g]? = some (.global t, ty) → TermIn M t
  scales : ∀ (F : Nat) (fam : Family S) (u : Nat) (t : Term S),
    P.families[F]? = some fam → fam.units[u]? = some (.term t) → TermIn M t
  origins : ∀ (d : Nat) (dd : Def S K) (i : Nat) (pd : ParamDecl S K) (t : Term S),
    P.defs[d]? = some dd → dd.params[i]? = some pd → pd.origin = some t → TermIn M t

end Prov

/-! ## The messages of a program -/

/-- The messages of the `veto` terms of a definition. -/
def Def.msgs (dd : Def S K) : List (Option String) :=
  (dd.params.map (fun pd =>
      (pd.default.map Term.msgs).getD [] ++ ((pd.preds.map predBounds).flatten.map Term.msgs).flatten ++
        (pd.origin.map Term.msgs).getD [])).flatten ++
    (dd.results.map (fun r => r.body.msgs)).flatten ++
    (dd.providers.map (fun p => p.2.msgs)).flatten

def RootBinding.msgs : RootBinding S → List (Option String)
  | .global t => t.msgs
  | _ => []

def Scale.msgs : Scale S → List (Option String)
  | .lit _ => []
  | .term t => t.msgs

/-- The messages of the `veto` terms of a program. -/
def progMsgs (P : Program S K) : List (Option String) :=
  (P.defs.map Def.msgs).flatten ++ (P.implicits.map (fun b => b.1.msgs)).flatten ++
    (P.families.map (fun fam => (fam.units.map Scale.msgs).flatten)).flatten

theorem mem_flatten_map {α β : Type} {f : α → List β} {l : List α} {a : α} {b : β}
    (ha : a ∈ l) (hb : b ∈ f a) : b ∈ (l.map f).flatten :=
  List.mem_flatten.2 ⟨f a, List.mem_map.2 ⟨a, ha, rfl⟩, hb⟩

theorem def_msgs_sub (P : Program S K) {d : Nat} {dd : Def S K} (h : P.defs[d]? = some dd) :
    ∀ m ∈ dd.msgs, m ∈ progMsgs P := fun _ hm =>
  List.mem_append_left _ (List.mem_append_left _ (mem_flatten_map (List.mem_of_getElem? h) hm))

theorem param_msgs_sub (P : Program S K) {d : Nat} {dd : Def S K} {i : Nat} {pd : ParamDecl S K}
    (hd : P.defs[d]? = some dd) (hp : dd.params[i]? = some pd) {m : Option String}
    (hm : m ∈ (pd.default.map Term.msgs).getD [] ++
      ((pd.preds.map predBounds).flatten.map Term.msgs).flatten ++ (pd.origin.map Term.msgs).getD []) :
    m ∈ progMsgs P :=
  def_msgs_sub P hd m (List.mem_append_left _ (List.mem_append_left _
    (mem_flatten_map (f := fun pd : ParamDecl S K => (pd.default.map Term.msgs).getD [] ++
      ((pd.preds.map predBounds).flatten.map Term.msgs).flatten ++ (pd.origin.map Term.msgs).getD [])
      (List.mem_of_getElem? hp) hm)))

theorem progIn (P : Program S K) : ProgIn (progMsgs P) P where
  defaults := by
    intro d dd i pd t hd hp ht m hm
    exact param_msgs_sub P hd hp (List.mem_append_left _ (List.mem_append_left _ (by simp [ht, hm])))
  bounds := by
    intro d dd i pd t hd hp ht m hm
    exact param_msgs_sub P hd hp (List.mem_append_left _ (List.mem_append_right _
      (mem_flatten_map ht hm)))
  results := by
    intro d dd i r hd hr m hm
    exact def_msgs_sub P hd m (List.mem_append_left _
      (List.mem_append_right _ (mem_flatten_map (List.mem_of_getElem? hr) hm)))
  providers := by
    intro d dd g t hd hp m hm
    exact def_msgs_sub P hd m (List.mem_append_right _ (mem_flatten_map hp hm))
  globals := by
    intro g t ty h m hm
    exact List.mem_append_left _ (List.mem_append_right _ (mem_flatten_map (b := m)
      (f := fun b => b.1.msgs) (List.mem_of_getElem? h) hm))
  scales := by
    intro F fam u t hfam hu m hm
    refine List.mem_append_right _ (mem_flatten_map (List.mem_of_getElem? hfam) ?_)
    exact mem_flatten_map (f := Scale.msgs) (List.mem_of_getElem? hu) hm
  origins := by
    intro d dd i pd t hd hp ho m hm
    exact param_msgs_sub P hd hp (List.mem_append_right _ (by simp [ho, hm]))

/-! ## Combinators keep reasons justified -/

section Combinators

variable {σ : Request S} {M : List (Option String)}

theorem addDflt_outcome (a : Analysis S) (ds : List Key) : (addDflt a ds).outcome = a.outcome := rfl

theorem mk_outcome (o : Outcome S) (opn ask dflt : List Key) : (mk o opn ask dflt).outcome = o := rfl

theorem vetoOf_prov : ∀ {os : List (Outcome S)} {r : Reason}, (∀ o ∈ os, OutP σ M o) →
    vetoOf os = some r → Prov σ M r := by
  intro os
  induction os with
  | nil => intro r _ h; simp [vetoOf] at h
  | cons o os ih =>
    intro r hos h
    have hrest := fun o' ho' => hos o' (List.mem_cons_of_mem _ ho')
    cases o with
    | val v => exact ih hrest h
    | veto r0 =>
      have h0 : Prov σ M r0 := hos _ List.mem_cons_self
      simp only [vetoOf] at h
      split at h
      · rename_i hm
        split at h
        · rename_i r' hr'
          split at h
          · rename_i hm'
            cases h
            have h1 := ih hrest hr'
            cases r0 <;> simp [Reason.isMissing] at hm
            cases r' <;> simp [Reason.isMissing] at hm'
            intro k hk
            simp only [Reason.keys, List.mem_append] at hk
            rcases hk with hk | hk
            · exact h0 k hk
            · exact h1 k hk
          · cases h; exact ih hrest hr'
        · cases h; exact h0
      · cases h; exact h0

theorem allVals_valP : ∀ {os : List (Outcome S)} {vs : List (Value S)},
    (∀ o ∈ os, OutP σ M o) → allVals os = some vs → ∀ v ∈ vs, ValP σ M v := by
  intro os
  induction os with
  | nil => intro vs _ h; simp [allVals] at h; subst h; simp
  | cons o os ih =>
    intro vs hos h
    cases o with
    | val w =>
      simp only [allVals] at h
      cases hr : allVals os with
      | none => rw [hr] at h; cases h
      | some ws =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hos _ List.mem_cons_self
        · exact ih (fun o' ho' => hos o' (List.mem_cons_of_mem _ ho')) hr v hv
    | veto r => simp [allVals] at h

theorem combine_prov {os : List (Outcome S)} {f : List (Value S) → Outcome S}
    (hos : ∀ o ∈ os, OutP σ M o) (hf : ∀ vs, (∀ v ∈ vs, ValP σ M v) → OutP σ M (f vs)) :
    OutP σ M (combine os f) := by
  unfold combine
  split
  · rename_i r hr
    exact vetoOf_prov hos hr
  · split
    · rename_i vs hvs
      exact hf vs (allVals_valP hos hvs)
    · trivial

theorem strict_prov {as : List (Analysis S)} {f : List (Value S) → Outcome S}
    (has : ∀ a ∈ as, OutP σ M a.outcome) (hf : ∀ vs, (∀ v ∈ vs, ValP σ M v) → OutP σ M (f vs)) :
    OutP σ M (strict as f).outcome := by
  show OutP σ M (combine (as.map Analysis.outcome) f)
  refine combine_prov ?_ hf
  intro o ho
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho
  exact has a ha

theorem junction_prov (absorbing : Bool) {as : List (Analysis S)}
    (has : ∀ a ∈ as, OutP σ M a.outcome) : OutP σ M (junction absorbing as).outcome := by
  show OutP σ M (junctionOutcome absorbing (as.map Analysis.outcome))
  rcases junctionOutcome_cases absorbing (as.map Analysis.outcome) with ⟨b, hb⟩ | hm
  · rw [hb]; exact ValP.bool
  · obtain ⟨a, ha, hao⟩ := List.mem_map.1 hm
    rw [← hao]
    exact has a ha

theorem dependent_prov {sel : Analysis S} {g : Value S → Analysis S}
    (hs : OutP σ M sel.outcome) (hg : ∀ v, sel.outcome = .val v → OutP σ M (g v).outcome) :
    OutP σ M (dependent sel (restOf sel g)).outcome := by
  show OutP σ M (restOf sel g).outcome
  unfold restOf
  split
  · rename_i v hv
    exact hg v hv
  · exact hs

theorem chooseA_prov {c b d : Analysis S} (hc : OutP σ M c.outcome) (hb : OutP σ M b.outcome)
    (hd : OutP σ M d.outcome) : OutP σ M (chooseA c b d).outcome := by
  rw [chooseA_outcome]
  unfold chooseOutcome
  split
  · exact hb
  · exact hd
  · trivial
  · rename_i r hr
    rw [hr] at hc
    exact hc

theorem findA_prov : ∀ (ps : List (Analysis S × Analysis S)),
    (∀ p ∈ ps, OutP σ M p.1.outcome ∧ OutP σ M p.2.outcome) → OutP σ M (findA ps).outcome := by
  intro ps
  induction ps with
  | nil => intro _; trivial
  | cons p ps ih =>
    intro h
    obtain ⟨c, e⟩ := p
    have hp := h _ List.mem_cons_self
    exact chooseA_prov hp.1 hp.2 (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem primOutcome_prov {pr : Prim S K} (hflat : PrimFlat pr) {o : Op} {vs : List (Value S)} :
    OutP σ M (primOutcome (pr.apply o vs)) := by
  cases h : pr.apply o vs with
  | ok v =>
    rcases hflat o vs v h with ⟨b, rfl⟩ | ⟨s, rfl⟩
    · exact ValP.bool
    · exact ValP.scalar
  | computation => trivial
  | bug => trivial

/-- A primitive result that is a justified value when it is one. -/
def PrimP (σ : Request S) (M : List (Option String)) : PrimOut S → Prop
  | .ok v => ValP σ M v
  | _ => True

theorem apply_primP {pr : Prim S K} (hflat : PrimFlat pr) (o : Op) (vs : List (Value S)) :
    PrimP σ M (pr.apply o vs) := by
  cases h : pr.apply o vs with
  | ok v =>
    rcases hflat o vs v h with ⟨b, rfl⟩ | ⟨s, rfl⟩
    · exact ValP.bool
    · exact ValP.scalar
  | computation => trivial
  | bug => trivial

theorem primOutcome_of_primP {po : PrimOut S} (h : PrimP σ M po) : OutP σ M (primOutcome po) := by
  cases po with
  | ok v => exact h
  | computation => trivial
  | bug => trivial

theorem accStep_primP {pr : Prim S K} (hflat : PrimFlat pr) (k : FoldKind) {w x : Value S}
    (hw : ValP σ M w) (hx : ValP σ M x) : PrimP σ M (accStep pr k w x) := by
  cases k with
  | sum => exact apply_primP hflat _ _
  | avg => exact apply_primP hflat _ _
  | product => exact apply_primP hflat _ _
  | min =>
    simp only [accStep]
    split
    · exact hx
    · exact hw
    · trivial
  | max =>
    simp only [accStep]
    split
    · exact hx
    · exact hw
    · trivial
  | count => trivial
  | any => trivial
  | all => trivial

theorem foldl_accStep_primP {pr : Prim S K} (hflat : PrimFlat pr) (k : FoldKind) :
    ∀ (xs : List (Value S)) (acc : PrimOut S), PrimP σ M acc → (∀ x ∈ xs, ValP σ M x) →
      PrimP σ M (xs.foldl (fun acc x => bindP acc (accStep pr k · x)) acc) := by
  intro xs
  induction xs with
  | nil => intro acc h _; exact h
  | cons x xs ih =>
    intro acc h hxs
    simp only [List.foldl_cons]
    apply ih _ _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    cases acc with
    | ok w => exact accStep_primP hflat k h (hxs x List.mem_cons_self)
    | computation => trivial
    | bug => trivial

theorem accumulate_prov {pr : Prim S K} (hflat : PrimFlat pr) (k : FoldKind) (zero : Option S)
    (vs : List (Value S)) (hvs : ∀ v ∈ vs, ValP σ M v) : OutP σ M (accumulate pr k zero vs) := by
  cases vs with
  | nil =>
    simp only [accumulate]
    split
    · exact ValP.scalar
    · trivial
    · trivial
  | cons v vs =>
    have htot := foldl_accStep_primP (σ := σ) (M := M) (pr := pr) hflat k vs (.ok v)
      (hvs v List.mem_cons_self) (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    simp only [accumulate]
    split
    · apply primOutcome_of_primP
      revert htot
      generalize vs.foldl (fun acc x => bindP acc (accStep pr .avg · x)) (.ok v) = tot
      intro _
      cases tot with
      | ok t => exact apply_primP hflat _ _
      | computation => trivial
      | bug => trivial
    · exact primOutcome_of_primP htot

end Combinators

/-! ## `step` keeps outcomes justified -/

section Step

variable {P : Program S K} {pr : Prim S K} {C : Ctx S} {σ : Request S}
  {M : List (Option String)} {ev : Frame S → Term S → Analysis S}

/-- An evaluator whose outcomes are justified for every term with messages in `M` in every
justified frame. -/
def EvP (σ : Request S) (M : List (Option String)) (ev : Frame S → Term S → Analysis S) : Prop :=
  ∀ fr t, FrameP σ M fr → TermIn M t → OutP σ M (ev fr t).outcome

theorem FrameP.inst {fr : Frame S} (h : FrameP σ M fr) : InstP σ M fr.inst := by
  cases h with | mk hi _ _ => exact hi

theorem FrameP.env {fr : Frame S} (h : FrameP σ M fr) : ∀ g e, (g, e) ∈ fr.env → LazyP σ M e := by
  cases h with | mk _ he _ => exact he

theorem FrameP.binders {fr : Frame S} (h : FrameP σ M fr) :
    ∀ b e, (b, e) ∈ fr.binders → LazyP σ M e := by
  cases h with | mk _ _ hb => exact hb

theorem InstP.args {i : Inst S} (h : InstP σ M i) : ∀ j e, (j, e) ∈ i.args → LazyP σ M e := by
  cases h with | mk ha _ => exact ha

theorem InstP.outer {i : Inst S} (h : InstP σ M i) : ∀ g e, (g, e) ∈ i.outer → LazyP σ M e := by
  cases h with | mk _ ho => exact ho

theorem rootInst_P (hP : ProgIn M P) : InstP σ M (rootInst P pr C) := by
  refine InstP.mk (by intro j e h; cases h) ?_
  intro g e h
  unfold rootEnv at h
  obtain ⟨⟨⟨b, ty⟩, i⟩, hm, heq⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  cases b with
  | now => exact LazyP.val ValP.scalar
  | effective => exact LazyP.val ValP.scalar
  | global t =>
    exact LazyP.global (hP.globals _ t ty (List.mem_zipIdx_iff_getElem?.1 hm))

theorem rootProvider_P (hP : ProgIn M P) : FrameP σ M (rootProvider P pr C) := by
  refine FrameP.mk (rootInst_P hP) ?_ (by intro b e h; simp at h)
  exact (rootInst_P (σ := σ) (pr := pr) (C := C) hP).outer

theorem instFrame_P (hP : ProgIn M P) {i : Inst S} {d : Nat} {dd : Def S K}
    (hi : InstP σ M i) (hd : P.defs[d]? = some dd) : FrameP σ M (instFrame i dd) := by
  have hpf : FrameP σ M (Frame.mk i i.outer [] i.path) :=
    FrameP.mk hi hi.outer (by intro b e h; simp at h)
  unfold instFrame
  refine FrameP.mk hi ?_ (by intro b e h; simp at h)
  intro g e h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨⟨g', t⟩, hm, heq⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact LazyP.eval hpf (hP.providers d dd g' t hd hm)
  · exact hi.outer g e h

theorem force_prov (hP : ProgIn M P) (hev : EvP σ M ev) {e : Lazy S} (he : LazyP σ M e) :
    OutP σ M (force P pr C ev e).outcome := by
  cases he with
  | val hv => exact hv
  | veto hr => exact hr
  | eval hfr ht => exact hev _ _ hfr ht
  | global ht => exact hev _ _ (rootProvider_P hP) ht

theorem lookup_mem' {α : Type} {l : List (Nat × α)} {k : Nat} {v : α} (h : lookup l k = some v) :
    (k, v) ∈ l := by
  have := lookup_mem h
  exact this

theorem elementFrames_P {fr : Frame S} {name : String} {b : Nat} {es : List (Lazy S)}
    (hfr : FrameP σ M fr) (hes : ∀ e ∈ es, LazyP σ M e) :
    ∀ f ∈ elementFrames fr name b es, FrameP σ M f := by
  intro f hf
  unfold elementFrames at hf
  obtain ⟨⟨e, i⟩, hm, rfl⟩ := List.mem_map.1 hf
  have hmem : e ∈ es := by
    obtain ⟨_, _, h3⟩ := List.mem_zipIdx hm
    rw [h3]
    apply List.getElem_mem
  refine FrameP.mk hfr.inst hfr.env ?_
  intro b' e' h
  rcases List.mem_append.1 h with h | h
  · exact hfr.binders b' e' h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hes _ hmem

theorem refineA_prov {v : Analysis S} {bounds : List (Analysis S)} {key : Option Key}
    {preds : List (Pred S)} (hv : OutP σ M v.outcome) (hb : ∀ a ∈ bounds, OutP σ M a.outcome)
    (hk : ∀ k, key = some k → σ k ≠ none) : OutP σ M (refineA pr v bounds key preds).outcome := by
  unfold refineA
  split
  · exact hv
  · split
    · rename_i x hx
      apply strict_prov
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hv
        · exact hb a ha
      · intro vs hvs
        cases vs with
        | nil => simp only [refineOutcome]; trivial
        | cons w ws =>
          simp only [refineOutcome]
          split
          · exact hvs w List.mem_cons_self
          · rename_i k _
            exact hk k rfl
          · trivial
          · trivial
    · exact hv

theorem ownerP {w : Option (Inst S)} (hw : ∀ i, w = some i → InstP σ M i) {qq : S} {F u : Nat} :
    ValP σ M (.meas qq F u w) := by
  cases w with
  | none => exact ValP.measNone
  | some i => exact ValP.measSome (hw i rfl)

theorem scaleA_prov (hP : ProgIn M P) (hev : EvP σ M ev) {F u : Nat} {w : Option (Inst S)}
    (hw : ∀ i, w = some i → InstP σ M i) : OutP σ M (scaleA P ev F u w).outcome := by
  unfold scaleA
  split
  · rename_i fam hfam
    split
    · exact ValP.scalar
    · rename_i t ht
      split
      · rename_i i
        split
        · split
          · rename_i dd hdd
            exact hev _ _ (instFrame_P hP (hw i rfl) hdd) (hP.scales F fam u t hfam ht)
          · trivial
        · trivial
      · trivial
    · trivial
  · trivial

theorem sizedA_prov (hP : ProgIn M P) (hev : EvP σ M ev) {m : S} {F u : Nat}
    {w : Option (Inst S)} (hw : ∀ i, w = some i → InstP σ M i) :
    OutP σ M (sizedA P pr ev m F u w).outcome := by
  apply strict_prov
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact scaleA_prov hP hev hw
  · intro vs _
    simp only [sizeOutcome]
    split
    · split
      · split
        · exact ownerP hw
        · trivial
      · trivial
    · trivial

theorem convA_prov (hP : ProgIn M P) (hev : EvP σ M ev) {v : Value S} {F u : Nat} {toNum : Bool}
    (hv : ValP σ M v) : OutP σ M (convA P pr ev v F u toNum).outcome := by
  unfold convA
  split
  · rename_i q F' u0 w
    have hw : ∀ i, w = some i → InstP σ M i := by
      intro i h
      subst h
      cases hv with
      | measSome hi => exact hi
    split
    · apply strict_prov
      · intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        exact scaleA_prov hP hev hw
      · intro vs _
        simp only [convOutcome]
        repeat' split
        all_goals first | exact ValP.scalar | exact ownerP hw | trivial
    · trivial
  · trivial

/-- A range of two measures with justified values: its ends are those values. -/
theorem range_prov {o : Op} {w : Option (Inst S)} {vs : List (Value S)}
    (hvs : ∀ v ∈ vs, ValP σ M v) : OutP σ M (mopOutcome pr o .range w vs) := by
  unfold mopOutcome
  dsimp only
  split
  · have ha := hvs _ List.mem_cons_self
    have hb := hvs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    split
    · exact ValP.mrange hb ha
    · exact ValP.mrange ha hb
    · trivial
  · trivial

theorem rangeA_prov {lo hi : Analysis S} (hlo : OutP σ M lo.outcome) (hhi : OutP σ M hi.outcome) :
    OutP σ M (rangeA pr lo hi).outcome := by
  apply strict_prov
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hlo
    · exact hhi
  · intro vs hvs
    exact range_prov hvs

theorem argA_prov (hP : ProgIn M P) (hev : EvP σ M ev) {fr : Frame S} {e : Lazy S}
    (hfr : FrameP σ M fr) (he : LazyP σ M e) : OutP σ M (argA P pr C ev fr e).outcome := by
  have hw : ∀ i, some fr.inst = some i → InstP σ M i :=
    fun i h => by obtain rfl := Option.some_inj.1 h; exact hfr.inst
  unfold argA
  split
  · exact sizedA_prov hP hev hw
  · exact rangeA_prov (sizedA_prov hP hev hw) (sizedA_prov hP hev hw)
  · exact force_prov hP hev he

theorem reqOwnerA_prov (hP : ProgIn M P) (hev : EvP σ M ev) {fr : Frame S} {d : Nat}
    {dd : Def S K} {i : Nat} {pd : ParamDecl S K} {fam : Family S} {k : Option (Inst S) → Analysis S}
    (hfr : FrameP σ M fr) (hd : P.defs[d]? = some dd) (hpd : dd.params[i]? = some pd)
    (hk : ∀ w, (∀ x, w = some x → InstP σ M x) → OutP σ M (k w).outcome) :
    OutP σ M (reqOwnerA ev fr pd fam k).outcome := by
  unfold reqOwnerA
  split
  · rename_i t ht
    apply dependent_prov (hev _ _ hfr (hP.origins d dd i pd t hd hpd ht))
    intro v hv
    have ho := hev _ _ hfr (hP.origins d dd i pd t hd hpd ht)
    rw [hv] at ho
    cases v with
    | inst i' =>
      cases ho with
      | inst hi' => exact hk _ (fun x h => by obtain rfl := Option.some_inj.1 h; exact hi')
    | _ => trivial
  · exact hk _ (fun x h => by
      split at h
      · cases h
      · obtain rfl := Option.some_inj.1 h; exact hfr.inst)

theorem reqMeasA_prov (hP : ProgIn M P) (hev : EvP σ M ev) {fr : Frame S} {d : Nat}
    {dd : Def S K} {i : Nat} {pd : ParamDecl S K} {m : S} {u : Nat} {key : Key}
    (hfr : FrameP σ M fr) (hd : P.defs[d]? = some dd) (hpd : dd.params[i]? = some pd)
    (hkey : σ key ≠ none) : OutP σ M (reqMeasA P pr ev fr pd m u key).outcome := by
  unfold reqMeasA
  split
  · split
    · split
      · exact reqOwnerA_prov hP hev hfr hd hpd (fun w hw => sizedA_prov hP hev hw)
      · exact hkey
    · trivial
  · exact hkey

theorem reqMRangeA_prov (hP : ProgIn M P) (hev : EvP σ M ev) {fr : Frame S} {d : Nat}
    {dd : Def S K} {i : Nat} {pd : ParamDecl S K} {mlo mhi : S} {ulo uhi : Nat} {key : Key}
    (hfr : FrameP σ M fr) (hd : P.defs[d]? = some dd) (hpd : dd.params[i]? = some pd)
    (hkey : σ key ≠ none) : OutP σ M (reqMRangeA P pr ev fr pd mlo ulo mhi uhi key).outcome := by
  unfold reqMRangeA
  split
  · split
    · split
      · exact reqOwnerA_prov hP hev hfr hd hpd (fun w hw =>
          rangeA_prov (sizedA_prov hP hev hw) (sizedA_prov hP hev hw))
      · exact hkey
    · trivial
  · exact hkey

theorem wrapM_prov {po : PrimOut S} {F u : Nat} {w : Option (Inst S)}
    (hw : ∀ i, w = some i → InstP σ M i) : OutP σ M (wrapM F u w po) := by
  cases po with
  | ok v =>
    cases v with
    | scalar q => exact ownerP hw
    | _ => trivial
  | computation => trivial
  | bug => trivial

theorem mopOutcome_prov {o : Op} {res : MRes} {w : Option (Inst S)} {vs : List (Value S)}
    (hflat : PrimFlat pr) (hvs : ∀ v ∈ vs, ValP σ M v) (hw : ∀ i, w = some i → InstP σ M i) :
    OutP σ M (mopOutcome pr o res w vs) := by
  unfold mopOutcome
  split
  · exact primOutcome_prov hflat
  · split
    · rename_i k q F u wk hk
      have hv := hvs _ (List.mem_of_getElem? hk)
      refine wrapM_prov (fun i h => ?_)
      subst h
      cases hv with
      | measSome hi => exact hi
    · trivial
  · split
    · exact wrapM_prov (fun i h => by cases h)
    · trivial
  · exact wrapM_prov hw
  · exact range_prov (o := o) (w := w) hvs
  · split
    · rename_i lo hi
      cases hvs _ List.mem_cons_self with
      | mrange hlo hhi =>
        split
        · exact hhi
        · exact hlo
    · trivial
  · split
    · split
      · exact ValP.bool
      · trivial
    · trivial

theorem mfoldOutcome_prov {k : FoldKind} {res : MRes} {vs : List (Value S)}
    (hvs : ∀ v ∈ vs, ValP σ M v) : OutP σ M (mfoldOutcome pr k res vs) := by
  cases vs with
  | nil => simp only [mfoldOutcome]; trivial
  | cons v vs =>
    have hv0 := hvs v List.mem_cons_self
    have pick : ∀ x, mpick pr k v vs = some x → ValP σ M x := by
      intro x hx
      rcases mpick_mem vs v x hx with rfl | hm
      · exact hv0
      · exact hvs x (List.mem_cons_of_mem _ hm)
    have sums : (k = .sum ∨ k = .avg) → OutP σ M (mfoldOutcome pr k res (v :: vs)) := by
      intro hk
      cases v with
      | meas q F u w =>
        have hw : ∀ i, w = some i → InstP σ M i := by
          intro i h
          subst h
          cases hv0 with
          | measSome hi => exact hi
        rcases hk with rfl | rfl <;> simp only [mfoldOutcome] <;> split <;>
          first | exact ownerP hw | exact ownerP (fun i h => by cases h) | trivial
      | _ => rcases hk with rfl | rfl <;> (simp only [mfoldOutcome]; trivial)
    have picks : (k = .min ∨ k = .max) → OutP σ M (mfoldOutcome pr k res (v :: vs)) := by
      intro hk
      rcases hk with rfl | rfl <;> simp only [mfoldOutcome] <;>
      · cases hm : mpick pr _ v vs with
        | none => trivial
        | some x =>
          cases x with
          | meas q F u w =>
            cases res with
            | keep _ => exact pick _ hm
            | loose _ => exact ValP.measNone
            | plain => trivial
            | fresh _ _ _ => trivial
            | range => trivial
            | bound _ => trivial
            | member => trivial
          | bool _ => trivial
          | scalar _ => trivial
          | list _ => trivial
          | inst _ => trivial
          | mrange _ _ => trivial
    cases k with
    | min => exact picks (Or.inl rfl)
    | max => exact picks (Or.inr rfl)
    | sum => exact sums (Or.inl rfl)
    | avg => exact sums (Or.inr rfl)
    | product => simp only [mfoldOutcome]; trivial
    | count => simp only [mfoldOutcome]; trivial
    | any => simp only [mfoldOutcome]; trivial
    | all => simp only [mfoldOutcome]; trivial

theorem rowsA_prov (hev : EvP σ M ev) (hP : ProgIn M P) {fr : Frame S} {d : Nat} {dd : Def S K}
    {i : Nat} {pd : ParamDecl S K} {rd : Nat} (hfr : FrameP σ M fr) (hd : P.defs[d]? = some dd)
    (hpd : dd.params[i]? = some pd) : OutP σ M (rowsA σ ev fr pd rd).outcome := by
  unfold rowsA
  dsimp only
  split
  next =>
    refine ValP.list ?_
    intro e he
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    exact LazyP.val (ValP.inst (InstP.mk (by intro j e h; cases h) hfr.env))
  next v hv =>
    show σ _ ≠ none
    rw [hv]; simp
  next n u hv =>
    show σ _ ≠ none
    rw [hv]; simp
  next nlo ulo nhi uhi hv =>
    show σ _ ≠ none
    rw [hv]; simp
  next hv =>
    split
    next t ht => exact hev _ _ hfr (hP.defaults d dd i pd t hd hpd ht)
    next => exact ValP.list (by simp)

theorem paramA_prov (hev : EvP σ M ev) (hP : ProgIn M P) {fr : Frame S} {d : Nat} {dd : Def S K}
    {i : Nat} {pd : ParamDecl S K} (hfr : FrameP σ M fr) (hd : P.defs[d]? = some dd)
    (hpd : dd.params[i]? = some pd) : OutP σ M (paramA P pr C σ ev fr pd i).outcome := by
  have hbs : ∀ a ∈ ((pd.preds.map predBounds).flatten).map (ev fr), OutP σ M a.outcome := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact hev _ _ hfr (hP.bounds d dd i pd t hd hpd ht)
  unfold paramA
  dsimp only
  split
  next rd hk => exact rowsA_prov hev hP hfr hd hpd
  next hk =>
    split
    next arg harg =>
      exact refineA_prov (argA_prov hP hev hfr (hfr.inst.args i arg (lookup_mem harg))) hbs
        (fun k h => by cases h)
    next harg =>
      split
      next v hv =>
        split
        next hfit =>
          refine refineA_prov ?_ hbs (fun k h => by cases h; rw [hv]; simp)
          show ValP σ M (placeValue pr C v)
          cases v with
          | bool b => exact ValP.bool
          | scalar s => exact ValP.scalar
          | list es => cases pd.ty <;> simp [fitsTy] at hfit
          | inst i => cases pd.ty <;> simp [fitsTy] at hfit
          | meas _ _ _ _ => cases pd.ty <;> simp [fitsTy] at hfit
          | mrange _ _ => cases pd.ty <;> simp [fitsTy] at hfit
        next hfit =>
          show σ _ ≠ none
          rw [hv]; simp
      next n hv =>
        show σ _ ≠ none
        rw [hv]; simp
      next n u hv =>
        exact refineA_prov (reqMeasA_prov hP hev hfr hd hpd (by rw [hv]; simp)) hbs
          (fun k h => by cases h; rw [hv]; simp)
      next nlo ulo nhi uhi hv =>
        exact refineA_prov (reqMRangeA_prov hP hev hfr hd hpd (by rw [hv]; simp)) hbs
          (fun k h => by cases h; rw [hv]; simp)
      next hv =>
        split
        next t ht =>
          exact refineA_prov (hev _ _ hfr (hP.defaults d dd i pd t hd hpd ht)) hbs
            (fun k h => by cases h)
        next => exact ValP.list (by simp)
        next =>
          intro k hk
          simp only [List.mem_singleton] at hk
          subst hk
          exact hv

theorem member_prov {fr : Frame S} {d : Nat} {k : Def S K → Frame S → Analysis S}
    (hk : ∀ dd, fr.inst.def_ = d → P.defs[d]? = some dd → OutP σ M (k dd (instFrame fr.inst dd)).outcome) :
    OutP σ M (member P fr d k).outcome := by
  unfold member
  split
  · rename_i hdef
    split
    · rename_i dd hdd
      exact hk dd hdef.symm hdd
    · trivial
  · trivial

theorem listOp_prov (hev : EvP σ M ev) {fr : Frame S} {l : Term S} {b : Nat}
    {k : List (Lazy S) → List (Frame S) → Analysis S} (hfr : FrameP σ M fr) (hl : TermIn M l)
    (hk : ∀ es name, (∀ e ∈ es, LazyP σ M e) → OutP σ M (k es (elementFrames fr name b es)).outcome) :
    OutP σ M (listOp P ev fr l b k).outcome := by
  unfold listOp
  apply dependent_prov (hev _ _ hfr hl)
  intro v hv
  have ho := hev _ _ hfr hl
  rw [hv] at ho
  cases v with
  | list es =>
    simp only []
    split
    · rename_i name _
      cases ho with
      | list hes => exact hk es name hes
    · trivial
  | _ => trivial

theorem selectA_prov (hev : EvP σ M ev) {fr : Frame S} {instant : S} (hfr : FrameP σ M fr) :
    ∀ (cands : List (Option S × Term S)) (chosen : Option (Term S)),
      (∀ p ∈ cands, TermIn M p.2) → (∀ t, chosen = some t → TermIn M t) →
      OutP σ M (selectA pr C ev fr instant cands chosen).outcome := by
  intro cands
  induction cands with
  | nil =>
    intro chosen _ hc
    cases chosen with
    | some t => exact hev _ _ hfr (hc t rfl)
    | none => trivial
  | cons p cands ih =>
    intro chosen hcs hc
    obtain ⟨start, t⟩ := p
    have ht := hcs _ List.mem_cons_self
    have hrest := fun q hq => hcs q (List.mem_cons_of_mem _ hq)
    cases start with
    | none => exact ih (some t) hrest (fun t' h => by cases h; exact ht)
    | some st =>
      simp only [selectA]
      split
      · exact ih chosen hrest hc
      · exact ih (some t) hrest (fun t' h => by cases h; exact ht)
      · trivial

theorem choose_fold_prov (E : Term S → Analysis S) :
    ∀ (bs : List (Term S × Term S)) (acc : Analysis S), OutP σ M acc.outcome →
      (∀ p ∈ bs, OutP σ M (E p.1).outcome ∧ OutP σ M (E p.2).outcome) →
      OutP σ M (bs.foldl (fun acc (cb : Term S × Term S) => chooseA (E cb.1) (E cb.2) acc) acc).outcome := by
  intro bs
  induction bs with
  | nil => intro acc h _; exact h
  | cons p bs ih =>
    intro acc hacc h
    simp only [List.foldl_cons]
    have hp := h p List.mem_cons_self
    exact ih _ (chooseA_prov hp.1 hp.2 hacc) (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- `step` keeps outcomes justified. -/
theorem step_prov (hflat : PrimFlat pr) (hP : ProgIn M P) (hev : EvP σ M ev) :
    EvP σ M (step P pr C σ ev) := by
  intro fr t hfr ht
  have sub : ∀ {t' : Term S}, (∀ m ∈ t'.msgs, m ∈ t.msgs) → OutP σ M (ev fr t').outcome :=
    fun h => hev _ _ hfr (fun m hm => ht m (h m hm))
  cases t with
  | lit l =>
    cases l with
    | bool b => exact ValP.bool
    | scalar s => exact ValP.scalar
  | veto m => exact ht m (List.mem_singleton_self m)
  | param d i =>
    simp only [step]
    apply member_prov
    intro dd _ hdd
    split
    · rename_i pd hpd
      exact paramA_prov hev hP (instFrame_P hP hfr.inst hdd) hdd hpd
    · trivial
  | result d i =>
    simp only [step]
    apply member_prov
    intro dd _ hdd
    split
    · rename_i r hr
      exact hev _ _ (instFrame_P hP hfr.inst hdd) (hP.results d dd i r hdd hr)
    · trivial
  | rows d i =>
    simp only [step]
    apply member_prov
    intro dd _ hdd
    split
    · rename_i pd hpd
      split
      · exact rowsA_prov hev hP (instFrame_P hP hfr.inst hdd) hdd hpd
      · trivial
    · trivial
  | bound b =>
    simp only [step]
    split
    · rename_i e he
      have hm := lookup_mem he
      exact force_prov hP hev (hfr.binders b e (List.mem_reverse.1 hm))
    · trivial
  | implicit g =>
    simp only [step]
    split
    · rename_i e he
      exact force_prov hP hev (hfr.env g e (lookup_mem he))
    · trivial
  | project r f =>
    simp only [step]
    have ho0 := sub (t' := r) (fun m hm => hm)
    apply dependent_prov ho0
    intro v hv
    have ho := ho0
    rw [hv] at ho
    cases v with
    | inst i =>
      cases ho with
      | inst hi =>
        simp only []
        split
        · rename_i dd hdd
          split
          · rename_i ft hft
            refine hev _ _ (instFrame_P hP hi hdd) ?_
            have := fieldTerm_size hft
            unfold fieldTerm at hft
            split at hft
            · cases hft; intro m hm; simp [Term.msgs] at hm
            · split at hft
              · cases hft; intro m hm; simp [Term.msgs] at hm
              · cases hft
          · trivial
        · trivial
    | _ => trivial
  | apply d name args provides =>
    simp only [step]
    refine ValP.inst (InstP.mk ?_ ?_)
    · intro j e hm
      obtain ⟨⟨j', t'⟩, hm', heq⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact LazyP.eval hfr (fun m hm => ht m (by
        simp only [Term.msgs]; exact List.mem_append_left _ (msgsN_sub hm' m hm)))
    · intro g e hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨⟨g', t'⟩, hm', heq⟩ := List.mem_map.1 hm
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact LazyP.eval hfr (fun m hm => ht m (by
          simp only [Term.msgs]; exact List.mem_append_right _ (msgsN_sub hm' m hm)))
      · exact hfr.env g e hm
  | select key cands =>
    simp only [step]
    apply dependent_prov (sub (t' := key)
      (fun m hm => by simp only [Term.msgs]; exact List.mem_append_left _ hm))
    intro v _
    cases v with
    | scalar instant =>
      exact selectA_prov hev hfr cands none
        (fun p hp m hm => ht m (by
          simp only [Term.msgs]; exact List.mem_append_right _ (msgsO_sub hp m hm)))
        (by simp)
    | _ => trivial
  | op o ts =>
    simp only [step]
    apply strict_prov
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact sub (fun m hm => by simp only [Term.msgs]; exact msgsL_sub hx m hm)
    · intro vs _
      exact primOutcome_prov hflat
  | and ts =>
    simp only [step]
    apply junction_prov
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact sub (fun m hm => by simp only [Term.msgs]; exact msgsL_sub hx m hm)
  | or ts =>
    simp only [step]
    apply junction_prov
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact sub (fun m hm => by simp only [Term.msgs]; exact msgsL_sub hx m hm)
  | choose d bs =>
    simp only [step]
    have hd : OutP σ M (ev fr d).outcome :=
      sub (fun m hm => by simp only [Term.msgs]; exact List.mem_append_left _ hm)
    have hbs : ∀ p ∈ bs, OutP σ M (ev fr p.1).outcome ∧ OutP σ M (ev fr p.2).outcome := by
      intro p hp
      exact ⟨sub (fun m hm => by
          simp only [Term.msgs]; exact List.mem_append_right _ ((msgsT_sub hp).1 m hm)),
        sub (fun m hm => by
          simp only [Term.msgs]; exact List.mem_append_right _ ((msgsT_sub hp).2 m hm))⟩
    exact choose_fold_prov (ev fr) bs (ev fr d) hd hbs
  | isVeto t' => exact ValP.bool
  | listLit ts =>
    simp only [step]
    refine ValP.list ?_
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact LazyP.eval hfr (fun m hm => ht m (by simp only [Term.msgs]; exact msgsL_sub hx m hm))
  | emptyList => exact ValP.list (by simp)
  | map l b body =>
    simp only [step]
    apply listOp_prov hev hfr (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_left _ hm))
    intro es name hes
    refine ValP.list ?_
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    exact LazyP.eval (elementFrames_P hfr hes f hf)
      (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_right _ hm))
  | fold k l b body zero =>
    simp only [step]
    apply listOp_prov hev hfr (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_left _ hm))
    intro es name hes
    have hbody : ∀ f ∈ elementFrames fr name b es, OutP σ M (ev f body).outcome :=
      fun f hf => hev _ _ (elementFrames_P hfr hes f hf)
        (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_right _ hm))
    cases k with
    | count => exact ValP.scalar
    | any =>
      apply junction_prov
      intro a ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      exact hbody f hf
    | all =>
      apply junction_prov
      intro a ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      exact hbody f hf
    | _ =>
      apply strict_prov
      · intro a ha
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
        exact hbody f hf
      · intro vs hvs
        exact accumulate_prov hflat _ zero vs hvs
  | filter l b body =>
    simp only [step]
    apply listOp_prov hev hfr (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_left _ hm))
    intro es name hes
    apply strict_prov
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      exact hev _ _ (elementFrames_P hfr hes f hf)
        (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_right _ hm))
    · intro keep _
      refine ValP.list ?_
      intro x hx
      obtain ⟨⟨e, kv⟩, hp, hf⟩ := List.mem_filterMap.1 hx
      have hex : e = x := by
        simp only at hf
        split at hf
        · cases hf; rfl
        · cases hf
      subst hex
      exact hes _ (List.of_mem_zip hp).1
  | sort l b body desc =>
    simp only [step]
    apply listOp_prov hev hfr (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_left _ hm))
    intro es name hes
    apply strict_prov
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      exact hev _ _ (elementFrames_P hfr hes f hf)
        (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_right _ hm))
    · intro keys _
      unfold sortOutcome
      dsimp only
      split
      · refine ValP.list ?_
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact hes _ (List.of_mem_zip (List.mem_mergeSort.1 hp)).1
      · trivial
  | find l b body =>
    simp only [step]
    apply listOp_prov hev hfr (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_left _ hm))
    intro es name hes
    apply findA_prov
    intro p hp
    obtain ⟨⟨e, f⟩, hp', rfl⟩ := List.mem_map.1 hp
    have hz := List.of_mem_zip hp'
    exact ⟨hev _ _ (elementFrames_P hfr hes f hz.2)
        (fun m hm => ht m (by simp only [Term.msgs]; exact List.mem_append_right _ hm)),
      force_prov hP hev (hes e hz.1)⟩
  | first l =>
    simp only [step]
    have ho0 := sub (t' := l) (fun m hm => hm)
    apply dependent_prov ho0
    intro v hv
    have ho := ho0
    rw [hv] at ho
    cases v with
    | list es =>
      cases es with
      | cons e _ =>
        cases ho with
        | list hes => exact force_prov hP hev (hes e List.mem_cons_self)
      | nil => trivial
    | _ => trivial
  | last l =>
    simp only [step]
    have ho0 := sub (t' := l) (fun m hm => hm)
    apply dependent_prov ho0
    intro v hv
    have ho := ho0
    rw [hv] at ho
    cases v with
    | list es =>
      simp only []
      split
      · rename_i e he'
        cases ho with
        | list hes => exact force_prov hP hev (hes e (List.mem_of_getLast? he'))
      · trivial
    | _ => trivial
  | top l c =>
    simp only [step]
    have h1 := sub (t' := l) (fun m hm => by simp only [Term.msgs]; exact List.mem_append_left _ hm)
    have h2 := sub (t' := c) (fun m hm => by simp only [Term.msgs]; exact List.mem_append_right _ hm)
    apply strict_prov (as := [ev fr l, ev fr c])
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h1
      · exact h2
    · intro vs hvs
      simp only [topOutcome]
      split
      · rename_i es c'
        split
        · have := hvs _ List.mem_cons_self
          cases this with
          | list hes => exact ValP.list (fun e he => hes e (List.mem_of_mem_take he))
        · trivial
      · trivial
  | append l r =>
    simp only [step]
    have h1 := sub (t' := l) (fun m hm => by simp only [Term.msgs]; exact List.mem_append_left _ hm)
    have h2 := sub (t' := r) (fun m hm => by simp only [Term.msgs]; exact List.mem_append_right _ hm)
    apply strict_prov (as := [ev fr l, ev fr r])
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h1
      · exact h2
    · intro vs hvs
      simp only [appendOutcome]
      split
      · rename_i a b'
        have ha := hvs _ List.mem_cons_self
        have hb := hvs _ (List.mem_cons_of_mem _ List.mem_cons_self)
        cases ha with
        | list hes1 =>
          cases hb with
          | list hes2 =>
            refine ValP.list ?_
            intro e he
            rcases List.mem_append.1 he with he | he
            · exact hes1 e he
            · exact hes2 e he
      · trivial
  | measLit n F u own owner =>
    simp only [step]
    unfold ownerA
    split
    · exact sizedA_prov hP hev (fun i h => by cases h)
    · exact sizedA_prov hP hev (fun i h => by obtain rfl := Option.some_inj.1 h; exact hfr.inst)
    · split
      · rename_i t
        have hot : TermIn M t := fun m hm => ht m (by simp only [Term.msgs, Term.msgsP]; exact hm)
        apply dependent_prov (hev _ _ hfr hot)
        intro v hv
        have ho := hev _ _ hfr hot
        rw [hv] at ho
        cases v with
        | inst i' =>
          cases ho with
          | inst hi' => exact sizedA_prov hP hev (fun x h => by obtain rfl := Option.some_inj.1 h; exact hi')
        | _ => trivial
      · trivial
    · trivial
  | conv e F u toNum =>
    simp only [step]
    have ho0 := sub (t' := e) (fun m hm => hm)
    apply dependent_prov ho0
    intro v hv
    have ho := ho0
    rw [hv] at ho
    exact convA_prov hP hev ho
  | mop o ts res owner =>
    simp only [step]
    have hts : ∀ a ∈ ts.map (ev fr), OutP σ M a.outcome := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact sub (fun m hm => by simp only [Term.msgs]; exact List.mem_append_left _ (msgsL_sub hx m hm))
    have hvals : ∀ w, (∀ i, w = some i → InstP σ M i) →
        OutP σ M (strict (ts.map (ev fr)) (mopOutcome pr o res w)).outcome := by
      intro w hw
      apply strict_prov hts
      intro vs hvs
      exact mopOutcome_prov hflat hvs hw
    split
    · unfold ownerA
      split
      · exact hvals none (fun i h => by cases h)
      · exact hvals (some fr.inst) (fun i h => by obtain rfl := Option.some_inj.1 h; exact hfr.inst)
      · split
        · rename_i t
          have hot : TermIn M t := fun m hm => ht m (by
            simp only [Term.msgs, Term.msgsP]; exact List.mem_append_right _ hm)
          apply dependent_prov (hev _ _ hfr hot)
          intro v hv
          have ho := hev _ _ hfr hot
          rw [hv] at ho
          cases v with
          | inst i' =>
            cases ho with
            | inst hi' => exact hvals (some i') (fun x h => by obtain rfl := Option.some_inj.1 h; exact hi')
          | _ => trivial
        · trivial
      · trivial
    · exact hvals none (fun i h => by cases h)
  | mfold k l b body res zero =>
    simp only [step]
    apply listOp_prov hev hfr (fun m hm => ht m (by
      simp only [Term.msgs]; exact List.mem_append_left _ (List.mem_append_left _ hm)))
    intro es name hes
    cases es with
    | nil =>
      cases zero with
      | none => cases k <;> trivial
      | some z =>
        cases k
        case sum => exact hev _ _ hfr (fun m hm => ht m (by
          simp only [Term.msgs, Term.msgsP]; exact List.mem_append_right _ hm))
        all_goals trivial
    | cons e es =>
      apply strict_prov
      · intro a ha
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
        exact hev _ _ (elementFrames_P hfr hes f hf) (fun m hm => ht m (by
          simp only [Term.msgs]; exact List.mem_append_left _ (List.mem_append_right _ hm)))
      · intro vs hvs
        exact mfoldOutcome_prov hvs

end Step

/-! ## Theorem 4 -/

section Main

variable (P : Program S K) (pr : Prim S K) (C : Ctx S)

/-- Veto provenance (theorem 4 of `CORE.md`): for primitives that return booleans and
scalars, every term whose messages are among the program's, evaluated in a justified frame
under every request and every fuel, has a justified outcome: a missing key is unprovided,
an invalid or bad key is provided, a user message is a message of the program. -/
theorem veto_provenance (hflat : PrimFlat pr) (σ : Request S) {M : List (Option String)}
    (hP : ProgIn M P) : ∀ n fr t, FrameP σ M fr → TermIn M t → OutP σ M (eval P pr C σ n fr t).outcome := by
  intro n
  induction n with
  | zero => intro fr t _ _; trivial
  | succ n ih => exact step_prov hflat hP ih

/-- The root's results (`evaluate`) have justified outcomes, with the program's messages. -/
theorem evaluate_provenance (hflat : PrimFlat pr) (σ : Request S) (n : Nat) :
    ∀ rs, evaluate P pr C σ n = some rs → ∀ p ∈ rs, OutP σ (progMsgs P) p.2.outcome := by
  intro rs h p hp
  cases hd : P.defs[C.root]? with
  | none => simp [evaluate, hd] at h
  | some d =>
    simp only [evaluate, hd, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    exact veto_provenance P pr C hflat σ (progIn P) n _ _
      (instFrame_P (progIn P) (rootInst_P (progIn P)) hd) ((progIn P).results C.root d i r hd hi)

end Main

end LemmaCore
