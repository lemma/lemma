import LemmaCore.Eval

/-!
# Theorem 7: stability and intake, for the whole modeled core

Under a request `σ` and an extension `σ'` that adds values for keys `σ` left
unprovided (`Extends`), every term evaluates stably (`Stable`): with no open keys its
outcome does not change, and a veto that asks for nothing stays a veto.

The extension must leave unprovided the keys evaluation read as a default under
`σ` (`DfltOK`): providing a key that has a default may change an outcome, and
`CORE.md` 10.2 gives such a parameter no open keys.

The proof is by induction on the fuel: `step` preserves stability (`step_stable`).
-/

namespace LemmaCore

variable {S K : Type}

def Extends (σ σ' : Request S) : Prop := ∀ k v, σ k = some v → σ' k = some v

/-- The extension leaves every key read as a default unprovided. -/
def DfltOK (σ σ' : Request S) (a : Analysis S) : Prop := ∀ k ∈ a.dflt, σ' k = σ k

/-- `a` under the request and `a'` under the extension satisfy theorem 7, when the
extension leaves `a`'s defaulted keys alone. -/
def RelA (σ σ' : Request S) (a a' : Analysis S) : Prop := DfltOK σ σ' a → Stable a a'

def StableEv (σ σ' : Request S) (ev ev' : Frame S → Term S → Analysis S) : Prop :=
  ∀ fr t, RelA σ σ' (ev fr t) (ev' fr t)

section Rel

variable {σ σ' : Request S}

theorem RelA.refl (a : Analysis S) : RelA σ σ' a a := fun _ => Stable.of_eq rfl

theorem RelA.addDflt {a a' : Analysis S} (ds ds' : List Key) (h : RelA σ σ' a a') :
    RelA σ σ' (addDflt a ds) (addDflt a' ds') := fun hd =>
  have s := h (fun k hk => hd k (by simp [LemmaCore.addDflt, hk]))
  ⟨fun ho => s.stable ho, fun hv hk => s.intake hv hk⟩

theorem dfltOK_allDflt {as : List (Analysis S)} (hd : ∀ k ∈ allDflt as, σ' k = σ k) :
    ∀ a ∈ as, DfltOK σ σ' a :=
  fun a ha k hk => hd k (List.mem_flatten.2 ⟨a.dflt, List.mem_map.2 ⟨a, ha, rfl⟩, hk⟩)

theorem strict_rel {α : Type} (xs : List α) (F F' : α → Analysis S)
    (h : ∀ x ∈ xs, RelA σ σ' (F x) (F' x)) (f : List (Value S) → Outcome S) :
    RelA σ σ' (strict (xs.map F) f) (strict (xs.map F') f) := by
  intro hd
  have hall := dfltOK_allDflt (σ := σ) (σ' := σ') hd
  have := strict_stable (xs.map (fun x => (F x, F' x)))
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact h x hx (hall _ (List.mem_map.2 ⟨x, hx, rfl⟩))) f
  simpa [List.map_map, Function.comp_def] using this

theorem junction_rel {α : Type} (absorbing : Bool) (xs : List α) (F F' : α → Analysis S)
    (h : ∀ x ∈ xs, RelA σ σ' (F x) (F' x)) :
    RelA σ σ' (junction absorbing (xs.map F)) (junction absorbing (xs.map F')) := by
  intro hd
  have hall := dfltOK_allDflt (σ := σ) (σ' := σ') hd
  have := junction_stable absorbing (xs.map (fun x => (F x, F' x)))
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact h x hx (hall _ (List.mem_map.2 ⟨x, hx, rfl⟩)))
  simpa [List.map_map, Function.comp_def] using this

theorem dependent_rel {sel sel' : Analysis S} {g g' : Value S → Analysis S}
    (hs : RelA σ σ' sel sel') (hg : ∀ v, sel.outcome = .val v → RelA σ σ' (g v) (g' v)) :
    RelA σ σ' (dependent sel (restOf sel g)) (dependent sel' (restOf sel' g')) := by
  intro hd
  have hd' : ∀ k, k ∈ sel.dflt ++ (restOf sel g).dflt → σ' k = σ k := by
    intro k hk
    exact hd k (by simpa [dependent, mk] using hk)
  apply dependent_stable (hs (fun k hk => hd' k (List.mem_append_left _ hk)))
  intro v hv
  apply hg v hv
  intro k hk
  apply hd' k (List.mem_append_right _ _)
  simp [restOf, hv, hk]

theorem chooseA_dflt (c b d : Analysis S) :
    (chooseA c b d).dflt = c.dflt ++ b.dflt ++ d.dflt := by
  unfold chooseA
  split
  · split <;> simp [mk]
  · simp [mk]

theorem chooseA_rel {c c' b b' d d' : Analysis S} (hc : RelA σ σ' c c') (hb : RelA σ σ' b b')
    (hd : RelA σ σ' d d') : RelA σ σ' (chooseA c b d) (chooseA c' b' d') := by
  intro h
  rw [DfltOK, chooseA_dflt] at h
  exact chooseA_stable (hc fun k hk => h k (by simp [hk])) (hb fun k hk => h k (by simp [hk]))
    (hd fun k hk => h k (by simp [hk]))

theorem isVetoA_rel {a a' : Analysis S} (h : RelA σ σ' a a') : RelA σ σ' (isVetoA a) (isVetoA a') :=
  fun hd => isVetoA_stable (h fun k hk => hd k (by simpa [isVetoA, mk] using hk))

theorem findA_rel {α : Type} (xs : List α) (C C' E E' : α → Analysis S)
    (h : ∀ x ∈ xs, RelA σ σ' (C x) (C' x) ∧ RelA σ σ' (E x) (E' x)) :
    RelA σ σ' (findA (xs.map (fun x => (C x, E x)))) (findA (xs.map (fun x => (C' x, E' x)))) := by
  induction xs with
  | nil => exact RelA.refl _
  | cons x xs ih =>
    simp only [List.map_cons, findA]
    exact chooseA_rel (h x (by simp)).1 (h x (by simp)).2
      (ih fun y hy => h y (by simp [hy]))

/-- `choose` folds its branches from the first, so the last branch is outermost. -/
theorem choose_rel (ev ev' : Frame S → Term S → Analysis S) (hev : StableEv σ σ' ev ev')
    (fr : Frame S) (bs : List (Term S × Term S)) :
    ∀ acc acc', RelA σ σ' acc acc' →
      RelA σ σ' (bs.foldl (fun acc (c, b) => chooseA (ev fr c) (ev fr b) acc) acc)
        (bs.foldl (fun acc (c, b) => chooseA (ev' fr c) (ev' fr b) acc) acc') := by
  induction bs with
  | nil => intro acc acc' h; exact h
  | cons p bs ih =>
    intro acc acc' h
    simp only [List.foldl_cons]
    exact ih _ _ (chooseA_rel (hev _ _) (hev _ _) h)

end Rel

section Step

variable (P : Program S K) (pr : Prim S K) (C : Ctx S) {σ σ' : Request S}
  {ev ev' : Frame S → Term S → Analysis S}

theorem force_rel (hev : StableEv σ σ' ev ev') (e : Lazy S) :
    RelA σ σ' (force P pr C ev e) (force P pr C ev' e) := by
  cases e with
  | ready o => exact RelA.refl _
  | eval fr t => exact hev fr t
  | global t => exact hev _ t

theorem refineA_rel {α : Type} {v v' : Analysis S} (xs : List α) (F F' : α → Analysis S)
    (hv : RelA σ σ' v v') (hb : ∀ x ∈ xs, RelA σ σ' (F x) (F' x)) (key : Option Key)
    (preds : List (Pred S)) :
    RelA σ σ' (refineA pr v (xs.map F) key preds) (refineA pr v' (xs.map F') key preds) := by
  unfold refineA
  split
  · exact RelA.addDflt _ _ hv
  · cases hc : v.outcome with
    | val x =>
      intro hd
      have hall := dfltOK_allDflt (σ := σ) (σ' := σ') hd
      have sv := hv (hall v (by simp))
      cases hc' : v'.outcome with
      | val x' =>
        have := strict_stable ((v, v') :: xs.map (fun x => (F x, F' x)))
          (by
            intro p hp
            simp only [List.mem_cons, List.mem_map] at hp
            rcases hp with rfl | ⟨y, hy, rfl⟩
            · exact sv
            · exact hb y hy (hall _ (by simp; exact Or.inr ⟨y, hy, rfl⟩)))
          (refineOutcome pr key preds)
        simpa [List.map_map, Function.comp_def] using this
      | veto r' =>
        refine ⟨fun ho => ?_, fun _ _ => by simp [LemmaCore.addDflt, hc', Outcome.isVal]⟩
        simp only [strict, mk, strictOpen, hc, Outcome.definitive, Bool.false_eq_true,
          ite_false, List.append_eq_nil_iff] at ho
        have := sv.stable ho.1
        rw [hc, hc'] at this
        cases this
    | veto r =>
      intro hd
      have sv := hv (fun k hk => hd k (by simp [LemmaCore.addDflt, hk]))
      cases hc' : v'.outcome with
      | val x' =>
        -- Under the extension the value exists: then the request's veto was not
        -- settled and asked for keys, and theorem 7 claims nothing.
        refine ⟨fun ho => ?_, fun _ hk => ?_⟩
        · have := sv.stable (by simpa [LemmaCore.addDflt] using ho)
          rw [hc, hc'] at this
          cases this
        · have := sv.intake (by simp [hc, Outcome.isVal]) (by simpa [LemmaCore.addDflt] using hk)
          simp [hc', Outcome.isVal] at this
      | veto r' =>
        refine ⟨fun ho => ?_, fun hv' hk => ?_⟩
        · simp only [LemmaCore.addDflt] at ho ⊢
          rw [sv.stable ho]
        · simp only [LemmaCore.addDflt] at hv' hk ⊢
          exact sv.intake hv' hk

theorem rowsA_rel (hext : Extends σ σ') (hev : StableEv σ σ' ev ev') (fr : Frame S)
    (pd : ParamDecl S K) (rd : Nat) :
    RelA σ σ' (rowsA σ ev fr pd rd) (rowsA σ' ev' fr pd rd) := by
  unfold rowsA
  dsimp only
  cases h : σ (fr.inst.path ++ [pd.name]) with
  | some rv =>
    rw [hext _ _ h]
    cases rv with
    | rows n => exact RelA.refl _
    | value v => exact RelA.refl _
    | measure n u => exact RelA.refl _
    | mrange _ _ _ _ => exact RelA.refl _
  | none =>
    cases hdf : pd.default with
    | some t =>
      intro hd
      have hk : σ' (fr.inst.path ++ [pd.name]) = none :=
        (hd _ (by simp [LemmaCore.addDflt])).trans h
      rw [hk]
      exact RelA.addDflt _ _ (hev _ _) hd
    | none =>
      intro hd
      have hk : σ' (fr.inst.path ++ [pd.name]) = none := (hd _ (by simp [mk])).trans h
      rw [hk]
      exact Stable.of_eq rfl

theorem scaleA_rel (hev : StableEv σ σ' ev ev') (F u : Nat) (w : Option (Inst S)) :
    RelA σ σ' (scaleA P ev F u w) (scaleA P ev' F u w) := by
  unfold scaleA
  repeat' split
  all_goals first | exact RelA.refl _ | exact hev _ _

theorem sizedA_rel (hev : StableEv σ σ' ev ev') (n : S) (F u : Nat) (w : Option (Inst S)) :
    RelA σ σ' (sizedA P pr ev n F u w) (sizedA P pr ev' n F u w) :=
  strict_rel [()] (fun _ => scaleA P ev F u w) (fun _ => scaleA P ev' F u w)
    (fun _ _ => scaleA_rel P hev F u w) _

theorem ownerA_rel (hev : StableEv σ σ' ev ev') (fr : Frame S) (own : OwnKind)
    (owner : Option (Term S)) {k k' : Option (Inst S) → Analysis S}
    (hk : ∀ w, RelA σ σ' (k w) (k' w)) : RelA σ σ' (ownerA ev fr own owner k) (ownerA ev' fr own owner k') := by
  unfold ownerA
  split
  · exact hk _
  · exact hk _
  · split
    · apply dependent_rel (hev _ _)
      intro v _
      cases v with
      | inst i => exact hk _
      | _ => exact RelA.refl _
    · exact RelA.refl _
  · exact RelA.refl _

theorem convA_rel (hev : StableEv σ σ' ev ev') (v : Value S) (F u : Nat) (toNum : Bool) :
    RelA σ σ' (convA P pr ev v F u toNum) (convA P pr ev' v F u toNum) := by
  unfold convA
  split
  · split
    · exact strict_rel [()] (fun _ => scaleA P ev _ u _) (fun _ => scaleA P ev' _ u _)
        (fun _ _ => scaleA_rel P hev _ u _) _
    · exact RelA.refl _
  · exact RelA.refl _

theorem rangeA_rel {lo lo' hi hi' : Analysis S} (hlo : RelA σ σ' lo lo') (hhi : RelA σ σ' hi hi') :
    RelA σ σ' (rangeA pr lo hi) (rangeA pr lo' hi') :=
  strict_rel [(lo, lo'), (hi, hi')] Prod.fst Prod.snd (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlo
    · exact hhi) _

theorem argA_rel (hev : StableEv σ σ' ev ev') (fr : Frame S) (e : Lazy S) :
    RelA σ σ' (argA P pr C ev fr e) (argA P pr C ev' fr e) := by
  unfold argA
  split
  · exact sizedA_rel P pr hev _ _ _ _
  · exact rangeA_rel pr (sizedA_rel P pr hev _ _ _ _) (sizedA_rel P pr hev _ _ _ _)
  · exact force_rel P pr C hev _

theorem reqOwnerA_rel (hev : StableEv σ σ' ev ev') (fr : Frame S) (pd : ParamDecl S K)
    (fam : Family S) {k k' : Option (Inst S) → Analysis S} (hk : ∀ w, RelA σ σ' (k w) (k' w)) :
    RelA σ σ' (reqOwnerA ev fr pd fam k) (reqOwnerA ev' fr pd fam k') := by
  unfold reqOwnerA
  split
  · apply dependent_rel (hev _ _)
    intro v _
    cases v with
    | inst i => exact hk _
    | _ => exact RelA.refl _
  · exact hk _

theorem reqMeasA_rel (hev : StableEv σ σ' ev ev') (fr : Frame S) (pd : ParamDecl S K) (n : S)
    (u : Nat) (key : Key) : RelA σ σ' (reqMeasA P pr ev fr pd n u key) (reqMeasA P pr ev' fr pd n u key) := by
  unfold reqMeasA
  split
  · split
    · split
      · exact reqOwnerA_rel hev fr pd _ (fun w => sizedA_rel P pr hev _ _ _ _)
      · exact RelA.refl _
    · exact RelA.refl _
  · exact RelA.refl _

theorem reqMRangeA_rel (hev : StableEv σ σ' ev ev') (fr : Frame S) (pd : ParamDecl S K)
    (nlo : S) (ulo : Nat) (nhi : S) (uhi : Nat) (key : Key) :
    RelA σ σ' (reqMRangeA P pr ev fr pd nlo ulo nhi uhi key)
      (reqMRangeA P pr ev' fr pd nlo ulo nhi uhi key) := by
  unfold reqMRangeA
  split
  · split
    · split
      · exact reqOwnerA_rel hev fr pd _ (fun w =>
          rangeA_rel pr (sizedA_rel P pr hev _ _ _ _) (sizedA_rel P pr hev _ _ _ _))
      · exact RelA.refl _
    · exact RelA.refl _
  · exact RelA.refl _

theorem paramA_rel (hext : Extends σ σ') (hev : StableEv σ σ' ev ev') (fr : Frame S)
    (pd : ParamDecl S K) (i : Nat) :
    RelA σ σ' (paramA P pr C σ ev fr pd i) (paramA P pr C σ' ev' fr pd i) := by
  have hb : ∀ x ∈ (pd.preds.map predBounds).flatten, RelA σ σ' (ev fr x) (ev' fr x) :=
    fun x _ => hev fr x
  unfold paramA
  dsimp only
  cases hkind : pd.kind with
  | rows rd => exact rowsA_rel hext hev fr pd rd
  | scalar | list =>
    all_goals
      simp only []
      cases ha : lookup fr.inst.args i with
      | some arg => exact refineA_rel pr _ _ _ (argA_rel P pr C hev fr arg) hb _ _
      | none =>
        cases h : σ (fr.inst.path ++ [pd.name]) with
        | some rv =>
          rw [hext _ _ h]
          cases rv with
          | rows n => exact RelA.refl _
          | value v =>
            simp only []
            split
            · exact refineA_rel pr _ _ _ (RelA.refl _) hb _ _
            · exact RelA.refl _
          | measure n u => exact refineA_rel pr _ _ _ (reqMeasA_rel P pr hev fr pd n u _) hb _ _
          | mrange nlo ulo nhi uhi =>
            exact refineA_rel pr _ _ _ (reqMRangeA_rel P pr hev fr pd nlo ulo nhi uhi _) hb _ _
        | none =>
          cases hdf : pd.default with
          | some t =>
            intro hd
            have hk : σ' (fr.inst.path ++ [pd.name]) = none :=
              (hd _ (by simp [LemmaCore.addDflt])).trans h
            rw [hk]
            exact RelA.addDflt _ _ (refineA_rel pr _ _ _ (hev fr t) hb _ _) hd
          | none =>
            first
            | exact fun _ => Stable.missing (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            | (intro hd
               rw [(hd _ (List.mem_singleton_self _)).trans h]
               exact Stable.of_eq rfl)

theorem selectA_rel (hev : StableEv σ σ' ev ev') (fr : Frame S) (instant : S)
    (cands : List (Option S × Term S)) :
    ∀ chosen, RelA σ σ' (selectA pr C ev fr instant cands chosen)
      (selectA pr C ev' fr instant cands chosen) := by
  induction cands with
  | nil =>
    intro chosen
    cases chosen with
    | some t => exact hev fr t
    | none => exact RelA.refl _
  | cons c cands ih =>
    intro chosen
    obtain ⟨start, t⟩ := c
    cases start with
    | none => exact ih _
    | some st =>
      simp only [selectA]
      cases pr.compare (.scalar (pr.place st C.zone)) (.scalar instant) with
      | some o => cases o <;> exact ih _
      | none => exact RelA.refl _

theorem listOp_rel (hev : StableEv σ σ' ev ev') (fr : Frame S) (l : Term S) (b : Nat)
    {k k' : List (Lazy S) → List (Frame S) → Analysis S}
    (hk : ∀ es frs, RelA σ σ' (k es frs) (k' es frs)) :
    RelA σ σ' (listOp P ev fr l b k) (listOp P ev' fr l b k') := by
  unfold listOp
  apply dependent_rel (hev fr l)
  intro v _
  cases v with
  | list es =>
    simp only []
    cases P.binders[b]? with
    | some name => exact hk _ _
    | none => exact RelA.refl _
  | _ => exact RelA.refl _

theorem member_rel (fr : Frame S) (d : Nat) {k k' : Def S K → Frame S → Analysis S}
    (hk : ∀ dd ifr, RelA σ σ' (k dd ifr) (k' dd ifr)) :
    RelA σ σ' (member P fr d k) (member P fr d k') := by
  unfold member
  split
  · cases P.defs[d]? with
    | some dd => exact hk _ _
    | none => exact RelA.refl _
  · exact RelA.refl _

theorem step_stable (hext : Extends σ σ') (hev : StableEv σ σ' ev ev') :
    StableEv σ σ' (step P pr C σ ev) (step P pr C σ' ev') := by
  intro fr t
  cases t with
  | lit l =>
    cases l with
    | bool b => exact RelA.refl _
    | scalar s => exact RelA.refl _
  | veto m => exact RelA.refl _
  | param d i =>
    simp only [step]
    apply member_rel
    intro dd ifr
    cases dd.params[i]? with
    | some pd => exact paramA_rel P pr C hext hev ifr pd i
    | none => exact RelA.refl _
  | result d i =>
    simp only [step]
    apply member_rel
    intro dd ifr
    cases dd.results[i]? with
    | some r => exact hev _ _
    | none => exact RelA.refl _
  | rows d i =>
    simp only [step]
    apply member_rel
    intro dd ifr
    cases dd.params[i]? with
    | some pd =>
      simp only []
      cases pd.kind with
      | rows rd => exact rowsA_rel hext hev ifr pd rd
      | _ => exact RelA.refl _
    | none => exact RelA.refl _
  | bound b =>
    simp only [step]
    cases lookup fr.binders.reverse b with
    | some e => exact force_rel P pr C hev e
    | none => exact RelA.refl _
  | implicit g =>
    simp only [step]
    cases lookup fr.env g with
    | some e => exact force_rel P pr C hev e
    | none => exact RelA.refl _
  | project r field =>
    simp only [step]
    apply dependent_rel (hev fr r)
    intro v _
    cases v with
    | inst i =>
      simp only []
      cases P.defs[i.def_]? with
      | some dd =>
        simp only []
        cases fieldTerm dd field i.def_ with
        | some ft => exact hev _ _
        | none => exact RelA.refl _
      | none => exact RelA.refl _
    | _ => exact RelA.refl _
  | apply d name args provides => exact RelA.refl _
  | select key cands =>
    simp only [step]
    apply dependent_rel (hev fr key)
    intro v _
    cases v with
    | scalar instant => exact selectA_rel pr C hev fr instant cands none
    | _ => exact RelA.refl _
  | op o ts => exact strict_rel ts (ev fr) (ev' fr) (fun t _ => hev fr t) _
  | and ts => exact junction_rel false ts (ev fr) (ev' fr) (fun t _ => hev fr t)
  | or ts => exact junction_rel true ts (ev fr) (ev' fr) (fun t _ => hev fr t)
  | choose d bs => exact choose_rel ev ev' hev fr bs _ _ (hev fr d)
  | isVeto t => exact isVetoA_rel (hev fr t)
  | listLit ts => exact RelA.refl _
  | emptyList => exact RelA.refl _
  | map l b body =>
    exact listOp_rel P hev fr l b (fun _ _ => RelA.refl _)
  | fold k l b body zero =>
    simp only [step]
    apply listOp_rel P hev fr l b
    intro es frs
    cases k with
    | count => exact RelA.refl _
    | any => exact junction_rel true frs (ev · body) (ev' · body) (fun f _ => hev f body)
    | all => exact junction_rel false frs (ev · body) (ev' · body) (fun f _ => hev f body)
    | _ => exact strict_rel frs (ev · body) (ev' · body) (fun f _ => hev f body) _
  | filter l b body =>
    exact listOp_rel P hev fr l b
      (fun es frs => strict_rel frs (ev · body) (ev' · body) (fun f _ => hev f body) _)
  | sort l b body desc =>
    exact listOp_rel P hev fr l b
      (fun es frs => strict_rel frs (ev · body) (ev' · body) (fun f _ => hev f body) _)
  | find l b body =>
    exact listOp_rel P hev fr l b (fun es frs =>
      findA_rel (es.zip frs) (fun p => ev p.2 body) (fun p => ev' p.2 body)
        (fun p => force P pr C ev p.1) (fun p => force P pr C ev' p.1)
        (fun p _ => ⟨hev _ _, force_rel P pr C hev _⟩))
  | first l =>
    simp only [step]
    apply dependent_rel (hev fr l)
    intro v _
    cases v with
    | list es =>
      cases es with
      | cons e _ => exact force_rel P pr C hev e
      | nil => exact RelA.refl _
    | _ => exact RelA.refl _
  | last l =>
    simp only [step]
    apply dependent_rel (hev fr l)
    intro v _
    cases v with
    | list es =>
      simp only []
      cases es.getLast? with
      | some e => exact force_rel P pr C hev e
      | none => exact RelA.refl _
    | _ => exact RelA.refl _
  | top l c => exact strict_rel [l, c] (ev fr) (ev' fr) (fun t _ => hev fr t) _
  | append l r => exact strict_rel [l, r] (ev fr) (ev' fr) (fun t _ => hev fr t) _
  | measLit n F u own owner =>
    exact ownerA_rel hev fr own owner (fun w => sizedA_rel P pr hev n F u w)
  | conv e F u toNum =>
    simp only [step]
    apply dependent_rel (hev fr e)
    intro v _
    exact convA_rel P pr hev v F u toNum
  | mop o ts res owner =>
    simp only [step]
    split
    · exact ownerA_rel hev fr _ owner (fun w => strict_rel ts (ev fr) (ev' fr) (fun t _ => hev fr t) _)
    · exact strict_rel ts (ev fr) (ev' fr) (fun t _ => hev fr t) _
  | mfold k l b body res zero =>
    simp only [step]
    apply listOp_rel P hev fr l b
    intro es frs
    split
    · exact hev _ _
    · exact RelA.refl _
    · exact RelA.refl _
    · exact strict_rel frs (ev · body) (ev' · body) (fun f _ => hev f body) _

end Step

/-! ## Theorem 7 -/

section Main

variable (P : Program S K) (pr : Prim S K) (C : Ctx S) {σ σ' : Request S}

theorem eval_stable (hext : Extends σ σ') :
    ∀ n, StableEv σ σ' (eval P pr C σ n) (eval P pr C σ' n) := by
  intro n
  induction n with
  | zero => exact fun _ _ => RelA.refl _
  | succ n ih => exact step_stable P pr C hext ih

/-- Stability: a term with no open keys keeps its outcome under every extension that
leaves its defaulted keys unprovided. -/
theorem stability (hext : Extends σ σ') (n : Nat) (fr : Frame S) (t : Term S)
    (hd : DfltOK σ σ' (eval P pr C σ n fr t)) (h : (eval P pr C σ n fr t).opn = []) :
    (eval P pr C σ' n fr t).outcome = (eval P pr C σ n fr t).outcome :=
  (eval_stable P pr C hext n fr t hd).stable h

/-- Intake: a vetoed term that asks for no keys stays vetoed under every such extension. -/
theorem intake (hext : Extends σ σ') (n : Nat) (fr : Frame S) (t : Term S)
    (hd : DfltOK σ σ' (eval P pr C σ n fr t))
    (hv : (eval P pr C σ n fr t).outcome.isVal = false) (h : (eval P pr C σ n fr t).ask = []) :
    (eval P pr C σ' n fr t).outcome.isVal = false :=
  (eval_stable P pr C hext n fr t hd).intake hv h

end Main

end LemmaCore
