import LemmaCore.Eval

/-!
# Invariants of a single evaluation

`ask_sub_opn`: the asked keys of every term are among its open keys (`CORE.md` 10.3),
which `Analysis::new` in `core/src/value.rs` asserts.
-/

namespace LemmaCore

variable {S K : Type}

/-- The asked keys are among the open keys. -/
def SubA (a : Analysis S) : Prop := ∀ k ∈ a.ask, k ∈ a.opn

def SubEv (ev : Frame S → Term S → Analysis S) : Prop := ∀ fr t, SubA (ev fr t)

theorem mk_sub {o : Outcome S} {opn ask dflt : List Key}
    (h : o.isVal = false → ∀ k ∈ ask, k ∈ opn) : SubA (mk o opn ask dflt) := by
  intro k hk
  simp only [mk] at hk ⊢
  cases hv : o.isVal
  · exact h hv k (by simpa [hv] using hk)
  · simp [hv] at hk

theorem settled_sub (v : Value S) : SubA (settled v) := mk_sub (fun _ _ hk => by simp at hk)

theorem bugA_sub : SubA (bugA : Analysis S) := mk_sub (fun _ _ hk => by simp at hk)

theorem badRequestA_sub (key : Key) : SubA (badRequestA key : Analysis S) :=
  mk_sub (fun _ _ hk => by simp at hk)

theorem addDflt_sub {a : Analysis S} (ds : List Key) (h : SubA a) : SubA (addDflt a ds) := h

theorem askOrOpen_sub {a : Analysis S} (h : SubA a) : ∀ k ∈ a.askOrOpen, k ∈ a.opn := by
  intro k hk
  unfold Analysis.askOrOpen at hk
  split at hk
  · exact hk
  · exact h k hk

theorem strictOpen_eq_allOpn (as : List (Analysis S))
    (h : as.any Analysis.settledDefinitive = false) : strictOpen as = allOpn as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [strictOpen, allOpn, List.map_cons, List.flatten_cons]
    by_cases hd : a.outcome.definitive = true
    · have : a.opn ≠ [] := by
        intro hz
        simp [Analysis.settledDefinitive, hd, hz] at h
      simp [hd, this]
    · simp only [hd, Bool.false_eq_true, ite_false]
      rw [ih h.2]
      rfl

theorem strict_sub (as : List (Analysis S)) (h : ∀ a ∈ as, SubA a)
    (f : List (Value S) → Outcome S) : SubA (strict as f) := by
  apply mk_sub
  intro _ k hk
  unfold strictAsk at hk
  split at hk
  · simp at hk
  · rename_i hn
    rw [strictOpen_eq_allOpn as (by simpa using hn)]
    obtain ⟨l, hl, hkl⟩ := List.mem_flatten.1 hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    exact List.mem_flatten.2 ⟨a.opn, List.mem_map.2 ⟨a, ha, rfl⟩, askOrOpen_sub (h a ha) k hkl⟩

theorem dependent_sub {sel : Analysis S} {g : Value S → Analysis S} (hs : SubA sel)
    (hg : ∀ v, sel.outcome = .val v → SubA (g v)) : SubA (dependent sel (restOf sel g)) := by
  apply mk_sub
  intro _ k hk
  cases hc : sel.outcome with
  | val v =>
    simp only [hc, Outcome.isVal, ite_true, List.mem_append] at hk
    have hr : restOf sel g = g v := by simp [restOf, hc]
    rw [hr] at hk ⊢
    rcases hk with hk | hk
    · exact List.mem_append_left _ hk
    · exact List.mem_append_right _ (hg v hc k hk)
  | veto r =>
    simp only [hc, Outcome.isVal, Bool.false_eq_true, ite_false] at hk
    exact List.mem_append_left _ (hs k hk)

theorem junction_sub (absorbing : Bool) (as : List (Analysis S)) : SubA (junction absorbing as) :=
  mk_sub (fun _ _ hk => hk)

theorem chooseA_sub {c b d : Analysis S} (hb : SubA b) (hd : SubA d) : SubA (chooseA c b d) := by
  unfold chooseA
  split
  · split
    · exact hb
    · exact hd
    · exact mk_sub (fun _ _ hk => by simp at hk)
    · exact mk_sub (fun _ _ hk => by simp at hk)
  · apply mk_sub
    intro _ k hk
    split at hk
    · simp only [List.mem_append] at hk ⊢
      rcases hk with (hk | hk) | hk
      · exact Or.inl (Or.inl hk)
      · split at hk
        · exact Or.inl (Or.inr (hb k hk))
        · simp at hk
      · split at hk
        · exact Or.inr (hd k hk)
        · simp at hk
    · simp at hk

theorem isVetoA_sub (a : Analysis S) : SubA (isVetoA a) := mk_sub (fun _ _ hk => by simp at hk)

theorem findA_sub (ps : List (Analysis S × Analysis S)) (h : ∀ p ∈ ps, SubA p.2) :
    SubA (findA ps) := by
  induction ps with
  | nil => exact mk_sub (fun _ _ hk => by simp at hk)
  | cons p ps ih =>
    exact chooseA_sub (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

section Step

variable (P : Program S K) (pr : Prim S K) (C : Ctx S) {σ : Request S}
  {ev : Frame S → Term S → Analysis S}

theorem force_sub (hev : SubEv ev) (e : Lazy S) : SubA (force P pr C ev e) := by
  cases e with
  | ready o => exact mk_sub (fun _ _ hk => by simp at hk)
  | eval fr t => exact hev fr t
  | global t => exact hev _ t

theorem refineA_sub {v : Analysis S} {bounds : List (Analysis S)} (hv : SubA v)
    (hb : ∀ a ∈ bounds, SubA a) (key : Option Key) (preds : List (Pred S)) :
    SubA (refineA pr v bounds key preds) := by
  unfold refineA
  split
  · exact addDflt_sub _ hv
  · split
    · exact strict_sub _ (by
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hv
        · exact hb a ha) _
    · exact addDflt_sub _ hv

theorem rowsA_sub (hev : SubEv ev) (fr : Frame S) (pd : ParamDecl S K) (rd : Nat) :
    SubA (rowsA σ ev fr pd rd) := by
  unfold rowsA
  dsimp only
  split
  · exact settled_sub _
  · exact badRequestA_sub _
  · exact badRequestA_sub _
  · exact badRequestA_sub _
  · split
    · exact addDflt_sub _ (hev _ _)
    · exact mk_sub (fun _ _ hk => by simp at hk)

theorem scaleA_sub (hev : SubEv ev) (F u : Nat) (w : Option (Inst S)) :
    SubA (scaleA P ev F u w) := by
  unfold scaleA
  repeat' split
  all_goals first | exact settled_sub _ | exact hev _ _ | exact bugA_sub

theorem sizedA_sub (hev : SubEv ev) (n : S) (F u : Nat) (w : Option (Inst S)) :
    SubA (sizedA P pr ev n F u w) :=
  strict_sub _ (fun a ha => by
    simp only [List.mem_singleton] at ha
    subst ha
    exact scaleA_sub P hev F u w) _

theorem ownerA_sub (hev : SubEv ev) (fr : Frame S) (own : OwnKind) (owner : Option (Term S))
    {k : Option (Inst S) → Analysis S} (hk : ∀ w, SubA (k w)) : SubA (ownerA ev fr own owner k) := by
  unfold ownerA
  split
  · exact hk _
  · exact hk _
  · split
    · apply dependent_sub (hev _ _)
      intro v _
      split
      · exact hk _
      · exact bugA_sub
    · exact bugA_sub
  · exact bugA_sub

theorem convA_sub (hev : SubEv ev) (v : Value S) (F u : Nat) (toNum : Bool) :
    SubA (convA P pr ev v F u toNum) := by
  unfold convA
  split
  · split
    · exact strict_sub _ (fun a ha => by
        simp only [List.mem_singleton] at ha
        subst ha
        exact scaleA_sub P hev _ _ _) _
    · exact bugA_sub
  · exact bugA_sub

theorem rangeA_sub {lo hi : Analysis S} (hlo : SubA lo) (hhi : SubA hi) : SubA (rangeA pr lo hi) :=
  strict_sub _ (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hlo
    · exact hhi) _

theorem argA_sub (hev : SubEv ev) (fr : Frame S) (e : Lazy S) : SubA (argA P pr C ev fr e) := by
  unfold argA
  split
  · exact sizedA_sub P pr hev _ _ _ _
  · exact rangeA_sub pr (sizedA_sub P pr hev _ _ _ _) (sizedA_sub P pr hev _ _ _ _)
  · exact force_sub P pr C hev _

theorem reqOwnerA_sub (hev : SubEv ev) (fr : Frame S) (pd : ParamDecl S K) (fam : Family S)
    {k : Option (Inst S) → Analysis S} (hk : ∀ w, SubA (k w)) : SubA (reqOwnerA ev fr pd fam k) := by
  unfold reqOwnerA
  split
  · apply dependent_sub (hev _ _)
    intro v _
    split
    · exact hk _
    · exact bugA_sub
  · exact hk _

theorem reqMeasA_sub (hev : SubEv ev) (fr : Frame S) (pd : ParamDecl S K) (n : S) (u : Nat)
    (key : Key) : SubA (reqMeasA P pr ev fr pd n u key) := by
  unfold reqMeasA
  split
  · split
    · split
      · exact reqOwnerA_sub hev fr pd _ (fun _ => sizedA_sub P pr hev _ _ _ _)
      · exact badRequestA_sub _
    · exact bugA_sub
  · exact badRequestA_sub _

theorem reqMRangeA_sub (hev : SubEv ev) (fr : Frame S) (pd : ParamDecl S K) (nlo : S) (ulo : Nat)
    (nhi : S) (uhi : Nat) (key : Key) : SubA (reqMRangeA P pr ev fr pd nlo ulo nhi uhi key) := by
  unfold reqMRangeA
  split
  · split
    · split
      · exact reqOwnerA_sub hev fr pd _ (fun _ =>
          rangeA_sub pr (sizedA_sub P pr hev _ _ _ _) (sizedA_sub P pr hev _ _ _ _))
      · exact badRequestA_sub _
    · exact bugA_sub
  · exact badRequestA_sub _

theorem paramA_sub (hev : SubEv ev) (fr : Frame S) (pd : ParamDecl S K) (i : Nat) :
    SubA (paramA P pr C σ ev fr pd i) := by
  have hb : ∀ a ∈ ((pd.preds.map predBounds).flatten).map (ev fr), SubA a := by
    intro a ha
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
    exact hev fr t
  unfold paramA
  dsimp only
  split
  · exact rowsA_sub hev fr pd _
  · split
    · exact refineA_sub pr (argA_sub P pr C hev _ _) hb _ _
    · split
      · split
        · exact refineA_sub pr (settled_sub _) hb _ _
        · exact badRequestA_sub _
      · exact badRequestA_sub _
      · exact refineA_sub pr (reqMeasA_sub P pr hev _ _ _ _ _) hb _ _
      · exact refineA_sub pr (reqMRangeA_sub P pr hev _ _ _ _ _ _ _) hb _ _
      · split
        · exact addDflt_sub _ (refineA_sub pr (hev _ _) hb _ _)
        · exact mk_sub (fun _ _ hk => by simp at hk)
        · exact mk_sub (fun _ _ hk => hk)

theorem selectA_sub (hev : SubEv ev) (fr : Frame S) (instant : S)
    (cands : List (Option S × Term S)) :
    ∀ chosen, SubA (selectA pr C ev fr instant cands chosen) := by
  induction cands with
  | nil =>
    intro chosen
    cases chosen with
    | some t => exact hev fr t
    | none => exact mk_sub (fun _ _ hk => by simp at hk)
  | cons c cands ih =>
    intro chosen
    obtain ⟨start, t⟩ := c
    cases start with
    | none => exact ih _
    | some st =>
      simp only [selectA]
      split
      · exact ih _
      · exact ih _
      · exact mk_sub (fun _ _ hk => by simp at hk)

theorem listOp_sub (hev : SubEv ev) (fr : Frame S) (l : Term S) (b : Nat)
    {k : List (Lazy S) → List (Frame S) → Analysis S} (hk : ∀ es frs, SubA (k es frs)) :
    SubA (listOp P ev fr l b k) := by
  unfold listOp
  apply dependent_sub (hev fr l)
  intro v _
  split
  · split
    · exact hk _ _
    · exact bugA_sub
  · exact bugA_sub

theorem member_sub (fr : Frame S) (d : Nat) {k : Def S K → Frame S → Analysis S}
    (hk : ∀ dd ifr, SubA (k dd ifr)) : SubA (member P fr d k) := by
  unfold member
  split
  · split
    · exact hk _ _
    · exact bugA_sub
  · exact bugA_sub

theorem choose_sub (hev : SubEv ev) (fr : Frame S) (bs : List (Term S × Term S)) :
    ∀ acc, SubA acc → SubA (bs.foldl (fun acc (c, b) => chooseA (ev fr c) (ev fr b) acc) acc) := by
  induction bs with
  | nil => intro acc h; exact h
  | cons p bs ih =>
    intro acc h
    simp only [List.foldl_cons]
    exact ih _ (chooseA_sub (hev _ _) h)

theorem step_sub (hev : SubEv ev) : SubEv (step P pr C σ ev) := by
  have hmap : ∀ (frs : List (Frame S)) (body : Term S), ∀ a ∈ frs.map (ev · body), SubA a := by
    intro frs body a ha
    obtain ⟨f, _, rfl⟩ := List.mem_map.1 ha
    exact hev f body
  intro fr t
  cases t with
  | lit l =>
    cases l with
    | bool b => exact settled_sub _
    | scalar s => exact settled_sub _
  | veto m => exact mk_sub (fun _ _ hk => by simp at hk)
  | param d i =>
    simp only [step]
    apply member_sub
    intro dd ifr
    split
    · exact paramA_sub P pr C hev ifr _ i
    · exact bugA_sub
  | result d i =>
    simp only [step]
    apply member_sub
    intro dd ifr
    split
    · exact hev _ _
    · exact bugA_sub
  | rows d i =>
    simp only [step]
    apply member_sub
    intro dd ifr
    split
    · split
      · exact rowsA_sub hev ifr _ _
      · exact bugA_sub
    · exact bugA_sub
  | bound b =>
    simp only [step]
    split
    · exact force_sub P pr C hev _
    · exact bugA_sub
  | implicit g =>
    simp only [step]
    split
    · exact force_sub P pr C hev _
    · exact bugA_sub
  | project r field =>
    simp only [step]
    apply dependent_sub (hev fr r)
    intro v _
    split
    · split
      · split
        · exact hev _ _
        · exact bugA_sub
      · exact bugA_sub
    · exact bugA_sub
  | apply d name args provides => exact settled_sub _
  | select key cands =>
    simp only [step]
    apply dependent_sub (hev fr key)
    intro v _
    split
    · exact selectA_sub pr C hev fr _ cands none
    · exact bugA_sub
  | op o ts =>
    exact strict_sub _ (fun a ha => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
      exact hev fr t) _
  | and ts => exact junction_sub _ _
  | or ts => exact junction_sub _ _
  | choose d bs => exact choose_sub hev fr bs _ (hev fr d)
  | isVeto t => exact isVetoA_sub _
  | listLit ts => exact settled_sub _
  | emptyList => exact settled_sub _
  | map l b body => exact listOp_sub P hev fr l b (fun _ _ => settled_sub _)
  | fold k l b body zero =>
    simp only [step]
    apply listOp_sub P hev fr l b
    intro es frs
    cases k with
    | count => exact settled_sub _
    | any => exact junction_sub _ _
    | all => exact junction_sub _ _
    | _ => exact strict_sub _ (hmap frs body) _
  | filter l b body => exact listOp_sub P hev fr l b (fun es frs => strict_sub _ (hmap frs body) _)
  | sort l b body desc =>
    exact listOp_sub P hev fr l b (fun es frs => strict_sub _ (hmap frs body) _)
  | find l b body =>
    exact listOp_sub P hev fr l b (fun es frs => findA_sub _ (fun p hp => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
      exact force_sub P pr C hev _))
  | first l =>
    simp only [step]
    apply dependent_sub (hev fr l)
    intro v _
    split
    · exact force_sub P pr C hev _
    · exact mk_sub (fun _ _ hk => by simp at hk)
    · exact bugA_sub
  | last l =>
    simp only [step]
    apply dependent_sub (hev fr l)
    intro v _
    split
    · split
      · exact force_sub P pr C hev _
      · exact mk_sub (fun _ _ hk => by simp at hk)
    · exact bugA_sub
  | top l c =>
    exact strict_sub _ (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hev _ _) _
  | append l r =>
    exact strict_sub _ (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact hev _ _) _
  | measLit n F u own owner =>
    exact ownerA_sub hev fr own owner (fun w => sizedA_sub P pr hev n F u w)
  | conv e F u toNum =>
    simp only [step]
    apply dependent_sub (hev fr e)
    intro v _
    exact convA_sub P pr hev v F u toNum
  | mop o ts res owner =>
    simp only [step]
    have hts : ∀ a ∈ ts.map (ev fr), SubA a := by
      intro a ha
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
      exact hev fr t
    split
    · exact ownerA_sub hev fr _ owner (fun w => strict_sub _ hts _)
    · exact strict_sub _ hts _
  | mfold k l b body res zero =>
    simp only [step]
    apply listOp_sub P hev fr l b
    intro es frs
    split
    · exact hev _ _
    · exact bugA_sub
    · exact mk_sub (fun _ _ hk => by simp at hk)
    · exact strict_sub _ (hmap frs body) _

end Step

/-- The asked keys of every term are among its open keys (`CORE.md` 10.3). -/
theorem ask_sub_opn (P : Program S K) (pr : Prim S K) (C : Ctx S) (σ : Request S) :
    ∀ n fr t, SubA (eval P pr C σ n fr t) := by
  intro n
  induction n with
  | zero => exact fun _ _ => mk_sub (fun _ _ hk => by simp at hk)
  | succ n ih => exact step_sub P pr C ih

end LemmaCore
