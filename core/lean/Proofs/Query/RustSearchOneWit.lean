module

public import Proofs.Query.RustSearchLoopBase
public import Proofs.Query.RustSearchTotalExt
public import Proofs.Query.RustRep
public import Proofs.Steps.WorldSideMemo
public import Proofs.Query.RoomCountReqObjs
public import Proofs.QueryOutcomeProgressShift
public import Proofs.Steps.GrowWalk

/-! sl-run-8, decision A: **the one-`Pass`-witness fact** and **the memo of a node agrees with the
world's outcomes `M0`**.

A supplied value is read by `step_given` (`given.rs`). The places that reading reads are the places
of the walk to an instance at a path (`WalkPlace`: an application, a `given` with no argument whose
rows the request gives, a `given` with no argument, no request value and no fallback) and the sizes
of units (`sizeOf`): `ReadPlace`. At such a place an exact record has at most one witness in the mode
`pass` (`pass_wit_le_one`, `readPlace_wit_le_one`):

- an application has no `present` source (`apply_mayOut`);
- a `given` whose rows the request gives has rigid values and lists only (`rowsGiven_val`), a pending
  `given` too (`pendingGiven_val`), and a size has rigid values only (`sizeOf_val_rigid`), so a `top`
  record there has no parts and one witness, `present`;
- a place with no `present` source has at most one outcome (`pinned_unique`, the premise `PinPresent`),
  and the parts of a record of the Rust hold each value once (`partOuts_nodup_of_repRep`).

So the witness taken at such a place in every node of the search is the one witness `M0 c R ρ`
(`nodeMemo_agrees`), whatever the branch: the memo of every node agrees with `M0` there. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW
open Classical

/-! ## Lists whose members are all equal -/

theorem nodup_length_le_one {α : Type} : ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a = b) →
    l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: _, hn, he => by
    have hab := he a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    subst hab
    simp at hn

theorem forall₂_mem_right_oneWit {α : Type} {R : Nat → α → Prop} :
    ∀ {xs : List Nat} {A : List α}, List.Forall₂ R xs A → ∀ {a : α}, a ∈ A → ∃ i ∈ xs, R i a
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hr, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨i, hi, hr'⟩ := forall₂_mem_right_oneWit hr h
      exact ⟨i, List.mem_cons_of_mem _ hi, hr'⟩

/-- A list related one to one to a list of distinct ids, by a relation injective on the right, is
distinct. -/
theorem nodup_forall₂_inj {α : Type} {R : Nat → α → Prop}
    (hinj : ∀ i j a, R i a → R j a → i = j) :
    ∀ {xs : List Nat} {A : List α}, List.Forall₂ R xs A → xs.Nodup → A.Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _ :: _, _ :: _, .cons hr hrs, hn => by
    rw [List.nodup_cons] at hn ⊢
    refine ⟨fun ha => ?_, nodup_forall₂_inj hinj hrs hn.2⟩
    obtain ⟨i', hi', hr'⟩ := forall₂_mem_right_oneWit hrs ha
    exact hn.1 (hinj _ _ _ hr hr' ▸ hi')

/-- **The values of parts are distinct** when each list of the parts holds a value once, the lists
hold list-like values and the others neither list-like values nor instances. -/
theorem partOuts_nodup_of_nodup {q : AParts} (hI : q.insts.Nodup) (hL : q.lists.Nodup)
    (hO : q.other.Nodup) (hlists : ∀ v ∈ q.lists, v.IsListLike)
    (hother : ∀ v ∈ q.other, ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) : (partOuts q).Nodup := by
  unfold partOuts
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hI.map fun a b h => by simpa using h, hL.map fun a b h => by simpa using h, ?_⟩,
    hO.map fun a b h => by simpa using h, ?_⟩
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map] at hx hy
    obtain ⟨j, -, rfl⟩ := hx
    obtain ⟨v, hv, hve⟩ := hy
    cases hve
    obtain ⟨ts, hts⟩ := hlists _ hv
    simp [Value.asList?] at hts
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_append, List.mem_map] at hx hy
    obtain ⟨v, hv, rfl⟩ := hy
    rcases hx with ⟨j, -, hj⟩ | ⟨v', hv', hv'e⟩
    · cases hj
      exact (hother _ hv).2 j rfl
    · cases hv'e
      exact (hother _ hv).1 (hlists _ hv')

/-- **The values of the parts of an exact record are distinct** when each list of its parts holds
a value once (`RunGiven`). -/
theorem partOuts_nodup_of_rec {w : World} {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a)
    (hnd : a.rep.parts.lists.Nodup ∧ a.rep.parts.insts.Nodup ∧ a.rep.parts.other.Nodup) :
    (partOuts a.rep.parts).Nodup :=
  partOuts_nodup_of_nodup hnd.2.1 hnd.1 hnd.2.2 h.listsLike
    fun v hv => ⟨(h.otherKind v hv).2.1, (h.otherKind v hv).2.2⟩

/-- **The values of the parts of a rep of the Rust are distinct**: each set of ids holds an id once,
the heap has one cell per value (`WfHeap`), and an instance, a list and another value are apart. -/
theorem partOuts_nodup_of_partsRep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {p : eval.query.table.Parts} {q : AParts}
    (hp : PartsRep nodes heap p q) (hlists : ∀ v ∈ q.lists, v.IsListLike)
    (hother : ∀ v ∈ q.other, ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j) : (partOuts q).Nodup := by
  obtain ⟨⟨ls, hls, hl⟩, ⟨is, his, hi⟩, ⟨os, hos, ho⟩⟩ := hp
  have hinjV : ∀ i j (v : Value), ValueRep nodes heap i v → ValueRep nodes heap j v → i = j :=
    fun i j v => QueryTable.valueRep_inj hw i j v
  exact partOuts_nodup_of_nodup
    (nodup_forall₂_inj (R := fun i j => ValueRep nodes heap i (.inst j))
      (fun i j a hi hj => hinjV i j _ hi hj) hi his.2.1)
    (nodup_forall₂_inj hinjV hl hls.2.1) (nodup_forall₂_inj hinjV ho hos.2.1) hlists hother

/-- The values of the parts of an exact record of a rep of the Rust are distinct. -/
theorem partOuts_nodup_of_repRep {w : World} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {r : eval.query.table.Rep} {ρ : Place} {a : ARec}
    (hr : RepRep nodes heap r a.rep) (h : ARec.Rep w ρ a) : (partOuts a.rep.parts).Nodup := by
  have hl := h.listsLike
  have ho : ∀ v ∈ a.rep.parts.other, ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j :=
    fun v hv => ⟨(h.otherKind v hv).2.1, (h.otherKind v hv).2.2⟩
  rcases hrep : a.rep with p | x | ⟨f, p⟩ <;> rw [hrep] at hr hl ho
  · cases r <;> simp only [RepRep] at hr
    exact partOuts_nodup_of_partsRep hw hr hl ho
  · simp [ARep.parts, AParts.empty, partOuts]
  · cases r <;> simp only [RepRep] at hr
    exact partOuts_nodup_of_partsRep hw hr.2 hl ho

/-! ## One witness in the mode `pass` -/

/-- The places of a world with a good place and no `present` source have at most one outcome
(`pinned_unique`, `pinned_uniqueA`). -/
def PinPresent (w : World) (A : Annotations) : Prop :=
  ∀ ρ, GoodP w A ρ → ¬ MayBePresent w ρ → ∀ o o', MayOut w ρ o → MayOut w ρ o' → o = o'

theorem pinW_widening {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    PinPresent (c.widening A L) A :=
  fun _ hg hnp _ _ h h' => pinned_unique hS hg hnp h h'

theorem pinW_accepting {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) :
    PinPresent (c.accepting A L) A :=
  fun _ hg hnp _ _ h h' => pinned_uniqueA hS hg hnp h h'

/-- **At most one witness in the mode `pass`**: a place whose record is exact, whose parts hold each
value once, that has at most one outcome when it has no `present` source, and whose values are rigid
or lists when it may have one. -/
theorem pass_wit_le_one {w : World} {c : Ctx} {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a)
    (hnd : (partOuts a.rep.parts).Nodup)
    (hpin : ¬ MayBePresent w ρ → ∀ o o', MayOut w ρ o → MayOut w ρ o' → o = o')
    (htop : MayBePresent w ρ → ∀ v, MayOut w ρ (.val v) → v.Rigid ∨ v.IsListLike) :
    (witnesses c ρ a.rep .pass).length ≤ 1 := by
  rcases hrep : a.rep with p | x | ⟨f, p⟩
  · have hp := h.top.mp ⟨p, hrep⟩
    have hnil : partOuts p = [] := by
      have hpart : ∀ o, o ∉ partOuts p := by
        intro o ho
        obtain ⟨v, rfl, hk⟩ := partOuts_cases ho
        rcases hk with ⟨j, rfl, hj⟩ | hv | hv
        · have hm := (h.insts j).mpr (by rw [hrep]; exact hj)
          rcases htop hp _ hm with hr | ⟨ts, hts⟩
          · exact TS.rigid_not_inst hr j rfl
          · simp [Value.asList?] at hts
        · rw [h.topLists p hrep] at hv
          simp at hv
        · obtain ⟨h1, h2, h3⟩ := h.otherKind v (by rw [hrep]; exact hv)
          have hm := (h.other v h1 h2 h3).mpr (by rw [hrep]; exact hv)
          rcases htop hp _ hm with hr | hl
          · exact h1 hr
          · exact h2 hl
      cases hq : partOuts p with
      | nil => rfl
      | cons o _ => exact absurd (by rw [hq]; exact List.mem_cons_self) (hpart o)
    simp [witnesses, hnil]
  · simp [witnesses]
  · have hnp : ¬ MayBePresent w ρ := fun hp => by
      obtain ⟨q, hq⟩ := h.top.mpr hp
      rw [hrep] at hq
      cases hq
    have hall := hpin hnp
    have hparts : ∀ o ∈ partOuts p, MayOut w ρ o := by
      intro o ho
      obtain ⟨y, hy, -, hye⟩ := witness_real h c .pass (o := o)
        (parts_mem (by rw [hrep]; exact ho))
      obtain ⟨v, rfl, -⟩ := partOuts_cases ho
      rw [← hye v rfl]
      exact hy
    have hnd' : (partOuts p).Nodup := by rw [hrep] at hnd; exact hnd
    have hle : (partOuts p).length ≤ 1 :=
      nodup_length_le_one hnd' fun a ha b hb => hall _ _ (hparts a ha) (hparts b hb)
    cases f with
    | false => simpa [witnesses] using hle
    | true =>
      obtain ⟨x, hx, hxn⟩ := ((h.plain true p hrep).2).mpr rfl
      have hnil : partOuts p = [] := by
        cases hq : partOuts p with
        | nil => rfl
        | cons o _ =>
          have ho : o ∈ partOuts p := by rw [hq]; exact List.mem_cons_self
          obtain ⟨v, rfl, -⟩ := partOuts_cases ho
          exact absurd (hall _ _ hx (hparts _ ho)) (hxn v)
      simp [witnesses, hnil]

/-! ## The places a supplied value reads -/

/-- The places that reading a supplied value reads: the places of the walk to an instance at a path,
and the sizes of units. -/
def ReadPlace (c : Ctx) (ρ : Place) : Prop :=
  TS.WalkPlace c ρ ∨ ∃ m u, ρ.expr = .sizeOf m u

/-- A size has rigid values only. -/
theorem sizeOf_val_rigid {w : World} {Φ : Ir.Frame} {m u : Nat} {v : Value}
    (h : MayOut w ⟨Φ, .sizeOf m u⟩ (.val v)) : v.Rigid := by
  generalize hq : Outcome.val v = q at h
  cases h with
  | step hA _ =>
    subst hq
    exact sizeOf_rigid hA
  | free _ _ hv => exact hv v hq.symm
  | split _ _ _ hv => exact hv v hq.symm
  | unknown _ hv => exact hv v hq.symm
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree hx => simp [Expr.picksFrom?] at hx
  | changing hb => simp [Expr.bodyOp?] at hb

/-- A `given` with no argument whose rows the request gives has rigid values and lists only. -/
theorem rowsGiven_val {w : World} {Φ : Ir.Frame} {l : Nat} {fb : Option Expr} {k : Nat}
    (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows k)) {v : Value}
    (h : MayOut w ⟨Φ, .given l fb⟩ (.val v)) : v.Rigid ∨ v.IsListLike := by
  generalize hq : Outcome.val v = q at h
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ _ =>
      cases hs with
      | givenBound hb' _ =>
        rw [hb] at hb'
        cases hb'
      | givenSupplied _ _ _ hr' hrs =>
        rw [hr] at hr'
        cases hr'
        rcases QuerySimGiven.ReadsSup.rows_cases hrs with ho | ⟨dd, -, ho⟩
        · rw [ho] at hq
          exact absurd hq (Ne.symm (QueryTwo.raise_not_val _ _ _ _))
        · rw [ho] at hq
          cases hq
          exact Or.inr ⟨_, rfl⟩
      | givenFallback _ hr' =>
        rw [hr] at hr'
        cases hr'
      | givenPresent _ hr' =>
        rw [hr] at hr'
        cases hr'
    | supplied _ _ _ _ ho =>
      cases ho with
      | shape => exact absurd hq (Ne.symm (QueryTwo.raise_not_val _ _ _ _))
      | rows =>
        cases hq
        exact Or.inr ⟨_, rfl⟩
    | openReads => exact absurd hq (Ne.symm (QueryTwo.raise_not_val _ _ _ _))
    | keys hx => rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | free _ _ hv => exact Or.inl (hv v hq.symm)
  | split _ _ _ hv => exact Or.inl (hv v hq.symm)
  | opened _ _ _ _ hv => exact Or.inl (hv v hq.symm)
  | unknown _ hv => exact Or.inl (hv v hq.symm)
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree hx => simp [Expr.picksFrom?] at hx
  | changing hb => simp [Expr.bodyOp?] at hb

/-- **At a place that reading a supplied value reads, a value of a place that may have a `present`
source is rigid or a list.** An application has no `present` source at all. -/
theorem readPlace_top {w : World} {ρ : Place} (hρ : ReadPlace w.ctx ρ) :
    MayBePresent w ρ → ∀ v, MayOut w ρ (.val v) → v.Rigid ∨ v.IsListLike := by
  intro hp v hv
  obtain ⟨Φ, e⟩ := ρ
  rcases hρ with (⟨f, n, args, he⟩ | ⟨l, fb, he, hb, hr, -⟩) | ⟨m, u, he⟩
  · simp only at he
    subst he
    obtain ⟨o, ho, hop⟩ := hp
    rw [TS.apply_mayOut ho] at hop
    exact absurd hop (val_notPresent _)
  · simp only at he hb hr
    subst he
    rcases hr with ⟨k, hk⟩ | ⟨hr, rfl⟩
    · exact rowsGiven_val hb hk hv
    · exact TS.pendingGiven_val hb hr hv
  · simp only at he
    subst he
    exact Or.inl (sizeOf_val_rigid hv)

/-- **The one-`Pass`-witness fact**: at a good place that reading a supplied value reads, an exact
record whose parts hold each value once has at most one witness in the mode `pass`. -/
theorem readPlace_wit_le_one {w : World} {A : Annotations} (hP : PinPresent w A) (c : Ctx) {ρ : Place}
    {a : ARec} (h : ARec.Rep w ρ a) (hnd : (partOuts a.rep.parts).Nodup) (hg : GoodP w A ρ)
    (hρ : ReadPlace w.ctx ρ) : (witnesses c ρ a.rep .pass).length ≤ 1 :=
  pass_wit_le_one h hnd (hP ρ hg) (readPlace_top hρ)

/-! ## The memo of a node agrees with the world's outcomes -/

/-- **The world's outcomes at the places of a search** (`M0`): the first witness of the exact record
of the place in the mode `pass`, its one witness at a place that reading a supplied value reads. -/
noncomputable def M0 (c : Ctx) (R : Place → ARec) : Memo :=
  fun ρ => (witnesses c ρ (R ρ).rep .pass).head?

/-- **The memo of a node agrees with `M0`** at every place of a frame that has at most one witness:
the witness taken there is that one, whatever the branch. -/
theorem nodeMemo_agrees {c : Ctx} {R : Place → ARec} {fixedL : List Entry} {fs : List LFrame}
    (hfix : ∀ e ∈ fixedL, M0 c R e.place = some e.outcome)
    (hfs : ∀ f ∈ fs, f.ws = witnesses c f.p (R f.p).rep .pass ∧ f.t < f.ws.length)
    (hone : ∀ f ∈ fs, (witnesses c f.p (R f.p).rep .pass).length ≤ 1)
    {ρ : Place} {o : Outcome} (h : Memo.ofEntries (nodeEntries fixedL fs) ρ = some o) :
    M0 c R ρ = some o := by
  obtain ⟨e, he, hρ, ho⟩ : ∃ e ∈ nodeEntries fixedL fs, e.place = ρ ∧ e.outcome = o := by
    unfold Memo.ofEntries at h
    cases hf : (nodeEntries fixedL fs).find? (fun e => decide (e.place = ρ)) with
    | none => simp [hf] at h
    | some e =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      exact ⟨e, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, h⟩
  subst hρ ho
  simp only [nodeEntries, List.mem_append] at he
  rcases he with he | he
  · exact hfix e he
  · obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp he
    obtain ⟨hws, ht⟩ := hfs f hf
    have h1 := hone f hf
    rw [← hws] at h1
    have ht0 : f.t = 0 := by omega
    simp only [chosenE, ht0] at hfe
    cases hw : f.ws with
    | nil => rw [hw] at ht; simp at ht
    | cons x xs =>
      rw [hw] at hfe
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hfe
      subst hfe
      simp [M0, ← hws, hw]

/-- **The memo of a node of a search in the mode `pass` agrees with `M0`** at every place, when
every place of the search is a good place that reading a supplied value reads, with an exact record
of a rep of the Rust (the sets the abstract step is given, `ReadRepsRep`). -/
theorem nodeMemo_agrees_pass {w : World} {A : Annotations} (hP : PinPresent w A)
    {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hwf : WfHeap nodes heap)
    {c : Ctx} {R : Place → ARec} {ps : List Place}
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ)
    (hrd : ∀ ρ ∈ ps, ReadPlace w.ctx ρ)
    (hrep : ∀ ρ ∈ ps, ∃ r, RepRep nodes heap r (R ρ).rep)
    {fs : List LFrame}
    (hfs : ∀ f ∈ fs, f.p ∈ ps ∧ f.ws = witnesses c f.p (R f.p).rep .pass ∧ f.t < f.ws.length)
    {ρ : Place} {o : Outcome} (h : Memo.ofEntries (nodeEntries [] fs) ρ = some o) :
    M0 c R ρ = some o :=
  nodeMemo_agrees (by simp) (fun f hf => (hfs f hf).2) (fun f hf => by
    have hp := (hfs f hf).1
    obtain ⟨r, hr⟩ := hrep _ hp
    exact readPlace_wit_le_one hP c (hA _ hp) (partOuts_nodup_of_repRep hwf hr (hA _ hp)) (hg _ hp)
      (hrd _ hp)) h

/-! ## The instance at a path is the one `instPath` walks to (lc-run-17) -/

open Lemma.Link.RoomCount (instWalk instPath rowDef)

/-- What a memo of a node of the search at a supplied `given` holds: at places that reading a
supplied value reads, entries that their rules give (`EntryOk`). -/
structure WalkMemo (c : Ctx) (M : Memo) : Prop where
  entry : ∀ ρ o, M ρ = some o → ReadPlace c ρ ∧ EntryOk c ρ o
  size : ∀ ρ v, M ρ = some (.val v) → ρ.expr.IsSizeOf → v.Rigid

/-- **The instance that `InstanceAt` finds is the one `instPath` walks to**, over a memo whose
entries are what their rules give at places that reading a supplied value reads: an application is
the instance its rule makes, and a list of rows is the rows that the request makes. -/
theorem instWalk_of_instanceAt {c : Ctx} {M : Memo} (hL : OutcomeShift.Labeled c.prog)
    (hW : WalkMemo c M) {q : Key} {i : Instance} {rs : List Place} (h : InstanceAt c M q i rs) :
    ∀ rest, instWalk c (.mk c.prog.root [] []) (q ++ rest) = instWalk c i rest := by
  induction h with
  | root hq => subst hq; intro rest; rfl
  | @app q p i j n l e rs hi he hj hp hq ih =>
    intro rest
    subst hq
    obtain ⟨f, args, rfl⟩ := QuerySimGiven.application_apply he
    rw [List.append_assoc, ih]
    simp only [List.singleton_append, instWalk, he]
    obtain ⟨-, hok⟩ := hW.entry _ _ hj
    obtain ⟨M', rs', hs⟩ := hok.1 f n args rfl
    cases hs
    rfl
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ih =>
    intro rest
    subst hq
    rw [List.append_assoc, ih]
    simp only [List.cons_append, List.nil_append, instWalk]
    obtain ⟨hrd, hok⟩ := hW.entry _ _ hm
    rcases hrd with (⟨f, n, args, he⟩ | ⟨l', fb, he, hb, hr, -⟩) | ⟨mm, u, he⟩
    · obtain ⟨M', rs', hs⟩ := hok.1 f n args he
      simp only at he
      rw [he] at hs
      cases hs
    · simp only at he hb hr
      have hl' : l' = l := hL _ _ _ _ _ _ hD hmm he
      subst hl'
      obtain ⟨M', rs', hs⟩ := hok.2 l' fb ts he rfl
      rw [show (⟨i.frame l', m.expr⟩ : Place) = ⟨i.frame l', .given l' fb⟩ by rw [he]] at hs
      generalize hΦ : i.frame l' = Φ at hs hb hr
      have hΦi : Φ.instance = i := by rw [← hΦ]; rfl
      cases hs with
      | givenBound hb' _ => rw [hb] at hb'; cases hb'
      | givenFallback _ hr' _ =>
        rcases hr with ⟨k', hk⟩ | ⟨-, hfb⟩
        · rw [hk] at hr'; cases hr'
        · cases hfb
      | givenSupplied _ hD' hm' hr' hrs =>
        rw [hΦi] at hD' hr'
        rw [hD] at hD'
        obtain rfl := Option.some.inj hD'
        rw [hmm] at hm'
        obtain rfl := Option.some.inj hm'
        rcases hr with ⟨k', hk⟩ | ⟨hn, -⟩
        · rw [hΦi] at hk; rw [hk] at hr'
          obtain rfl := Option.some.inj hr'
          rcases QuerySimGiven.ReadsSup.rows_cases hrs with ho | ⟨dd, hT, ho⟩
          · exact absurd ho.symm (QueryTwo.raise_not_val _ _ _ _)
          · simp only [Outcome.val.injEq, Value.list.injEq] at ho
            subst ho
            rw [rowDef_eq hD hmm hT]
            simp only [QuerySimGiven.rowsOf, List.getElem?_map] at ht
            by_cases hk : k < k'
            · rw [List.getElem?_range hk] at ht
              simp only [Option.map_some, Option.some.injEq] at ht
              subst ht
              cases hf
              rw [hΦi]
              rfl
            · rw [List.getElem?_eq_none (by simpa using hk)] at ht
              simp at ht
        · rw [hΦi] at hn; rw [hn] at hr'; cases hr'
    · have hv := hW.size _ _ hm (by simp only at he; rw [he]; trivial)
      obtain ⟨tts, htt⟩ : (Value.list ts).IsListLike := ⟨ts, rfl⟩
      exact absurd hv (by
        intro hrg
        cases hrg with
        | scalar hview => simp [view] at hview
        )

/-- **`instPath` is the instance `InstanceAt` finds** (lc-run-17, the first fact). -/
theorem instPath_of_instanceAt {c : Ctx} {M : Memo} (hL : OutcomeShift.Labeled c.prog)
    (hW : WalkMemo c M) {q : Key} {i : Instance} {rs : List Place} (h : InstanceAt c M q i rs) :
    instPath c q = some i := by
  have := instWalk_of_instanceAt hL hW h []
  simpa [instPath, instWalk] using this

end Lemma.Link.QuerySearch
