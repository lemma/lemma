module
public import Proofs.Query.RoomCountThunkProv
public import Proofs.QueryRenameWorld

/-! Layer 9 of the room (route B), lc-run-24, job 1 step 2: **the kinds of the places a read may
meet** (lc-run-23, (P2)).

`entR` counts the entries of the region of a root by four kinds of places of its instances: member
places, size places, application places, and element places (an element of a `list` literal or the
body of a `map`, `Occ.prod`). Every own read (`MayReadOwn`) of a good place in a frame of `KindC`
is one of those four kinds (`EntKind`), or a place whose instance path is a prefix of the reader's
(`Near`): the same instance (its frame, a body, a condition, a size row), or the frame an argument
of its instance is pending in.

`KindC` is the check of frames: a pending argument of an instance is pending at a prefix of the
instance's path (`Step.apply`), and a binder at a position other than `0` that is pending is at a
site (`ElemSite`, the list thunk provenance of `RoomCountThunkProv`). The world keeps it
(`worldCheck_kind`), so every frame the reads reach from a frame of `KindC` is of `KindC`
(`FrameHold.hold_mayRead`).

- `step_kind`: the 54 rules of `Step`;
- `readsSup_kind`, `instanceAt_kind`: the places a supplied value reads;
- `aInst_kind`, `unitReads_kind`: the places reading a unit reads in the world;
- `readOwn_kind`: (P2) every own read. -/

@[expose] public section

open Classical

namespace Lemma.Link.RoomCount.ThunkProv

open Lemma.Ir Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW.Rank

variable {w : World} {A : Annotations}

/-! ## The check of frames -/

/-- Every pending argument of the instance is pending in a frame whose instance path is a prefix of
the instance's. -/
def ArgPre (i : Instance) : Prop :=
  ∀ l e Ψ, i.argument l = some (.pending e Ψ) → Ψ.instance.path <+: i.path

/-- The check: `ArgPre` on instances; a binder at a position other than `0` that is pending is at a
site. -/
def KindC (w : World) (A : Annotations) : Check where
  inst := ArgPre
  bind _ _ t j := j ≠ 0 → ∀ e Ψ, t = .pending e Ψ → ElemSite w A e Ψ

theorem argument_map {f : Nat} {p : Key} {Φ : Frame} {args : List (Nat × Expr)} {l : Nat}
    {t : Thunk} (h : (Instance.mk f p (args.map fun a => (a.1, Thunk.pending a.2 Φ))).argument l =
      some t) : ∃ x, t = .pending x Φ := by
  unfold Instance.argument Instance.arguments at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
  exact ⟨x.2, rfl⟩

theorem argPre_nil {d : Nat} {p : Key} : ArgPre (.mk d p []) := by
  intro l e Ψ h
  simp [Instance.argument, Instance.arguments] at h

/-- **The world keeps `KindC`.** -/
theorem worldCheck_kind (hR : RankedWorld w A) : WorldCheck w A (KindC w A) where
  root := argPre_nil
  app := by
    intro Φ f n args _ _ _ l e Ψ h
    obtain ⟨x, hx⟩ := argument_map h
    cases hx
    show Φ.instance.path <+: Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position
    rw [List.append_assoc]
    exact List.prefix_append _ _
  row := fun _ _ _ _ _ _ _ _ _ => argPre_nil
  sup := fun _ _ _ _ _ _ _ => argPre_nil
  list := by
    intro π v ts j t hg _ _ hm hv ht op b _ _ e Ψ hte
    subst hte
    exact mayOut_site hR hg hm hv (List.mem_of_getElem? ht)
  pend := by
    intro Φ op l b _ _ _ h
    exact absurd rfl h

/-! ## The kinds -/

/-- **The kinds of places that `entR` counts**: a member place, a size place, an application place
of an instance, and a place of a pending thunk of a list at a site (`ElemSite`). -/
inductive EntKind (w : World) (A : Annotations) : Place → Prop where
  | member {j : Instance} {l : Nat} {D : Definition} {m : MemberDecl}
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
      EntKind w A ⟨j.frame l, m.expr⟩
  | size {j : Instance} {m u : Nat} : EntKind w A ⟨j.sizeFrame, .sizeOf m u⟩
  | app {i : Instance} {n : Nat} {l : Option Nat} {e : Expr}
      (he : w.ctx.evidence.application i.definition n = some (l, e)) :
      EntKind w A ⟨i.frameOf l, e⟩
  | thunk {e : Expr} {Ψ : Frame} (h : ElemSite w A e Ψ) : EntKind w A ⟨Ψ, e⟩

/-- A place whose instance path is a prefix of the instance path of `π`. -/
def Near (π ρ : Place) : Prop := ρ.frame.instance.path <+: π.frame.instance.path

theorem near_of_inst {π ρ : Place} (h : ρ.frame.instance = π.frame.instance) : Near π ρ := by
  unfold Near
  rw [h]

/-- A memo whose list values hold pending thunks at sites only. -/
def MS (w : World) (A : Annotations) (M : Memo) : Prop :=
  ∀ r v ts e Ψ, M r = some (.val v) → v.asList? = some ts → Thunk.pending e Ψ ∈ ts →
    ElemSite w A e Ψ

theorem forces_kind {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome} (h : Forces M t rs o)
    (ht : ∀ e Ψ, t = .pending e Ψ → ElemSite w A e Ψ) : ∀ ρ ∈ rs, EntKind w A ρ := by
  cases h with
  | ready => simp
  | pending _ =>
    intro ρ hρ
    rw [List.mem_singleton] at hρ
    subst hρ
    exact EntKind.thunk (ht _ _ rfl)

/-- A thunk of a list value in a memo of `MS` is at a site when pending. -/
theorem ms_elem {M : Memo} (hS : MS w A M) {r : Place} {v : Value} {ts : List Thunk} {t : Thunk}
    (hm : M r = some (.val v)) (hv : v.asList? = some ts) (ht : t ∈ ts) :
    ∀ e Ψ, t = .pending e Ψ → ElemSite w A e Ψ := by
  intro e Ψ hte
  subst hte
  exact hS r v ts e Ψ hm hv ht

theorem keyPlaces_kind {j : Instance} {ps : List Place} (h : keyPlaces w.ctx.prog j = some ps) :
    ∀ p ∈ ps, EntKind w A p := by
  intro p hp
  unfold keyPlaces at h
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, -, hr⟩ := FRFoldKeyed.mapM_mem hm p hp
  obtain ⟨m, hm', rfl⟩ := Option.map_eq_some_iff.mp hr
  exact EntKind.member hD hm'

theorem sizePlaces_kind {names : List (Nat × Nat)} {os : List Outcome} :
    ∀ p ∈ sizePlaces names os, EntKind w A p := by
  intro p hp
  unfold sizePlaces at hp
  obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hp
  split at hx
  · cases hx
    exact EntKind.size
  · cases hx

theorem getJunction_sub {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ r ∈ rs, r ∈ ps := by
  induction h with
  | nil => simp
  | hit _ _ => intro r hr; rw [List.mem_singleton] at hr; subst hr; simp
  | next _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact List.mem_cons_of_mem _ (ih r hr)

theorem chooses_frame {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr} {rs : List Place}
    {o : Outcome} (h : Chooses M Φ bs d rs o) : ∀ r ∈ rs, r.frame = Φ := by
  induction h with
  | default _ => simp
  | isTrue _ _ => simp
  | isFalse _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    · exact ih r hr
  | other _ _ => simp

theorem finds_kind {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o)
    (hts : ∀ t ∈ ts, ∀ e Ψ, t = .pending e Ψ → ElemSite w A e Ψ) :
    ∀ ρ ∈ rs, EntKind w A ρ ∨ ρ.frame.instance = Φ.instance := by
  induction h with
  | nil => simp
  | isTrue _ hf =>
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact Or.inr rfl
    · exact Or.inl (forces_kind hf (hts _ (by simp)) ρ hρ)
  | isFalse _ _ ih =>
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact Or.inr rfl
    · exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht)) ρ hρ
  | other _ _ =>
    intro ρ hρ
    rw [List.mem_singleton] at hρ
    subst hρ
    exact Or.inr rfl

theorem keys_kind {c : Ctx} {M : Memo} (hc : c = w.ctx) {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os)
    (hts : ∀ t ∈ ts, ∀ e Ψ, t = .pending e Ψ → ElemSite w A e Ψ) : ∀ ρ ∈ rs, EntKind w A ρ := by
  subst hc
  induction h with
  | nil => simp
  | cons hf hp _ _ ih =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · exact forces_kind hf (hts _ (by simp)) ρ hρ
      · exact keyPlaces_kind hp ρ hρ
    · exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht)) ρ hρ
  | none hf _ _ ih =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact forces_kind hf (hts _ (by simp)) ρ hρ
    · exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht)) ρ hρ

/-! ## The places a supplied value reads -/

theorem instanceAt_kind {M : Memo} (hS : MS w A M) {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt w.ctx M q i rs) : ∀ ρ ∈ rs, EntKind w A ρ := by
  induction h with
  | root _ => simp
  | app _ he _ _ _ ih =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact ih ρ hρ
    · rw [List.mem_singleton] at hρ
      subst hρ
      exact EntKind.app he
  | row _ hD hmm hm ht hf _ _ ih =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · exact ih ρ hρ
      · rw [List.mem_singleton] at hρ
        subst hρ
        exact EntKind.member hD hmm
    · exact forces_kind hf (ms_elem hS hm rfl (List.mem_of_getElem? ht)) ρ hρ

theorem pathRead_kind {M : Memo} (hS : MS w A M) {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead w.ctx M q o rs) : ∀ ρ ∈ rs, EntKind w A ρ := by
  cases h with
  | inst hi _ => exact instanceAt_kind hS hi
  | missing hi _ hD hmm _ _ _ _ _ =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact instanceAt_kind hS hi ρ hρ
    · rw [List.mem_singleton] at hρ
      subst hρ
      exact EntKind.member hD hmm

theorem pathsReadW_kind {M : Memo} (hS : MS w A M) {o : Outcome} {qs : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW w.ctx M o qs os rs) : ∀ ρ ∈ rs, EntKind w A ρ := by
  induction h with
  | nil => simp
  | read _ hp _ ih =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact pathRead_kind hS hp ρ hρ
    · exact ih ρ hρ
  | wrong _ _ ih => exact ih

mutual

theorem readsSup_kind {M : Memo} (hS : MS w A M) {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup w.ctx M Φ i l Tm T rv rs o) :
    ∀ ρ ∈ rs, EntKind w A ρ := by
  cases h with
  | wrong _ => simp
  | bool => simp
  | num _ => simp
  | text _ => simp
  | amount _ hj _ _ =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact pathsReadW_kind hS hj ρ hρ
    · exact sizePlaces_kind ρ hρ
  | ratio _ _ => simp
  | range _ ha hb _ =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact readsSup_kind hS ha ρ hρ
    · exact readsSup_kind hS hb ρ hρ
  | list _ hr _ => exact readsItems_kind hS hr
  | rowsInst _ => simp
  | rowsRow => simp

theorem readsItems_kind {M : Memo} (hS : MS w A M) {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems w.ctx M Φ i l Tm e xs rs os) : ∀ ρ ∈ rs, EntKind w A ρ := by
  cases h with
  | nil => simp
  | cons hx hr =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact readsSup_kind hS hx ρ hρ
    · exact readsItems_kind hS hr ρ hρ

end

/-! ## The rule of a place -/

/-- The binder `k` of a good frame of `KindC` that is pending: at a site, or (at the position `0`)
the list of its operator pending in the frame outside, of the same instance. -/
theorem binder_kind {Φ : Frame} {x : Expr} (hg : GoodP w A ⟨Φ, x⟩) (hF : HoldF (KindC w A) Φ)
    {k : Nat} {e : Expr} {Ψ : Frame} (ht : Φ.binders[k]? = some (.pending e Ψ)) :
    ElemSite w A e Ψ ∨ Ψ.instance = Φ.instance := by
  simp only [Frame.binders, List.getElem?_map, Option.map_eq_some_iff] at ht
  obtain ⟨⟨⟨t', j⟩, op⟩, hk, ht'⟩ := ht
  simp only at ht'
  subst ht'
  by_cases hj : j = 0
  · subst hj
    obtain ⟨i, bs, ow⟩ := Φ
    cases hg.inv.2 with
    | mk hi hb =>
      have hB := hb k _ 0 op hk
      cases hB with
      | zero _ _ => exact Or.inr rfl
      | pos _ hj' _ => exact absurd rfl hj'
  · exact Or.inl (hF.binds k _ hk hj e Ψ rfl)

/-- **The reads of the rule of a good place in a frame of `KindC`**, in a memo of `MS`: of a kind
of `EntKind`, or near (`Near`). -/
theorem step_kind {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (hg : GoodP w A π)
    (hF : HoldF (KindC w A) π.frame) (hS : MS w A M) (h : Step w.ctx M π rs o) :
    ∀ ρ ∈ rs, EntKind w A ρ ∨ Near π ρ := by
  obtain ⟨Φ, x⟩ := π
  have same : ∀ ρ : Place, ρ.frame = Φ → EntKind w A ρ ∨ Near ⟨Φ, x⟩ ρ := fun ρ hρ =>
    Or.inr (near_of_inst (by rw [hρ]))
  have ext : ∀ (ρ : Place) (op : Expr) (t : Thunk) (j : Nat), ρ.frame = Φ.extend op t j →
      EntKind w A ρ ∨ Near ⟨Φ, x⟩ ρ := fun ρ op t j hρ =>
    Or.inr (near_of_inst (by rw [hρ]; rfl))
  have elems : ∀ (op : Expr) (ts : List Thunk) (c : Expr) (ρ : Place),
      ρ ∈ elementPlaces op Φ ts c → EntKind w A ρ ∨ Near ⟨Φ, x⟩ ρ := by
    intro op ts c ρ hρ
    unfold elementPlaces at hρ
    obtain ⟨i, -, rfl⟩ := List.mem_mapIdx.mp hρ
    exact ext _ op _ _ rfl
  have listOp : ∀ (l : Expr) (rest : List Place),
      (∀ ρ ∈ rest, EntKind w A ρ ∨ Near ⟨Φ, x⟩ ρ) →
      ∀ ρ ∈ (⟨Φ, l⟩ :: rest : List Place), EntKind w A ρ ∨ Near ⟨Φ, x⟩ ρ := by
    intro l rest hr ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact same _ rfl
    · exact hr ρ hρ
  have mapped : ∀ {α : Type} (es : List α) (f : α → Expr) (ρ : Place),
      ρ ∈ es.map (fun a => (⟨Φ, f a⟩ : Place)) → EntKind w A ρ ∨ Near ⟨Φ, x⟩ ρ := by
    intro α es f ρ hρ
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hρ
    exact same _ rfl
  have pair : ∀ (a b : Expr) (ρ : Place), ρ ∈ ([⟨Φ, a⟩, ⟨Φ, b⟩] : List Place) →
      EntKind w A ρ ∨ Near ⟨Φ, x⟩ ρ := by
    intro a b ρ hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;> exact same _ rfl
  have one : ∀ (a : Expr) (ρ : Place), ρ ∈ ([⟨Φ, a⟩] : List Place) →
      EntKind w A ρ ∨ Near ⟨Φ, x⟩ ρ := by
    intro a ρ hρ
    rw [List.mem_singleton] at hρ
    subst hρ
    exact same _ rfl
  cases h with
  | boolean => simp
  | number => simp
  | text => simp
  | self => simp
  | «name» hD hm _ =>
    intro ρ hρ
    rw [List.mem_singleton] at hρ
    subst hρ
    exact Or.inl (EntKind.member hD hm)
  | binder ht hf =>
    intro ρ hρ
    cases hf with
    | ready => simp at hρ
    | pending _ =>
      rw [List.mem_singleton] at hρ
      subst hρ
      rcases binder_kind hg hF ht with hs | hi
      · exact Or.inl (EntKind.thunk hs)
      · exact Or.inr (near_of_inst hi)
  | project _ hD hm _ =>
    intro ρ hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · exact same _ rfl
    · exact Or.inl (EntKind.member hD hm)
  | projectNone _ _ => exact one _
  | apply => simp
  | givenBound hb hf =>
    intro ρ hρ
    cases hf with
    | ready => simp at hρ
    | pending _ =>
      rw [List.mem_singleton] at hρ
      subst hρ
      exact Or.inr (hF.instance'.holds _ _ _ hb)
  | givenSupplied _ _ _ _ hr =>
    exact fun ρ hρ => Or.inl (readsSup_kind hS hr ρ hρ)
  | givenFallback _ _ _ => exact one _
  | givenPresent _ _ => simp
  | unit _ _ _ =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact mapped _ _ ρ hρ
    · exact Or.inl (sizePlaces_kind ρ hρ)
  | sizeOf _ _ _ _ _ => exact one _
  | prim _ _ => exact mapped _ id
  | range _ _ => exact pair _ _
  | lower _ _ => exact one _
  | upper _ _ => exact one _
  | member _ _ => exact pair _ _
  | and h _ => exact fun ρ hρ => mapped _ id ρ (getJunction_sub h ρ hρ)
  | or h _ => exact fun ρ hρ => mapped _ id ρ (getJunction_sub h ρ hρ)
  | choose h => exact fun ρ hρ => same ρ (chooses_frame h ρ hρ)
  | violate _ _ => exact mapped _ id
  | list => simp
  | append _ _ => exact pair _ _
  | map _ _ => exact one _
  | mapNone _ _ => exact one _
  | filter _ _ _ _ => exact listOp _ _ (elems _ _ _)
  | filterNone _ _ => exact one _
  | sort _ _ _ _ => exact listOp _ _ (elems _ _ _)
  | sortNone _ _ => exact one _
  | find hl hva h =>
    refine listOp _ _ fun ρ hρ => ?_
    rcases finds_kind h (fun t ht => ms_elem hS hl hva ht) ρ hρ with hk | hi
    · exact Or.inl hk
    · exact Or.inr (near_of_inst hi)
  | findNone _ _ => exact one _
  | any _ _ h _ => exact listOp _ _ fun ρ hρ => elems _ _ _ ρ (getJunction_sub h ρ hρ)
  | anyNone _ _ => exact one _
  | all _ _ h _ => exact listOp _ _ fun ρ hρ => elems _ _ _ ρ (getJunction_sub h ρ hρ)
  | allNone _ _ => exact one _
  | sum _ _ _ _ => exact listOp _ _ (elems _ _ _)
  | sumNone _ _ => exact one _
  | product _ _ _ _ => exact listOp _ _ (elems _ _ _)
  | productNone _ _ => exact one _
  | top _ _ => exact pair _ _
  | first hl hva hf =>
    exact listOp _ _ fun ρ hρ => Or.inl (forces_kind hf (ms_elem hS hl hva (by simp)) ρ hρ)
  | firstEmpty _ _ => exact one _
  | firstNone _ _ => exact one _
  | last hl hva ht hf =>
    exact listOp _ _ fun ρ hρ =>
      Or.inl (forces_kind hf (ms_elem hS hl hva (List.mem_of_getLast? ht)) ρ hρ)
  | lastEmpty _ _ => exact one _
  | lastNone _ _ => exact one _
  | unique hl hva h _ =>
    exact listOp _ _ fun ρ hρ => Or.inl (keys_kind rfl h (fun t ht => ms_elem hS hl hva ht) ρ hρ)
  | uniqueNone _ _ => exact one _
  | index hl hva h _ =>
    exact listOp _ _ fun ρ hρ => Or.inl (keys_kind rfl h (fun t ht => ms_elem hS hl hva ht) ρ hρ)
  | indexNone _ _ => exact one _
  | lookup _ _ =>
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact same _ rfl
    · exact mapped _ id ρ hρ

/-! ## The places reading a unit reads in the world -/

theorem thunk_reads_kind {t : Thunk} (ht : ∀ e Ψ, t = .pending e Ψ → ElemSite w A e Ψ) :
    ∀ ρ ∈ t.reads, EntKind w A ρ := by
  cases t with
  | ready v => simp [Thunk.reads]
  | pending e Ψ =>
    intro ρ hρ
    simp only [Thunk.reads, List.mem_singleton] at hρ
    subst hρ
    exact EntKind.thunk (ht e Ψ rfl)

/-- **The places read to find an instance in the world** are application places, member places and
the places of pending rows at sites, when they are good. -/
theorem aInst_kind (hR : RankedWorld w A) {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) : (∀ ρ ∈ rs, GoodP w A ρ) → ∀ ρ ∈ rs, EntKind w A ρ :=
  match h with
  | .root => fun _ => by simp
  | @AInstanceAt.app _ p i j n l e rs hi he _ _ => fun hG => by
    have ih := aInst_kind hR hi (fun ρ hρ => hG ρ (List.mem_append_left _ hρ))
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact ih ρ hρ
    · rw [List.mem_singleton] at hρ
      subst hρ
      exact EntKind.app he
  | @AInstanceAt.row _ p i r l k D m t rs hi hD hmm _ ht _ _ => fun hG => by
    have ih := aInst_kind hR hi
      (fun ρ hρ => hG ρ (List.mem_append_left _ (List.mem_append_left _ hρ)))
    have hgm : GoodP w A ⟨i.frame l, m.expr⟩ :=
      hG _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · exact ih ρ hρ
      · rw [List.mem_singleton] at hρ
        subst hρ
        exact EntKind.member hD hmm
    · refine thunk_reads_kind (fun e Ψ hte => ?_) ρ hρ
      subst hte
      exact elem_site hR hgm ht
termination_by structural h

/-- **The places reading a unit reads in the world**, when they are good. -/
theorem unitReads_kind (hR : RankedWorld w A) {f : Key × Nat × Nat × Int} {rs : List Place}
    (h : UnitReads w f rs) (hG : ∀ ρ ∈ rs, GoodP w A ρ) : ∀ ρ ∈ rs, EntKind w A ρ := by
  cases h with
  | size _ hi =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ' | hρ'
    · exact aInst_kind hR hi (fun r hr => hG r (List.mem_append_left _ hr)) ρ hρ'
    · rw [List.mem_singleton] at hρ'
      subst hρ'
      exact EntKind.size
  | list _ _ hi hD hm _ =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ' | hρ'
    · exact aInst_kind hR hi (fun r hr => hG r (List.mem_append_left _ hr)) ρ hρ'
    · rw [List.mem_singleton] at hρ'
      subst hρ'
      exact EntKind.member hD hm

/-- The places that `unique` and `index` read in the world, of elements at sites. -/
theorem keysW_kind {ts : List Thunk} {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os) :
    (∀ t ∈ ts, ∀ e Ψ, t = .pending e Ψ → ElemSite w A e Ψ) → ∀ ρ ∈ rs, EntKind w A ρ :=
  match h with
  | .nil => fun _ => by simp
  | .cons _ hp _ _ hr => fun hts => by
    have ih := keysW_kind hr (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · exact thunk_reads_kind (hts _ (by simp)) ρ hρ
      · exact keyPlaces_kind hp ρ hρ
    · exact ih ρ hρ
  | .none _ _ hr => fun hts => by
    have ih := keysW_kind hr (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact thunk_reads_kind (hts _ (by simp)) ρ hρ
    · exact ih ρ hρ
termination_by structural h

/-! ## (P2): every own read -/

/-- The thunks of a list that a good list place may be are at sites when pending. -/
theorem list_sites (hR : RankedWorld w A) {π : Place} {v : Value} {ts : List Thunk}
    (hg : GoodP w A π) (h : MayOut w π (.val v)) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, ∀ e Ψ, t = .pending e Ψ → ElemSite w A e Ψ := by
  intro t ht e Ψ hte
  subst hte
  exact mayOut_site hR hg h hv ht

/-- **(P2) The kinds of the own reads.** Every place that a good place in a frame of `KindC` reads
on its own (`MayReadOwn`) is a member place, a size place, an application place or the place of a
pending element at a site (`EntKind`), or a place whose instance path is a prefix of the reader's
(`Near`). -/
theorem readOwn_kind (hR : RankedWorld w A) {π ρ : Place} (hg : GoodP w A π)
    (hF : HoldF (KindC w A) π.frame) (h : MayReadOwn w π ρ) : EntKind w A ρ ∨ Near π ρ := by
  cases h with
  | @step π ρ M rs o hA hr hρ =>
    have hrs := hR.step hg (aStepOwn_aStep hA) hr
    obtain ⟨Φ, x⟩ := π
    cases hA with
    | step hs _ _ _ =>
      have hS : MS w A (restrict M rs) := by
        intro r v ts e Ψ hm hv ht
        simp only [restrict] at hm
        split at hm
        · rename_i hr'
          exact mayOut_site hR (hrs r hr').1 (hr r hr' _ hm) hv ht
        · cases hm
      exact step_kind hg hF hS (hs.congr (eqOn_restrict M rs)) ρ hρ
    | supplied _ _ _ _ _ => simp at hρ
    | member _ hD hm _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · exact Or.inr (near_of_inst rfl)
      · exact Or.inl (EntKind.member hD hm)
    | head hl hv hf =>
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inr (near_of_inst rfl)
      · have hl' := (hR.operand hg (Or.inr (Or.inl rfl))).1
        exact Or.inl (forces_kind hf (list_sites hR hl' hl hv _ (by simp)) ρ hρ)
    | tail hl hv ht hf =>
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inr (near_of_inst rfl)
      · have hl' := (hR.operand hg (Or.inr (Or.inl rfl))).1
        exact Or.inl (forces_kind hf (list_sites hR hl' hl hv _ (List.mem_of_getLast? ht)) ρ hρ)
    | found hl hv ht _ _ hf _ =>
      rcases List.mem_append.mp hρ with hρ | hρ
      · rcases List.mem_cons.mp hρ with rfl | hρ
        · exact Or.inr (near_of_inst rfl)
        · unfold elementPlaces at hρ
          obtain ⟨i, -, rfl⟩ := List.mem_mapIdx.mp hρ
          exact Or.inr (near_of_inst rfl)
      · have hl' := (hR.operand hg (Or.inr (Or.inl rfl))).1
        exact Or.inl (forces_kind hf (list_sites hR hl' hl hv _ (List.mem_of_getElem? ht)) ρ hρ)
    | keys hx hl hv hK _ =>
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact Or.inr (near_of_inst rfl)
      · have hl' := (hR.operand hg (Or.inr (Or.inr (hx.imp (·.1) (·.1))))).1
        exact Or.inl (keysW_kind hK (list_sites hR hl' hl hv) ρ hρ)
  | listOf _ _ => exact Or.inr (near_of_inst rfl)
  | body _ _ _ => exact Or.inr (near_of_inst rfl)
  | element hk ht =>
    have hl := (hR.element hg hk).1
    exact Or.inl (EntKind.thunk (elem_site hR hl ht))
  | pick hx _ _ ht =>
    have hl := (hR.operand hg (Or.inr (Or.inl hx))).1
    exact Or.inl (EntKind.thunk (elem_site hR hl ht))
  | keyElem hx _ _ ht =>
    have hl := (hR.operand hg (Or.inr (Or.inr hx))).1
    exact Or.inl (EntKind.thunk (elem_site hR hl ht))
  | keyPlace _ _ _ _ _ hk hρ => exact Or.inl (keyPlaces_kind hk _ hρ)
  | supplied hb hD hm hr hsh hf hu hρ =>
    have hG : ∀ r ∈ _, GoodP w A r := fun r hr' =>
      (hR.read hg (MayRead'.supplied hb hD hm hr hsh hf hu hr')).1
    exact Or.inl (unitReads_kind hR hu hG _ hρ)

end Lemma.Link.RoomCount.ThunkProv
