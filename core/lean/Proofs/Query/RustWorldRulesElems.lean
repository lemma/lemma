module
public import Proofs.Query.RustWorldRulesPrem

/-! Part C9b of goal 5: `World::rep`, `force_rep` and `by_elements` (`world.rs`) against the map of
the records of the world (`recOf`), `forceRep` and `joinForced` (QueryRecordJoin.lean). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-- **`World::rep`** with `RecallRSpec`: the rep of the record of the place, finished. -/
theorem rep_R (hR : RecallFSpec nodes w wid g) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hroom : recF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.rep W heap p ⦃ q => ∃ ps', StpR nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧
      π ∈ ps' ∧ load q.2.1 q.2.2 ps' ≤ recF g (load W heap ps) ∧
      (∀ r, q.1 = .Ok r → ∃ a, RepRep nodes q.2.2 r a.rep ∧ FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧ (CellsSmall heap → CellsSmall q.2.2) ⦄ := by
  unfold eval.query.world.World.rep
  step with hR W heap ps T p π hw h hp hroom as ⟨r, W1, heap1, ps1, hst, hmem, hl, hok, herr, hfo, hcs⟩
  cases r with
  | Ok v =>
    rw [branch_ok', bind_ok]
    obtain ⟨a, hra, haF⟩ := hok v rfl
    refine (spec_ok _).mpr ⟨ps1, hst, hmem, hl, fun r e => ?_, fun e he => ?_, hcs⟩
    · injection e with e
      subst e
      exact ⟨a, hra.1, haF⟩
    · cases he
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok]
    refine (spec_ok _).mpr ⟨ps1, hst, hmem, hl, fun r e => ?_, fun e' he => ?_, hcs⟩
    · cases e
    · injection he with he
      subst he
      exact herr e rfl

/-- The place that forcing the thunk `τ` read: none for a ready value; for a pending thunk its
place, finished, with its record. -/
def ForcedAt (nodes : List ir.program.Node) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (τ : Thunk) (po : Option eval.outcome.Place) : Prop :=
  (∀ v, τ = .ready v → po = none) ∧
  (∀ x Ψ, τ = .pending x Ψ → ∃ p, po = some p ∧ PlaceRep nodes heap p ⟨Ψ, x⟩ ∧
    ∃ a, FinRec nodes W heap ps ⟨Ψ, x⟩ a)

/-- **`World::force_rep`**: what forcing the thunk may give, `forceRep` at the map of the records of
the world after it, and the place it read; or the place of a pending thunk that is not finished. -/
theorem force_rep_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {t : Usize} {τ : Thunk}
    (ht : ThunkRep nodes heap t.val τ) (hroom : recF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.force_rep W heap t ⦃ q => ∃ ps',
      StpR nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ load q.2.1 q.2.2 ps' ≤ recF g (load W heap ps) ∧
      (∀ r po, q.1 = .Ok (r, po) →
        RepRep nodes q.2.2 r (forceRep (recOf nodes q.2.1 q.2.2 ps') τ) ∧
        ForcedAt nodes q.2.1 q.2.2 ps' τ po) ∧
      (∀ e, q.1 = .Err e → ∃ x Ψ, τ = .pending x Ψ ∧ PlaceRep nodes q.2.2 e ⟨Ψ, x⟩ ∧
        Unfin q.2.1 ps' ⟨Ψ, x⟩) ∧ (CellsSmall heap → CellsSmall q.2.2) ⦄ := by
  have hle : load W heap ps ≤ recF g (load W heap ps) := (grows_recF hg).2 _
  unfold eval.query.world.World.force_rep
  cases ht with
  | @ready _ v x hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    refine spec_bind (rep_of_outcome_spec hw (OutcomeRep.val hv)) ?_
    intro r hr
    refine (spec_ok _).mpr ⟨ps, StpR.refl hw h, hle, fun r' po e => ?_, fun e he => ?_, id⟩
    · injection e with e
      injection e with e1 e2
      subst e1 e2
      refine ⟨?_, fun _ _ => rfl, fun _ _ e => (nomatch e)⟩
      show RepRep nodes heap r (RecordJoin.ofOutcome (.val x))
      rw [← QuerySearch.aRep_ofOutcome_eq]; exact hr
    · cases he
  | @pending _ e f x Φ hc he hf =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    have hp : PlaceRep nodes heap { frame := f, expr := e } ⟨Φ, x⟩ := ⟨hf, he⟩
    step with rep_R hR hw h hp hroom as ⟨r, W1, heap1, ps1, hst, hmem, hl, hok, herr, hcs⟩
    cases r with
    | Ok v =>
      rw [branch_ok', bind_ok]
      obtain ⟨a, hra, haF⟩ := hok v rfl
      have hnd : ps1.Nodup := hst.1.rep.table.2.1
      have hrec : recOf nodes W1 heap1 ps1 ⟨Φ, x⟩ = a := recOf_eq hnd haF
      refine (spec_ok _).mpr ⟨ps1, hst, hl, fun r' po e' => ?_, fun e' he' => ?_, hcs⟩
      · injection e' with e'
        injection e' with e1 e2
        subst e1 e2
        refine ⟨?_, fun _ e => (nomatch e), fun x' Ψ' e => ?_⟩
        · show RepRep nodes heap1 v (recOf nodes W1 heap1 ps1 ⟨Φ, x⟩).rep
          rw [hrec]; exact hra
        · cases e
          exact ⟨_, rfl, placeRep_mono (nodesMono_refl nodes) hst.1.ext hp, a, haF⟩
      · cases he'
    | Err e' =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok]
      refine (spec_ok _).mpr ⟨ps1, hst, hl, fun r' po e'' => (nomatch e''), fun e'' he'' => ?_, hcs⟩
      injection he'' with he''
      subst he''
      obtain ⟨rfl, hu⟩ := herr e' rfl
      exact ⟨x, Φ, rfl, placeRep_mono (nodesMono_refl nodes) hst.1.ext hp, hu⟩

/-! ## Reps that are the same -/

theorem AParts.Same.symm' {p q : AParts} (h : AParts.Same p q) : AParts.Same q p :=
  ⟨fun v => (h.1 v).symm, fun j => (h.2.1 j).symm, fun v => (h.2.2 v).symm⟩

theorem AParts.Same.trans' {p q r : AParts} (h : AParts.Same p q) (h' : AParts.Same q r) :
    AParts.Same p r :=
  ⟨fun v => (h.1 v).trans (h'.1 v), fun j => (h.2.1 j).trans (h'.2.1 j),
    fun v => (h.2.2 v).trans (h'.2.2 v)⟩

theorem AParts.Same.join' {p p' q q' : AParts} (h1 : AParts.Same p p') (h2 : AParts.Same q q') :
    AParts.Same (p.join q) (p'.join q') :=
  ⟨fun v => by simp only [AParts.join, List.mem_append, h1.1 v, h2.1 v],
    fun j => by simp only [AParts.join, List.mem_append, h1.2.1 j, h2.2.1 j],
    fun v => by simp only [AParts.join, List.mem_append, h1.2.2 v, h2.2.2 v]⟩

theorem ARep.Same.trans' : ∀ {A B C : ARep}, ARep.Same A B → ARep.Same B C → ARep.Same A C
  | .top _, .top _, .top _, h, h' => AParts.Same.trans' h h'
  | .single _, .single _, .single _, h, h' => h.trans h'
  | .plain _ _, .plain _ _, .plain _ _, h, h' => ⟨h.1.trans h'.1, AParts.Same.trans' h.2 h'.2⟩

/-- The join keeps reps that are the same. -/
theorem ARep.Same.join' (eqv : Value → Value → Bool) :
    ∀ {A A' B B' : ARep}, ARep.Same A A' → ARep.Same B B' →
      ARep.Same (ARep.join eqv A B) (ARep.join eqv A' B')
  | .top _, .top _, .top _, .top _, h1, h2 => (AParts.Same.join' h1 h2).atTop
  | .top _, .top _, .single _, .single _, h1, _ => h1.atTop
  | .single _, .single _, .top _, .top _, _, h2 => h2.atTop
  | .top _, .top _, .plain _ _, .plain _ _, h1, h2 => (AParts.Same.join' h1 h2.2).atTop
  | .plain _ _, .plain _ _, .top _, .top _, h1, h2 => (AParts.Same.join' h1.2 h2).atTop
  | .single r, .single r', .single s, .single s', h1, h2 => by
    cases h1; cases h2
    exact ARep.Same.refl _
  | .single r, .single r', .plain f q, .plain f' q', h1, h2 => by
    cases h1; obtain ⟨rfl, hq⟩ := h2
    simp only [ARep.join, hq.isEmpty]
    split
    · exact rfl
    · exact hq.atTop
  | .plain f p, .plain f' p', .single s, .single s', h1, h2 => by
    cases h2; obtain ⟨rfl, hp⟩ := h1
    simp only [ARep.join, hp.isEmpty]
    split
    · exact rfl
    · exact hp.atTop
  | .plain f p, .plain f' p', .plain g q, .plain g' q', h1, h2 => by
    obtain ⟨rfl, hp⟩ := h1
    obtain ⟨rfl, hq⟩ := h2
    exact ⟨rfl, AParts.Same.join' hp hq⟩

/-! ## What forcing the elements gives -/

theorem joinForced_snoc (R : Place → ARec) (ts : List Thunk) (t : Thunk) (A : ARep) :
    joinForced R (ts ++ [t]) A = ARep.join eqvV (joinForced R ts A) (forceRep R t) := by
  simp [joinForced, List.foldl_append]

/-- `joinForced` reads the map only at the places of the pending thunks. -/
theorem joinForced_congr {R R' : Place → ARec} :
    ∀ (ts : List Thunk) (A : ARep), (∀ σ ∈ pendingPlaces ts, R σ = R' σ) →
      joinForced R ts A = joinForced R' ts A
  | [], _, _ => rfl
  | t :: ts, A, h => by
    have ht : forceRep R t = forceRep R' t := by
      cases t with
      | ready v => rfl
      | pending e Ψ =>
        show (R ⟨Ψ, e⟩).rep = (R' ⟨Ψ, e⟩).rep
        rw [h ⟨Ψ, e⟩ (by simp [pendingPlaces, pendingPlace])]
    have := joinForced_congr ts (ARep.join eqvV A (forceRep R t)) fun σ hσ =>
      h σ (by
        simp only [pendingPlaces, List.filterMap_cons] at hσ ⊢
        split <;> simp_all)
    simp only [joinForced, List.foldl_cons] at this ⊢
    rw [ht] at this ⊢
    exact this

theorem pendingPlaces_snoc (ts : List Thunk) (t : Thunk) :
    pendingPlaces (ts ++ [t]) = pendingPlaces ts ++ (pendingPlace t).toList := by
  cases t <;> simp [pendingPlaces, pendingPlace]

/-! ## Sets of ids of places -/

/-- The set of ids `s` holds the places of `ps` of which `S` holds, each by its id. -/
def PlacesOf (ps : List Place) (s : eval.query.table.IdSet) (S : Place → Prop) : Prop :=
  ∃ xs, IdSetRep s xs ∧ (∀ x ∈ xs, x < ps.length) ∧ ∀ σ, S σ ↔ ∃ x ∈ xs, ps[x]? = some σ

theorem placesOf_mono {ps ps' : List Place} (hp : ps <+: ps') {s : eval.query.table.IdSet}
    {S : Place → Prop} (h : PlacesOf ps s S) : PlacesOf ps' s S := by
  obtain ⟨xs, hs, hl, hS⟩ := h
  refine ⟨xs, hs, fun x hx => lt_of_lt_of_le (hl x hx) hp.length_le, fun σ => ?_⟩
  rw [hS σ]
  constructor
  · rintro ⟨x, hx, hσ⟩; exact ⟨x, hx, getElem?_of_prefix hp hσ⟩
  · rintro ⟨x, hx, hσ⟩
    have hxl := hl x hx
    obtain ⟨y, hy⟩ : ∃ y, ps[x]? = some y := ⟨_, List.getElem?_eq_getElem hxl⟩
    rw [getElem?_of_prefix hp hy] at hσ
    cases hσ
    exact ⟨x, hx, hy⟩

theorem placesOf_length {ps : List Place} {s : eval.query.table.IdSet}
    {xs : List Nat} (hs : IdSetRep s xs) (hl : ∀ x ∈ xs, x < ps.length) :
    xs.length ≤ ps.length := by
  have hnd := hs.2.1
  have := List.Nodup.length_le_card (α := Fin ps.length) (l := xs.pmap (fun x h => ⟨x, h⟩) hl)
    (hnd.pmap (fun _ _ _ _ h => by simpa using h))
  simpa using this

/-- **`IdSet::insert`** of the id of a place of `ps`. -/
theorem placesOf_insert {ps : List Place} {s : eval.query.table.IdSet} {S : Place → Prop}
    (h : PlacesOf ps s S) {id : Usize} {σ : Place} (hid : ps[id.val]? = some σ)
    (hroom : ps.length + 2 ≤ Usize.max) :
    eval.query.table.IdSet.insert s id ⦃ r => PlacesOf ps r.2 (fun ρ => S ρ ∨ ρ = σ) ⦄ := by
  obtain ⟨xs, hs, hl, hS⟩ := h
  have hlen := placesOf_length hs hl
  refine spec_mono (idSet_insert_spec hs id (by omega)) fun r hr' => ?_
  have hr := hr'.2
  have hidl : id.val < ps.length := (List.getElem?_eq_some_iff.mp hid).1
  refine ⟨_, hr, fun x hx => ?_, fun ρ => ?_⟩
  · split at hx
    · exact hl x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hl x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hidl
  · show S ρ ∨ ρ = σ ↔ _
    rw [hS ρ]
    constructor
    · rintro (⟨x, hx, hρ⟩ | rfl)
      · refine ⟨x, ?_, hρ⟩
        split
        · exact hx
        · exact List.mem_append_left _ hx
      · refine ⟨id.val, ?_, hid⟩
        split
        · assumption
        · exact List.mem_append_right _ (List.mem_singleton_self _)
    · rintro ⟨x, hx, hρ⟩
      split at hx
      · exact Or.inl ⟨x, hx, hρ⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl ⟨x, hx, hρ⟩
        · simp only [List.mem_singleton] at hx
          subst hx
          rw [hid] at hρ
          cases hρ
          exact Or.inr rfl

/-! ## `World::id` with the records kept -/

/-- **`World::id`** with `StpR`: the padding keeps the records. -/
theorem id_R (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap p π) (hroom : ps.length + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', StpR nodes w wid T W heap ps r.2 heap ps' ∧
      ps'[r.1.val]? = some π ∧ load r.2 heap ps' ≤ load W heap ps + 1 ⦄ := by
  refine spec_mono (world_id_spec hwe hw h hp hroom) ?_
  rintro ⟨id, W1⟩ ⟨ps1, hps1, hid, h1, hpad, hpre⟩
  have hl : ps1.length ≤ ps.length + 1 := by
    rcases hps1 with e | ⟨-, e⟩ <;> subst e <;> simp
  have hkr := keepsR_padded hpad
  obtain ⟨t, cc, ss, ff, wt, aa, e, -⟩ := _root_.id hpad
  dsimp only at e
  subst e
  refine ⟨ps1, ⟨⟨heapExtends_refl _, hw, rfl, hkr, rfl, rfl, hpre, h1⟩, hkr.2.1⟩, hid, ?_⟩
  unfold load
  dsimp only
  omega

/-! ## `by_elements` -/

/-- The load after one element of `by_elements`: `force_rep`, then `World::id`. -/
def byF (g : Nat → Nat) (n : Nat) : Nat := recF g n + 1

theorem grows_byF {g : Nat → Nat} (hg : Grows g) : Grows (byF g) :=
  ⟨fun a b h => by unfold byF; have := (grows_recF hg).1 h; omega,
    fun n => by unfold byF; have := (grows_recF hg).2 n; omega⟩

/-- The invariant of the loop of `by_elements` over the thunks `ts` of a list: the rep joined with
what forcing each thunk before `i` may give, at the map of the world; those places finished; the
set of reads holds `S0` and those places. -/
abbrev ByInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (ts : List Thunk) (A0 : ARep) (S0 : Place → Prop)
    (x : WTup (eval.heap.Heap × eval.query.table.Rep × eval.query.table.IdSet × Usize)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (rep : eval.query.table.Rep) (reads : eval.query.table.IdSet) (i : Usize),
    x = tup W (heap, rep, reads, i) ∧ i.val ≤ ts.length ∧
    StpR nodes w wid T W0 heap0 ps0 W heap ps ∧ (CellsSmall heap0 → CellsSmall heap) ∧
    load W heap ps ≤ (byF g)^[i.val] (load W0 heap0 ps0) ∧
    (∃ C, RepRep nodes heap rep C ∧
      ARep.Same C (joinForced (recOf nodes W heap ps) (ts.take i.val) A0)) ∧
    (∀ σ ∈ pendingPlaces (ts.take i.val), ∃ a, FinRec nodes W heap ps σ a) ∧
    PlacesOf ps reads (fun σ => S0 σ ∨ σ ∈ pendingPlaces (ts.take i.val))

/-- What `by_elements` gives: with `Ok`, the rep joined with what forcing every thunk may give
(`joinForced` at the map of the world after it), the places of the pending thunks finished and
added to the reads; with `Err`, the place of a pending thunk that is not finished. -/
def ByPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (ts : List Thunk) (A0 : ARep) (S0 : Place → Prop) (B : Nat)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.Rep × eval.query.table.IdSet) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    (CellsSmall heap0 → CellsSmall q.2.2.1) ∧
    (q.1 = .Ok () →
      (∃ C, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧
        ARep.Same C (joinForced (recOf nodes q.2.1 q.2.2.1 ps') ts A0)) ∧
      (∀ σ ∈ pendingPlaces ts, ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      PlacesOf ps' q.2.2.2.2 (fun σ => S0 σ ∨ σ ∈ pendingPlaces ts)) ∧
    (∀ e, q.1 = .Err e → ∃ σ ∈ pendingPlaces ts, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ)

theorem take_succ_of {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l.take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, h]; rfl

/-- **The loop of `by_elements`.** -/
theorem by_elements_loop_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T)
    (list : eval.query.table.Record) {ts : List Thunk}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes heap0 i t) (list.elems.items.val.map (·.val)) ts)
    {rep0 : eval.query.table.Rep} {A0 : ARep} (hA0 : RepRep nodes heap0 rep0 A0)
    {reads0 : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps0 reads0 S0)
    (hroom : 6 * (byF g)^[ts.length] (load W0 heap0 ps0) + 3 ≤ Usize.max) :
    eval.query.world.World.by_elements_loop W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 list rep0 reads0 0#usize
      ⦃ ByPost nodes w wid T W0 heap0 ps0 ts A0 S0 ((byF g)^[ts.length] (load W0 heap0 ps0)) ⦄ := by
  have hF := grows_byF hg
  obtain ⟨B, hB⟩ : ∃ B, B = (byF g)^[ts.length] (load W0 heap0 ps0) := ⟨_, rfl⟩
  rw [← hB]
  rw [← hB] at hroom
  have hlen : list.elems.items.val.length = ts.length := by
    have := hts.length_eq; simpa using this
  have hmax := alloc.vec.Vec.len_ineq list.elems.items
  unfold eval.query.world.World.by_elements_loop
  apply loop.spec_decr_nat
    (measure := fun q => ts.length + 1 - (wx q).2.2.2.val)
    (inv := ByInv nodes w wid T g W0 heap0 ps0 ts A0 S0)
  · rintro x ⟨W1, heap1, ps1, rep1, reads1, i, rfl, hi, hS1, hcs1, hl1, ⟨C1, hC1, hC1s⟩, hfin1,
      hrd1⟩
    dsimp only [tup]
    unfold eval.query.world.World.by_elements_loop.body
    have hlB : load W1 heap1 ps1 ≤ B := hl1.trans (hB ▸ iterate_le_iterate hF hi _)
    by_cases hlt : i < alloc.vec.Vec.len list.elems.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < ts.length := by
        have : i.val < list.elems.items.val.length := by simpa using hlt
        omega
      obtain ⟨t, τ, ht, hτ, htτ⟩ := forall₂_getElem?_both hts (i := i.val) (by rw [List.length_map]; omega)
      simp only [List.getElem?_map] at ht
      obtain ⟨u, hu, rfl⟩ : ∃ u, list.elems.items.val[i.val]? = some u ∧ u.val = t := by
        cases e : list.elems.items.val[i.val]? with
        | none => rw [e] at ht; cases ht
        | some u => rw [e] at ht; cases ht; exact ⟨u, rfl, rfl⟩
      rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr hu, bind_ok]
      have hτ1 : ThunkRep nodes heap1 u.val τ := heapExtends_thunk hS1.1.ext htτ
      have hrF : recF g (load W1 heap1 ps1) + 1 ≤ (byF g)^[i.val + 1] (load W0 heap0 ps0) := by
        rw [Function.iterate_succ_apply']; exact hF.1 hl1
      have hrB : (byF g)^[i.val + 1] (load W0 heap0 ps0) ≤ B :=
        hB ▸ iterate_le_iterate hF (show i.val + 1 ≤ ts.length by omega) _
      have hroomF : recF g (load W1 heap1 ps1) + 2 ≤ Usize.max := by omega
      step with force_rep_R hR hg hS1.1.wf hS1.1.rep hτ1 hroomF as
        ⟨r2, W2, heap2, ps2, hS2, hl2, hok, herr, hcs2⟩
      have hext : HeapExtends heap1 heap2 := hS2.1.ext
      have hl2B : load W2 heap2 ps2 ≤ B := by omega
      have hc2 : heap2.cells.val.length + ps2.length ≤ load W2 heap2 ps2 := by unfold load; omega
      cases r2 with
      | Ok val =>
        obtain ⟨r3, po⟩ := val
        obtain ⟨hr3, hpo⟩ := hok r3 po rfl
        rw [branch_ok', bind_ok]
        dsimp only
        have hC1' : RepRep nodes heap2 rep1 C1 := repRep_mono hext hC1
        have hsz1 := repSize_le hC1'
        have hsz2 := repSize_le hr3
        have hroomJ : C1.size + (forceRep (recOf nodes W2 heap2 ps2) τ).size + 2 ≤ Usize.max := by
          omega
        refine spec_bind (rep_join_spec eqvV (fun i j x y hx hy => ?_) hC1' hr3 hroomJ) ?_
        · simp only [eqvV, decide_eq_true_eq]
          constructor
          · rintro rfl
            exact usize_ext (valueRep_inj hS2.1.wf _ _ _ hx hy)
          · rintro rfl
            exact valueRep_fun' _ _ _ hx hy
        intro rep2 ⟨C2, hC2, hC2s⟩
        -- the map of the world after the step agrees on the places forced before
        have hagree : ∀ σ ∈ pendingPlaces (ts.take i.val),
            recOf nodes W1 heap1 ps1 σ = recOf nodes W2 heap2 ps2 σ := by
          intro σ hσ
          obtain ⟨a, ha⟩ := hfin1 σ hσ
          exact ((recOf_stable hS2.keepsR hext hS2.1.pre hS1.1.rep.table.2.1
            hS2.1.rep.table.2.1 ha).2).symm
        have hfin2 : ∀ σ ∈ pendingPlaces (ts.take i.val), ∃ a, FinRec nodes W2 heap2 ps2 σ a :=
          fun σ hσ => by
            obtain ⟨a, ha⟩ := hfin1 σ hσ
            exact ⟨a, (recOf_stable hS2.keepsR hext hS2.1.pre hS1.1.rep.table.2.1
              hS2.1.rep.table.2.1 ha).1⟩
        have htake := take_succ_of hτ
        have hJ : ARep.Same C2 (joinForced (recOf nodes W2 heap2 ps2) (ts.take (i.val + 1)) A0) := by
          rw [htake, joinForced_snoc, ← joinForced_congr _ _ hagree]
          exact ARep.Same.trans' hC2s (ARep.Same.join' eqvV hC1s (ARep.Same.refl _))
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
        have hi2' : i2.val = i.val + 1 := by simpa using hi2v
        cases po with
        | none =>
          have hτr : ∀ x Ψ, τ ≠ .pending x Ψ := fun x Ψ e => by
            obtain ⟨p, hp, -⟩ := hpo.2 x Ψ e; cases hp
          have hpp : pendingPlaces (ts.take (i.val + 1)) = pendingPlaces (ts.take i.val) := by
            rw [htake, pendingPlaces_snoc]
            cases τ with
            | ready v => simp [pendingPlace]
            | pending x Ψ => exact absurd rfl (hτr x Ψ)
          simp only [bind_ok]
          show (do
            let i7 ← i + 1#usize
            ok (cont (tup W2 (heap2, rep2, reads1, i7)))) ⦃ _ ⦄
          rw [hi2, bind_ok, spec_ok]
          refine ⟨⟨W2, heap2, ps2, rep2, reads1, i2, rfl, by omega, hS1.trans hS2,
            fun x => hcs2 (hcs1 x), by rw [hi2']; omega, ⟨C2, hC2, by rw [hi2']; exact hJ⟩,
            by rw [hi2', hpp]; exact hfin2, ?_⟩, ?_⟩
          · rw [hi2', hpp]; exact placesOf_mono hS2.1.pre hrd1
          · show ts.length + 1 - i2.val < ts.length + 1 - i.val
            omega
        | some p2 =>
          obtain ⟨x, Ψ, rfl⟩ : ∃ x Ψ, τ = .pending x Ψ := by
            cases τ with
            | ready v => cases hpo.1 v rfl
            | pending x Ψ => exact ⟨x, Ψ, rfl⟩
          obtain ⟨p, hp, hpr, a, ha⟩ := hpo.2 x Ψ rfl
          cases hp
          have hpp : pendingPlaces (ts.take (i.val + 1)) =
              pendingPlaces (ts.take i.val) ++ [⟨Ψ, x⟩] := by
            rw [htake, pendingPlaces_snoc]; rfl
          dsimp only
          step with id_R hwe hS2.1.wf hS2.1.rep hpr (by omega) as ⟨r7, ps3, hS3, hid3, hl3⟩
          obtain ⟨i7, W3⟩ := r7
          dsimp only at hS3 hid3 hl3 ⊢
          have hc3 : ps3.length ≤ load W3 heap2 ps3 := by unfold load; omega
          have hrd2 := placesOf_mono (hS2.1.pre.trans hS3.1.pre) hrd1
          have hins : (do
              let (_, reads2) ← eval.query.table.IdSet.insert reads1 i7
              ok (W3, reads2) : Result _) ⦃ r => r.1 = W3 ∧
                PlacesOf ps3 r.2 (fun ρ => (S0 ρ ∨ ρ ∈ pendingPlaces (ts.take i.val)) ∨
                  ρ = ⟨Ψ, x⟩) ⦄ :=
            spec_bind (placesOf_insert hrd2 hid3 (by omega)) fun r h => (spec_ok _).mpr ⟨rfl, h⟩
          show (do
            let (self1, reads1) ← (do
              let (_, reads2) ← eval.query.table.IdSet.insert reads1 i7
              ok (W3, reads2) : Result _)
            let i7 ← i + 1#usize
            ok (cont (tup self1 (heap2, rep2, reads1, i7)))) ⦃ _ ⦄
          refine spec_bind hins ?_
          rintro ⟨W3', reads2⟩ ⟨e3, hrd3⟩
          dsimp only at e3 hrd3
          subst W3'
          show (do
            let i7 ← i + 1#usize
            ok (cont (tup W3 (heap2, rep2, reads2, i7)))) ⦃ _ ⦄
          rw [hi2, bind_ok, spec_ok]
          have hagree3 : ∀ σ ∈ pendingPlaces (ts.take (i.val + 1)),
              recOf nodes W2 heap2 ps2 σ = recOf nodes W3 heap2 ps3 σ := by
            intro σ hσ
            have hF2 : ∃ a, FinRec nodes W2 heap2 ps2 σ a := by
              rw [hpp] at hσ
              rcases List.mem_append.mp hσ with hσ | hσ
              · exact hfin2 σ hσ
              · simp only [List.mem_singleton] at hσ; subst hσ; exact ⟨a, ha⟩
            obtain ⟨a', ha'⟩ := hF2
            exact ((recOf_stable hS3.keepsR (heapExtends_refl _) hS3.1.pre
              hS2.1.rep.table.2.1 hS3.1.rep.table.2.1 ha').2).symm
          refine ⟨⟨W3, heap2, ps3, rep2, reads2, i2, rfl, by omega, (hS1.trans hS2).trans hS3,
            fun x => hcs2 (hcs1 x), ?_, ⟨C2, hC2, ?_⟩, fun σ hσ => ?_, ?_⟩, ?_⟩
          · rw [hi2']; omega
          · rw [hi2', ← joinForced_congr _ _ hagree3]; exact hJ
          · rw [hi2'] at hσ
            rw [hpp] at hσ
            have hF2 : ∃ a, FinRec nodes W2 heap2 ps2 σ a := by
              rcases List.mem_append.mp hσ with hσ | hσ
              · exact hfin2 σ hσ
              · simp only [List.mem_singleton] at hσ; subst hσ; exact ⟨a, ha⟩
            obtain ⟨a', ha'⟩ := hF2
            exact ⟨a', (recOf_stable hS3.keepsR (heapExtends_refl _) hS3.1.pre
              hS2.1.rep.table.2.1 hS3.1.rep.table.2.1 ha').1⟩
          · rw [hi2', hpp]
            refine (show PlacesOf ps3 reads2 _ from hrd3).imp fun xs hxs => ⟨hxs.1, hxs.2.1,
              fun σ => ?_⟩
            rw [← hxs.2.2 σ]
            simp only [List.mem_append, List.mem_singleton]
            clear hcs1 hcs2; tauto
          · show ts.length + 1 - i2.val < ts.length + 1 - i.val
            omega
      | Err e =>
        obtain ⟨x, Ψ, rfl, hpe, hu⟩ := herr e rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨ps2, hS1.trans hS2, hl2B, fun x => hcs2 (hcs1 x), fun h => (nomatch h),
          fun e' he' => ?_⟩
        injection he' with he'
        subst he'
        refine ⟨⟨Ψ, x⟩, ?_, hpe, hu⟩
        have hm : Thunk.pending x Ψ ∈ ts := List.mem_of_getElem? hτ
        simp only [pendingPlaces, List.mem_filterMap]
        exact ⟨_, hm, rfl⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = ts.length := by
        have : ¬ i.val < list.elems.items.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hC1s hfin1 hrd1
      refine ⟨ps1, hS1, hlB, hcs1, fun _ => ⟨⟨C1, hC1, hC1s⟩, hfin1, hrd1⟩, fun e he => (nomatch he)⟩
  · refine ⟨W0, heap0, ps0, rep0, reads0, 0#usize, rfl, by simp, StpR.refl hw0 h0, id, by simp,
      ⟨A0, hA0, by simpa [joinForced] using ARep.Same.refl A0⟩, by simp [pendingPlaces], ?_⟩
    simpa [pendingPlaces] using hS0

/-- **`World::by_elements`**: the rep joined with what forcing each element of the record may give
(`joinForced` at the map of the world after it), the places of its pending elements finished and
added to the reads; or the place of a pending element that is not finished. -/
theorem by_elements_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    (list : eval.query.table.Record) {ts : List Thunk}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes heap i t) (list.elems.items.val.map (·.val)) ts)
    {rep : eval.query.table.Rep} {A : ARep} (hA : RepRep nodes heap rep A)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hS : PlacesOf ps reads S)
    (hroom : 6 * (byF g)^[ts.length] (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.by_elements W heap list rep reads
      ⦃ ByPost nodes w wid T W heap ps ts A S ((byF g)^[ts.length] (load W heap ps)) ⦄ := by
  unfold eval.query.world.World.by_elements
  exact by_elements_loop_R hR hg hwe hw h list hts hA hS hroom

/-- The elements of a record of the model, as the thunks its ids stand for. -/
theorem recordRep_elems {heap : eval.heap.Heap} {ps : List Place} {r : eval.query.table.Record}
    {a : ARec} (h : RecordRep nodes heap ps r a) :
    List.Forall₂ (fun i t => ThunkRep nodes heap i t) (r.elems.items.val.map (·.val)) a.elems := by
  obtain ⟨-, ⟨ts, hts, hf⟩, -⟩ := h
  rw [hts.1]
  exact hf

end Lemma.Link.QueryWorld
