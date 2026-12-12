module
public import Proofs.Query.RustWorldGlobalChildren

/-! Part C9d of goal 5: one step of a walk of `world.rs` (`list_read`, `app_step`, `row_step`), the
instances at an application or a row of every state, merged. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## `list_read` -/

/-- **`World::list_read`**: the reads on the way to the list of rows `l` of the instance of a state,
when it has one (`RowsPlace`), added to `lists`. -/
theorem list_read_spec {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    (hwe : WfExprs nodes) {W : eval.query.world.World} (hc : WCtx nodes W.ctx w)
    {heap : eval.heap.Heap} (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {s : eval.query.world.Reached} {I : Instance} (hs : InstanceRep nodes heap s.«instance».val I)
    (hsr : ReadsOk ps s.reads) {l : Usize} (hl : l.val < nameLimit)
    {lists : eval.query.table.IdSet} (hls : ReadsOk ps lists)
    (hroom : 2 * load W heap ps + 8 ≤ Usize.max) :
    eval.query.world.World.list_read W heap s l lists ⦃ r => ∃ ps',
      Stp nodes w wid T W heap ps r.1 r.2.1 ps' ∧ load r.1 r.2.1 ps' ≤ load W heap ps + 5 ∧
      (CellsSmall heap → CellsSmall r.2.1) ∧
      ReadsOk ps' r.2.2 ∧ ∃ o, RowsPlace nodes w r.2.1 I l.val o ∧
      ∃ xs xs', IdSetRep lists xs ∧ IdSetRep r.2.2 xs' ∧ (o = none → xs' = xs) ∧
        ∀ p, o = some p → ∃ π i sx, PlaceRep nodes r.2.1 p π ∧ ps'[i]? = some π ∧
          IdSetRep s.reads sx ∧ ∀ x, x ∈ xs' ↔ x ∈ xs ∨ x ∈ sx ∨ x = i ⦄ := by
  have hL : heap.cells.val.length + kidsSum heap heap.cells.val.length + ps.length ≤
      load W heap ps := by unfold load; omega
  unfold eval.query.world.World.list_read
  step with rows_place_spec hwe hc.nodes hc.agree hw hreq hs hl (by omega) as
    ⟨o, heap1, hG, hsm1, hRP⟩
  obtain ⟨hS1, hl1⟩ := Stp.heap h hG
  obtain ⟨xs, hxs, hxl⟩ := hls
  cases o with
  | none =>
    dsimp only
    rw [spec_ok]
    exact ⟨ps, hS1, show load W heap1 ps ≤ _ by omega, hsm1, ⟨xs, hxs, hxl⟩, none, hRP, xs, xs, hxs, hxs, fun _ => rfl,
      fun p hp => by cases hp⟩
  | some p =>
    dsimp only
    obtain ⟨sx, hsx, hsxl⟩ := hsr
    have hsxlen := readsOk_length hsx hsxl
    have hxlen := readsOk_length hxs hxl
    obtain ⟨D, m, hD, hm, hRR, hpp⟩ := hRP
    step with idSet_copy_spec hsx (by omega) as ⟨rs, hrs⟩
    step with insert_id_walk hwe hG.2.1 hS1.rep hpp ⟨sx, hrs, hsxl⟩ (by omega) as
      ⟨W2, rs1, ps2, hS2, hrs1, hl2, i, sx0, sx1, hsx0, hsx1, hi, hsx1m⟩
    have hsx0e : sx0 = sx := hsx0.1.symm.trans hrs.1
    subst hsx0e
    obtain ⟨sx1', hsx1', hsx1l⟩ := hrs1
    have hsx1e : sx1' = sx1 := hsx1'.1.symm.trans hsx1.1
    subst hsx1e
    have hps2 : ps2.length ≤ load W2 heap1 ps2 := by unfold load; omega
    have hsx1len := readsOk_length hsx1 hsx1l
    refine spec_bind (idSet_insert_all_spec hxs hsx1 (by omega)) ?_
    rintro ⟨b, lists1⟩ ⟨-, hl1s⟩
    show (ok (W2, heap1, lists1) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps2, hS1.trans hS2, show load W2 heap1 ps2 ≤ _ by omega, hsm1, ⟨_, hl1s, fun x hx => ?_⟩,
      some p,
      ⟨D, m, hD, hm, hRR, hpp⟩, xs, _, hxs, hl1s, fun hn => (by cases hn), fun p' hp' => ?_⟩
    · rcases mem_idUnion.mp hx with hx | hx
      · exact lt_of_lt_of_le (hxl x hx) hS2.pre.length_le
      · exact hsx1l x hx
    · cases hp'
      refine ⟨_, i, _, hpp, hi, hsx, fun x => ?_⟩
      rw [mem_idUnion, hsx1m x]

/-! ## Merged states -/

/-- The value after the fields of a world. -/
abbrev wx {α : Type} (q : WTup α) : α := q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- An instance cell lies in the heap. -/
theorem instanceRep_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {J : Instance} (h : InstanceRep nodes heap i J) : i < heap.cells.val.length := by
  cases h with
  | mk hc _ _ _ _ => exact (List.getElem?_eq_some_iff.mp hc).1

/-- States with an index, each of an instance cell, are at most the cells. -/
theorem states_length {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {L : List eval.query.world.Reached} {index : eval.table.KeyTable} (hI : IndexOk L index)
    (h : ∀ x ∈ L, ∃ J, InstanceRep nodes heap x.«instance».val J) :
    L.length ≤ heap.cells.val.length := by
  have hn := indexOk_nodup hI
  have := nodup_length_le hn (n := heap.cells.val.length) (fun x hx => by
    obtain ⟨s, hs, rfl⟩ := mem_insts.mp hx
    obtain ⟨J, hJ⟩ := h s hs
    exact instanceRep_lt hJ)
  simpa [insts] using this

/-- The states merged are those of both lists, by instance. -/
theorem merged {into add r : List eval.query.world.Reached}
    (hm : ∀ x, x ∈ insts r ↔ x ∈ insts into ∨ x ∈ insts add) :
    (∀ y ∈ r, ∃ z, (z ∈ into ∨ z ∈ add) ∧ z.«instance».val = y.«instance».val) ∧
    (∀ z, (z ∈ into ∨ z ∈ add) → ∃ y ∈ r, y.«instance».val = z.«instance».val) := by
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · rcases (hm _).mp (mem_insts.mpr ⟨y, hy, rfl⟩) with h | h
    · obtain ⟨z, hz, e⟩ := mem_insts.mp h
      exact ⟨z, Or.inl hz, e⟩
    · obtain ⟨z, hz, e⟩ := mem_insts.mp h
      exact ⟨z, Or.inr hz, e⟩
  · have : z.«instance».val ∈ insts r := by
      rcases hz with hz | hz
      · exact (hm _).mpr (Or.inl (mem_insts.mpr ⟨z, hz, rfl⟩))
      · exact (hm _).mpr (Or.inr (mem_insts.mpr ⟨z, hz, rfl⟩))
    exact mem_insts.mp this

/-- An instance of one of the states. -/
def StateOf (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (L : List eval.query.world.Reached) (I : Instance) : Prop :=
  ∃ x ∈ L, InstanceRep nodes heap x.«instance».val I

/-! ## The places states read -/

/-- Every state is of an instance, and reads only places that `Q` says of it. -/
def RdSound (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (L : List eval.query.world.Reached) (Q : Instance → Place → Prop) : Prop :=
  ∀ x ∈ L, ∃ J, InstanceRep nodes heap x.«instance».val J ∧ ∀ ρ, Holds ps x.reads ρ → Q J ρ

/-- Every place that `Q` says of an instance is read by a state of it. -/
def RdComplete (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (L : List eval.query.world.Reached) (Q : Instance → Place → Prop) : Prop :=
  ∀ J ρ, Q J ρ → ∃ x ∈ L, InstanceRep nodes heap x.«instance».val J ∧ Holds ps x.reads ρ

theorem rdSound_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {L : List eval.query.world.Reached} {Q : Instance → Place → Prop}
    (he : HeapExtends heap heap') (hp : ps <+: ps') (hr : ReadsAll ps L)
    (h : RdSound nodes heap ps L Q) : RdSound nodes heap' ps' L Q := by
  intro x hx
  obtain ⟨J, hJ, hq⟩ := h x hx
  exact ⟨J, gv_instanceRep_ext he hJ, fun ρ hρ => hq ρ ((holds_iff hp (hr x hx)).mp hρ)⟩

theorem rdComplete_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {L : List eval.query.world.Reached} {Q : Instance → Place → Prop}
    (he : HeapExtends heap heap') (hp : ps <+: ps') (h : RdComplete nodes heap ps L Q) :
    RdComplete nodes heap' ps' L Q := by
  intro J ρ hq
  obtain ⟨x, hx, hJ, hh⟩ := h J ρ hq
  exact ⟨x, hx, gv_instanceRep_ext he hJ, holds_mono hp hh⟩

theorem rdSound_imp {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {L : List eval.query.world.Reached} {Q Q' : Instance → Place → Prop}
    (hQ : ∀ J ρ, Q J ρ → Q' J ρ) (h : RdSound nodes heap ps L Q) : RdSound nodes heap ps L Q' :=
  fun x hx => by
    obtain ⟨J, hJ, hq⟩ := h x hx
    exact ⟨J, hJ, fun ρ hρ => hQ J ρ (hq ρ hρ)⟩

theorem rdComplete_imp {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {L : List eval.query.world.Reached} {Q Q' : Instance → Place → Prop}
    (hQ : ∀ J ρ, Q' J ρ → Q J ρ) (h : RdComplete nodes heap ps L Q) :
    RdComplete nodes heap ps L Q' := fun J ρ hq => h J ρ (hQ J ρ hq)

theorem rdSound_nil {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {Q : Instance → Place → Prop} : RdSound nodes heap ps [] Q := fun x hx => by cases hx

/-- Merged states read what the states of both lists read, by instance. -/
theorem rdSound_merge {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {L A B : List eval.query.world.Reached} {QA QB : Instance → Place → Prop}
    (hRd : ∀ a ρ, RdI ps L a ρ ↔ RdI ps A a ρ ∨ RdI ps B a ρ)
    (hins : ∀ x, x ∈ insts L ↔ x ∈ insts A ∨ x ∈ insts B)
    (hA : RdSound nodes heap ps A QA) (hB : RdSound nodes heap ps B QB) :
    RdSound nodes heap ps L (fun J ρ => QA J ρ ∨ QB J ρ) := by
  intro x hx
  have hJx : ∃ J, InstanceRep nodes heap x.«instance».val J := by
    rcases (hins _).mp (mem_insts.mpr ⟨x, hx, rfl⟩) with h | h
    · obtain ⟨z, hz, e⟩ := mem_insts.mp h
      obtain ⟨J, hJ, -⟩ := hA z hz
      exact ⟨J, e ▸ hJ⟩
    · obtain ⟨z, hz, e⟩ := mem_insts.mp h
      obtain ⟨J, hJ, -⟩ := hB z hz
      exact ⟨J, e ▸ hJ⟩
  obtain ⟨J, hJ⟩ := hJx
  refine ⟨J, hJ, fun ρ hρ => ?_⟩
  rcases (hRd _ ρ).mp ⟨x, hx, rfl, hρ⟩ with ⟨z, hz, e, hh⟩ | ⟨z, hz, e, hh⟩
  · obtain ⟨J', hJ', hq⟩ := hA z hz
    rw [e] at hJ'
    rw [Lists.instanceFun hJ _ hJ']
    exact Or.inl (hq ρ hh)
  · obtain ⟨J', hJ', hq⟩ := hB z hz
    rw [e] at hJ'
    rw [Lists.instanceFun hJ _ hJ']
    exact Or.inr (hq ρ hh)

theorem rdComplete_merge {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {L A B : List eval.query.world.Reached} {QA QB : Instance → Place → Prop}
    (hRd : ∀ a ρ, RdI ps L a ρ ↔ RdI ps A a ρ ∨ RdI ps B a ρ)
    (hA : RdComplete nodes heap ps A QA) (hB : RdComplete nodes heap ps B QB) :
    RdComplete nodes heap ps L (fun J ρ => QA J ρ ∨ QB J ρ) := by
  intro J ρ hq
  have : ∃ z : eval.query.world.Reached, InstanceRep nodes heap z.«instance».val J ∧
      RdI ps L z.«instance».val ρ := by
    rcases hq with hq | hq
    · obtain ⟨z, hz, hJ, hh⟩ := hA J ρ hq
      exact ⟨z, hJ, (hRd _ ρ).mpr (Or.inl ⟨z, hz, rfl, hh⟩)⟩
    · obtain ⟨z, hz, hJ, hh⟩ := hB J ρ hq
      exact ⟨z, hJ, (hRd _ ρ).mpr (Or.inr ⟨z, hz, rfl, hh⟩)⟩
  obtain ⟨z, hJ, x, hx, e, hh⟩ := this
  exact ⟨x, hx, by rw [e]; exact hJ, hh⟩

/-- What the states `states` before `k` read on a way through one more part, `P` of the instance
of the state and what it reads. -/
def SQ (nodes : List ir.program.Node) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached)
    (P : Instance → (Place → Prop) → Instance → Place → Prop) (k : Nat) (J : Instance)
    (ρ : Place) : Prop :=
  ∃ k' < k, ∃ x I, states[k']? = some x ∧ InstanceRep nodes heap0 x.«instance».val I ∧
    P I (Holds ps0 x.reads) J ρ

theorem sq_zero {nodes : List ir.program.Node} {heap0 : eval.heap.Heap} {ps0 : List Place}
    {states : List eval.query.world.Reached}
    {P : Instance → (Place → Prop) → Instance → Place → Prop} {J : Instance} {ρ : Place} :
    ¬ SQ nodes heap0 ps0 states P 0 J ρ := by
  rintro ⟨k', hk', -⟩
  omega

theorem sq_mono {nodes : List ir.program.Node} {heap0 : eval.heap.Heap} {ps0 : List Place}
    {states : List eval.query.world.Reached}
    {P : Instance → (Place → Prop) → Instance → Place → Prop} {k k' : Nat} (hk : k ≤ k')
    {J : Instance} {ρ : Place} (h : SQ nodes heap0 ps0 states P k J ρ) :
    SQ nodes heap0 ps0 states P k' J ρ := by
  obtain ⟨k'', hk'', h⟩ := h
  exact ⟨k'', by omega, h⟩

/-- One more state. -/
theorem sq_succ {nodes : List ir.program.Node} {heap0 : eval.heap.Heap} {ps0 : List Place}
    {states : List eval.query.world.Reached}
    {P : Instance → (Place → Prop) → Instance → Place → Prop} {k : Nat}
    {y : eval.query.world.Reached} {I : Instance} (hy : states[k]? = some y)
    (hI : InstanceRep nodes heap0 y.«instance».val I) {J : Instance} {ρ : Place} :
    SQ nodes heap0 ps0 states P (k + 1) J ρ ↔
      SQ nodes heap0 ps0 states P k J ρ ∨ P I (Holds ps0 y.reads) J ρ := by
  constructor
  · rintro ⟨k', hk', x, I', hx, hxI, hP⟩
    by_cases hkk : k' < k
    · exact Or.inl ⟨k', hkk, x, I', hx, hxI, hP⟩
    · have : k' = k := by omega
      subst this
      rw [hy] at hx
      cases hx
      rw [Lists.instanceFun hI _ hxI]
      exact Or.inr hP
  · rintro (h | h)
    · exact sq_mono (by omega) h
    · exact ⟨k, by omega, y, I, hy, hI, h⟩

/-- What a way through the application `n` of the instance `I` to `J` reads: what the way to `I`
reads (`B`) and the place of the application. -/
def AppRd (w : World) (I : Instance) (n : Nat) (B : Place → Prop) (J : Instance)
    (ρ : Place) : Prop :=
  ∃ l e, w.ctx.evidence.application I.definition n = some (l, e) ∧
    MayOut w ⟨I.frameOf l, e⟩ (.val (.inst J)) ∧ J.path = I.path ++ [.application n] ∧
    (B ρ ∨ ρ = ⟨I.frameOf l, e⟩)

/-- What `app_children` gives, as the places its states read. -/
theorem app_rd {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps ps0 : List Place}
    {w : World} {I : Instance} {n : Nat} {s : eval.query.world.Reached}
    {out : List eval.query.world.Reached} (hp0 : ps0 <+: ps) (hs0 : ReadsOk ps0 s.reads)
    (hcov : Covers nodes heap ps (AppOf w I n) out)
    (hrd : ∀ x ∈ out, ∀ ρ, Holds ps x.reads ρ ↔ Holds ps s.reads ρ ∨
      ∃ l e, w.ctx.evidence.application I.definition n = some (l, e) ∧ ρ = ⟨I.frameOf l, e⟩) :
    RdSound nodes heap ps out (AppRd w I n (Holds ps0 s.reads)) ∧
      RdComplete nodes heap ps out (AppRd w I n (Holds ps0 s.reads)) := by
  have hsx : ∀ ρ, Holds ps s.reads ρ ↔ Holds ps0 s.reads ρ := fun ρ => holds_iff hp0 hs0
  refine ⟨fun x hx => ?_, fun J ρ hq => ?_⟩
  · obtain ⟨J, hJ, l, e, he, hm, hpth⟩ := hcov.2.1 x hx
    refine ⟨J, hJ, fun ρ hρ => ⟨l, e, he, hm, hpth, ?_⟩⟩
    rcases (hrd x hx ρ).mp hρ with h | ⟨l', e', he', rfl⟩
    · exact Or.inl ((hsx ρ).mp h)
    · rw [he] at he'
      simp only [Option.some.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact Or.inr rfl
  · obtain ⟨l, e, he, hm, hpth, hρ⟩ := hq
    obtain ⟨x, hx, hJ⟩ := hcov.2.2 J ⟨l, e, he, hm, hpth⟩
    refine ⟨x, hx, hJ, (hrd x hx ρ).mpr ?_⟩
    rcases hρ with h | rfl
    · exact Or.inl ((hsx ρ).mpr h)
    · exact Or.inr ⟨l, e, he, rfl⟩

/-- The way through the application `n`, as `SQ` takes it. -/
abbrev AppP (w : World) (n : Nat) : Instance → (Place → Prop) → Instance → Place → Prop :=
  fun I B => AppRd w I n B

/-! ## `app_step` -/

/-- The invariant of the loop of `app_step`. -/
abbrev AppStepInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (n : Nat)
    (q : WTup (eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached × eval.table.KeyTable ×
      Option eval.outcome.Place × Usize)) : Prop :=
  ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (next : alloc.vec.Vec eval.query.world.Reached) (index : eval.table.KeyTable)
    (need : Option eval.outcome.Place) (k : Usize) (ps' : List Place),
    q = tup W' (heap', next, index, need, k) ∧ k.val ≤ states.length ∧
    Stp nodes w wid T W0 heap0 ps0 W' heap' ps' ∧
    load W' heap' ps' ≤ (appF g)^[k.val] (load W0 heap0 ps0) ∧
    IndexOk next.val index ∧ ReadsAll ps' next.val ∧
    (∀ x ∈ next.val, ∃ J, InstanceRep nodes heap' x.«instance».val J ∧
      ∃ I, StateOf nodes heap0 states I ∧ AppOf w I n J) ∧
    (need = none → ∀ k' x I J, k' < k.val → states[k']? = some x →
      InstanceRep nodes heap0 x.«instance».val I → AppOf w I n J →
      ∃ z ∈ next.val, InstanceRep nodes heap' z.«instance».val J) ∧
    (∀ p, need = some p → ∃ σ, PlaceRep nodes heap' p σ ∧
      (∃ I, StateOf nodes heap0 states I ∧ ∃ l e,
        w.ctx.evidence.application I.definition n = some (l, e) ∧ σ = ⟨I.frameOf l, e⟩) ∧
      Unfin W' ps' σ) ∧
    next.val.length ≤ heap'.cells.val.length ∧
    RdSound nodes heap' ps' next.val (SQ nodes heap0 ps0 states (AppP w n) k.val) ∧
    (need = none → RdComplete nodes heap' ps' next.val (SQ nodes heap0 ps0 states (AppP w n) k.val)) ∧
    (CellsSmall heap0 → CellsSmall heap')

/-- What the loop of `app_step` gives. -/
abbrev AppStepDone (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (n : Nat) (B : Nat)
    (q : WTup (eval.heap.Heap × alloc.vec.Vec eval.query.world.Reached ×
      Option eval.outcome.Place)) : Prop :=
  ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (next : alloc.vec.Vec eval.query.world.Reached) (need : Option eval.outcome.Place)
    (ps' : List Place),
    q = tup W' (heap', next, need) ∧ Stp nodes w wid T W0 heap0 ps0 W' heap' ps' ∧
    load W' heap' ps' ≤ B ∧ ReadsAll ps' next.val ∧
    (∀ x ∈ next.val, ∃ J, InstanceRep nodes heap' x.«instance».val J ∧
      ∃ I, StateOf nodes heap0 states I ∧ AppOf w I n J) ∧
    (need = none → ∀ I J, StateOf nodes heap0 states I → AppOf w I n J →
      ∃ z ∈ next.val, InstanceRep nodes heap' z.«instance».val J) ∧
    (∀ p, need = some p → ∃ σ, PlaceRep nodes heap' p σ ∧
      (∃ I, StateOf nodes heap0 states I ∧ ∃ l e,
        w.ctx.evidence.application I.definition n = some (l, e) ∧ σ = ⟨I.frameOf l, e⟩) ∧
      Unfin W' ps' σ) ∧
    next.val.length ≤ heap'.cells.val.length ∧
    RdSound nodes heap' ps' next.val (SQ nodes heap0 ps0 states (AppP w n) states.length) ∧
    (need = none →
      RdComplete nodes heap' ps' next.val (SQ nodes heap0 ps0 states (AppP w n) states.length)) ∧
    (CellsSmall heap0 → CellsSmall heap')

/-- **The loop of `app_step`**: the instances at the application `n` of every state, merged, until a
state whose application has no record yet. -/
theorem app_step_loop_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W0 : eval.query.world.World}
    (hc : WCtx nodes W0.ctx w) {heap0 : eval.heap.Heap} {ps0 : List Place} {T : List Key}
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T)
    {states : Slice eval.query.world.Reached}
    (hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap0 x.«instance».val I)
    (hsr : ReadsAll ps0 states.val) (hsl : states.val.length ≤ load W0 heap0 ps0)
    {n : Usize} (hn : n.val < nameLimit)
    (hroom : 4 * loopF (appF g) (load W0 heap0 ps0) + 3 ≤ Usize.max)
    {index : eval.table.KeyTable} (hix : index.entries.val = []) (hwix : WfKeyTable index) :
    eval.query.world.World.app_step_loop W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 states n (alloc.vec.Vec.new _) index none 0#usize
      ⦃ AppStepDone nodes w wid T W0 heap0 ps0 states.val n.val
        (loopF (appF g) (load W0 heap0 ps0)) ⦄ := by
  have hF := grows_appF hg
  set L0 := load W0 heap0 ps0 with hL0
  set B := loopF (appF g) L0 with hB
  have hLB : L0 ≤ B := (grows_loopF hF).2 L0
  unfold eval.query.world.World.app_step_loop
  apply loop.spec_decr_nat
    (measure := fun q => if (wx q).2.2.2.1.isSome then 0
      else states.val.length + 1 - (wx q).2.2.2.2.val)
    (inv := AppStepInv nodes w wid T g W0 heap0 ps0 states.val n.val)
  · rintro x ⟨W1, heap1, next, idx, need, k, ps1, rfl, hk, hS1, hl1, hI1, hrs, hsnd, hcmp, hneed,
      hnl, hsd, hcp, hsm1⟩
    dsimp only [tup]
    unfold eval.query.world.World.app_step_loop.body
    have hlB : load W1 heap1 ps1 ≤ B := hl1.trans (loop_le hF (hk.trans hsl))
    cases need with
    | some p =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨W1, heap1, next, some p, ps1, rfl, hS1, hlB, hrs, hsnd, fun h => (nomatch h), hneed,
        hnl, rdSound_imp (fun J ρ h => sq_mono hk h) hsd, fun h => (nomatch h), hsm1⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : k < Slice.len states
      · simp only [hlt, ↓reduceIte]
        have hlt' : k.val < states.val.length := by simpa using hlt
        obtain ⟨y, hy⟩ : ∃ y, states.val[k.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
        rw [slice_index_ok hy, bind_ok]
        have hym := List.mem_of_getElem? hy
        obtain ⟨I, hI⟩ := hst y hym
        have hI1' := gv_instanceRep_ext hS1.ext hI
        have hc1 : WCtx nodes W1.ctx w := hS1.ctx ▸ hc
        have hA : appF g (load W1 heap1 ps1) ≤ B :=
          iterate_succ_le hF hl1 (show k.val + 1 ≤ L0 by omega)
        step with app_children_spec E hg hK hwe hc1 hS1.wf hS1.rep hI1'
          (readsOk_mono hS1.pre (hsr y hym)) hn (by omega) as ⟨r3, W2, heap2, hpost⟩
        obtain ⟨ps2, hS2, hl2, hok, herr, hsm2⟩ := hpost
        dsimp only at hS2 hl2 hok herr hsm2
        have hl2B : load W2 heap2 ps2 ≤ B := hl2.trans hA
        have hext : HeapExtends heap1 heap2 := hS2.ext
        have hcl : heap1.cells.val.length ≤ heap2.cells.val.length := hext.1.length_le
        have hL2 : heap2.cells.val.length + ps2.length ≤ load W2 heap2 ps2 := by unfold load; omega
        have hl2k : load W2 heap2 ps2 ≤ (appF g)^[k.val + 1] L0 := by
          rw [Function.iterate_succ_apply']; exact hl2.trans (hF.1 hl1)
        obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize)
          (by simp; omega)
        have hk2' : k2.val = k.val + 1 := by simpa using hk2v
        have hyS : StateOf nodes heap0 states.val I := ⟨y, hym, hI⟩
        cases r3 with
        | Ok c =>
          obtain ⟨⟨hcr, hcs, hcc⟩, hcl2, hcrd⟩ := hok c rfl
          dsimp only
          step with merge_spec next idx c hI1 (readsAll_mono hS2.pre hrs) hcr (by omega) as
            ⟨r4, hI2, hrs2, hset2, hlen2, hrdi2⟩
          obtain ⟨next2, idx2⟩ := r4
          dsimp only at hI2 hrs2 hset2 hlen2
          show (do
            let (next1, index1, need1) ← (ok (next2, idx2, none) : Result _)
            let k2 ← k + 1#usize
            ok (cont (tup W2 (heap2, next1, index1, need1, k2)))) ⦃ _ ⦄
          rw [bind_ok]
          show (do
            let k2 ← k + 1#usize
            ok (cont (tup W2 (heap2, next2, idx2, (none : Option eval.outcome.Place), k2)))) ⦃ _ ⦄
          rw [hk2, bind_ok, spec_ok]
          obtain ⟨hm1, hm2⟩ := merged hset2
          have hsnd2 : ∀ x ∈ next2.val, ∃ J, InstanceRep nodes heap2 x.«instance».val J ∧
              ∃ I, StateOf nodes heap0 states.val I ∧ AppOf w I n.val J := by
            intro x hx
            obtain ⟨z, hz, e⟩ := hm1 x hx
            rcases hz with hz | hz
            · obtain ⟨J, hJ, hJI⟩ := hsnd z hz
              exact ⟨J, e ▸ gv_instanceRep_ext hext hJ, hJI⟩
            · obtain ⟨J, hJ, hJa⟩ := hcs z hz
              exact ⟨J, e ▸ hJ, I, hyS, hJa⟩
          have hpre02 : ps0 <+: ps2 := hS1.pre.trans hS2.pre
          obtain ⟨hcS, hcC⟩ := app_rd (s := y) hpre02 (hsr y hym) ⟨hcr, hcs, hcc⟩ hcrd
          have hsd1 := rdSound_mono hext hS2.pre hrs hsd
          have hcp1 := rdComplete_mono hext hS2.pre (hcp rfl)
          have hsucc : ∀ J ρ, SQ nodes heap0 ps0 states.val (AppP w n.val) k2.val J ρ ↔
              SQ nodes heap0 ps0 states.val (AppP w n.val) k.val J ρ ∨
                AppRd w I n.val (Holds ps0 y.reads) J ρ := fun J ρ => by
            rw [hk2']; exact sq_succ hy hI
          refine ⟨⟨W2, heap2, next2, idx2, none, k2, ps2, rfl, by omega, hS1.trans hS2,
            by rw [hk2']; exact hl2k, hI2, hrs2, hsnd2, fun _ k' x I' J hk' hx hxI hJ => ?_,
            fun p hp => (nomatch hp), ?_,
            rdSound_imp (fun J ρ h => (hsucc J ρ).mpr h) (rdSound_merge hrdi2 hset2 hsd1 hcS),
            fun _ => rdComplete_imp (fun J ρ h => (hsucc J ρ).mp h)
              (rdComplete_merge hrdi2 hcp1 hcC), fun h => hsm2 (hsm1 h)⟩, ?_⟩
          · by_cases hkk : k' < k.val
            · obtain ⟨z, hz, hzJ⟩ := hcmp rfl k' x I' J hkk hx hxI hJ
              obtain ⟨y', hy', e⟩ := hm2 z (Or.inl hz)
              exact ⟨y', hy', e ▸ gv_instanceRep_ext hext hzJ⟩
            · have : k' = k.val := by omega
              subst this
              rw [hy] at hx
              cases hx
              have hII := Lists.instanceFun hI _ hxI
              subst hII
              obtain ⟨z, hz, hzJ⟩ := hcc J hJ
              obtain ⟨y', hy', e⟩ := hm2 z (Or.inr hz)
              exact ⟨y', hy', e ▸ hzJ⟩
          · exact states_length hI2 fun x hx => by
              obtain ⟨J, hJ, -⟩ := hsnd2 x hx
              exact ⟨J, hJ⟩
          · show (if (none : Option eval.outcome.Place).isSome = true then 0
              else states.val.length + 1 - k2.val) < (if (none : Option eval.outcome.Place).isSome = true
              then 0 else states.val.length + 1 - k.val)
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
        | Err q =>
          obtain ⟨σ, hpσ, ⟨l, e, he, rfl⟩, hu⟩ := herr q rfl
          dsimp only
          rw [bind_ok]
          show (do
            let k2 ← k + 1#usize
            ok (cont (tup W2 (heap2, next, idx, some q, k2)))) ⦃ _ ⦄
          rw [hk2, bind_ok, spec_ok]
          refine ⟨⟨W2, heap2, next, idx, some q, k2, ps2, rfl, by omega, hS1.trans hS2,
            by rw [hk2']; exact hl2k, hI1, readsAll_mono hS2.pre hrs, fun x hx => ?_,
            fun h => (nomatch h), fun p hp => ?_, by omega,
            rdSound_imp (fun J ρ h => sq_mono (by omega) h) (rdSound_mono hext hS2.pre hrs hsd),
            fun h => (nomatch h), fun h => hsm2 (hsm1 h)⟩, ?_⟩
          · obtain ⟨J, hJ, hJI⟩ := hsnd x hx
            exact ⟨J, gv_instanceRep_ext hext hJ, hJI⟩
          · cases hp
            exact ⟨_, hpσ, ⟨I, hyS, l, e, he, rfl⟩, hu⟩
          · show (if (some q).isSome = true then 0 else states.val.length + 1 - k2.val) <
              (if (none : Option eval.outcome.Place).isSome = true then 0
              else states.val.length + 1 - k.val)
            simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hke : k.val = states.val.length := by
          have : ¬ k.val < states.val.length := by simpa using hlt
          omega
        refine ⟨W1, heap1, next, none, ps1, rfl, hS1, hlB, hrs, hsnd, fun _ I J hsI hJ => ?_,
          fun p hp => (nomatch hp), hnl, by rw [← hke]; exact hsd, fun h => (by rw [← hke]; exact hcp h),
          hsm1⟩
        obtain ⟨x, hx, hxI⟩ := hsI
        obtain ⟨k', hk'⟩ := List.getElem?_of_mem hx
        exact hcmp rfl k' x I J (by rw [hke]; exact (List.getElem?_eq_some_iff.mp hk').1) hk' hxI hJ
  · obtain ⟨hix', hwix'⟩ := And.intro hix hwix
    exact ⟨W0, heap0, alloc.vec.Vec.new _, index, none, 0#usize, ps0, rfl, by simp,
      Stp.refl hw0 h0, by simp, indexOk_new hix' hwix', fun y hy => by simp at hy,
      fun y hy => by simp at hy, fun _ k' x I J hk => by simp at hk, fun p hp => (nomatch hp),
      by simp, rdSound_nil, fun _ J ρ h => absurd h sq_zero, id⟩

/-- **`World::app_step`**: the instances at the application `n` of every state, merged; or the place
of the application of a state, when its record is not known. -/
theorem app_step_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {states : Slice eval.query.world.Reached}
    (hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap x.«instance».val I)
    (hsr : ReadsAll ps states.val) (hsl : states.val.length ≤ load W heap ps)
    {n : Usize} (hn : n.val < nameLimit)
    (hroom : 4 * loopF (appF g) (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.app_step W heap states n ⦃ q =>
      WalkPost nodes w wid T (loopF (appF g)) W heap ps
        (fun heap' ps' (next : alloc.vec.Vec eval.query.world.Reached) =>
          Covers nodes heap' ps' (fun J => ∃ I, StateOf nodes heap states.val I ∧ AppOf w I n.val J)
            next.val ∧ next.val.length ≤ heap'.cells.val.length ∧
            RdSound nodes heap' ps' next.val (SQ nodes heap ps states.val (AppP w n.val) states.val.length) ∧
            RdComplete nodes heap' ps' next.val
              (SQ nodes heap ps states.val (AppP w n.val) states.val.length))
        (fun σ => ∃ I, StateOf nodes heap states.val I ∧ ∃ l e,
          w.ctx.evidence.application I.definition n.val = some (l, e) ∧ σ = ⟨I.frameOf l, e⟩) q ⦄ := by
  unfold eval.query.world.World.app_step
  step with new_spec as ⟨index, hix, hwix⟩
  refine spec_bind (app_step_loop_spec E hg hK hwe hc hw h hst hsr hsl hn hroom hix hwix) ?_
  rintro _ ⟨W', heap', next, need, ps', rfl, hS, hl, hrs, hsnd, hcmp, hneed, hnl, hsd, hcp, hsm⟩
  cases need with
  | none =>
    show (ok (core.result.Result.Ok next, W', heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps', hS, hl, fun r hr => ?_, fun e he => (by cases he), hsm⟩
    injection hr with hr
    subst hr
    refine ⟨⟨hrs, hsnd, fun J ⟨I, hI, hJ⟩ => hcmp rfl I J hI hJ⟩, hnl, hsd, hcp rfl⟩
  | some q =>
    show (ok (core.result.Result.Err q, W', heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps', hS, hl, fun r hr => (by cases hr), fun e he => ?_, hsm⟩
    injection he with he
    subst he
    exact hneed _ rfl

/-! ## `row_step` -/

/-- **`World::merge`** of states that `Q` covers into states each of an instance that `P` holds of:
each merged state is of an instance that `P` or `Q` holds of, keeps the instances before, and has
every instance that `Q` holds of. -/
theorem merge_cover_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {P Q : Instance → Prop} (next : alloc.vec.Vec eval.query.world.Reached)
    (index : eval.table.KeyTable) (c : alloc.vec.Vec eval.query.world.Reached)
    (hI : IndexOk next.val index) (hr : ReadsAll ps next.val)
    (hsn : ∀ x ∈ next.val, ∃ J, InstanceRep nodes heap x.«instance».val J ∧ P J)
    (hc : Covers nodes heap ps Q c.val)
    (hroom : next.val.length + c.val.length + 2 * ps.length + 2 ≤ Usize.max) :
    eval.query.world.World.merge next index c ⦃ r => IndexOk r.1.val r.2 ∧ ReadsAll ps r.1.val ∧
      (∀ x ∈ r.1.val, ∃ J, InstanceRep nodes heap x.«instance».val J ∧ (P J ∨ Q J)) ∧
      (∀ z ∈ next.val, ∃ y ∈ r.1.val, y.«instance».val = z.«instance».val) ∧
      (∀ J, Q J → ∃ y ∈ r.1.val, InstanceRep nodes heap y.«instance».val J) ∧
      r.1.val.length ≤ heap.cells.val.length ∧
      (∀ a ρ, RdI ps r.1.val a ρ ↔ RdI ps next.val a ρ ∨ RdI ps c.val a ρ) ∧
      (∀ x, x ∈ insts r.1.val ↔ x ∈ insts next.val ∨ x ∈ insts c.val) ⦄ := by
  refine spec_mono (merge_spec next index c hI hr hc.1 hroom) ?_
  rintro ⟨next2, idx2⟩ ⟨hI2, hrs2, hset2, -, hrdi⟩
  dsimp only at hI2 hrs2 hset2 ⊢
  obtain ⟨hm1, hm2⟩ := merged hset2
  have hsnd : ∀ x ∈ next2.val, ∃ J, InstanceRep nodes heap x.«instance».val J ∧ (P J ∨ Q J) := by
    intro x hx
    obtain ⟨z, hz, e⟩ := hm1 x hx
    rcases hz with hz | hz
    · obtain ⟨J, hJ, hP⟩ := hsn z hz
      exact ⟨J, e ▸ hJ, Or.inl hP⟩
    · obtain ⟨J, hJ, hQ⟩ := hc.2.1 z hz
      exact ⟨J, e ▸ hJ, Or.inr hQ⟩
  refine ⟨hI2, hrs2, hsnd, fun z hz => hm2 z (Or.inl hz), fun J hJ => ?_,
    states_length (nodes := nodes) hI2 fun x hx => ?_, hrdi, hset2⟩
  · obtain ⟨z, hz, hzJ⟩ := hc.2.2 J hJ
    obtain ⟨y, hy, e⟩ := hm2 z (Or.inr hz)
    exact ⟨y, hy, e ▸ hzJ⟩
  · obtain ⟨J, hJ, -⟩ := hsnd x hx
    exact ⟨J, hJ⟩

/-- An instance at the row `[label l, position j]` of the instance `I`, or when `wild` and `j ≥ 1`
also at the position `0`. -/
def RowStepOf (w : World) (I : Instance) (l : Nat) (j : Usize) (wild : Bool) (J : Instance) :
    Prop :=
  RowOf w I l (some j) J ∨ (wild = true ∧ 1 ≤ j.val ∧ RowOf w I l (some 0#usize) J)

/-- The load after one state of `row_step`: `list_read`, then `row_children` twice. -/
def rowStF (g : Nat → Nat) (n : Nat) : Nat := rowF g (rowF g (n + 5))

theorem grows_rowStF {g : Nat → Nat} (hg : Grows g) : Grows (rowStF g) := by
  have hR := grows_rowF hg
  refine ⟨fun a b h => hR.1 (hR.1 (by omega)), fun n => ?_⟩
  have h1 := hR.2 (n + 5)
  have h2 := hR.2 (rowF g (n + 5))
  unfold rowStF; omega

/-- What a way through the row `[label l, position j]` of the instance `I` (when `wild` and `j ≥ 1`
also through the position `0`) to `J` reads. -/
def RowStepRd (w : World) (I : Instance) (l : Nat) (j : Usize) (wild : Bool) (B : Place → Prop)
    (J : Instance) (ρ : Place) : Prop :=
  RowRd w I l (some j) B J ρ ∨ (wild = true ∧ 1 ≤ j.val ∧ RowRd w I l (some 0#usize) B J ρ)

/-- The way through a row, as `SQ` takes it. -/
abbrev RowP (w : World) (l : Nat) (j : Usize) (wild : Bool) :
    Instance → (Place → Prop) → Instance → Place → Prop :=
  fun I B => RowStepRd w I l j wild B

/-- What reading the list of rows `l` of the instance `I` on a way reads (`UnitReads.list`): what
the way to `I` reads (`B`) and the list, when reading a unit along a path reads it. -/
def ListRd (w : World) (I : Instance) (l : Nat) (B : Place → Prop) (ρ : Place) : Prop :=
  ∃ D m, w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧
    w.RowsRead I l m ∧ (B ρ ∨ ρ = ⟨I.frame l, m.expr⟩)

/-- The list read, as `SQ` takes it (at any instance). -/
abbrev ListP (w : World) (l : Nat) : Instance → (Place → Prop) → Instance → Place → Prop :=
  fun I B _ ρ => ListRd w I l B ρ

/-- The instance at which `SQ` of `ListP` is taken. -/
abbrev J0 : Instance := .mk 0 [] []

theorem rowRd_congr {w : World} {I : Instance} {l : Nat} {k : Option Usize}
    {B B' : Place → Prop} (h : ∀ ρ, B ρ ↔ B' ρ) {J : Instance} {ρ : Place} :
    RowRd w I l k B J ρ ↔ RowRd w I l k B' J ρ := by
  unfold RowRd
  simp only [h]

/-- What `row_children` gives, as the places its states read. -/
theorem row_rd {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps ps0 psc : List Place}
    {w : World} {I : Instance} {l : Nat} {k : Option Usize} {s : eval.query.world.Reached}
    {out : List eval.query.world.Reached} {P : Instance → Prop}
    (hp0 : ps0 <+: psc) (hs0 : ReadsOk ps0 s.reads) (hcov : Covers nodes heap ps P out)
    (h1 : ∀ y ∈ out, ∀ J, InstanceRep nodes heap y.«instance».val J → ∀ ρ,
      Holds ps y.reads ρ → RowRd w I l k (Holds psc s.reads) J ρ)
    (h2 : ∀ J ρ, RowRd w I l k (Holds psc s.reads) J ρ →
      ∃ y ∈ out, InstanceRep nodes heap y.«instance».val J ∧ Holds ps y.reads ρ) :
    RdSound nodes heap ps out (RowRd w I l k (Holds ps0 s.reads)) ∧
      RdComplete nodes heap ps out (RowRd w I l k (Holds ps0 s.reads)) := by
  have hsx : ∀ ρ, Holds psc s.reads ρ ↔ Holds ps0 s.reads ρ := fun ρ => holds_iff hp0 hs0
  refine ⟨fun y hy => ?_, fun J ρ hq => h2 J ρ ((rowRd_congr hsx).mpr hq)⟩
  obtain ⟨J, hJ, -⟩ := hcov.2.1 y hy
  exact ⟨J, hJ, fun ρ hρ => (rowRd_congr hsx).mp (h1 y hy J hJ ρ hρ)⟩

/-- What `list_read` gives, as the places of the set. -/
theorem list_rd {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps ps0 : List Place}
    {w : World} {I : Instance} {l : Nat} {s : eval.query.world.Reached}
    {lists lists' : eval.query.table.IdSet} {o : Option eval.outcome.Place}
    (hp0 : ps0 <+: ps) (hs0 : ReadsOk ps0 s.reads) (hRP : RowsPlace nodes w heap I l o)
    {xs xs' : List Nat} (hxs : IdSetRep lists xs) (hxs' : IdSetRep lists' xs')
    (hn : o = none → xs' = xs)
    (hsm : ∀ p, o = some p → ∃ π i sx, PlaceRep nodes heap p π ∧ ps[i]? = some π ∧
      IdSetRep s.reads sx ∧ ∀ x, x ∈ xs' ↔ x ∈ xs ∨ x ∈ sx ∨ x = i) (ρ : Place) :
    Holds ps lists' ρ ↔ Holds ps lists ρ ∨ ListRd w I l (Holds ps0 s.reads) ρ := by
  have hsx : Holds ps s.reads ρ ↔ Holds ps0 s.reads ρ := holds_iff hp0 hs0
  cases o with
  | none =>
    have e := hn rfl
    subst e
    rw [holds_copy hxs hxs']
    refine ⟨Or.inl, fun h => h.elim id fun ⟨D, m, hD, hm, hr, _⟩ => absurd hr (hRP D m hD hm)⟩
  | some p =>
    obtain ⟨D, m, hD, hm, hRR, hpp⟩ := hRP
    obtain ⟨π, i, sx, hpπ, hi, hsxr, hmem⟩ := hsm p rfl
    have e := Lists.placeFun hpp hpπ
    subst e
    constructor
    · rintro ⟨k, hk, hkρ⟩
      rw [idsOf_eq hxs'] at hk
      rcases (hmem k).mp hk with hk | hk | rfl
      · exact Or.inl ⟨k, by rw [idsOf_eq hxs]; exact hk, hkρ⟩
      · exact Or.inr ⟨D, m, hD, hm, hRR, Or.inl (hsx.mp ⟨k, by rw [idsOf_eq hsxr]; exact hk, hkρ⟩)⟩
      · rw [hi] at hkρ
        cases hkρ
        exact Or.inr ⟨D, m, hD, hm, hRR, Or.inr rfl⟩
    · rintro (⟨k, hk, hkρ⟩ | ⟨D', m', hD', hm', -, hρ⟩)
      · rw [idsOf_eq hxs] at hk
        exact ⟨k, by rw [idsOf_eq hxs']; exact (hmem k).mpr (Or.inl hk), hkρ⟩
      · rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rcases hρ with h | rfl
        · obtain ⟨k, hk, hkρ⟩ := hsx.mpr h
          rw [idsOf_eq hsxr] at hk
          exact ⟨k, by rw [idsOf_eq hxs']; exact (hmem k).mpr (Or.inr (Or.inl hk)), hkρ⟩
        · exact ⟨i, by rw [idsOf_eq hxs']; exact (hmem i).mpr (Or.inr (Or.inr rfl)), hi⟩

/-- The invariant of the loop of `row_step`. -/
abbrev RowStepInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (l : Nat) (j : Usize) (wild : Bool)
    (lists : eval.query.table.IdSet)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × eval.table.KeyTable × Usize) : Prop :=
  ∃ ps', q.2.2.2.2.2.val ≤ states.length ∧ Stp nodes w wid T W0 heap0 ps0 q.1 q.2.1 ps' ∧
    load q.1 q.2.1 ps' ≤ (rowStF g)^[q.2.2.2.2.2.val] (load W0 heap0 ps0) ∧
    ReadsOk ps' q.2.2.1 ∧ IndexOk q.2.2.2.1.val q.2.2.2.2.1 ∧ ReadsAll ps' q.2.2.2.1.val ∧
    (∀ x ∈ q.2.2.2.1.val, ∃ J, InstanceRep nodes q.2.1 x.«instance».val J ∧
      ∃ I, StateOf nodes heap0 states I ∧ RowStepOf w I l j wild J) ∧
    (∀ k' x I J, k' < q.2.2.2.2.2.val → states[k']? = some x →
      InstanceRep nodes heap0 x.«instance».val I → RowStepOf w I l j wild J →
      ∃ z ∈ q.2.2.2.1.val, InstanceRep nodes q.2.1 z.«instance».val J) ∧
    q.2.2.2.1.val.length ≤ q.2.1.cells.val.length ∧
    (∀ ρ, Holds ps' q.2.2.1 ρ ↔ Holds ps0 lists ρ ∨
      SQ nodes heap0 ps0 states (ListP w l) q.2.2.2.2.2.val J0 ρ) ∧
    RdSound nodes q.2.1 ps' q.2.2.2.1.val (SQ nodes heap0 ps0 states (RowP w l j wild) q.2.2.2.2.2.val) ∧
    RdComplete nodes q.2.1 ps' q.2.2.2.1.val
      (SQ nodes heap0 ps0 states (RowP w l j wild) q.2.2.2.2.2.val) ∧
    (CellsSmall heap0 → CellsSmall q.2.1)

/-- What `row_step` gives. -/
def RowStepPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (l : Nat) (j : Usize) (wild : Bool)
    (lists : eval.query.table.IdSet) (B : Nat)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', Stp nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    ReadsOk ps' q.2.2.2 ∧
    (∀ r, q.1 = .Ok r →
      Covers nodes q.2.2.1 ps' (fun J => ∃ I, StateOf nodes heap0 states I ∧
        RowStepOf w I l j wild J) r.val ∧ r.val.length ≤ q.2.2.1.cells.val.length ∧
      (∀ ρ, Holds ps' q.2.2.2 ρ ↔ Holds ps0 lists ρ ∨
        SQ nodes heap0 ps0 states (ListP w l) states.length J0 ρ) ∧
      RdSound nodes q.2.2.1 ps' r.val (SQ nodes heap0 ps0 states (RowP w l j wild) states.length) ∧
      RdComplete nodes q.2.2.1 ps' r.val
        (SQ nodes heap0 ps0 states (RowP w l j wild) states.length)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧
      (∃ I, StateOf nodes heap0 states I ∧ RowDem w I l σ) ∧ Unfin q.2.1 ps' σ) ∧
    (CellsSmall heap0 → CellsSmall q.2.2.1)

/-- **`World::row_step`**: the rows `[label l, position j]` of every state (when `wild` and `j ≥ 1`
also at the position `0`), merged; or the list or an element of it of a state, when its record is not
known. -/
theorem row_step_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {states : Slice eval.query.world.Reached}
    (hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap x.«instance».val I)
    (hsr : ReadsAll ps states.val) (hsl : states.val.length ≤ load W heap ps)
    {l : Usize} (hl : l.val < nameLimit) (j : Usize) (wild : Bool)
    {lists : eval.query.table.IdSet} (hls : ReadsOk ps lists)
    (hroom : 4 * loopF (rowStF g) (load W heap ps) + 8 ≤ Usize.max) :
    eval.query.world.World.row_step W heap states l j wild lists ⦃
      RowStepPost nodes w wid T W heap ps states.val l.val j wild lists
        (loopF (rowStF g) (load W heap ps)) ⦄ := by
  have hF := grows_rowStF hg
  have hRF := grows_rowF hg
  have hLB : load W heap ps ≤ loopF (rowStF g) (load W heap ps) := (grows_loopF hF).2 _
  unfold eval.query.world.World.row_step
  step with new_spec as ⟨index, hix, hwix⟩
  unfold eval.query.world.World.row_step_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × eval.table.KeyTable × Usize =>
      states.val.length + 1 - q.2.2.2.2.2.val)
    (inv := RowStepInv nodes w wid T g W heap ps states.val l.val j wild lists)
  · rintro ⟨W1, heap1, lists1, next, idx, k⟩ ⟨ps1, hk, hS1, hl1, hls1, hI1, hrs, hsnd, hcmp, hnl,
      hLs, hsd, hcp, hsm1⟩
    dsimp only at hk hS1 hl1 hls1 hI1 hrs hsnd hcmp hnl hLs hsd hcp hsm1 ⊢
    unfold eval.query.world.World.row_step_loop.body
    have hl1B : load W1 heap1 ps1 ≤ loopF (rowStF g) (load W heap ps) := hl1.trans (loop_le hF (hk.trans hsl))
    by_cases hlt : k < Slice.len states
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < states.val.length := by simpa using hlt
      obtain ⟨y, hy⟩ : ∃ y, states.val[k.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [slice_index_ok hy, bind_ok]
      have hym := List.mem_of_getElem? hy
      obtain ⟨I, hI⟩ := hst y hym
      have hyS : StateOf nodes heap states.val I := ⟨y, hym, hI⟩
      have hFB : rowStF g (load W1 heap1 ps1) ≤ loopF (rowStF g) (load W heap ps) :=
        iterate_succ_le hF hl1 (show k.val + 1 ≤ load W heap ps by omega)
      have hFk : rowStF g (load W1 heap1 ps1) ≤ (rowStF g)^[k.val + 1] (load W heap ps) := by
        rw [Function.iterate_succ_apply']; exact hF.1 hl1
      have hc1 : WCtx nodes W1.ctx w := hS1.ctx ▸ hc
      have hreq1 : RequestRep heap1 W1.ctx.request w.ctx.req := by
        rw [hS1.ctx]; exact gv_requestRep_ext hS1.ext hreq
      have hI1' := gv_instanceRep_ext hS1.ext hI
      step with list_read_spec hwe hc1 hreq1 hS1.wf hS1.rep hI1'
        (readsOk_mono hS1.pre (hsr y hym)) hl hls1 (by omega) as ⟨W2, heap2, lists2, ps2, hS2, hl2,
          hsmL, hls2, o2, hRP2, xs2, xs2', hxs2, hxs2', hn2, hsm2⟩
      have hL2 : ∀ ρ, Holds ps2 lists2 ρ ↔ Holds ps lists ρ ∨
          SQ nodes heap ps states.val (ListP w l.val) (k.val + 1) J0 ρ := fun ρ => by
        have a1 := list_rd (w := w) (hS1.pre.trans hS2.pre) (hsr y hym) hRP2 hxs2 hxs2' hn2 hsm2 ρ
        have a2 : Holds ps2 lists1 ρ ↔ Holds ps1 lists1 ρ := holds_iff hS2.pre hls1
        have a3 := hLs ρ
        have a4 : SQ nodes heap ps states.val (ListP w l.val) (k.val + 1) J0 ρ ↔
            SQ nodes heap ps states.val (ListP w l.val) k.val J0 ρ ∨
              ListRd w I l.val (Holds ps y.reads) ρ := sq_succ hy hI
        rw [a1, a2, a3, a4, or_assoc]
      have hc2 : WCtx nodes W2.ctx w := hS2.ctx ▸ hc1
      have hreq2 : RequestRep heap2 W2.ctx.request w.ctx.req := by
        rw [hS2.ctx]; exact gv_requestRep_ext hS2.ext hreq1
      have hI2' := gv_instanceRep_ext hS2.ext hI1'
      have hr2 : rowF g (load W2 heap2 ps2) ≤ rowF g (load W1 heap1 ps1 + 5) := hRF.1 hl2
      have hr2' : rowF g (load W1 heap1 ps1 + 5) ≤ rowStF g (load W1 heap1 ps1) := hRF.2 _
      step with row_children_spec E hg hK hwe hc2 hreq2 hS2.wf hS2.rep hI2'
        (readsOk_mono (hS1.pre.trans hS2.pre) (hsr y hym)) hl (some j) (by omega) as
        ⟨r1, W3, heap3, hpost3⟩
      obtain ⟨ps3, hS3, hl3, hok3, herr3, hsm3⟩ := hpost3
      dsimp only at hS3 hl3 hok3 herr3 hsm3
      have hsm13 : CellsSmall heap → CellsSmall heap3 := fun h => hsm3 (hsmL (hsm1 h))
      have hS13 := (hS1.trans hS2).trans hS3
      have hext13 : HeapExtends heap1 heap3 := heapExtends_trans hS2.ext hS3.ext
      have hl3F : load W3 heap3 ps3 ≤ rowF g (load W1 heap1 ps1 + 5) := hl3.trans hr2
      have hL3 : heap3.cells.val.length + ps3.length ≤ load W3 heap3 ps3 := by unfold load; omega
      have hnl3 : next.val.length ≤ heap3.cells.val.length := hnl.trans hext13.1.length_le
      cases r1 with
      | Err q =>
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        obtain ⟨σ, hpσ, hD, hu⟩ := herr3 q rfl
        refine ⟨ps3, hS13, show load W3 heap3 ps3 ≤ loopF (rowStF g) (load W heap ps) by omega, readsOk_mono hS3.pre hls2, fun r hr => (by cases hr),
          fun e he => ?_, hsm13⟩
        injection he with he
        subst he
        exact ⟨σ, hpσ, ⟨I, hyS, hD⟩, hu⟩
      | Ok val =>
        rw [branch_ok', bind_ok]
        obtain ⟨hcov, hcl, hq1, hq2⟩ := hok3 val rfl
        obtain ⟨hcS, hcC⟩ := row_rd (s := y) (hS1.pre.trans hS2.pre) (hsr y hym) hcov hq1 hq2
        have hsd3 := rdSound_mono hext13 (hS2.pre.trans hS3.pre) hrs hsd
        have hcp3 := rdComplete_mono hext13 (hS2.pre.trans hS3.pre) hcp
        have hsnd3 : ∀ x ∈ next.val, ∃ J, InstanceRep nodes heap3 x.«instance».val J ∧
            ∃ I, StateOf nodes heap states.val I ∧ RowStepOf w I l.val j wild J := by
          intro x hx
          obtain ⟨J, hJ, hJI⟩ := hsnd x hx
          exact ⟨J, gv_instanceRep_ext hext13 hJ, hJI⟩
        step with merge_cover_spec next idx val hI1 (readsAll_mono (hS2.pre.trans hS3.pre) hrs)
          hsnd3 hcov (by omega) as ⟨next1, idx1, hI4, hrs4, hsn4, hkeep4, hcmp4, hlen4, hrdi4,
            hins4⟩
        have hS4m := rdSound_merge hrdi4 hins4 hsd3 hcS
        have hC4m := rdComplete_merge hrdi4 hcp3 hcC
        have hL3 : ∀ ρ, Holds ps3 lists2 ρ ↔ Holds ps lists ρ ∨
            SQ nodes heap ps states.val (ListP w l.val) (k.val + 1) J0 ρ := fun ρ => by
          rw [holds_iff hS3.pre hls2]; exact hL2 ρ
        have hsn4' : ∀ x ∈ next1.val, ∃ J, InstanceRep nodes heap3 x.«instance».val J ∧
            ∃ I, StateOf nodes heap states.val I ∧ RowStepOf w I l.val j wild J := by
          intro x hx
          obtain ⟨J, hJ, hJ'⟩ := hsn4 x hx
          rcases hJ' with hJ' | hJ'
          · exact ⟨J, hJ, hJ'⟩
          · exact ⟨J, hJ, I, hyS, Or.inl hJ'⟩
        have hcmpOld : ∀ k' x I' J, k' < k.val → states.val[k']? = some x →
            InstanceRep nodes heap x.«instance».val I' → RowStepOf w I' l.val j wild J →
            ∃ z ∈ next1.val, InstanceRep nodes heap3 z.«instance».val J := by
          intro k' x I' J hk' hx hxI hJ
          obtain ⟨z, hz, hzJ⟩ := hcmp k' x I' J hk' hx hxI hJ
          obtain ⟨y', hy', e⟩ := hkeep4 z hz
          exact ⟨y', hy', e ▸ gv_instanceRep_ext hext13 hzJ⟩
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        by_cases hwj : wild = true ∧ 1 ≤ j.val
        · obtain ⟨rfl, hj1⟩ := hwj
          have hj : (j >= 1#usize) = True := by simp; scalar_tac
          simp only [hj, ↓reduceIte]
          have hc3 : WCtx nodes W3.ctx w := hS3.ctx ▸ hc2
          have hreq3 : RequestRep heap3 W3.ctx.request w.ctx.req := by
            rw [hS3.ctx]; exact gv_requestRep_ext hS3.ext hreq2
          have hI3' := gv_instanceRep_ext hS3.ext hI2'
          have hr3 : rowF g (load W3 heap3 ps3) ≤ rowStF g (load W1 heap1 ps1) := hRF.1 hl3F
          step with row_children_spec E hg hK hwe hc3 hreq3 hS3.wf hS3.rep hI3'
            (readsOk_mono ((hS1.pre.trans hS2.pre).trans hS3.pre) (hsr y hym)) hl
            (some 0#usize) (by omega) as ⟨r5, W4, heap4, hpost4⟩
          obtain ⟨ps4, hS4, hl4, hok4, herr4, hsm4⟩ := hpost4
          dsimp only at hS4 hl4 hok4 herr4 hsm4
          have hS14 := hS13.trans hS4
          have hl4B : load W4 heap4 ps4 ≤ rowStF g (load W1 heap1 ps1) := hl4.trans hr3
          have hL4 : heap4.cells.val.length + ps4.length ≤ load W4 heap4 ps4 := by
            unfold load; omega
          have hext34 : HeapExtends heap3 heap4 := hS4.ext
          cases r5 with
          | Err q =>
            rw [branch_err', bind_ok]
            simp only [from_residual_err', bind_ok, spec_ok]
            obtain ⟨σ, hpσ, hD, hu⟩ := herr4 q rfl
            refine ⟨ps4, hS14, show load W4 heap4 ps4 ≤ loopF (rowStF g) (load W heap ps) by omega, readsOk_mono (hS3.pre.trans hS4.pre) hls2,
              fun r hr => (by cases hr), fun e he => ?_, fun h => hsm4 (hsm13 h)⟩
            injection he with he
            subst he
            exact ⟨σ, hpσ, ⟨I, hyS, hD⟩, hu⟩
          | Ok val1 =>
            rw [branch_ok', bind_ok]
            obtain ⟨hcov1, hcl1, hq1', hq2'⟩ := hok4 val1 rfl
            obtain ⟨hcS', hcC'⟩ := row_rd (s := y)
              ((hS1.pre.trans hS2.pre).trans hS3.pre) (hsr y hym) hcov1 hq1' hq2'
            have hsn4e : ∀ x ∈ next1.val, ∃ J, InstanceRep nodes heap4 x.«instance».val J ∧
                ∃ I, StateOf nodes heap states.val I ∧ RowStepOf w I l.val j true J := by
              intro x hx
              obtain ⟨J, hJ, hJI⟩ := hsn4' x hx
              exact ⟨J, gv_instanceRep_ext hext34 hJ, hJI⟩
            have hlen4' : next1.val.length ≤ heap4.cells.val.length :=
              hlen4.trans hext34.1.length_le
            step with merge_cover_spec next1 idx1 val1 hI4 (readsAll_mono hS4.pre hrs4)
              hsn4e hcov1 (by omega) as ⟨next2, idx2, hI6, hrs6, hsn6, hkeep6, hcmp6, hlen6,
                hrdi6, hins6⟩
            have hS6m := rdSound_merge hrdi6 hins6
              (rdSound_mono hext34 hS4.pre hrs4 hS4m) hcS'
            have hC6m := rdComplete_merge hrdi6 (rdComplete_mono hext34 hS4.pre hC4m) hcC'
            rw [hk1, bind_ok, spec_ok]
            refine ⟨⟨ps4, show k1.val ≤ states.val.length by omega, hS14,
              show load W4 heap4 ps4 ≤ (rowStF g)^[k1.val] (load W heap ps) by
                rw [hk1']; exact hl4B.trans hFk,
              readsOk_mono (hS3.pre.trans hS4.pre) hls2, hI6, hrs6, fun x hx => ?_,
              fun k' x I' J hk' hx hxI hJ => ?_, hlen6, fun ρ => ?_,
              rdSound_imp (fun J ρ h => ?_) hS6m, rdComplete_imp (fun J ρ h => ?_) hC6m,
              fun h => hsm4 (hsm13 h)⟩,
              show states.val.length + 1 - k1.val < states.val.length + 1 - k.val by omega⟩
            · obtain ⟨J, hJ, hJ'⟩ := hsn6 x hx
              rcases hJ' with hJ' | hJ'
              · exact ⟨J, hJ, hJ'⟩
              · exact ⟨J, hJ, I, hyS, Or.inr ⟨rfl, hj1, hJ'⟩⟩
            · change k' < k1.val at hk'
              by_cases hkk : k' < k.val
              · obtain ⟨z, hz, hzJ⟩ := hcmpOld k' x I' J hkk hx hxI hJ
                obtain ⟨y', hy', e⟩ := hkeep6 z hz
                exact ⟨y', hy', e ▸ gv_instanceRep_ext hext34 hzJ⟩
              · have : k' = k.val := by omega
                subst this
                rw [hy] at hx
                cases hx
                have hII := Lists.instanceFun hI _ hxI
                subst hII
                rcases hJ with hJ | ⟨-, -, hJ⟩
                · obtain ⟨z, hz, hzJ⟩ := hcmp4 J hJ
                  obtain ⟨y', hy', e⟩ := hkeep6 z hz
                  exact ⟨y', hy', e ▸ gv_instanceRep_ext hext34 hzJ⟩
                · exact hcmp6 J hJ
            · rw [hk1', holds_iff hS4.pre (readsOk_mono hS3.pre hls2)]
              exact hL3 ρ
            · rw [hk1', sq_succ hy hI]
              rcases h with (h | h) | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨rfl, hj1, h⟩)
            · rw [hk1', sq_succ hy hI] at h
              rcases h with h | h | ⟨-, -, h⟩
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
        · have hrest : ∀ J, ¬ (wild = true ∧ 1 ≤ j.val ∧ RowOf w I l.val (some 0#usize) J) :=
            fun J hJ => hwj ⟨hJ.1, hJ.2.1⟩
          have hj' : wild = true → ¬ (j >= 1#usize) := fun hw' h' => hwj ⟨hw', by scalar_tac⟩
          by_cases hw' : wild = true
          all_goals (first
            | rw [ite_eq_left hw', ite_eq_right (hj' hw')]
            | rw [ite_eq_right hw'])
          all_goals
            rw [hk1, bind_ok, spec_ok]
            refine ⟨⟨ps3, show k1.val ≤ states.val.length by omega, hS13,
              show load W3 heap3 ps3 ≤ (rowStF g)^[k1.val] (load W heap ps) by
                rw [hk1']; exact hl3F.trans (hr2'.trans hFk),
              readsOk_mono hS3.pre hls2, hI4, hrs4, hsn4', fun k' x I' J hk' hx hxI hJ => ?_,
              hlen4, fun ρ => by rw [hk1']; exact hL3 ρ,
              rdSound_imp (fun J ρ h => ?_) hS4m, rdComplete_imp (fun J ρ h => ?_) hC4m, hsm13⟩,
              show states.val.length + 1 - k1.val < states.val.length + 1 - k.val by omega⟩
            rotate_left
            · rw [hk1', sq_succ hy hI]
              rcases h with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · rw [hk1', sq_succ hy hI] at h
              rcases h with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd ⟨h.1, h.2.1⟩ hwj
            change k' < k1.val at hk'
            by_cases hkk : k' < k.val
            · exact hcmpOld k' x I' J hkk hx hxI hJ
            · have : k' = k.val := by omega
              subst this
              rw [hy] at hx
              cases hx
              have hII := Lists.instanceFun hI _ hxI
              subst hII
              rcases hJ with hJ | hJ
              · exact hcmp4 J hJ
              · exact absurd hJ (hrest J)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hke : k.val = states.val.length := by
        have : ¬ k.val < states.val.length := by simpa using hlt
        omega
      refine ⟨ps1, hS1, hl1B, hls1, fun r hr => ?_, fun e he => (by cases he), hsm1⟩
      injection hr with hr
      subst hr
      refine ⟨⟨hrs, hsnd, fun J ⟨I', ⟨x, hx, hxI⟩, hJ⟩ => ?_⟩, hnl, by rw [← hke]; exact hLs,
        by rw [← hke]; exact hsd, by rw [← hke]; exact hcp⟩
      obtain ⟨k', hk'⟩ := List.getElem?_of_mem hx
      exact hcmp k' x I' J (by rw [hke]; exact (List.getElem?_eq_some_iff.mp hk').1) hk' hxI hJ
  · exact ⟨ps, by simp, Stp.refl hw h, by simp, hls, indexOk_new hix hwix, fun y hy => by simp at hy,
      fun y hy => by simp at hy, fun k' x I J hk => by simp at hk, by simp,
      fun ρ => by simp [sq_zero], rdSound_nil, fun J ρ h => absurd h sq_zero, id⟩

end Lemma.Link.QueryWorld
