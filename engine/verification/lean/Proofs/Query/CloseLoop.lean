module
public import Proofs.Query.ClosureProjection
public import Proofs.Query.WalkDirect

public import Proofs.Query.CloseCalls
public import Proofs.Steps.GivenAccess
public import Proofs.Steps.GivenArg
public import Proofs.Steps.GivenRequest
public import Proofs.Encode.IntakePaths
public import Proofs.Heap.Intern
public import Proofs.Heap.Parts
public import Proofs.QueryFiniteWorlds
public import Proofs.Query.GraphGivensLoop
public import Proofs.Query.WorldRepMono
import all Aeneas.Data.List.List
public import Proofs.CommonRust

/-! **`close`** (`machine.rs`) on the contracts of the calls of the world (`CloseCalls`): from the
place of an entry of `total`, the places of `Pending` or `Reaches` and the `given`s among them that
no argument binds (`ClosedRep`), or a stop for the indices.

The machine keeps the places met that the closure follows (`places`), those still to visit
(`work`), the `given`s of the places visited, and the ways followed. Every place met is of the
closure; every place visited has every place it reads that the closure follows among the places
met, and its `given` among the `given`s; every way followed and done has its own places handled and
the ways before it followed. When no place is left to visit, the places met are the closure. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link.WorldStorage Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Link.CloseLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.CloseCalls
open Lemma.Link.WorldId (from_err)

/-! ## The closure -/

/-- The places that the closure follows from a read: every place for `Reaches`, those that may have
a `present` source for `Pending`. -/
def Follow (w : World) : eval.query.machine.Closure → Place → Prop
  | .Reaches, _ => True
  | .Pending, ρ => MayBePresent w ρ

theorem closes_here {w : World} {π : Place} {k : eval.query.machine.Closure}
    (h : Follow w k π) : Closes w π k π := by
  cases k with
  | Reaches => exact Reaches.here
  | Pending => exact Pending.here h

theorem closes_read {w : World} {π ρ ρ' : Place} {k : eval.query.machine.Closure}
    (h : Closes w π k ρ) (hr : MayRead' w ρ ρ') (hf : Follow w k ρ') : Closes w π k ρ' := by
  cases k with
  | Reaches => exact Reaches.read h hr
  | Pending => exact Pending.read h hr hf

theorem closes_reaches {w : World} {π ρ : Place} {k : eval.query.machine.Closure}
    (h : Closes w π k ρ) : Reaches w π ρ := by
  cases k with
  | Reaches => exact h
  | Pending =>
    induction h with
    | here _ => exact Reaches.here
    | read _ hr _ ih => exact Reaches.read ih hr

/-- The union of the ordinary closures of the selected starting places. -/
def FromRoots (w : World) (roots : Place → Prop) (k : eval.query.machine.Closure)
    (ρ : Place) : Prop := ∃ σ, roots σ ∧ Closes w σ k ρ

theorem FromRoots.single (w : World) (π : Place) (k : eval.query.machine.Closure) :
    FromRoots w (Eq π) k = Closes w π k := by
  funext ρ
  exact propext (by simp [FromRoots])

theorem FromRoots.read {w : World} {roots : Place → Prop} {k : eval.query.machine.Closure}
    {ρ σ : Place} (h : FromRoots w roots k ρ) (hr : MayRead' w ρ σ) (hf : Follow w k σ) :
    FromRoots w roots k σ := by
  obtain ⟨p,hp,hc⟩ := h
  exact ⟨p,hp,closes_read hc hr hf⟩

theorem FromRoots.reached {w : World} {roots : Place → Prop} {k : eval.query.machine.Closure}
    {π ρ : Place} (h : FromRoots w roots k ρ) (subset : ∀ p, roots p → Reaches w π p) :
    Reaches w π ρ := by
  obtain ⟨p,hp,hc⟩ := h
  have reaches := closes_reaches hc
  clear hc
  induction reaches with
  | here => exact subset _ hp
  | read _ hr ih => exact Reaches.read ih hr

/-! ## The state of the machine -/

/-- A place among the places of the ids `xs`. -/
def InC (xs : List Nat) (ps : List Place) (ρ : Place) : Prop := ∃ j ∈ xs, ps[j]? = some ρ

/-- The place of an id is among the places met when the closure follows it. -/
def Handled (w : World) (k : eval.query.machine.Closure) (xs : List Nat) (ps : List Place)
    (i : Nat) : Prop :=
  ∀ ρ, ps[i]? = some ρ → Follow w k ρ → InC xs ps ρ

/-- The table of the ways followed holds the ways `fs`. -/
def FolRep (t : eval.table.KeyTable) (fs : List Nat) : Prop :=
  WfKeyTable t ∧ fs.Nodup ∧ ∀ a b d, keyGet t a b d ≠ none ↔ (a ∈ fs ∧ b = 0 ∧ d = 0)

/-- The own places of a way. -/
def WayOwn (ws : eval.query.ways.Ways) (a i : Nat) : Prop :=
  ∃ wy, ws.ways.val[a]? = some wy ∧ i ∈ wy.own.items.val.map (·.val)

/-- The ways before a way. -/
def WayBefore (ws : eval.query.ways.Ways) (a b : Nat) : Prop :=
  ∃ wy, ws.ways.val[a]? = some wy ∧ b ∈ wy.before.items.val.map (·.val)

/-- **The state of the machine** of a closure `k` from `roots` in the world `w` of `c`: `xs` the ids of
the places met, `fs` the ways followed, `pend` the ways followed whose places are not met yet, and
`cur` the place under visit, not done yet, and `fresh` the place under visit whose `given` is not
added yet. -/
structure MInv (c : Ctx) (roots : Place → Prop) (k : eval.query.machine.Closure)
    (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (xs fs pend cur fresh : List Nat)
    (M : eval.query.machine.Machine) : Prop where
  closure : M.out.closure = k
  places : IdSetRep M.out.places xs
  lt : ∀ i ∈ xs, i < ps.length
  closes : ∀ i ∈ xs, ∀ ρ, ps[i]? = some ρ → FromRoots (c.widening c.ann) roots k ρ
  workNd : (M.work.val.map (·.val)).Nodup
  workIn : ∀ i ∈ M.work.val.map (·.val), i ∈ xs
  done : ∀ i ∈ xs, i ∉ M.work.val.map (·.val) → i ∉ cur → ∀ ρ, ps[i]? = some ρ →
    (∀ ρ', MayRead' (c.widening c.ann) ρ ρ' → Follow (c.widening c.ann) k ρ' → InC xs ps ρ') ∧
    (∀ Φ l fb, ρ = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
      ∃ g ∈ M.out.givens.val, ps[g.place.val]? = some ρ)
  givens : ∀ g ∈ M.out.givens.val, g.place.val ∈ xs ∧
    g.place.val ∉ M.work.val.map (·.val) ∧ g.place.val ∉ fresh ∧
    GivenRep c vals heap ps (c.widening c.ann) g
  givensNd : (M.out.givens.val.map (·.place.val)).Nodup
  followed : FolRep M.followed fs
  folLt : ∀ a ∈ fs, a < ws.ways.val.length
  folOk : ∀ a ∈ fs, a ∉ pend →
    (∀ i, WayOwn ws a i → Handled (c.widening c.ann) k xs ps i) ∧ ∀ b, WayBefore ws a b → b ∈ fs

/-! ## Growth of the world -/

theorem inC_mono {xs : List Nat} {ps ps' : List Place} (hp : ps <+: ps') {ρ : Place}
    (h : InC xs ps ρ) : InC xs ps' ρ := by
  obtain ⟨j, hj, hjp⟩ := h
  exact ⟨j, hj, QueryWays.pre_get hp hjp⟩

theorem givenRep_mono {c : Ctx} {vals : List eval.request.ReqVal} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {w : World} (hh : HeapExtends heap heap') (hp : ps <+: ps')
    {g : eval.query.machine.GivenAt} (h : GivenRep c vals heap ps w g) :
    GivenRep c vals heap' ps' w g := by
  obtain ⟨Φ, l, fb, hps, harg, hpath, hd, hl, hf, hsup, hopen⟩ := h
  refine ⟨Φ, l, fb, QueryWays.pre_get hp hps, harg, Lemma.Link.HeapSpec.pathRep_mono hh hpath, hd, hl, hf, ?_, hopen⟩
  cases hs : g.supplied with
  | none => rw [hs] at hsup; exact hsup
  | some v =>
    rw [hs] at hsup
    obtain ⟨rv, hrv, hrep⟩ := hsup
    exact ⟨rv, hrv, heapExtends_reqVal hh hrep⟩

theorem wayOwn_old {ws ws' : eval.query.ways.Ways} (hp : ws.ways.val <+: ws'.ways.val) {a i : Nat}
    (ha : a < ws.ways.val.length) (h : WayOwn ws' a i) : WayOwn ws a i := by
  obtain ⟨wy, hwy, hi⟩ := h
  exact ⟨wy, QueryWays.pre_get_lt hp ha hwy, hi⟩

theorem wayBefore_old {ws ws' : eval.query.ways.Ways} (hp : ws.ways.val <+: ws'.ways.val)
    {a b : Nat} (ha : a < ws.ways.val.length) (h : WayBefore ws' a b) : WayBefore ws a b := by
  obtain ⟨wy, hwy, hb⟩ := h
  exact ⟨wy, QueryWays.pre_get_lt hp ha hwy, hb⟩

theorem wayOwn_lt {ws : eval.query.ways.Ways} {n : Nat} (hw : WaysWf ws n) {a i : Nat}
    (h : WayOwn ws a i) : i < n := by
  obtain ⟨wy, hwy, hi⟩ := h
  obtain ⟨⟨xs, hxs, hx⟩, -⟩ := hw a wy hwy
  exact hx i (by rw [← hxs.1]; exact hi)

/-- The state of the machine is kept by a call on the world. -/
theorem MInv.mono {nodes : List ir.program.Node} {c : Ctx} {roots : Place → Prop}
    {k : eval.query.machine.Closure} {vals : List eval.request.ReqVal}
    {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    {xs fs pend cur fresh : List Nat} {M : eval.query.machine.Machine}
    (h : MInv c roots k vals heap ps W.ways xs fs pend cur fresh M)
    (hW : WorldRep nodes c (wide c) W heap ps) (hst : WStep nodes c W heap ps W' heap' ps') :
    MInv c roots k vals heap' ps' W'.ways xs fs pend cur fresh M := by
  have hpl := hst.places.length_le
  have hget : ∀ i, i < ps.length → ps'[i]? = ps[i]? := fun i hi => by
    obtain ⟨t, ht⟩ := hst.places
    rw [← ht, List.getElem?_append_left hi]
  refine ⟨h.closure, h.places, fun i hi => (h.lt i hi).trans_le hpl, fun i hi ρ hρ => ?_,
    h.workNd, h.workIn, fun i hi hw hc ρ hρ => ?_, fun g hg => ?_, h.givensNd, h.followed,
    fun a ha => (h.folLt a ha).trans_le hst.ways.length_le, fun a ha hp => ?_⟩
  · rw [hget i (h.lt i hi)] at hρ
    exact h.closes i hi ρ hρ
  · rw [hget i (h.lt i hi)] at hρ
    obtain ⟨h1, h2⟩ := h.done i hi hw hc ρ hρ
    refine ⟨fun ρ' hr hf => inC_mono hst.places (h1 ρ' hr hf), fun Φ l fb he hb => ?_⟩
    obtain ⟨g, hg, hgp⟩ := h2 Φ l fb he hb
    exact ⟨g, hg, QueryWays.pre_get hst.places hgp⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.givens g hg
    exact ⟨h1, h2, h3, givenRep_mono hst.heap hst.places h4⟩
  · obtain ⟨h1, h2⟩ := h.folOk a ha hp
    have hal := h.folLt a ha
    refine ⟨fun i hi ρ hρ hf => ?_, fun b hb => h2 b (wayBefore_old hst.ways hal hb)⟩
    have hio := wayOwn_old hst.ways hal hi
    have hil : i < ps.length := wayOwn_lt hW.ways hio
    rw [hget i hil] at hρ
    exact inC_mono hst.places (h1 i hio ρ hρ hf)

/-- What the machine `M'` holds after `M`: more places met, the new ones to visit after the others,
and the same `given`s. -/
def Grows (xs : List Nat) (M M' : eval.query.machine.Machine) (xs' : List Nat) : Prop :=
  (∃ ys, xs' = xs ++ ys ∧ M'.work.val.map (·.val) = M.work.val.map (·.val) ++ ys) ∧
    M'.out.givens = M.out.givens

theorem Grows.refl (xs : List Nat) (M : eval.query.machine.Machine) : Grows xs M M xs :=
  ⟨⟨[], by simp, by simp⟩, rfl⟩

theorem Grows.trans {xs xs' xs'' : List Nat} {M M' M'' : eval.query.machine.Machine}
    (a : Grows xs M M' xs') (b : Grows xs' M' M'' xs'') : Grows xs M M'' xs'' := by
  obtain ⟨⟨ys, hx, hw⟩, hg⟩ := a
  obtain ⟨⟨ys', hx', hw'⟩, hg'⟩ := b
  exact ⟨⟨ys ++ ys', by rw [hx', hx, List.append_assoc], by rw [hw', hw, List.append_assoc]⟩,
    hg'.trans hg⟩

theorem inC_grow {xs xs' : List Nat} {ps : List Place} {ρ : Place} (hx : ∃ ys, xs' = xs ++ ys)
    (h : InC xs ps ρ) : InC xs' ps ρ := by
  obtain ⟨ys, rfl⟩ := hx
  obtain ⟨j, hj, hjp⟩ := h
  exact ⟨j, List.mem_append_left _ hj, hjp⟩

/-! ## Small facts -/

theorem nodup_sub_len_le {xs ys : List Nat} (hnd : xs.Nodup) (h : ∀ i ∈ xs, i ∈ ys) :
    xs.length ≤ ys.length := (hnd.subperm h).length_le

/-- The room of the ids of places: at most one more than `storage::room` allows. -/
theorem xs_room {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps) {xs : List Nat}
    (hnd : xs.Nodup) (h : ∀ i ∈ xs, i < ps.length) : xs.length + 2 ≤ Usize.max / 4 := by
  have h1 := Lemma.Link.HeapSpec.nodup_length_le_of_lt hnd h
  have h2 := hW.placesRoom
  have : Usize.max ≥ 2 ^ 31 := by scalar_tac
  omega

/-! ## The ways followed -/

theorem folRep_entries {t : eval.table.KeyTable} {fs : List Nat} (h : FolRep t fs) :
    t.entries.val.length ≤ fs.length := by
  obtain ⟨hw, -, hk⟩ := h
  have hsub : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) ⊆
      fs.map fun a => (a, 0, 0) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ha, hb, hc⟩ := (hk _ _ _).mp (QueryTable.keyGet_entry he)
    exact List.mem_map.mpr ⟨_, ha, by simp [hb, hc]⟩
  have := (hw.1.subperm hsub).length_le
  simpa using this

/-- `KeyTable::insert` of a way: followed, and new when it was not. -/
theorem folRep_insert_spec {t : eval.table.KeyTable} {fs : List Nat} (h : FolRep t fs) (a : Usize)
    (hroom : fs.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert t (a, 0#usize, 0#usize) 0#usize ⦃ r =>
      r.1 = decide (a.val ∉ fs) ∧ FolRep r.2 (if a.val ∈ fs then fs else fs ++ [a.val]) ⦄ := by
  have hent := folRep_entries h
  obtain ⟨hw, hnd, hk⟩ := h
  refine spec_mono (insert_spec t (a, 0#usize, 0#usize) 0#usize hw (fun _ => by omega)) ?_
  rintro ⟨added, t'⟩ ⟨hins, hw'⟩
  have hget := keyGet_inserted hins
  rcases hins with ⟨rfl, hnew, -⟩ | ⟨rfl, ⟨e, he, hek⟩, rfl⟩
  · have hnot : a.val ∉ fs := by
      intro hm
      obtain ⟨e, he, h1, h2, h3⟩ := QueryTable.entry_of_keyGet ((hk _ 0 0).mpr ⟨hm, rfl, rfl⟩)
      exact hnew e he (Prod.ext (usize_ext h1) (Prod.ext (usize_ext h2) (usize_ext h3)))
    refine ⟨by simp [hnot], ?_⟩
    simp only [hnot, ↓reduceIte]
    refine ⟨hw', List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
      fun x hx y hy hxy => by simp at hy; subst hy hxy; exact hnot hx⟩, fun x b d => ?_⟩
    have hz : (0#usize : Usize).val = 0 := by simp
    have hg := hget x b d
    dsimp only at hg
    rw [hz] at hg
    rw [hg]
    by_cases hab : a.val = x ∧ 0 = b ∧ 0 = d
    · obtain ⟨rfl, rfl, rfl⟩ := hab
      simp
    · simp only [hab, ↓reduceIte, Option.or_none]
      rw [hk x b d]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨ha, hb, hc⟩; exact ⟨Or.inl ha, hb, hc⟩
      · rintro ⟨ha | ha, hb, hc⟩
        · exact ⟨ha, hb, hc⟩
        · exact absurd ⟨ha.symm, hb.symm, hc.symm⟩ hab
  · have hin : a.val ∈ fs := by
      have := QueryTable.keyGet_entry he
      rw [hek] at this
      exact ((hk _ _ _).mp this).1
    refine ⟨by simp [hin], ?_⟩
    simp only [hin, ↓reduceIte]
    exact ⟨hw, hnd, hk⟩

/-- **`Machine::push_ways`**: the ways of a set followed, those not followed before pushed on the
stack in the order of the set. -/
theorem push_ways_spec {M : eval.query.machine.Machine} {fs : List Nat}
    (hf : FolRep M.followed fs) {ways : eval.query.table.IdSet} {ys : List Nat}
    (hys : IdSetRep ways ys) {N : Nat} (hfN : ∀ a ∈ fs, a < N) (hyN : ∀ a ∈ ys, a < N)
    (hN : N ≤ heapRoom + 1) (stack : alloc.vec.Vec Usize)
    (hstack : stack.val.length ≤ fs.length) :
    eval.query.machine.Machine.try_push_ways Lemma.Link.QueryTable.directIds M ways stack () ⦃ r => r.1 = .Ok () ∧ ∃ new,
      FolRep r.2.1.followed (fs ++ new) ∧
      r.2.2.1.val.map (·.val) = stack.val.map (·.val) ++ new ∧
      (∀ a, a ∈ new ↔ a ∈ ys ∧ a ∉ fs) ∧
      r.2.1 = { M with followed := r.2.1.followed } ⦄ := by
  unfold eval.query.machine.Machine.try_push_ways eval.query.machine.Machine.try_push_ways_loop
  have hlen : ways.items.val.length = ys.length := by rw [← hys.1, List.length_map]
  have hysl := Lemma.Link.HeapSpec.nodup_length_le_of_lt hys.2.1 hyN
  have hfsl := Lemma.Link.HeapSpec.nodup_length_le_of_lt hf.2.1 hfN
  have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
  have h1 : (1#usize : Usize).val = 1 := by simp
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.machine.Machine × alloc.vec.Vec Usize × Unit × Usize) =>
      ys.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ ys.length ∧ ∃ new, FolRep q.1.followed (fs ++ new) ∧
      q.2.1.val.map (·.val) = stack.val.map (·.val) ++ new ∧
      (∀ a, a ∈ new ↔ a ∈ ys.take q.2.2.2.val ∧ a ∉ fs) ∧ new.length ≤ q.2.2.2.val ∧
      q.1 = { M with followed := q.1.followed })
  · rintro ⟨M1, st1, ⟨⟩, i⟩ ⟨hi, new, hf1, hnew, hmem, hnl, hM1⟩
    dsimp only at hi hf1 hnew hmem hnl hM1 ⊢
    unfold eval.query.machine.Machine.try_push_ways_loop.body
    simp only [Lemma_irEvalTableIndexBuffer.remember,
      Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    by_cases hin : i.val < ys.length
    · have hin' : i < alloc.vec.Vec.len ways.items := by
        simp [alloc.vec.Vec.len, hlen]; exact hin
      simp only [hin', ↓reduceIte]
      have hri : ways.items.val[i.val]? = some ways.items.val[i.val] :=
        List.getElem?_eq_getElem (by rw [hlen]; exact hin)
      rw [vec_index_ok hri, bind_ok]
      have hrv : ways.items.val[i.val].val = ys[i.val] := by
        have := congrArg (fun l => l[i.val]?) hys.1
        simp only [List.getElem?_map] at this
        rw [hri, List.getElem?_eq_getElem hin] at this
        simpa using this
      have hfs1N : ∀ a ∈ fs ++ new, a < N := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hfN a ha
        · exact hyN a (List.mem_of_mem_take ((hmem a).mp ha).1)
      have hfs1l := Lemma.Link.HeapSpec.nodup_length_le_of_lt hf1.2.1 hfs1N
      refine spec_bind (folRep_insert_spec hf1 ways.items.val[i.val] (by omega)) ?_
      rintro ⟨added, kt⟩ ⟨hadd, hkt⟩

      have htake : ys.take (i.val + 1) = ys.take i.val ++ [ys[i.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hin]; rfl
      obtain ⟨i2, hi2e, hi2⟩ := usize_add_ok (x := i) (y := 1#usize) (by omega)
      replace hi2 : i2.val = i.val + 1 := by rw [hi2, h1]
      rw [hrv] at hadd hkt
      by_cases hm : ys[i.val] ∈ fs ++ new
      · have hadd' : added = false := by simpa [hm] using hadd
        subst hadd'
        simp only [hm, ↓reduceIte] at hkt
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi2e]
        rw [spec_ok]
        dsimp only
        refine ⟨⟨by omega, new, hkt, hnew, fun a => ?_, by omega, by rw [hM1]⟩, by omega⟩
        rw [hi2, htake, hmem a]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact ⟨h1, h2⟩
          · subst h1
            rcases List.mem_append.mp hm with h | h
            · exact absurd h h2
            · exact (hmem _).mp h
      · have hadd' : added = true := by simpa [hm] using hadd
        subst hadd'
        simp only [hm, ↓reduceIte, List.append_assoc] at hkt
        simp only [↓reduceIte]
        have hsl : st1.val.length ≤ fs.length + ys.length := by
          have := congrArg List.length hnew
          simp only [List.length_map, List.length_append] at this
          omega
        obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec st1
          ways.items.val[i.val] (by omega))
        rw [hv, bind_ok, hi2e, bind_ok]
        rw [spec_ok]
        dsimp only
        have hnf : ys[i.val] ∉ fs := fun h => hm (List.mem_append_left _ h)
        refine ⟨⟨by omega, new ++ [ys[i.val]], hkt, ?_, fun a => ?_, ?_, by rw [hM1]⟩, by omega⟩
        · rw [hvv]; simp [hnew, hrv]
        · rw [hi2, htake]
          simp only [List.mem_append, List.mem_singleton, hmem a]
          constructor
          · rintro (⟨h1, h2⟩ | h)
            · exact ⟨Or.inl h1, h2⟩
            · subst h; exact ⟨Or.inr rfl, hnf⟩
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr h1
        · simp; omega
    · have hin' : ¬ i < alloc.vec.Vec.len ways.items := by
        simp [alloc.vec.Vec.len, hlen]; omega
      simp only [hin', ↓reduceIte, spec_ok]
      have hie : i.val = ys.length := by omega
      rw [hie, List.take_length] at hmem
      exact ⟨trivial,new, hf1, hnew, hmem, hM1⟩
  · exact ⟨by simp, [], by simpa using hf, by simp, by simp, by simp, rfl⟩

theorem folRep_len {t : eval.table.KeyTable} {fs : List Nat} (h : FolRep t fs) :
    t.entries.val.length = fs.length := by
  refine le_antisymm (folRep_entries h) ?_
  obtain ⟨-, hnd, hk⟩ := h
  have hsub : (fs.map fun a => (a, 0, 0)) ⊆
      t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he, h1, h2, h3⟩ := QueryTable.entry_of_keyGet ((hk a 0 0).mpr ⟨ha, rfl, rfl⟩)
    exact List.mem_map.mpr ⟨e, he, by simp [h1, h2, h3]⟩
  have hnd' : (fs.map fun a => (a, 0, 0)).Nodup :=
    hnd.map (fun a b h => by simpa using h)
  have := (hnd'.subperm hsub).length_le
  simpa using this

/-- The ways `S` are ways of `ws`, and every place that they read is a place that the answer may
read from `e0`, of the closure when the closure follows it. -/
def WaysOk (w : World) (e0 : Place) (roots : Place → Prop) (k : eval.query.machine.Closure)
    (ws : eval.query.ways.Ways) (ps : List Place) (S : List Nat) : Prop :=
  ∀ a ∈ S, a < ws.ways.val.length ∧ ∀ i, WayReads ws a i → ∃ ρ, ps[i]? = some ρ ∧
    Reaches w e0 ρ ∧ (Follow w k ρ → FromRoots w roots k ρ)

theorem waysOk_mono {w : World} {e0 : Place} {roots : Place → Prop} {k : eval.query.machine.Closure}
    {ws ws' : eval.query.ways.Ways} {ps ps' : List Place} {n : Nat} {S : List Nat}
    (hw' : WaysWf ws' n) (hp : ws.ways.val <+: ws'.ways.val) (hpp : ps <+: ps')
    (h : WaysOk w e0 roots k ws ps S) : WaysOk w e0 roots k ws' ps' S := by
  intro a ha
  obtain ⟨hal, hr⟩ := h a ha
  refine ⟨hal.trans_le hp.length_le, fun i hi => ?_⟩
  obtain ⟨ρ, hρ, h1, h2⟩ := hr i (QueryWays.wayReads_old hw' hp hi hal)
  exact ⟨ρ, QueryWays.pre_get hpp hρ, h1, h2⟩

theorem waysOk_sub {w : World} {e0 : Place} {roots : Place → Prop} {k : eval.query.machine.Closure}
    {ws : eval.query.ways.Ways} {ps : List Place} {S S' : List Nat}
    (h : WaysOk w e0 roots k ws ps S) (hs : ∀ a ∈ S', a ∈ S) : WaysOk w e0 roots k ws ps S' :=
  fun a ha => h a (hs a ha)

/-- The ways before a way of `S` are as `S`. -/
theorem waysOk_before {w : World} {e0 : Place} {roots : Place → Prop} {k : eval.query.machine.Closure}
    {ws : eval.query.ways.Ways} {ps : List Place} {n : Nat} {S : List Nat}
    (hwf : WaysWf ws n) (h : WaysOk w e0 roots k ws ps S) {a : Nat} (ha : a ∈ S)
    {wy : eval.query.ways.Way} (hk : ws.ways.val[a]? = some wy) {bs : List Nat}
    (hbs : IdSetRep wy.before bs) : WaysOk w e0 roots k ws ps bs := by
  intro b hb
  obtain ⟨hal, hr⟩ := h a ha
  obtain ⟨-, bs', hbs', hlt⟩ := hwf a wy hk
  have hbe : bs' = bs := hbs'.1.symm.trans hbs.1
  subst hbe
  refine ⟨(hlt b hb).trans hal, fun i hi => hr i (.before hk (by rw [hbs.1]; exact hb) hi)⟩

/-- When no way followed is pending, the places read by a way followed are handled. -/
theorem fol_complete {c : Ctx} {roots : Place → Prop} {k : eval.query.machine.Closure}
    {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {ws : eval.query.ways.Ways} {xs fs cur fresh : List Nat} {M : eval.query.machine.Machine}
    (hI : MInv c roots k vals heap ps ws xs fs [] cur fresh M) {a i : Nat} (h : WayReads ws a i)
    (ha : a ∈ fs) : Handled (c.widening c.ann) k xs ps i := by
  induction h with
  | own hk hi => exact (hI.folOk _ ha (by simp)).1 _ ⟨_, hk, hi⟩
  | before hk hj _ ih => exact ih ((hI.folOk _ ha (by simp)).2 _ ⟨_, hk, hj⟩)

/-! ## `visit_given` -/

theorem exprRep_given {nodes : List ir.program.Node} {i : Nat} {l : Nat} {fb : Option Expr}
    (h : ExprRep nodes i (.given l fb)) :
    ∃ u fb', nodes[i]? = some (.Given u fb') ∧ NatRep u l ∧ (fb'.isSome = fb.isSome) := by
  cases h with
  | givenNone h hl => exact ⟨_, none, h, hl, rfl⟩
  | givenSome h hl _ => exact ⟨_, some _, h, hl, rfl⟩

theorem exprRep_of_given {nodes : List ir.program.Node} {i : Nat} {e : Expr} {u : Usize}
    {fb' : Option Usize} (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Given u fb')) :
    ∃ l fb, e = .given l fb := by
  cases h <;> simp_all

/-- **`Machine::visit_given`** of the place under visit: its `given`, when no argument binds it, among
the `given`s. -/
theorem visit_given_spec {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hS : Setup c c.ann)
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {k : eval.query.machine.Closure} {roots : Place → Prop} {vals : List eval.request.ReqVal}
    (hvals : W.ctx.request.values.val = vals) {xs fs : List Nat}
    {M : eval.query.machine.Machine} {id : Usize}
    (hI : MInv c roots k vals heap ps W.ways xs fs [] [id.val] [id.val] M)
    {p : eval.outcome.Place} {ρ : Place} (hρ : ps[id.val]? = some ρ)
    (hp : PlaceRep nodes heap p ρ) (hid : id.val ∈ xs) (hwk : id.val ∉ M.work.val.map (·.val))
    (hroom : heap.cells.val.length ≤ heapRoom) :
    eval.query.machine.Machine.try_visit_given Lemma_irEvalPathsPathBuffer
      Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanTypingSlot _) M W heap id p () ⦃ r => r.1 = .Ok () ∧ ∃ ps',
      WStep nodes c W heap ps r.2.2.1 r.2.2.2.1 ps' ∧
      MInv c roots k vals r.2.2.2.1 ps' r.2.2.1.ways xs fs [] [id.val] [] r.2.1 ∧
      r.2.1.work = M.work ∧ r.2.1.followed = M.followed ∧ r.2.1.out.places = M.out.places ∧
      ∀ Φ l fb, ρ = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
        ∃ g ∈ r.2.1.out.givens.val, ps'[g.place.val]? = some ρ ⦄ := by
  have hkeep : MInv c roots k vals heap ps W.ways xs fs [] [id.val] [] M :=
    { hI with givens := fun g hg => ⟨(hI.givens g hg).1, (hI.givens g hg).2.1, by simp,
        (hI.givens g hg).2.2.2⟩ }
  have hdone : (∀ Φ l fb, ρ = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none → False) →
      (ok ((core.result.Result.Ok () : core.result.Result Unit eval.storage.Stop), M, W, heap, ()) : Result _) ⦃ r => r.1 = .Ok () ∧ ∃ ps',
        WStep nodes c W heap ps r.2.2.1 r.2.2.2.1 ps' ∧
        MInv c roots k vals r.2.2.2.1 ps' r.2.2.1.ways xs fs [] [id.val] [] r.2.1 ∧
        r.2.1.work = M.work ∧ r.2.1.followed = M.followed ∧ r.2.1.out.places = M.out.places ∧
        ∀ Φ l fb, ρ = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
          ∃ g ∈ r.2.1.out.givens.val, ps'[g.place.val]? = some ρ ⦄ := by
    intro hno
    rw [spec_ok]
    exact ⟨rfl,ps, WStep.refl hwf hW, hkeep, rfl, rfl, rfl,
      fun Φ l fb h1 h2 => (hno Φ l fb h1 h2).elim⟩
  unfold eval.query.machine.Machine.try_visit_given
  have hnodes := hW.nodesEq
  by_cases hgv : ∃ l fb, ρ.expr = .given l fb
  · obtain ⟨l, fb, hge⟩ := hgv
    obtain ⟨Φ, ex⟩ := ρ
    dsimp only at hge
    subst hge
    have hpe := hp.2
    obtain ⟨u, fb', hnd, hu, hfb⟩ := exprRep_given hpe
    rw [← hnodes] at hnd
    rw [vec_index_ok hnd, bind_ok]
    simp only
    refine spec_bind (gv_frame_instance hp.1) ?_
    intro inst hinst
    refine spec_bind (gv_instance_argument hinst u) ?_
    intro o ho
    cases o with
    | some t =>
      obtain ⟨T', hT', -⟩ := ho
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      refine hdone fun Φ' l' fb'' h1 h2 => ?_
      simp only [Place.mk.injEq, Expr.given.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      rw [hu.1] at hT'
      rw [hT'] at h2
      cases h2
    | none =>
      have hb : Φ.instance.argument l = none := by rw [← hu.1]; exact ho
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      refine spec_bind (gv_instance_path hinst) ?_
      intro path hpath
      have hwe : WfExprs nodes := by rw [← hnodes]; exact hW.wfCtx.1.1
      have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
      simp only [Lemma_irEvalStepsApplicationBuffer.extend,Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_bind (Apply.path_push_grew (Machine.gvInternAt_of hwe) (s := .Label u)
        (g := .label l) hwf (by omega) hpath hu) ?_
      rintro ⟨key, heap1⟩ ⟨⟨hext1, hwf1, hlen1, hsm1⟩, hkey⟩

      dsimp only at hlen1
      have hW1 : WorldRep nodes c (wide c) W heap1 ps := WorldMono.worldRep_mono hW hext1 hwf1
        (hsm1 hW.small)
      have hst1 : WStep nodes c W heap ps W heap1 ps :=
        ⟨hext1, hwf1, rfl, rfl, List.prefix_refl _, List.prefix_refl _, hW1⟩
      have hu' : NatRep u u.val := ⟨rfl, hu.1 ▸ hu.2⟩
      obtain ⟨⟨opn,W2,heap2⟩,supply,hopn,hst2,p1,hW2e⟩ := spec_imp_exists (supplies_spec hS hW1 hkind hwf1 (heapExtends_frame hext1 hp.1) hu'
        (by omega))
      simp only [supply_return supply,uncurry,bind_ok]
      dsimp only at hopn hst2 hW2e
      have hst12 := hst1.trans hst2
      refine spec_bind (gv_instance_definition (heapExtends_instance hst12.heap hinst)) ?_
      intro dd hdd
      have hreq : RequestRep heap1 W.ctx.request c.req := hW1.ctx.2.2.1
      have hk : PathRep heap1 key.val (Φ.keyOf l) := hkey
      refine spec_bind (given_request_lookup hwf1 hreq hk) ?_
      intro sup hsup
      have hgl : M.out.givens.val.length < Usize.max := by
        have h1 := nodup_sub_len_le hI.givensNd (fun i hi => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hi
          exact (hI.givens g hg).1)
        have h2 := xs_room hW hI.places.2.1 hI.lt
        simp only [List.length_map] at h1
        omega
      obtain ⟨gv, hgv, hgvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec M.out.givens
        ({ place := id, «instance» := path, definition := dd, label := u,
           fallback := core.option.Option.is_some fb', supplied := sup, «open» := opn } :
          eval.query.machine.GivenAt) hgl)
      rw [hgv, bind_ok, spec_ok]
      have hK := hkeep.mono hW hst12
      have hgr : GivenRep c vals heap2 ps (c.widening c.ann)
          { place := id, «instance» := path, definition := dd, label := u,
            fallback := core.option.Option.is_some fb', supplied := sup, «open» := opn } := by
        refine ⟨Φ, l, fb, hρ, hb, Lemma.Link.HeapSpec.pathRep_mono hst12.heap hpath, hdd.1, hu.1, ?_, ?_, ?_⟩
        · show core.option.Option.is_some fb' = fb.isSome
          rw [← hfb]
          cases fb' <;> rfl
        · rcases hsup with ⟨rfl, h0⟩ | ⟨v, x, rfl, hv, hx⟩
          · exact h0
          · exact ⟨x, hx, by rw [← hvals]; exact heapExtends_reqVal hst2.heap hv⟩
        · show opn = true ↔ _
          rw [hopn, hu.1]
      refine ⟨rfl,ps, hst12, { hK with done := ?_, givens := ?_, givensNd := ?_ }, rfl, rfl, rfl, ?_⟩
      · intro j hj hw hc ρ' hρ'
        obtain ⟨h1, h2⟩ := hK.done j hj hw hc ρ' hρ'
        refine ⟨h1, fun Φ' l' fb'' he' hb' => ?_⟩
        obtain ⟨g, hg, hgp⟩ := h2 Φ' l' fb'' he' hb'
        exact ⟨g, by rw [hgvv]; exact List.mem_append_left _ hg, hgp⟩

      · intro g hg
        rw [hgvv] at hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hK.givens g hg
        · simp only [List.mem_singleton] at hg
          subst hg
          exact ⟨hid, hwk, by simp, hgr⟩
      · show (gv.val.map (·.place.val)).Nodup
        rw [hgvv, List.map_append]
        refine List.nodup_append.mpr ⟨hI.givensNd, List.nodup_singleton _, ?_⟩
        intro x hx y hy hxy
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy hxy
        obtain ⟨g, hg, hgx⟩ := List.mem_map.mp hx
        exact (hI.givens g hg).2.2.1 (by rw [hgx]; simp)
      · intro Φ' l' fb'' _ _
        exact ⟨_, by rw [hgvv]; exact List.mem_append_right _ (List.mem_singleton_self _), hρ⟩
  · have hng : ∀ u fb', nodes[p.expr.val]? ≠ some (.Given u fb') := fun u fb' hx =>
      hgv (exprRep_of_given hp.2 hx)
    have hlt : p.expr.val < nodes.length := Lemma.Link.ExprRep.lt hp.2
    have hx : W.ctx.program.exprs.nodes.val[p.expr.val]? = some nodes[p.expr.val] := by
      rw [hnodes]; exact List.getElem?_eq_getElem hlt
    rw [vec_index_ok hx, bind_ok]
    have hno : ∀ Φ l fb, ρ = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none → False := by
      intro Φ l fb h1 _
      exact hgv ⟨l, fb, by rw [h1]⟩
    have hng' := hng
    generalize hnx : nodes[p.expr.val] = nd at hng'
    cases nd with
    | Given u fb' => exact (hng' u fb' (by rw [← hnx]; exact List.getElem?_eq_getElem hlt)).elim
    | _ => exact hdone hno

/-! ## A place under visit -/

/-- The place `id` taken from the places to visit is under visit, and its `given` is not added yet. -/
theorem MInv.pop {c : Ctx} {roots : Place → Prop} {k : eval.query.machine.Closure}
    {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {ws : eval.query.ways.Ways} {xs fs : List Nat} {M : eval.query.machine.Machine}
    (hI : MInv c roots k vals heap ps ws xs fs [] [] [] M) {work' : alloc.vec.Vec Usize} {id : Usize}
    (hw : M.work.val.map (·.val) = work'.val.map (·.val) ++ [id.val]) :
    MInv c roots k vals heap ps ws xs fs [] [id.val] [id.val] { M with work := work' } ∧
      id.val ∈ xs ∧ id.val ∉ work'.val.map (·.val) := by
  have hnd := hI.workNd
  rw [hw] at hnd
  have hid : id.val ∈ xs := hI.workIn _ (by rw [hw]; simp)
  have hnot : id.val ∉ work'.val.map (·.val) := fun h =>
    (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
  have hwi : ∀ i ∈ work'.val.map (·.val), i ∈ xs := fun i hi =>
    hI.workIn i (by rw [hw]; exact List.mem_append_left _ hi)
  refine ⟨{ hI with
    workNd := (List.nodup_append.mp hnd).1
    workIn := hwi
    done := ?_
    givens := ?_ }, hid, hnot⟩
  · intro i hi hw' hc ρ hρ
    refine hI.done i hi ?_ (by simp) ρ hρ
    rw [hw]
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hw', fun h => hc (by simp [h])⟩
  · intro g hg
    obtain ⟨h1, h2, -, h4⟩ := hI.givens g hg
    refine ⟨h1, fun h => h2 (by rw [hw]; exact List.mem_append_left _ h), fun h => h2 ?_, h4⟩
    rw [hw]
    simp only [List.mem_singleton] at h
    simp [h]

/-- The place under visit is done: every place it reads that the closure follows is met, and its
`given` is among the `given`s. -/
theorem MInv.finish {c : Ctx} {roots : Place → Prop} {k : eval.query.machine.Closure}
    {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {ws : eval.query.ways.Ways} {xs fs : List Nat} {M : eval.query.machine.Machine} {i0 : Nat}
    (hI : MInv c roots k vals heap ps ws xs fs [] [i0] [] M)
    (hd : ∀ ρ, ps[i0]? = some ρ →
      (∀ ρ', MayRead' (c.widening c.ann) ρ ρ' → Follow (c.widening c.ann) k ρ' → InC xs ps ρ') ∧
      (∀ Φ l fb, ρ = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
        ∃ g ∈ M.out.givens.val, ps[g.place.val]? = some ρ)) :
    MInv c roots k vals heap ps ws xs fs [] [] [] M := by
  refine { hI with done := fun i hi hw _ ρ hρ => ?_ }
  by_cases h : i = i0
  · subst h
    exact hd ρ hρ
  · exact hI.done i hi hw (by simp [h]) ρ hρ

theorem inC_step {xs xs' : List Nat} {M M' : eval.query.machine.Machine} {ps ps' : List Place}
    {ρ : Place} (hg : Grows xs M M' xs') (hp : ps <+: ps') (h : InC xs ps ρ) : InC xs' ps' ρ :=
  inC_grow (hg.1.imp fun _ h => h.1) (inC_mono hp h)

/-! ## The end of the loop -/

/-- The places met inject into the places reached from `roots`. -/
theorem xs_le_card {w : World} {π : Place} {ps : List Place}
    (hps : ps.Nodup) {xs : List Nat} (hnd : xs.Nodup) (hlt : ∀ i ∈ xs, i < ps.length)
    (hcl : ∀ i ∈ xs, ∀ ρ, ps[i]? = some ρ → Reaches w π ρ)
    (hfin : {ρ | Reaches w π ρ}.Finite) : xs.length ≤ hfin.toFinset.card := by
  have h1 : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup hnd
  have h2 : (hfin.toFinset.image some).card = hfin.toFinset.card :=
    Finset.card_image_of_injective _ (Option.some_injective _)
  rw [← h1, ← h2]
  refine Finset.card_le_card_of_injOn (fun i => ps[i]?) ?_ ?_
  · intro i hi
    have hi' : i ∈ xs := List.mem_toFinset.mp (Finset.mem_coe.mp hi)
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ps[i]? = some ρ := ⟨_, List.getElem?_eq_getElem (hlt i hi')⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    exact ⟨ρ, hcl i hi' ρ hρ, hρ.symm⟩
  · intro i hi j hj hij
    have hi' : i ∈ xs := List.mem_toFinset.mp (Finset.mem_coe.mp hi)
    have hj' : j ∈ xs := List.mem_toFinset.mp (Finset.mem_coe.mp hj)
    have hil := hlt i hi'
    have hjl := hlt j hj'
    simp only [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hjl, Option.some.injEq] at hij
    exact (hps.getElem_inj_iff).mp hij

/-- **The closure** of a machine with no place to visit and the place of its entry met when the
closure follows it. -/
theorem MInv.closed {c : Ctx} {roots : Place → Prop} {k : eval.query.machine.Closure}
    {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {ws : eval.query.ways.Ways} {xs fs : List Nat} {M : eval.query.machine.Machine}
    (hI : MInv c roots k vals heap ps ws xs fs [] [] [] M) (hw : M.work.val = [])
    (hent : ∀ σ, roots σ → Follow (c.widening c.ann) k σ → InC xs ps σ) :
    ClosedOver c vals heap ps k (FromRoots (c.widening c.ann) roots k) M.out := by
  have hdone : ∀ i ∈ xs, ∀ ρ, ps[i]? = some ρ →
      (∀ ρ', MayRead' (c.widening c.ann) ρ ρ' → Follow (c.widening c.ann) k ρ' → InC xs ps ρ') ∧
      (∀ Φ l fb, ρ = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
        ∃ g ∈ M.out.givens.val, ps[g.place.val]? = some ρ) :=
    fun i hi ρ hρ => hI.done i hi (by simp [hw]) (by simp) ρ hρ
  have hin : ∀ ρ, FromRoots (c.widening c.ann) roots k ρ → InC xs ps ρ := by
    rintro ρ ⟨start, hs, h⟩
    cases k with
    | Reaches =>
      change Reaches _ _ _ at h
      induction h with
      | here => exact hent start hs trivial
      | read _ hr ih =>
        obtain ⟨j, hj, hjp⟩ := ih
        exact (hdone j hj _ hjp).1 _ hr trivial
    | Pending =>
      change Pending _ _ _ at h
      induction h with
      | here h => exact hent start hs h
      | read _ hr hp ih =>
        obtain ⟨j, hj, hjp⟩ := ih
        exact (hdone j hj _ hjp).1 _ hr hp
  refine ⟨hI.closure, xs, hI.places, hI.lt,
    fun ρ => ⟨fun ⟨i, hi, hρ⟩ => hI.closes i hi ρ hρ, hin ρ⟩,
    fun g hg => ⟨(hI.givens g hg).1, (hI.givens g hg).2.2.2⟩, fun Φ l fb h hb => ?_⟩
  obtain ⟨j, hj, hjp⟩ := hin _ h
  exact (hdone j hj _ hjp).2 Φ l fb rfl hb

/-! ## `follows` and `meet` -/

section Calls

variable {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
  (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits)
  (hδ : c.δ = δRust)

include hS hT he hrep hδ

/-- **`Machine::follows`**: whether the closure follows a read of the place of an id. -/
theorem follows_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {k : eval.query.machine.Closure} {M : eval.query.machine.Machine} (hk : M.out.closure = k)
    {id : Usize} {ρ : Place} (hρ : ps[id.val]? = some ρ)
    (hreach : Reaches (c.widening c.ann) e.place ρ) :
    directFollows M W heap id ⦃ r => match r.1 with
      | .Ok b => ∃ ps', WStep nodes c W heap ps r.2.1 r.2.2 ps' ∧
          (k = .Pending → WorldEnsure.Done r.2.1 ps' ρ) ∧
          (b = true ↔ Follow (c.widening c.ann) k ρ)
      | .Err s => s = .Index ⦄ := by
  rw [follows_eq]
  rw [hk]
  cases k with
  | Reaches =>
    simp only [spec_ok]
    exact ⟨ps, WStep.refl hwf hW, (fun h => by cases h), by simp [Follow]⟩
  | Pending =>
    simp only
    have hN := hW.nodesEq
    refine spec_bind (QueryGraph.place_of_table hW.table hρ) ?_
    intro p hp
    refine spec_mono (changes_spec hS hT he hrep hδ hW hwf hp hreach) ?_
    rintro ⟨r, W1, heap1⟩ hr
    cases r with
    | Err s => exact hr
    | Ok b =>
      obtain ⟨ps1, hst, hd, hb⟩ := hr
      exact ⟨ps1, hst, fun _ => hd, by simpa [Follow] using hb⟩

/-- **`Machine::meet`** of the place of an id that the answer may read and that is of the closure
when the closure follows it: met, and to visit when it is new. -/
theorem meet_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {k : eval.query.machine.Closure} {roots : Place → Prop} {vals : List eval.request.ReqVal}
    {xs fs pend cur fresh : List Nat} {M : eval.query.machine.Machine}
    (hI : MInv c roots k vals heap ps W.ways xs fs pend cur fresh M)
    {id : Usize} {ρ : Place} (hρ : ps[id.val]? = some ρ)
    (hreach : Reaches (c.widening c.ann) e.place ρ)
    (hcl : Follow (c.widening c.ann) k ρ → FromRoots (c.widening c.ann) roots k ρ) :
    directMeet M W heap id ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WStep nodes c W heap ps r.2.2.1 r.2.2.2 ps' ∧
          ∃ xs', MInv c roots k vals r.2.2.2 ps' r.2.2.1.ways xs' fs pend cur fresh r.2.1 ∧
          Grows xs M r.2.1 xs' ∧ (Follow (c.widening c.ann) k ρ → InC xs' ps' ρ)
      | .Err s => s = .Index ⦄ := by
  rw [meet_eq]
  refine spec_bind (follows_spec hS hT he hrep hδ hW hwf hI.closure hρ hreach) ?_
  rintro ⟨r, W1, heap1⟩ hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok b =>
    obtain ⟨ps1, hst, -, hr⟩ := hr
    have hI1 := hI.mono hW hst
    have hρ1 : ps1[id.val]? = some ρ := QueryWays.pre_get hst.places hρ
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [spec_ok]
      refine ⟨ps1, hst, xs, hI1, Grows.refl xs M, fun hf => ?_⟩
      exact absurd (hr.mpr hf) (by simp)
    | true =>
      simp only [↓reduceIte]
      have hf : Follow (c.widening c.ann) k ρ := hr.mp rfl
      have hlt1 : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hρ1).1
      have hroom := xs_room hst.rep hI1.places.2.1 hI1.lt
      refine spec_bind (idSet_insert_spec hI1.places id (by omega)) ?_
      rintro ⟨added, is⟩ ⟨hadd, his⟩
      by_cases hin : id.val ∈ xs
      · have hadd' : added = false := by simpa [hin] using hadd
        subst hadd'
        simp only [hin, ↓reduceIte] at his
        simp only [uncurry, Bool.false_eq_true, ↓reduceIte]
        rw [spec_ok]
        refine ⟨ps1, hst, xs, ?_, ⟨⟨[], by simp, by simp⟩, rfl⟩, fun _ => ⟨id.val, hin, hρ1⟩⟩
        exact { hI1 with places := his }
      · have hadd' : added = true := by simpa [hin] using hadd
        subst hadd'
        simp only [hin, ↓reduceIte] at his
        simp only [uncurry, ↓reduceIte]
        have hwl : M.work.val.length ≤ xs.length := by
          have := nodup_sub_len_le hI1.workNd hI1.workIn
          simpa using this
        obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec M.work id (by omega))
        rw [hv, bind_ok, spec_ok]
        have hwv : v.val.map (·.val) = M.work.val.map (·.val) ++ [id.val] := by
          rw [hvv]; simp
        refine ⟨ps1, hst, xs ++ [id.val], ?_, ⟨⟨[id.val], rfl, hwv⟩, rfl⟩,
          fun _ => ⟨id.val, by simp, hρ1⟩⟩
        have hsub : ∀ {j : Nat} {ρ' : Place}, InC xs ps1 ρ' → InC (xs ++ [j]) ps1 ρ' :=
          fun ⟨j', hj', hjp⟩ => ⟨j', List.mem_append_left _ hj', hjp⟩
        refine ⟨hI1.closure, his, fun i hi => ?_, fun i hi ρ' hρ' => ?_, ?_, fun i hi => ?_,
          fun i hi hw hc ρ' hρ' => ?_, fun g hg => ?_, hI1.givensNd, hI1.followed, hI1.folLt,
          fun a ha hp => ?_⟩
        · rcases List.mem_append.mp hi with hi | hi
          · exact hI1.lt i hi
          · simp at hi; subst hi; exact hlt1
        · rcases List.mem_append.mp hi with hi | hi
          · exact hI1.closes i hi ρ' hρ'
          · simp at hi; subst hi
            rw [hρ1] at hρ'; cases hρ'
            exact hcl hf
        · rw [hwv]
          refine List.nodup_append.mpr ⟨hI1.workNd, List.nodup_singleton _, ?_⟩
          intro x hx y hy hxy
          simp at hy; subst hy hxy
          exact hin (hI1.workIn _ hx)
        · rw [hwv] at hi
          rcases List.mem_append.mp hi with hi | hi
          · exact List.mem_append_left _ (hI1.workIn i hi)
          · simp at hi; subst hi; simp
        · rw [hwv] at hw
          have hi' : i ∈ xs := by
            rcases List.mem_append.mp hi with hi | hi
            · exact hi
            · simp at hi; subst hi; simp at hw
          have hw' : i ∉ M.work.val.map (·.val) := fun h => hw (List.mem_append_left _ h)
          obtain ⟨h1, h2⟩ := hI1.done i hi' hw' hc ρ' hρ'
          exact ⟨fun ρ'' hr hf => hsub (h1 ρ'' hr hf), h2⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hI1.givens g hg
          refine ⟨List.mem_append_left _ h1, ?_, h3, h4⟩
          rw [hwv]
          intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact h2 hm
          · simp at hm; rw [hm] at h1; exact hin h1
        · obtain ⟨h1, h2⟩ := hI1.folOk a ha hp
          exact ⟨fun i hi ρ' hρ' hf => hsub (h1 i hi ρ' hρ' hf), h2⟩

/-- **`Machine::visit_reads`** of a set of places that the answer may read, each of the closure
when the closure follows it: each met. -/
theorem visit_reads_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {k : eval.query.machine.Closure} {roots : Place → Prop} {vals : List eval.request.ReqVal}
    {xs fs pend cur fresh : List Nat} {M : eval.query.machine.Machine}
    (hI : MInv c roots k vals heap ps W.ways xs fs pend cur fresh M)
    {reads : eval.query.table.IdSet} {rs : List Nat} (hrs : IdSetRep reads rs)
    (hok : ∀ i ∈ rs, ∃ ρ, ps[i]? = some ρ ∧ Reaches (c.widening c.ann) e.place ρ ∧
      (Follow (c.widening c.ann) k ρ → FromRoots (c.widening c.ann) roots k ρ)) :
    directVisitReads M W heap reads ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WStep nodes c W heap ps r.2.2.1 r.2.2.2 ps' ∧
          ∃ xs', MInv c roots k vals r.2.2.2 ps' r.2.2.1.ways xs' fs pend cur fresh r.2.1 ∧
          Grows xs M r.2.1 xs' ∧ ∀ i ∈ rs, ∀ ρ, ps[i]? = some ρ →
            Follow (c.widening c.ann) k ρ → InC xs' ps' ρ
      | .Err s => s = .Index ⦄ := by
  unfold directVisitReads
  apply drop_spec
  unfold eval.query.machine.Machine.try_visit_reads eval.query.machine.Machine.try_visit_reads_loop
  have hlen : reads.items.val.length = rs.length := by rw [← hrs.1, List.length_map]
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.machine.Machine × eval.query.world.World ×
      eval.heap.Heap × Unit × Usize) => rs.length - q.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.val ≤ rs.length ∧ ∃ ps1 xs1,
      WStep nodes c W heap ps q.2.1 q.2.2.1 ps1 ∧
      MInv c roots k vals q.2.2.1 ps1 q.2.1.ways xs1 fs pend cur fresh q.1 ∧ Grows xs M q.1 xs1 ∧
      ∀ i ∈ rs.take q.2.2.2.2.val, ∀ ρ, ps[i]? = some ρ →
        Follow (c.widening c.ann) k ρ → InC xs1 ps1 ρ)
  · rintro ⟨M1, W1, heap1, ⟨⟩, i⟩ ⟨hi, ps1, xs1, hst1, hI1, hg1, hh1⟩
    dsimp only at hi hst1 hI1 hg1 hh1 ⊢
    unfold eval.query.machine.Machine.try_visit_reads_loop.body
    simp only [direct_meet,Std.bind_assoc,uncurry,bind_ok]
    by_cases hin : i.val < rs.length
    · have hin' : i < alloc.vec.Vec.len reads.items := by
        simp [alloc.vec.Vec.len, hlen]; exact hin
      simp only [hin', ↓reduceIte]
      have hri : reads.items.val[i.val]? = some reads.items.val[i.val] :=
        List.getElem?_eq_getElem (by rw [hlen]; exact hin)
      rw [vec_index_ok hri, bind_ok]
      have hrv : reads.items.val[i.val].val = rs[i.val] := by
        have := congrArg (fun l => l[i.val]?) hrs.1
        simp only [List.getElem?_map] at this
        rw [hri, List.getElem?_eq_getElem hin] at this
        simpa using this
      obtain ⟨ρ, hρ, hreach, hcl⟩ := hok rs[i.val] (List.getElem_mem hin)
      have hρ1 : ps1[(reads.items.val[i.val]).val]? = some ρ := by
        rw [hrv]; exact QueryWays.pre_get hst1.places hρ
      refine spec_bind (meet_spec hS hT he hrep hδ hst1.rep hst1.wf hI1
        hρ1 hreach hcl) ?_
      rintro ⟨r, M2, W2, heap2⟩ hr

      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨ps2, hst2, xs2, hI2, hg2, hf2⟩ := hr
        obtain ⟨i2, hi2e, hi2⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        replace hi2 : i2.val = i.val + 1 := by rw [hi2]; simp
        simp only [hi2e, bind_ok]
        rw [spec_ok]
        dsimp only at hst2 hI2 hg2 hf2 ⊢
        refine ⟨⟨by omega, ps2, xs2, hst1.trans hst2, hI2, hg1.trans hg2, ?_⟩, by omega⟩
        rw [hi2, List.take_add_one, List.getElem?_eq_getElem hin]
        intro j hj ρ' hρ' hf
        rcases List.mem_append.mp hj with hj | hj
        · exact inC_grow (hg2.1.imp fun _ h => h.1)
            (inC_mono hst2.places (hh1 j hj ρ' hρ' hf))
        · simp at hj; subst hj
          rw [hρ] at hρ'; cases hρ'
          exact hf2 hf
    · have hin' : ¬ i < alloc.vec.Vec.len reads.items := by
        simp [alloc.vec.Vec.len, hlen]; omega
      simp only [hin', ↓reduceIte, spec_ok]
      have hie : i.val = rs.length := by omega
      rw [hie, List.take_length] at hh1
      exact ⟨ps1, hst1, xs1, hI1, hg1, hh1⟩
  · exact ⟨by simp, ps, xs, WStep.refl hwf hW, hI, Grows.refl xs M, by simp⟩

/-- **`Machine::way_step`**: the way on top of the stack followed: its own places met, the ways
before it that are not followed yet followed and pushed. -/
theorem way_step_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {k : eval.query.machine.Closure} {roots : Place → Prop} {vals : List eval.request.ReqVal}
    {xs fs cur fresh : List Nat} {M : eval.query.machine.Machine}
    {stack : alloc.vec.Vec Usize} {st : List Nat} {a : Nat}
    (hsv : stack.val.map (·.val) = st ++ [a])
    (hI : MInv c roots k vals heap ps W.ways xs fs (st ++ [a]) cur fresh M)
    (hnd : (st ++ [a]).Nodup) (hsub : ∀ b ∈ st ++ [a], b ∈ fs)
    (hok : WaysOk (c.widening c.ann) e.place roots k W.ways ps (st ++ [a])) :
    eval.query.machine.Machine.way_step Lemma_irEvalQueryWorldRoundBuffer M W heap stack () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WStep nodes c W heap ps r.2.2.1 r.2.2.2.1 ps' ∧
          ∃ xs' new, MInv c roots k vals r.2.2.2.1 ps' r.2.2.1.ways xs' (fs ++ new)
            (st ++ new) cur fresh r.2.1 ∧
          Grows xs M r.2.1 xs' ∧ r.2.2.2.2.1.val.map (·.val) = st ++ new ∧
          (∀ b ∈ new, b ∉ fs) ∧ (∀ b ∈ new, b < a) ∧
          WaysOk (c.widening c.ann) e.place roots k r.2.2.1.ways ps' (st ++ new)
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.machine.Machine.way_step
  simp only [try_copy_eq,direct_reads,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have hlen : stack.val.length = st.length + 1 := by
    have := congrArg List.length hsv
    simpa using this
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len stack) (y := 1#usize)
    (by simp; omega)
  rw [hi, bind_ok]
  have hiv' : i.val = st.length := by
    have : i.val = stack.val.length - 1 := by simpa using hiv
    omega
  obtain ⟨x, hx, hxa⟩ : ∃ x, stack.val[i.val]? = some x ∧ x.val = a := by
    have h := congrArg (fun l => l[st.length]?) hsv
    simp only [List.getElem?_map, List.getElem?_append_right (le_refl _), Nat.sub_self] at h
    rw [hiv']
    cases hx : stack.val[st.length]? with
    | none => rw [hx] at h; simp at h
    | some x => rw [hx] at h; simp at h; exact ⟨x, rfl, h⟩
  rw [vec_index_ok hx, bind_ok]
  obtain ⟨st1, hst1, hst1v⟩ := spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneUsize stack i 0#usize (by rfl))
  rw [hst1, bind_ok]
  have hst1m : st1.val.map (·.val) = st := by
    rw [hst1v, hiv']
    simp [List.resize, Nat.sub_eq_zero_of_le (show st.length ≤ stack.val.length by omega),
      List.map_take, hsv]
  obtain ⟨hal, hokr⟩ := hok a (by simp)
  obtain ⟨wy, hwy⟩ : ∃ wy, W.ways.ways.val[a]? = some wy := ⟨_, List.getElem?_eq_getElem hal⟩
  have hwx : W.ways.ways.val[x.val]? = some wy := by rw [hxa]; exact hwy
  unfold eval.query.ways.Ways.way
  rw [vec_index_ok hwx, bind_ok]
  obtain ⟨⟨os, hos, hosl⟩, bs, hbs, hbsl⟩ := hW.ways a wy hwy
  have hosr := xs_room hW hos.2.1 hosl
  refine spec_bind (idSet_copy_spec hos (by omega)) ?_
  intro own hown
  refine spec_bind (visit_reads_spec hS hT he hrep hδ hW hwf hI hown (fun i hi => ?_)) ?_
  · exact hokr i (.own hwy (by rw [hos.1]; exact hi))
  rintro ⟨r, M1, W1, heap1⟩ hr

  cases r with
  | Err s =>
    simp only [bind_ok, from_err, spec_ok]
    exact hr
  | Ok u =>
    simp only [bind_ok]
    obtain ⟨ps1, hst, xs1, hI1, hg1, hh1⟩ := hr
    have hwy1 : W1.ways.ways.val[x.val]? = some wy := QueryWays.pre_get hst.ways hwx
    rw [vec_index_ok hwy1, bind_ok]
    have hstl : st1.val.length ≤ fs.length := by
      have h1 := congrArg List.length hst1m
      simp only [List.length_map] at h1
      have h2 := nodup_sub_len_le (List.nodup_append.mp hnd).1
        (fun b hb => hsub b (List.mem_append_left _ hb))
      omega
    refine spec_bind (push_ways_spec hI1.followed hbs (N := W1.ways.ways.val.length) hI1.folLt
      (fun b hb => ((hbsl b hb).trans hal).trans_le hst.ways.length_le) hst.rep.waysRoom st1
      hstl) ?_
    rintro ⟨status, M2, st2, ⟨⟩⟩ ⟨eq,new, hf2, hst2, hmem, hM2⟩
    dsimp only at eq
    subst status
    simp only [uncurry]
    rw [spec_ok]
    dsimp only at hf2 hst2 hmem hM2 ⊢
    have hout : M2.out = M1.out := by rw [hM2]
    have hwork : M2.work = M1.work := by rw [hM2]
    have hbefore : ∀ b, WayBefore W1.ways a b → b ∈ bs := by
      rintro b ⟨wy', hwy', hb⟩
      rw [← hxa, hwy1] at hwy'
      cases hwy'
      rw [← hbs.1]; exact hb
    have hgetp : ∀ j, j < ps.length → ps1[j]? = ps[j]? := fun j hj => by
      obtain ⟨t, ht⟩ := hst.places
      rw [← ht, List.getElem?_append_left hj]
    refine ⟨ps1, hst, xs1, new, ?_, ?_, by rw [hst2, hst1m], fun b hb => ((hmem b).mp hb).2,
      fun b hb => hbsl b ((hmem b).mp hb).1, ?_⟩
    · refine ⟨by rw [hout]; exact hI1.closure, by rw [hout]; exact hI1.places, hI1.lt, hI1.closes,
        by rw [hwork]; exact hI1.workNd, by rw [hwork]; exact hI1.workIn, ?_, ?_,
        by rw [hout]; exact hI1.givensNd, hf2, fun b hb => ?_, fun b hb hp => ?_⟩
      · intro j hj hw hc ρ hρ
        rw [hwork] at hw
        rw [hout]
        exact hI1.done j hj hw hc ρ hρ
      · intro g hg
        rw [hout] at hg
        rw [hwork]
        exact hI1.givens g hg
      · rcases List.mem_append.mp hb with hb | hb
        · exact hI1.folLt b hb
        · exact ((hbsl b ((hmem b).mp hb).1).trans hal).trans_le hst.ways.length_le
      · have hbf : b ∈ fs := by
          rcases List.mem_append.mp hb with hb | hb
          · exact hb
          · exact absurd (List.mem_append_right _ hb) hp
        have hbn : b ∉ st := fun h => hp (List.mem_append_left _ h)
        by_cases hba : b = a
        · subst hba
          refine ⟨fun j hj ρ hρ hf => ?_, fun b' hb' => ?_⟩
          · obtain ⟨wy', hwy', hj'⟩ := hj
            rw [← hxa, hwy1] at hwy'
            cases hwy'
            have hjo : j ∈ os := by rw [← hos.1]; exact hj'
            rw [hgetp j (hosl j hjo)] at hρ
            exact hh1 j hjo ρ hρ hf
          · have hb'' := hbefore b' hb'
            by_cases hbf' : b' ∈ fs
            · exact List.mem_append_left _ hbf'
            · exact List.mem_append_right _ ((hmem b').mpr ⟨hb'', hbf'⟩)
        · have hp' : b ∉ st ++ [a] := by
            simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hbn, hba⟩
          obtain ⟨h1, h2⟩ := hI1.folOk b hbf hp'
          exact ⟨h1, fun b' hb' => List.mem_append_left _ (h2 b' hb')⟩
    · obtain ⟨⟨ys, h1, h2⟩, h3⟩ := hg1
      exact ⟨⟨ys, h1, by rw [hwork]; exact h2⟩, by rw [hout]; exact h3⟩
    · have hok1 := waysOk_mono hst.rep.ways hst.ways hst.places hok
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hok1 b (List.mem_append_left _ hb)
      · exact waysOk_before hst.rep.ways hok1 (List.mem_append_right _ (List.mem_singleton_self a))
          (by rw [← hxa]; exact hwy1) hbs b ((hmem b).mp hb).1

/-- **`Machine::visit_ways`** of a set of ways that read places that the answer may read, each of
the closure when the closure follows it: each way followed, and no way pending. -/
theorem visit_ways_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {k : eval.query.machine.Closure} {roots : Place → Prop} {vals : List eval.request.ReqVal}
    {xs fs cur fresh : List Nat} {M : eval.query.machine.Machine}
    (hI : MInv c roots k vals heap ps W.ways xs fs [] cur fresh M)
    {ways : eval.query.table.IdSet} {ys : List Nat} (hys : IdSetRep ways ys)
    (hok : WaysOk (c.widening c.ann) e.place roots k W.ways ps ys) :
    eval.query.machine.Machine.try_visit_ways Lemma_irEvalQueryWorldRoundBuffer M W heap ways () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WStep nodes c W heap ps r.2.2.1 r.2.2.2.1 ps' ∧
          ∃ xs' fs', MInv c roots k vals r.2.2.2.1 ps' r.2.2.1.ways xs' fs' [] cur fresh r.2.1 ∧
          Grows xs M r.2.1 xs' ∧ ∀ a ∈ ys, a ∈ fs'
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.machine.Machine.try_visit_ways
  set B := W.ways.ways.val.length with hB
  have hyB : ∀ a ∈ ys, a < B := fun a ha => (hok a ha).1
  refine spec_bind (push_ways_spec hI.followed hys (N := B) hI.folLt hyB hW.waysRoom
    (alloc.vec.Vec.new Usize) (by simp)) ?_
  rintro ⟨status, M1, st1, ⟨⟩⟩ ⟨eq,new, hf1, hst1, hmem, hM1⟩
  dsimp only at eq
  subst status
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  dsimp only at hf1 hst1 hmem hM1 ⊢
  have hout1 : M1.out = M.out := by rw [hM1]
  have hwork1 : M1.work = M.work := by rw [hM1]
  have hnew : st1.val.map (·.val) = new := by rw [hst1]; simp
  unfold eval.query.machine.Machine.try_visit_ways_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.machine.Machine × eval.query.world.World ×
      eval.heap.Heap × Unit × alloc.vec.Vec Usize) =>
      2 * (B - q.1.followed.entries.val.length) + q.2.2.2.2.val.length)
    (inv := fun q => ∃ ps1 xs1 fs1 st, WStep nodes c W heap ps q.2.1 q.2.2.1 ps1 ∧
      MInv c roots k vals q.2.2.1 ps1 q.2.1.ways xs1 fs1 st cur fresh q.1 ∧
      Grows xs M q.1 xs1 ∧ q.2.2.2.2.val.map (·.val) = st ∧ st.Nodup ∧ (∀ b ∈ st, b ∈ fs1) ∧
      (∀ b ∈ fs1, b < B) ∧ (∀ a ∈ ys, a ∈ fs1) ∧
      WaysOk (c.widening c.ann) e.place roots k q.2.1.ways ps1 st)
  · rintro ⟨M2, W2, heap2, ⟨⟩, st2⟩ ⟨ps2, xs2, fs2, st, hst, hI2, hg2, hsv, hnd, hsub, hfB, hys2, hok2⟩
    dsimp only at hst hI2 hg2 hsv hnd hsub hfB hys2 hok2 ⊢
    unfold eval.query.machine.Machine.try_visit_ways_loop.body
    unfold alloc.vec.Vec.is_empty
    rw [bind_ok]
    by_cases hemp : st2.length = 0
    · simp only [hemp, decide_true, ↓reduceIte, spec_ok]
      have hnil : st = [] := by
        rw [← hsv, List.eq_nil_of_length_eq_zero hemp]; rfl
      subst hnil
      exact ⟨ps2, hst, xs2, fs2, hI2, hg2, hys2⟩
    · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hn : st ≠ [] := by
        intro h
        rw [h] at hsv
        exact hemp (by
          have := congrArg List.length hsv
          simpa using this)
      obtain ⟨st', a, rfl⟩ : ∃ st' a, st = st' ++ [a] :=
        ⟨st.dropLast, st.getLast hn, (List.dropLast_append_getLast hn).symm⟩
      have hfl := folRep_len hI2.followed
      have hfsl := Lemma.Link.HeapSpec.nodup_length_le_of_lt hI2.followed.2.1 hfB
      refine spec_bind (way_step_spec hS hT he hrep hδ hst.rep hst.wf hsv
        hI2 hnd hsub hok2) ?_
      rintro ⟨r, M3, W3, heap3, st3, ⟨⟩⟩ hr
      simp only [uncurry]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        obtain ⟨ps3, hst3, xs3, new3, hI3, hg3, hsv3, hnf3, hlt3, hok3⟩ := hr
        dsimp only at hst3 hI3 hg3 hsv3 hnf3 hlt3 hok3 ⊢
        have hnd3 : (fs2 ++ new3).Nodup := hI3.followed.2.1
        have haB : a < B := hfB a (hsub a (by simp))
        have hfB3 : ∀ b ∈ fs2 ++ new3, b < B := by
          intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hfB b hb
          · exact (hlt3 b hb).trans haB
        have hfl3 := folRep_len hI3.followed
        have hfsl3 := Lemma.Link.HeapSpec.nodup_length_le_of_lt hnd3 hfB3
        have hl3 : st3.val.length = st'.length + new3.length := by
          have := congrArg List.length hsv3
          simpa using this
        have hl2 : st2.val.length = st'.length + 1 := by
          have := congrArg List.length hsv
          simpa using this
        simp only [List.length_append] at hfl3 hfsl3
        refine ⟨⟨ps3, xs3, fs2 ++ new3, st' ++ new3, hst.trans hst3, hI3, hg2.trans hg3, hsv3,
          ?_, ?_, hfB3, fun y hy => List.mem_append_left _ (hys2 y hy), hok3⟩, ?_⟩
        · refine List.nodup_append.mpr ⟨(List.nodup_append.mp hnd).1,
            (List.nodup_append.mp hnd3).2.1, ?_⟩
          intro x hx y hy hxy
          subst hxy
          exact hnf3 x hy (hsub x (List.mem_append_left _ hx))
        · intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact List.mem_append_left _ (hsub b (List.mem_append_left _ hb))
          · exact List.mem_append_right _ hb
        · show 2 * (B - M3.followed.entries.val.length) + st3.val.length <
            2 * (B - M2.followed.entries.val.length) + st2.val.length
          omega
  · have hnf : ∀ b ∈ new, b ∉ fs := fun b hb => ((hmem b).mp hb).2
    refine ⟨ps, xs, fs ++ new, new, WStep.refl hwf hW, ?_, ?_, hnew,
      (List.nodup_append.mp hf1.2.1).2.1, fun b hb => List.mem_append_right _ hb, ?_, ?_,
      waysOk_sub hok fun b hb => ((hmem b).mp hb).1⟩
    · refine ⟨by rw [hout1]; exact hI.closure, by rw [hout1]; exact hI.places, hI.lt, hI.closes,
        by rw [hwork1]; exact hI.workNd, by rw [hwork1]; exact hI.workIn, ?_, ?_,
        by rw [hout1]; exact hI.givensNd, hf1, fun b hb => ?_, fun b hb hp => ?_⟩
      · intro j hj hw hc ρ hρ
        rw [hwork1] at hw
        rw [hout1]
        exact hI.done j hj hw hc ρ hρ
      · intro g hg
        rw [hout1] at hg
        rw [hwork1]
        exact hI.givens g hg
      · rcases List.mem_append.mp hb with hb | hb
        · exact hI.folLt b hb
        · exact hyB b ((hmem b).mp hb).1
      · have hbf : b ∈ fs := by
          rcases List.mem_append.mp hb with hb | hb
          · exact hb
          · exact absurd hb hp
        obtain ⟨h1, h2⟩ := hI.folOk b hbf (by simp)
        exact ⟨h1, fun b' hb' => List.mem_append_left _ (h2 b' hb')⟩
    · obtain ⟨⟨ys', h1, h2⟩, h3⟩ := Grows.refl xs M
      exact ⟨⟨ys', h1, by rw [hwork1]; exact h2⟩, by rw [hout1]⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hI.folLt b hb
      · exact hyB b ((hmem b).mp hb).1
    · intro y hy
      by_cases hyf : y ∈ fs
      · exact List.mem_append_left _ hyf
      · exact List.mem_append_right _ ((hmem y).mpr ⟨hy, hyf⟩)

/-- **`Machine::visit`** of the place `id` under visit, of the closure from the place of the entry:
done, with the places it reads that the closure follows met. -/
theorem visit_spec {roots : Place → Prop}
    (subset : ∀ p, roots p → Reaches (c.widening c.ann) e.place p)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {k : eval.query.machine.Closure} {vals : List eval.request.ReqVal}
    (hvals : W.ctx.request.values.val = vals) {xs fs : List Nat}
    {M : eval.query.machine.Machine} {id : Usize}
    (hI : MInv c roots k vals heap ps W.ways xs fs [] [id.val] [id.val] M)
    (hid : id.val ∈ xs) (hwk : id.val ∉ M.work.val.map (·.val)) :
    eval.query.machine.Machine.visit Lemma_irEvalQueryMachineClosureBuffer M W heap id () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WStep nodes c W heap ps r.2.2.1 r.2.2.2.1 ps' ∧
          ∃ xs' fs', MInv c roots k vals r.2.2.2.1 ps' r.2.2.1.ways xs' fs' [] [] [] r.2.1 ∧
          ∃ ys, xs' = xs ++ ys ∧ r.2.1.work.val.map (·.val) = M.work.val.map (·.val) ++ ys
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.machine.Machine.visit
  simp only [uncurry]
  have hlt := hI.lt _ hid
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ps[id.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hcl : FromRoots (c.widening c.ann) roots k ρ := hI.closes _ hid ρ hρ
  have hreach := hcl.reached subset
  refine spec_bind (QueryGraph.place_of_table hW.table hρ) ?_
  intro p hp
  obtain ⟨_,complete,_⟩ := spec_imp_exists (record_spec hS hT he hrep hδ hW hwf hp hreach)
  simp only [dependencies_eq complete,Std.bind_assoc,uncurry,bind_ok]
  refine spec_bind (record_spec hS hT he hrep hδ hW hwf hp hreach) ?_
  rintro ⟨r1, W1, heap1⟩ hr1

  cases r1 with
  | Err s =>
    simp only [dependencies,core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr1
  | Ok rc =>
    simp only [dependencies,core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps1, a, hst1, -, hrr, ha, hwl⟩ := hr1
    obtain ⟨-, -, -, ⟨rs, ys, hrs, hys, hrsl, hreads⟩, hglob⟩ := hrr
    rw [hys.1] at hwl
    refine spec_bind (Machine.room_spec _) ?_
    intro rr hrr'
    cases rr with
    | Err s =>
      simp only [bind_ok, from_err, spec_ok]
      exact hrr'.1
    | Ok u =>
      simp only [bind_ok]
      have hroom : heap1.cells.val.length ≤ heapRoom := by simpa using hrr'
      have hI1 := hI.mono hW hst1
      have hρ1 := QueryWays.pre_get hst1.places hρ
      have hp1 := heapExtends_place hst1.heap hp
      have hkind1 : W1.kind = .Widening := hst1.kind.trans hkind
      have hvals1 : W1.ctx.request.values.val = vals := by rw [hst1.ctx]; exact hvals
      have hmay : ∀ ρ', MayRead' (c.widening c.ann) ρ ρ' →
          Reaches (c.widening c.ann) e.place ρ' ∧
          (Follow (c.widening c.ann) k ρ' → FromRoots (c.widening c.ann) roots k ρ') :=
        fun ρ' hr => ⟨Reaches.read hreach hr, fun hf => hcl.read hr hf⟩
      refine spec_bind (visit_given_spec hS hst1.rep hkind1 hst1.wf hvals1 hI1 hρ1 hp1 hid hwk
        hroom) ?_
      rintro ⟨status, M2, W2, heap2, ⟨⟩⟩ ⟨eq,ps2, hst2, hI2, hw2, -, -, hgiv2⟩
      dsimp only at eq
      subst status
      simp only [uncurry,bind_ok]
      simp only [direct_reads,Std.bind_assoc,uncurry,bind_ok]
      dsimp only at hst2 hI2 hw2 hgiv2
      have hst12 := hst1.trans hst2
      have hok : ∀ i ∈ rs, ∃ ρ', ps2[i]? = some ρ' ∧ Reaches (c.widening c.ann) e.place ρ' ∧
          (Follow (c.widening c.ann) k ρ' → FromRoots (c.widening c.ann) roots k ρ') := by
        intro i hi
        obtain ⟨ρ', hρ'⟩ : ∃ ρ', ps1[i]? = some ρ' := ⟨_, List.getElem?_eq_getElem (hrsl i hi)⟩
        have hm : MayRead' (c.widening c.ann) ρ ρ' :=
          (ha.reads ρ').mpr (Or.inl ((hreads ρ').mpr ⟨i, hρ', Or.inl hi⟩))
        exact ⟨ρ', QueryWays.pre_get hst2.places hρ', hmay ρ' hm⟩
      refine spec_bind (visit_reads_spec hS hT he hrep hδ hst2.rep
        hst2.wf hI2 hrs hok) ?_
      rintro ⟨r3, M3, W3, heap3⟩ hr3

      cases r3 with
      | Err s =>
        simp only [bind_ok, from_err, spec_ok]
        exact hr3
      | Ok u3 =>
        simp only [bind_ok]
        obtain ⟨ps3, hst3, xs3, hI3, hg3, hh3⟩ := hr3
        have hst13 := hst2.trans hst3
        have hwok : WaysOk (c.widening c.ann) e.place roots k W3.ways ps3 ys := by
          have h1 : WaysOk (c.widening c.ann) e.place roots k W1.ways ps1 ys := by
            intro j hj
            refine ⟨hwl j hj, fun i hi => ?_⟩
            obtain ⟨ρ', hρ'⟩ : ∃ ρ', ps1[i]? = some ρ' :=
              ⟨_, List.getElem?_eq_getElem (WorldId.wayReads_lt hst1.rep.ways hi)⟩
            have hm : MayRead' (c.widening c.ann) ρ ρ' :=
              (ha.reads ρ').mpr (Or.inl ((hreads ρ').mpr ⟨i, hρ', Or.inr ⟨j, hj, hi⟩⟩))
            exact ⟨ρ', hρ', hmay ρ' hm⟩
          exact waysOk_mono hst3.rep.ways hst13.ways hst13.places h1
        refine spec_bind (visit_ways_spec hS hT he hrep hδ hst3.rep
          hst3.wf hI3 hys hwok) ?_
        rintro ⟨r4, M4, W4, heap4, ⟨⟩⟩ hr4
        simp only [uncurry]
        cases r4 with
        | Err s =>
          simp only [bind_ok, from_err, spec_ok]
          exact hr4
        | Ok u4 =>
          simp only [bind_ok]
          obtain ⟨ps4, hst4, xs4, fs4, hI4, hg4, hys4⟩ := hr4
          have hst14 := hst12.trans (hst3.trans hst4)
          have hst24 := hst2.trans (hst3.trans hst4)
          have hkind4 : W4.kind = .Widening := hst14.kind.trans hkind
          have hg24 : Grows xs M2 M4 xs4 := hg3.trans hg4
          -- the places it reads by its record are met
          have hrd : ∀ ρ', ρ' ∈ a.reads → Follow (c.widening c.ann) k ρ' → InC xs4 ps4 ρ' := by
            intro ρ' hm hf
            obtain ⟨i, hρ', hi | ⟨j, hj, hji⟩⟩ := (hreads ρ').mp hm
            · exact inC_step hg4 hst4.places (hh3 i hi ρ' (QueryWays.pre_get hst2.places hρ') hf)
            · have hji4 : WayReads W4.ways j i := QueryWays.wayReads_prefix hst24.ways hji
              exact fol_complete hI4 hji4 (hys4 j hj) ρ'
                (QueryWays.pre_get (hst2.places.trans (hst3.places.trans hst4.places)) hρ') hf
          have hgv4 : ∀ Φ l fb, ρ = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
              ∃ g ∈ M4.out.givens.val, ps4[g.place.val]? = some ρ := by
            intro Φ l fb h1 h2
            obtain ⟨g, hg, hgp⟩ := hgiv2 Φ l fb h1 h2
            refine ⟨g, by rw [hg24.2]; exact hg, ?_⟩
            exact QueryWays.pre_get (hst3.places.trans hst4.places) hgp
          have hwork : ∀ {xs' : List Nat} {M' : eval.query.machine.Machine},
              Grows xs M2 M' xs' →
              ∃ ys, xs' = xs ++ ys ∧ M'.work.val.map (·.val) = M.work.val.map (·.val) ++ ys :=
            fun h => by rw [← hw2]; exact h.1
          cases hgl : rc.global with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            refine ⟨ps4, hst14, xs4, fs4, hI4.finish fun ρ0 hρ0 => ?_, hwork hg24⟩
            have hρ4 : ps4[id.val]? = some ρ :=
              QueryWays.pre_get (hst1.places.trans hst24.places) hρ
            rw [hρ4] at hρ0
            cases hρ0
            refine ⟨fun ρ' hm hf => ?_, hgv4⟩
            rcases (ha.reads ρ').mp hm with h | ⟨h, -⟩
            · exact hrd ρ' h hf
            · rw [← hglob, hgl] at h
              cases h
          | true =>
            simp only [↓reduceIte]
            have hag : a.global = true := by rw [← hglob, hgl]
            obtain ⟨Φ, l, fb, D, m, rfl, hb, hD, hm, hsup⟩ := ha.global.mp hag
            obtain ⟨u, fb', hnd, hu, -⟩ := exprRep_given hp.2
            have hnd1 : W1.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u fb') := by
              rw [hst1.ctx, hW.nodesEq]; exact hnd
            rw [vec_index_ok hnd1, bind_ok]
            simp only
            have hpf4 := heapExtends_frame hst14.heap hp.1
            refine spec_bind (gv_frame_instance hpf4) ?_
            intro inst hinst
            refine spec_bind (gv_instance_definition hinst) ?_
            intro d hd
            obtain rfl : u.val = l := hu.1
            have hog : OpenGiven (c.widening c.ann) ⟨Φ, .given u.val fb⟩ :=
              ⟨Φ, u.val, fb, D, m, rfl, hb, hD, hm, hsup⟩
            simp only [direct_global_reads,Std.bind_assoc,uncurry,bind_ok]
            refine spec_bind (global_reads_spec hS hT he hrep hδ hst4.rep hkind4 hst4.wf
              (QueryWays.pre_get (hst1.places.trans hst24.places) hρ) hreach
              hd.1.symm hog) ?_
            rintro ⟨r5, W5, heap5⟩ hr5

            cases r5 with
            | Err s =>
              simp only [bind_ok, from_err, spec_ok]
              exact hr5
            | Ok gset =>
              simp only [bind_ok]
              obtain ⟨ps5, hst5, gs, hgs, hgsl, hgsr⟩ := hr5
              have hI5 := hI4.mono hst4.rep hst5
              have hokg : ∀ i ∈ gs, ∃ ρ', ps5[i]? = some ρ' ∧
                  Reaches (c.widening c.ann) e.place ρ' ∧
                  (Follow (c.widening c.ann) k ρ' → FromRoots (c.widening c.ann) roots k ρ') := by
                intro i hi
                obtain ⟨ρ', hρ'⟩ : ∃ ρ', ps5[i]? = some ρ' :=
                  ⟨_, List.getElem?_eq_getElem (hgsl i hi)⟩
                have hgr : GlobalRead (c.widening c.ann) d.val u.val ρ' :=
                  (hgsr ρ').mp ⟨i, hi, hρ'⟩
                have hdd : d.val = Φ.instance.definition := hd.1
                rw [hdd] at hgr
                have hm : MayRead' (c.widening c.ann) ⟨Φ, .given u.val fb⟩ ρ' :=
                  (ha.reads ρ').mpr (Or.inr ⟨hag, (openRead_iff hog ρ').mpr hgr⟩)
                exact ⟨ρ', hρ', hmay ρ' hm⟩
              simp only [direct_reads,Std.bind_assoc,uncurry,bind_ok]
              refine spec_bind (visit_reads_spec hS hT he hrep hδ hst5.rep
                hst5.wf hI5 hgs hokg) ?_
              rintro ⟨r6, M6, W6, heap6⟩ hr6

              cases r6 with
              | Err s =>
                simp only [bind_ok, from_err, spec_ok]
                exact hr6
              | Ok u6 =>
                simp only [bind_ok, spec_ok]
                obtain ⟨ps6, hst6, xs6, hI6, hg6, hh6⟩ := hr6
                have hp56 := hst5.places.trans hst6.places
                refine ⟨ps6, (hst14.trans hst5).trans hst6, xs6, fs4, hI6.finish fun ρ0 hρ0 => ?_,
                  hwork (hg24.trans hg6)⟩
                have hρ6 : ps6[id.val]? = some ⟨Φ, .given u.val fb⟩ :=
                  QueryWays.pre_get (hst1.places.trans (hst24.places.trans hp56)) hρ
                rw [hρ6] at hρ0
                cases hρ0
                refine ⟨fun ρ' hm hf => ?_, fun Φ' l' fb'' h1 h2 => ?_⟩
                · rcases (ha.reads ρ').mp hm with h | ⟨-, h⟩
                  · exact inC_step hg6 hp56 (hrd ρ' h hf)
                  · obtain ⟨i, hi, hρ'⟩ := (hgsr ρ').mpr (by
                      rw [show d.val = Φ.instance.definition from hd.1]
                      exact (openRead_iff hog ρ').mp h)
                    exact hh6 i hi ρ' hρ' hf
                · obtain ⟨g, hg, hgp⟩ := hgv4 Φ' l' fb'' h1 h2
                  exact ⟨g, by rw [hg6.2]; exact hg, QueryWays.pre_get hp56 hgp⟩

/-- **The loop of `close`**: every place to visit visited, until none is left; then the closure. -/
theorem close_loop_spec {roots : Place → Prop}
    (subset : ∀ p, roots p → Reaches (c.widening c.ann) e.place p)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {k : eval.query.machine.Closure} {vals : List eval.request.ReqVal}
    (hvals : W.ctx.request.values.val = vals) {xs fs : List Nat}
    {M : eval.query.machine.Machine}
    (hI : MInv c roots k vals heap ps W.ways xs fs [] [] [] M)
    (hent : ∀ σ, roots σ → Follow (c.widening c.ann) k σ → InC xs ps σ) :
    directFinish M W heap ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WStep nodes c W heap ps r.2.2.1 r.2.2.2 ps' ∧
          ClosedOver c vals r.2.2.2 ps' k (FromRoots (c.widening c.ann) roots k) r.2.1.out
      | .Err s => s = .Index ⦄ := by
  unfold directFinish
  apply drop_spec
  unfold eval.query.machine.Machine.finish eval.query.machine.Machine.finish_loop
  have hfin := QueryFinite.reach_finite hS hT he
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.machine.Machine × eval.query.world.World × eval.heap.Heap × Unit) =>
      2 * (hfin.toFinset.card - q.1.out.places.items.val.length) + q.1.work.val.length)
    (inv := fun q => ∃ ps1 xs1 fs1, WStep nodes c W heap ps q.2.1 q.2.2.1 ps1 ∧
      MInv c roots k vals q.2.2.1 ps1 q.2.1.ways xs1 fs1 [] [] [] q.1 ∧
      (∀ σ, roots σ → Follow (c.widening c.ann) k σ → InC xs1 ps1 σ))
  · rintro ⟨m, W1, heap1, ⟨⟩⟩ ⟨ps1, xs1, fs1, hst, hI1, hent1⟩
    dsimp only at hst hI1 hent1 ⊢
    unfold eval.query.machine.Machine.finish_loop.body
    unfold alloc.vec.Vec.is_empty
    rw [bind_ok]
    by_cases hemp : m.work.length = 0
    · simp only [hemp, decide_true, ↓reduceIte, spec_ok]
      have hnil : m.work.val = [] := List.eq_nil_of_length_eq_zero hemp
      exact ⟨ps1, hst, hI1.closed hnil hent1⟩
    · simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hn : 0 < m.work.val.length := by
        have : m.work.length = m.work.val.length := rfl
        omega
      obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len m.work) (y := 1#usize)
        (by simp; omega)
      rw [hi, bind_ok]
      have hiv' : i.val = m.work.val.length - 1 := by simpa using hiv
      obtain ⟨x, hx, hsplit⟩ := Lemma.Link.QueryGraph.stack_split hn
      rw [← hiv'] at hx
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨v, hv, hvv⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize m.work i 0#usize (by rfl))
      rw [hv, bind_ok]
      have hvv' : v.val = m.work.val.take (m.work.val.length - 1) := by
        rw [hvv, hiv']
        simp [List.resize, Nat.sub_eq_zero_of_le
          (show m.work.val.length - 1 ≤ m.work.val.length by omega)]
      have hwm : m.work.val.map (·.val) = v.val.map (·.val) ++ [x.val] := by
        rw [hvv']
        conv_lhs => rw [hsplit]
        simp
      obtain ⟨hIp, hid, hwk⟩ := hI1.pop hwm
      have hvals1 : W1.ctx.request.values.val = vals := by rw [hst.ctx]; exact hvals
      refine spec_bind (visit_spec hS hT he hrep hδ subset hst.rep (hst.kind.trans hkind) hst.wf hvals1
        hIp hid hwk) ?_
      rintro ⟨r, m1, W2, heap2, ⟨⟩⟩ hr
      simp only [uncurry]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        obtain ⟨ps2, hst2, xs2, fs2, hI2, ys, hxs2, hw2⟩ := hr
        refine ⟨⟨ps2, xs2, fs2, hst.trans hst2, hI2, fun σ hs hf => ?_⟩, ?_⟩
        · obtain ⟨j, hj, hjp⟩ := hent1 σ hs hf
          exact ⟨j, by rw [hxs2]; exact List.mem_append_left _ hj,
            QueryWays.pre_get hst2.places hjp⟩
        · have hl1 : m.out.places.items.val.length = xs1.length := by
            rw [← hI1.places.1, List.length_map]
          have hl2 : m1.out.places.items.val.length = xs2.length := by
            rw [← hI2.places.1, List.length_map]
          have hN2 : xs2.length ≤ hfin.toFinset.card :=
            xs_le_card hst2.rep.table.2.1 hI2.places.2.1 hI2.lt
              (fun i hi ρ hρ => (hI2.closes i hi ρ hρ).reached subset) hfin
          have hw2l : m1.work.val.length = v.val.length + ys.length := by
            have := congrArg List.length hw2
            simpa using this
          have hvl : v.val.length + 1 = m.work.val.length := by
            have := congrArg List.length hwm
            simp only [List.length_map, List.length_append, List.length_singleton] at this
            omega
          rw [hxs2, List.length_append] at hN2 hl2
          show 2 * (hfin.toFinset.card - m1.out.places.items.val.length) + m1.work.val.length <
            2 * (hfin.toFinset.card - m.out.places.items.val.length) + m.work.val.length
          omega
  · exact ⟨ps, xs, fs, WStep.refl hwf hW, hI, hent⟩

/-- **`close`** from the place of the entry, in the world of the requests that widen the request:
the closure, or a stop for the indices. -/
theorem close_full_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    (k : eval.query.machine.Closure) {vals : List eval.request.ReqVal}
    (hvals : W.ctx.request.values.val = vals) {entry : eval.outcome.Place}
    (hp : PlaceRep nodes heap entry e.place) :
    eval.query.machine.close W heap entry k ⦃ r => match r.1 with
      | .Ok cl => ∃ ps', WStep nodes c W heap ps r.2.1 r.2.2 ps' ∧
          ClosedRep c vals r.2.2 ps' k e.place cl
      | .Err s => s = .Index ⦄ := by
  apply Lemma.Link.WorldStorage.close_spec
  unfold eval.query.machine.try_close
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq W.kind .Widening ⦃ _ ⦄
    rw [hkind]
    simp [eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq]
  intro bb hbb
  have hbb' : bb = false := by simpa [hkind] using hbb
  subst hbb'
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  simp only [eval.query.machine.Machine.try_new,Lemma.Link.QueryTable.direct_new_ids,
    Lemma_irEvalTableIndexBuffer.index,try_id_eq,direct_meet,direct_finish,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind idSet_new_spec ?_
  intro is his
  refine spec_bind TableSpec.new_spec ?_
  rintro kt ⟨hkt, hwkt⟩
  refine spec_bind (id_spec hW hp) ?_
  rintro ⟨r, W1⟩ ⟨hc1, hk1, hw1, ps1, hpre, hW1, hr⟩

  have hst1 : WStep nodes c W heap ps W1 heap ps1 :=
    ⟨heapExtends_refl _, hwf, hc1, hk1, hpre, by rw [hw1], hW1⟩
  cases r with
  | Err s =>
    simp only [bind_ok, from_err, spec_ok]
    exact hr
  | Ok val =>
    simp only [bind_ok]
    have hI0 : MInv c (Eq e.place) k vals heap ps1 W1.ways [] [] [] [] []
        { out := { closure := k
                   givens := (alloc.vec.Vec.new eval.query.machine.GivenAt)
                   places := is }
          followed := kt
          work := (alloc.vec.Vec.new Usize) } := by
      refine ⟨rfl, his, by simp, by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
        by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
        ⟨hwkt, List.nodup_nil, fun a b d => ?_⟩, by simp, by simp⟩
      simp [keyGet, hkt]
    refine spec_bind (meet_spec hS hT he hrep hδ hW1 hwf hI0 hr Reaches.here
      (fun hf => ⟨_, rfl, closes_here hf⟩)) ?_
    rintro ⟨r2, m, W2, heap1⟩ hr2

    cases r2 with
    | Err s =>
      simp only [bind_ok, from_err, spec_ok]
      exact hr2
    | Ok u =>
      simp only [bind_ok]
      obtain ⟨ps2, hst2, xs2, hI2, -, hent⟩ := hr2
      have hvals2 : W2.ctx.request.values.val = vals := by
        rw [hst2.ctx, hc1]; exact hvals
      refine spec_bind (close_loop_spec hS hT he hrep hδ (roots := Eq e.place)
        (by rintro _ rfl; exact Reaches.here) hst2.rep (hst2.kind.trans
        (hk1.trans hkind)) hst2.wf hvals2 hI2 (by rintro _ rfl; exact hent)) ?_
      rintro ⟨r3, m3, W3, heap3⟩ hr3

      cases r3 with
      | Err s =>
        simp only [bind_ok, from_err, spec_ok]
        exact hr3
      | Ok cl =>
        simp only [bind_ok, spec_ok]
        obtain ⟨ps3, hst3, h3⟩ := hr3
        rw [FromRoots.single] at h3
        exact ⟨ps3, (hst1.trans hst2).trans hst3, h3⟩

end Calls

end Lemma.Link.CloseLoop
