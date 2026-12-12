module
public import Proofs.Query.RoomLedgerWalkGlob
public import Proofs.Room.GstBound

/-! The room of the walks, route B, layer 5 (rw-run-4, job 1): **the steps of a global walk within
`Gst` and its instances within `Ins`**.

The canonical instances of a global walk are distinct instances of the walks whose roots are the
first met (`WalkInst ∧ RootsFirst`), so those of each definition `q` are at most `3/2 * framesOf q`
(`walkInsts_card_le_two`), at most `Cm * framesOf q`. Each has at most
`appsOf q + rowLists q * (N + 1)` children (`global_children_L`), one step per child: the steps are
at most `Gst` (`steps_le_Gst`), the instances at most `Ins`. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Link.RoomLedger

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal}

/-- The steps one canonical instance of the definition `q` may make (its children). -/
noncomputable def stepCost (P : Program) (A : Annotations) (N q : Nat) : Nat :=
  appsOf P A q + rowLists P q * (N + 1)

/-- **The canonical instances of each definition are at most `Cm * framesOf`**, and of a definition
of the program. -/
theorem walk_fibres (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T) (CI : Finset Instance)
    (hJ : ∀ J ∈ CI, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path) :
    (∀ q, (CI.filter (·.definition = q)).card ≤ Cm * w.ctx.prog.framesOf A L.rows q) ∧
    ∀ J ∈ CI, J.definition < w.ctx.prog.definitions.length := by
  have hch := firstMet_choice E (goodMet_roots hGM)
  have hok : ∀ J ∈ CI, KeyOK w A r (firstMet w T) J.path :=
    fun J hJm => walkInst_keyOK E hrq (hJ J hJm).1 (hJ J hJm).2
  refine ⟨fun q => ?_, fun J hJm => ?_⟩
  · have := walkInsts_card_le_two E hch hreq CI (fun J hJm => (hJ J hJm).1) hok q
    unfold Cm
    omega
  · exact (ck_cases E (hok J hJm) (walkInst_site E (hJ J hJm).1)).1

/-- A sum over distinct instances by their definitions. -/
theorem sum_fibres (CI : Finset Instance) (n : Nat) (c : Nat → Nat)
    (hdef : ∀ J ∈ CI, J.definition < n) :
    ∑ J ∈ CI, c J.definition = ∑ q ∈ Finset.range n, (CI.filter (·.definition = q)).card * c q := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := (·.definition)) (t := Finset.range n)
    fun J hJ => Finset.mem_range.mpr (hdef J hJ)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_congr rfl fun J hJ => by rw [(Finset.mem_filter.mp hJ).2], Finset.sum_const,
    smul_eq_mul]

/-- **The steps of a global walk are at most `Gst`** (job 1): over distinct canonical instances of
the walks whose roots are the first met, the children each may have sum to at most `Gst`. -/
theorem walk_cost_le_Gst (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T) (Js : List Instance)
    (hnd : Js.Nodup)
    (hJ : ∀ J ∈ Js, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path) :
    (Js.map fun J => stepCost w.ctx.prog A L.rows J.definition).sum ≤ Gst w.ctx.prog A L.rows := by
  set P := w.ctx.prog
  obtain ⟨hfib, hdef⟩ := walk_fibres E hrq hreq hGM Js.toFinset
    (fun J hJm => hJ J (List.mem_toFinset.mp hJm))
  have h1 : (Js.map fun J => stepCost P A L.rows J.definition).sum =
      ∑ J ∈ Js.toFinset, stepCost P A L.rows J.definition := (List.sum_toFinset _ hnd).symm
  rw [h1, sum_fibres _ _ _ hdef, ← list_sum_range]
  exact steps_le_Gst P A L.rows _ fun q _ => hfib q

/-- **The canonical instances of a global walk are at most `Ins`**. -/
theorem walk_insts_le_Ins (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v)
    (hreq : ReqRowsIn r L.rows) {T : List Key} (hGM : GoodMet w T) (Js : List Instance)
    (hnd : Js.Nodup)
    (hJ : ∀ J ∈ Js, QueryWorld.WalkInst w J ∧ QueryWorld.RootsFirst w T J.path) :
    Js.length ≤ Ins w.ctx.prog A L.rows := by
  set P := w.ctx.prog
  obtain ⟨hfib, hdef⟩ := walk_fibres E hrq hreq hGM Js.toFinset
    (fun J hJm => hJ J (List.mem_toFinset.mp hJm))
  have h1 : Js.length = ∑ J ∈ Js.toFinset, (fun _ : Nat => 1) J.definition := by
    simp [List.toFinset_card_of_nodup hnd]
  rw [h1, sum_fibres Js.toFinset _ (fun _ : Nat => 1) hdef]
  unfold Ins
  rw [list_sum_range, Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => by simpa using hfib q

end Lemma.Link.RoomCount
