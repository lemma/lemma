module
public import Proofs.QueryDepth
public import Specification.Ir.QueryWorld
public import Proofs.BoundCoverVal4

/-! Part D3 of the finite world (`sim_plan.md` section F): every value that a place may have in a
world nests at most `World.depthLimit` deep, for every world, so for `Ctx.wideningCh c A L Ch` and
`Ctx.acceptingCh c A L Ch` with every `Ch`. A rule of a place gives a value within the limit
(`AStep.step` has it as a premise), a value out of nothing is rigid (depth `0`), a supplied value
holds only rows with no arguments (depth `0`), and every other value is one that is read: an outcome
of a place, a ready element of a list, or a keyed table of read values. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepth

namespace QueryDepthW

theorem rigid_depth {n : Nat} : ∀ {v : Value}, v.Rigid → Value.DepthLE n v
  | _, .scalar h => by
    rename_i v
    cases v <;> simp [view] at h <;> constructor
  | _, .range ha hb => .range (rigid_depth ha) (rigid_depth hb)

theorem rigid_outcome {n : Nat} {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : o.DepthLE n := by
  cases o with
  | val v => exact rigid_depth (hv v rfl)
  | violation => trivial

theorem raise_depth {n : Nat} (c : Ctx) (Φ : Frame) (r : Requirement) :
    (c.raise Φ r).DepthLE n := trivial

theorem violationOf_depth {n : Nat} {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    o.DepthLE n := by
  unfold _root_.Lemma.Ir.violationOf at h
  split at h
  · simp at h
  · cases h; trivial

theorem supplied_depth {n N : Nat} {c : Ctx} {Φ : Frame} {l : Nat} {T : Ty} {o : Outcome}
    (h : Supplied c N Φ l T o) : o.DepthLE n := by
  cases h with
  | shape => trivial
  | rows =>
    refine Value.DepthLE.list fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact .ready (.inst (.mk (by simp)))

theorem strict_depth {n : Nat} {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (hos : ∀ x ∈ os, x.DepthLE n) (h : strict os f = some o)
    (hf : ∀ vs, (∀ v ∈ vs, Value.DepthLE n v) → ∀ o', f vs = some o' → o'.DepthLE n) :
    o.DepthLE n := by
  unfold strict at h
  split at h
  · obtain ⟨vs, hvs, hf'⟩ := Option.bind_eq_some_iff.mp h
    exact hf vs (fun v hv => hos _ (BoundProof.mapM_value_mem hvs v hv)) o hf'
  · unfold Outcome.combined at h
    exact violationOf_depth h

theorem keyedOut_depth {n : Nat} {c : Ctx} {Φ : Frame} {b : Bool} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, Value.DepthLE n v) (h : keyedOut c Φ b vs = some o) : o.DepthLE n := by
  unfold keyedOut at h
  obtain ⟨rows, hrows, h⟩ := Option.bind_eq_some_iff.mp h
  have hr : ∀ r ∈ rows, Instance.DepthLE n r.1 := by
    intro r hr
    have := hv _ (BoundProof.parseRows_inst _ _ hrows r hr)
    cases this with
    | inst h => exact h
  have hk : ∀ r ∈ rows, ∀ x ∈ r.2, Value.DepthLE n x :=
    fun r hr x hx => hv _ (BoundProof.parseRows_key _ _ hrows r hr x hx)
  split at h
  · exact violationOf_depth h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      split
      · exact .keyed hr hk
      · exact .bool
    · simp only [Option.some.injEq] at h; subst h; exact .bool

/-- The thunks of a list value within `n` are within `n`. -/
theorem asList_depth {n : Nat} {v : Value} {ts : List Thunk} (h : Value.DepthLE n v)
    (hv : v.asList? = some ts) : ∀ t ∈ ts, Thunk.DepthLE n t := by
  cases h with
  | list h => simp only [Value.asList?, Option.some.injEq] at hv; subst hv; exact h
  | keyed hi _ =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact .ready (.inst (hi r hr))
  | _ => simp [Value.asList?] at hv

theorem ready_depth {n : Nat} {t : Thunk} (h : Thunk.DepthLE n t) :
    ∀ v, t = .ready v → Value.DepthLE n v := by
  intro v hv
  subst hv
  cases h with
  | ready h => exact h

theorem forces_depth {n : Nat} {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) (ht : ∀ v, t = .ready v → Value.DepthLE n v)
    (hM : ∀ r ∈ rs, ∀ o', M r = some o' → o'.DepthLE n) : o.DepthLE n := by
  cases h with
  | ready => exact ht _ rfl
  | pending h => exact hM _ (by simp) _ h

variable {w : World}

mutual

/-- **D3**: every outcome that a place may have in a world nests at most its limit deep. -/
theorem _root_.Lemma.Ir.MayOut.depth {π : Place} {o : Outcome} (h : MayOut w π o) : o.DepthLE w.depthLimit :=
  match h with
  | .step h hr => AStep.depth h fun r hr' o' hM => MayOut.depth (hr r hr' o' hM)
  | .free _ _ hv => rigid_outcome hv
  | .split _ _ _ hv => rigid_outcome hv
  | .opened _ _ _ _ hv => rigid_outcome hv
  | .unknown _ hv => rigid_outcome hv
  | .element _ ht ho => ForceOut.depth ho (ElemFrom.depth ht)
  | .pick _ _ _ ht ho => ForceOut.depth ho (ElemFrom.depth ht)
  | .pickFree _ _ _ hv => rigid_outcome hv
  | .product _ _ ho => MayOut.depth ho
  | .changing _ _ hv => rigid_outcome hv

/-- A ready element that the lists of a place may hold is within the limit. -/
theorem _root_.Lemma.Ir.ElemFrom.depth {π : Place} {t : Thunk} (h : ElemFrom w π t) :
    ∀ v, t = .ready v → Value.DepthLE w.depthLimit v :=
  match h with
  | .list h hv ht => ready_depth (asList_depth (MayOut.depth h) hv _ ht)
  | .map _ _ => fun _ h => by cases h
  | .pass _ _ ht => ElemFrom.depth ht
  | .member _ _ _ _ ht => ElemFrom.depth ht
  | .picked _ _ _ _ ht => ElemFrom.depth ht
  | .head _ _ _ ht => ElemFrom.depth ht
  | .tail _ _ _ _ ht => ElemFrom.depth ht
  | .found _ _ _ _ _ _ _ ht => ElemFrom.depth ht
  | .fallback _ _ _ ht => ElemFrom.depth ht

theorem _root_.Lemma.Ir.ForceOut.depth {t : Thunk} {o : Outcome} (h : ForceOut w t o)
    (ht : ∀ v, t = .ready v → Value.DepthLE w.depthLimit v) : o.DepthLE w.depthLimit :=
  match h with
  | .ready => ht _ rfl
  | .pending h => MayOut.depth h

theorem _root_.Lemma.Ir.KeysW.depth {ts : List Thunk} {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os)
    (ht : ∀ t ∈ ts, ∀ v, t = .ready v → Value.DepthLE w.depthLimit v) :
    ∀ o ∈ os, o.DepthLE w.depthLimit :=
  match h with
  | .nil => fun _ h => by simp at h
  | .cons hj _ hl hk hr => by
    intro o ho
    rcases List.mem_cons.mp ho with he | ho
    · rw [he]
      exact ForceOut.depth hj (ht _ List.mem_cons_self)
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp ho
        have hm' := (List.getElem?_eq_some_iff.mp hm).1
        rw [hl] at hm'
        exact MayOut.depth (hk m _ o (List.getElem?_eq_getElem hm') hm)
      · exact KeysW.depth hr (fun t ht' => ht t (List.mem_cons_of_mem _ ht')) o ho
  | .none hf _ hr => by
    intro o ho
    rcases List.mem_cons.mp ho with he | ho
    · rw [he]
      exact ForceOut.depth hf (ht _ List.mem_cons_self)
    · exact KeysW.depth hr (fun t ht' => ht t (List.mem_cons_of_mem _ ht')) o ho

/-- The rule of a place gives an outcome within the limit from read outcomes within the limit. -/
theorem _root_.Lemma.Ir.AStep.depth {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : AStep w M π rs o)
    (hM : ∀ r ∈ rs, ∀ o', M r = some o' → o'.DepthLE w.depthLimit) : o.DepthLE w.depthLimit :=
  match h with
  | .step _ _ _ hd => hd
  | .supplied _ _ _ _ ho => supplied_depth ho
  | .openReads .. => raise_depth _ _ _
  | .member _ _ _ h => hM _ (by simp) _ h
  | .head hl hv h => forces_depth h
      (ready_depth (asList_depth (MayOut.depth hl) hv _ List.mem_cons_self))
      (fun r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h')
  | .tail hl hv ht h => forces_depth h
      (ready_depth (asList_depth (MayOut.depth hl) hv _ (List.mem_of_getLast? ht)))
      (fun r hr o' h' => hM r (List.mem_cons_of_mem _ hr) o' h')
  | .found hl hv ht _ _ h _ => forces_depth h
      (ready_depth (asList_depth (MayOut.depth hl) hv _ (List.mem_of_getElem? ht)))
      (fun r hr o' h' => hM r (List.mem_append_right _ hr) o' h')
  | .keys _ hl hv h ho => strict_depth
      (KeysW.depth h fun t ht => ready_depth (asList_depth (MayOut.depth hl) hv t ht)) ho
      (fun _ hvs _ hf => keyedOut_depth hvs hf)

end

/-- D3 for the widening world. -/
theorem widening_depth {c : Ctx} {A : Annotations} {L : Limits} {Ch : Place → Prop} {π : Place}
    {o : Outcome} (h : MayOut (Ctx.wideningCh c A L Ch) π o) :
    o.DepthLE (c.prog.bound A L.rows) :=
  MayOut.depth h

/-- D3 for the accepting world. -/
theorem accepting_depth {c : Ctx} {A : Annotations} {L : Limits} {Ch : Place → Prop} {π : Place}
    {o : Outcome} (h : MayOut (Ctx.acceptingCh c A L Ch) π o) :
    o.DepthLE (c.prog.bound A L.rows) :=
  MayOut.depth h

/-- The instance that `AInstanceAt` reaches is at its key. -/
theorem _root_.Lemma.Ir.AInstanceAt.path_eq {w : World} {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) : i.path = p := by
  cases h with
  | root => rfl
  | app _ _ _ hp => exact hp
  | row _ _ _ _ _ _ hp => exact hp

end QueryDepthW

end Lemma.Ir
