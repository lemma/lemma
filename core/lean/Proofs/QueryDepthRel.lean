module
public import Proofs.QueryDepth
public import Proofs.QuerySimDefs

/-! D2 of part D (`sim_plan.md` section F), under fix C: a related value, thunk, instance, frame or
outcome (`VRel`, `TRel`, `IRel`, `FRel`, `ORel`) nests at most as deep as the one it relates to.
`FRel.elem` relates a binder at a position `j ≠ 0` to a binder at the position `0`, which
`Frame.DepthLE` does not count, and every other relation keeps the binders and their positions.
Split out of `QueryDepth.lean` so that the depth of answers does not import the simulation. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepth
/-! ## D2: the depth of a related value -/

theorem idx_of_mem {α β : Type} {l : List α} {l' : List β} (hl : l.length = l'.length) {y : β}
    (hy : y ∈ l') : ∃ (k : Nat) (x : α), l[k]? = some x ∧ l'[k]? = some y ∧ x ∈ l := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
  have hk' : k < l.length := by
    have := (List.getElem?_eq_some_iff.mp hk).1
    omega
  exact ⟨k, l[k], List.getElem?_eq_getElem hk', hk, List.getElem_mem hk'⟩

/-- A frame nests at most `n` deep when its instance does and its binders at a position other than
`0` do. -/
theorem p2_frame_of {n : Nat} {Φ : Frame} (hi : Instance.DepthLE n Φ.instance)
    (hb : ∀ b ∈ Φ.bound, b.1.2 ≠ 0 → Thunk.DepthLE n b.1.1) : Frame.DepthLE n Φ := by
  cases Φ with
  | mk i bs ow => exact .mk hi hb

variable {w : World}

mutual

theorem vrel_depth {v v' : Value} (h : VRel w v v') {n : Nat} (hd : Value.DepthLE n v) :
    Value.DepthLE n v' :=
  match v, v', h with
  | _, _, .same => hd
  | .range a b, .range a' b', .range ha hb' => by
    cases hd with
    | range hda hdb => exact .range (vrel_depth ha hda) (vrel_depth hb' hdb)
  | .list ts, .list ts', .list hl h => by
    cases hd with
    | list hdt =>
      refine .list fun t' ht' => ?_
      obtain ⟨k, t, h1, h2, ht⟩ := idx_of_mem hl ht'
      exact trel_depth (h k t t' h1 h2) (hdt t ht)
  | .inst i, .inst i', .inst h => by
    cases hd with
    | inst hdi => exact .inst (irel_depth h hdi)
  | .keyed rows, .keyed rows', .keyed hl hi hn hv _ => by
    cases hd with
    | keyed hdi hdv =>
      refine .keyed (fun r' hr' => ?_) (fun r' hr' x' hx' => ?_)
      · obtain ⟨k, r, h1, h2, hr⟩ := idx_of_mem hl hr'
        exact irel_depth (hi k r r' h1 h2) (hdi r hr)
      · obtain ⟨k, r, h1, h2, hr⟩ := idx_of_mem hl hr'
        obtain ⟨m, x, h3, h4, hx⟩ := idx_of_mem (hn k r r' h1 h2) hx'
        exact vrel_depth (hv k r r' m x x' h1 h2 h3 h4) (hdv r hr x hx)

theorem trel_depth {t t' : Thunk} (h : TRel w t t') {n : Nat} (hd : Thunk.DepthLE n t) :
    Thunk.DepthLE n t' :=
  match t, t', h with
  | _, _, .same => hd
  | .ready v, .ready v', .ready h => by
    cases hd with
    | ready hdv => exact .ready (vrel_depth h hdv)
  | .pending e Φ, .pending _ Φ', .pending h => by
    cases hd with
    | pending hdf => exact .pending (frel_depth h hdf)

theorem irel_depth {i i' : Instance} (h : IRel w i i') {n : Nat} (hd : Instance.DepthLE n i) :
    Instance.DepthLE n i' :=
  match i, i', h with
  | _, _, .same => hd
  | .mk d p args, .mk _ p' args', .mk _ hl _ h => by
    cases hd with
    | mk hda =>
      refine .mk fun a' ha' => ?_
      obtain ⟨k, a, h1, h2, ha⟩ := idx_of_mem hl ha'
      exact trel_depth (h k a a' h1 h2) (hda a ha)

theorem frel_depth {Φ Ψ : Frame} (h : FRel w Φ Ψ) {n : Nat} (hd : Frame.DepthLE n Φ) :
    Frame.DepthLE n Ψ :=
  match Φ, Ψ, h with
  | _, _, .same => hd
  | .mk i [] ow, .mk i' [] _, .base h => by
    cases hd with
    | mk hdi _ => exact .mk (irel_depth h hdi) (by simp)
  | _, _, @FRel.keep _ Φ Ψ op t t' j h ht => by
    obtain ⟨hdi, hdt⟩ := frame_inv hd
    simp only [extend_bound, extend_instance, List.mem_cons, forall_eq_or_imp] at hdi hdt
    have hΨ := frame_inv (frel_depth h (p2_frame_of hdi hdt.2))
    refine p2_frame_of (by simpa using hΨ.1) ?_
    simp only [extend_bound, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun hj => trel_depth ht (hdt.1 hj), hΨ.2⟩
  | _, _, @FRel.elem _ Φ Ψ op l b t j h _ _ _ _ => by
    obtain ⟨hdi, hdt⟩ := frame_inv hd
    simp only [extend_bound, extend_instance, List.mem_cons, forall_eq_or_imp] at hdi hdt
    have hΨ := frame_inv (frel_depth h (p2_frame_of hdi hdt.2))
    refine p2_frame_of (by simpa using hΨ.1) ?_
    simp only [extend_bound, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun h0 => absurd rfl h0, hΨ.2⟩

end

end QueryDepth

open QueryDepth

/-- **D2'**: a related frame nests at most as deep as the frame it relates to. -/
theorem FRel.depth {w : World} {Φ Ψ : Frame} {n : Nat} (h : FRel w Φ Ψ)
    (hd : Frame.DepthLE n Φ) : Frame.DepthLE n Ψ :=
  frel_depth h hd

theorem TRel.depth {w : World} {t t' : Thunk} {n : Nat} (h : TRel w t t')
    (hd : Thunk.DepthLE n t) : Thunk.DepthLE n t' :=
  trel_depth h hd

theorem VRel.depth {w : World} {v v' : Value} {n : Nat} (h : VRel w v v')
    (hd : Value.DepthLE n v) : Value.DepthLE n v' :=
  vrel_depth h hd

theorem IRel.depth {w : World} {i i' : Instance} {n : Nat} (h : IRel w i i')
    (hd : Instance.DepthLE n i) : Instance.DepthLE n i' :=
  irel_depth h hd

theorem ORel.depth {w : World} {o o' : Outcome} {n : Nat} (h : ORel w o o')
    (hd : o.DepthLE n) : o'.DepthLE n := by
  cases h with
  | val h => exact vrel_depth h hd
  | violation => trivial

/-- A target outcome related to a source outcome that nests within the source's depth limit nests
within the target's: the target step shows `AStep.step`'s `hd`. -/
theorem SimWorlds.depth_out {w₁ w₂ : World} (hW : SimWorlds w₁ w₂) {o o' : Outcome}
    (h : ORel w₂ o o') (hd : o.DepthLE w₁.depthLimit) : o'.DepthLE w₂.depthLimit :=
  outcome_mono (ORel.depth h hd) hW.depth

end Lemma.Ir
