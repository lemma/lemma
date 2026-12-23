module
public import Proofs.RecursiveRowAdmission

public import Proofs.QueryOutcomeFrameOwnStep
public import Proofs.QueryOutcomeFrameHold

/-! **What a place keeps without being good** (`Keeps`): a check on the instances and the binders of
frames that holds of the instances and the binders that a place in a frame of it makes, holds of every
outcome and element of such a place (`keep_mayOut`, `keep_elem`), in any world. Only reading a unit
along a path starts at the root, and what it reads gives no instance.

**A place below a row that a request may yet give stays below it** (`Below`): the path of the instance
of its frame starts with the position `0`, and so does that of every instance in its frame
(`keeps_below`). A frame is `Sorted` when every frame in it whose path starts with the position `0` is
below such a row, and a place keeps that too (`keeps_sorted`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Possible

open FrameOwn

variable {C : Check}

theorem rigid_at {v : Value} (h : v.Rigid) : HoldV C v := by
  induction h with
  | scalar hv =>
    rename_i v
    cases v with
    | bool b => exact .bool b
    | num q => exact .num q
    | amt q m => exact .amt q m
    | text s => exact .text s
    | _ => simp [view] at hv
  | range _ _ iha ihb => exact .range iha ihb

theorem rigid_out {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : HoldO C o := by
  cases o with
  | val v => exact rigid_at (hv v rfl)
  | violation => trivial

theorem pending_frame {e : Expr} {Ψ : Frame} (ht : HoldT C (.pending e Ψ)) : HoldF C Ψ := by
  cases ht with
  | pending hf => exact hf

theorem bound_frame {Φ : Frame} {k : Nat} {t : Thunk} {j : Nat} {op : Expr} (hF : HoldF C Φ)
    (hk : Φ.bound[k]? = some ((t, j), op)) : HoldT C t :=
  hF.bound _ (List.mem_of_getElem? hk)

theorem sound_restrict {M : Memo} {rs : List Place}
    (hM : ∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o') :
    SoundHold C (FrameHold.restrict M rs) := by
  intro r o h hF
  simp only [FrameHold.restrict] at h
  split at h
  · exact hM r (by assumption) hF o h
  · cases h

variable {w : World}

/-- **What the check `C` needs of the world `w`** for a place in a frame of it to keep it: it holds of
the instances and the binders that the rule of such a place makes. -/
structure Keeps (w : World) (C : Check) : Prop where
  app : ∀ {Φ : Frame} (f n : Nat) (args : List (Nat × Expr)), HoldF C Φ →
    C.inst (.mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ)))
  row : ∀ {Φ : Frame} (dd l j : Nat), HoldF C Φ →
    C.inst (w.ctx.prog.rowInstance Φ.instance l dd j)
  sup : ∀ dd, C.inst (.mk dd rowPath [])
  list : ∀ {Φ : Frame} {l op : Expr} {v : Value} {ts : List Thunk} {t : Thunk} {j : Nat}, HoldF C Φ →
    MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts → t ∈ ts → C.bind Φ op t j
  pend : ∀ {Φ : Frame} {op l : Expr}, HoldF C Φ → C.bind Φ op (.pending l Φ) 0
  own : ∀ i o, C.own i o

theorem Keeps.extend (K : Keeps w C) {Φ : Frame} (h : HoldF C Φ) (op l : Expr) :
    HoldF C (Φ.extend op (.pending l Φ) 0) := HoldF.extend h (HoldT.pending h) (K.pend h)

theorem Keeps.member (K : Keeps w C) {j : Instance} (h : HoldV C (.inst j)) (l : Nat) :
    HoldF C (j.frame l) := h.inst_inv.frame (K.own _ _)

/-- The rule of a place in a frame that satisfies `C`. -/
theorem step_keep (K : Keeps w C) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o')
    (hM : ∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o')
    (hF : HoldF C π.frame) (h : Step w.ctx M π rs o) :
    HoldO C o ∧ ∀ r ∈ rs, π.Flows r → HoldF C r.frame := by
  refine step_hold (fun f n args _ _ => K.app f n args hF)
    (fun l _ _ _ _ _ _ _ _ _ _ _ j _ => HoldI.mk (K.row _ l (j + 1) hF) ?_) ?_ (fun _ _ => K.own _ _)
    (fun _ _ _ _ _ _ _ => K.own _ _) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => K.own _ _)
    (sound_restrict hM) hF (h.congr (FrameHold.eqOn_restrict M rs))
  · intro a ha
    obtain ⟨_, y, _, _, _, eq⟩ := RecursiveRows.captured_origin ha
    rw [eq]
    exact HoldT.pending (hF.instance'.frame (K.own _ _))
  intro l b v ts _ hm hv j t ht
  simp only [FrameHold.restrict] at hm
  split at hm
  · exact K.list hF (hr _ (by assumption) _ hm) hv (List.mem_of_getElem? ht)
  · cases hm

mutual

theorem keep_aStep (K : Keeps w C) {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : AStep w M π rs o)
    (hF : HoldF C π.frame) (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o')
    (hM : ∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o') :
    HoldO C o ∧ ∀ r ∈ rs, π.Flows r → HoldF C r.frame :=
  match h with
  | .step hs _ _ => step_keep K hr hM hF hs
  | .supplied _ _ _ _ ho => ⟨by
      cases ho with
      | shape => exact HoldO.raise _ _ _
      | rows hT =>
        refine HoldV.list fun t ht => ?_
        simp only [List.mem_singleton] at ht
        subst ht
        unfold World.possibleRow
        split
        · exact HoldT.ready (HoldV.inst (HoldI.mk (K.sup _) (by simp)))
        · refine HoldT.ready (HoldV.inst (HoldI.mk (K.row _ _ 0 hF) ?_))
          intro a ha
          obtain ⟨_, y, _, _, _, eq⟩ := RecursiveRows.captured_origin ha
          rw [eq]
          exact HoldT.pending (hF.instance'.frame (K.own _ _)), by simp⟩
  | .openReads hb _ _ _ _ _ _ => ⟨HoldO.raise _ _ _, fun r _ hf => by simp [Place.Flows, hb] at hf⟩
  | .member hj _ _ hM' => by
    have hJ := keep_mayOut K hj hF
    exact ⟨hM _ (by simp) (K.member hJ _) _ hM', fun r _ hf => by simp [Place.Flows] at hf⟩
  | @AStep.head _ _ Φ l v t ts rt o hl hv hFo => by
    have hv' := HoldV.asList_inv (keep_mayOut K hl hF) hv
    have hf := forces_sit (sound_restrict (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (FrameHold.eqOn_restrict M rt))
      (hv' t (by simp))
    exact ⟨hf.1, fun r _ hf' => by simp [Place.Flows] at hf'⟩
  | @AStep.tail _ _ Φ l v t ts rt o hl hv ht hFo => by
    have hv' := HoldV.asList_inv (keep_mayOut K hl hF) hv
    have hf := forces_sit (sound_restrict (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (FrameHold.eqOn_restrict M rt))
      (hv' t (List.mem_of_getLast? ht))
    exact ⟨hf.1, fun r _ hf' => by simp [Place.Flows] at hf'⟩
  | @AStep.found _ _ Φ l cond v ts k t rt o hl hv ht _ _ hFo _ => by
    have hv' := HoldV.asList_inv (keep_mayOut K hl hF) hv
    have hf := forces_sit (sound_restrict (rs := rt)
      (fun r hr => hM r (List.mem_append_right _ hr))) (hFo.congr (FrameHold.eqOn_restrict M rt))
      (hv' t (List.mem_of_getElem? ht))
    exact ⟨hf.1, fun r _ hf' => by simp [Place.Flows] at hf'⟩
  | .keys hx hl hv hK ho => by
    have hv' := HoldV.asList_inv (keep_mayOut K hl hF) hv
    have hk := keep_keys K hK hv'
    refine ⟨strict_sit ho hk (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr hf
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp [Place.Flows] at hf
    · simp only [Place.Flows] at hf
      subst hf
      exact hF
termination_by structural h

theorem keep_keys (K : Keeps w C) {ts : List Thunk} {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os) :
    (∀ t ∈ ts, HoldT C t) → ∀ o ∈ os, HoldO C o :=
  match h with
  | .nil => fun _ => by simp
  | @KeysW.cons _ t rest j ps rr oks os hf hp hl hk hr => fun ht => by
    have hJ := keep_force K hf (ht t (by simp))
    have hps := keyPlaces_sit hJ.inst_inv (fun _ _ _ _ => K.own _ _) hp
    have hrest := keep_keys K hr (fun t' h => ht t' (by simp [h]))
    have hok : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → HoldO C x :=
      fun n p x hp hx => keep_mayOut K (hk n p x hp hx) (hps p (List.mem_of_getElem? hp))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hJ
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨n, hn, hxn⟩ := List.getElem_of_mem hx
      have hn' : n < ps.length := by omega
      exact hok n _ x (List.getElem?_eq_getElem hn') (by rw [List.getElem?_eq_getElem hn, hxn])
    · exact hrest x hx
  | @KeysW.none _ t rest o rr os hf hn hr => fun ht => by
    have hrest := keep_keys K hr (fun t' h => ht t' (by simp [h]))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact HoldO.noValue hn
    · exact hrest x hx
termination_by structural h

theorem keep_force (K : Keeps w C) {t : Thunk} {o : Outcome} (h : ForceOut w t o) : HoldT C t → HoldO C o :=
  match h with
  | .ready => fun ht => by
    cases ht with
    | ready hv => exact hv
  | .pending hm => fun ht => keep_mayOut K hm (pending_frame ht)
termination_by structural h

/-- **The outcomes of a place in a frame that satisfies `C`** satisfy `C`. -/
theorem keep_mayOut (K : Keeps w C) {π : Place} {o : Outcome} (h : MayOut w π o) : HoldF C π.frame → HoldO C o :=
  match h with
  | .step hA hr => fun hF =>
    (keep_aStep K hA hF hr fun r h hFr o' hM => keep_mayOut K (hr r h o' hM) hFr).1
  | .free _ _ hv => fun _ => rigid_out hv
  | .split _ _ _ hv => fun _ => rigid_out hv
  | .opened _ _ _ _ hv => fun _ => rigid_out hv
  | .unknown _ hv => fun _ => rigid_out hv
  | .element hk ht ho => fun hF =>
    keep_force K ho (keep_elem K ht (pending_frame (bound_frame hF hk)))
  | .pick _ _ _ ht ho => fun hF => keep_force K ho (keep_elem K ht hF)
  | .pickFree _ _ _ hv => fun _ => rigid_out hv
  | .product _ _ ho => fun hF => keep_mayOut K ho (K.extend hF _ _)
  | .changing _ _ hv => fun _ => rigid_out hv
termination_by structural h

/-- **The elements of a place in a frame that satisfies `C`** satisfy `C`. -/
theorem keep_elem (K : Keeps w C) {π : Place} {t : Thunk} (h : ElemFrom w π t) : HoldF C π.frame → HoldT C t :=
  match h with
  | .list hm hv ht => fun hF => HoldV.asList_inv (keep_mayOut K hm hF) hv _ ht
  | .map _ _ => fun hF => HoldT.pending (K.extend hF _ _)
  | .pass hr hf ht => fun hF => keep_elem K ht (keep_read K hr hF hf)
  | .member hj _ _ _ ht => fun hF => keep_elem K ht (K.member (keep_mayOut K hj hF) _)
  | .picked _ _ _ hl ht => fun hF => keep_elem K ht (pending_frame (keep_elem K hl hF))
  | .head hl hv _ ht => fun hF =>
    keep_elem K ht (pending_frame (HoldV.asList_inv (keep_mayOut K hl hF) hv _ List.mem_cons_self))
  | .tail hl hv hlt _ ht => fun hF =>
    keep_elem K ht (pending_frame (HoldV.asList_inv (keep_mayOut K hl hF) hv _
      (List.mem_of_getLast? hlt)))
  | .found hl hv hk _ _ _ _ ht => fun hF =>
    keep_elem K ht (pending_frame (HoldV.asList_inv (keep_mayOut K hl hF) hv _
      (List.mem_of_getElem? hk)))
  | .fallback _ _ _ ht => fun hF => keep_elem K ht hF
termination_by structural h

/-- The places whose value a place in a frame that satisfies `C` passes on are in such frames. -/
theorem keep_read (K : Keeps w C) {π ρ : Place} (h : MayRead' w π ρ) : HoldF C π.frame → π.Flows ρ → HoldF C ρ.frame :=
  match h with
  | .step hA hr hρ => fun hF hf =>
    (keep_aStep K hA hF hr fun r h hFr o' hM => keep_mayOut K (hr r h o' hM) hFr).2 _ hρ hf
  | .listOf _ _ => fun hF _ => hF
  | .body _ _ _ => fun hF _ => K.extend hF _ _
  | .element hk ht => fun hF _ =>
    pending_frame (keep_elem K ht (pending_frame (bound_frame hF hk)))
  | .pick _ _ _ ht => fun hF _ => pending_frame (keep_elem K ht hF)
  | .keyElem _ _ _ ht => fun hF _ => pending_frame (keep_elem K ht hF)
  | .keyPlace hx _ _ _ _ _ _ => fun hF hf => by
    rcases hx with rfl | rfl
    · simp [Place.Flows] at hf
    · simp only [Place.Flows] at hf
      subst hf
      exact hF
  | .supplied hb _ _ _ _ _ _ _ => fun _ hf => by simp [Place.Flows, hb] at hf
termination_by structural h

end

/-! ## Places below a row that a request may yet give -/

/-- The path starts at the row that stands for the rows that a request may yet give. -/
def Starts (p : Key) : Prop := ∃ rest, p = Segment.position 0 :: rest

/-- Every instance is at or below that row. -/
def below : Check where
  inst i := Starts i.path
  bind _ _ _ _ := True
  own _ _ := True

/-- A frame below a row that a request may yet give. -/
abbrev Below (Φ : Frame) : Prop := HoldF below Φ

theorem Below.path {Φ : Frame} (h : Below Φ) : Starts Φ.instance.path := by
  have := h.instance'
  generalize Φ.instance = i at this
  cases this with
  | mk h _ => exact h

theorem keeps_below (w : World) : Keeps w below where
  app {Φ} f n args hF := by
    obtain ⟨rest, hp⟩ := Below.path hF
    refine ⟨rest ++ [.application n] ++ Φ.positions.map Segment.position, ?_⟩
    show _ ++ _ ++ _ = _
    rw [hp]; rfl
  row dd l j hF := by
    obtain ⟨rest, hp⟩ := Below.path hF
    refine ⟨rest ++ [.label l, .position j], ?_⟩
    show _ ++ _ = _
    rw [hp]; rfl
  sup _ := ⟨[], rfl⟩
  list _ _ _ _ := trivial
  pend _ := trivial
  own _ _ := trivial

/-- What is in the frame of an instance that starts at that row is below it. -/
def sorted : Check where
  inst i := Starts i.path → ∀ a ∈ i.arguments, HoldT below a.2
  bind Φ _ t _ := Starts Φ.instance.path → HoldT below t
  own _ _ := True

/-- A frame in which every frame whose path starts at the row that stands for the rows that a request
may yet give is below that row. -/
abbrev Sorted (Φ : Frame) : Prop := HoldF sorted Φ

/-- A sorted frame whose path starts at that row is below it. -/
theorem Sorted.below {Φ : Frame} (h : Sorted Φ) (hp : Starts Φ.instance.path) : Below Φ := by
  refine HoldF.of_parts trivial ?_ ?_ fun _ _ _ => trivial
  · have := h.instance'
    generalize Φ.instance = i at this hp
    cases this with
    | mk h _ => exact HoldI.mk hp (h hp)
  · intro b hb
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
    refine h.binds k b hk ?_
    simpa [outside, Frame.instance] using hp

theorem keeps_sorted (w : World) : Keeps w sorted where
  app {Φ} f n args hF := by
    rintro ⟨rest, hp⟩ a ha
    have hs : Starts Φ.instance.path := by
      have hp : Φ.instance.path ++ [.application n] ++ _ = _ := hp
      cases h : Φ.instance.path with
      | nil => rw [h] at hp; simp at hp
      | cons s q => rw [h] at hp; simp at hp; exact ⟨q, by rw [hp.1]⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact HoldT.pending (Sorted.below hF hs)
  row {Φ} dd l j hF := by
    rintro ⟨rest, hp⟩ a ha
    have hs : Starts Φ.instance.path := by
      change Φ.instance.path ++ [.label l, .position j] = _ at hp
      cases h : Φ.instance.path with
      | nil => rw [h] at hp; simp at hp
      | cons s q => rw [h] at hp; simp at hp; exact ⟨q, by rw [hp.1]⟩
    obtain ⟨_, y, _, _, _, eq⟩ := RecursiveRows.captured_origin (P := w.ctx.prog)
      (i := Φ.instance) (l := l) ha
    rw [eq]
    exact HoldT.pending ((Sorted.below hF hs).instance'.frame trivial)
  sup _ := fun _ a ha => by simp [Instance.arguments] at ha
  list hF hm hv ht := fun hp =>
    HoldV.asList_inv (keep_mayOut (keeps_below w) hm (Sorted.below hF hp)) hv _ ht
  pend hF := fun hp => HoldT.pending (Sorted.below hF hp)
  own _ _ := trivial

end Possible

end Lemma.Ir
