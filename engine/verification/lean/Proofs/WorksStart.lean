module

public import Specification.Link.Works
public import Proofs.QueryCleanEntry
public import Proofs.QueryOutcomeFrameHold
public import Proofs.RecursiveRowAdmission

/-! **What is in the frames of an answer** (`answer_hold`): the instances and the binders in the frame of
the place of an entry are those that the rules make: the root, the rows of the request, what an entry
applies, and the elements of the list of an entry. So every frame in it is clean (`entries_hold`), and all that is in a
frame that satisfies a check does (`HoldB.within`), and only that (`hold_start`). -/

@[expose] public section

open Classical

namespace Lemma.Ir.Works

open QueryDepthW QueryDepthW.Rank FrameHold

variable {c : Ctx} {A : Annotations} {es : List Entry} {C : Check}

/-- What the rules make of an answer satisfies the check `C`. -/
structure Makes (c : Ctx) (es : List Entry) (C : Check) : Prop where
  root : C.inst (.mk c.prog.root [] [])
  app : ∀ {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}, HasEntry es ⟨Φ, .apply f n args⟩ →
    HoldF C Φ → C.inst (.mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
      (args.map fun a => (a.1, .pending a.2 Φ)))
  row : ∀ i l d j, C.inst i → C.inst (c.prog.rowInstance i l d j)
  bind : ∀ {Φ : Frame} {e l b : Expr} {v : Value} {ts : List Thunk} {t : Thunk} {j : Nat},
    HasEntry es ⟨Φ, e⟩ → HoldF C Φ → e.bodyOp? = some (l, b) →
    Memo.ofEntries es ⟨Φ, l⟩ = some (.val v) → v.asList? = some ts → ts[j]? = some t →
    C.bind Φ e t (j + 1)

theorem entry_hold (hA : IsAnswer c es) (H : Makes c es C) : ∀ (i : Nat) (e : Entry), es[i]? = some e →
    HoldF C e.place.frame → HoldO C e.outcome ∧ ∀ r ∈ e.reads, HoldF C r.frame := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he hF
    have hm : HasEntry es e.place := ⟨e, List.mem_of_getElem? he, rfl⟩
    refine step_hold H.root (fun f n args hx => ?_) (fun l fb D m dd n _ _ _ _ _ _ j _ =>
      H.row _ l dd (j+1) hF.instance'.holds)
      (fun l b v ts hb hl hv j t ht => ?_) (fun r o hm hFr => ?_) hF (hA.2 i e he)
    · exact H.app (by rw [← hx]; exact hm) hF
    · exact H.bind hm hF hb (ofEntries_take_some hl) hv ht
    · obtain ⟨k, a, hk, hka, rfl, rfl⟩ := Memo.ofEntries_take hm
      exact (ih k hk a hka hFr).1

/-- **The frame of the place of every entry of an answer satisfies a check** that what the rules make
does. -/
theorem answer_hold (hT : TotalLaw c es) (H : Makes c es C) : ∀ e ∈ es, HoldF C e.place.frame := by
  have hA := hT.1
  have memo : ∀ {π : Place} {v : Value}, HoldF C π.frame →
      Memo.ofEntries es π = some (.val v) → HoldV C v := fun hF hm => by
    obtain ⟨k, a, hka, rfl, hao⟩ := RKA.entry_of_memo hm
    have := (entry_hold hA H k a hka hF).1
    rwa [hao] at this
  have I : PlacedInd c es (fun π => HoldF C π.frame) (HoldV C) := by
    refine
      { root := ?_
        part := fun _ _ _ _ h _ => h
        element := ?_
        read := fun i e hi hP r hr => (entry_hold hA H i e hi hP).2 r hr
        list := ?_
        value := fun _ _ h hm => memo h hm
        ready := ?_
        row := ?_
        inst := fun _ _ _ h _ _ => h.inst_inv.frame _
        size := fun _ _ _ _ h _ _ _ => h.inst_inv.sizeFrame }
    · rintro π ⟨D, m, -, -, rfl⟩
      exact (HoldI.mk (C := C) H.root (by simp)).frame _
    · intro Φ e l b v ts t j he hP hb hl hv ht
      exact hP.extend ((memo (π := ⟨Φ, l⟩) hP hl).asList_inv hv t (List.mem_of_getElem? ht))
        (H.bind he hP hb hl hv ht)
    · rintro π ts t e Φ hP hv ht rfl
      exact pending_frame ((memo hP hv).list_inv _ ht)
    · rintro ts t v hQ ht rfl
      cases hQ.list_inv _ ht with
      | ready h => exact h
    · intro rows j ks hQ hr
      cases hQ with
      | keyed hi _ => exact .inst (hi _ hr)
  exact fun e he => I.all hA hT.placedIn e he

/-! ## Clean frames -/

open Late (CleanF CleanI CleanT CleanV)

/-- The check that the instances and the frames are clean. -/
def cleanCheck (P : Program) (A : Annotations) : Check where
  inst := CleanI P A
  bind Φ op t j := CleanF P A (Φ.extend op t j)

theorem clean_of_hold {P : Program} : ∀ {Φ : Frame}, HoldF (cleanCheck P A) Φ → CleanF P A Φ
  | .mk _ [] ow, h => (show CleanI P A _ from h.instance'.holds).frameOf ow
  | .mk _ (b :: _) _, h => h.binds 0 b rfl

theorem clean_row {P : Program} {A : Annotations} {i : Instance} (hi : CleanI P A i)
    (l d j : Nat) : CleanI P A (P.rowInstance i l d j) := by
  refine .mk ?_
  intro a ha
  obtain ⟨_,y,_,_,_,eq⟩ := RecursiveRows.captured_origin (P := P) (i := i) (l := l) ha
  rw [eq]
  exact .pending (hi.frameOf (some y))

theorem makes_clean (hS : Setup c A) (hT : TotalLaw c es) : Makes c es (cleanCheck c.prog A) where
  root := .mk (by simp)
  app h hF := .mk fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact .pending (clean_of_hold hF)
  row i l d j hi := clean_row hi l d j
  bind {Φ e l b v ts t j} he hF hb hl hv ht := by
    have good := RKA.answer_good_w0 hS hT (stepHyp hS)
    obtain ⟨k, a, hka, hap, hao⟩ := RKA.entry_of_memo hl
    have hg : Late.GoodP (CleanEntry.seen c) A a.place :=
      ⟨good a (List.mem_of_getElem? hka), fun _ => by rw [hap]; exact clean_of_hold hF⟩
    have F := (CleanEntry.entry_facts hS hT k a hka).1
    have h1 := F.row trivial hg (fun _ h => h) _ hao
    have h2 := F.clean trivial hg _ hao
    rw [hap] at h1
    have hm := List.mem_of_getElem? ht
    refine (clean_of_hold hF).extend (h2.elem hv hm) fun _ l' b' hb' dd hT => ?_
    rw [hb] at hb'
    cases hb'
    exact h1.2 dd hT ts hv t hm

/-- **The instances and the frames in the frame of the place of every entry of an answer are clean.** -/
theorem entries_hold (hS : Setup c A) (hT : TotalLaw c es) :
    ∀ e ∈ es, HoldF (cleanCheck c.prog A) e.place.frame := answer_hold hT (makes_clean hS hT)

/-! ## What is in a frame -/

theorem parts_lt {x y : Bit} (h : x ∈ y.parts) : sizeOf x < sizeOf y := by
  rcases y with ⟨i, bs, ow⟩ | ⟨d, p, args⟩ | ⟨v | ⟨e, Φ⟩⟩ | v
  · simp only [Bit.parts, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      Option.mem_toList] at h
    rcases h with rfl | ⟨b, hb, rfl⟩ | ⟨Ψ, hΨ, rfl⟩
    · simp +arith
    · have := List.sizeOf_lt_of_mem hb
      rcases b with ⟨⟨t, j⟩, op⟩
      simp only [Bit.thunk.sizeOf_spec, Bit.frame.sizeOf_spec, Frame.mk.sizeOf_spec, Prod.mk.sizeOf_spec]
        at this ⊢
      omega
    · cases bs with
      | nil => simp [Frame.outer?] at hΨ
      | cons b bs =>
        simp only [Frame.outer?, Option.some.injEq] at hΨ
        subst hΨ
        simp only [Bit.frame.sizeOf_spec, Frame.mk.sizeOf_spec, List.cons.sizeOf_spec]
        omega
  · simp only [Bit.parts, List.mem_map] at h
    obtain ⟨a, ha, rfl⟩ := h
    have := List.sizeOf_lt_of_mem ha
    rcases a with ⟨l, t⟩
    simp only [Bit.thunk.sizeOf_spec, Bit.inst.sizeOf_spec, Instance.mk.sizeOf_spec,
      Prod.mk.sizeOf_spec] at this ⊢
    omega
  · simp only [Bit.parts, List.mem_singleton] at h
    subst h
    simp +arith
  · simp only [Bit.parts, List.mem_singleton] at h
    subst h
    simp +arith
  · cases v with
    | range lo hi =>
      simp only [Bit.parts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp +arith
    | list ts =>
      simp only [Bit.parts, List.mem_map] at h
      obtain ⟨t, ht, rfl⟩ := h
      have := List.sizeOf_lt_of_mem ht
      simp only [Bit.thunk.sizeOf_spec, Bit.value.sizeOf_spec, Value.list.sizeOf_spec]
      omega
    | inst i =>
      simp only [Bit.parts, List.mem_singleton] at h
      subst h
      simp +arith
    | keyed rows =>
      simp only [Bit.parts, List.mem_flatMap, List.mem_cons, List.mem_map] at h
      obtain ⟨⟨i, ks⟩, hr, rfl | ⟨v, hv, rfl⟩⟩ := h
      · have := List.sizeOf_lt_of_mem hr
        simp only [Bit.inst.sizeOf_spec, Bit.value.sizeOf_spec, Value.keyed.sizeOf_spec,
          Prod.mk.sizeOf_spec] at this ⊢
        omega
      · have := List.sizeOf_lt_of_mem hr
        have := List.sizeOf_lt_of_mem hv
        simp only [Bit.value.sizeOf_spec, Value.keyed.sizeOf_spec, Prod.mk.sizeOf_spec] at *
        omega
    | _ => simp [Bit.parts] at h

/-- A part of a frame satisfies a check. -/
def HoldB (C : Check) : Bit → Prop
  | .frame Φ => HoldF C Φ
  | .inst i => HoldI C i
  | .thunk t => HoldT C t
  | .value v => HoldV C v

theorem HoldB.part {x y : Bit} (h : x ∈ y.parts) (hy : HoldB C y) : HoldB C x := by
  rcases y with Φ | i | ⟨v | ⟨e, Φ⟩⟩ | v
  · obtain ⟨i, bs, ow⟩ := Φ
    cases hy with
    | mk hi hb hr =>
      simp only [Bit.parts, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        Option.mem_toList] at h
      rcases h with rfl | ⟨b, hm, rfl⟩ | ⟨Ψ, hΨ, rfl⟩
      · exact hi
      · exact hb b hm
      · cases bs with
        | nil => simp [Frame.outer?] at hΨ
        | cons b bs =>
          simp only [Frame.outer?, Option.some.injEq] at hΨ
          subst hΨ
          exact HoldF.mk hi (fun b' hm => hb b' (List.mem_cons_of_mem _ hm))
            fun k b' hk => hr (k + 1) b' hk
  · cases hy with
    | mk _ ha =>
      simp only [Bit.parts, List.mem_map] at h
      obtain ⟨a, hm, rfl⟩ := h
      exact ha a hm
  · simp only [Bit.parts, List.mem_singleton] at h
    subst h
    cases hy with | ready h => exact h
  · simp only [Bit.parts, List.mem_singleton] at h
    subst h
    cases hy with | pending h => exact h
  · cases v with
    | range lo hi =>
      have := HoldV.range_inv hy
      simp only [Bit.parts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact this.1
      · exact this.2
    | list ts =>
      simp only [Bit.parts, List.mem_map] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact HoldV.list_inv hy t ht
    | inst i =>
      simp only [Bit.parts, List.mem_singleton] at h
      subst h
      exact HoldV.inst_inv hy
    | keyed rows =>
      simp only [Bit.parts, List.mem_flatMap, List.mem_cons, List.mem_map] at h
      cases hy with
      | keyed hi hk =>
        obtain ⟨r, hr, rfl | ⟨v, hv, rfl⟩⟩ := h
        · exact hi r hr
        · exact hk r hr v hv
    | _ => simp [Bit.parts] at h

theorem HoldB.within {x y : Bit} (h : x.Within y) (hy : HoldB C y) : HoldB C x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hy
  | head h _ ih => exact HoldB.part h ih

theorem Within.part {x y z : Bit} (h : x ∈ y.parts) (hy : y.Within z) : x.Within z :=
  Relation.ReflTransGen.head h hy

/-- A part of a frame satisfies a check when the instances and the frames in it do. -/
theorem HoldB.of_parts {y₀ : Bit} (hi : ∀ i, Bit.Within (.inst i) y₀ → C.inst i)
    (hb : ∀ Φ op t j, Bit.Within (.frame (Φ.extend op t j)) y₀ → C.bind Φ op t j) :
    ∀ (n : Nat) (y : Bit), sizeOf y ≤ n → y.Within y₀ → HoldB C y
  | 0, y, h, _ => by
    exfalso
    cases y <;> simp at h
  | n + 1, y, h, hy => by
    have ih : ∀ x ∈ y.parts, HoldB C x := fun x hx =>
      HoldB.of_parts hi hb n x (by have := parts_lt hx; omega) (Within.part hx hy)
    rcases y with Φ | i | ⟨v | ⟨e, Φ⟩⟩ | v
    · obtain ⟨i, bs, ow⟩ := Φ
      cases bs with
      | nil => exact HoldF.mk (ih (.inst i) (by simp [Bit.parts])) (by simp) (by simp)
      | cons b bs =>
        have h1 : HoldF C (.mk i bs ow) := ih (.frame (.mk i bs ow)) (by simp [Bit.parts, Frame.outer?])
        have h2 : HoldT C b.1.1 := ih (.thunk b.1.1) (by simp [Bit.parts])
        exact h1.extend h2 (hb (.mk i bs ow) b.2 b.1.1 b.1.2 hy)
    · obtain ⟨d, p, args⟩ := i
      exact HoldI.mk (hi _ hy) fun a ha => ih (.thunk a.2) (List.mem_map_of_mem ha)
    · exact .ready (ih (.value v) (by simp [Bit.parts]))
    · exact .pending (ih (.frame Φ) (by simp [Bit.parts]))
    · cases v with
      | range lo hi => exact .range (ih (.value lo) (by simp [Bit.parts])) (ih (.value hi) (by simp [Bit.parts]))
      | list ts => exact .list fun t ht => ih (.thunk t) (List.mem_map_of_mem ht)
      | inst i => exact .inst (ih (.inst i) (by simp [Bit.parts]))
      | keyed rows =>
        refine .keyed (fun r hr => ih (.inst r.1) ?_) fun r hr v hv => ih (.value v) ?_
        · exact List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_self⟩
        · exact List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_of_mem _ (List.mem_map_of_mem hv)⟩
      | bool => exact .bool _
      | num => exact .num _
      | amt => exact .amt _ _
      | text => exact .text _

/-- **A frame satisfies a check when the instances and the frames in it do.** -/
theorem hold_start {Φ₀ : Frame} (hi : ∀ i, Φ₀.start.inst i → C.inst i)
    (hb : ∀ Φ op t j, Φ₀.start.frame (Φ.extend op t j) → C.bind Φ op t j) : HoldF C Φ₀ :=
  HoldB.of_parts (y₀ := .frame Φ₀) hi hb _ (.frame Φ₀) le_rfl Relation.ReflTransGen.refl

end Lemma.Ir.Works
