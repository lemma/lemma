module

public import Proofs.QueryOutcomeChainHold
public import Proofs.QueryDemandCanon
public import Proofs.QueryRenameWorld
public import Proofs.QueryRenameGood

/-! **The canon risk of `ReachedHold`**: the swap of a root for its
representative keeps `provCheck` (`canon_prov`).

A renaming keeps a `FrameHold` check when it keeps `C.inst` and `C.bind` on what holds only keys of
its region (`hold_rF`, as `Demand.hold_rF` for the checks of `Ren`; the frame outside a binder is
renamed with the frame, `rF_outside`). `provCheck` asks of a binder at a position other than `0` that
its list place is good and has it as an element: the swap of a root keeps both, `GoodP` by
`Ren.goodP_iff` and `ElemFrom` by `Ren.elemFrom_ren`, at the rows and the laws of the class
(`OneClass`, `Env.wlaws`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FrameHold

open Ren

variable {C C' : Check} {K : Key → Prop} {fk : Key → Key}

/-- The frame outside a binder, renamed, is the frame outside the binder of the renamed frame. -/
theorem rF_outside (i : Instance) (bs : List ((Thunk × Nat) × Expr)) (o : Option Nat) (k : Nat) :
    rF fk (outside i bs o k) =
      outside (rI fk i) (bs.map fun b => ((rT fk b.1.1, b.1.2), b.2)) o k := by
  simp [outside, rF, rBs_eq, List.map_drop]

mutual

/-- A value that satisfies `C` and holds only keys of `K`, renamed, satisfies `C'`, when the
renaming takes `C` to `C'` on the instances and the binders that hold only keys of `K`. -/
theorem hold_rV (hi : ∀ i, C.inst i → oI K i → C'.inst (rI fk i))
    (hb : ∀ Φ op t j, C.bind Φ op t j → oF K Φ → oT K t → C'.bind (rF fk Φ) op (rT fk t) j)
    {v : Value} (h : HoldV C v) (ho : oV K v) : HoldV C' (rV fk v) :=
  match h with
  | .bool b => HoldV.bool b
  | .num q => HoldV.num q
  | .amt q m => HoldV.amt q m
  | .radical x d => HoldV.radical x d
  | .text s => HoldV.text s
  | .range ha hb' => by
    rw [oV_range] at ho
    rw [rV_range]
    exact HoldV.range (hold_rV hi hb ha ho.1) (hold_rV hi hb hb' ho.2)
  | .list ht => by
    rw [oV_list] at ho
    rw [rV_list]
    refine HoldV.list fun t htm => ?_
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp htm
    exact hold_rT hi hb (ht t0 ht0) (ho t0 ht0)
  | .inst hI => by
    rw [oV_inst] at ho
    rw [rV_inst]
    exact HoldV.inst (hold_rI hi hb hI ho)
  | .keyed hr hv => by
    rw [oV_keyed] at ho
    rw [rV_keyed]
    refine HoldV.keyed (fun r hrm => ?_) (fun r hrm p hp => ?_)
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hrm
      exact hold_rI hi hb (hr r0 hr0) (ho.1 r0 hr0).1
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hrm
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      exact hold_rV hi hb (hv r0 hr0 p0 hp0) ((ho.1 r0 hr0).2 p0 hp0)
termination_by structural h

theorem hold_rT (hi : ∀ i, C.inst i → oI K i → C'.inst (rI fk i))
    (hb : ∀ Φ op t j, C.bind Φ op t j → oF K Φ → oT K t → C'.bind (rF fk Φ) op (rT fk t) j)
    {t : Thunk} (h : HoldT C t) (ho : oT K t) : HoldT C' (rT fk t) :=
  match h with
  | .ready hv => by
    rw [oT_ready] at ho
    rw [rT_ready]
    exact HoldT.ready (hold_rV hi hb hv ho)
  | .pending hF => by
    rw [oT_pending] at ho
    rw [rT_pending]
    exact HoldT.pending (hold_rF hi hb hF ho)
termination_by structural h

theorem hold_rI (hi : ∀ i, C.inst i → oI K i → C'.inst (rI fk i))
    (hb : ∀ Φ op t j, C.bind Φ op t j → oF K Φ → oT K t → C'.bind (rF fk Φ) op (rT fk t) j)
    {i : Instance} (h : HoldI C i) (ho : oI K i) : HoldI C' (rI fk i) :=
  match h with
  | @HoldI.mk _ d p args hc ha => by
    have ho' := (oI_mk K d p args).1 ho
    have e : rI fk (.mk d p args) = .mk d (fk p) (args.map fun a => (a.1, rT fk a.2)) := by
      simp [rI, rArgs_eq]
    have hc' := hi _ hc ho
    rw [e] at hc' ⊢
    refine HoldI.mk hc' fun a ham => ?_
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ham
    exact hold_rT hi hb (ha a0 ha0) (ho'.2 a0 ha0)
termination_by structural h

theorem hold_rF (hi : ∀ i, C.inst i → oI K i → C'.inst (rI fk i))
    (hb : ∀ Φ op t j, C.bind Φ op t j → oF K Φ → oT K t → C'.bind (rF fk Φ) op (rT fk t) j)
    {Φ : Frame} (h : HoldF C Φ) (ho : oF K Φ) : HoldF C' (rF fk Φ) :=
  match h with
  | @HoldF.mk _ i bs o hI hbs hcs => by
    have ho' := (oF_iff K (.mk i bs o)).1 ho
    have e : rF fk (.mk i bs o) =
        .mk (rI fk i) (bs.map fun b => ((rT fk b.1.1, b.1.2), b.2)) o := by
      simp [rF, rBs_eq]
    rw [e]
    refine HoldF.mk (hold_rI hi hb hI ho'.1) (fun b hbm => ?_) (fun k b hk => ?_)
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hbm
      exact hold_rT hi hb (hbs b0 hb0) (ho'.2 b0 hb0)
    · rw [List.getElem?_map] at hk
      obtain ⟨b0, hk0, rfl⟩ := Option.map_eq_some_iff.mp hk
      have hout : oF K (outside i bs o k) := by
        rw [oF_iff]
        refine ⟨ho'.1, fun b hb' => ho'.2 b ?_⟩
        exact List.mem_of_mem_drop hb'
      have := hb _ _ _ _ (hcs k b0 hk0) hout (ho'.2 b0 (List.mem_of_getElem? hk0))
      rw [rF_outside] at this
      exact this
termination_by structural h

end

end FrameHold

namespace OutcomeChain

open Ren Demand FrameHold QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-- **The swap of a root for a root of its class keeps `provCheck`** at a frame that holds only keys
below the root. -/
theorem prov_swap (E : Env w A L) {R R' : Key} {dd : Nat} (hO : OneClass w R R' dd) {Φ : Frame}
    (hF : HoldF (provCheck w A) Φ) (ho : oF (Below R R) Φ) :
    HoldF (provCheck w A) (rF (swapK R R') Φ) := by
  have hW := E.wlaws hO
  have hrw : ∀ k, Below R R' k → Key.rows (swapK R R' k) = Key.rows k := fun k hk => rows_swap hO hk
  have ho' : oF (Below R R') Φ := oF_mono (fun k hk => hk.elim Or.inl Or.inl) ho
  refine hold_rF (K := Below R R') (fun _ _ _ => trivial) (fun Ψ op t j hc hΨ ht hj => ?_) hF ho'
  obtain ⟨l, b, hb, hg, he⟩ := hc hj
  have hp : oP (Below R R') (⟨Ψ, l⟩ : Place) := hΨ
  refine ⟨l, b, hb, (goodP_iff hW.laws hrw hp).mpr hg, ?_⟩
  exact (elemFrom_ren hW he hp).2

/-- Meeting a root keeps `provCheck`. -/
theorem next_prov (E : Env w A L) (hch : ClassChoice w ch) {R : Key} {π : Place}
    (hr : ch R ≠ R → ∃ dd, IsRoot w R dd) (hb : ch R ≠ R → oP (Below R R) π)
    (hF : HoldF (provCheck w A) π.frame) : HoldF (provCheck w A) (next ch R π).frame := by
  by_cases he : ch R = R
  · rw [next_self he]
    exact hF
  · rw [next_swap he]
    obtain ⟨dd, hR⟩ := hr he
    exact prov_swap E (hch.rep R dd hR) hF (hb he)

/-- **Canonicalizing keeps `provCheck`** (the canon risk of `ReachedHold`, settled). -/
theorem canon_prov (E : Env w A L) (hch : ClassChoice w ch) {s : Nat} {π π' : Place}
    (h : Canon w ch s π π') (hF : HoldF (provCheck w A) π.frame) :
    HoldF (provCheck w A) π'.frame := by
  induction h with
  | stop => exact hF
  | swap _ _ hr hb _ ih => exact ih (next_prov E hch hr hb hF)

end OutcomeChain

end Lemma.Ir
