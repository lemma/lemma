module
public import Proofs.QueryDemandRegion
public import Proofs.QueryRenameOpen

/-! The check of the regions under the swap of a root for its representative: a frame
that satisfies `Region` and holds only keys below a root `R` satisfies it after `R` is swapped for a
root `R'` of its class whose own roots are roots (`region_swap`). Its sites are those of the same
parts below `R'` (`ms_shift`), a root below `R` is a root below `R'` (`isRoot_shift`), and a key
below a root below `R` is below the same root below `R'`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren FramesSitedProof QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Renaming a check -/

section Rename

variable {C C' : Check} {K : Key → Prop} {fk : Key → Key}

mutual

/-- A value that satisfies `C` and holds only keys of `K`, renamed, satisfies `C'`, when the
renaming takes `C` to `C'` on the instances and the binders that hold only keys of `K`. -/
theorem hold_rV (hi : ∀ i, C.inst i → oI K i → C'.inst (rI fk i))
    (hb : ∀ i t, C.bind i t → oI K i → oT K t → C'.bind (rI fk i) (rT fk t)) {v : Value}
    (h : HoldV C v) (ho : oV K v) : HoldV C' (rV fk v) :=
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
    (hb : ∀ i t, C.bind i t → oI K i → oT K t → C'.bind (rI fk i) (rT fk t)) {t : Thunk}
    (h : HoldT C t) (ho : oT K t) : HoldT C' (rT fk t) :=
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
    (hb : ∀ i t, C.bind i t → oI K i → oT K t → C'.bind (rI fk i) (rT fk t)) {i : Instance}
    (h : HoldI C i) (ho : oI K i) : HoldI C' (rI fk i) :=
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
    (hb : ∀ i t, C.bind i t → oI K i → oT K t → C'.bind (rI fk i) (rT fk t)) {Φ : Frame}
    (h : HoldF C Φ) (ho : oF K Φ) : HoldF C' (rF fk Φ) :=
  match h with
  | @HoldF.mk _ i bs o hI hbs hcs => by
    have ho' := (oF_iff K (.mk i bs o)).1 ho
    have e : rF fk (.mk i bs o) = .mk (rI fk i) (bs.map fun b => ((rT fk b.1.1, b.1.2), b.2)) o := by
      simp [rF, rBs_eq]
    rw [e]
    refine HoldF.mk (hold_rI hi hb hI ho'.1) (fun b hbm => ?_) (fun b hbm => ?_)
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hbm
      exact hold_rT hi hb (hbs b0 hb0) (ho'.2 b0 hb0)
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hbm
      exact hb _ _ (hcs b0 hb0) ho'.1 (ho'.2 b0 hb0)
termination_by structural h

end

end Rename

/-! ## Sites and roots below two roots of one class -/

theorem ms_shift (E : Env w A L) {Ra Rb : Key} {dd d : Nat} (ha : IsRoot w Ra dd)
    (hb : IsRoot w Rb dd) {x : Key} (h : MS w.ctx.evidence d (Ra ++ x)) :
    MS w.ctx.evidence d (Rb ++ x) := by
  intro p' hp d' hs
  obtain ⟨k', hk', hsk⟩ := key_shift hb ha E.openKey hp
  exact h k' hk' d' (by simpa using hsk [] d' (by simpa using hs))

theorem unsettled_congr {Φ Ψ : Frame} {l : Nat} {T : Ty} (hk : Φ.keyOf l = Ψ.keyOf l)
    (hd : Φ.instance.definition = Ψ.instance.definition) :
    w.Unsettled Φ l T ↔ w.Unsettled Ψ l T := by
  unfold World.Unsettled World.Supplies
  rw [hk, hd]

/-- **A root below one root of a class is, with the same part below, a root below the other.** -/
theorem isRoot_shift (E : Env w A L) {R R' : Key} {dd : Nat} (hc : OneClass w R R' dd) {y : Key}
    {d : Nat} (h : IsRoot w (R ++ y) d) : IsRoot w (R' ++ y) d := by
  by_cases hy : y = []
  · subst hy
    rw [List.append_nil] at h ⊢
    rw [isRoot_unique E h hc.root1]
    exact hc.root2
  obtain ⟨Φ0, l, D, m, hk, hms, hD, hm, hT, hs⟩ := h
  have hk' : R ++ y = Φ0.instance.path ++ [.label l, .position 0] := by
    rw [hk]; simp [Frame.keyOf]
  have hlen := congrArg List.length hk'
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hRle : R.length ≤ Φ0.instance.path.length := by
    by_contra hlt
    have hy1 : y.length = 1 := by
      have : 0 < y.length := List.length_pos_iff.mpr hy
      omega
    have e1 : R = Φ0.instance.path ++ [.label l] := by
      have := congrArg (List.take R.length) hk'
      rw [List.take_left] at this
      rw [this, List.take_append, List.take_of_length_le (by omega)]
      have e2 : R.length - Φ0.instance.path.length = 1 := by omega
      rw [e2]
      rfl
    have := hc.root1.last
    rw [e1] at this
    simp at this
  have hpre : R <+: Φ0.instance.path :=
    List.prefix_of_prefix_length_le ⟨y, rfl⟩ (by rw [hk']; exact List.prefix_append _ _) hRle
  obtain ⟨x0, hx0⟩ := hpre
  have hy' : y = x0 ++ [.label l, .position 0] := by
    rw [← hx0, List.append_assoc] at hk'
    exact List.append_cancel_left hk'
  subst hy'
  let Φm : Frame := .mk (.mk Φ0.instance.definition (R ++ x0) []) [] none
  have hΦm : oF (Below R R') Φm := by
    rw [oF_iff]
    refine ⟨(oI_mk _ _ _ _).2 ⟨Or.inl (List.prefix_append _ _), by simp⟩, fun b hb => ?_⟩
    simp [Φm, Frame.bound] at hb
  have hsm : w.Unsettled Φm l m.ty :=
    (unsettled_congr (Φ := Φ0) (Ψ := Φm)
      (by show Φ0.instance.path ++ [Segment.label l] = (R ++ x0) ++ [Segment.label l]; rw [hx0])
      rfl).mp hs
  have hsr := unsettled_ren (E.wlaws hc) hΦm hsm
  have hrF : rF (swapK R R') Φm = .mk (.mk Φ0.instance.definition (R' ++ x0) []) [] none := by
    simp [Φm, rF, rI, rArgs, rBs, swap_below]
  rw [hrF] at hsr
  refine ⟨.mk (.mk Φ0.instance.definition (R' ++ x0) []) [] none, l, D, m, ?_, ?_, hD, hm, hT, hsr⟩
  · show R' ++ (x0 ++ [.label l, .position 0]) = ((R' ++ x0) ++ [.label l]) ++ [.position 0]
    simp
  · exact ms_shift E hc.root1 hc.root2 (by rw [hx0]; exact hms)

/-- A root after a root `R'` that ends the key in a position `0` is, with the same part after it,
a root after `R`. -/
theorem rootAt_shift {R R' x : Key} (hR' : R'.getLast? = some (.position 0)) {n : Nat}
    (hn : R'.length < n) (h : RootAt (R' ++ x) n) :
    R'.length + 2 ≤ n ∧ RootAt (R ++ x) (n - R'.length + R.length) := by
  obtain ⟨h2, l, hl, hp⟩ := h
  have hge : R'.length + 2 ≤ n := by
    by_contra hlt
    have e : n - 2 = R'.length - 1 := by omega
    rw [e, List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?, hR'] at hl
    cases hl
  refine ⟨hge, by omega, l, ?_, ?_⟩
  · rw [getElem?_after (by omega)] at hl ⊢
    rw [show n - R'.length + R.length - 2 - R.length = n - 2 - R'.length by omega]
    exact hl
  · rw [getElem?_after (by omega)] at hp ⊢
    rw [show n - R'.length + R.length - 1 - R.length = n - 1 - R'.length by omega]
    exact hp

theorem take_after {R x : Key} {n : Nat} (hn : R.length ≤ n) :
    (R ++ x).take n = R ++ x.take (n - R.length) := by
  rw [List.take_append, List.take_of_length_le hn]

/-! ## The swap keeps the check -/

section Swap

variable {R R' : Key} {dd : Nat}

theorem below_swap {z : Key} {k : Key} (hk : Below (R ++ z) (R ++ z) k) :
    Below (R' ++ z) (R' ++ z) (swapK R R' k) := by
  have hk' : R ++ z <+: k := hk.elim id id
  obtain ⟨u, rfl⟩ := hk'
  rw [List.append_assoc, swap_below, ← List.append_assoc]
  exact Or.inl (List.prefix_append _ _)

theorem below_swap_pre {T : Key} (hT : T <+: R') {k : Key} (hk : Below R R k) :
    Below T T (swapK R R' k) := by
  have hk' : R <+: k := hk.elim id id
  rw [swap_one hk']
  exact Or.inl (hT.trans (List.prefix_append _ _))

/-- The roots of a key below `R` after the swap, each with the root before the swap that it comes
from, or a root of `R'`. -/
theorem root_cases (hc : OneClass w R R' dd) {x : Key} {n : Nat} (hn : RootAt (R' ++ x) n) :
    (n ≤ R'.length ∧ RootAt R' n ∧ (R' ++ x).take n = R'.take n) ∨
      (∃ m, RootAt (R ++ x) m ∧ R.length ≤ m ∧ (R' ++ x).take n = R' ++ x.take (m - R.length) ∧
        (R ++ x).take m = R ++ x.take (m - R.length)) := by
  by_cases hle : n ≤ R'.length
  · exact Or.inl ⟨hle, (rootAt_append hle).mp hn, List.take_append_of_le_length hle⟩
  · obtain ⟨hge, hm⟩ := rootAt_shift (R := R) hc.root2.last (by omega) hn
    refine Or.inr ⟨_, hm, by omega, ?_, take_after (by omega)⟩
    rw [take_after (by omega)]
    congr 2
    omega

theorem inst_swap (E : Env w A L) (hc : OneClass w R R' dd) (hR' : RootsOK w R') {i : Instance}
    (h : (Region w).inst i) (ho : oI (Below R R) i) : (Region w).inst (rI (swapK R R') i) := by
  obtain ⟨hms, hok, hbl⟩ := h
  have hp : R <+: i.path := (oI_path _ ho).elim id id
  obtain ⟨x, hx⟩ := hp
  have hpath : (rI (swapK R R') i).path = R' ++ x := by rw [rI_path, ← hx, swap_below]
  refine ⟨?_, ?_, ?_⟩
  · rw [rI_definition, hpath]
    exact ms_shift E hc.root1 hc.root2 (by rw [hx]; exact hms)
  · intro n hn
    rw [hpath] at hn ⊢
    rcases root_cases hc hn with ⟨-, hn', he⟩ | ⟨m, hm, -, he, he'⟩
    · rw [he]
      exact hR' n hn'
    · obtain ⟨d, hd⟩ := hok m (by rw [← hx]; exact hm)
      rw [← hx, he'] at hd
      exact ⟨d, by rw [he]; exact isRoot_shift E hc hd⟩
  · intro n hn
    rw [hpath] at hn ⊢
    rcases root_cases hc hn with ⟨hle, -, he⟩ | ⟨m, hm, -, he, he'⟩
    · rw [he]
      exact oI_rI (fun k hk => below_swap_pre (List.take_prefix _ _) hk) ho
    · have hb := hbl m (by rw [← hx]; exact hm)
      rw [← hx, he'] at hb
      rw [he]
      exact oI_rI (fun k hk => below_swap hk) hb

theorem bind_swap (hc : OneClass w R R' dd) {i : Instance} {t : Thunk}
    (h : (Region w).bind i t) (ho : oI (Below R R) i) (ht : oT (Below R R) t) :
    (Region w).bind (rI (swapK R R') i) (rT (swapK R R') t) := by
  have hp : R <+: i.path := (oI_path _ ho).elim id id
  obtain ⟨x, hx⟩ := hp
  have hpath : (rI (swapK R R') i).path = R' ++ x := by rw [rI_path, ← hx, swap_below]
  intro n hn
  rw [hpath] at hn ⊢
  rcases root_cases hc hn with ⟨hle, -, he⟩ | ⟨m, hm, -, he, he'⟩
  · rw [he]
    exact oT_rT (fun k hk => below_swap_pre (List.take_prefix _ _) hk) ht
  · have hb := h m (by rw [← hx]; exact hm)
    rw [← hx, he'] at hb
    rw [he]
    exact oT_rT (fun k hk => below_swap hk) hb

/-- **The swap of a root for a root of its class whose roots are roots keeps the check of a frame
that holds only keys below the root.** -/
theorem region_swap (E : Env w A L) (hc : OneClass w R R' dd) (hR' : RootsOK w R') {Φ : Frame}
    (h : HoldF (Region w) Φ) (ho : oF (Below R R) Φ) : HoldF (Region w) (rF (swapK R R') Φ) :=
  hold_rF (fun _ hi hoi => inst_swap E hc hR' hi hoi) (fun _ _ hb hoi hot => bind_swap hc hb hoi hot)
    h ho

end Swap

end Demand

end Lemma.Ir
