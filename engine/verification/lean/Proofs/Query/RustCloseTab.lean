module
public import Proofs.ListKeys
public import Proofs.PlacedLaw
public import Proofs.QueryRenameFns
public import Proofs.QueryRenameWorld
public import Proofs.QueryDemandCanon
public import Proofs.Query.RustCloseVisitGlobal

/-! **The tables of the places asked for are distinct** (`tab_of_clean`,
`tab_entry`), the premise `hTab` of `close_closedL` (`RustCloseClosed.lean`).

The check is the clean values of theorem 9 (`ListKeysProof.CleanV`: every keyed table has distinct
rows), not a new one:

- the world keeps it (`clean_mayOut`, `clean_elem`, `clean_mayRead`): the rule of a place is
  `step_clean`, the 54 rules of `Step` once, read in the memo restricted to the places read; a keyed
  table comes only from `keyedOut`, whose `index` checks `Distinct` (`keyedOut_clean`); a supplied
  value is a list of rows with no arguments, a value out of nothing is rigid;
- a renaming keeps it (`CleanV.ren`: a renaming keeps the conflicts of the keys, `conflict_rV`), so
  canonicalizing does (`loop_clean`);
- so every place asked for from a clean entry, and its canonical place, is clean (`asked_clean`),
  and a clean frame has distinct tables (`CleanF.oF`);
- the entries of an answer of `total` are clean (`clean_all` of theorem 9: `entry_clean`).

No root and no table of the run are needed. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace CleanWorld

open ListKeysProof Ren Demand

variable {w : World}

/-! ## Values and outcomes -/

theorem rigid_clean {P : Program} {v : Value} (h : v.Rigid) : CleanV P v := by
  induction h with
  | scalar hv =>
    rename_i v
    cases v with
    | bool b => exact .bool b
    | num q => exact .num q
    | amt q m => exact .amt q m
    | radical x d => exact .radical x d
    | text s => exact .text s
    | _ => simp [view] at hv
  | range _ _ iha ihb => exact .range iha ihb

theorem rigid_cleanO {P : Program} {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : CleanO P o := by
  cases o with
  | val v => exact rigid_clean (hv v rfl)
  | violation => trivial

theorem reads_clean {P : Program} {t : Thunk} (ht : CleanT P t) : ∀ r ∈ t.reads, CleanF P r.frame := by
  cases ht with
  | ready => simp [Thunk.reads]
  | pending hf =>
    intro r hr
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact hf

theorem pending_clean {P : Program} {e : Expr} {Ψ : Frame} (ht : CleanT P (.pending e Ψ)) :
    CleanF P Ψ := by
  cases ht with
  | pending hf => exact hf

theorem sound_restrictC {P : Program} {M : Memo} {rs : List Place}
    (hM : ∀ r ∈ rs, CleanF P r.frame → ∀ o', M r = some o' → CleanO P o') :
    SoundC P (restrict M rs) := by
  intro r o h hF
  simp only [restrict] at h
  split at h
  · exact hM r (by assumption) hF o h
  · cases h

theorem supplied_clean {Φ : Frame} {l : Nat} {T : Ty} {o : Outcome}
    (h : Supplied w.ctx w.rowLimit Φ l T o) : CleanO w.ctx.prog o := by
  cases h with
  | shape => exact CleanO.raise _ _ _
  | rows _ _ =>
    refine CleanV.list fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact CleanT.ready (CleanV.inst (CleanI.mk (by simp)))

/-! ## The world keeps the clean values -/

mutual

theorem clean_aStep {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : AStep w M π rs o) :
    CleanF w.ctx.prog π.frame →
    (∀ r ∈ rs, CleanF w.ctx.prog r.frame → ∀ o', M r = some o' → CleanO w.ctx.prog o') →
    CleanO w.ctx.prog o ∧ ∀ r ∈ rs, CleanF w.ctx.prog r.frame :=
  match h with
  | @AStep.step _ M π rs o hs _ _ _ => fun hF hM =>
    step_clean (sound_restrictC hM) hF (hs.congr (eqOn_restrict M rs))
  | .supplied _ _ _ _ ho => fun _ _ => ⟨supplied_clean ho, by simp⟩
  | .openReads _ _ _ _ _ _ hu => fun _ _ => ⟨CleanO.raise _ _ _, clean_unit hu⟩
  | .member hj _ _ hM' => fun hF hM => by
    have hJ := (clean_mayOut hj hF).inst_inv
    refine ⟨hM _ (by simp) (hJ.frame _) _ hM', ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hF
    · exact hJ.frame _
  | @AStep.head _ M Φ l v t ts rt o hl hv hFo => fun hF hM => by
    have hv' := CleanV.asList_inv (clean_mayOut hl hF) hv
    have hf := forces_clean (sound_restrictC (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (by simp))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.tail _ M Φ l v t ts rt o hl hv ht hFo => fun hF hM => by
    have hv' := CleanV.asList_inv (clean_mayOut hl hF) hv
    have hf := forces_clean (sound_restrictC (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (List.mem_of_getLast? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.found _ M Φ l cond v ts k t rt o hl hv ht _ _ hFo _ => fun hF hM => by
    have hv' := CleanV.asList_inv (clean_mayOut hl hF) hv
    have hf := forces_clean (sound_restrictC (rs := rt)
      (fun r hr => hM r (List.mem_append_right _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (List.mem_of_getElem? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact elementPlaces_clean hF (fun t' ht' => hv' t' (List.mem_of_mem_take ht')) cond r hr
    · exact hf.2 r hr
  | .keys _ hl hv hK ho => fun hF _ => by
    have hv' := CleanV.asList_inv (clean_mayOut hl hF) hv
    have hk := clean_keys hK hv'
    refine ⟨strict_clean ho hk.1 (fun vs hvs hf => keyedOut_clean hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hk.2 r hr
termination_by structural h

theorem clean_keys {ts : List Thunk} {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os) :
    (∀ t ∈ ts, CleanT w.ctx.prog t) →
    (∀ o ∈ os, CleanO w.ctx.prog o) ∧ ∀ r ∈ rs, CleanF w.ctx.prog r.frame :=
  match h with
  | .nil => fun _ => ⟨by simp, by simp⟩
  | @KeysW.cons _ t rest j ps rr oks os hf hp hl hk hr => fun ht => by
    have hT := ht t (by simp)
    have hJ := (clean_force hf hT).inst_inv
    have hps := keyPlaces_clean hJ hp
    have hrest := clean_keys hr (fun t' h => ht t' (by simp [h]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact CleanV.inst hJ
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, hn, hxn⟩ := List.getElem_of_mem hx
        have hn' : n < ps.length := by omega
        have hpn : ps[n]? = some ps[n] := List.getElem?_eq_getElem hn'
        have hxn' : oks[n]? = some x := by rw [List.getElem?_eq_getElem hn, hxn]
        exact clean_mayOut (hk n _ x hpn hxn') (hps _ (List.getElem_mem hn'))
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact reads_clean hT r hr
        · exact hps r hr
      · exact hrest.2 r hr
  | @KeysW.none _ t rest o rr os hf hn hr => fun ht => by
    have hT := ht t (by simp)
    have hrest := clean_keys hr (fun t' h => ht t' (by simp [h]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact CleanO.noValue hn
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact reads_clean hT r hr
      · exact hrest.2 r hr
termination_by structural h

theorem clean_force {t : Thunk} {o : Outcome} (h : ForceOut w t o) :
    CleanT w.ctx.prog t → CleanO w.ctx.prog o :=
  match h with
  | .ready => fun ht => by
    cases ht with
    | ready hv => exact hv
  | .pending hm => fun ht => clean_mayOut hm (pending_clean ht)
termination_by structural h

theorem clean_aInst {p : Key} {i : Instance} {rs : List Place} (h : AInstanceAt w p i rs) :
    CleanI w.ctx.prog i ∧ ∀ r ∈ rs, CleanF w.ctx.prog r.frame :=
  match h with
  | .root => ⟨CleanI.mk (by simp), by simp⟩
  | .app hi _ hm _ => by
    have ih := clean_aInst hi
    have hJ := (clean_mayOut hm (ih.1.frameOf _)).inst_inv
    refine ⟨hJ, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.frameOf _
  | .row hi _ _ _ ht hf _ => by
    have ih := clean_aInst hi
    have hT := clean_elem ht (ih.1.frame _)
    have hJ := (clean_force hf hT).inst_inv
    refine ⟨hJ, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ih.2 r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        exact ih.1.frame _
    · exact reads_clean hT r hr
termination_by structural h

theorem clean_unit {f : Key × Nat × Nat × Int} {rs : List Place} (h : UnitReads w f rs) :
    ∀ r ∈ rs, CleanF w.ctx.prog r.frame :=
  match h with
  | .size _ hi => by
    have ih := clean_aInst hi
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.sizeFrame
  | .list _ _ hi _ _ _ => by
    have ih := clean_aInst hi
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.frame _
termination_by structural h

/-- **The outcomes of a place in a clean frame are clean.** -/
theorem clean_mayOut {π : Place} {o : Outcome} (h : MayOut w π o) :
    CleanF w.ctx.prog π.frame → CleanO w.ctx.prog o :=
  match h with
  | .step hA hr => fun hF =>
    (clean_aStep hA hF (fun r h hFr o' hM => clean_mayOut (hr r h o' hM) hFr)).1
  | .free _ _ hv => fun _ => rigid_cleanO hv
  | .split _ _ _ hv => fun _ => rigid_cleanO hv
  | .opened _ _ _ _ hv => fun _ => rigid_cleanO hv
  | .unknown _ hv => fun _ => rigid_cleanO hv
  | .element hk ht ho => fun hF =>
    clean_force ho (clean_elem ht (pending_clean (hF.bound _ (List.mem_of_getElem? hk))))
  | .pick _ _ _ ht ho => fun hF => clean_force ho (clean_elem ht hF)
  | .pickFree _ _ _ hv => fun _ => rigid_cleanO hv
  | .product _ _ ho => fun hF => clean_mayOut ho (hF.extend (CleanT.pending hF) 0)
  | .changing _ _ hv => fun _ => rigid_cleanO hv
termination_by structural h

/-- **The elements of a place in a clean frame are clean.** -/
theorem clean_elem {π : Place} {t : Thunk} (h : ElemFrom w π t) :
    CleanF w.ctx.prog π.frame → CleanT w.ctx.prog t :=
  match h with
  | .list hm hv ht => fun hF => CleanV.asList_inv (clean_mayOut hm hF) hv _ ht
  | .map _ _ => fun hF => CleanT.pending (hF.extend (CleanT.pending hF) 0)
  | .pass hr _ ht => fun hF => clean_elem ht (clean_mayRead hr hF)
  | .member hj _ _ _ ht => fun hF => clean_elem ht ((clean_mayOut hj hF).inst_inv.frame _)
  | .picked _ _ _ hl ht => fun hF => clean_elem ht (pending_clean (clean_elem hl hF))
  | @ElemFrom.head _ Φ l e Ψ v ts o t hl hv _ ht => fun hF =>
    clean_elem ht (pending_clean (CleanV.asList_inv (clean_mayOut hl hF) hv (.pending e Ψ)
      (by simp)))
  | .tail hl hv hlt _ ht => fun hF =>
    clean_elem ht (pending_clean (CleanV.asList_inv (clean_mayOut hl hF) hv _
      (List.mem_of_getLast? hlt)))
  | .found hl hv hk _ _ _ _ ht => fun hF =>
    clean_elem ht (pending_clean (CleanV.asList_inv (clean_mayOut hl hF) hv _
      (List.mem_of_getElem? hk)))
  | .fallback _ _ _ ht => fun hF => clean_elem ht hF
termination_by structural h

/-- **The places that a place in a clean frame reads are in clean frames.** -/
theorem clean_mayRead {π ρ : Place} (h : MayRead' w π ρ) :
    CleanF w.ctx.prog π.frame → CleanF w.ctx.prog ρ.frame :=
  match h with
  | .step hA hr hρ => fun hF =>
    (clean_aStep hA hF (fun r h hFr o' hM => clean_mayOut (hr r h o' hM) hFr)).2 _ hρ
  | .listOf _ _ => fun hF => hF
  | .body _ _ _ => fun hF => hF.extend (CleanT.pending hF) 0
  | .element hk ht => fun hF =>
    pending_clean (clean_elem ht (pending_clean (hF.bound _ (List.mem_of_getElem? hk))))
  | .pick _ _ _ ht => fun hF => pending_clean (clean_elem ht hF)
  | .keyElem _ _ _ ht => fun hF => pending_clean (clean_elem ht hF)
  | .keyPlace _ _ _ ht hj hk hρ => fun hF =>
    keyPlaces_clean (clean_force hj (clean_elem ht hF)).inst_inv hk _ hρ
  | .supplied _ _ _ _ _ _ hu hρ => fun _ => clean_unit hu _ hρ
termination_by structural h

end

/-! ## A renaming keeps the clean values -/

section Ren

variable {P : Program} (fk : Key → Key)

mutual

theorem CleanV.ren {v : Value} (h : CleanV P v) : CleanV P (rV fk v) :=
  match h with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .radical x d => .radical x d
  | .text s => .text s
  | .range ha hb => .range (CleanV.ren ha) (CleanV.ren hb)
  | @CleanV.list _ ts hts => by
    rw [rV, rTs_eq]
    exact .list fun t ht => by
      obtain ⟨t0, h0, rfl⟩ := List.mem_map.mp ht
      exact CleanT.ren (hts t0 h0)
  | .inst hi => .inst (CleanI.ren hi)
  | @CleanV.keyed _ rows hd he hi hv hl => by
    rw [rV_keyed']
    refine .keyed ((distinct_rV rows).mpr hd) ?_ ?_ ?_ ?_
    · intro r hr p hp
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      rw [emptyPart_rV]
      exact he r0 h0 p0 hp0
    · intro r hr
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact CleanI.ren (hi r0 h0)
    · intro r hr p hp
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      exact CleanV.ren (hv r0 h0 p0 hp0)
    · intro r hr
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      simp only [rRow, rI_definition, List.length_map]
      exact hl r0 h0
termination_by structural h

theorem CleanT.ren {t : Thunk} (h : CleanT P t) : CleanT P (rT fk t) :=
  match h with
  | .ready hv => .ready (CleanV.ren hv)
  | .pending hf => .pending (CleanF.ren hf)
termination_by structural h

theorem CleanI.ren {i : Instance} (h : CleanI P i) : CleanI P (rI fk i) :=
  match h with
  | @CleanI.mk _ d p args ha => by
    rw [rI, rArgs_eq]
    exact .mk fun a h => by
      obtain ⟨a0, h0, rfl⟩ := List.mem_map.mp h
      exact CleanT.ren (ha a0 h0)
termination_by structural h

theorem CleanF.ren {Φ : Frame} (h : CleanF P Φ) : CleanF P (rF fk Φ) :=
  match h with
  | @CleanF.mk _ i bs o hi hb => by
    rw [rF, rBs_eq]
    exact .mk (CleanI.ren hi) fun b h => by
      obtain ⟨b0, h0, rfl⟩ := List.mem_map.mp h
      exact CleanT.ren (hb b0 h0)
termination_by structural h

end

end Ren

/-! ## A clean frame has distinct tables -/

section Own

variable {P : Program}

mutual

theorem CleanV.oV {v : Value} (h : CleanV P v) : oV (fun _ => True) v :=
  match h with
  | .bool _ => by simp [Ren.oV]
  | .num _ => by simp [Ren.oV]
  | .amt _ _ => by simp [Ren.oV]
  | .radical _ _ => by simp [Ren.oV]
  | .text _ => by simp [Ren.oV]
  | .range ha hb => (oV_range _ _ _).mpr ⟨CleanV.oV ha, CleanV.oV hb⟩
  | .list hts => (oV_list _ _).mpr fun t ht => CleanT.oT (hts t ht)
  | .inst hi => (oV_inst _ _).mpr (CleanI.oI hi)
  | .keyed hd _ hi hv _ => (oV_keyed _ _).mpr
      ⟨fun r hr => ⟨CleanI.oI (hi r hr), fun p hp => CleanV.oV (hv r hr p hp)⟩, hd⟩
termination_by structural h

theorem CleanT.oT {t : Thunk} (h : CleanT P t) : oT (fun _ => True) t :=
  match h with
  | .ready hv => (oT_ready _ _).mpr (CleanV.oV hv)
  | .pending hf => (oT_pending _ _ _).mpr (CleanF.oF hf)
termination_by structural h

theorem CleanI.oI {i : Instance} (h : CleanI P i) : oI (fun _ => True) i :=
  match h with
  | @CleanI.mk _ d p args ha => (oI_mk _ d p args).mpr ⟨trivial, fun a h => CleanT.oT (ha a h)⟩
termination_by structural h

theorem CleanF.oF {Φ : Frame} (h : CleanF P Φ) : oF (fun _ => True) Φ :=
  match h with
  | @CleanF.mk _ i bs o hi hb =>
    (oF_iff _ (.mk i bs o)).mpr ⟨CleanI.oI hi, fun b h => CleanT.oT (hb b h)⟩
termination_by structural h

end

end Own

/-! ## The places asked for are clean -/

/-- **What a walk demands is in a clean frame.** -/
theorem clean_walk {K : Key → Prop} {σ : Place} (h : WalkDem w K σ) : CleanF w.ctx.prog σ.frame := by
  cases h with
  | app hi _ _ => exact (clean_aInst hi).1.frameOf _
  | list hi _ _ _ _ => exact (clean_aInst hi).1.frame _
  | elem hi _ _ _ _ ht => exact pending_clean (clean_elem ht ((clean_aInst hi).1.frame _))

/-- **What a place in a clean frame demands is in a clean frame.** -/
theorem clean_demands {π σ : Place} (hF : CleanF w.ctx.prog π.frame) (h : Demands w π σ) :
    CleanF w.ctx.prog σ.frame := by
  cases h with
  | read h => exact clean_mayRead h hF
  | unit _ hw => exact clean_walk hw

/-- **Canonicalizing keeps a clean frame.** -/
theorem loop_clean {T : List Key} {s s' : Nat} {ρ π : Place} (h : Loop w T s ρ s' π)
    (hF : CleanF w.ctx.prog ρ.frame) : CleanF w.ctx.prog π.frame := by
  induction h with
  | refl => exact hF
  | @step s n s' π π' _ _ _ _ _ ih =>
    apply ih
    by_cases he : firstMet w T ((Place.path π).take n) = (Place.path π).take n
    · rw [next_self he]; exact hF
    · rw [next_swap he]; exact CleanF.ren _ hF

/-- **Every place asked for from a clean entry is in a clean frame.** -/
theorem asked_clean {T : List Key} {π₀ σ : Place} (h0 : CleanF w.ctx.prog π₀.frame)
    (h : Asked w T π₀ σ) : CleanF w.ctx.prog σ.frame := by
  induction h with
  | entry => exact h0
  | walk _ _ _ hw _ => exact clean_walk hw
  | demand _ hd hq ih => exact clean_demands (loop_clean hd.choose_spec.1 ih) hq
  | global _ hd hq hx ih =>
    exact loop_clean hx.choose_spec.1
      (clean_mayRead (openRead_mayRead hq) (loop_clean hd.choose_spec.1 ih))

/-- **The entries of an answer of `total` are clean** (`clean_all`, theorem 9). -/
theorem entry_clean {c : Ctx} {n : Nat} {es : List Entry} {e : Entry} (hT : TotalLaw c n es)
    (he : e ∈ es) : CleanF c.prog e.place.frame := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact clean_all hT.1 hT.placedIn i _ (List.getElem?_eq_getElem hi)

end CleanWorld

end Lemma.Ir

namespace Lemma.Link.QueryClose

open Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.ListKeysProof Lemma.Ir.CleanWorld

/-- **The premise `hTab` of `close_closedL`**: the canonical place of a place asked for from a clean
entry has distinct tables in its frame, with or without a root on its path. -/
theorem tab_of_clean {w : World} {π₀ : Place} (h0 : CleanF w.ctx.prog π₀.frame) :
    ∀ T ρ σ, GR w π₀ T → Asked w T π₀ ρ → Done w T ρ σ →
      (∀ k, ¬ RootAt (Place.path σ) k) → oP (fun _ => True) σ :=
  fun _ _ _ _ hρ hd _ => CleanF.oF (loop_clean hd.choose_spec.1 (asked_clean h0 hρ))

/-- **The premise `hTab` of `close_closedL` at an entry of an answer of `total`** (`π₀ = e.place`,
as `entry_rootless` discharges `hP0`). -/
theorem tab_entry {w : World} {n : Nat} {es : List Entry} {e : Entry} (hT : TotalLaw w.ctx n es)
    (he : e ∈ es) :
    ∀ T ρ σ, GR w e.place T → Asked w T e.place ρ → Done w T ρ σ →
      (∀ k, ¬ RootAt (Place.path σ) k) → oP (fun _ => True) σ :=
  tab_of_clean (entry_clean hT he)

end Lemma.Link.QueryClose
