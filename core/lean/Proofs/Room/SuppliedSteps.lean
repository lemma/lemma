module
public import Proofs.Room.SuppliedReadCover
public import Proofs.Query.RoomCountCntSets
public import Proofs.QuerySimRestPass
public import Proofs.QueryAbsStepSim

/-! The concrete supplied-value rule and the explicit unit walks share a single finite cover.
The leaf keeps its raw read list. Only distinct places are counted here. -/

@[expose] public section

namespace Lemma.Ir.Room.SuppliedSites

open Classical Demand Ren FramesSitedProof QueryDepthW QueryDepthW.Rank QueryDepthW.Family
open Lemma.Link.RoomCount Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits} {M : Memo}

/-- On a concrete made path the same instances and read places are reached by a world walk. -/
theorem made_reached (E : Demand.Env w A L) {k : Key} {i : Instance} {rs : List Place}
    (hi : InstanceAt w.ctx M k i rs) (hv : Valid w M rs) (hmade : w.ctx.PathMade k)
    {d : Nat} (hs : w.ctx.evidence.site k = some d) : AInstanceAt w k i rs := by
  induction hi generalizing d with
  | root h => subst h; exact .root
  | @app k p i j n l e rs hi he hM hp hq ih =>
    subst hq
    obtain ⟨dp, -, -, hsp, -⟩ := site_app_inv (Ctx.sitesRight _) hs
    exact .app (ih (fun r h => hv r (List.mem_append_left _ h))
      (QuerySimGiven.pathMade_prefix hmade rfl) hsp) he (hv _ (by simp) _ hM) hp
  | @row k p i j l pos D m ts t rs rt hi hD hm hM ht hf hp hq ih =>
    subst hq
    obtain ⟨dp, -, -, hsp, -, -, -⟩ := site_row_inv (Ctx.sitesRight _) hs
    have hvp : Valid w M rs := fun r h => hv r (by simp [h])
    have hmp := QuerySimGiven.pathMade_prefix hmade (show p ++ [.label l, .position (pos+1)] = _ from rfl)
    have hseal := (RKP.instanceAt_good E.hyp hi (fun r hr o ho =>
      ⟨hvp r hr o ho, mayOutR E.hyp (hvp r hr o ho)⟩) hmp dp hsp).2.2.1
    obtain ⟨n, hn, -⟩ := hmade p l (pos+1) [] (by simp)
    obtain ⟨p', l', d', D', m', heq, -, -, -, -, -, hns⟩ :=
      E.hyp.setup.intake.1 (p ++ [.label l]) (by simp [hn])
    obtain ⟨rfl, hl⟩ := List.append_inj' heq rfl
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hl
    have harg : i.argument l = none := by
      cases ha : i.argument l with
      | none => rfl
      | some x => exact (hns (hseal _ _ ha)).elim
    have hrows : w.RowsRead i l m := ⟨harg,Or.inl ⟨n,by rw [InstanceAt.path_eq hi]; exact hn⟩⟩
    rw [finB_forces_reads hf]
    exact .row (ih hvp hmp hsp) hD hm hrows
      (.list (hv _ (by simp) _ hM) rfl (List.mem_of_getElem? ht))
      (finB_forceOut hf fun r h => hv r (List.mem_append_right _ h)) hp

/-- The concrete path followed by the step has no abstract row. The wider
unit demand cover can also contain places at unknown siblings. -/
theorem made_read_path {k : Key} {i : Instance} {rs : List Place} (E : Demand.Env w A L)
    (hi : AInstanceAt w k i rs) (positive : Segment.position 0 ∉ k) :
    ∀ ρ ∈ rs, Segment.position 0 ∉ ρ.frame.instance.path := by
  intro ρ mem
  cases chain_walk E _ le_rfl hi mem with
  | app h pre =>
    intro bad
    exact positive (pre.subset (List.mem_append_left _ (h.path_eq ▸ bad)))
  | list h pre =>
    intro bad
    exact positive (pre.subset (List.mem_append_left _ (h.path_eq ▸ bad)))
  | elem h _ hd hm hr ht => exact (walk_elem_ready E h hd hm hr ht).elim

/-- All the reads of one factor, including its size when its concrete path finishes. -/
theorem pathRead_unit_positive (E : Demand.Env w A L) (f : Key × Nat × Nat × Int)
    {o : Outcome} {rs : List Place} (h : PathRead w.ctx M f.1 o rs) (hv : Valid w M rs)
    {d : Nat} (hs : w.ctx.evidence.site f.1 = some d) :
    ∃ us, UnitReads w f us ∧ rs ++ sizePlaces [(f.2.1,f.2.2.1)] [o] = us ∧
      ∀ ρ ∈ us, Segment.position 0 ∉ ρ.frame.instance.path := by
  have hsite := (Ctx.sitesRight w.ctx _ d).mp hs
  have hmatch := Key.matches_self (site_no_zero hsite)
  cases h with
  | inst hi hm =>
    have made := made_reached E hi hv hm hs
    have pos := site_no_zero hsite
    refine ⟨_, .size hmatch made, rfl, ?_⟩
    intro ρ mem
    rcases List.mem_append.mp mem with h | h
    · exact made_read_path E made pos ρ h
    cases List.mem_singleton.mp h
    exact hi.path_eq.symm ▸ pos
  | @missing p i rest l j D m chain hi hm hD hmm hg hb hr hq hM =>
    obtain ⟨dp, -, -, -, hp, -, -, -, -⟩ := site_label_prefix hsite
      (p := p) (l := l) ⟨.position j :: rest, by rw [hq]; simp⟩
    have hsp := (Ctx.sitesRight w.ctx _ dp).mpr hp
    have made := made_reached E hi (fun r h => hv r (List.mem_append_left _ h)) hm hsp
    have pos := site_no_zero hp
    refine ⟨_, .list hq (Key.matches_self pos) made hD hmm ⟨hb,Or.inr hg⟩,
      by simp [sizePlaces, Ctx.raise], ?_⟩
    intro ρ mem
    rcases List.mem_append.mp mem with h | h
    · exact made_read_path E made pos ρ h
    cases List.mem_singleton.mp h
    exact hi.path_eq.symm ▸ pos

/-- Every read in the path and size lists of an amount belongs to a world unit walk of one
of its factors. A wrong path contributes no path or size read. -/
theorem amount_unit_positive (E : Demand.Env w A L) {Φ : Frame} {T : Ty}
    (fs : List (Key × Nat × Nat × Int)) {os : List Outcome} {rs : List Place}
    (h : PathsReadW w.ctx M (w.ctx.raise Φ (.shape T)) (fs.map (·.1)) os rs)
    (hv : Valid w M rs) (hs : ∀ f ∈ fs, ∃ d, w.ctx.evidence.site f.1 = some d) :
    ∀ ρ ∈ rs ++ sizePlaces (fs.map fun f => (f.2.1,f.2.2.1)) os,
      ∃ f ∈ fs, ∃ us, UnitReads w f us ∧ ρ ∈ us ∧
        Segment.position 0 ∉ ρ.frame.instance.path := by
  induction fs generalizing os rs with
  | nil => cases h; simp [sizePlaces]
  | cons f fs ih =>
    cases h with
    | @read _ _ o os chain rr _ hp htail =>
      obtain ⟨d,hd⟩ := hs f List.mem_cons_self
      obtain ⟨us,hu,he,pos⟩ := pathRead_unit_positive E f hp (fun r hr => hv r (List.mem_append_left _ hr)) hd
      have ht := ih htail (fun r hr => hv r (List.mem_append_right _ hr))
        (fun f hf => hs f (List.mem_cons_of_mem _ hf))
      intro ρ hρ
      rw [← he] at hu pos
      have split : ρ ∈ chain ++ sizePlaces [(f.2.1,f.2.2.1)] [o] ∨
          ρ ∈ rr ++ sizePlaces (fs.map fun f => (f.2.1,f.2.2.1)) os := by
        simp only [List.map_cons, AbsStep.sizePlaces_cons, List.mem_append] at hρ ⊢
        simp only [show sizePlaces [] [] = [] from rfl, List.not_mem_nil, or_false]
        tauto
      rcases split with h | h
      · exact ⟨_,List.mem_cons_self,_,hu,h,pos _ h⟩
      · obtain ⟨g,hg,u,hu,h⟩ := ht ρ h
        exact ⟨g,List.mem_cons_of_mem _ hg,u,hu,h⟩
    | wrong hw tail =>
      have ht := ih tail hv (fun f hf => hs f (List.mem_cons_of_mem _ hf))
      intro ρ hρ
      simp only [List.map_cons, AbsStep.sizePlaces_cons, Ctx.raise, AbsStep.sizeHead, List.nil_append] at hρ
      obtain ⟨g,hg,u,hu,h⟩ := ht ρ hρ
      exact ⟨g,List.mem_cons_of_mem _ hg,u,hu,h⟩

mutual

theorem readsSup_unit_positive (E : Demand.Env w A L) {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup w.ctx M Φ i l Tm T rv rs o) (hv : Valid w M rs) :
    ∀ ρ ∈ rs, ∃ f, Shape w.ctx i.definition l T rv ∧ rv.Names f ∧ ∃ us, UnitReads w f us ∧ ρ ∈ us ∧
        Segment.position 0 ∉ ρ.frame.instance.path := by
  cases h with
  | wrong | bool | num | text | ratio | rowsInst | rowsRow => simp
  | @amount _ _ fs _ _ _ _ hsh hj _ _ =>
    intro ρ hρ
    obtain ⟨f,hf,us,hu,hm⟩ := amount_unit_positive E fs hj (fun r h => hv r (List.mem_append_left _ h))
      (fun f h => by obtain ⟨d,_,hs,-⟩ := (RKP.shape_names hsh (.amount h)).1; exact ⟨d,hs⟩) ρ hρ
    exact ⟨f,hsh,.amount hf,us,hu,hm⟩
  | range hs ha hb _ =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with h | h
    · obtain ⟨f,-,hf,hu⟩ := readsSup_unit_positive E ha (fun r h => hv r (List.mem_append_left _ h)) ρ h
      exact ⟨f,hs,.rangeLo hf,hu⟩
    · obtain ⟨f,-,hf,hu⟩ := readsSup_unit_positive E hb (fun r h => hv r (List.mem_append_right _ h)) ρ h
      exact ⟨f,hs,.rangeHi hf,hu⟩
  | list hs ht _ =>
    intro ρ hρ
    obtain ⟨x,hx,f,hf,hu⟩ := readsItems_unit_positive E ht hv ρ hρ
    exact ⟨f,hs,.item hx hf,hu⟩

theorem readsItems_unit_positive (E : Demand.Env w A L) {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {el : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems w.ctx M Φ i l Tm el xs rs os) (hv : Valid w M rs) :
    ∀ ρ ∈ rs, ∃ x ∈ xs, ∃ f, x.Names f ∧ ∃ us, UnitReads w f us ∧ ρ ∈ us ∧
        Segment.position 0 ∉ ρ.frame.instance.path := by
  cases h with
  | nil => simp
  | cons hx ht =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with h | h
    · obtain ⟨f,-,hf,hu⟩ := readsSup_unit_positive E hx (fun r h => hv r (List.mem_append_left _ h)) ρ h
      exact ⟨_,List.mem_cons_self,f,hf,hu⟩
    · obtain ⟨x,hx,f,hf,hu⟩ := readsItems_unit_positive E ht (fun r h => hv r (List.mem_append_right _ h)) ρ h
      exact ⟨x,List.mem_cons_of_mem _ hx,f,hf,hu⟩

end

theorem pathRead_unit (E : Demand.Env w A L) (f : Key × Nat × Nat × Int)
    {o : Outcome} {rs : List Place} (h : PathRead w.ctx M f.1 o rs) (hv : Valid w M rs)
    {d : Nat} (hs : w.ctx.evidence.site f.1 = some d) :
    ∃ us, UnitReads w f us ∧ rs ++ sizePlaces [(f.2.1,f.2.2.1)] [o] = us := by
  have result := pathRead_unit_positive E f h hv hs
  obtain ⟨us,hu,eq,-⟩ := result
  exact ⟨us,hu,eq⟩

theorem amount_unit (E : Demand.Env w A L) {Φ : Frame} {T : Ty}
    (fs : List (Key × Nat × Nat × Int)) {os : List Outcome} {rs : List Place}
    (h : PathsReadW w.ctx M (w.ctx.raise Φ (.shape T)) (fs.map (·.1)) os rs)
    (hv : Valid w M rs) (hs : ∀ f ∈ fs, ∃ d, w.ctx.evidence.site f.1 = some d) :
    ∀ ρ ∈ rs ++ sizePlaces (fs.map fun f => (f.2.1,f.2.2.1)) os,
      ∃ f ∈ fs, ∃ us, UnitReads w f us ∧ ρ ∈ us := by
  have result := amount_unit_positive E fs h hv hs
  intro ρ mem
  obtain ⟨f,hf,us,hu,hρ,-⟩ := result ρ mem
  exact ⟨f,hf,us,hu,hρ⟩

theorem readsSup_unit (E : Demand.Env w A L) {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup w.ctx M Φ i l Tm T rv rs o) (hv : Valid w M rs) :
    ∀ ρ ∈ rs, ∃ f, Shape w.ctx i.definition l T rv ∧ rv.Names f ∧ ∃ us, UnitReads w f us ∧ ρ ∈ us := by
  have result := readsSup_unit_positive E h hv
  intro ρ mem
  obtain ⟨f,sh,hf,us,hu,hρ,-⟩ := result ρ mem
  exact ⟨f,sh,hf,us,hu,hρ⟩

theorem readsItems_unit (E : Demand.Env w A L) {Φ : Frame} {i : Instance} {l : Nat}
    {Tm : Ty} {el : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems w.ctx M Φ i l Tm el xs rs os) (hv : Valid w M rs) :
    ∀ ρ ∈ rs, ∃ x ∈ xs, ∃ f, x.Names f ∧ ∃ us, UnitReads w f us ∧ ρ ∈ us := by
  have result := readsItems_unit_positive E h hv
  intro ρ mem
  obtain ⟨x,hx,f,hf,us,hu,hρ,-⟩ := result ρ mem
  exact ⟨x,hx,f,hf,us,hu,hρ⟩

/-- All demands of an unbound member when its rule cannot select a fallback. This also covers
an unsupplied open member with no fallback. -/
theorem unit_demands_atMost (E : Demand.Env w A L) {N : Nat} (hN : w.rowLimit ≤ N)
    (hreq : ReqRowsIn w.ctx.req N) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hb : Φ.instance.argument l = none) (hfallback : fb = none ∨ w.ctx.req (Φ.keyOf l) ≠ none) :
    CntS.AtMost {ρ | Demands w ⟨Φ, .given l fb⟩ ρ} (supRd w.ctx.prog A N Φ.instance.definition l) := by
  obtain ⟨s,hc,hs⟩ := supplied_place_cover E hN hreq Φ.instance.definition l
  refine ⟨s,fun ρ h => ?_,hc⟩
  have cover {D m v f rs} (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D)
      (hm : D.member l = some m) (hsh : Shape w.ctx Φ.instance.definition l m.ty v) (hf : v.Names f)
      (hu : UnitReads w f rs) (hρ : ρ ∈ rs) : ρ ∈ s := by
    have hn : NamedUnit w Φ.instance.definition l f := ⟨D,m,v,hD,hm,hsh,hf⟩
    obtain ⟨-,d,hd,-⟩ := named_units hn
    exact hs f ρ hn (unitReads_supPlace E hd hu hρ)
  cases h with
  | @unit f hf hw =>
    obtain ⟨F,k,fb',D,m,v,he,_,hD,hm,hsh,hn,_⟩ := hf
    cases he
    have hu : NamedUnit w Φ.instance.definition l f := ⟨D,m,v,hD,hm,hsh,hn⟩
    obtain ⟨-,d,hsit,-⟩ := named_units hu
    exact hs f ρ hu (walk_supPlace hsit (fun _ hx => hx) E hw)
  | read h =>
    cases h with
    | step h hv hρ =>
      cases h with
      | step h _ _ _ =>
        cases h with
        | givenBound ha _ => rw [hb] at ha; cases ha
        | givenSupplied _ hD hm _ h =>
          obtain ⟨f,hsh,hf,us,hu,hρ⟩ := readsSup_unit E h hv ρ hρ
          exact cover hD hm hsh hf hu hρ
        | givenFallback _ h _ =>
          rcases hfallback with hfb | hr
          · cases hfb
          · exact (hr h).elim
        | givenPresent => simp at hρ
      | openReads _ hD hm _ hsh hf hu => exact cover hD hm hsh hf hu hρ
      | supplied => simp at hρ
      | keys hx => rcases hx with ⟨he,-⟩ | ⟨he,-⟩ <;> cases he
    | listOf h _ | body h _ _ => simp [Expr.bodyOp?] at h
    | pick h _ _ _ => simp [Expr.picksFrom?] at h
    | keyElem h _ _ _ | keyPlace h _ _ _ _ _ _ => rcases h with h | h <;> cases h
    | supplied _ hD hm _ hsh hf hu hρ => exact cover hD hm hsh hf hu hρ

/-- The supplied and unbound branch of the demand interface, including the unit walk. -/
theorem supplied_demands_atMost (E : Demand.Env w A L) {N : Nat} (hN : w.rowLimit ≤ N)
    (hreq : ReqRowsIn w.ctx.req N) {Φ : Frame} {l : Nat} {fb : Option Expr} {rv : ReqVal}
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv) :
    CntS.AtMost {ρ | Demands w ⟨Φ, .given l fb⟩ ρ} (supRd w.ctx.prog A N Φ.instance.definition l) :=
  unit_demands_atMost E hN hreq hb (.inr (by rw [hr]; simp))

/-- The supplied and unbound branch of the finished-record interface. -/
theorem supplied_reads_atMost (E : Demand.Env w A L) {N : Nat} (hN : w.rowLimit ≤ N)
    (hreq : ReqRowsIn w.ctx.req N) {Φ : Frame} {l : Nat} {fb : Option Expr} {rv : ReqVal}
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv) :
    CntS.AtMost {ρ | MayReadOwn w ⟨Φ, .given l fb⟩ ρ} (supRd w.ctx.prog A N Φ.instance.definition l) :=
  (supplied_demands_atMost E hN hreq hb hr (fb := fb)).mono
    (fun _ h => Demands.read (Record.mayReadOwn_mayRead h)) le_rfl

/-- The cardinal used by the search for an unbound, supplied member. -/
theorem supplied_demands_ncard (E : Demand.Env w A L) {N : Nat} (hN : w.rowLimit ≤ N)
    (hreq : ReqRowsIn w.ctx.req N) {Φ : Frame} {l : Nat} {fb : Option Expr} {rv : ReqVal}
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv) :
    {ρ | Demands w ⟨Φ, .given l fb⟩ ρ}.ncard ≤ supRd w.ctx.prog A N Φ.instance.definition l := by
  obtain ⟨s,hs,hc⟩ := supplied_demands_atMost E hN hreq hb hr (fb := fb)
  exact (Set.ncard_le_ncard (t := (s : Set Place)) hs s.finite_toSet).trans
    ((Set.ncard_coe_finset s).le.trans hc)

/-- The supplied demand cardinal in the concrete occurrence's read term. -/
theorem supplied_demands_rdC (E : Demand.Env w A L) {N : Nat} (hN : w.rowLimit ≤ N)
    (hreq : ReqRowsIn w.ctx.req N) {Φ : Frame} {l : Nat} {fb : Option Expr} {rv : ReqVal}
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv)
    {o : Occ} (he : o.e = .given l fb) (hd : o.C.d = Φ.instance.definition) (hF : 1 ≤ o.F) :
    {ρ | Demands w ⟨Φ, .given l fb⟩ ρ}.ncard ≤ o.rdC w.ctx.prog A N false := by
  apply (supplied_demands_ncard E hN hreq hb hr).trans
  simp only [Occ.rdC, he, rd0, rd1, rd, hd, Nat.zero_mul, Nat.add_zero]
  exact (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ hF)

/-- A bound argument takes precedence over the request and all walks of supplied units. -/
theorem bound_demands_atMost {Φ : Frame} {l : Nat} {fb : Option Expr} {t : Thunk}
    (ha : Φ.instance.argument l = some t) : CntS.AtMost {ρ | Demands w ⟨Φ, .given l fb⟩ ρ} 1 := by
  have one {ρ : Place} (h : Demands w ⟨Φ, .given l fb⟩ ρ) : t = .pending ρ.expr ρ.frame := by
    cases h with
    | read h => exact given_reads_arg h ha
    | unit hf _ =>
      obtain ⟨F,k,fb',D,m,v,he,hb,-⟩ := hf
      cases he
      rw [ha] at hb
      cases hb
  refine CntS.AtMost.sub_one fun x hx y hy => ?_
  have eq := (one hx).symm.trans (one hy)
  cases x
  cases y
  cases eq
  rfl

/-- The count supplied to an occurrence when its request key is present. -/
theorem requested_reads_atMost (E : Demand.Env w A L) {N : Nat} (hN : w.rowLimit ≤ N)
    (hreq : ReqRowsIn w.ctx.req N) {Φ : Frame} {l : Nat} {fb : Option Expr} {rv : ReqVal}
    (hr : w.ctx.req (Φ.keyOf l) = some rv) :
    CntS.AtMost {ρ | MayReadOwn w ⟨Φ, .given l fb⟩ ρ} (max 1 (supRd w.ctx.prog A N Φ.instance.definition l)) := by
  cases ha : Φ.instance.argument l with
  | none => exact (supplied_reads_atMost E hN hreq ha hr).mono (fun _ h => h) (le_max_right _ _)
  | some t =>
    exact (bound_demands_atMost (w := w) ha (fb := fb)).mono
      (fun _ h => Demands.read (Record.mayReadOwn_mayRead h)) (le_max_left _ _)

end Lemma.Ir.Room.SuppliedSites
