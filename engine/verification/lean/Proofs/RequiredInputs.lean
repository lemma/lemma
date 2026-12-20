module
public import Proofs.Query.NeededSited
public import Proofs.QueryFamilyBase
public import Proofs.QueryOptionalRows

/-! A finite family of successful inputs witnesses every optional key,
even when the family of admissible inputs has no common depth bound. -/

@[expose] public section

namespace Lemma.Ir

/-- An input gives the specified place a value in the admitted program. -/
def SuccessfulInput (c : Ctx) (A : Annotations) (π : Place) (w : Ctx) : Prop :=
  Setup w A ∧ w.prog = c.prog ∧ w.δ = c.δ ∧ w.ann = c.ann ∧
  ∃ es, TotalLaw w es ∧
    ∃ e ∈ es, e.place = π ∧ ∃ v, e.outcome = .val v

/-- A semantic requirement relative to any family of successful inputs. -/
def RequiredInput (success : Ctx → Prop) (k : Key) : Prop :=
  ∀ w, success w → w.req k ≠ none

variable {success : Ctx → Prop} {c : Ctx} {A : Annotations} {π : Place}

theorem Must.required {k : Key} (hm : Must c A π k) :
    RequiredInput (SuccessfulInput c A π) k := by
  rintro w ⟨hs,hp,hd,ha,es,ht,e,he,rfl,v,hv⟩ hk
  exact unavoidable c w A es hs ht hp hd ha e he k hm hk v hv

theorem RequiredInput.finite (legal : ∀ w, success w → w.Intake)
    {w : Ctx} (hw : success w) : {k | RequiredInput success k}.Finite :=
  (legal w hw).finite.subset fun _ h => h w hw

/-- Choose one success, then at most one counterexample for each of its
supplied keys. If there is no success the empty family requires every key. -/
theorem RequiredInput.witnesses (legal : ∀ w, success w → w.Intake) :
    ∃ ws : Finset Ctx, (∀ w ∈ ws, success w) ∧
      ∀ k, RequiredInput success k ↔ ∀ w ∈ ws, w.req k ≠ none := by
  classical
  by_cases existsInput : ∃ w, success w
  · obtain ⟨w, hw⟩ := existsInput
    let ks := (legal w hw).finite.toFinset.filter (fun k => ¬ RequiredInput success k)
    have missing : ∀ k : ↥ks, ∃ u, success u ∧ u.req k.val = none := by
      intro k
      have h := (Finset.mem_filter.mp k.property).2
      unfold RequiredInput at h
      push Not at h
      exact h
    choose witness valid absent using missing
    let ws := insert w (ks.attach.image witness)
    have ok : ∀ u ∈ ws, success u := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hw
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      exact valid j
    refine ⟨ws,ok,fun k => ⟨fun h u hu => h u (ok u hu), ?_⟩⟩
    intro h
    by_contra hn
    have hk : k ∈ ks := Finset.mem_filter.mpr
      ⟨(legal w hw).finite.mem_toFinset.mpr (h w (Finset.mem_insert_self ..)),hn⟩
    let j : ↥ks := ⟨k,hk⟩
    exact h (witness j) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j,Finset.mem_attach ..,rfl⟩)) (absent j)
  · refine ⟨∅, by simp, fun k => ⟨fun _ => by simp, ?_⟩⟩
    exact fun _ w hw => (existsInput ⟨w,hw⟩).elim

theorem SuccessfulInput.intake {w : Ctx} (h : SuccessfulInput c A π w) : w.Intake :=
  h.1.intake

theorem ListsNeverMissing.known (lists : ListsNeverMissing c.prog c.ann)
    {k : Key} (key : c.evidence.ListInput c.prog k) :
    Known c A π k ↔ Reach c A π k :=
  ⟨And.left,fun h => ⟨h,Or.inr (lists k key)⟩⟩

section Concrete

open Ren FramesSitedProof QueryDepthW.Rank QueryFinitePattern

/-- No part of a path is an unknown row: a label is never followed by the position `0`. The row that
stands for the rows that a request may yet give is at `rowPath`, which has no label. -/
def NoUnknownRow (p : Key) : Prop :=
  ∀ (a : Key) (l : Nat) (rest : Key), p ≠ a ++ [.label l, .position 0] ++ rest

/-- The check: an instance is at the site of every path that its path stands for, and no part of its
path is an unknown row. -/
def concreteCheck (c : Ctx) : Check where
  inst i := c.evidence.AtSite i.definition i.path ∧ NoUnknownRow i.path
  bind _ _ := True

theorem NoUnknownRow.nil : NoUnknownRow [] := by
  intro a l rest h
  have := congrArg List.length h
  simp at this

theorem NoUnknownRow.rowPath : NoUnknownRow rowPath := by
  intro a l rest h
  have := congrArg List.length h
  simp [Lemma.Ir.rowPath] at this
  omega

theorem NoUnknownRow.app {p : Key} (h : NoUnknownRow p) (n : Nat) (ps : List Nat) :
    NoUnknownRow (p ++ [.application n] ++ ps.map Segment.position) := by
  intro a l rest hq
  obtain ⟨rest', hr⟩ := row_before_app ps rest hq.symm
  exact h a l rest' hr

theorem NoUnknownRow.row {p : Key} (h : NoUnknownRow p) (l j : Nat) :
    NoUnknownRow (p ++ [.label l, .position (j + 1)]) := by
  intro a l' rest e
  rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
  · have e' : (p ++ [.label l]) ++ [.position (j + 1)] =
        (a ++ [Segment.label l']) ++ [.position 0] := by simpa using e
    have := (List.append_inj' e' rfl).2
    simp at this
  rcases List.eq_nil_or_concat r0 with rfl | ⟨r1, y, rfl⟩
  · have e' : (p ++ [.label l]) ++ [.position (j + 1)] =
        (a ++ [Segment.label l'] ++ [.position 0]) ++ [x] := by simpa using e
    have := (List.append_inj' (List.append_inj' e' rfl).1 rfl).2
    simp at this
  · have e' : p ++ [.label l, .position (j + 1)] =
        (a ++ [Segment.label l', .position 0] ++ r1) ++ [y, x] := by simpa using e
    exact h a l' r1 (List.append_inj' e' rfl).1

/-- The world of the requests that widen `c`, for every `Ch`, keeps the check. -/
theorem worldCheck_concrete (hS : Setup c A) (Ch : Place → Prop) :
    WorldCheck (c.wideningCh Ch) A (concreteCheck c) where
  root := ⟨ms_root c, .nil⟩
  app hg hF _ := ⟨ms_apply (w := c.wideningCh Ch) hS hg.inv.1 hF.instance'.holds.1,
    hF.instance'.holds.2.app _ _⟩
  row _ hF hD hm hT _ _ j _ := ⟨ms_row hF.instance'.holds.1 hD hm hT (j + 1),
    hF.instance'.holds.2.row _ j⟩
  sup {_ _ _ _ dd} _ _ _ _ _ _ := ⟨ms_rowPath c dd, .rowPath⟩
  list _ _ _ _ _ := trivial
  pend _ := trivial

/-- The frames of the places of an answer keep the check. -/
theorem answer_concrete {es : List Entry} (hS : Setup c A) (hT : TotalLaw c es) :
    ∀ e ∈ es, HoldF (concreteCheck c) e.place.frame := by
  have hA := hT.1
  let w := c.wideningCh (fun _ => False)
  have hR : RankedWorld w A :=
    ranked_widening hS (fun _ => False)
  have hel : ∀ e ∈ es, ¬ e.place.IsElement :=
    fun e he => entry_not_element hS hA hT.placedIn he
  have hmay := answer_mayOut (w := w) hA rfl (fun _ h => h) hel
  have hgood : ∀ e ∈ es, GoodP w A e.place :=
    answer_good_widening hS (fun _ => False) hT
  have hstep : ∀ (i : Nat) (e : Entry), es[i]? = some e →
      SoundHold (concreteCheck c) (Memo.ofEntries (es.take i)) →
      HoldF (concreteCheck c) e.place.frame →
      HoldO (concreteCheck c) e.outcome ∧
        ∀ r ∈ e.reads, HoldF (concreteCheck c) r.frame := by
    intro i e he hM hF
    have hmem := List.mem_of_getElem? he
    have hs : AStep w (Memo.ofEntries (es.take i)) e.place e.reads e.outcome :=
      .step (hA.2 i e he) (hel e hmem) (fun _ _ _ h => h)
    have hr : ∀ r ∈ e.reads, ∀ o', Memo.ofEntries (es.take i) r = some o' → MayOut w r o' := by
      intro r _ o' hm
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hm
      have := (hmay k a hka).1
      rw [hap, hao] at this
      exact this
    have hg := hgood e hmem
    exact hold_aStep (worldCheck_concrete hS _) hR hs hg hF
      (fun r h => (hR.step hg hs hr r h).1)
      (fun _ _ _ _ _ _ _ _ _ => trivial) (fun r _ hFr o' hm => hM r o' hm hFr)
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact hold_all' hA hT.placedIn
    (HoldI.mk (C := concreteCheck c)
      (show (concreteCheck c).inst _ from ⟨ms_root c, .nil⟩) (by simp)) hstep
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) i e hi

/-- Every place that is reached from the place of an entry is good, and its instance is at the site
of its path, which has no unknown row. -/
theorem reaches_concrete {es : List Entry} {e : Entry} {ρ : Place} (hS : Setup c A)
    (hT : TotalLaw c es) (he : e ∈ es) (reach : Reaches (c.widening A) e.place ρ) :
    GoodP (c.widening A) A ρ ∧
      c.evidence.AtSite ρ.frame.instance.definition ρ.frame.instance.path ∧
      NoUnknownRow ρ.frame.instance.path := by
  suffices h : GoodP (c.widening A) A ρ ∧
      HoldF (concreteCheck c) ρ.frame from ⟨h.1, h.2.instance'.holds⟩
  induction reach with
  | here =>
    exact ⟨answer_good_widening hS (chOf c A) hT e he,
      answer_concrete hS hT e he⟩
  | read _ hr ih =>
    have hR := ranked_widening hS (chOf c A)
    exact ⟨(hR.read ih.1 hr).1, hold_mayRead (worldCheck_concrete hS _) hR hr ih.1 ih.2⟩

/-- A pending unbound read cannot match a member with a fallback. -/
theorem Needed.no_fallback {es : List Entry} {e : Entry} {k : Key}
    (hs : Setup c A) (ht : TotalLaw c es)
    (he : e ∈ es) (hn : Needed c A e.place k) : ¬ c.evidence.KeyOfFallback c.prog k := by
  obtain ⟨Φ,l,pend,_,matchesKey,_⟩ := hn
  obtain ⟨good,atSite,_⟩ := reaches_concrete hs ht he (Lemma.Ir.Pending.reaches pend)
  obtain ⟨⟨_,_,d,Γ,_,a,_,occ,frame,_⟩,_⟩ := good
  have typed : QueryDepthW.PlaceTyW c.prog A ⟨Φ,.given l none⟩ d Γ a := ⟨occ.toOcc,frame⟩
  obtain ⟨_,_,hd,D,m,hD,hm,hgiven,_⟩ :=
    QueryDepthW.TS.GivenP.given_ctx (QueryDepthW.TS.hyp_widening hs (fun _ => False)) typed
  subst hd
  rintro ⟨p,r,d',D',m',x,rfl,site,hD',hm',hf⟩
  obtain ⟨a',b',eq,ha,hb⟩ := matches_append matchesKey
  obtain ⟨t,rfl,ht'⟩ := matches_one hb
  rw [seg_label ht'] at eq
  obtain ⟨rfl,last⟩ := List.append_inj' eq rfl
  cases last
  have same : d' = Φ.instance.definition := atSite p ha d' site
  subst same
  change c.prog.definitions[Φ.instance.definition]? = some D at hD
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  rw [hgiven] at hf
  cases hf

theorem ListsNeverMissing.not_needed (lists : ListsNeverMissing c.prog c.ann)
    {es : List Entry} {e : Entry} {k : Key} (hs : Setup c A)
    (ht : TotalLaw c es) (he : e ∈ es)
    (key : c.evidence.ListInput c.prog k) : ¬ Needed c A e.place k :=
  fun hn => hn.no_fallback hs ht he (lists k key)

end Concrete

end Lemma.Ir
