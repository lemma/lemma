module
public import Proofs.QueryClosureKnown
public import Proofs.QueryClosure
public import Proofs.QueryFamilyBase
public import Proofs.QueryOptionalRows

/-! A finite family of successful inputs witnesses every optional key,
even when the family of admissible inputs has no common depth bound. -/

@[expose] public section

namespace Lemma.Ir

/-- An input gives the specified place a value in the admitted program. -/
def SuccessfulInput (c : Ctx) (A : Annotations) (L : Limits) (π : Place) (w : Ctx) : Prop :=
  Setup w A L ∧ w.prog = c.prog ∧ w.δ = c.δ ∧ w.ann = c.ann ∧
  ∃ es, TotalLaw w (w.prog.bound A L.rows) es ∧
    ∃ e ∈ es, e.place = π ∧ ∃ v, e.outcome = .val v

/-- A semantic requirement relative to any family of successful inputs. -/
def RequiredInput (success : Ctx → Prop) (k : Key) : Prop :=
  ∀ w, success w → w.req k ≠ none

variable {success : Ctx → Prop} {c : Ctx} {A : Annotations} {L : Limits} {π : Place}

theorem Must.required {k : Key} (hm : Must c A L π k) :
    RequiredInput (SuccessfulInput c A L π) k := by
  rintro w ⟨hs,hp,hd,ha,es,ht,e,he,rfl,v,hv⟩ hk
  exact unavoidable c w A L es hs ht hp hd ha e he k hm hk v hv

theorem RequiredInput.finite (legal : ∀ w, success w → w.FiniteIntake)
    {w : Ctx} (hw : success w) : {k | RequiredInput success k}.Finite :=
  (legal w hw).finite.subset fun _ h => h w hw

/-- Choose one success, then at most one counterexample for each of its
supplied keys. If there is no success the empty family requires every key. -/
theorem RequiredInput.witnesses (legal : ∀ w, success w → w.FiniteIntake) :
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

theorem SuccessfulInput.intake {w : Ctx} (h : SuccessfulInput c A L π w) : w.FiniteIntake :=
  finiteIntake_iff.mpr ⟨_,h.1.intake⟩

theorem ListsNeverMissing.closed (lists : ListsNeverMissing c.prog c.ann)
    {k : Key} (key : c.evidence.ListInput c.prog k) :
    ¬ (c.widening A L).Open k :=
  fun h => EmptyQuery.disjoint (c := c) h.2.1 (lists k key)

theorem ListsNeverMissing.known (lists : ListsNeverMissing c.prog c.ann)
    {k : Key} (key : c.evidence.ListInput c.prog k) :
    Known c A L π k ↔ Reach c A L π k :=
  ⟨And.left,fun h => ⟨h,Or.inr (lists k key)⟩⟩


/-- A pending unbound read cannot match a member with a fallback,
including at a wildcard row position. -/
theorem Needed.no_fallback {es : List Entry} {e : Entry} {k : Key}
    (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : Needed c A L e.place k) : ¬ c.evidence.KeyOfFallback c.prog k := by
  obtain ⟨Φ,l,pend,_,matchesKey,_⟩ := hn
  obtain ⟨good,held⟩ := Closure.pending_hold hs ht he pend
  obtain ⟨d,Γ,ns,a,typed⟩ := QueryDepthW.Family.good_placeTyW good
  obtain ⟨_,_,_,hd,D,m,hD,hm,hgiven,_⟩ :=
    QueryDepthW.TS.GivenP.given_ctx (Demand.env_widening hs).hyp typed
  subst hd
  rintro ⟨p,r,d',D',m',x,rfl,site,hD',hm',hf⟩
  obtain ⟨a',b',eq,ha,hb⟩ := Ren.matches_append matchesKey
  obtain ⟨t,rfl,ht'⟩ := Ren.matches_one hb
  rw [Ren.seg_label ht'] at eq
  obtain ⟨rfl,last⟩ := List.append_inj' eq rfl
  cases last
  have same : d' = Φ.instance.definition := held.instance'.holds.1.1 p ha d' site
  subst same
  change c.prog.definitions[Φ.instance.definition]? = some D at hD
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  rw [hgiven] at hf
  cases hf

theorem ListsNeverMissing.not_needed (lists : ListsNeverMissing c.prog c.ann)
    {es : List Entry} {e : Entry} {k : Key} (hs : Setup c A L)
    (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (key : c.evidence.ListInput c.prog k) : ¬ Needed c A L e.place k :=
  fun hn => hn.no_fallback hs ht he (lists k key)


/-- Widening cannot create the unknown row of a list input. A pending
amount may reference a unit down a row path, but a row count itself
does not name units. -/
theorem ListsNeverMissing.no_widening_root (lists : ListsNeverMissing c.prog c.ann)
    {r : Key} {dd : Nat} : ¬ Ren.IsRoot (c.widening A L) r dd := by
  rintro ⟨Φ,l,D,m,_,ms,hD,hm,ty,unsettled⟩
  rcases unsettled with ⟨k,matchKey,opened⟩ | ⟨rv,f,_,shape,names,_⟩
  · apply lists.closed (A := A) (L := L) _ opened
    obtain ⟨p,z,d,D',m',rfl,site,hD',hm',hg,sup,free⟩ := opened.2.2
    obtain ⟨a,b,eq,ha,hb⟩ := Ren.matches_append matchKey
    obtain ⟨t,rfl,ht⟩ := Ren.matches_one hb
    rw [Ren.seg_label ht] at eq
    obtain ⟨rfl,last⟩ := List.append_inj' eq rfl
    cases last
    have same : d = Φ.instance.definition := ms p ha d site
    subst same
    change c.prog.definitions[Φ.instance.definition]? = some D at hD
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    rcases ty with ht | ht
    · exact ⟨p,l,_,D,m,_,rfl,site,hD,hm,hg,ht,sup,free⟩
    · exact ⟨p,l,_,D,m,_,rfl,site,hD,hm,hg,ht,sup,free⟩
  · obtain ⟨n,rfl⟩ := Ren.shape_rows ty shape
    exact Ren.names_rows names

theorem ListsNeverMissing.pending_concrete (lists : ListsNeverMissing c.prog c.ann)
    {es : List Entry} {e : Entry} {π : Place} (hs : Setup c A L)
    (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (pend : Pending (c.widening A L) e.place π) (n : Nat) :
    ¬ Demand.RootAt π.frame.instance.path n := by
  intro root
  have held := (Closure.pending_hold hs ht he pend).2
  obtain ⟨_,hr,_⟩ := held.instance'.holds.2.2 n root
  exact lists.no_widening_root hr

theorem ListsNeverMissing.reaches_concrete (lists : ListsNeverMissing c.prog c.ann)
    {es : List Entry} {e : Entry} {π : Place} (hs : Setup c A L)
    (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (reach : Reaches (c.widening A L) e.place π) (n : Nat) :
    ¬ Demand.RootAt π.frame.instance.path n := by
  intro root
  have held := (Closure.reaches_hold hs ht he reach).2
  obtain ⟨_,hr,_⟩ := held.instance'.holds.2.2 n root
  exact lists.no_widening_root hr

end Lemma.Ir
