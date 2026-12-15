module

public import Proofs.Query.RustSearchOneWit
public import Proofs.Query.RustSearchNode
public import Proofs.Query.RustSearchLeaves
public import Proofs.Steps.GivenPathReadSite
public import Proofs.QueryClosureWalk

/-! sl-run-11, job 1: **every place the search at a supplied `given` opens a frame at is a place that
reading a supplied value reads** (`ReadPlace`), the premise `hrd` of `nodeMemo_agrees_pass`.

The search opens a frame at the place a node needs (`kindOf_branch`): the first place that the memo of
the node has no outcome of, among the reads of a step of the rule over an extension of that memo
(`stepRes`, `SearchTotal`). At a supplied `given` that step is `givenSupplied`, so the reads are those
of `ReadsSup`: the walks to the instances on the paths an amount names (`PathsReadW`, `PathRead`,
`InstanceAt`), and the sizes of the units (`sizePlaces`). The first missing one of them is a
`ReadPlace` (`readsSup_firstRP`):

- an application is the place of an `apply` (`application_apply`);
- a list of rows on a made path is a `given` (`Site.inv_row`, `gv_member_given_label`) with no argument
  (the instance before it is the one of its site, whose arguments are sealed, `gv_instanceAt_siteM`,
  and the request gives keys only of members that no application seals, `Intake`), whose rows the
  request gives (`PathMade`);
- the elements of such a list are ready (its rule is `givenSupplied` with rows, `EntryOk`), so forcing
  the row reads nothing;
- the list a missing path reads is a `given` with no fallback, no argument and no request value;
- a size is a `sizeOf`.

The memo of a node holds witnesses of exact records, which are entries their rules give
(`entryOk_witness`); this is all the proof needs of it. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW
open Classical

/-! ## The first missing read -/

/-- The first place of `rs` that `M` has no outcome of, if any, is a place that reading a supplied
value reads. -/
def FirstRP (c : Ctx) (M : Memo) (rs : List Place) : Prop :=
  ∀ q, firstMissing M rs = some q → ReadPlace c q

theorem firstMissing_mem {M : Memo} : ∀ {rs : List Place} {q : Place}, firstMissing M rs = some q →
    q ∈ rs
  | [], _, h => by simp [firstMissing] at h
  | r :: rs, q, h => by
    simp only [firstMissing] at h
    by_cases hr : M r = none
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [hr, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (firstMissing_mem h)

theorem firstRP_nil {c : Ctx} {M : Memo} : FirstRP c M [] := by
  intro q h
  simp [firstMissing] at h

theorem firstRP_of_all {c : Ctx} {M : Memo} {rs : List Place} (h : ∀ r ∈ rs, ReadPlace c r) :
    FirstRP c M rs :=
  fun _ hq => h _ (firstMissing_mem hq)

theorem firstRP_append {c : Ctx} {M : Memo} {a b : List Place} (ha : FirstRP c M a)
    (hb : (∀ r ∈ a, M r ≠ none) → FirstRP c M b) : FirstRP c M (a ++ b) := by
  intro q h
  rw [firstMissing_append] at h
  cases hfa : firstMissing M a with
  | none =>
    rw [hfa] at h
    exact hb (firstMissing_none hfa) q h
  | some q' =>
    rw [hfa] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    exact ha _ hfa

/-! ## The reads of a supplied value -/

section Reads

variable {c : Ctx} {L : Limits} {M M' : Memo}

/-- The memo of the step extends the memo of the node: on the places the node has, they agree. -/
theorem eqOn_of_ext (hext : ∀ x v, M x = some v → M' x = some v) {rs : List Place}
    (hp : ∀ r ∈ rs, M r ≠ none) : Memo.EqOn M' M rs := by
  intro r hr
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hp r hr)
  rw [hv, hext _ _ hv]

/-- **The walk to an instance at a made path of a site**: its first missing read is a `ReadPlace`. -/
theorem instanceAt_firstRP (hS : Setup c c.ann L) (hext : ∀ x v, M x = some v → M' x = some v)
    (hE : ∀ π o, M π = some o → EntryOk c π o) {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M' q i rs) :
    ∀ {d : Nat}, Site c.prog c.evidence q d → c.PathMade q → FirstRP c M rs := by
  induction h with
  | root _ => intro _ _ _; exact firstRP_nil
  | @app q p i j n l e rs hi he hm hp hq ih =>
    intro d hs hmade
    subst hq
    obtain ⟨d', -, -, -, hsp, -, -⟩ := Site.inv_app hs
    have hm' : c.PathMade p := by
      intro q' l0 j0 rest h0
      exact hmade q' l0 j0 (rest ++ [.application n]) (by rw [h0]; simp)
    refine firstRP_append (ih hsp hm') fun _ => firstRP_of_all ?_
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨f, args, rfl⟩ := QuerySimGiven.application_apply he
    exact Or.inl (Or.inl ⟨f, n, args, rfl⟩)
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ih =>
    intro d hs hmade
    subst hq
    obtain ⟨d0, D0, m0, hsp, hD0, hm0, hg0, hty⟩ := Site.inv_row hs
    have hmp : c.PathMade p := by
      intro q' l0 j0 rest h0
      exact hmade q' l0 j0 (rest ++ [.label l, .position (k + 1)]) (by rw [h0]; simp)
    obtain ⟨n, hn, -⟩ := hmade p l (k + 1) [] (by simp)
    have hpi : i.path = p := hi.path
    -- before the list of rows is read, the instance is the one of its site
    have hsite : (∀ r ∈ rs, M r ≠ none) →
        i.definition = d0 ∧ ∀ l t, i.argument l = some t → c.evidence.Sealed p l := fun hpres =>
      gv_instanceAt_siteM hS hE (hi.congr (eqOn_of_ext hext hpres)) hsp hmp
    have hnotsealed : ¬ c.evidence.Sealed p l := by
      obtain ⟨p', l2, d2, D2, m2, hk2, -, -, -, -, -, hns⟩ :=
        hS.intake.1 (p ++ [.label l]) (by rw [hn]; simp)
      obtain ⟨hp2, hl2⟩ := List.append_inj' hk2 (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl2
      subst hp2; subst hl2
      exact hns
    -- the facts of the list of rows, once the walk before it is in the memo
    have hfacts : (∀ r ∈ rs, M r ≠ none) → D = D0 ∧ m = m0 ∧ i.argument l = none ∧
        ∃ fb, m.expr = .given l fb := by
      intro hpres
      obtain ⟨hdef, hseal⟩ := hsite hpres
      rw [hdef, hD0] at hD
      obtain rfl := Option.some.inj hD
      rw [hm0] at hmm
      obtain rfl := Option.some.inj hmm
      refine ⟨rfl, rfl, ?_, ?_⟩
      · cases ha : i.argument l with
        | none => rfl
        | some t => exact (hnotsealed (hseal l t ha)).elim
      · obtain ⟨l', fb, hgm⟩ : ∃ l' fb, m0.expr = .given l' fb := by
          revert hg0
          cases hex : m0.expr <;> simp [Expr.IsGiven]
        have hll : l' = l := gv_member_given_label hS hD0 hm0 hgm
        subst hll
        exact ⟨fb, hgm⟩
    have hassoc : rs ++ [(⟨i.frame l, m.expr⟩ : Place)] ++ rt =
        (rs ++ [⟨i.frame l, m.expr⟩]) ++ rt := rfl
    rw [hassoc]
    refine firstRP_append (firstRP_append (ih hsp hmp) fun hpres => firstRP_of_all ?_) ?_
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨rfl, rfl, harg, fb, hgm⟩ := hfacts hpres
      refine Or.inl (Or.inr ⟨l, fb, hgm, harg, Or.inl ⟨n, ?_⟩, D, m, ?_, hmm, hgm, ?_⟩)
      · show c.req (i.path ++ [.label l]) = _
        rw [hpi]; exact hn
      · show c.prog.definitions[i.definition]? = _
        rw [(hsite hpres).1]; exact hD0
      · exact fun _ => ⟨d, hty⟩
    · intro hpres2
      have hpres : ∀ x ∈ rs, M x ≠ none := fun x hx => hpres2 x (List.mem_append_left _ hx)
      obtain ⟨rfl, rfl, harg, fb, hgm⟩ := hfacts hpres
      -- the list of rows in the memo is the rows the request makes, all ready
      have hlp : M ⟨i.frame l, m.expr⟩ ≠ none := hpres2 _ (List.mem_append_right _ (by simp))
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hlp
      have hv' := hext _ _ hv
      rw [hm] at hv'
      obtain rfl := Option.some.inj hv'
      obtain ⟨M0, rs0, hst⟩ := (hE _ _ hv).2 l fb ts (by rw [hgm]) rfl
      rw [hgm] at hst
      generalize hΦ : i.frame l = Φ at hst
      have hΦi : Φ.instance = i := by rw [← hΦ]; rfl
      cases hst with
      | givenBound hb _ => rw [hΦi, harg] at hb; cases hb
      | givenFallback _ hr _ =>
        rw [hΦi, hpi, hn] at hr
        cases hr
      | @givenSupplied _ _ _ Ds ms rv rr o hb hDs hms hr hrs =>
        rw [hΦi, (hsite hpres).1, hD0] at hDs
        obtain rfl := Option.some.inj hDs
        rw [hmm] at hms
        obtain rfl := Option.some.inj hms
        rw [hΦi, hpi, hn] at hr
        obtain rfl := Option.some.inj hr
        rcases QuerySimGiven.ReadsSup.rows_cases hrs with ho | ⟨dd, -, ho⟩
        · exact absurd ho.symm (QueryTwo.raise_not_val _ _ _ _)
        · simp only [Outcome.val.injEq, Value.list.injEq] at ho
          subst ho
          simp only [QuerySimGiven.rowsOf, List.getElem?_map] at ht
          obtain ⟨j, -, rfl⟩ : ∃ j, j < n ∧ t = Thunk.ready (.inst (.mk dd
              (Φ.instance.path ++ [.label l, .position (j + 1)]) [])) := by
            by_cases hk : k < n
            · rw [List.getElem?_range hk] at ht
              simp only [Option.map_some, Option.some.injEq] at ht
              exact ⟨k, hk, ht.symm⟩
            · rw [List.getElem?_eq_none (by simpa using hk)] at ht
              simp at ht
          cases hf
          exact firstRP_nil

/-- **A path an amount reads**, of a site: its first missing read is a `ReadPlace`. -/
theorem pathRead_firstRP (hS : Setup c c.ann L) (hext : ∀ x v, M x = some v → M' x = some v)
    (hE : ∀ π o, M π = some o → EntryOk c π o) {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M' q o rs) {d : Nat} (hsite : Site c.prog c.evidence q d) : FirstRP c M rs := by
  cases h with
  | inst hi hm => exact instanceAt_firstRP hS hext hE hi hsite hm
  | @missing p i rest l j D m rs hi hm hD hmm hg hb hr hq h =>
    subst hq
    obtain ⟨d', -, hsp, -, -⟩ := Closure.site_row_prefix (c := c) hsite
    refine firstRP_append (instanceAt_firstRP hS hext hE hi hsp hm) fun _ => firstRP_of_all ?_
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    have hpi : i.path = p := hi.path
    have hr' : c.req (i.path ++ [.label l]) = none := by rw [hpi]; exact hr
    refine Or.inl (Or.inr ⟨l, none, hg, hb, Or.inr ⟨hr', rfl⟩, D, m, hD, hmm, hg, ?_⟩)
    rintro ⟨k, hk⟩
    rw [show (i.frame l).instance.path = i.path from rfl, hr'] at hk
    cases hk

/-- The paths an amount names, each of a site. -/
theorem pathsReadW_firstRP (hS : Setup c c.ann L) (hext : ∀ x v, M x = some v → M' x = some v)
    (hE : ∀ π o, M π = some o → EntryOk c π o) {wv : Outcome} {qs : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW c M' wv qs os rs)
    (hsite : ∀ q ∈ qs, ∃ d, Site c.prog c.evidence q d) : FirstRP c M rs := by
  induction h with
  | nil => exact firstRP_nil
  | read _ hp _ ih =>
    obtain ⟨d, hd⟩ := hsite _ List.mem_cons_self
    exact firstRP_append (pathRead_firstRP hS hext hE hp hd)
      fun _ => ih fun q hq => hsite q (List.mem_cons_of_mem _ hq)
  | wrong _ _ ih => exact ih fun q hq => hsite q (List.mem_cons_of_mem _ hq)

theorem sizePlaces_readPlace {names : List (Nat × Nat)} {os : List Outcome} {r : Place}
    (h : r ∈ sizePlaces names os) : ReadPlace c r := by
  unfold sizePlaces at h
  obtain ⟨⟨⟨m, u⟩, o⟩, -, hx⟩ := List.mem_filterMap.mp h
  simp only at hx
  split at hx
  · cases hx
    exact Or.inr ⟨m, u, rfl⟩
  · cases hx

mutual

/-- **The reads of a supplied value**: the first missing one is a `ReadPlace`. -/
theorem readsSup_firstRP (hS : Setup c c.ann L) (hext : ∀ x v, M x = some v → M' x = some v)
    (hE : ∀ π o, M π = some o → EntryOk c π o) {Φ : Ir.Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M' Φ i l Tm T rv rs o) :
    FirstRP c M rs := by
  cases h with
  | wrong _ => exact firstRP_nil
  | bool => exact firstRP_nil
  | num _ => exact firstRP_nil
  | text _ => exact firstRP_nil
  | amount hs hj _ _ =>
    refine firstRP_append (pathsReadW_firstRP hS hext hE hj ?_)
      fun _ => firstRP_of_all fun _ hr => sizePlaces_readPlace hr
    intro q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    cases hs with
    | amount _ _ hu _ =>
      obtain ⟨dd, -, hsd, -⟩ := hu f hf
      exact ⟨dd, ((Ctx.sitesRight c) _ _).mp hsd⟩
  | ratio _ _ => exact firstRP_nil
  | range _ ha hb _ =>
    exact firstRP_append (readsSup_firstRP hS hext hE ha) fun _ => readsSup_firstRP hS hext hE hb
  | list _ hr _ => exact readsItems_firstRP hS hext hE hr
  | rowsInst _ => exact firstRP_nil
  | rowsRow => exact firstRP_nil

theorem readsItems_firstRP (hS : Setup c c.ann L) (hext : ∀ x v, M x = some v → M' x = some v)
    (hE : ∀ π o, M π = some o → EntryOk c π o) {Φ : Ir.Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M' Φ i l Tm e xs rs os) : FirstRP c M rs := by
  cases h with
  | nil => exact firstRP_nil
  | cons hx hr =>
    exact firstRP_append (readsSup_firstRP hS hext hE hx) fun _ => readsItems_firstRP hS hext hE hr

end

end Reads

/-! ## The frames of the search at a supplied `given` -/

/-- **Every frame of the search at a supplied `given` is at a place that reading a supplied value
reads** (`hrd` of `nodeMemo_agrees_pass`, for the places the search opens frames at): a frame is
opened at the first place the memo of its node misses among the reads of a step of the rule
(`stepRes`), a step of `givenSupplied` there, and the memo of a node holds witnesses of exact records,
entries their rules give. -/
theorem frames_readPlace {w : World} {L : Limits} (hS : Setup w.ctx w.ctx.ann L)
    {R : Place → ARec} {ps : List Place} {m : Mode} {Φ : Ir.Frame} {l : Nat} {fb : Option Expr}
    {rv : ReqVal} (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = some rv)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ))
    (hTot : SearchTotal w.ctx ⟨Φ, .given l fb⟩ (SK w.ctx R ps m ⟨Φ, .given l fb⟩) []) :
    ∀ {fs : List LFrame}, Reach (SK w.ctx R ps m ⟨Φ, .given l fb⟩) fs →
      ∀ f ∈ fs, ReadPlace w.ctx f.p := by
  -- the memo of a node holds entries their rules give
  have hEnt : ∀ {pre : List LFrame}, Reach (SK w.ctx R ps m ⟨Φ, .given l fb⟩) pre →
      ∀ π o, Memo.ofEntries (nodeEntries [] pre) π = some o → EntryOk w.ctx π o := by
    intro pre hpre π o h
    have hfr := reachFrom_frames hpre
    unfold Memo.ofEntries at h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    have hmem := List.mem_of_find?_eq_some he
    have hp : e.place = π := by simpa using List.find?_some he
    subst hp
    simp only [nodeEntries, List.nil_append] at hmem
    obtain ⟨g, hg, hge⟩ := List.mem_filterMap.mp hmem
    obtain ⟨hgp, hgw, -⟩ := hfr g hg
    simp only [chosenE] at hge
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hge
    have hxw : x ∈ witnesses w.ctx g.p (R g.p).rep m := by
      rw [← hgw]; exact List.mem_of_getElem? hx
    exact TS.entryOk_witness (hA _ hgp) m hxw
  -- the place a branch is opened at
  have hnode : ∀ {pre : List LFrame} {q : Place} {ws : List Outcome},
      Reach (SK w.ctx R ps m ⟨Φ, .given l fb⟩) pre →
      SK w.ctx R ps m ⟨Φ, .given l fb⟩ pre = .branch q ws → ReadPlace w.ctx q := by
    intro pre q ws hpre hk
    obtain ⟨hS', -, -, -⟩ := kindOf_branch hk
    have hex := hTot pre hpre
    have hex' : ∃ x : Memo × List Place × Outcome, ExtOf (nodeEntries [] pre) x.1 ∧
        Step w.ctx x.1 ⟨Φ, .given l fb⟩ x.2.1 x.2.2 ∧ x.2.2.DimBounded := by
      obtain ⟨M', rs, o, h1, h2, h3⟩ := hex
      exact ⟨(M', rs, o), h1, h2, h3⟩
    unfold stepRes at hS'
    rw [dite_eq_left hex'] at hS'
    obtain ⟨hext, hst, -⟩ := Classical.choose_spec hex'
    generalize Classical.choose hex' = x at hS' hext hst
    obtain ⟨M', rs, o⟩ := x
    simp only at hS' hext hst
    cases hfm : firstMissing (Memo.ofEntries (nodeEntries [] pre)) rs with
    | none => rw [hfm] at hS'; cases hS'
    | some q' =>
      rw [hfm] at hS'
      cases hS'
      cases hst with
      | givenBound hb' _ => rw [hb] at hb'; cases hb'
      | givenFallback _ hr' _ => rw [hr] at hr'; cases hr'
      | givenPresent _ hr' => rw [hr] at hr'; cases hr'
      | givenSupplied _ _ _ _ hrs =>
        exact readsSup_firstRP hS hext (hEnt hpre) hrs _ hfm
  have key : ∀ {pre fs : List LFrame}, ReachFrom (SK w.ctx R ps m ⟨Φ, .given l fb⟩) pre fs →
      Reach (SK w.ctx R ps m ⟨Φ, .given l fb⟩) pre → ∀ f ∈ fs, ReadPlace w.ctx f.p := by
    intro pre fs h
    induction h with
    | nil => intro _ f hf; simp at hf
    | @cons pre f fs hk ht _ ih =>
      intro hpre g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hnode hpre hk
      · exact ih (reach_snoc hpre hk ht) g hg
  intro fs hfs
  exact key hfs (ReachFrom.nil [])

/-- **`nodeMemo_agrees_pass` with `hrd` discharged** at a supplied `given`: the memo of every node of
the search there agrees with `M0`. -/
theorem nodeMemo_agrees_given {w : World} {A : Annotations} {L : Limits} (hP : PinPresent w A)
    (hS : Setup w.ctx w.ctx.ann L)
    {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hwf : WfHeap nodes heap)
    {R : Place → ARec} {ps : List Place} {Φ : Ir.Frame} {l : Nat} {fb : Option Expr} {rv : ReqVal}
    (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = some rv)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ)
    (hrep : ∀ ρ ∈ ps, ∃ r, RepRep nodes heap r (R ρ).rep)
    (hTot : SearchTotal w.ctx ⟨Φ, .given l fb⟩ (SK w.ctx R ps .pass ⟨Φ, .given l fb⟩) [])
    {fs : List LFrame} (hfs : Reach (SK w.ctx R ps .pass ⟨Φ, .given l fb⟩) fs)
    {ρ : Place} {o : Outcome} (h : Memo.ofEntries (nodeEntries [] fs) ρ = some o) :
    M0 w.ctx R ρ = some o :=
  nodeMemo_agrees (by simp) (fun f hf => (reachFrom_frames hfs f hf).2) (fun f hf => by
    have hp := (reachFrom_frames hfs f hf).1
    obtain ⟨r, hr'⟩ := hrep _ hp
    exact readPlace_wit_le_one hP w.ctx (hA _ hp) (partOuts_nodup_of_repRep hwf hr' (hA _ hp))
      (hg _ hp) (frames_readPlace hS hb hr hA hTot hfs f hf)) h

end Lemma.Link.QuerySearch
