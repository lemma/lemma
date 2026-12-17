module
public import Proofs.Query.RustAStepAdd
public import Proofs.Query.RoomCountInst
public import Proofs.Query.RoomCountUnivEns
public import Proofs.Query.RoomCountReqObjs
public import Proofs.RankFamC1
public import Proofs.Determinism
public import Proofs.QueryOutcomeChainClosure

/-! **The objects of a `given` at a run are objects of the request**
(`givenOg w π ⊆ Sreq`, the premise of `RunLedger` for the objects the abstract step charges against
the universe, `AbstractStepSpecG` at `givenOg`).

`givenOg w π` is `reqObjs` of the value at the key of the member of a free `given`, read where the
`given` is (`GrowObjs.given`, at the world's memo). `Sreq` reads each key of the request once, where
`atOf` says. The two agree at every run of the universe:

- A `given` is the whole expression of its member (`givenNotWhole`, `givenLabelMismatch`), so the
  frame of a good `given` place is the frame of its member in its instance (`RankFamC.given_frame`).
- The objects of reading at the frame `i.frame l` depend on the instance `i` only through its
  definition and its path: the raises of a frame depend on its subject only (`raise_congr`), the
  reading on the definition (`Shape`) and the path (`rowsInst`, `rowsRow`) of the instance
  (`readsSup_tr`), so `readOut`, `supObjs` and `reqObjs` agree (`readOut_tr`, `supObjs_congr`,
  `reqObjs_inst`). Rust `given.rs`: every raise of the reading is at `s.frame`, the frame of the
  place, whose subject is the path, the member and the enclosing elements (none here).
- The definition of the instance is fixed by the key of a request: the request supplies only keys of
  members (`Ctx.Intake`), whose path has a site, and a sited instance (`MS`, `RegionL`) has the
  definition of that site (`def_eq_of_keyOf`).

So `atOf k` may be the read of any run at the key `k` (`exists_atOf`), and every run's objects are
in `Sreq` (`givenOg_sub_sreq`). -/

@[expose] public section

namespace Lemma.Link.QueryClose

open Classical
open Lemma.Ir Lemma.Link Lemma.Link.RoomCount Lemma.Link.QueryAStep

/-! ## The raises of a frame depend on its subject only -/

theorem raise_congr {c : Ctx} {Φ Φ' : Frame} (h : c.subject Φ = c.subject Φ') :
    c.raise Φ = c.raise Φ' := by
  funext r
  simp only [Ctx.raise, h]

theorem primOut_congr {c : Ctx} {Φ Φ' : Frame} (h : c.subject Φ = c.subject Φ') :
    primOut c Φ = primOut c Φ' := by
  funext op vs
  simp only [primOut, raise_congr h]

theorem suppliedOut_congr {c : Ctx} {Φ Φ' : Frame} (h : c.subject Φ = c.subject Φ') :
    suppliedOut c Φ = suppliedOut c Φ' := by
  funext names n exps dim vs
  simp only [suppliedOut, symbolicAmount, raise_congr h]

/-! ## Reading a supplied value depends on the definition and the path of the instance -/

/-- **A reading of a supplied value carries over** to a frame of the same subject and an instance of
the same definition and path. -/
theorem readsSup_tr {c : Ctx} {M : Memo} {Φ Φ' : Frame} {i i' : Instance} {l : Nat} {Tm : Ty}
    (hs : c.subject Φ = c.subject Φ') (hd : i.definition = i'.definition) (hp : i.path = i'.path)
    {T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rs o) : ReadsSup c M Φ' i' l Tm T rv rs o := by
  have hr := raise_congr hs
  have hpo := primOut_congr hs
  have hso := suppliedOut_congr hs
  refine ReadsSup.rec (c := c) (M := M)
    (motive_1 := fun T rv rs o _ => ReadsSup c M Φ' i' l Tm T rv rs o)
    (motive_2 := fun e xs rs os _ => ReadsItems c M Φ' i' l Tm e xs rs os) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ h
  · intro T rv hsh
    rw [hr]
    exact .wrong (by rw [← hd]; exact hsh)
  · intro b
    exact .bool
  · intro q hq
    exact .num hq
  · intro s hsh
    exact .text (by rw [← hd]; exact hsh)
  · intro M' n fs os osS rj o hsh hj hg ho
    rw [hr] at hj
    rw [hso] at ho
    exact .amount (by rw [← hd]; exact hsh) hj hg ho
  · intro n u o hsh ho
    rw [hpo] at ho
    exact .ratio (by rw [← hd]; exact hsh) ho
  · intro r a b ra rb oa ob o hsh _ _ ho iha ihb
    exact .range (by rw [← hd]; exact hsh) iha ihb ho
  · intro e items rs os o hsh _ ho ih
    exact .list (by rw [← hd]; exact hsh) ih ho
  · intro S dd n hS
    rw [hp]
    exact .rowsInst hS
  · intro dd n
    rw [hp]
    exact .rowsRow
  · intro e
    exact .nil
  · intro e x rest rs rr o os _ _ ih1 ih2
    exact .cons ih1 ih2

/-- The subject of the frame of a member depends on the instance only through its definition and
its path. -/
theorem subject_frame {c : Ctx} {i i' : Instance} (l : Nat) (hd : i.definition = i'.definition)
    (hp : i.path = i'.path) : c.subject (i.frame l) = c.subject (i'.frame l) := by
  simp only [Ctx.subject, Ctx.about, Frame.enclosing, Frame.operators, Frame.positions,
    Frame.bound, Frame.owner, Frame.instance, Instance.frame, hd, hp]

/-- **The outcome of reading a supplied value at the frame of a member** depends on the instance
only through its definition and its path. -/
theorem readOut_tr {c : Ctx} {M : Memo} {i i' : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    (hd : i.definition = i'.definition) (hp : i.path = i'.path) :
    readOut c M (i.frame l) l Tm T rv = readOut c M (i'.frame l) l Tm T rv := by
  have hs := subject_frame (c := c) l hd hp
  have hA : M.Agree M := fun π a b ha hb => Option.some.inj (ha.symm.trans hb)
  unfold readOut
  by_cases h1 : ∃ rs o, ReadsSup c M (i.frame l) (i.frame l).instance l Tm T rv rs o
  · have h2 : ∃ rs o, ReadsSup c M (i'.frame l) (i'.frame l).instance l Tm T rv rs o := by
      obtain ⟨rs, o, h⟩ := h1
      exact ⟨rs, o, readsSup_tr hs hd hp h⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
    exact congrArg some (ReadsSup.det hA (readsSup_tr hs hd hp h1.choose_spec.choose_spec)
      h2.choose_spec.choose_spec).2
  · have h2 : ¬ ∃ rs o, ReadsSup c M (i'.frame l) (i'.frame l).instance l Tm T rv rs o := by
      rintro ⟨rs, o, h⟩
      exact h1 ⟨rs, o, readsSup_tr hs.symm hd.symm hp.symm h⟩
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

mutual

/-- **The objects of a value read at two places that read alike** are the same. -/
theorem supObjs_congr {c : Ctx} {M : Memo} {a b : ReadAt}
    (hR : ∀ T rv, readOut c M a.frame a.label a.ty T rv = readOut c M b.frame b.label b.ty T rv)
    (hD : a.rowDef c = b.rowDef c) (hs : c.subject a.frame = c.subject b.frame) (T : Ty) (key : Key) :
    ∀ rv : ReqVal, supObjs c M a T key rv = supObjs c M b T key rv
  | .bool _ => rfl
  | .num _ => rfl
  | .text _ => rfl
  | .amount n fs => by
    have eq : outObjs c a.frame = outObjs c b.frame := by
      funext o
      cases o with
      | val => rfl
      | violation ss _ =>
        cases ss with
        | nil => rfl
        | cons s tail => cases tail <;> simp [outObjs,raiseObjs,hs]
    simp only [supObjs,hR,eq]
  | .ratio _ _ => rfl
  | .range x y => by
    simp only [supObjs, supObjs_congr hR hD hs (endTy T) key x, supObjs_congr hR hD hs (endTy T) key y,
      hR]
  | .list items => by simp only [supObjs, supObjsL_congr hR hD hs (itemTy T) key items, hR]
  | .rows n => by simp only [supObjs, hD]

theorem supObjsL_congr {c : Ctx} {M : Memo} {a b : ReadAt}
    (hR : ∀ T rv, readOut c M a.frame a.label a.ty T rv = readOut c M b.frame b.label b.ty T rv)
    (hD : a.rowDef c = b.rowDef c) (hs : c.subject a.frame = c.subject b.frame) (T : Ty) (key : Key) :
    ∀ items : List ReqVal, supObjsL c M a T key items = supObjsL c M b T key items
  | [] => rfl
  | x :: xs => by
    simp only [supObjsL, supObjs_congr hR hD hs T key x, supObjsL_congr hR hD hs T key xs]

end

/-- **The objects of reading the value at a key at the frame of a member** depend on the instance
only through its definition and its path. -/
theorem reqObjs_inst {c : Ctx} {M : Memo} {i i' : Instance} (l : Nat) (ty : Ty) (key : Key)
    (hd : i.definition = i'.definition) (hp : i.path = i'.path) :
    reqObjs c M ⟨i.frame l, l, ty⟩ key = reqObjs c M ⟨i'.frame l, l, ty⟩ key := by
  have hR : ∀ T rv, readOut c M (i.frame l) l ty T rv = readOut c M (i'.frame l) l ty T rv :=
    fun _ _ => readOut_tr hd hp
  have hD : ReadAt.rowDef c ⟨i.frame l, l, ty⟩ = ReadAt.rowDef c ⟨i'.frame l, l, ty⟩ := by
    simp only [ReadAt.rowDef, Instance.frame, Frame.instance, hd]
  unfold reqObjs
  cases c.req key with
  | none => rfl
  | some rv =>
    simp only
    rw [supObjs_congr (a := ⟨i.frame l, l, ty⟩) (b := ⟨i'.frame l, l, ty⟩) hR hD (subject_frame l hd hp)]

/-! ## The `given` places of a key -/

/-- **`π` reads the value at the key `k` where `a` says**: a free `given` of a member, at the key of
the member in its instance (`GrowObjs.given`). -/
def GivenAt (P : Program) (π : Place) (k : Key) (a : ReadAt) : Prop :=
  ∃ (l : Nat) (fb : Option Expr) (m : MemberDecl), π.expr = .given l fb ∧
    π.frame.instance.argument l = none ∧
    (P.definitions[π.frame.instance.definition]?).bind (·.member l) = some m ∧
    π.frame.instance.path ++ [.label l] = k ∧ a = ⟨π.frame, l, m.ty⟩

/-- The objects of a `given` that reads at `a`. -/
theorem givenOg_of_givenAt {w : World} {π : Place} {k : Key} {a : ReadAt}
    (h : GivenAt w.ctx.prog π k a) : givenOg w π = reqObjs w.ctx (QuerySearch.worldMemo w) a k := by
  obtain ⟨l, fb, m, he, hb, hm, rfl, rfl⟩ := h
  obtain ⟨Φ, e⟩ := π
  simp only at he
  subst he
  simp only [givenOg, GrowObjs.given, hb, hm]

/-- A place with objects of a `given` reads at some key. -/
theorem givenAt_of_mem {w : World} {π : Place} {x : RoomLedger.SObj} (hx : x ∈ givenOg w π) :
    ∃ k a, GivenAt w.ctx.prog π k a := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | given l fb =>
    cases hb : Φ.instance.argument l with
    | some t => simp [givenOg, GrowObjs.given, hb] at hx
    | none =>
      cases hm : (w.ctx.prog.definitions[Φ.instance.definition]?).bind (·.member l) with
      | none => simp [givenOg, GrowObjs.given, hb, hm] at hx
      | some m => exact ⟨_, _, l, fb, m, rfl, hb, hm, rfl, rfl⟩
  | _ => simp [givenOg, GrowObjs.given] at hx

/-- **The definition of a sited instance is fixed by a key of a member below it**: the path of a
key of a member has a site (`KeyOf`), and a sited instance (`MS`) has the definition of the site of
every key its path matches. -/
theorem def_eq_of_keyOf {w : World} {i i' : Instance} (hp : i.path = i'.path)
    (hMS : Ren.MS w.ctx.evidence i.definition i.path)
    (hMS' : Ren.MS w.ctx.evidence i'.definition i'.path) {l : Nat}
    (hk : w.ctx.evidence.KeyOf w.ctx.prog (i.path ++ [.label l])) :
    i.definition = i'.definition := by
  obtain ⟨p, l', d, D, m, he, hs, -⟩ := hk
  obtain ⟨rfl, -⟩ := List.append_inj' he rfl
  have h0 : Segment.position 0 ∉ i.path := OutcomeChain.site_noZero (((Ctx.sitesRight w.ctx) _ d).mp hs)
  have hm : Key.Matches i.path i.path := Key.matches_self h0
  have e1 : d = i.definition := hMS i.path hm d hs
  have e2 : d = i'.definition := hMS' i.path (hp ▸ hm) d hs
  exact e1.symm.trans e2

/-- **The frame of a good `given` is the frame of its member in its instance.** -/
theorem good_given_frame {w : World} {A : Annotations} {L : Limits} (hSw : Setup w.ctx A L)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (hg : GoodP w A ⟨Φ, .given l fb⟩) :
    Φ = Φ.instance.frame l := by
  obtain ⟨⟨r, l', d, Γ, ns, ops, a, hd, hocc, -, hm⟩, -⟩ := hg
  exact RankFamC.given_frame hSw.structural ⟨r, l', d, Γ, ns, ops, a, hd, hocc, hm⟩

/-- **Two good, sited `given` places that read at one key of the request read alike**: their frames
are the frames of their members (`good_given_frame`), their instances have the path of the key and
the definition of its site (`def_eq_of_keyOf`), so the objects agree (`reqObjs_inst`). -/
theorem reqObjs_givenAt {w : World} {A : Annotations} {L : Limits} (hSw : Setup w.ctx A L)
    (hkey : ∀ k, w.ctx.req k ≠ none → w.ctx.evidence.KeyOf w.ctx.prog k) {π π' : Place} {k : Key}
    {a a' : ReadAt} (hg : GoodP w A π) (hg' : GoodP w A π')
    (hF : Ren.MS w.ctx.evidence π.frame.instance.definition π.frame.instance.path)
    (hF' : Ren.MS w.ctx.evidence π'.frame.instance.definition π'.frame.instance.path)
    (h : GivenAt w.ctx.prog π k a) (h' : GivenAt w.ctx.prog π' k a') (M : Memo) :
    reqObjs w.ctx M a k = reqObjs w.ctx M a' k := by
  obtain ⟨l, fb, m, he, -, hm, hk, rfl⟩ := h
  obtain ⟨l', fb', m', he', -, hm', hk', rfl⟩ := h'
  obtain ⟨Φ, e⟩ := π
  obtain ⟨Φ', e'⟩ := π'
  simp only at he he' hk hk' hm hm' hF hF' ⊢
  subst he he'
  obtain ⟨hp, hl⟩ := List.append_inj' (hk.trans hk'.symm) rfl
  simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
  subst hl
  cases hr : w.ctx.req k with
  | none => simp [reqObjs, hr]
  | some rv =>
    have hK := hkey k (by rw [hr]; simp)
    rw [← hk] at hK
    have hd := def_eq_of_keyOf hp hF hF' hK
    rw [hd, hm'] at hm
    cases hm
    rw [good_given_frame hSw hg, good_given_frame hSw hg']
    exact reqObjs_inst l m.ty k hd hp

/-! ## The objects of the `given`s of the runs are in `Sreq` -/

/-- **A choice of where `Sreq` reads each key**: the read of some place of `S` at the key, when one
reads there. -/
theorem exists_atOf (P : Program) (S : Finset Place) :
    ∃ atOf : Key → ReadAt, ∀ π ∈ S, ∀ k a, GivenAt P π k a → ∃ π' ∈ S, GivenAt P π' k (atOf k) := by
  refine ⟨fun k => if h : ∃ π' ∈ S, ∃ a, GivenAt P π' k a then h.choose_spec.2.choose
    else ⟨.mk (.mk 0 [] []) [] none, 0, .elem .boolean⟩, ?_⟩
  intro π hπ k a ha
  have h : ∃ π' ∈ S, ∃ a, GivenAt P π' k a := ⟨π, hπ, a, ha⟩
  refine ⟨h.choose, h.choose_spec.1, ?_⟩
  dsimp only
  split
  · exact h.choose_spec.2.choose_spec
  · contradiction

/-- **The objects of the `given` of every place of `S` are objects of the request** (`Sreq` at the
world's memo), when the places of `S` are good and sited, `atOf` reads every key at a place of `S`
that reads there, and the keys `ks` hold every key of the request. -/
theorem givenOg_sub_sreq {w : World} {A : Annotations} {L : Limits} (hSw : Setup w.ctx A L)
    (hkey : ∀ k, w.ctx.req k ≠ none → w.ctx.evidence.KeyOf w.ctx.prog k) {S : Finset Place}
    (hS : ∀ π ∈ S, GoodP w A π ∧
      Ren.MS w.ctx.evidence π.frame.instance.definition π.frame.instance.path)
    {atOf : Key → ReadAt}
    (hat : ∀ π ∈ S, ∀ k a, GivenAt w.ctx.prog π k a → ∃ π' ∈ S, GivenAt w.ctx.prog π' k (atOf k))
    {ks : List Key} (hks : ∀ k, w.ctx.req k ≠ none → k ∈ ks) :
    ∀ π ∈ S, ∀ x ∈ givenOg w π, x ∈ Sreq w.ctx (QuerySearch.worldMemo w) atOf ks := by
  intro π hπ x hx
  obtain ⟨k, a, ha⟩ := givenAt_of_mem hx
  rw [givenOg_of_givenAt ha] at hx
  obtain ⟨π', hπ', ha'⟩ := hat π hπ k a ha
  have hr : w.ctx.req k ≠ none := by
    intro hr
    simp [reqObjs, hr] at hx
  rw [reqObjs_givenAt hSw hkey (hS π hπ).1 (hS π' hπ').1 (hS π hπ).2 (hS π' hπ').2 ha ha'] at hx
  exact List.mem_flatMap.mpr ⟨k, hks k hr, hx⟩

/-- **The places of the table of `query` are good and sited** (`ids_cw_widening`, the check `CW`
holds `RegionL`, whose instances are `MS`). -/
theorem ids_good_ms {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {ch : Key → Key} {rec : Place → ARec → Prop} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) (hch : Demand.ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {π : Place}
    (h : Ids .query (c.widening A L) ch e.place rec π) :
    GoodP (c.widening A L) A π ∧ Ren.MS (c.widening A L).ctx.evidence π.frame.instance.definition
      π.frame.instance.path := by
  obtain ⟨hg, hF⟩ := ids_cw_widening hS hT he hch hrep h
  exact ⟨hg, (FrameHold.HoldI.holds (FrameHold.HoldF.instance' hF)).2.1⟩

end Lemma.Link.QueryClose
