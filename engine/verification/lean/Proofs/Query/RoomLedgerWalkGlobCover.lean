module
public import Proofs.Query.RoomLedgerWalkGlob
public import Proofs.Query.RoomLedgerWalkGlobSizes

/-! The room of the walks, route B, layer 5 (rw-run-2): **the cover premise of the global walks**.

What the ledger needs of a canonical instance `J` of a global walk under the table `T`
(`GlobInstCover`): the objects `global_children` interns at it are of the universe or charged
against the table (`instObjs`: its size frame, the frame and key of each application, the frame and
key of each member list), and the places it gives ids are places of the universe (`GlobPlace`: the
size places of its units, the place of each application, the place of each list of rows read). It
follows from `globObjs ⊆ U.robj T` (rd-run-22) and the places of `GlobPlace` in `U.places`
(`globInstCover_of`), so the ledger's universe sets `U.robj T ⊇ globObjs w A (CI T) (Xr T) pb`
(`RObjs`, counted by `Hglob`, `globObjs_card_le_walk`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Aeneas Aeneas.Std
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Link.RoomLedger
  Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits}

/-- **An application the evidence has is named in `appNames`**: its occurrence is outside bodies in
a root of its definition. -/
theorem mem_appNames (E : Env w A L) {d n : Nat} {o : Option Nat} {e : Expr}
    (h : w.ctx.evidence.application d n = some (o, e)) : n ∈ appNames w.ctx.prog A d := by
  obtain ⟨f, args, rfl⟩ := evidence_apply h
  have hat : w.ctx.prog.ApplicationAt A d n o (.apply f n args) := by
    have : w.ctx.prog.application w.ctx.ann d n = some (o, .apply f n args) := h
    rw [E.ann] at this
    exact Program.application_at E.shaped this
  obtain ⟨D, hD, ro, hro, -, o', ho', -, he, -⟩ := hat
  unfold appNames
  rw [hD]
  refine List.mem_map.mpr ⟨o', List.mem_filter.mpr ⟨?_, by rw [he]⟩, by rw [he]; rfl⟩
  exact List.mem_flatMap.mpr ⟨ro.2, List.mem_map.mpr ⟨ro, hro, rfl⟩, ho'⟩

/-- A member of a definition has its label in `memLabels`. -/
theorem mem_memLabels {d l : Nat} {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[d]? = some D) (hm : D.member l = some m) :
    l ∈ memLabels w.ctx.prog d := by
  unfold memLabels
  rw [hD]
  have hmem := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  exact List.mem_map.mpr ⟨m, hmem, hlab⟩

/-- **The places a global walk gives ids at a canonical instance `J`**: the size places of the
units at its site, the place of each application, the place of each list of rows read. -/
inductive GlobPlace (w : World) (units : List (Usize × Usize × Usize)) (J : Instance) :
    Place → Prop where
  | size {sd : Usize} {ρ : Place} (hs : w.ctx.evidence.site (zeroToOne J.path) = some sd.val)
      (h : SiteSize J sd units ρ) : GlobPlace w units J ρ
  | app {n : Nat} {l : Option Nat} {e : Expr}
      (h : w.ctx.evidence.application J.definition n = some (l, e)) :
      GlobPlace w units J ⟨J.frameOf l, e⟩
  | rows {l : Nat} {D : Definition} {m : MemberDecl}
      (hD : w.ctx.prog.definitions[J.definition]? = some D) (hm : D.member l = some m)
      (hr : w.RowsRead J l m) : GlobPlace w units J ⟨J.frame l, m.expr⟩

/-- **What the ledger needs of a canonical instance `J` of a global walk** under the table `T`: its
sizes (`SizeCover`), every application (`AppCover`) and every member list (`RowsCover`) covered. -/
def GlobInstCover (U : Univ) (T : List Key) (w : World) (units : List (Usize × Usize × Usize))
    (J : Instance) : Prop :=
  (∀ sd : Usize, w.ctx.evidence.site (zeroToOne J.path) = some sd.val →
    SizeCover U T J sd units) ∧
  (∀ n, AppCover U w T J n) ∧
  ∀ l D m, w.ctx.prog.definitions[J.definition]? = some D → D.member l = some m →
    RowsCover U w T J l

/-- The walk only interns sizes of units at this site, applications that lead to a
unit, and members whose rows it walks. The tour supplies the corresponding read or demand. -/
def GlobInstCoverAt (U : Univ) (T : List Key) (w : World) (units : List (Usize × Usize × Usize))
    (J : Instance) (reads : Place → Prop) : Prop :=
  (∀ sd : Usize, w.ctx.evidence.site (zeroToOne J.path) = some sd.val →
    (∀ π, SiteSize J sd units π → reads π) → SizeCover U T J sd units) ∧
  (∀ n, (∀ π, AppPlace w J n π → reads π) → AppCover U w T J n) ∧
  ∀ l D m, w.ctx.prog.definitions[J.definition]? = some D → D.member l = some m →
    (∀ π, RowDem w J l π → reads π) → RowsCover U w T J l

/-- The non-ID costs shared by global walks and exact class walks. -/
theorem instObjs_app (E : Env w A L) {J : Instance} {n l e}
    (he : w.ctx.evidence.application J.definition n = some (l,e)) :
    SObj.frame (J.frameOf l) ∈ instObjs w A J ∧
      SObj.key (J.path ++ [.application n]) ∈ instObjs w A J := by
  have hn := mem_appNames E he
  have hf : SObj.frame (J.frameOf l) ∈ appFrames w J n := by
    unfold appFrames
    rw [he]
    simp
  constructor
  · unfold instObjs
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n, List.mem_toFinset.mpr hn, ?_⟩)
    exact Finset.mem_insert_of_mem hf
  · unfold instObjs
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n, List.mem_toFinset.mpr hn,
      Finset.mem_insert_self _ _⟩)

theorem instObjs_row {J : Instance} {l D m}
    (hD : w.ctx.prog.definitions[J.definition]? = some D) (hm : D.member l = some m) :
    SObj.frame (J.frame l) ∈ instObjs w A J := by
  unfold instObjs
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨l, List.mem_toFinset.mpr (mem_memLabels hD hm), by simp⟩))

/-- **The cover of a canonical instance from the universe**: the objects of the global walks
charged against the table `T` (`U.robj T`, rd-run-22) and its places in `U.places`. -/
theorem globInstCoverAt_of (E : Env w A L) {U : Univ} {T : List Key} {CI : Finset Instance}
    {X : Finset Key} {pb : Key → Nat} (hG : globObjs w A CI X pb ⊆ U.robj T)
    {units : List (Usize × Usize × Usize)} {J : Instance} (hJ : J ∈ CI)
    {reads : Place → Prop} (hP : ∀ π, GlobPlace w units J π → reads π → π ∈ U.places) :
    GlobInstCoverAt U T w units J reads := by
  have hI : ∀ o ∈ instObjs w A J, o ∈ U.obj ∨ o ∈ U.robj T := fun o ho =>
    .inr (hG (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, hJ, ho⟩)))
  refine ⟨fun sd hs read => ⟨hI _ ?_, fun ρ hρ => hP ρ (.size hs hρ) (read ρ hρ)⟩,
    fun n read l e he => ?_,
    fun l D m hD hm read => ⟨fun _ => hI _ ?_, fun D' m' hD' hm' hr => ?_⟩⟩
  · unfold instObjs
    simp
  · obtain ⟨frame,key⟩ := instObjs_app E (J := J) he
    exact ⟨hI _ frame, hP _ (.app he) (read _ ⟨l, e, he, rfl⟩), hI _ key⟩
  · unfold instObjs
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨l, List.mem_toFinset.mpr (mem_memLabels hD hm), by simp⟩))
  · refine ⟨hI _ ?_, hP _ (.rows hD' hm' hr) (read _ ⟨D', m', hD', hm', hr, .inl rfl⟩)⟩
    exact instObjs_row hD' hm'

/-- The unrestricted cover follows when every candidate place is in the universe. -/
theorem globInstCover_of (E : Env w A L) {U : Univ} {T : List Key} {CI : Finset Instance}
    {X : Finset Key} {pb : Key → Nat} (hG : globObjs w A CI X pb ⊆ U.robj T)
    {units : List (Usize × Usize × Usize)} {J : Instance} (hJ : J ∈ CI)
    (hP : ∀ π, GlobPlace w units J π → π ∈ U.places) :
    GlobInstCover U T w units J := by
  obtain ⟨sz, app, row⟩ := globInstCoverAt_of E hG hJ (reads := fun _ => True)
    (fun π hp _ => hP π hp)
  exact ⟨fun sd hs => sz sd hs (fun _ _ => trivial), fun n => app n (fun _ _ => trivial),
    fun l D m hD hm => row l D m hD hm (fun _ _ => trivial)⟩

end Lemma.Link.RoomCount
