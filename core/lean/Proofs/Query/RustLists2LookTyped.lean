module

public import Proofs.Query.RustLists2LookRoom
public import Proofs.Query.RustLists2KeyedTyped
public import Proofs.Query.RustSearchRule
public import Proofs.Query.RustAStep
public import Proofs.Machine.TypedFacts

/-! Part C8 of goal 5, runs 8 and 9: **`hTab` of `lookupPost_of_room`** from the world (`TS.Hyp`) and a
good `lookup` place: a value of the table place, given and with no `present` source, is a table
without repeated keys. The place of the table is typed at a table type (the typing of `lookup`), and
its value, pinned, is typed (`pinned_typed`): a typed value of a table type is a table of distinct
rows (`ValTyW.keyed`).

Run 9: the costs of the search of `lookup` from the world (`lookupMapPrem_of`: `HasExpr`,
`SideCost`, the reads `lookupCr`, the cost `lookupCost`, `Lim`, `Hb`, `Sz`), its rooms reduced to
`LookupRoom`; and the error post `LookupErrPost` (`lookupErrPost_of_good`, `lookupPosts_of_good`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS
open Lemma.Ir.QueryDepthW.Family

section Typed

variable {w : World} {A : Annotations} {L : Limits}

/-- **`hTab`** at a good `lookup` place. -/
theorem lookupTab_of (H : Hyp w A L) {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    (hg : GoodP w A ⟨Φ, .lookup t ks⟩) {gv : List Place} (hgp : ∀ ρ ∈ gv, GoodP w A ρ) :
    ¬ MayBePresent w ⟨Φ, t⟩ → (⟨Φ, t⟩ : Place) ∈ gv → ∀ v, MayOut w ⟨Φ, t⟩ (.val v) →
      ∃ rows, v = .keyed rows ∧ Distinct rows := by
  intro hnp hin v hm
  obtain ⟨d, Γ, ns, a, hP⟩ := good_placeTyW hg
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1 (by simp [Expr.IsSizeOf])
  obtain ⟨s, ps, hts⟩ := Lists.typed_lookup_table hT t ks rfl
  obtain ⟨pa, hpa⟩ := occ_part H hP.1 (p := t) rfl (by simp [Expr.IsGiven])
    (by simp [Expr.parts])
  have hv := pinned_typed H _ (hgp _ hin) v hm hnp d Γ ns pa ⟨hpa, hP.2⟩ _ hts
  cases hv with
  | keyed _ hd _ _ _ => exact ⟨_, rfl, hd⟩

end Typed

end Lemma.Link.QueryLists

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS
open Lemma.Ir.QueryDepthW.Family Lemma.Ir.AbsStep Lemma.Link.QueryAStep Lemma.Link.QuerySearch

section Cost

variable {w : World} {A : Annotations} {L : Limits}

/-- The typing of `lookup`: its table typed at a table type whose key parts are as many as the
keys. -/
theorem typed_lookup_len {P : Program} {Γ : Scope} {x : Expr} {T : Ty} (h : Typed P Γ x T) :
    ∀ t ks, x = .lookup t ks → ∃ s ps, Typed P Γ t (.keyed s ps) ∧ ks.length = ps.length := by
  induction h with
  | sub _ _ _ ih => exact ih
  | lookup ht hl _ _ =>
    intro t ks hx
    cases hx
    exact ⟨_, _, ht, hl⟩
  | _ => intro t ks hx; cases hx

/-- **The keys of a good `lookup` place are at most `largest` (`2^20`)**: as many as the key
parts of its table type (`Typed.lookup`), which are those of the key of a definition
(`KeyParts`, `Ty.WF` by `typed_wf`), at most `largest` (`defKey_len_largest`). -/
theorem lookup_keys_le (H : Hyp w A L) {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    (hg : GoodP w A ⟨Φ, .lookup t ks⟩) : ks.length ≤ 2 ^ 20 := by
  obtain ⟨d, Γ, ns, a, hP⟩ := good_placeTyW hg
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1 (by simp [Expr.IsSizeOf])
  obtain ⟨s, ps, hts, hl⟩ := typed_lookup_len hT t ks rfl
  obtain ⟨⟨d0, hd0⟩, hkp⟩ := (typed_wf H hP hts).1
  obtain ⟨D, hD, -, hps⟩ := hkp d0 hd0
  unfold Definition.keyParts at hps
  rw [hl, FKeyed.mapM_length hps]
  exact defKey_len_largest H.setup hD

/-- A good `lookup` place is an expression of the program (`occ_hasExpr`). -/
theorem lookup_hasExpr {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    (hg : GoodP w A ⟨Φ, .lookup t ks⟩) : w.ctx.prog.HasExpr (.lookup t ks) := by
  obtain ⟨d, Γ, ns, a, hP⟩ := good_placeTyW hg
  exact (Lemma.Machine.occ_hasExpr hP.1).resolve_right (by rintro ⟨m, u, h⟩; cases h)

end Cost

/-- What a `lookup` gives is an instance or a violation: no list. -/
theorem lookup_listLen {c : Ctx} {Φ : Ir.Frame} {os : List Outcome} {o : Outcome}
    (h : strict os (lookupOut c Φ) = some o) : o.listLen = 0 := by
  unfold strict at h
  split at h
  · obtain ⟨vs, -, hv⟩ := Option.bind_eq_some_iff.mp h
    unfold lookupOut at hv
    split at hv
    · obtain ⟨ks', -, rfl⟩ := Option.map_eq_some_iff.mp hv
      split <;> rfl
    · cases hv
  · unfold Outcome.combined violationOf at h
    split at h
    · cases h
    · cases h; rfl

open Classical in
/-- A step of `lookup` reads the table and the keys, and gives no list. -/
theorem lookup_step_reads {c : Ctx} {M : Memo} {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    {rs : List Place} {o : Outcome} (hs : Step c M ⟨Φ, .lookup t ks⟩ rs o) :
    rs.length = ks.length + 1 ∧ rs.dedup.length ≤ ks.length + 1 ∧ o.listLen = 0 := by
  obtain ⟨rfl, os, -, ho⟩ := (lookup_step_iff M rs o).mp hs
  have hl : (lookupPs Φ t ks).length = ks.length + 1 := by simp [lookupPs]
  exact ⟨hl, hl ▸ (List.dedup_sublist _).length_le, lookup_listLen ho⟩

open Classical in
/-- **`SideCost` of `lookup`** with at most `2^20` keys: it reads at most `2^20 + 1` places and
gives no list. -/
theorem lookup_sideCost {c : Ctx} {M : Memo} {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    (hks : ks.length ≤ 2 ^ 20) : TS.SideCost c M ⟨Φ, .lookup t ks⟩ := by
  intro rs o hs
  obtain ⟨-, h1, h2⟩ := lookup_step_reads hs
  have : longest = 33554431 := rfl
  omega

/-- The bound on the reads of a done leaf of the search of `lookup`: the table and the keys. -/
abbrev lookupCr (ks : List Expr) : Nat := ks.length + 1

/-- The bound on the cells one step of `lookup` adds (`hCost` of `NodeOk`): `16 + 4` per read. -/
abbrev lookupCost (ks : List Expr) : Nat := 4 * ks.length + 20

/-- The loop of the search of `lookup`: `searchEnv` with `lookupCr` and `lookupCost`, and at most
one witness per branch (`lookup_witBound`: the search runs only behind `LookGate`, where every place
it opens a frame at is given, not `Top`, so pinned in a query world). -/
noncomputable abbrev lookupEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (w : World)
    (R : Place → ARec) (gv : List Place) (Φ : Ir.Frame) (t : Expr) (ks : List Expr) : LoopEnv :=
  { searchEnv ctx heap w R gv ⟨Φ, .lookup t ks⟩ (lookupCr ks) (lookupCost ks) with B := 1 }

theorem treeSize_one : ∀ h, treeSize 1 h = h + 1
  | 0 => rfl
  | h + 1 => by simp only [treeSize, treeSize_one h, Nat.one_mul]; omega

/-- **The full tree of the search of `lookup`** (one witness per branch): one node per place
given, and the root. The tree it searches has at most as many (`LoopEnv.T_le_TB`). -/
theorem lookupEnv_TB (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (w : World)
    (R : Place → ARec) (gv : List Place) (Φ : Ir.Frame) (t : Expr) (ks : List Expr) :
    (lookupEnv ctx heap w R gv Φ t ks).TB = gv.length + 1 :=
  treeSize_one _

/-- The witnesses (mode `Pass`) of an exact record of a place not `Top` with at most one outcome,
each value of its parts once: at most one. -/
theorem witnesses_le_one {ρ : Place} {a : ARec} (hA : ARec.Rep w ρ a)
    (hnd : a.rep.parts.lists.Nodup ∧ a.rep.parts.insts.Nodup ∧ a.rep.parts.other.Nodup)
    (hpin : ∀ o o', MayOut w ρ o → MayOut w ρ o' → o = o') (hnt : a.rep.isTop = false) (c : Ctx) :
    (witnesses c ρ a.rep .pass).length ≤ 1 := by
  have hv := valuesR_len_le_one hA hnd hpin
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · rw [hr] at hnt; cases hnt
  · simp [witnesses]
  · rw [hr] at hv
    have hlen : (partOuts p).length = (ARep.plain f p).valuesR.length := by
      simp only [partOuts, ARep.valuesR, List.length_append, List.length_map]
    cases f with
    | false => simp only [witnesses, Bool.false_eq_true, ↓reduceIte, List.nil_append]; omega
    | true =>
      obtain ⟨o, ho, hno⟩ := ((hA.plain true p hr).2).mpr rfl
      have h0 : (ARep.plain true p).valuesR = [] := by
        cases hvr : (ARep.plain true p).valuesR with
        | nil => rfl
        | cons u us =>
          exfalso
          have hu : u ∈ a.rep.values := by
            rw [← ARep.mem_valuesR, hr, hvr]; exact List.mem_cons_self
          have hm := (rep_values hA hnt u).mp hu
          exact hno u (hpin _ _ ho hm)
      rw [h0, List.length_nil] at hlen
      simp only [witnesses, ↓reduceIte, List.length_append, List.length_singleton, hlen]
      omega

open Classical in
/-- **A branch of the search of `lookup` behind `LookGate`** is at a place given and not `Top`:
a node needs the first place of the step it has not, and has every earlier one; the place of the
gate with no outcome is before every distinct key place past the gate, and a node with it has a
witness of it (none). -/
theorem lookup_branch_notTop {gv : List Place} {R : Place → ARec} {Φ : Ir.Frame} {t : Expr}
    {ks : List Expr} (hA : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hTot : SearchTotal w.ctx ⟨Φ, .lookup t ks⟩ (SK w.ctx R gv .pass ⟨Φ, .lookup t ks⟩) [])
    (hG : LookGate w gv R Φ t ks) {fs : List LFrame} {q : Place} {ws : List Outcome}
    (hr : Reach (SK w.ctx R gv .pass ⟨Φ, .lookup t ks⟩) fs)
    (hK : SK w.ctx R gv .pass ⟨Φ, .lookup t ks⟩ fs = .branch q ws) :
    q ∈ gv ∧ (R q).rep.isTop = false := by
  obtain ⟨hS, hq, -, -⟩ := kindOf_branch hK
  refine ⟨hq, ?_⟩
  obtain ⟨hWit, -⟩ := node_wit hr
  obtain ⟨M', rs', o', hext, hst, hdb⟩ := hTot fs hr
  have hex : ∃ x : Memo × List Place × Outcome, ExtOf (nodeEntries [] fs) x.1 ∧
      Step w.ctx x.1 ⟨Φ, .lookup t ks⟩ x.2.1 x.2.2 ∧ x.2.2.DimBounded :=
    ⟨(M', rs', o'), hext, hst, hdb⟩
  unfold stepRes at hS
  rw [dite_eq_left hex] at hS
  obtain ⟨-, hst', -⟩ := Classical.choose_spec hex
  have hrs := ((lookup_step_iff _ _ _).mp hst').1
  rw [hrs] at hS
  have hfm : firstMissing (Memo.ofEntries (nodeEntries [] fs)) (lookupPs Φ t ks) = some q := by
    revert hS
    cases firstMissing (Memo.ofEntries (nodeEntries [] fs)) (lookupPs Φ t ks) with
    | none => intro h; cases h
    | some q' => intro h; cases h; rfl
  obtain ⟨-, hqn⟩ := firstMissing_some hfm
  obtain ⟨pre, post, hsplit, hpre⟩ := firstMissing_split hfm
  obtain ⟨-, htt, m, hin, hlast⟩ := hG
  cases pre with
  | nil =>
    simp only [lookupPs, List.nil_append, List.cons.injEq] at hsplit
    rw [← hsplit.1]
    exact htt
  | cons r pre' =>
    simp only [lookupPs, List.cons_append, List.cons.injEq] at hsplit
    obtain ⟨rfl, hks⟩ := hsplit
    obtain ⟨pk, rest', rfl, hpk, hrest⟩ := List.map_eq_append_iff.mp hks
    obtain ⟨e, rest, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp hrest
    have hepk : e ∉ pk := by
      intro h
      have : (⟨Φ, e⟩ : Place) ∈ pre' := hpk ▸ List.mem_map_of_mem h
      exact hpre _ (List.mem_cons_of_mem _ this) hqn
    obtain ⟨X, hX⟩ := lookupKeys_split Φ pk rest hepk
    by_cases hlt : (lookupKeys pk).1.length < m
    · have hqin : (⟨Φ, e⟩ : Place) ∈ ((lookupKeys (pk ++ e :: rest)).1.map
          fun e => (⟨Φ, e⟩ : Place)).take m := by
        refine List.mem_iff_getElem?.mpr ⟨(lookupKeys pk).1.length, ?_⟩
        rw [List.getElem?_take, ite_eq_left hlt, List.getElem?_map, hX,
          List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      exact (hin _ hqin).2
    · exfalso
      push Not at hlt
      rcases hlast with hm | ⟨σ, hσm, hσn⟩
      · rw [hX] at hm
        simp only [List.length_append, List.length_cons] at hm
        omega
      obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hσm
      have hsm : s < m := by
        have := (List.getElem?_eq_some_iff.mp hs).1
        simp only [List.length_take] at this
        omega
      rw [List.getElem?_take, ite_eq_left hsm, List.getElem?_map] at hs
      obtain ⟨eσ, heσ, rfl⟩ := Option.map_eq_some_iff.mp hs
      rw [hX, List.getElem?_append_left (by omega)] at heσ
      have heσpk : eσ ∈ pk := (lookupKeys_mem Φ pk eσ).mp (List.mem_of_getElem? heσ)
      have hσgv := (hin _ hσm).1
      have hσpre : (⟨Φ, eσ⟩ : Place) ∈ pre' := hpk ▸ List.mem_map_of_mem heσpk
      obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp (hpre _ (List.mem_cons_of_mem _ hσpre))
      obtain ⟨x, hx, -⟩ := witness_real (hA _ hσgv) w.ctx .pass (hWit _ hσgv x' hx')
      exact hσn x hx

/-- **At most one witness per branch** of the search of `lookup` behind `LookGate`, in a query
world: the place of a branch is given and not `Top` (`lookup_branch_notTop`), so pinned
(`pinned_of_notTop`), and its exact record has at most one witness (`witnesses_le_one`). -/
theorem lookup_witBound {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {gv : List Place}
    {R : Place → ARec} {Φ : Ir.Frame} {t : Expr} {ks : List Expr} (hW : QWorld w A)
    (hA : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ gv, GoodP w A ρ)
    (hnd : ∀ ρ ∈ gv, (R ρ).rep.parts.lists.Nodup ∧ (R ρ).rep.parts.insts.Nodup ∧
      (R ρ).rep.parts.other.Nodup)
    (hTot : SearchTotal w.ctx ⟨Φ, .lookup t ks⟩ (SK w.ctx R gv .pass ⟨Φ, .lookup t ks⟩) [])
    (hG : LookGate w gv R Φ t ks) : WitBound (lookupEnv ctx heap w R gv Φ t ks) := by
  intro fs q ws hr hK
  have hK' : SK w.ctx R gv .pass ⟨Φ, .lookup t ks⟩ fs = .branch q ws := hK
  obtain ⟨hq, hnt⟩ := lookup_branch_notTop hA hTot hG hr hK'
  obtain ⟨-, -, rfl, -⟩ := kindOf_branch hK'
  exact witnesses_le_one (hA q hq) (hnd q hq) (pinned_of_notTop hW hA hg hq hnt) hnt w.ctx

/-- The cells the search of `lookup` may add: at most `TB` nodes (`gv.length + 1`), each `Cost + 5`. -/
abbrev lookupHb (L : LoopEnv) : Nat := L.TB * (L.Cost + 5)

/-- **The rooms of the search of `lookup`** that neither the state nor the world gives: the heap
and the places `more` with the nodes of the tree of the search (`T`, from the witnesses of the
places given), the places given, and the reps given. Every other field of `LoopRoom`, `hLim`,
`hmore`, `Hb` and `Sz` follows (`lookupLoopRoom`). -/
structure LookupRoom (L : LoopEnv) (heap : eval.heap.Heap)
    (more : alloc.vec.Vec eval.outcome.Place) (rr : eval.query.astep.ReadReps) (gv : List Place) :
    Prop where
  cells : heap.cells.val.length + L.TB * (L.Cost + 5) + 2 ^ 45 ≤ Usize.max
  more : more.val.length + L.TB ≤ Usize.max
  given : gv.length + 2 ≤ Usize.max
  repLen : ∀ x ∈ rr.reps.val, 3 + repLen x ≤ Usize.max

/-- **`LoopRoom` of the search of `lookup`** from `LookupRoom` and the keys at most `2^20`: the
room `Lim` the heap with the cells of the search. -/
theorem lookupLoopRoom {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {w : World}
    {R : Place → ARec} {gv : List Place} {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {rr : eval.query.astep.ReadReps}
    (hks : ks.length ≤ 2 ^ 20) (hW : WitBound (lookupEnv ctx heap w R gv Φ t ks))
    (hR : LookupRoom (lookupEnv ctx heap w R gv Φ t ks) heap more rr gv) :
    LoopRoom (lookupEnv ctx heap w R gv Φ t ks)
      (heap.cells.val.length + lookupHb (lookupEnv ctx heap w R gv Φ t ks)) rr := by
  set L := lookupEnv ctx heap w R gv Φ t ks with hL
  have hc := hR.cells
  have hT1 : 1 ≤ L.T := tsize_pos _ _ _
  have hTB : L.T ≤ L.TB := LoopEnv.T_le_TB hW
  have hCost : L.Cost = 4 * ks.length + 20 := rfl
  have hCr : L.Cr = ks.length + 1 := rfl
  have hTC : L.T * (L.Cost + 5) ≤ L.TB * (L.Cost + 5) := Nat.mul_le_mul_right _ hTB
  have hT : L.T ≤ L.T * (L.Cost + 5) := Nat.le_mul_of_pos_right _ (by omega)
  have hTr : L.T * L.Cr ≤ L.T * (L.Cost + 5) := Nat.mul_le_mul_left _ (by omega)
  have hpool : (L.D + 1) * L.B = gv.length + 1 := by
    have hB : L.B = 1 := rfl
    have hD : L.D = gv.length := rfl
    rw [hB, hD, Nat.mul_one]
  have hgiv := hR.given
  have hD : L.D = gv.length := rfl
  have hfx : L.fixedR = [] := rfl
  exact
    { lim := by
        show heap.cells.val.length + L.T * (L.Cost + 5) ≤ heap.cells.val.length + L.TB * (L.Cost + 5)
        omega
      lim8 := by simp only [lookupHb]; omega
      rep := by omega
      reads := Or.inl (by omega)
      fixed := by rw [hfx, hD]; simpa using hR.given
      repLen := hR.repLen }

open Classical

/-- **`MapPrem` of `lookup`**: the search of `lookup` (mode `Pass`, no fixed entries) over
`lookupEnv` (`searchEnv` with the reads `lookupCr` and the cost `lookupCost`), as `search_part`
builds it for a searched rule: `LoopHyp` from the environment of `abstract_step`, `nodeOk_search`
(`SearchTotal` by `searchTotal_witnesses`, `SearchStep` as `lookup` is no `unique`/`index` and
reads in mode `Pass`). From the world: `HasExpr` (`lookup_hasExpr`), `SideCost`
(`lookup_sideCost`, the keys by `lookup_keys_le`), the costs and the reads (`lookup_step_reads`).
The room `Lim`, `Hb` and `Sz` are those the search needs; left as a premise: `LookupRoom`. -/
theorem lookupMapPrem_of {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame}
    {t : Expr} {ks : List Expr}
    (E : AStepEnv w A LL ctx heap depths limit rr gv R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hgπ : GoodP w A ⟨Φ, .lookup t ks⟩)
    (hR : LookupRoom (lookupEnv ctx heap w R gv Φ t ks) heap more rr gv) :
    LookGate w gv R Φ t ks → MapPrem (lookupEnv ctx heap w R gv Φ t ks)
      (heap.cells.val.length + lookupHb (lookupEnv ctx heap w R gv Φ t ks))
      { ctx, reps := rr, limit } place w A LL ctx.program.exprs.nodes.val heap gv R
      ⟨Φ, .lookup t ks⟩ more (lookupHb (lookupEnv ctx heap w R gv Φ t ks))
      (lookupEnv ctx heap w R gv Φ t ks).T := by
  intro hG
  set L := lookupEnv ctx heap w R gv Φ t ks with hL
  have hks := lookup_keys_le E.H hgπ
  have hRF := qWorld_rowsFixed E.hW
  have hTot : SearchTotal L.c ⟨Φ, .lookup t ks⟩ L.K L.fixedL := by
    rw [loopKF_eq (L := L) rfl]
    exact searchTotal_witnesses E.H hRF E.hA E.hg hgπ lookup_notElement
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ks, rfl⟩)))) (fun h => by cases h)
      (fun _ _ h => by cases h)
  have hst : TS.SearchStep L.m ⟨Φ, .lookup t ks⟩ :=
    ⟨fun le => ⟨by simp, by simp⟩, fun h => by cases h⟩
  have hsup : suppliedCost w.ctx ⟨Φ, .lookup t ks⟩ = 0 := rfl
  have hsh : shapeCost ⟨Φ, .lookup t ks⟩ = 0 := rfl
  have hCost : ∀ fs rs o, Reach L.K fs → L.S (nodeEntries L.fixedL fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost w.ctx ⟨Φ, .lookup t ks⟩ +
        shapeCost ⟨Φ, .lookup t ks⟩ ≤ L.Cost := by
    intro fs rs o _ h
    obtain ⟨M', -, hs, -, -⟩ := stepRes_done h
    obtain ⟨-, h1, h2⟩ := lookup_step_reads hs
    rw [hsup, hsh, h2]
    show _ ≤ 4 * ks.length + 20
    omega
  have hCostN : 16 + suppliedCost w.ctx ⟨Φ, .lookup t ks⟩ + shapeCost ⟨Φ, .lookup t ks⟩ ≤
      L.Cost := by
    rw [hsup, hsh]
    show _ ≤ 4 * ks.length + 20
    omega
  have hCr : ∀ fs rs o, Reach (SK w.ctx R gv .pass ⟨Φ, .lookup t ks⟩) fs →
      SK w.ctx R gv .pass ⟨Φ, .lookup t ks⟩ fs = .leaf (.done rs o) → rs.dedup.length ≤ L.Cr := by
    intro fs rs o hr hk
    obtain ⟨M, -, -, hs, -⟩ := leaf_done_sound hr hk
    exact (List.dedup_sublist rs).length_le.trans (le_of_eq (lookup_step_reads hs).1)
  have hWit : WitBound L := lookup_witBound E.hW E.hA E.hg (fun ρ hρ => by
      obtain ⟨r, -, hr⟩ := forall₂_mem_right E.hrr.2 hρ
      exact repRep_parts_nodup E.hw hr) hTot hG
  have hTB : L.T ≤ L.TB := LoopEnv.T_le_TB hWit
  have hroom := lookupLoopRoom hks hWit hR
  have hLim : heap.cells.val.length + lookupHb L + 2 ^ 45 ≤ Usize.max := hR.cells
  have HL : LoopHyp L (heap.cells.val.length + lookupHb L) ctx.program ctx.annotations ctx.tables
      ctx.request place .Pass rr limit :=
    { nodes := rfl
      wfe := E.hn
      raise := ⟨E.hC.1, E.hWf.1, E.hδ, E.hWf.2.2.2.2⟩
      modeEq := rfl
      values := fun hv => by cases hv
      repsRep := E.hrr
      lim := E.hlimit
      wit := hWit
      reads := hCr
      room := hroom
      node := nodeOk_search (LL := LL) stepAtAll E.H E.hann (L := L) (ctx := ctx) rfl rfl rfl rfl
        hp trivial (fun q h => by cases h) (Or.inl (lookup_hasExpr hgπ)) hTot E.hC E.hWf E.hR E.hδ
        hLim E.hA E.hg hgπ hst (fun _ _ => lookup_sideCost hks) hCost hCostN }
  exact ⟨HL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, E.H, hRF, E.hg, hgπ,
    by have := hR.more; omega, uniform_searchBudget (Nat.mul_le_mul_right _ hTB), le_refl _⟩

/-- **`lookup` in a query world** at a good `lookup` place, its post and the read of its error:
`lookupRead_of_room` with `hTab` by `lookupTab_of` and `MapPrem` by `lookupMapPrem_of`. Left: the
planner's premises (`hroomQ` = `Planned.hroom`, `hcount` = `LookupCount`, `hcells`) and the rooms
of the search (`LookupRoom`). -/
theorem lookupRead_of_good {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame}
    {t : Expr} {ks : List Expr} {N : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gv R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hgπ : GoodP w A ⟨Φ, .lookup t ks⟩)
    (hroomQ : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hcount : LookupCount w.ctx.prog A N w Φ t ks)
    (hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N)
    (hR : LookupRoom (lookupEnv ctx heap w R gv Φ t ks) heap more rr gv) :
    eval.query.astep.lists.lookup ctx heap depths { ctx, reps := rr, limit } place more ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w gv ⟨Φ, .lookup t ks⟩ heap more r ∧
      (∀ q, r.1 = .Err q → r.2.2.2 = more ∧ ∃ σ, PlaceRep ctx.program.exprs.nodes.val r.2.1 q σ ∧
        AStepErrRead w gv ⟨Φ, .lookup t ks⟩ σ) ∧
      (∀ G, (LookGate w gv R Φ t ks → lookupHb (lookupEnv ctx heap w R gv Φ t ks) ≤ G) →
        r.2.1.cells.val.length ≤ heap.cells.val.length + G) ∧
      (∀ q, r.1 = .Err q → ¬ LookupDone gv R Φ t ks) ∧
      (∀ res, r.1 = .Ok res → LookupDone gv R Φ t ks) ⦄ :=
  lookupRead_of_room (lookupEnv ctx heap w R gv Φ t ks) _ E.hn E.hw E.hcs E.hD E.hrr E.hA E.hsz
    hp.1 hp.2 E.hlimit E.hW E.hg (lookupTab_of E.H hgπ E.hg) (by have := hR.cells; omega) hroomQ
    hcount hcells (lookupMapPrem_of E hp hgπ hR)

/-- **`LookupPost`** (C7c's premise of `astep_lookup_spec`) at a good `lookup` place
(`lookupRead_of_good`). -/
theorem lookupPost_of_good {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame}
    {t : Expr} {ks : List Expr} {N : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gv R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hgπ : GoodP w A ⟨Φ, .lookup t ks⟩)
    (hroomQ : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hcount : LookupCount w.ctx.prog A N w Φ t ks)
    (hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N)
    (hR : LookupRoom (lookupEnv ctx heap w R gv Φ t ks) heap more rr gv) :
    LookupPost ctx heap depths limit rr place more w gv ⟨Φ, .lookup t ks⟩ :=
  spec_mono (lookupRead_of_good E hp hgπ hroomQ hcount hcells hR) fun _ h => h.1

/-- **The error of `lookup` as `AStepErrPost`**: `more` unchanged, the place reported read by a step
of `lookup` after places given with outcomes (`AStepErrRead.readIf`), at a place that is no element
and no body operator. -/
theorem lookupErrPost_of_read {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {gv : List Place} {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place}
    {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    {Q : (core.result.Result eval.query.astep.AResult eval.outcome.Place × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place) → Prop}
    (h : eval.query.astep.lists.lookup ctx heap depths { ctx, reps := rr, limit } place more ⦃ r =>
      Q r ∧ ∀ q, r.1 = .Err q → r.2.2.2 = more ∧
        ∃ σ, PlaceRep ctx.program.exprs.nodes.val r.2.1 q σ ∧
          AStepErrRead w gv ⟨Φ, .lookup t ks⟩ σ ⦄) :
    LookupErrPost ctx heap depths limit rr place more w ⟨Φ, .lookup t ks⟩ := by
  unfold LookupErrPost
  refine spec_mono h ?_
  rintro ⟨res, heap', depths', more'⟩ ⟨-, he⟩ q hq
  obtain ⟨hm, σ, hσ, hr⟩ := he q hq
  simp only at hm
  subst hm
  exact errPost_one hσ (Or.inr ⟨lookup_notElement, fun l b h => by simp [Expr.bodyOp?] at h,
    hr.readIf⟩)

/-- **`LookupErrPost`** (C7c's premise of `astep_lookup_spec`) at a good `lookup` place. -/
theorem lookupErrPost_of_good {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame}
    {t : Expr} {ks : List Expr} {N : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gv R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hgπ : GoodP w A ⟨Φ, .lookup t ks⟩)
    (hroomQ : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hcount : LookupCount w.ctx.prog A N w Φ t ks)
    (hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N)
    (hR : LookupRoom (lookupEnv ctx heap w R gv Φ t ks) heap more rr gv) :
    LookupErrPost ctx heap depths limit rr place more w ⟨Φ, .lookup t ks⟩ :=
  lookupErrPost_of_read (spec_mono (lookupRead_of_good E hp hgπ hroomQ hcount hcells hR)
    fun _ h => ⟨h.1, h.2.1⟩)

/-- **`LookupPost` and `LookupErrPost`** (C7c's premises of `astep_lookup_spec`, both at once) at
a good `lookup` place, from the environment of `abstract_step`, the planner's premises (`hroomQ` =
`Planned.hroom`, `hcount` = `LookupCount`, `hcells`) and the rooms of the search (`LookupRoom`). -/
theorem lookupPosts_of_good {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame}
    {t : Expr} {ks : List Expr} {N : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gv R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hgπ : GoodP w A ⟨Φ, .lookup t ks⟩)
    (hroomQ : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hcount : LookupCount w.ctx.prog A N w Φ t ks)
    (hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N)
    (hR : LookupRoom (lookupEnv ctx heap w R gv Φ t ks) heap more rr gv) :
    LookupPost ctx heap depths limit rr place more w gv ⟨Φ, .lookup t ks⟩ ∧
      LookupErrPost ctx heap depths limit rr place more w ⟨Φ, .lookup t ks⟩ :=
  ⟨lookupPost_of_good E hp hgπ hroomQ hcount hcells hR,
    lookupErrPost_of_good E hp hgπ hroomQ hcount hcells hR⟩

/-- Extract the growth of the search and preservation of the continuation
from a lookup read proof, for any valid search charge. -/
theorem lookupGrow_of_read {w : World} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame}
    {t : Expr} {ks : List Expr} {bill : Nat}
    (read :
    eval.query.astep.lists.lookup ctx heap depths { ctx, reps := rr, limit } place more ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w gv ⟨Φ, .lookup t ks⟩ heap more r ∧
      (∀ q, r.1 = .Err q → r.2.2.2 = more ∧ ∃ σ, PlaceRep ctx.program.exprs.nodes.val r.2.1 q σ ∧
        AStepErrRead w gv ⟨Φ, .lookup t ks⟩ σ) ∧
      (∀ G, (LookGate w gv R Φ t ks → bill ≤ G) →
        r.2.1.cells.val.length ≤ heap.cells.val.length + G) ∧
      (∀ q, r.1 = .Err q → ¬ LookupDone gv R Φ t ks) ∧
      (∀ res, r.1 = .Ok res → LookupDone gv R Φ t ks) ⦄) :
    LookupGrow ctx heap depths limit rr place more bill := by
  unfold LookupGrow
  refine spec_mono read ?_
  rintro ⟨res, heap', depths', more'⟩ ⟨hpost, herr, hgrow, -⟩
  refine ⟨hgrow _ (fun _ => le_refl _), ?_⟩
  have hm : more'.val = more.val := by
    cases res with
    | Ok a => exact (hpost.2.2.2.2.2 a rfl).1
    | Err q =>
      have h := (herr q rfl).1
      dsimp only at h
      rw [h]
  show more'.val.length ≤ _
  rw [hm]
  exact Nat.le_add_right _ _

/-- **The growth of `lookup`** at a good `lookup` place (`LookupGrow`): at most
`lookupHb (lookupEnv ..)` new cells (the search; the rows of a table add none, sl-run-12: the value
cell of the instance of a row is a value of the table, `keyed_rows_inst`), and `more` unchanged. -/
theorem lookupGrow_of_good {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame}
    {t : Expr} {ks : List Expr} {N : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gv R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hgπ : GoodP w A ⟨Φ, .lookup t ks⟩)
    (hroomQ : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hcount : LookupCount w.ctx.prog A N w Φ t ks)
    (hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N)
    (hR : LookupRoom (lookupEnv ctx heap w R gv Φ t ks) heap more rr gv) :
    LookupGrow ctx heap depths limit rr place more
      (lookupHb (lookupEnv ctx heap w R gv Φ t ks)) :=
  lookupGrow_of_read (lookupRead_of_good E hp hgπ hroomQ hcount hcells hR)

/-- sl-run-9: **`lookup` ends `Err` exactly when what it looks up is not given** (`LookupDone`). -/
def LookupDet (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (rr : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) (gv : List Place)
    (R : Place → ARec) (Φ : Ir.Frame) (t : Expr) (ks : List Expr) : Prop :=
  eval.query.astep.lists.lookup ctx heap depths { ctx, reps := rr, limit } place more ⦃ r =>
    (∀ q, r.1 = .Err q → ¬ LookupDone gv R Φ t ks) ∧ (∀ res, r.1 = .Ok res → LookupDone gv R Φ t ks) ⦄

/-- **`LookupDet`** at a good `lookup` place. -/
theorem lookupDet_of_good {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame}
    {t : Expr} {ks : List Expr} {N : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gv R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hgπ : GoodP w A ⟨Φ, .lookup t ks⟩)
    (hroomQ : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hcount : LookupCount w.ctx.prog A N w Φ t ks)
    (hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N)
    (hR : LookupRoom (lookupEnv ctx heap w R gv Φ t ks) heap more rr gv) :
    LookupDet ctx heap depths limit rr place more gv R Φ t ks :=
  spec_mono (lookupRead_of_good E hp hgπ hroomQ hcount hcells hR) fun _ h => h.2.2.2

end Lemma.Link.QueryLists
