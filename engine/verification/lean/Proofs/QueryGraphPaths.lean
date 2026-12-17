module
public import Proofs.QueryGraphs
public import Proofs.QueryClosureKnown
public import Proofs.Query.RoomCountRenKb
public import Proofs.Query.RoomCountCntArg
public import Proofs.Query.RoomCountCntLen
public import Proofs.Query.RoomCountSupKeys
public import Proofs.TypeSound.F_Given
public import Proofs.RankFamC2
public import Proofs.QueryOutcomeChainSibBind

/-! The finite alphabet and length of keys of reached members. The row allowance
is bounded by the annotation of any given row member. With no such member the
allowance need not be bounded, but no path can take a row step. Positive row
positions come from intake, and positive binder positions from typed lists. -/

@[expose] public section

namespace Lemma.Ir.PatternGraph

open Classical OutcomeChain QueryFinitePattern QueryDepthW QueryDepthW.Rank Demand Ren Closure
  Lemma.Link.RoomCount

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- Exact finite support and its charge, independent of the entry or any graph. -/
theorem input_paths (hs : Setup c A L) :
    ∃ ks : Finset Key, (∀ k, k ∈ ks ↔ c.SuppliedPath L k) ∧
      suppliedPathWeight c L = ∑ k ∈ ks, k.length := by
  obtain ⟨keys, covers, -⟩ := hs.intake.2.2
  let rows (k : Key) := ((c.req k).toList.flatMap finPRowKeys).toFinset
  let ks := (keys ∪ keys.biUnion rows).filter (c.SuppliedPath L)
  have exactKeys (k : Key) : k ∈ ks ↔ c.SuppliedPath L k := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    rcases h with req | ⟨K, rv, req, row, -⟩
    · exact Finset.mem_union_left _ (covers k req)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨K, covers K (by simp [req]), by simp [rows, req, finP_rowKey_mem row]⟩)
  refine ⟨ks, exactKeys, ?_⟩
  unfold suppliedPathWeight
  refine Eq.trans (congrArg sSup ?_) (csSup_singleton (∑ k ∈ ks, k.length))
  ext n
  exact ⟨fun ⟨s, mem, eq⟩ => by
    have same : s = ks := Finset.ext fun k => (mem k).trans (exactKeys k).symm
    rwa [same] at eq, fun eq => ⟨ks, exactKeys, eq⟩⟩

/-- Only the totals at declared members matter, even for annotations defined
by arbitrary functions on the natural numbers. -/
noncomputable def memberTotal (P : Program) (A : Annotations) : Nat :=
  ((P.definitions.zipIdx).flatMap fun p =>
    p.1.members.map fun m => (A.member p.2 m.label).total).foldr max 0

theorem rows_of_member (hs : Setup c A L) {d f : Nat} {D : Definition} {m : MemberDecl}
    (hd : c.prog.definitions[d]? = some D) (hm : m ∈ D.members) (hg : m.expr.IsGiven)
    (ht : m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) :
    L.rows ≤ memberTotal c.prog A := by
  have found := FGiven.member_eq (hs.definitionOk hd).1.1 hm rfl
  obtain ⟨fb, expr⟩ := RankFamC.given_of_isGiven hs.structural hd found hg
  have ty : c.prog.memberTy d m.label = some m.ty := by simp [Program.memberTy, hd, found]
  have seq : m.ty.IsSeq := by rcases ht with h | h <;> rw [h] <;> trivial
  have sup : m.ty.Suppliable := by
    rcases ht with h | h <;> rw [h]
    · exact .inr (.inl ⟨f, rfl⟩)
    · exact .inr (.inr ⟨f, rfl⟩)
  have bound := hs.planned.haccepted.hlengths.2 d D hd m hm fb expr m.ty ty seq
  rw [ite_eq_left sup] at bound
  apply LE.le.trans (b := (A.member d m.label).total) (by omega)
  exact le_foldr_max' (List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hd,
    List.mem_map.mpr ⟨m, hm, rfl⟩⟩)

theorem rows_of_rowKey (hs : Setup c A L) {d l : Nat} {T : Ty} {v : ReqVal} {k : Key}
    (shape : Shape c d l T v) (row : v.RowKey k) : L.rows ≤ memberTotal c.prog A := by
  obtain ⟨x, dd, q, label, j, rest, site, eq, -⟩ := finP_rowKey_site row shape
  obtain ⟨d₀, f, D, m, -, hd, hm, hg, ht⟩ := RKP.site_row eq site
  exact rows_of_member hs hd (List.mem_of_find?_eq_some hm) hg ht

/-- Largest list length at a program occurrence. The environment is immaterial. -/
noncomputable def listLength (P : Program) (A : Annotations) : Nat :=
  Room.maxOcc P A 0 fun _ _ a => a.length

theorem binder_position (hs : Setup c A L) {Φ : Frame}
    (held : FrameHold.HoldF (LP (c.widening A L) A) Φ) {j : Nat} (mem : j ∈ Φ.positions) :
    j ≤ listLength c.prog A := by
  obtain ⟨i, bs, ow⟩ := Φ
  obtain ⟨⟨⟨t, j⟩, op⟩, hb, rfl⟩ := List.mem_map.mp mem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨-, legit, pin⟩ := held.binds k _ hk
  change j ≤ _
  rcases pin with zero | ⟨l, b, body, good⟩
  · change j = 0 at zero
    exact zero ▸ Nat.zero_le _
  obtain ⟨l', b', body', h⟩ := legit
  cases Option.some.inj (body.symm.trans body')
  rcases h with ⟨zero, -⟩ | ⟨p, eq, -, v, ts, out, val, atPos⟩
  · change j = 0 at zero
    exact zero ▸ Nat.zero_le _
  obtain ⟨r, layer, d, Γ, ns, ops, a, -, occ, typed, -⟩ := good.inv.1
  have ordinary : ¬ l.IsSizeOf := by
    intro sz
    obtain ⟨m, u, eq⟩ := RKA.sizeOf_of sz
    exact OutcomeSib.not_sizeOf_of_list out val m u eq
  have length := world_listLen_le_occ (TS.hyp_widening hs _) out val occ typed ordinary
  change j = p + 1 at eq
  have pos := (List.getElem?_eq_some_iff.mp atPos).1
  apply LE.le.trans (b := a.length) (by omega)
  obtain ⟨D, hd, root, hr, E, fuel, lt, sub, -⟩ := occR_occE (N := 0) occ ordinary
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  exact le_foldr_max' (List.mem_map.mpr ⟨(d, E, l, a), List.mem_flatMap.mpr
    ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hd, List.mem_flatMap.mpr
      ⟨root, hr, List.mem_map.mpr ⟨(E, l, a), sub _ (by simp [Room.occEF]), rfl⟩⟩⟩, rfl⟩)

/-- The alphabet includes the symbolic position zero. -/
noncomputable def alphabet (P : Program) (A : Annotations) : Finset Segment :=
  ((finPLabels P).map Segment.label ++ (finPNames P A).map Segment.application ++
    (List.range (memberTotal P A + listLength P A + 1)).map Segment.position).toFinset

theorem position_mem {P : Program} {j : Nat} (h : j ≤ memberTotal P A + listLength P A) :
    Segment.position j ∈ alphabet P A := by simp [alphabet]; omega

theorem site_alphabet (hs : Setup c A L) {p : Key} {d : Nat}
    (site : Site c.prog c.evidence p d) {s : Segment} (mem : s ∈ p)
    (pos : ∀ j, s = .position j → j ≤ memberTotal c.prog A) : s ∈ alphabet c.prog A := by
  rcases (finP_site_len hs.planned.haccepted.hshaped hs.planned.haccepted.hscope hs.ann site).2.2
    s mem with ⟨l, hl, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨j, rfl⟩
  · simp [alphabet, hl]
  · simp [alphabet, hn]
  · exact position_mem ((pos j rfl).trans (Nat.le_add_right ..))

/-- The nonzero positions of a sited path are rows of the actual request. -/
theorem row_alphabet (hs : Setup c A L) {p : Key} {d : Nat}
    (site : Site c.prog c.evidence (zeroToOne p) d)
    (path : PathOK (c.widening A L) A c.req p) (bound : L.rows ≤ memberTotal c.prog A) :
    ∀ s ∈ p, s ∈ alphabet c.prog A := by
  intro s mem
  have lit (ne : ∀ j, s ≠ .position j) : s ∈ alphabet c.prog A := by
    apply site_alphabet hs site _ (fun j eq => (ne j eq).elim)
    exact List.mem_map.mpr ⟨s, mem, ite_eq_right (ne 0)⟩
  cases s with
  | application => exact lit (by simp)
  | label => exact lit (by simp)
  | position j =>
    apply position_mem
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨x, y, rfl⟩ := List.append_of_mem mem
      obtain ⟨q, l, eq⟩ := site_rowPos site (zeroToOne x) (j + 1) (zeroToOne y)
        (by simp [zeroToOne])
      obtain ⟨q', s, rfl, -, lab⟩ := zeroToOne_snoc eq
      obtain rfl := segOne_label lab
      obtain ⟨n, req, lt⟩ := path.req q' l j ⟨y, by simp⟩
      have := CntS.hN_of_reqRowsIn hs.intake.2.2 _ _ req
      omega

/-- Enough room for a site, then a chain of applications with their binders. -/
noncomputable def siteLength (P : Program) (A : Annotations) : Nat :=
  memberTotal P A * (P.definitions.length + 2) + P.definitions.length + 2

noncomputable def memberLength (P : Program) (A : Annotations) : Nat :=
  siteLength P A + (1 + Room.bmax P A 0) * P.definitions.length + 1

/-- An application consumes some of the remaining definition number. A row
starts a fresh chain, at a site or immediately after a supplied key. -/
theorem made_path (hs : Setup c A L) {i : Instance} (made : MadeL (c.widening A L) A i) :
    i.path.length + (1 + Room.bmax c.prog A 0) * c.prog.dnum A i.definition <
      memberLength c.prog A ∧
    (PathOK (c.widening A L) A c.req i.path → ∀ s ∈ i.path, s ∈ alphabet c.prog A) := by
  let B := 1 + Room.bmax c.prog A 0
  have E := env_widening hs
  have dn (d) := Nat.mul_le_mul_left B (finP_dnum_le c.prog A d)
  induction made with
  | root =>
    refine ⟨?_, by simp [Instance.path]⟩
    have := dn c.prog.root
    change 0 + B * c.prog.dnum A c.prog.root < siteLength c.prog A + B * _ + 1
    omega
  | @row d q l k rows hk =>
    obtain ⟨d', D, m, hd, hm, hg, -, ht⟩ := rows
    have bound := rows_of_member hs hd hm hg ht
    have cost := Nat.mul_le_mul_right (c.prog.definitions.length + 2) bound
    have rank := dn d
    change (q ++ [Segment.label l, .position k]).length + B * c.prog.dnum A d <
      siteLength c.prog A + B * c.prog.definitions.length + 1 ∧ _
    unfold siteLength
    rcases hk with ⟨rfl, root, depth⟩ | ⟨n, req, pos, lt⟩
    · have site := (Ctx.sitesRight c _ _).mp (isRoot_site E root)
      have len := (finP_site_len (c := c) E.shaped E.scope hs.ann site).1
      rw [zeroToOne_length, rows_zeroToOne] at len
      change Key.rows _ ≤ L.rows at depth
      have := Nat.mul_le_mul_right (c.prog.definitions.length + 2) depth
      exact ⟨by omega, fun path => row_alphabet hs site path bound⟩
    · change c.req (q ++ [.label l]) = some (.rows n) at req
      obtain ⟨p, l', d₀, D₀, m₀, eq, site, hd₀, hm₀, -⟩ :=
        hs.intake.1 (q ++ [.label l]) (by simp [req])
      obtain ⟨rfl, label⟩ := List.append_inj' eq rfl
      obtain rfl : l = l' := by simpa using label
      have depth := Ctx.Intake.rows_le hs.intake req pos lt
      rw [finP_rows_row] at depth
      have site' := (Ctx.sitesRight c _ _).mp site
      have len := (finP_site_len (c := c) E.shaped E.scope hs.ann site').1
      have := Nat.mul_le_mul_right (c.prog.definitions.length + 2) (show Key.rows q ≤ L.rows by omega)
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
      intro path s mem
      rcases List.mem_append.mp mem with mem | tail
      · have clean := (QuerySimBasic.site_label site').1
        exact row_alphabet hs (by rw [Closure.zeroToOne_self clean]; exact site')
          (path.prefix (List.prefix_append ..)) bound s mem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
        rcases tail with rfl | rfl
        · simp [alphabet, finP_label_mem hd₀ hm₀]
        · have := CntS.hN_of_reqRowsIn hs.intake.2.2 _ _ req
          exact position_mem (by omega)
  | @app Φ f n args hg held _ ih =>
    obtain ⟨applied, width⟩ := good_applies 0 hg
    have lt := Program.dnum_lt E.scope applied
    change c.prog.dnum A f < c.prog.dnum A Φ.instance.definition at lt
    have step := Nat.mul_le_mul_left B (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at step
    have prior := ih.1
    change Φ.instance.path.length + B * c.prog.dnum A Φ.instance.definition < _ at prior
    change (appInstW Φ f n args).path.length + B * c.prog.dnum A f < _ ∧ _
    rw [appInstW_path]
    constructor
    · change Φ.bound.length ≤ Room.bmax c.prog A 0 at width
      simp only [List.length_append, List.length_map, List.length_singleton, Frame.positions]
      unfold B at *
      omega
    intro path s mem
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | h
      · exact ih.2 (path.prefix ((List.prefix_append ..).trans (List.prefix_append ..))) s mem
      · obtain rfl := List.mem_singleton.mp h
        obtain ⟨Γ, ns, ops, a, occ⟩ := tied_apply hg
        obtain ⟨D, hd, r, hr, -, F, b, hm, -⟩ := occR_root occ (by simp [Expr.IsSizeOf])
        have named : n ∈ finPNames c.prog A := List.mem_flatMap.mpr
          ⟨(D, Φ.instance.definition), List.mem_zipIdx_iff_getElem?.mpr hd,
            List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨_, hm, rfl⟩⟩⟩
        simp [alphabet, named]
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
      exact position_mem ((binder_position hs held hj).trans (Nat.le_add_left ..))

/-- All short words over the static alphabet, without inspecting any query. -/
noncomputable def catalogue (P : Program) (A : Annotations) : Finset Key :=
  (finP_lists_finite (alphabet P A).finite_toSet (memberLength P A)).toFinset

theorem mem_catalogue {P : Program} {k : Key} :
    k ∈ catalogue P A ↔ (∀ s ∈ k, s ∈ alphabet P A) ∧ k.length ≤ memberLength P A :=
  Set.Finite.mem_toFinset _

theorem given_mem (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (reach : Reaches (c.widening A L) e.place ⟨Φ, .given l fb⟩) :
    Φ.keyOf l ∈ catalogue c.prog A := by
  have E := env_widening hs
  have holds {π} (h : Reaches (c.widening A L) e.place π) :
      FrameHold.HoldF (CW (c.widening A L) A) π.frame ∧
      FramesSitedProof.HoldF (KC (c.widening A L) A c.req) π.frame := by
    induction h with
    | here => exact ⟨entry_cw_widening hs ht he, entry_kc_widening hs ht he⟩
    | read prev read ih =>
      have good := (reaches_hold hs ht he prev).1
      exact ⟨FrameHold.hold_mayRead (worldCheck_cw E E.openKey) E.ranked read good ih.1,
        Ren.hold_mayRead (worldCheck_kc E (fun _ _ h => h)) E.ranked read good ih.2⟩
  obtain ⟨cw, kc⟩ := holds reach
  obtain ⟨len, alpha⟩ := made_path hs (madeL_of_cw cw)
  have good := (reaches_hold hs ht he reach).1
  obtain ⟨r, layer, d, Γ, ns, ops, a, -, occ, -⟩ := good.inv.1
  obtain ⟨-, -, -, D, m, hd, hm, -, lab⟩ := occGivenRoot c A L d Γ ns l fb a hs occ.toOcc
  have label : l ∈ finPLabels c.prog :=
    List.mem_flatMap.mpr ⟨D, List.mem_of_getElem? hd, List.mem_map.mpr ⟨m, hm, lab⟩⟩
  apply mem_catalogue.mpr
  refine ⟨?_, by simp only [Frame.keyOf, List.length_append, List.length_singleton]; dsimp only at len; omega⟩
  intro s mem
  rcases List.mem_append.mp mem with mem | h
  · exact alpha (kc_inst kc).2.2 s mem
  · obtain rfl := List.mem_singleton.mp h
    simp [alphabet, label]

end Lemma.Ir.PatternGraph
