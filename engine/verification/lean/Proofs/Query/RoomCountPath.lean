module
public import Proofs.Query.RoomCountKeys
public import Proofs.QueryOutcomeChainClosure
public import Proofs.QueryDemandRunLoop
public import Proofs.QueryRenameSup

/-! Layer 9 of the room (route B), gap 1 of lc-run-2, the run-level part: **the paths of the places
a run asks for pass only through rows the request gives and members open to it.**

`PathOK w A r k`: every row of the key `k` at a position other than `0` is a row that the request
`r` gives (`req`), and the member of every row of `k` is open to the request (`opn`). These are the
fields `req` and `opn` of `KeyOK` (RoomCountKeys).

The check `KC` holds of an instance when it holds the check of the regions, is open to the request
at every member with a `given` that no argument binds (`OutcomeChain.OpenAt`), and its path is
`PathOK`. The world keeps it (`worldCheck_kc`): the instance an application makes has the path of
its frame with an application and positions after it (no new row); a row that the request gives is
a row of `r`, of a member open to the request since the instance is; the row at the position `0` of
an unsettled `given` is at the position `0`. The swap of a root `R` for a root `R'` of its class
keeps it (`kc_swap`), when `R'` is `PathOK`: a row below `R'` is a row below `R` with the same part
after it, at a site of the same definition (`site_shift_ev`), and no row below a root, at a
position other than `0`, is a row of the request (`Ctx.Intake`, clause 2: a key of the request has
no position `0`).

The entries of `total` hold it (`entry_kc_widening`, `entry_kc_accepting`), and so does every
place that `ensure` asks for from a place that holds it, under a table whose roots are `PathOK`
(`asked_kc`, `askedMust_kc`): the loop swaps a root only for the first root met of its class, which
is in the table (`loop_kc`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits} {r : Key → Option ReqVal}

/-! ## Paths through the rows of the request -/

/-- The rows of the key `k` at a position other than `0` are rows that `r` gives, and the member of
every row of `k` is open to the request. -/
structure PathOK (w : World) (A : Annotations) (r : Key → Option ReqVal) (k : Key) : Prop where
  req : ∀ q l j, q ++ [.label l, .position (j + 1)] <+: k →
    ∃ n, r (q ++ [.label l]) = some (.rows n) ∧ j < n
  opn : ∀ q l j d, q ++ [.label l, .position j] <+: k →
    w.ctx.evidence.site (zeroToOne q) = some d → w.ctx.prog.OpenTo A d l

theorem PathOK.prefix {k k' : Key} (h : PathOK w A r k) (hp : k' <+: k) : PathOK w A r k' where
  req q l j hq := h.req q l j (hq.trans hp)
  opn q l j d hq hs := h.opn q l j d (hq.trans hp) hs

theorem pathOK_nil : PathOK w A r [] where
  req q l j hq := by
    have := hq.length_le
    simp at this
  opn q l j d hq := by
    have := hq.length_le
    simp at this

/-- Clause 2 of `Ctx.Intake`: a key of the request has rows the request gives at every row on it,
so no position `0`. -/
def ReqPos (r : Key → Option ReqVal) : Prop :=
  ∀ k q l j rest, r k ≠ none → k = q ++ [.label l, .position j] ++ rest →
    ∃ n, r (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n

/-! ## Prefixes ending in a row -/

theorem pre_split {x P s : Key} (h : x <+: P ++ s) : x <+: P ∨ ∃ c, x = P ++ c ∧ c <+: s := by
  obtain ⟨t, ht⟩ := h
  rcases List.append_eq_append_iff.mp ht with ⟨a', rfl, -⟩ | ⟨c', rfl, rfl⟩
  · exact Or.inl (List.prefix_append _ _)
  · exact Or.inr ⟨c', rfl, List.prefix_append _ _⟩

theorem split2 {q P c : Key} {a b : Segment} (h : q ++ [a, b] = P ++ c) :
    (∃ c', q = P ++ c' ∧ c = c' ++ [a, b]) ∨ (P = q ++ [a] ∧ c = [b]) ∨ P = q ++ [a, b] := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hP, hab⟩ | ⟨c', hq, hc⟩
  · match a', hab with
    | [], hab => exact Or.inl ⟨[], by simpa using hP.symm, by simpa using hab.symm⟩
    | [x], hab =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      exact Or.inr (Or.inl ⟨hP, rfl⟩)
    | [x, y], hab =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hab
      obtain ⟨rfl, rfl, -⟩ := hab
      exact Or.inr (Or.inr hP)
    | x :: y :: z :: a'', hab =>
      have := congrArg List.length hab
      simp at this
  · exact Or.inl ⟨c', hq, hc⟩

/-- A key ending in a row that is a prefix of `P ++ s`: a prefix of `P`; or `P`, then a part of `s`
that ends in the row; or `P` ends in its label and `s` begins with its position. -/
theorem tail_cases {q P s : Key} {l j : Nat} (h : q ++ [.label l, .position j] <+: P ++ s) :
    q ++ [.label l, .position j] <+: P ∨
      (∃ c', q = P ++ c' ∧ c' ++ [.label l, .position j] <+: s) ∨
      (P = q ++ [.label l] ∧ [.position j] <+: s) := by
  rcases pre_split h with h1 | ⟨c, hc, hs⟩
  · exact Or.inl h1
  rcases split2 hc with ⟨c', hq, rfl⟩ | ⟨hP, rfl⟩ | hP
  · exact Or.inr (Or.inl ⟨c', hq, hs⟩)
  · exact Or.inr (Or.inr ⟨hP, hs⟩)
  · exact Or.inl (by rw [hP])

/-- **The path of the instance an application makes**: no new row. -/
theorem pathOK_app {P : Key} (h : PathOK w A r P) (n : Nat) (ps : List Nat) :
    PathOK w A r (P ++ [.application n] ++ ps.map Segment.position) := by
  have key : ∀ q l j, q ++ [.label l, .position j] <+: P ++ ([.application n] ++
      ps.map Segment.position) → q ++ [.label l, .position j] <+: P := by
    intro q l j hq
    rcases tail_cases hq with h1 | ⟨c', -, hs⟩ | ⟨-, hs⟩
    · exact h1
    · have hm : Segment.label l ∈ [Segment.application n] ++ ps.map Segment.position :=
        hs.subset (by simp)
      simp at hm
    · have h2 : [Segment.position j] <+: Segment.application n :: ps.map Segment.position := hs
      simp [List.cons_prefix_cons] at h2
  refine ⟨fun q l j hq => h.req q l j (key q l (j + 1) ?_), fun q l j d hq hs =>
    h.opn q l j d (key q l j ?_) hs⟩
  · simpa [List.append_assoc] using hq
  · simpa [List.append_assoc] using hq

/-- **The path of a row of the instance at `P`**: the new row is the row `j` of the member `l`. -/
theorem pathOK_row {P : Key} {l j : Nat} (h : PathOK w A r P)
    (hreq : ∀ j', j = j' + 1 → ∃ n, r (P ++ [.label l]) = some (.rows n) ∧ j' < n)
    (hopn : ∀ d, w.ctx.evidence.site (zeroToOne P) = some d → w.ctx.prog.OpenTo A d l) :
    PathOK w A r (P ++ [.label l, .position j]) := by
  have key : ∀ q l' j', q ++ [.label l', .position j'] <+: P ++ [.label l, .position j] →
      q ++ [.label l', .position j'] <+: P ∨ (q = P ∧ l' = l ∧ j' = j) := by
    intro q l' j' hq
    rcases tail_cases hq with h1 | ⟨c', hq', hs⟩ | ⟨-, hs⟩
    · exact Or.inl h1
    · have hlen := hs.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hc : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hc
      have he := hs.eq_of_length (by simp)
      simp only [List.nil_append, List.cons.injEq, Segment.label.injEq, Segment.position.injEq,
        and_true] at he
      exact Or.inr ⟨by simpa using hq', he.1, he.2⟩
    · simp [List.cons_prefix_cons] at hs
  refine ⟨fun q l' j' hq => ?_, fun q l' j' d hq hs => ?_⟩
  · rcases key q l' (j' + 1) hq with h1 | ⟨rfl, rfl, hj⟩
    · exact h.req q l' j' h1
    · exact hreq j' hj.symm
  · rcases key q l' j' hq with h1 | ⟨rfl, rfl, -⟩
    · exact h.opn q l' j' d h1 hs
    · exact hopn d hs

/-! ## The check -/

/-- **The check of the paths**: the check of the regions, every member with a `given` that no
argument binds open to the request, and the path `PathOK`. -/
def KC (w : World) (A : Annotations) (r : Key → Option ReqVal) : Check where
  inst i := (Region w).inst i ∧ OutcomeChain.OpenAt w A i ∧ PathOK w A r i.path
  bind i t := (Region w).bind i t

theorem kc_region {Φ : Frame} (h : HoldF (KC w A r) Φ) : HoldF (Region w) Φ :=
  hold_monoF (C := KC w A r) (C' := Region w) (fun _ h => h.1) (fun _ _ _ h => h) h

theorem kc_inst {Φ : Frame} (h : HoldF (KC w A r) Φ) :
    (Region w).inst Φ.instance ∧ OutcomeChain.OpenAt w A Φ.instance ∧
      PathOK w A r Φ.instance.path :=
  h.instance'.holds

/-- The instance an application at a good place makes is open to the request. -/
theorem openAt_app {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hg : GoodP w A ⟨Φ, .apply f n args⟩) : OutcomeChain.OpenAt w A (OutcomeChain.appInstW Φ f n args) := by
  intro l hl _ _ _ _ _ _
  obtain ⟨a, ha, h1, h2⟩ := OutcomeChain.good_app hg
  refine Program.OpenTo.applied f l a ha h1 ?_
  intro hmem
  rw [h2] at hmem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  have : (OutcomeChain.appInstW Φ f n args).argument x.1 ≠ none := by
    unfold Instance.argument OutcomeChain.appInstW Instance.arguments
    simp only [ne_eq, Option.map_eq_none_iff, List.find?_eq_none, not_forall]
    exact ⟨(x.1, Thunk.pending x.2 Φ), List.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩
  exact this hl

/-- A row of a definition whose rows a request may give is open to the request. -/
theorem openAt_row {dd : Nat} (hr : w.ctx.prog.RequestRows A dd) (p : Key) :
    OutcomeChain.OpenAt w A (.mk dd p []) := by
  intro l' _ E mm hE hmm hmlab hmg
  obtain ⟨d', D, m, hD, hm, hg, ho, hty⟩ := hr
  exact Program.OpenTo.row dd l' d' m.label D m hD hm rfl hg ho hty E mm hE hmm hmlab hmg

/-- The member of a row of an instance at the site of its path, open to the request, is open at the
site of the path made `1`. -/
theorem opn_of_open {i : Instance} (hMS : MS w.ctx.evidence i.definition i.path)
    (hO : OutcomeChain.OpenAt w A i) {l : Nat} (hb : i.argument l = none) {D : Definition}
    {m : MemberDecl} (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hg : m.expr.IsGiven) (d : Nat) (hs : w.ctx.evidence.site (zeroToOne i.path) = some d) :
    w.ctx.prog.OpenTo A d l := by
  have hd : d = i.definition := hMS _ (matches_zeroToOne _) d hs
  subst hd
  have hmem := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  exact hO l hb D m hD hmem hlab hg

/-- **The world keeps the check of the paths**, when every row the request of the world gives is a
row of `r`. -/
theorem worldCheck_kc (E : Env w A L) (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) :
    WorldCheck w A (KC w A r) where
  root := ⟨(worldCheck_region E).root, fun l _ _ _ _ _ _ _ => Program.OpenTo.root l, pathOK_nil⟩
  app {Φ f n args} hg hF ho :=
    ⟨(worldCheck_region E).app hg (kc_region hF) ho, openAt_app hg,
      pathOK_app (kc_inst hF).2.2 n Φ.positions⟩
  row {Φ l fb D m dd n} hg hF hD hm hT hb hr j hj := by
    have hI := kc_inst hF
    have hk := E.hyp.setup.intake.1 _ (by rw [hr]; simp)
    have hgv := OutcomeChain.given_of_key hI.1.1 hk (OutcomeChain.keyOf_matches hk) hD hm
    refine ⟨(worldCheck_region E).row hg (kc_region hF) hD hm hT hb hr j hj,
      openAt_row (OutcomeChain.requestRows_of hI.2.1 hb hD hm hgv hT) _, ?_⟩
    exact pathOK_row hI.2.2 (fun j' hj' => ⟨n, hrq _ _ hr, by omega⟩)
      (opn_of_open hI.1.1 hI.2.1 hb hD hm hgv)
  sup {Φ l D m dd} hF hb hD hm hT hs hrow := by
    have hI := kc_inst hF
    obtain ⟨k, hmk, hk⟩ := OutcomeChain.unsettled_key E.hyp.setup.intake E.openKey hs
    have hgv := OutcomeChain.given_of_key hI.1.1 hk (by simpa [Frame.keyOf] using hmk) hD hm
    have hkey : Φ.keyOf l ++ [Segment.position 0] =
        Φ.instance.path ++ [Segment.label l, Segment.position 0] := by
      simp [Frame.keyOf]
    refine ⟨(worldCheck_region E).sup (kc_region hF) hb hD hm hT hs hrow,
      openAt_row (OutcomeChain.requestRows_of hI.2.1 hb hD hm hgv hT) _, ?_⟩
    show PathOK w A r (Φ.keyOf l ++ [.position 0])
    rw [hkey]
    exact pathOK_row hI.2.2 (fun j' hj' => absurd hj' (by omega))
      (opn_of_open hI.1.1 hI.2.1 hb hD hm hgv)
  list hg hF hm hv ht := (worldCheck_region E).list hg (kc_region hF) hm hv ht
  pend hF := (worldCheck_region E).pend (kc_region hF)

/-! ## The swap of a root for a root of its class -/

theorem openAt_rI {fk : Key → Key} {i : Instance} (h : OutcomeChain.OpenAt w A i) :
    OutcomeChain.OpenAt w A (rI fk i) := by
  intro l hl E mm hE hmm hmlab hmg
  rw [rI_argument, Option.map_eq_none_iff] at hl
  rw [rI_definition] at hE ⊢
  exact h l hl E mm hE hmm hmlab hmg

theorem zeroToOne_root {R : Key} {dd : Nat} (h : IsRoot w R dd) :
    (zeroToOne R).getLast? = some (.position 1) := by
  obtain ⟨q, l, rfl⟩ := h.shape
  simp [zeroToOne]

/-- **The swap keeps `PathOK`** below a root, for a root of its class that is `PathOK`. -/
theorem pathOK_swap (E : Env w A L) (hI2 : ReqPos r) {R R' : Key} {dd : Nat}
    (hc : OneClass w R R' dd) (hP' : PathOK w A r R') {y : Key} (h : PathOK w A r (R ++ y)) :
    PathOK w A r (R' ++ y) := by
  have hlast := hc.root2.last
  have key : ∀ q l j, q ++ [.label l, .position j] <+: R' ++ y →
      q ++ [.label l, .position j] <+: R' ∨
        ∃ c', q = R' ++ c' ∧ R ++ (c' ++ [.label l, .position j]) <+: R ++ y := by
    intro q l j hq
    rcases tail_cases hq with h1 | ⟨c', hq', hs⟩ | ⟨hP, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨c', hq', (List.prefix_append_right_inj R).mpr hs⟩
    · rw [hP] at hlast
      simp at hlast
  refine ⟨fun q l j hq => ?_, fun q l j d hq hs => ?_⟩
  · rcases key q l (j + 1) hq with h1 | ⟨c', rfl, h2⟩
    · exact hP'.req q l j h1
    · exfalso
      obtain ⟨n, hn, -⟩ := h.req (R ++ c') l j (by simpa [List.append_assoc] using h2)
      obtain ⟨q0, l0, hR⟩ := hc.root1.shape
      obtain ⟨n', -, h1, -⟩ := hI2 _ q0 l0 0 (c' ++ [.label l]) (by rw [hn]; simp)
        (by rw [hR]; simp)
      omega
  · rcases key q l j hq with h1 | ⟨c', rfl, h2⟩
    · exact hP'.opn q l j d h1 hs
    · refine h.opn (R ++ c') l j d (by simpa [List.append_assoc] using h2) ?_
      rw [zeroToOne_append] at hs ⊢
      exact site_shift_ev (c := w.ctx) (zeroToOne_root hc.root2) hs (isRoot_site E hc.root2)
        (isRoot_site E hc.root1)

/-- **The swap of a root for a root of its class whose roots are roots and that is `PathOK` keeps
the check of the paths of a frame that holds only keys below the root.** -/
theorem kc_swap (E : Env w A L) (hI2 : ReqPos r) {R R' : Key} {dd : Nat} (hc : OneClass w R R' dd)
    (hR' : RootsOK w R') (hP' : PathOK w A r R') {Φ : Frame} (h : HoldF (KC w A r) Φ)
    (ho : oF (Below R R) Φ) : HoldF (KC w A r) (rF (swapK R R') Φ) := by
  have hinst : ∀ i, (KC w A r).inst i → oI (Below R R) i → (KC w A r).inst (rI (swapK R R') i) := by
    intro i hi hoi
    refine ⟨inst_swap E hc hR' hi.1 hoi, openAt_rI hi.2.1, ?_⟩
    have hp : R <+: i.path := (oI_path _ hoi).elim id id
    obtain ⟨x, hx⟩ := hp
    have hpath : (rI (swapK R R') i).path = R' ++ x := by rw [rI_path, ← hx, swap_below]
    rw [hpath]
    exact pathOK_swap E hI2 hc hP' (by rw [hx]; exact hi.2.2)
  exact hold_rF (C := KC w A r) (C' := KC w A r) hinst
    (fun _ _ hb hoi hot => bind_swap hc hb hoi hot) h ho

end Lemma.Link.RoomCount
