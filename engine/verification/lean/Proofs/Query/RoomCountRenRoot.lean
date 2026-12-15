module
public import Proofs.Query.RoomCountUnivEns
public import Proofs.Query.RoomCountLegitMust
public import Proofs.Query.RoomCountRho
public import Proofs.Query.RoomCountRun

/-! Layer 9 of the room (route B), REN, item 1: **the length of a root met.**

A key at a site of `g` (`Site`) is made of applications and rows: each application goes to a
definition of a smaller number (`Program.dnum`), each row adds a label and a position. So its parts
are at most `rows * (D + 2) + D` (`site_len`), which is `Kd` of its rows (`site_len_kd`). A root
`R` is sited (its key with positions `0` made `1` is a site of its definition `dd`, `isRoot_site`),
the parts and rows of a key are those of the key made `1`, and with at most `N` rows the rows are
at most `rho dd` (`site_rho`). So `R.length ≤ Kd (rho dd) ≤ Kd (rhoMax) ≤ Kq` (`sited_root_len`).

The roots that canonicalizing a place the run ensures meets (`MetE`, the roots met of the universe
of `RoomCountUnivEns`) have at most the rows of the path of the place, a good place, so at most
`L.rows` (`metE_len`, for `query` and `must`: `metE_len_query`, `metE_len_must`). Two roots of one
class have as many rows (`OneClass.rows`), so a swap's roots are both at most `Kq` long
(`swap_len`): the first two conjuncts of `SwapCover` (RoomLedgerCanon). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FramesSitedProof
  Lemma.Link.RoomLedger Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW.Rank

/-! ## Keys at a site -/

/-- **The parts of a key at a site of `g`**: with the number of `g`, at most `rows * (D + 2) + D`. -/
theorem site_len {P : Program} {A : Annotations} (hsh : Shaped P A) (hsc : Scoped P A)
    {q : Key} {g : Nat} (h : Site P (Evidence.ofPlan P A) q g) :
    q.length + P.dnum A g ≤ Key.rows q * (P.definitions.length + 2) + P.definitions.length := by
  have hD : ∀ d, P.dnum A d ≤ P.definitions.length := QueryDepthW.Rank.finC_dnum_le P A
  induction h with
  | root =>
    have := hD P.root
    simp only [List.length_nil, Key.rows, Key.rowsRev, List.reverse_nil, List.map_nil, Nat.zero_mul]
    omega
  | @app p d n f args hs ha ih =>
    obtain ⟨l, hl⟩ := ha
    obtain ⟨f', args', he, happ⟩ := QueryDepthW.Rank.finC_applies hsh hl
    simp only [Expr.apply.injEq] at he
    obtain ⟨rfl, -, -⟩ := he
    have hlt := Program.dnum_lt hsc happ
    rw [QueryDepthW.Rank.finC_rows_app, List.length_append, List.length_singleton]
    omega
  | @row p d l f j D m hs hDd hm hg ht hj ih =>
    have := hD f
    rw [QueryDepthW.Rank.finC_rows_row, List.length_append]
    simp only [List.length_cons, List.length_nil]
    rw [Nat.add_mul]
    omega

/-- **A key at a site has at most `Kd` of its rows parts.** -/
theorem site_len_kd {P : Program} {A : Annotations} (hsh : Shaped P A) (hsc : Scoped P A)
    {q : Key} {g : Nat} (h : Site P (Evidence.ofPlan P A) q g) :
    q.length ≤ Kd P (Key.rows q) := by
  have := site_len hsh hsc h
  unfold Kd
  have e : Key.rows q * (P.definitions.length + 2) + P.definitions.length =
      2 * Key.rows q + (Key.rows q + 1) * P.definitions.length := by ring
  omega

/-! ## Keys with the positions `0` made `1` -/

theorem zeroToOne_length (k : Key) : (zeroToOne k).length = k.length := by
  simp [zeroToOne]

theorem kind_segOne (s : Segment) :
    Segment.kind (if s = .position 0 then .position 1 else s) = Segment.kind s := by
  split
  · rename_i h
    subst h
    rfl
  · rfl

theorem rows_zeroToOne (k : Key) : Key.rows (zeroToOne k) = Key.rows k := by
  unfold Key.rows zeroToOne
  rw [← List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => kind_segOne s

/-! ## The length of a root -/

section Root

variable {w : World} {A : Annotations} {L : Limits}

/-- The rows of a definition are at most `rhoMax`. -/
theorem rho_le_rhoMax {P : Program} {A : Annotations} {N dd : Nat}
    (hdd : dd < P.definitions.length) : rho P A N dd ≤ rhoMax P A N :=
  le_foldr_max' (List.mem_map_of_mem (List.mem_range.mpr hdd))

/-- **A sited root has at most `Kd (rho dd)` parts**, `dd` the definition of its site, when its rows
are at most `L.rows`; `dd` is a definition of the program, so the root has at most `Kq` parts. -/
theorem sited_root_len (E : Env w A L) {R : Key} (hs : Sited w R)
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) (hrows : Key.rows R ≤ L.rows) :
    ∃ dd, w.ctx.evidence.site (zeroToOne R) = some dd ∧ dd < w.ctx.prog.definitions.length ∧
      Key.rows R ≤ rho w.ctx.prog A L.rows dd ∧
      R.length ≤ Kd w.ctx.prog (rho w.ctx.prog A L.rows dd) ∧
      R.length ≤ Kq w.ctx.prog A L.rows := by
  obtain ⟨dd, hsite⟩ := sited_iff.mp hs
  have hSite : Site w.ctx.prog (Evidence.ofPlan w.ctx.prog A) (zeroToOne R) dd := by
    have := (Ctx.sitesRight w.ctx _ _).mp hsite
    unfold Ctx.evidence at this
    rwa [E.ann] at this
  have hlt : dd < w.ctx.prog.definitions.length := by
    obtain ⟨κ, l, rfl⟩ := hR
    obtain ⟨d0, D, m, -, hD, hm, -, ht⟩ := site_root hsite
    have hmem := List.mem_of_find?_eq_some hm
    have hwf := ((E.typed.2.2 d0 D hD).2.1 m hmem).1
    rcases ht with ht | ht
    · rw [ht] at hwf
      exact hwf.2 dd (Finset.mem_singleton_self dd)
    · rw [ht] at hwf
      exact hwf.2
  have hrho := site_rho (N := L.rows) E.shaped E.scope hSite
  rw [rows_zeroToOne] at hrho
  have hr : Key.rows R ≤ rho w.ctx.prog A L.rows dd := by omega
  have hl := site_len_kd E.shaped E.scope hSite
  rw [zeroToOne_length, rows_zeroToOne] at hl
  have h1 := le_trans hl (kd_mono w.ctx.prog hr)
  refine ⟨dd, hsite, hlt, hr, h1,
    le_trans (le_trans h1 (kd_mono w.ctx.prog (rho_le_rhoMax hlt))) (kd_le_kb _ _ _)⟩

/-- **A root of the world with at most `L.rows` rows has at most `Kd (rho dd)` parts**, and at
most `Kq`. -/
theorem isRoot_len (E : Env w A L) {R : Key} {dd : Nat} (h : IsRoot w R dd)
    (hrows : Key.rows R ≤ L.rows) :
    R.length ≤ Kd w.ctx.prog (rho w.ctx.prog A L.rows dd) ∧ R.length ≤ Kq w.ctx.prog A L.rows := by
  obtain ⟨dd', hs', -, -, h1, h2⟩ :=
    sited_root_len E (sited_iff.mpr ⟨dd, isRoot_site E h⟩) h.shape hrows
  rw [isRoot_site E h] at hs'
  cases hs'
  exact ⟨h1, h2⟩

/-- **The roots of a swap are at most `Kq` long** (the first two conjuncts of `SwapCover`), when the
first has at most `L.rows` rows: the roots of one class have as many rows. -/
theorem swap_len (E : Env w A L) {R R' : Key} {dd : Nat} (hO : OneClass w R R' dd)
    (hrows : Key.rows R ≤ L.rows) :
    R.length ≤ Kq w.ctx.prog A L.rows ∧ R'.length ≤ Kq w.ctx.prog A L.rows :=
  ⟨(isRoot_len E hO.root1 hrows).2, (isRoot_len E hO.root2 (hO.rows ▸ hrows)).2⟩

end Root

/-! ## The roots met of the universe -/

section Met

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key} {k : RunKind}
  {π₀ : Place} {C : FrameHold.Check}

/-- **A root met has at most `Kd (rho dd)` parts**, `dd` the definition of its site, and at most
`Kq`: a root met is sited, ends in a label and the position `0`, and has at most the rows of the
place canonicalized, a place the run ensures, which is good. -/
theorem metE_len (E : Env w A L) (K : Keeps w A C) (hch : ClassChoice w ch)
    (hg : GoodP w A π₀) (hF : HoldF C π₀.frame) {R : Key} (h : MetE k w ch π₀ R) :
    ∃ dd, w.ctx.evidence.site (zeroToOne R) = some dd ∧ dd < w.ctx.prog.definitions.length ∧
      Key.rows R ≤ rho w.ctx.prog A L.rows dd ∧
      R.length ≤ Kd w.ctx.prog (rho w.ctx.prog A L.rows dd) ∧
      R.length ≤ Kq w.ctx.prog A L.rows := by
  obtain ⟨σ, hσ, hm⟩ := h
  obtain ⟨hs, hR, hr⟩ := meets_props E hch hm
  have hgσ := (ens_hold E K hch hg hF hσ).1
  have := goodP_rows hgσ
  rw [E.hyp.rows] at this
  exact sited_root_len E hs hR (hr.trans this)

variable {c : Ctx} {es : List Entry} {e : Entry}

/-- **The roots met of the run of `query` are at most `Kq` long.** -/
theorem metE_len_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch) {R : Key}
    (h : MetE .query (c.widening A L) ch e.place R) :
    ∃ dd, c.evidence.site (zeroToOne R) = some dd ∧ dd < c.prog.definitions.length ∧
      Key.rows R ≤ rho c.prog A L.rows dd ∧ R.length ≤ Kd c.prog (rho c.prog A L.rows dd) ∧
      R.length ≤ Kq c.prog A L.rows :=
  metE_len (env_widening hS) (keeps_legit (env_widening hS)) hch (answer_good_widening hS _ hT e he)
    (entry_legit_widening hS hT he) h

/-- **The roots met of the run of `must` are at most `Kq` long.** -/
theorem metE_len_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch) {R : Key}
    (h : MetE .must (c.accepting A L) ch e.place R) :
    ∃ dd, (c.accepting A L).ctx.evidence.site (zeroToOne R) = some dd ∧
      dd < c.prog.definitions.length ∧
      Key.rows R ≤ rho c.prog A L.rows dd ∧ R.length ≤ Kd c.prog (rho c.prog A L.rows dd) ∧
      R.length ≤ Kq c.prog A L.rows :=
  metE_len (env_accepting hS) (keeps_legitM (env_accepting hS)) hch
    (answer_good_accepting hS _ hT e he) (entry_legitM_accepting hS hT he) h

end Met

end Lemma.Link.RoomCount
