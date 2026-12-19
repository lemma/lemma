module
public import Proofs.QueryFinitePatternReach
public import Proofs.Hnf

/-! The keys that a request that widens the request may consult through a value it supplies for a
`given` (the second disjunct of `Ctx.Consults` where the request supplies nothing), as the site walk
of `graph.rs` spells them.

`site_walk` walks the sites from the root along the parts one part below a site (`SiteEdge`:
`site_edges`, `row_edge`), only into definitions from whose sites a site of the definition of a unit
that an amount of the shape of the member may name is reached (`Leads`: `leads_to`), through any
number of rows (`WalkTo`, a node for each definition), and ends a key at the label of each list of
rows (`WalkSpells`, with `Ends::Fallback` only at a member with a fallback: `HasFallback`,
`has_fallback`). `nameable_units` gives the units (`OpenUnits`) when an amount of the dimension of
the member that names only such units exists (`Gate`; `nameable_iff` decides it by `member`).

- `walkSpells_iff`: the walk spells exactly the beginnings `q ++ [label l]` of the sites
  `q ++ [label l, position j] ++ rest` of the definitions of the units;
- `walkSpells_fallback`: with the fallback ends, exactly those that are keys of members with a
  fallback (`Evidence.KeyOfFallback`);
- `openWalk_iff`: the walk with the gate spells exactly the row keys of the values of the shape of
  the member. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Closure

open QueryFinitePattern
open Hnf (amountElemDim amountDim)

section Sites

variable {P : Program} {ev : Evidence}

/-- The last part of a site: an application, or a position of a row. -/
theorem site_snoc_inv {p : Key} {s : Segment} {d : Nat} (h : Site P ev (p ++ [s]) d) :
    (∃ n d0 l args, s = .application n ∧ Site P ev p d0 ∧
      ev.application d0 n = some (l, .apply d n args)) ∨
    (∃ p0 lb j d0 D m, p = p0 ++ [.label lb] ∧ s = .position j ∧ Site P ev p0 d0 ∧
      P.definitions[d0]? = some D ∧ D.member lb = some m ∧ m.expr.IsGiven ∧
      (m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d)) ∧ 1 ≤ j) := by
  generalize hq : p ++ [s] = q at h
  cases h with
  | root => simp at hq
  | @app p' d0 n f args hp ha =>
    obtain ⟨rfl, hs⟩ := List.append_inj' hq rfl
    simp only [List.cons.injEq, and_true] at hs
    obtain ⟨l, hl⟩ := ha
    exact Or.inl ⟨n, d0, l, args, hs, hp, hl⟩
  | @row p' d0 lb f j D m hp hD hm hg ht hj =>
    have hq' : p ++ [s] = (p' ++ [.label lb]) ++ [.position j] := by simpa using hq
    obtain ⟨rfl, hs⟩ := List.append_inj' hq' rfl
    simp only [List.cons.injEq, and_true] at hs
    exact Or.inr ⟨p', lb, j, d0, D, m, rfl, hs, hp, hD, hm, hg, ht, hj⟩

theorem last_ne_label {a : Key} {j : Nat} (ha : a.getLast? = some (.position j)) {p0 : Key}
    {lb : Nat} (h : a = p0 ++ [.label lb]) : False := by
  rw [h] at ha
  simp at ha

/-- A path below a row is a site only below a site of the row. -/
theorem site_prefix : ∀ (n : Nat) (b : Key), b.length ≤ n → ∀ {a : Key} {d j : Nat},
    a.getLast? = some (.position j) → Site P ev (a ++ b) d → ∃ d0, Site P ev a d0
  | 0, b, hb, a, d, j, _, h => by
    have : b = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hb)
    subst this
    exact ⟨d, by simpa using h⟩
  | n + 1, b, hb, a, d, j, ha, h => by
    rcases List.eq_nil_or_concat b with rfl | ⟨b0, s, rfl⟩
    · exact ⟨d, by simpa using h⟩
    rw [List.concat_eq_append] at h hb
    rw [← List.append_assoc] at h
    have hb0 : b0.length ≤ n := by simp at hb; omega
    rcases site_snoc_inv h with ⟨m, d1, l, args, rfl, h1, -⟩ |
        ⟨p0, lb, j', d1, D, mm, hp0, rfl, h1, -⟩
    · exact site_prefix n b0 hb0 ha h1
    · rcases List.eq_nil_or_concat b0 with rfl | ⟨b1, t, rfl⟩
      · exact (last_ne_label ha (by simpa using hp0)).elim
      rw [List.concat_eq_append, ← List.append_assoc] at hp0
      obtain ⟨rfl, -⟩ := List.append_inj' hp0 rfl
      have hb1 : b1.length ≤ n := by simp at hb0; omega
      exact site_prefix n b1 hb1 ha h1

end Sites

/-! ## The walk -/

/-- A part one part below a site of the definition `d`, and the definition `f` of the instance
there: an application in `d` of `f`, or the label of a `given` list of rows of `f` (then a position).
`site_edges` and `row_edge` of `graph.rs`; the parts of `Site.app` and `Site.row`. -/
def SiteEdge (c : Ctx) (d : Nat) (s : Segment) (f : Nat) : Prop :=
  (∃ n l args, s = .application n ∧ c.evidence.application d n = some (l, .apply f n args)) ∨
    ∃ l D m, s = .label l ∧ c.prog.definitions[d]? = some D ∧ D.member l = some m ∧
      m.expr.IsGiven ∧ (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f))

/-- From the sites of `d` a site of a definition of `U` is reached along the parts below sites
(`leads_to_units`). -/
inductive Leads (c : Ctx) (U : Nat → Prop) : Nat → Prop where
  | here {d : Nat} (h : U d) : Leads c U d
  | edge {d f : Nat} {s : Segment} (he : SiteEdge c d s f) (h : Leads c U f) : Leads c U d

/-- The definition `d` of the site walk that the path `q` from the start reaches: the root, then an
application, or a label and a position of at least 1, each into a definition that leads to `U`
(`site_walk`). -/
inductive WalkTo (c : Ctx) (U : Nat → Prop) : Key → Nat → Prop where
  | root (h : Leads c U c.prog.root) : WalkTo c U [] c.prog.root
  | app {q : Key} {d n f : Nat} {l : Option Nat} {args : List (Nat × Expr)}
      (h : WalkTo c U q d) (he : c.evidence.application d n = some (l, .apply f n args))
      (hf : Leads c U f) : WalkTo c U (q ++ [.application n]) f
  | row {q : Key} {d l f j : Nat} (h : WalkTo c U q d) (he : SiteEdge c d (.label l) f)
      (hf : Leads c U f) (hj : 1 ≤ j) :
      WalkTo c U (q ++ [.label l, .position j]) f

/-- The keys that the site walk spells: a path to a definition `d`, then the label of a list of
rows of a definition that leads to `U`, selected by `sel d l` (every label for `Ends::All`, a
member with a fallback for `Ends::Fallback`). -/
def WalkSpells (c : Ctx) (U : Nat → Prop) (sel : Nat → Nat → Prop) (k : Key) :
    Prop :=
  ∃ q d l f, WalkTo c U q d ∧ SiteEdge c d (.label l) f ∧ Leads c U f ∧ sel d l ∧
    k = q ++ [.label l]

/-- The member `l` of `d` is a `given` with a fallback (`has_fallback`). -/
def HasFallback (P : Program) (d l : Nat) : Prop :=
  ∃ D m e, P.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr = .given l (some e)

section Walk

variable {c : Ctx} {U : Nat → Prop}

theorem siteEdge_label {d l f : Nat} (h : SiteEdge c d (.label l) f) :
    ∃ D m, c.prog.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr.IsGiven ∧
      (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) := by
  rcases h with ⟨n, l', args, h, -⟩ | ⟨l', D, m, h, hD, hm, hg, ht⟩
  · cases h
  · cases h
    exact ⟨D, m, hD, hm, hg, ht⟩

/-- **A node of the walk is a site that leads to `U`.** -/
theorem walkTo_site {q : Key} {d : Nat} (h : WalkTo c U q d) :
    Site c.prog c.evidence q d ∧ Leads c U d := by
  induction h with
  | root h => exact ⟨.root, h⟩
  | app _ he hf ih => exact ⟨.app ih.1 ⟨_, he⟩, hf⟩
  | row _ he hf hj ih =>
    obtain ⟨D, m, hD, hm, hg, ht⟩ := siteEdge_label he
    exact ⟨.row ih.1 hD hm hg ht hj, hf⟩

/-- **A site that leads to `U` is a node of the walk.** -/
theorem walkTo_of_site {q : Key} {d : Nat} (h : Site c.prog c.evidence q d) :
    Leads c U d → WalkTo c U q d := by
  induction h with
  | root => intro hl; exact .root hl
  | @app p d0 n f args hs ha ih =>
    intro hl
    obtain ⟨l, hl'⟩ := ha
    have hL0 : Leads c U d0 := .edge (Or.inl ⟨n, l, args, rfl, hl'⟩) hl
    exact .app (ih hL0) hl' hl
  | @row p d0 l f j D m hs hD hm hg ht hj ih =>
    intro hl
    have hL0 : Leads c U d0 := .edge (Or.inr ⟨l, D, m, rfl, hD, hm, hg, ht⟩) hl
    exact .row (ih hL0) (Or.inr ⟨l, D, m, rfl, hD, hm, hg, ht⟩) hl hj

/-- A site of a definition that leads to `U` has a site of a definition of `U` below it. -/
theorem leads_site {f : Nat} (h : Leads c U f) :
    ∀ {p : Key}, Site c.prog c.evidence p f →
      ∃ rest dd, Site c.prog c.evidence (p ++ rest) dd ∧ U dd := by
  induction h with
  | here h => intro p hp; exact ⟨[], _, by simpa using hp, h⟩
  | edge he _ ih =>
    intro p hp
    rcases he with ⟨n, l, args, rfl, ha⟩ | ⟨l, D, m, rfl, hD, hm, hg, ht⟩
    · obtain ⟨rest, dd, hs, hU⟩ := ih (Site.app hp ⟨l, ha⟩)
      exact ⟨[.application n] ++ rest, dd, by simpa using hs, hU⟩
    · obtain ⟨rest, dd, hs, hU⟩ := ih (Site.row hp hD hm hg ht (le_refl 1))
      exact ⟨[.label l, .position 1] ++ rest, dd, by simpa using hs, hU⟩

/-- No site ends in a label. -/
theorem site_not_label {p : Key} {l d : Nat} (h : Site c.prog c.evidence (p ++ [.label l]) d) :
    False := by
  rcases site_snoc_inv h with ⟨n, -, -, -, h1, -⟩ | ⟨-, -, j, -, -, -, -, h1, -⟩ <;> cases h1

/-- Every site on the way to a site of a definition that leads to `U` leads to `U`. -/
theorem leads_prefix {p : Key} {dd : Nat} (h : Site c.prog c.evidence p dd) :
    Leads c U dd → ∀ x f, Site c.prog c.evidence x f → x <+: p → Leads c U f := by
  induction h with
  | root =>
    intro hl x f hx hpre
    rw [List.prefix_nil.mp hpre] at hx
    rw [Site.unique hx .root]
    exact hl
  | @app p d0 n f' args hs ha ih =>
    intro hl x f hx hpre
    rcases List.prefix_concat_iff.mp hpre with rfl | hpre
    · rw [Site.unique hx (.app hs ha)]; exact hl
    · obtain ⟨l, hl'⟩ := ha
      exact ih (.edge (Or.inl ⟨n, l, args, rfl, hl'⟩) hl) x f hx hpre
  | @row p d0 l f' j D m hs hD hm hg ht hj ih =>
    intro hl x f hx hpre
    have he : p ++ [Segment.label l, .position j] = (p ++ [.label l]) ++ [.position j] := by simp
    rw [he] at hpre
    rcases List.prefix_concat_iff.mp hpre with rfl | hpre
    · rw [Site.unique hx (by rw [← he]; exact .row hs hD hm hg ht hj)]; exact hl
    rcases List.prefix_concat_iff.mp hpre with rfl | hpre
    · exact (site_not_label hx).elim
    · exact ih (.edge (Or.inr ⟨l, D, m, rfl, hD, hm, hg, ht⟩) hl) x f hx hpre

/-- The beginning of a site through a row: the site before the row, and the row of a `given` list
of rows. -/
theorem site_row_prefix {q rest : Key} {l j dd : Nat}
    (h : Site c.prog c.evidence (q ++ [.label l, .position j] ++ rest) dd) :
    ∃ d f, Site c.prog c.evidence q d ∧ Site c.prog c.evidence (q ++ [.label l, .position j]) f ∧
      SiteEdge c d (.label l) f := by
  obtain ⟨f, hf⟩ := site_prefix (j := j) _ rest (le_refl _) (by simp) h
  have he : q ++ [Segment.label l, .position j] = (q ++ [.label l]) ++ [.position j] := by simp
  have hf' := hf
  rw [he] at hf'
  rcases site_snoc_inv hf' with ⟨n, -, -, -, h1, -⟩ |
      ⟨p0, lb, j', d0, D, m, hp0, -, hs0, hD, hm, hg, ht, -⟩
  · cases h1
  obtain ⟨rfl, hl⟩ := List.append_inj' hp0 rfl
  simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
  subst hl
  exact ⟨d0, f, hs0, hf, Or.inr ⟨l, D, m, rfl, hD, hm, hg, ht⟩⟩

/-- **The keys of the site walk**: the beginnings `q ++ [label l]` of the sites
`q ++ [label l, position j] ++ rest` of the definitions of `U`, with `sel` at the site of `q`. -/
theorem walkSpells_iff (sel : Nat → Nat → Prop) (k : Key) :
    WalkSpells c U sel k ↔ ∃ p dd q l j rest d, Site c.prog c.evidence p dd ∧ U dd ∧
      p = q ++ [.label l, .position j] ++ rest ∧ k = q ++ [.label l] ∧
      Site c.prog c.evidence q d ∧ sel d l := by
  constructor
  · rintro ⟨q, d, l, f, hw, he, hf, hs, rfl⟩
    obtain ⟨hsq, -⟩ := walkTo_site hw
    obtain ⟨D, m, hD, hm, hg, ht⟩ := siteEdge_label he
    obtain ⟨rest, dd, hsite, hU⟩ := leads_site hf (Site.row hsq hD hm hg ht (le_refl 1))
    exact ⟨_, dd, q, l, 1, rest, d, hsite, hU, rfl, rfl, hsq, hs⟩
  · rintro ⟨p, dd, q, l, j, rest, d, hp, hU, rfl, rfl, hq, hs⟩
    obtain ⟨d0, f, hs0, hsf, he⟩ := site_row_prefix hp
    have hd := Site.unique hq hs0
    subst hd
    have hLf : Leads c U f := leads_prefix hp (.here hU) _ f hsf (List.prefix_append _ _)
    have hLd : Leads c U d := .edge he hLf
    exact ⟨q, d, l, f, walkTo_of_site hq hLd, he, hLf, hs, rfl⟩

/-- The key of the label `l` below a site of `d` is of a member with a fallback exactly when the
member `l` of `d` has one. -/
theorem fallback_iff_site {q : Key} {d l : Nat} (h : Site c.prog c.evidence q d) :
    c.evidence.KeyOfFallback c.prog (q ++ [.label l]) ↔ HasFallback c.prog d l := by
  constructor
  · rintro ⟨p, l', d', D, m, e, hk, hs, hD, hm, he⟩
    obtain ⟨rfl, hl⟩ := List.append_inj' hk rfl
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hl
    have := Site.unique h ((Ctx.sitesRight c _ _).mp hs)
    subst this
    exact ⟨D, m, e, hD, hm, he⟩
  · rintro ⟨D, m, e, hD, hm, he⟩
    exact ⟨q, l, d, D, m, e, rfl, (Ctx.sitesRight c _ _).mpr h, hD, hm, he⟩

/-- **The walk with the fallback ends** spells the keys of the walk that are keys of members with a
fallback. -/
theorem walkSpells_fallback (k : Key) :
    WalkSpells c U (HasFallback c.prog) k ↔
      WalkSpells c U (fun _ _ => True) k ∧ c.evidence.KeyOfFallback c.prog k := by
  constructor
  · rintro ⟨q, d, l, f, hw, he, hf, hs, rfl⟩
    exact ⟨⟨q, d, l, f, hw, he, hf, trivial, rfl⟩,
      (fallback_iff_site (walkTo_site hw).1).mpr hs⟩
  · rintro ⟨⟨q, d, l, f, hw, he, hf, -, rfl⟩, hk⟩
    exact ⟨q, d, l, f, hw, he, hf, (fallback_iff_site (walkTo_site hw).1).mp hk, rfl⟩

end Walk

/-! ## The shapes of the values that name units -/

/-- An amount of the dimension `dim` has the shape of the member `l` of `d`: the dimension is in the
integer span of the dimensions of the measures of the units it may name (`nameable_iff`). -/
def Spannable (c : Ctx) (d l : Nat) (dim : Dimension) : Prop :=
  ∃ n fs, Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs)

/-- The member `l` of `d` holds amounts, of a dimension that an amount of its shape may have
(`nameable_units` gives units, or none). -/
def Gate (c : Ctx) (d l : Nat) : Prop :=
  ∃ D m dim, c.prog.definitions[d]? = some D ∧ D.member l = some m ∧ amountDim m.ty = some dim ∧
    Spannable c d l dim

/-- The definitions of the units that an amount of the shape of the member `l` of `d` may name
(`nameable_units`, Lean `Hnf.Nameable`). -/
def OpenUnits (c : Ctx) (d l : Nat) (dd : Nat) : Prop :=
  ∃ p mm u, Hnf.Nameable c d l p mm u ∧ c.evidence.site p = some dd

/-- The site walk of a member (`site_walk` with the units of `nameable_units`), with the ends
`sel`. -/
def OpenWalk (c : Ctx) (d l : Nat) (sel : Nat → Nat → Prop) (k : Key) : Prop :=
  Gate c d l ∧ WalkSpells c (OpenUnits c d l) sel k

section Shapes

variable {c : Ctx} {d l : Nat}

theorem amountDim_range {r : RangeOf} {dim : Dimension} (h : amountDim (.elem r.elem) = some dim) :
    amountDim (.elem (.range r)) = some dim := by
  rcases r with _ | ⟨_ | dm⟩ <;> simp_all [amountDim, amountElemDim, RangeOf.elem]

/-- A row key of a value of a shape is a row key of an amount of the dimension of the shape. -/
theorem rowKey_amount {rv : ReqVal} {κ : Key} (hk : ReqVal.RowKey rv κ) :
    ∀ {T : Ty}, Shape c d l T rv → ∃ dim, amountDim T = some dim ∧
      ∃ n fs, Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs) ∧
        ReqVal.RowKey (.amount n fs) κ := by
  induction hk with
  | amount hf hq =>
    intro T hsh
    have hsh' := hsh
    cases hsh with
    | amount => exact ⟨_, rfl, _, _, hsh', .amount hf hq⟩
  | rangeLo _ ih =>
    intro T hsh
    cases hsh with
    | range ha _ =>
      obtain ⟨dim, hd, h⟩ := ih ha
      exact ⟨dim, amountDim_range hd, h⟩
  | rangeHi _ ih =>
    intro T hsh
    cases hsh with
    | range _ hb =>
      obtain ⟨dim, hd, h⟩ := ih hb
      exact ⟨dim, amountDim_range hd, h⟩
  | item hx _ ih =>
    intro T hsh
    cases hsh with
    | list _ hi =>
      obtain ⟨dim, hd, h⟩ := ih (hi _ hx)
      exact ⟨dim, by simpa [amountDim] using hd, h⟩

/-- An amount of the dimension of the shape of a member is in a value of the shape: itself, a range
of it to itself, or a list of these. -/
theorem amount_rowKey {T : Ty} {dim : Dimension} (hT : amountDim T = some dim) {n : ℚ}
    {fs : List (Key × Nat × Nat × Int)} {κ : Key}
    (hsh : Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs))
    (hk : ReqVal.RowKey (.amount n fs) κ) : ∃ rv, Shape c d l T rv ∧ ReqVal.RowKey rv κ := by
  have elem : ∀ e : Elem, amountElemDim e = some dim →
      ∃ rv, Shape c d l (.elem e) rv ∧ ReqVal.RowKey rv κ ∧ e.NoInstance := by
    intro e he
    rcases e with _ | _ | _ | ⟨_ | dm⟩ | ⟨_ | ⟨_ | dm⟩⟩ | _ | _ <;>
      simp only [amountElemDim, reduceCtorEq, Option.some.injEq] at he
    · subst he
      exact ⟨_, hsh, hk, trivial⟩
    · subst he
      exact ⟨.range _ _, .range (r := .measure (.dimension dm)) hsh hsh, .rangeLo hk, trivial⟩
  rcases T with e | e | ⟨_, _⟩
  · obtain ⟨rv, h1, h2, -⟩ := elem e hT
    exact ⟨rv, h1, h2⟩
  · obtain ⟨rv, h1, h2, h3⟩ := elem e hT
    exact ⟨.list [rv], .list h3 (by simpa using h1), .item (List.mem_singleton_self _) h2⟩
  · simp [amountDim] at hT

/-- **An amount of a dimension of the shape of a member that consults `κ`**: the dimension is
spannable, and some unit it may name is at a site through a row of the list at `κ`. The exponent of
a factor may be 0, so that unit need not count towards the dimension. -/
theorem amount_split {dim : Dimension} {κ : Key} :
    (∃ n fs, Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs) ∧
        ReqVal.RowKey (.amount n fs) κ) ↔
      Spannable c d l dim ∧ ∃ p mm u q l' j rest, Hnf.Nameable c d l p mm u ∧
        p = q ++ [.label l', .position j] ++ rest ∧ κ = q ++ [.label l'] := by
  constructor
  · rintro ⟨n, fs, hsh, hk⟩
    refine ⟨⟨n, fs, hsh⟩, ?_⟩
    cases hsh with
    | amount h hf hu hd =>
      cases hk with
      | amount hf' hq => exact ⟨_, _, _, _, _, _, _, hu _ hf', hq, rfl⟩
  · rintro ⟨⟨n, fs, hsh⟩, p, mm, u, q, l', j, rest, hn, hp, rfl⟩
    cases hsh with
    | amount h hf hu hd =>
      refine ⟨n, fs ++ [(p, mm, u, 0)], .amount h (by simp) ?_ ?_,
        .amount (f := (p, mm, u, 0)) (by simp) hp⟩
      · intro f hf'
        rcases List.mem_append.mp hf' with hf' | hf'
        · exact hu f hf'
        · rw [List.mem_singleton.mp hf']; exact hn
      · rw [← hd]
        simp [Program.factorsDim]

/-- **The open walk of a member** spells exactly the row keys of the values of the shape of the
member: what a request that widens the request may consult by supplying a value at a key that it
does not supply (`Ctx.Consults`, second disjunct). -/
theorem openWalk_iff {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[d]? = some D) (hm : D.member l = some m) (κ : Key) :
    OpenWalk c d l (fun _ _ => True) κ ↔
      ∃ rv, Shape c d l m.ty rv ∧ ReqVal.RowKey rv κ := by
  constructor
  · rintro ⟨⟨D', m', dim, hD', hm', hdim, hsp⟩, hw⟩
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    obtain ⟨p, dd, q, l', j, rest, -, hp, ⟨p0, mm, u, ⟨dd0, e, hs0, hsz, hrk⟩, hs0'⟩, rfl, rfl,
      -, -⟩ := (walkSpells_iff _ κ).mp hw
    rw [hs0] at hs0'
    cases hs0'
    have hn : Hnf.Nameable c d l (q ++ [.label l', .position j] ++ rest) mm u :=
      ⟨_, e, (Ctx.sitesRight c _ _).mpr hp, hsz, hrk⟩
    obtain ⟨n, fs, hsh, hk⟩ := amount_split.mpr ⟨hsp, _, mm, u, q, l', j, rest, hn, rfl, rfl⟩
    exact amount_rowKey hdim hsh hk
  · rintro ⟨rv, hsh, hk⟩
    obtain ⟨dim, hdim, n, fs, hsh', hk'⟩ := rowKey_amount hk hsh
    obtain ⟨hsp, p, mm, u, q, l', j, rest, hn, rfl, rfl⟩ := amount_split.mp ⟨n, fs, hsh', hk'⟩
    refine ⟨⟨D, m, dim, hD, hm, hdim, hsp⟩, (walkSpells_iff _ _).mpr ?_⟩
    obtain ⟨dd, e, hs, hsz, hrk⟩ := hn
    have hp := (Ctx.sitesRight c _ _).mp hs
    obtain ⟨d0, -, hq, -⟩ := site_row_prefix hp
    exact ⟨_, dd, q, l', j, rest, d0, hp, ⟨_, mm, u, ⟨dd, e, hs, hsz, hrk⟩, hs⟩, rfl, rfl, hq,
      trivial⟩

/-- A key of the walk of the units of a member is a row key of a site of a unit it may name. -/
theorem walk_nameable {sel : Nat → Nat → Prop} {k : Key}
    (hw : WalkSpells c (OpenUnits c d l) sel k) :
    ∃ p mm u q l' j rest, Hnf.Nameable c d l p mm u ∧ p = q ++ [.label l', .position j] ++ rest ∧
      k = q ++ [.label l'] := by
  obtain ⟨p, dd, q, l', j, rest, -, hp, ⟨p0, mm, u, ⟨dd0, e, hs0, hsz, hrk⟩, hs0'⟩, rfl, rfl,
    -, -⟩ := (walkSpells_iff _ k).mp hw
  rw [hs0] at hs0'
  cases hs0'
  exact ⟨_, mm, u, q, l', j, rest, ⟨_, e, (Ctx.sitesRight c _ _).mpr hp, hsz, hrk⟩, rfl, rfl⟩

/-- **The gate of the open walk is the check of `nameable_units`**: on the keys of the walk, the
amounts of the shape of the member exist exactly when its dimension is in the integer span of the
dimensions of the measures of the units it may name (`member`, `nameable_iff`), for measures `ms`
and columns `axes` as `nameable_units` builds them. -/
theorem openWalk_member {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[d]? = some D) (hm : D.member l = some m) {dim : Dimension}
    (hdim : amountDim m.ty = some dim) (ms axes : List Nat)
    (hms : ∀ x, x ∈ ms ↔ ∃ p u, Hnf.Nameable c d l p x u)
    (hax : ∀ i, (dim i ≠ 0 ∨ ∃ x ∈ ms, c.prog.dim x i ≠ 0) → i ∈ axes)
    (sel : Nat → Nat → Prop) (k : Key) :
    OpenWalk c d l sel k ↔
      Hnf.member (ms.map fun x => axes.map fun i => c.prog.dim x i) (axes.map fun i => dim i) =
        true ∧ WalkSpells c (OpenUnits c d l) sel k := by
  constructor
  · rintro ⟨⟨D', m', dim', hD', hm', hdim', hsp⟩, hw⟩
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    rw [hdim] at hdim'
    cases hdim'
    obtain ⟨p, mm, u, q, l', j, rest, hn, rfl, rfl⟩ := walk_nameable hw
    obtain ⟨n, fs, hsh, hk⟩ := amount_split.mpr ⟨hsp, _, mm, u, q, l', j, rest, hn, rfl, rfl⟩
    exact ⟨((Hnf.nameable_iff c d l dim _ ms axes hms hax).mp ⟨n, fs, hsh, hk⟩).1, hw⟩
  · rintro ⟨hmem, hw⟩
    obtain ⟨p, mm, u, q, l', j, rest, hn, rfl, rfl⟩ := walk_nameable hw
    obtain ⟨n, fs, hsh, -⟩ := (Hnf.nameable_iff c d l dim _ ms axes hms hax).mpr
      ⟨hmem, _, mm, u, hn, q, l', j, rest, rfl, rfl⟩
    exact ⟨⟨D, m, dim, hD, hm, hdim, n, fs, hsh⟩, hw⟩

/-- `openWalk_member` with the measures and the columns of `nameable_units`
(`Hnf.unitVectors`, `Hnf.unitTarget`). -/
theorem openWalk_member_units {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[d]? = some D) (hm : D.member l = some m) {dim : Dimension}
    (hdim : amountDim m.ty = some dim) (sel : Nat → Nat → Prop) (k : Key) :
    OpenWalk c d l sel k ↔
      Hnf.member (Hnf.unitVectors c.prog c.ann d l dim) (Hnf.unitTarget c.prog c.ann d l dim) =
        true ∧ WalkSpells c (OpenUnits c d l) sel k :=
  openWalk_member hD hm hdim _ _ (Hnf.mem_unitMeasures c d l)
    (Hnf.unitAxes_cover c.prog c.ann d l dim) sel k

end Shapes

end Closure

end Lemma.Ir
