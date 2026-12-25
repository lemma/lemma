module
public import Proofs.QuerySimAccepting
public import Proofs.QueryFinitePattern

/-! The rows on the key of a pending `given` are rows of sites (`Ctx.RowsSited`): every instance of
the world of the requests that widen a request is at the site of every path that its path stands
for (`Evidence.AtSite`), and every row on its path is a row that the request gives of a list of a
member of the site of its instance, so a path through it is the path of a site. This holds of the
frames of the places of an answer and is kept by every read of a good place (`WorldCheck`), so every
key that the key of a `given` reached from the place of an entry stands for has its rows at sites.
`open_graph` gives every key that a pending `given` with no fallback stands for and the request
does not supply, and these are the keys of `SourceDemand`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace DemandSited

open Ren FramesSitedProof QueryDepthW.Rank QueryFinitePattern

/-- The check: an instance is at the site of every path that its path stands for, and the rows on
its path are rows of sites. -/
def rowsCheck (c : Ctx) : Check where
  inst i := c.evidence.AtSite i.definition i.path ∧ c.RowsSited i.path
  bind _ _ := True

/-- A site has no position `0` (`Site.row` is at a position of at least 1). -/
theorem site_no_zero {P : Program} {ev : Evidence} {q : Key} {d : Nat} (h : Site P ev q d) :
    Segment.position 0 ∉ q := by
  induction h with
  | root => simp
  | app _ _ ih => simpa using ih
  | row _ _ _ _ _ hj ih =>
    simp only [List.mem_append, List.mem_cons, Segment.position.injEq, List.not_mem_nil,
      or_false, not_or]
    refine ⟨ih, by simp, by omega⟩

theorem rowsSited_nil (c : Ctx) : c.RowsSited [] := by
  intro a l j rest h
  have := congrArg List.length h
  simp at this

theorem rowsSited_rowPath (c : Ctx) : c.RowsSited rowPath := by
  intro a l j rest h
  have := congrArg List.length h
  simp [rowPath] at this
  omega

/-- An application keeps the rows on a path: it adds no row. -/
theorem rowsSited_app {c : Ctx} {p : Key} (h : c.RowsSited p) (n : Nat) (ps : List Nat) :
    c.RowsSited (p ++ [.application n] ++ ps.map Segment.position) := by
  intro a l j rest hq
  obtain ⟨rest', hr⟩ := row_before_app ps rest hq.symm
  exact h a l j rest' hr

/-- A row that the request gives of a list of a member of an instance at the site of its path is the
row of a site. -/
theorem rowsSited_row {c : Ctx} {A : Annotations} (hS : Setup c A) {i : Instance}
    (hat : c.evidence.AtSite i.definition i.path) (hrs : c.RowsSited i.path) {D : Definition}
    {m : MemberDecl} {l dd n : Nat} (hD : c.prog.definitions[i.definition]? = some D)
    (hm : D.member l = some m) (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
    (hreq : c.req (i.path ++ [.label l]) = some (.rows n)) (j : Nat) :
    c.RowsSited (i.path ++ [.label l, .position (j + 1)]) := by
  intro a l' j' rest e0
  rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
  · rw [List.append_nil] at e0
    rw [← e0]
    obtain ⟨p, l₀, d, D₀, m₀, hk, hs, hD₀, hm₀, hg, -⟩ :=
      hS.intake.legal _ (by rw [hreq]; simp)
    obtain ⟨hp', hl⟩ := List.append_inj' hk rfl
    have hl' : l = l₀ := by simpa using hl
    subst hl' hp'
    have hd : d = i.definition :=
      hat i.path (Lemma.Ir.QueryFinitePattern.finP_matches_self (site_no_zero ((Ctx.sitesRight c _ _).mp hs))) d hs
    subst hd
    cases hD.symm.trans hD₀
    have hmm : m₀ = m := Option.some.inj (hm₀.symm.trans hm)
    subst hmm
    exact ⟨dd, (Ctx.sitesRight c _ _).mpr
      (.row ((Ctx.sitesRight c _ _).mp hs) hD hm hg hT (by omega))⟩
  rcases List.eq_nil_or_concat r0 with rfl | ⟨r1, y, rfl⟩
  · exfalso
    have e' : (a ++ [Segment.label l'] ++ [.position j']) ++ [x] =
        (i.path ++ [.label l]) ++ [.position (j + 1)] := by simpa using e0.symm
    have := (List.append_inj' (List.append_inj' e' rfl).1 rfl).2
    simp at this
  · have e' : (a ++ [Segment.label l', .position j'] ++ r1) ++ [y, x] =
        i.path ++ [.label l, .position (j + 1)] := by simpa using e0.symm
    exact hrs a l' j' r1 (List.append_inj' e' rfl).1.symm

/-- The world of the requests that widen `c`, for every `Ch`, keeps the check. -/
theorem worldCheck_rows {c : Ctx} {A : Annotations} (hS : Setup c A) (Ch : Place → Prop) :
    WorldCheck (c.wideningCh Ch) A (rowsCheck c) where
  root := ⟨ms_root c, rowsSited_nil c⟩
  app hg hF _ := ⟨ms_apply (w := c.wideningCh Ch) hS hg.inv.1 hF.instance'.holds.1,
    rowsSited_app hF.instance'.holds.2 _ _⟩
  row _ hF hD hm hT _ hreq j _ :=
    ⟨ms_row hF.instance'.holds.1 hD hm hT (j + 1),
      rowsSited_row hS hF.instance'.holds.1 hF.instance'.holds.2 hD hm hT hreq j⟩
  sup {_ _ _ _ dd} _ _ _ _ _ _ := ⟨ms_rowPath c dd, rowsSited_rowPath c⟩
  list _ _ _ _ _ := trivial
  pend _ := trivial

/-- A check preserved by the widening rules with fixed lists holds
on all answer frames when it imposes no extra binder constraints. -/
theorem answer_check {c : Ctx} {A : Annotations} {es : List Entry} {C : Check}
    (hS : Setup c A) (hT : TotalLaw c es)
    (check : WorldCheck (c.wideningCh (fun _ => False)) A C)
    (binds : ∀ i t, C.bind i t) :
    ∀ e ∈ es, HoldF C e.place.frame := by
  have hA := hT.1
  let w := c.wideningCh (fun _ => False)
  have hR : RankedWorld w A := ranked_widening hS (fun _ => False)
  have hel : ∀ e ∈ es, ¬ e.place.IsElement :=
    fun e he => entry_not_element hS hA hT.placedIn he
  have hmay := answer_mayOut (w := w) hA rfl (fun _ h => h) hel
  have hgood : ∀ e ∈ es, GoodP w A e.place := answer_good_widening hS (fun _ => False) hT
  have hstep : ∀ (i : Nat) (e : Entry), es[i]? = some e →
      SoundHold C (Memo.ofEntries (es.take i)) →
      HoldF C e.place.frame →
      HoldO C e.outcome ∧ ∀ r ∈ e.reads, HoldF C r.frame := by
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
    exact hold_aStep check hR hs hg hF (fun r h => (hR.step hg hs hr r h).1)
      (fun _ _ _ _ _ _ _ _ _ => binds _ _) (fun r _ hFr o' hm => hM r o' hm hFr)
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact hold_all' hA hT.placedIn
    (HoldI.mk (C := C) (show C.inst _ from check.root) (by simp)) hstep
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => binds _ _) i e hi

/-- The frames of the places of an answer keep the check. -/
theorem answer_rows {c : Ctx} {A : Annotations} {es : List Entry} (hS : Setup c A)
    (hT : TotalLaw c es) : ∀ e ∈ es, HoldF (rowsCheck c) e.place.frame :=
  answer_check hS hT (worldCheck_rows hS _) (fun _ _ => trivial)

/-- **The rows on every key that the key of a `given` reached from the place of an entry stands for
are rows of sites.** -/
theorem reached_rowsSited {c : Ctx} {A : Annotations} {es : List Entry} (hS : Setup c A)
    (hT : TotalLaw c es) {e : Entry} (he : e ∈ es) {Φ : Frame} {ex : Expr}
    (hr : Reaches (c.widening A) e.place ⟨Φ, ex⟩) (l : Nat) {k : Key}
    (hm : Key.Matches (Φ.keyOf l) k) : c.RowsSited k := by
  have hR : RankedWorld (c.widening A) A := ranked_widening hS (chOf c A)
  have hW : WorldCheck (c.widening A) A (rowsCheck c) := worldCheck_rows hS (chOf c A)
  have key : ∀ ρ, Reaches (c.widening A) e.place ρ →
      GoodP (c.widening A) A ρ ∧ HoldF (rowsCheck c) ρ.frame := by
    intro ρ h
    induction h with
    | here => exact ⟨answer_good_widening hS (chOf c A) hT e he, answer_rows hS hT e he⟩
    | read _ hr ih => exact ⟨(hR.read ih.1 hr).1, hold_mayRead hW hR hr ih.1 ih.2⟩
  have hpath : c.RowsSited Φ.instance.path := ((key _ hr).2.instance'.holds).2
  have hkey : c.RowsSited (Φ.keyOf l) := by
    intro a l' j rest e0
    rcases List.eq_nil_or_concat rest with rfl | ⟨r0, x, rfl⟩
    · exfalso
      have e' : Φ.instance.path ++ [Segment.label l] =
          (a ++ [.label l']) ++ [.position j] := by simpa [Frame.keyOf] using e0
      have := (List.append_inj' e' rfl).2
      simp at this
    · have e' : Φ.instance.path ++ [Segment.label l] =
          (a ++ [.label l', .position j] ++ r0) ++ [x] := by simpa [Frame.keyOf] using e0
      exact hpath a l' j r0 (List.append_inj' e' rfl).1
  exact finP_rowsSited_move (finP_matches hm).1.symm (finP_matches hm).2 hkey

end DemandSited

end Lemma.Ir
