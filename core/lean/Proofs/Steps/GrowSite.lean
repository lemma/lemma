module
public import Proofs.Steps.GrowWalk
public import Proofs.Steps.GivenPathReadSite

/-! sl-run-16: **the instance that `InstanceAt` finds at the path of a site, in a memo of
`MemoOk`, is the one `instPath` walks to** (`IOk`). An application is the instance its rule makes
(`Step.apply`); a row is the instance the request makes (`Step.givenSupplied`, `ReadsSup.rowsInst`,
`rowsRow`): the member of a row of a site is a `given` of a list of rows (`Site.inv_row`) that no
application binds (the request gives its rows, `Setup.intake`), so its outcome is the rows. This is
`instWalk_of_instanceAt` (RustSearchOneWit.lean) over the memo of a rule instead of the memo of a
node of the search. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir Classical
open Lemma.Link.RoomCount (instWalk instPath rowDef)

theorem instWalk_of_site {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {es : List Entry}
    (hA : MemoOk c es) {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c (Memo.ofEntries es) q i rs) :
    ∀ {d : Nat}, Site c.prog c.evidence q d → c.PathMade q →
      ∀ rest, instWalk c (.mk c.prog.root [] []) (q ++ rest) = instWalk c i rest := by
  induction h with
  | root hq => intro d _ _ rest; subst hq; rfl
  | @app q p i j n l e rs hi he hj hp hq ih =>
    intro d hs hm rest
    subst hq
    obtain ⟨d', f0, args0, l', hsp, hev, hfd⟩ := Site.inv_app hs
    have hm' : c.PathMade p := fun q' l0 j0 rest0 h0 =>
      hm q' l0 j0 (rest0 ++ [.application n]) (by rw [h0]; simp)
    obtain ⟨f, args, rfl⟩ := (Program.application_apply he).2
    rw [List.append_assoc, ih hsp hm']
    simp only [List.singleton_append, instWalk, he]
    obtain ⟨M', rs', hst⟩ := (gv_memo_entry hA hj).1 f n args rfl
    cases hst
    rfl
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ih =>
    intro d hs hmade rest
    subst hq
    obtain ⟨d0, D0, m0, hsp, hD0, hm0, hg0, hty⟩ := Site.inv_row hs
    have hmp : c.PathMade p := fun q' l0 j0 rest0 h0 =>
      hmade q' l0 j0 (rest0 ++ [.label l, .position (k + 1)]) (by rw [h0]; simp)
    obtain ⟨hdef, hseal⟩ := gv_instanceAt_site hS hA hi hsp hmp
    rw [List.append_assoc, ih hsp hmp]
    rw [hdef] at hD
    rw [hD0] at hD
    obtain rfl := Option.some.inj hD
    rw [hm0] at hmm
    obtain rfl := Option.some.inj hmm
    have hrd : rowDef c i.definition l = some d := by rw [hdef]; exact QuerySearch.rowDef_eq hD0 hm0 hty
    simp only [List.cons_append, List.nil_append, instWalk, hrd, Option.bind_some]
    obtain ⟨n, hn, hkn⟩ := hmade p l (k + 1) [] (by simp)
    have hpi := hi.path
    obtain ⟨l', fb, hgm⟩ : ∃ l' fb, m0.expr = .given l' fb := by
      revert hg0
      cases hex : m0.expr <;> simp [Expr.IsGiven]
    have hll : l' = l := gv_member_given_label hS hD0 hm0 hgm
    subst hll
    obtain ⟨M0, rs0, hst⟩ := (gv_memo_entry hA hm).2 l' fb ts (by rw [hgm]) rfl
    rw [hgm] at hst
    have hnotsealed : ¬ c.evidence.Sealed p l' := by
      obtain ⟨p', l2, d2, D2, m2, hk2, -, -, -, -, -, hns⟩ :=
        hS.intake.1 (p ++ [.label l']) (by rw [hn]; simp)
      obtain ⟨hp2, hl2⟩ := List.append_inj' hk2 (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl2
      subst hp2; subst hl2
      exact hns
    have hfin : ts = (List.range n).map (fun j => Thunk.ready (.inst (.mk d
        (i.path ++ [.label l', .position (j + 1)]) []))) →
        instWalk c (.mk d (i.path ++ [.label l', .position (k + 1)]) []) rest =
          instWalk c r rest := by
      intro hts
      rw [hts] at ht
      simp only [List.getElem?_map] at ht
      by_cases hk : k < n
      · simp only [List.getElem?_range, hk, Option.map_some, Option.some.injEq] at ht
        subst ht
        cases hf with
        | ready => rfl
      · simp [hk] at ht
    cases hst with
    | givenBound hb hfo =>
      exact absurd (hseal _ _ hb) hnotsealed
    | @givenSupplied Φ l2 fb2 Ds ms rv rr o hb hDs hms hr hrs =>
      have hDs' : c.prog.definitions[i.definition]? = some Ds := hDs
      rw [hdef, hD0] at hDs'
      obtain rfl := Option.some.inj hDs'
      rw [hm0] at hms
      obtain rfl := Option.some.inj hms
      have hr' : c.req (i.path ++ [.label l']) = some rv := hr
      rw [hpi, hn] at hr'
      obtain rfl := Option.some.inj hr'
      have hrs' : ReadsSup c M0 (i.frame l') i l' m0.ty m0.ty (.rows n) rs0
          (.val (.list ts)) := hrs
      generalize ho : Outcome.val (Value.list ts) = oo at hrs'
      rcases hty with hty | hty
      · rw [hty] at hrs'
        cases hrs' with
        | wrong h => simp [Ctx.raise] at ho
        | rowsInst hS' =>
          have hts := ho
          simp only [Outcome.val.injEq, Value.list.injEq] at hts
          have hdd := Finset.singleton_inj.mp hS'
          subst hdd
          exact hfin hts
      · rw [hty] at hrs'
        cases hrs' with
        | wrong h => simp [Ctx.raise] at ho
        | rowsRow =>
          have hts := ho
          simp only [Outcome.val.injEq, Value.list.injEq] at hts
          exact hfin hts
    | givenFallback hb hr hh =>
      have hr' : c.req (i.path ++ [.label l']) = none := hr
      rw [hpi, hn] at hr'
      simp at hr'

/-- **`instPath` is the instance `InstanceAt` finds at the path of a site** that the request
makes. -/
theorem instPath_of_site {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {es : List Entry}
    (hA : MemoOk c es) {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c (Memo.ofEntries es) q i rs) {d : Nat} (hs : Site c.prog c.evidence q d)
    (hm : c.PathMade q) : instPath c q = some i := by
  have := instWalk_of_site hS hA h hs hm []
  simpa [instPath, instWalk] using this

/-- A prefix of the path of a site that ends at a boundary (`InstanceAt` finds an instance there) is
the path of a site, for rests of length at most `n`. -/
theorem Site.of_prefix_le {P : Program} {ev : Evidence} :
    ∀ (n : Nat) (rest : Key) {p : Key} {d : Nat}, rest.length ≤ n → Site P ev (p ++ rest) d →
      (∀ l, p.getLast? ≠ some (.label l)) → ∃ d', Site P ev p d' := by
  intro n
  induction n with
  | zero =>
    intro rest p d hn h _
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact ⟨d, by simpa using h⟩
  | succ n ih =>
    intro rest p d hn h hp
    rcases List.eq_nil_or_concat rest with hr | ⟨rest0, g, hr⟩
    · subst hr; exact ⟨d, by simpa using h⟩
    · subst hr
      simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hn h
      rw [← List.append_assoc] at h
      generalize hq : p ++ rest0 ++ [g] = q at h
      cases h with
      | root => simp at hq
      | @app p' d' n' f args hsp ha =>
        obtain ⟨rfl, -⟩ := List.append_inj' hq (by simp)
        exact ih rest0 (by omega) hsp hp
      | @row p' d0 l f j D m hsp hD hm hg ht hj =>
        rcases List.eq_nil_or_concat rest0 with hr | ⟨rest', g', hr⟩
        · subst hr
          have hq' : p ++ [g] = p' ++ [.label l, .position j] := by simpa using hq
          have h1 : p = p' ++ [.label l] := by
            have := congrArg List.dropLast hq'
            simpa [List.dropLast_append_of_ne_nil] using this
          exact absurd (by rw [h1]; simp) (hp l)
        · subst hr
          simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hn
          have hq' : (p ++ rest') ++ [g', g] = p' ++ [.label l, .position j] := by simpa using hq
          obtain ⟨h1, -⟩ := List.append_inj' hq' (by simp)
          have hs' : Site P ev (p ++ rest') d0 := by rw [h1]; exact hsp
          exact ih rest' (by omega) hs' hp

/-- A prefix of the path of a site that ends at a boundary (`InstanceAt` finds an instance there) is
the path of a site. -/
theorem Site.of_prefix {P : Program} {ev : Evidence} (rest : Key) {p : Key} {d : Nat}
    (h : Site P ev (p ++ rest) d) (hp : ∀ l, p.getLast? ≠ some (.label l)) :
    ∃ d', Site P ev p d' :=
  Site.of_prefix_le rest.length rest le_rfl h hp

/-- The last segment of a key that `InstanceAt` finds an instance at is no label. -/
theorem InstanceAt.last_not_label {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : ∀ l, q.getLast? ≠ some (.label l) := by
  intro l
  cases h with
  | root hq => subst hq; simp
  | app hi he h hp hq => subst hq; simp
  | row hi hD hmm hm ht h hp hq => subst hq; simp

/-- **`IOk` at the path of a site that the request makes**, over a memo of `MemoOk`. -/
theorem iOk_of_site {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {es : List Entry}
    (hA : MemoOk c es) {q : Key} {d : Nat} (hs : Site c.prog c.evidence q d)
    (hm : c.PathMade q) : IOk c (Memo.ofEntries es) q := by
  intro p rest i rs hq hi
  rw [hq] at hs hm
  obtain ⟨d', hs'⟩ := Site.of_prefix rest hs (InstanceAt.last_not_label hi)
  exact instPath_of_site hS hA hi hs' (fun q' l j r h0 => hm q' l j (r ++ rest) (by rw [h0]; simp))

end Lemma.Link
