module
public import Specification.Link.Steps
public import Proofs.EvidenceOfPlan
public import Proofs.Steps.GivenWalk
public import Proofs.RecursiveRowDescent

/-! What an instance that a memo of an answer holds at the path of a site is: it is
of the definition of the site, and an argument that binds one of its members is one that the
application or owner list of the site binds (`Evidence.Sealed`). The proof is by the rules of the places that the
walk to the instance reads (`Step.apply`, `Step.given...`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- An outcome that a memo of `MemoOk` has of a place is `EntryOk`. -/
theorem gv_memo_entry {c : Ctx} {es : List Entry} (hA : Lemma.Link.MemoOk c es) {π : Place} {o : Outcome}
    (h : Memo.ofEntries es π = some o) : Lemma.Link.EntryOk c π o := by
  unfold Memo.ofEntries at h
  obtain ⟨e, he, ho⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some he
  have hp : e.place = π := by simpa using List.find?_some he
  have := hA.2 e hmem
  rw [hp, ho] at this
  exact this

/-- The site of the path of an application. -/
theorem Site.inv_nil {P : Program} {ev : Evidence} {d : Nat} (h : Site P ev [] d) : d = P.root := by
  generalize hq : ([] : Key) = q at h
  cases h with
  | root => rfl
  | app hp ha => simp at hq
  | row hp hD hm hg ht hj => simp at hq

theorem Site.inv_app {P : Program} {ev : Evidence} {p : Key} {n d : Nat}
    (h : Site P ev (p ++ [.application n]) d) :
    ∃ (d' f : Nat) (args : List (Nat × Expr)) (l : Option Nat), Site P ev p d' ∧
      ev.application d' n = some (l, .apply f n args) ∧ d = f := by
  generalize hq : p ++ [Segment.application n] = q at h
  cases h with
  | root => simp at hq
  | @app p' d' n' f args hp ha =>
    have h1 := List.append_inj' hq (by simp)
    obtain ⟨rfl, h2⟩ := h1
    simp only [List.cons.injEq, Segment.application.injEq, and_true] at h2
    subst h2
    obtain ⟨l, hl⟩ := ha
    exact ⟨d', d, args, l, hp, hl, rfl⟩
  | row hp hD hm hg ht hj =>
    have := congrArg List.getLast? hq
    simp at this

/-- The site of the path of a row. -/
theorem Site.inv_row {P : Program} {ev : Evidence} {p : Key} {l j d : Nat}
    (h : Site P ev (p ++ [.label l, .position j]) d) :
    ∃ (d0 : Nat) (D : Definition) (m : MemberDecl), Site P ev p d0 ∧ P.definitions[d0]? = some D ∧
      D.member l = some m ∧ m.expr.IsGiven ∧
      (m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d)) := by
  generalize hq : p ++ [Segment.label l, Segment.position j] = q at h
  cases h with
  | root => simp at hq
  | app hp ha =>
    have := congrArg List.getLast? hq
    simp at this
  | @row p' d0 l' f j' D m hp hD hm hg ht hj1 =>
    have h1 := List.append_inj' hq (by simp)
    obtain ⟨rfl, h2⟩ := h1
    simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨d0, D, m, hp, hD, hm, hg, ht⟩

/-- A member of a definition of a planned program that is a `given` is the `given` of its own label. -/
theorem gv_member_given_label {c : Ctx} (hS : Setup c c.ann) {d l : Nat}
    {D : Definition} {m : MemberDecl} (hD : c.prog.definitions[d]? = some D)
    (hm : D.member l = some m) {l' : Nat} {fb : Option Expr} (hg : m.expr = .given l' fb) :
    l' = l := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  have hok := hS.planned.htyped.2.2 d D hD
  have hmo := hok.2.1 m hmem
  have := hmo.2.2.2.2.2.1 l' fb hg
  rw [← hlab]; exact this

/-- What the instance at the path of a site is, in the memo of an answer: it is of the definition of
the site, and its arguments come from its application or its immediate owner list. -/
theorem gv_instanceAt_siteM {c : Ctx} (hS : Setup c c.ann) {M : Memo}
    (hE : ∀ π o, M π = some o → Lemma.Link.EntryOk c π o) {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) :
    ∀ {d : Nat}, Site c.prog c.evidence q d → c.PathMade q →
      i.definition = d ∧ ∀ l t, i.argument l = some t → c.evidence.Sealed q l := by
  induction h with
  | root hq =>
    intro d hs _
    subst hq
    exact ⟨(Site.inv_nil hs).symm, fun l t ht => by simp [Instance.argument, Instance.arguments] at ht⟩
  | @app q p i j n l e rs hi he h hp hq ih =>
    intro d hs hm
    subst hq
    obtain ⟨d', f, args, l', hsp, hev, hfd⟩ := Site.inv_app hs
    have hm' : c.PathMade p := by
      intro q' l0 j0 rest h0
      exact hm q' l0 j0 (rest ++ [.application n]) (by rw [h0]; simp)
    obtain ⟨hdef, hseal⟩ := ih hsp hm'
    rw [hdef, hev] at he
    obtain ⟨hl, he'⟩ : l' = l ∧ Expr.apply f n args = e := by simpa using he
    subst hl; subst he'
    subst hfd
    obtain ⟨M0, rs0, hst⟩ := (hE _ _ h).1 _ _ _ rfl
    have hpath := hi.path_eq
    cases hst
    refine ⟨rfl, ?_⟩
    intro l0 t ht
    simp only [Instance.argument, Instance.arguments] at ht
    obtain ⟨a, ha1, ha2⟩ := Option.map_eq_some_iff.mp ht
    have hmem := List.mem_of_find?_eq_some ha1
    have hl : a.1 = l0 := by simpa using List.find?_some ha1
    obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hmem
    refine Or.inl ⟨p, d', n, d, args, rfl, (Ctx.sitesRight c p d').mpr hsp, ⟨l', hev⟩, ?_⟩
    rw [← hl, ← hbe]
    exact List.mem_map_of_mem hb
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ih =>
    intro d hs hmade
    subst hq
    obtain ⟨d0, D0, m0, hsp, hD0, hm0, hg0, hty⟩ := Site.inv_row hs
    have hmp : c.PathMade p := by
      intro q' l0 j0 rest h0
      exact hmade q' l0 j0 (rest ++ [.label l, .position (k + 1)]) (by rw [h0]; simp)
    obtain ⟨hdef, hseal⟩ := ih hsp hmp
    rw [hdef] at hD
    rw [hD0] at hD
    obtain rfl := Option.some.inj hD
    rw [hm0] at hmm
    obtain rfl := Option.some.inj hmm
    obtain ⟨n, hn, hkn⟩ := hmade p l (k + 1) [] (by simp)
    have hpi := hi.path_eq
    obtain ⟨l', fb, hgm⟩ : ∃ l' fb, m0.expr = .given l' fb := by
      revert hg0
      cases hex : m0.expr <;> simp [Expr.IsGiven]
    have hll : l' = l := gv_member_given_label hS hD0 hm0 hgm
    subst hll
    obtain ⟨M0, rs0, hst⟩ := (hE _ _ hm).2 l' fb ts (by rw [hgm]) rfl
    rw [hgm] at hst
    have hnotsealed : ¬ c.evidence.Sealed p l' := by
      obtain ⟨p', l2, d2, D2, m2, hk2, -, -, -, -, -, hns⟩ :=
        hS.intake.1 (p ++ [.label l']) (by rw [hn]; simp)
      obtain ⟨hp2, hl2⟩ := List.append_inj' hk2 (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl2
      subst hp2; subst hl2
      exact hns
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
      have hfin : ∀ dd : Nat, dd = d →
          ts = (List.range n).map (fun j => Thunk.ready (.inst (c.prog.rowInstance i l' dd (j + 1)))) →
          r.definition = d ∧ ∀ (l : Nat) (t : Thunk), r.argument l = some t →
            c.evidence.Sealed (p ++ [.label l', .position (k + 1)]) l := by
        intro dd hdd hts
        subst hdd
        rw [hts] at ht
        simp only [List.getElem?_map] at ht
        by_cases hk : k < n
        · simp only [List.getElem?_range, hk, Option.map_some, Option.some.injEq] at ht
          subst ht
          cases hf with
          | ready =>
            refine ⟨rfl, ?_⟩
            intro label thunk arg
            have owner : c.prog.definitions[i.definition]? = some D0 := by rw [hdef]; exact hD0
            obtain ⟨_,_,mem,_⟩ := RecursiveRows.row_argument_inv owner hm0 arg
            have site : c.evidence.site i.path = some i.definition := by
              rw [hpi,hdef]
              exact (Ctx.sitesRight c p d0).mpr hsp
            rw [← hpi]
            exact RecursiveRows.row_sealed (r := dd) (j := k + 1) owner hm0 site mem
        · simp [hk] at ht
      rcases hty with hty | hty
      · rw [hty] at hrs'
        cases hrs' with
        | wrong h => simp [Ctx.raise] at ho
        | rowsInst hS =>
          have hts := ho
          simp only [Outcome.val.injEq, Value.list.injEq] at hts
          exact hfin _ (by simpa using hS.symm) hts
      · rw [hty] at hrs'
        cases hrs' with
        | wrong h => simp [Ctx.raise] at ho
        | rowsRow =>
          have hts := ho
          simp only [Outcome.val.injEq, Value.list.injEq] at hts
          exact hfin _ rfl hts
    | givenFallback hb hr hh =>
      have hr' : c.req (i.path ++ [.label l']) = none := hr
      rw [hpi, hn] at hr'
      simp at hr'

/-- `gv_instanceAt_siteM` over the memo of entries of `MemoOk`. -/
theorem gv_instanceAt_site {c : Ctx} (hS : Setup c c.ann) {es : List Entry}
    (hA : Lemma.Link.MemoOk c es) {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c (Memo.ofEntries es) q i rs) :
    ∀ {d : Nat}, Site c.prog c.evidence q d → c.PathMade q →
      i.definition = d ∧ ∀ l t, i.argument l = some t → c.evidence.Sealed q l :=
  gv_instanceAt_siteM hS (fun _ _ h => gv_memo_entry hA h) h

end Lemma.Ir
