module
public import Specification.Ir.Theorems
public import Proofs.EvidenceOfPlan

/-! Every path that a request makes, at a site, has an instance (`Site`, `InstanceAt`).

The walk to the instance at a path reads only the places that name the instances on the way: the
application that makes one, and the member whose rows make another. The lemma states what it needs of
the memo `M` that holds them: its entries obey the rule (`hRules`), and it has an entry for every
place that the walk reads (`hApp`, `hRow`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- What the walk to an instance finds, with what it keeps: the instance is of the definition of the
site, at the path, and an argument of it is one that an application of the site binds. -/
theorem instanceAt_exists_aux {c : Ctx} {A : Annotations} {L : Limits} {M : Memo}
    (hS : Setup c A L)
    (hRules : ∀ π o, M π = some o → ∃ rs, Step c M π rs o)
    (hApp : ∀ p i rs n l f args, InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l D m, InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    {q : Key} {d : Nat} (hsite : Site c.prog c.evidence q d) :
    c.PathMade q → ∃ i rs, InstanceAt c M q i rs ∧ i.definition = d ∧ i.path = q ∧
      ∀ l t, i.argument l = some t → c.evidence.Sealed q l := by
  induction hsite with
  | root =>
    intro _
    refine ⟨.mk c.prog.root [] [], [], InstanceAt.root rfl, rfl, rfl, ?_⟩
    intro l t ht
    simp [Instance.argument, Instance.arguments] at ht
  | @app p d' n f args hp ha ih =>
    intro hm
    have hm' : c.PathMade p := by
      intro q' l j rest h
      exact hm q' l j (rest ++ [.application n]) (by rw [h]; simp)
    obtain ⟨i, rs, hi, hid, hip, hsealed⟩ := ih hm'
    obtain ⟨l0, ha0⟩ := ha
    have happ : c.evidence.application i.definition n = some (l0, .apply f n args) := by
      rw [hid]; exact ha0
    obtain ⟨o, ho⟩ := hApp p i rs n l0 f args hi happ
    obtain ⟨rs', hst⟩ := hRules _ _ ho
    cases hst
    have hpos : (i.frameOf l0).positions = [] := rfl
    have hpi : (i.frameOf l0).instance.path = p := hip
    rw [hpi, hpos] at ho
    simp only [List.map_nil, List.append_nil] at ho
    refine ⟨_, _, InstanceAt.app hi happ ho rfl rfl, rfl, rfl, ?_⟩
    intro l t ht
    obtain ⟨a, ha1, ha2⟩ := Option.map_eq_some_iff.mp ht
    have hmem := List.mem_of_find?_eq_some ha1
    have hl : a.1 = l := by simpa using List.find?_some ha1
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hmem
    exact ⟨p, d', n, f, args, rfl, ((Ctx.sitesRight c) p d').mpr hp, ⟨l0, ha0⟩,
      List.mem_map.mpr ⟨a', ha', hl⟩⟩
  | @row p d' l f j D m hp hD hm hg ht hj ih =>
    intro hmade
    have hm' : c.PathMade p := by
      intro q' l' j' rest h
      exact hmade q' l' j' (rest ++ [.label l, .position j]) (by rw [h]; simp)
    obtain ⟨i, rs, hi, hid, hip, hsealed⟩ := ih hm'
    obtain ⟨n, hn, hjn⟩ := hmade p l j [] (by simp)
    have hDi : c.prog.definitions[i.definition]? = some D := by rw [hid]; exact hD
    have harg0 : i.argument l = none := by
      have hkey := hS.intake.1 (p ++ [.label l]) (by rw [hn]; simp)
      obtain ⟨p', l', d'', D', m', hk, hsite', -, -, -, -, hseal⟩ := hkey
      obtain ⟨rfl, hl'⟩ := List.append_inj' hk (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
      subst hl'
      cases ha : i.argument l with
      | none => rfl
      | some t => exact (hseal (hsealed l t ha)).elim
    obtain ⟨o, ho⟩ := hRow p i rs l D m hi hDi hm (Or.inl ⟨n, hn⟩) harg0
    obtain ⟨rs', hst⟩ := hRules _ _ ho
    have hmok := ((hS.planned.haccepted.htyped.2.2 d' D hD).2.1 m (List.mem_of_find?_eq_some hm))
    have hlab : ∀ l' fb, m.expr = .given l' fb → l' = m.label := hmok.2.2.2.2.2.1
    have hml : m.label = l := by simpa using List.find?_some hm
    have hkey := hS.intake.1 (p ++ [.label l]) (by rw [hn]; simp)
    obtain ⟨p', l', d'', D', m', hk, hsite', -, -, -, -, hseal⟩ := hkey
    obtain ⟨rfl, hl'⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
    subst hl'
    obtain ⟨l'', fb, hfb⟩ : ∃ l'' fb, m.expr = .given l'' fb := by
      cases hx : m.expr with
      | given l'' fb => exact ⟨l'', fb, rfl⟩
      | _ => rw [hx] at hg; exact hg.elim
    have hll : l'' = l := (hlab l'' fb hfb).trans hml
    subst hll
    rw [hfb] at hst
    have hreq : c.req ((i.frame l'').instance.path ++ [.label l'']) = some (.rows n) := by
      show c.req (i.path ++ [.label l'']) = _
      rw [hip]; exact hn
    have hnone : (i.frame l'').instance.argument l'' = none := by
      cases ha : i.argument l'' with
      | none => exact ha
      | some t => exact (hseal (hsealed l'' t ha)).elim
    cases hst with
    | givenBound hb => rw [hnone] at hb; cases hb
    | givenFallback hb hr => rw [hreq] at hr; cases hr
    | givenPresent hb hr => rw [hreq] at hr; cases hr
    | givenSupplied hb hD2 hm2 hr h =>
      have hD2 : c.prog.definitions[i.definition]? = _ := hD2
      rw [hDi] at hD2
      cases hD2
      rw [hm] at hm2
      cases hm2
      have hr : c.req (i.path ++ [.label l'']) = _ := hr
      rw [hip, hn] at hr
      cases hr
      have hout : ∀ rr o2, ReadsSup c M (i.frame l'') i l'' m.ty m.ty (.rows n) rr o2 → o2 = .val (.list ((List.range n).map fun j => Thunk.ready
          (.inst (.mk f (i.path ++ [.label l'', .position (j + 1)]) [])))) := by
        intro rr o2 h'
        rcases ht with hty | hty
        · rw [hty] at h'
          cases h' with
          | wrong hn' => exact (hn' Shape.rowsInst).elim
          | rowsInst hS => rw [Finset.singleton_inj] at hS; subst hS; rfl
        · rw [hty] at h'
          cases h' with
          | wrong hn' => exact (hn' Shape.rowsRow).elim
          | rowsRow => rfl
      have hrow := hout _ _ h
      rw [hrow] at ho
      have hk : (((List.range n).map fun j => Thunk.ready
          (.inst (.mk f (i.path ++ [.label l'', .position (j + 1)]) []))))[j - 1]? =
          some (Thunk.ready (.inst (.mk f (i.path ++ [.label l'', .position j]) []))) := by
        have hjn' : j - 1 < n := by omega
        rw [List.getElem?_map, List.getElem?_range hjn']
        have : j - 1 + 1 = j := by omega
        simp [this]
      refine ⟨_, _, InstanceAt.row hi hDi hm ho hk Forces.ready ?_ (by rw [Nat.sub_add_cancel hj]), rfl, ?_, ?_⟩
      · show i.path ++ _ = _
        rw [hip]
      · show i.path ++ _ = _
        rw [hip]
      · intro l2 t ht2
        simp [Instance.argument, Instance.arguments] at ht2

/-- **The instance at a path exists.** For a path with a site that the request makes, the walk finds
an instance, when the memo `M` holds what the walk reads: its entries obey the rule (`hRules`), it
has the entry of the application at every instance the walk has reached (`hApp`), and it has the
entry of the member of a row member that the request gives rows for, in every such instance
(`hRow`). -/
theorem instanceAt_exists {c : Ctx} {A : Annotations} {L : Limits} {M : Memo}
    (hS : Setup c A L)
    (hRules : ∀ π o, M π = some o → ∃ rs, Step c M π rs o)
    (hApp : ∀ p i rs n l f args, InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l D m, InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    {q : Key} {d : Nat} (hq : c.evidence.site q = some d) (hm : c.PathMade q) :
    ∃ i rs, InstanceAt c M q i rs := by
  obtain ⟨i, rs, h, -⟩ :=
    instanceAt_exists_aux hS hRules hApp hRow (((Ctx.sitesRight c) q d).mp hq) hm
  exact ⟨i, rs, h⟩

/-- The instances at a list of paths that have sites and that the request makes. -/
theorem instancesAt_exists {c : Ctx} {A : Annotations} {L : Limits} {M : Memo}
    (hS : Setup c A L)
    (hRules : ∀ π o, M π = some o → ∃ rs, Step c M π rs o)
    (hApp : ∀ p i rs n l f args, InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l D m, InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    (qs : List Key) (hq : ∀ q ∈ qs, ∃ d, c.evidence.site q = some d) (hm : ∀ q ∈ qs, c.PathMade q) :
    ∃ js rs, InstancesAt c M qs js rs := by
  induction qs with
  | nil => exact ⟨[], [], InstancesAt.nil⟩
  | cons q rest ih =>
    obtain ⟨d, hd⟩ := hq q (by simp)
    obtain ⟨j, r, hj⟩ := instanceAt_exists hS hRules hApp hRow hd (hm q (by simp))
    obtain ⟨js, rr, hjs⟩ := ih (fun q' h => hq q' (by simp [h])) (fun q' h => hm q' (by simp [h]))
    exact ⟨j :: js, r ++ rr, InstancesAt.cons hj hjs⟩


/-- **A path that the request makes, or may yet make, is read.** The first row on the way that the
request has no key for is read as the violation `present` of its list, from its place, which the
rule of the place gives: the place is a `given` with no fallback, no argument, and no key. -/
theorem pathRead_exists {c : Ctx} {A : Annotations} {L : Limits} {M : Memo}
    (hS : Setup c A L)
    (hRules : ∀ π o, M π = some o → ∃ rs, Step c M π rs o)
    (hApp : ∀ p i rs n l f args, InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l D m, InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    {q : Key} {d : Nat} (hq : c.evidence.site q = some d)
    (hm : c.PathMade q ∨ c.PathPending q) : ∃ o rs, PathRead c M q o rs := by
  rcases hm with hm | ⟨q', l, j, rest, d', D, m, hq', hmq', hnone, hsite, hD, hmem, hg, hseal⟩
  · obtain ⟨i, rs, h, -⟩ :=
      instanceAt_exists_aux hS hRules hApp hRow (((Ctx.sitesRight c) q d).mp hq) hm
    exact ⟨_, _, PathRead.inst h hm⟩
  · obtain ⟨i, rs, hi, hid, hip, hsealed⟩ :=
      instanceAt_exists_aux hS hRules hApp hRow (((Ctx.sitesRight c) q' d').mp hsite) hmq'
    have hDi : c.prog.definitions[i.definition]? = some D := by rw [hid]; exact hD
    have hnoarg : i.argument l = none := by
      cases ha : i.argument l with
      | none => rfl
      | some t => exact (hseal (hsealed l t ha)).elim
    obtain ⟨o, ho⟩ := hRow q' i rs l D m hi hDi hmem (Or.inr ⟨hnone, hg⟩) hnoarg
    obtain ⟨rs', hst⟩ := hRules _ _ ho
    rw [hg] at hst ho
    have hreq : c.req (i.path ++ [.label l]) = none := by rw [hip]; exact hnone
    cases hst with
    | givenBound hb => rw [show (i.frame l).instance = i from rfl, hnoarg] at hb; cases hb
    | givenSupplied hb hD2 hm2 hr h => rw [show (i.frame l).instance.path = i.path from rfl, hreq] at hr; cases hr
    | givenPresent hb hr => exact ⟨_, _, PathRead.missing hi hmq' hDi hmem hg hnoarg hnone hq' (by rw [hg]; exact ho)⟩

/-- The paths that a request value names, each made or yet to be made, are all read. -/
theorem pathsRead_exists {c : Ctx} {A : Annotations} {L : Limits} {M : Memo}
    (hS : Setup c A L)
    (hRules : ∀ π o, M π = some o → ∃ rs, Step c M π rs o)
    (hApp : ∀ p i rs n l f args, InstanceAt c M p i rs →
      c.evidence.application i.definition n = some (l, .apply f n args) →
      ∃ o, M ⟨i.frameOf l, .apply f n args⟩ = some o)
    (hRow : ∀ p i rs l D m, InstanceAt c M p i rs →
      c.prog.definitions[i.definition]? = some D → D.member l = some m →
      ((∃ k, c.req (p ++ [.label l]) = some (.rows k)) ∨ (c.req (p ++ [.label l]) = none ∧ m.expr = .given l none)) →
      i.argument l = none →
      ∃ o, M ⟨i.frame l, m.expr⟩ = some o)
    (qs : List Key) (hq : ∀ q ∈ qs, ∃ d, c.evidence.site q = some d)
    (hm : ∀ q ∈ qs, c.PathMade q ∨ c.PathPending q) :
    ∃ os rs, PathsRead c M qs os rs := by
  induction qs with
  | nil => exact ⟨[], [], PathsRead.nil⟩
  | cons q rest ih =>
    obtain ⟨d, hd⟩ := hq q (by simp)
    obtain ⟨o, r, ho⟩ := pathRead_exists hS hRules hApp hRow hd (hm q (by simp))
    obtain ⟨os, rr, hos⟩ := ih (fun q' h => hq q' (by simp [h])) (fun q' h => hm q' (by simp [h]))
    exact ⟨o :: os, r ++ rr, PathsRead.cons ho hos⟩

end Lemma.Ir
